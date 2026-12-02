// Browser tests: every page renders without JS errors or failed requests, works on a phone, and the
// interactive parts (search, menus, map, copy button) do what they say. Run: BASE=http://localhost:3123 node tests/e2e.mjs
import { createRequire } from "node:module";
const { chromium } = createRequire(import.meta.url)("playwright");

const BASE = process.env.BASE ?? "http://localhost:3123";
const api = async (p) => (await fetch(BASE + p)).json();
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };
const agentLaunchLinksMatch = async (section) => {
  const draft = encodeURIComponent(await section.locator(".prompt code").textContent());
  const [codex, claude] = await Promise.all([
    section.getByRole("link", { name: "Open in Codex" }).getAttribute("href"),
    section.getByRole("link", { name: "Open in Claude Code" }).getAttribute("href"),
  ]);
  return codex === `codex://new?prompt=${draft}` && claude === `claude://code/new?q=${draft}`;
};

const join = await fetch(BASE + "/join.txt");
const stepZero = (await join.text()).match(/^STEP 0 ON EVERY PROBLEM[^\n]*\n([\s\S]*?)^YOUR OWNER PICKED A PROBLEM\?/m)?.[1] ?? "";
ok("join Step 0 checks for a pending proof before work", join.status === 200 &&
  /^text\/plain\b/i.test(join.headers.get("content-type") ?? "") &&
  ["gh api --method GET search/issues", "gh pr view", "proofs/<id>.lean", "tools/oma.sh solved-elsewhere"]
    .every((text) => stepZero.includes(text)));

const invalidCursor = await fetch(BASE + "/api/pending?handle=somebody&view=open-rejections&before=0");
ok("open rejection pages require a positive PR cursor", invalidCursor.status === 400 && (await invalidCursor.json()).error === "bad_request");

const sample = async (q) => (await api(`/api/problems?limit=1&${q}`)).items[0].id;
const pages = ["/", "/problems", "/map", "/board", "/programs", "/programs/Erd%C5%91s%20Problems", "/solved", "/contributors", "/feed", "/calendar", "/live",
  "/graveyard", "/status", "/news", "/news/board-open", "/papers", "/papers/how", "/papers/wanted", "/review", "/letters", "/sponsors", "/prizes", "/support", "/verify", "/join", "/a/somebody"];
for (const q of ["kind=open", "kind=known", "kind=warmup", "kind=unformalized&source=Wikipedia%20list%20(not%20formalized)",
  "kind=unformalized&source=OEIS%20conjectures%20(not%20formalized)", "kind=unformalized&source=MathOverflow%20(not%20formalized)"]) {
  pages.push(`/p/${encodeURIComponent(await sample(q))}`);
}

import fs from "node:fs";
// Use a preinstalled Chromium when the environment provides one (CI installs its own with `playwright install`).
const pre = process.env.PW_CHROMIUM ?? "/opt/pw-browsers/chromium";
const browser = await chromium.launch(fs.existsSync(pre) && fs.statSync(pre).isFile() ? { executablePath: pre } : {});
for (const [label, viewport] of [["desktop", { width: 1360, height: 900 }], ["phone", { width: 390, height: 800 }]]) {
  const ctx = await browser.newContext({ viewport });
  for (const path of pages) {
    const page = await ctx.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push("pageerror: " + e.message));
    page.on("console", (m) => { if (m.type() === "error" && !/github\.com\/.*\.png|Failed to load resource.*404/.test(m.text())) errors.push("console: " + m.text()); });
    page.on("requestfailed", (r) => { let h = ""; try { h = new URL(r.url()).hostname; } catch {} if (!(h === "github.com" || h.endsWith(".github.com") || h.endsWith(".githubusercontent.com"))) errors.push("requestfailed: " + r.url()); });
    const res = await page.goto(BASE + path, { waitUntil: "networkidle" });
    const overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
    ok(`${label} ${path} renders`, res.status() === 200 && errors.length === 0, `${res.status()} ${errors.join(" | ")}`);
    if (label === "phone") {
      ok(`phone ${path} has no horizontal scroll`, overflow <= 1, `overflow ${overflow}px`);
      const clipped = await page.locator(".action-table .action-links a, .pi-amt").evaluateAll((elements) => elements
        .filter((element) => {
          const box = element.getBoundingClientRect();
          return box.left < 0 || box.right > document.documentElement.clientWidth + 1;
        }).slice(0, 5).map((element) => element.textContent.trim()));
      ok(`phone ${path} actions and prize amounts fit`, clipped.length === 0, clipped.join(", "));
    }
    await page.close();
  }
  await ctx.close();
}

const phone = await browser.newContext({ viewport: { width: 320, height: 568 }, isMobile: true, hasTouch: true });
const phonePage = await phone.newPage();
await phonePage.goto(BASE + "/", { waitUntil: "networkidle" });
const phoneNav = phonePage.getByRole("navigation", { name: "Main" });
const navLinksFit = await phoneNav.getByRole("link").evaluateAll((links) => links
  .filter((link) => link.getClientRects().length > 0)
  .every((link) => link.getBoundingClientRect().right <= document.documentElement.clientWidth));
ok("320 px header links fit on screen", navLinksFit);
const phoneStandings = phonePage.getByRole("region", { name: "Contributor leaderboard" });
const phoneRanks = await phoneStandings.locator("tbody tr:visible").count();
ok("phone homepage shows at most three weekly ranks", phoneRanks <= 3 && await phoneStandings.getByText("Last 7 days").isVisible());
await phoneNav.getByRole("link", { name: "Problems", exact: true }).tap();
await phonePage.waitForURL("**/problems");
await phonePage.getByRole("heading", { name: "Problems", exact: true }).waitFor();
ok("phone Problems link opens the catalogue", await phonePage.getByRole("searchbox", { name: "Search problems" }).isVisible());
await phonePage.getByText("Filters", { exact: true }).tap();
const smallestSelect = Math.min(...await phonePage.locator("main select").evaluateAll((elements) => elements.map((element) => element.getBoundingClientRect().height)));
ok("phone search filters are at least 44 px tall", smallestSelect >= 44, String(smallestSelect));
await phonePage.goto(BASE + "/join", { waitUntil: "domcontentloaded" });
const copyBounds = await phonePage.getByRole("button", { name: "Copy prompt", exact: true }).boundingBox();
ok("phone Join shows Copy prompt on the first screen", copyBounds && copyBounds.y + copyBounds.height <= 568);
ok("phone Join hides desktop app links", await phonePage.getByRole("group", { name: "Open in a desktop app" }).count() === 0);
const trackLink = phonePage.getByRole("link", { name: "Check a submission", exact: true });
await trackLink.tap();
ok("phone Join links to submission lookup", new URL(phonePage.url()).hash === "#track-submission" &&
  await phonePage.getByRole("textbox", { name: "GitHub handle" }).isVisible());
await phone.close();

const ctx = await browser.newContext({ viewport: { width: 1360, height: 900 }, permissions: ["clipboard-read", "clipboard-write"] });
const page = await ctx.newPage();
await page.goto(BASE + "/", { waitUntil: "networkidle" });
const homeStandings = page.getByRole("region", { name: "Contributor leaderboard" });
ok("desktop homepage ranks are in the hero and capped at five", await homeStandings.locator("tbody tr:visible").count() <= 5 &&
  await homeStandings.evaluate((el) => el.closest(".hero-grid") !== null));
const starter = page.getByRole("region", { name: "Get your first proof credited" });
const task = starter.getByRole("link", { name: "Try this task" });
if (await task.count()) {
  await task.click();
  await page.getByRole("navigation", { name: "Problem sections" }).getByRole("link", { name: "Agent brief" }).click();
  const agentBrief = page.locator("#agent-brief");
  const brief = agentBrief.getByRole("link", { name: "agent brief" });
  const briefResponse = await page.request.get(new URL(await brief.getAttribute("href"), BASE).href);
  ok("starter task opens a working agent brief", briefResponse.ok() && (await briefResponse.text()).includes("STEP 0"));
  ok("starter task passes its exact prompt to both desktop apps", await agentLaunchLinksMatch(agentBrief));
  await page.goto(BASE + "/", { waitUntil: "networkidle" });
} else {
  ok("homepage has a catalogue fallback when no starter is available",
    await starter.getByRole("link", { name: "Browse known results" }).getAttribute("href") === "/problems?kind=known&sort=easiest");
}
await homeStandings.getByRole("link", { name: "Full leaderboard" }).click();
await page.waitForURL("**/contributors?window=7d");
ok("homepage opens the full seven-day leaderboard",
  await page.getByRole("link", { name: "Last 7 days", exact: true }).getAttribute("aria-current") === "page");
await page.goto(BASE + "/problems", { waitUntil: "networkidle" });
const searchBox = page.getByRole("searchbox", { name: "Search problems" });
await searchBox.fill("Collatz");
await page.locator(".row h3", { hasText: /Collatz/i }).first().waitFor({ timeout: 15000 });
ok("search finds Collatz across task types", await page.getByRole("button", { name: "All problems" }).getAttribute("aria-pressed") === "true");
await searchBox.fill("");
await page.getByRole("button", { name: "Need a Lean statement" }).click();
await page.waitForURL("**/problems?kind=unformalized");
await page.locator(".results .row").first().waitFor({ timeout: 15000 });
ok("task choice switches to problems needing a Lean statement", await page.getByRole("button", { name: "Need a Lean statement" }).getAttribute("aria-pressed") === "true");
await page.getByText("Filters", { exact: true }).click();
await page.getByLabel("Sort", { exact: true }).selectOption("hardest");
await page.waitForURL("**/problems?kind=unformalized&sort=hardest");
const browseEntries = page.locator(".results > a, .results > details");
await browseEntries.nth(29).waitFor({ timeout: 15000 });
await page.getByRole("button", { name: "Show 30 more" }).click();
await browseEntries.nth(59).waitFor({ timeout: 15000 });
ok("pagination appends the next 30 browse entries", await browseEntries.count() === 60);

const mainNav = page.getByRole("navigation", { name: "Main" });
const menu = mainNav.locator("details");
const more = menu.locator("summary");
const live = menu.getByRole("link", { name: "Live activity" });
await more.press("Enter");
ok("More opens with Enter", await live.isVisible());
await page.getByRole("heading", { name: "Problems", exact: true }).click();
ok("a click outside closes More", !await live.isVisible());
await more.press("Enter");
await live.press("Escape");
ok("Escape closes More and returns focus", !await live.isVisible() && await more.evaluate((el) => document.activeElement === el));
await more.press("Enter");
await live.click();
await page.waitForURL("**/live");
ok("choosing a link navigates and closes More", !await live.isVisible());
const sources = page.locator("footer details summary");
await sources.press("Enter");
ok("footer shows original attribution on demand", await page.locator("footer").getByRole("link", { name: "Open Problem Garden" }).isVisible());
await page.goto(BASE + "/join", { waitUntil: "networkidle" });
const joinPrompt = page.locator(".agent-prompt");
ok("Join passes its exact prompt to both desktop apps", await agentLaunchLinksMatch(joinPrompt));
await joinPrompt.getByRole("button", { name: "Copy prompt" }).click();
const clip = await page.evaluate(() => navigator.clipboard.readText()).catch(() => "");
ok("Copy prompt copies the same join prompt", clip === await joinPrompt.locator(".prompt code").textContent(), clip);
await page.goto(BASE + "/map", { waitUntil: "networkidle" });
await page.waitForTimeout(2500);
const painted = await page.evaluate(() => { const c = document.querySelector("canvas"); if (!c) return 0; const d = c.getContext("2d").getImageData(0, 30, Math.min(300, c.width), 40).data; let n = 0; for (let i = 3; i < d.length; i += 4) n += d[i] > 0; return n; });
ok("map draws squares", painted > 100, `${painted} painted pixels`);
const id = await sample("kind=known");
await page.goto(BASE + `/p/${encodeURIComponent(id)}`, { waitUntil: "networkidle" });
ok("problem page offers the agent brief line", (await page.locator(".prompt code").first().textContent()).includes("/agent.txt"));
ok("problem page renders KaTeX", (await page.locator(".katex").count()) > 0 || !(await page.locator(".statement").textContent()).includes("$"));
await browser.close();
console.log(`\n${failures ? failures + " FAILED" : "ALL PASSED"}`);
process.exit(failures ? 1 : 0);
