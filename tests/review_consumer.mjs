// Build and exercise the unchanged review consumers with accepted local ledger rows.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";

const problem = {
  pending: "ReviewFixture.Pending",
  checked: "ReviewFixture.Checked",
  lowered: "ReviewFixture.Lowered",
  signed: "ReviewFixture.Signed",
  elsewhere: "ReviewFixture.Elsewhere",
};
const titles = ["Pending", "Checked", "Lowered", "Signed", "Elsewhere"];
const repo = "https://github.com/lefttosolve2/open-math-agents";
const date = "2026-06-01";
const base = process.env.BASE ?? "http://localhost:3123";
const paths = [
  "data/catalog.json",
  "content/community_review.json",
  "content/open_review.json",
  "data/settled_elsewhere/community_reports.json",
  "data/statements.json",
];

function build() {
  const backups = paths.map((path) => readFileSync(path));
  try {
    const [catalogue, community, maintainer, settled] = backups.slice(0, 4).map((raw) => JSON.parse(raw));
    const exemplar = catalogue.problems.find((p) => p.kind === "open" && !p.erdosState);
    assert.ok(exemplar);
    Object.values(problem).forEach((id, i) => catalogue.problems.push({
      ...exemplar, id, title: `Review fixture ${titles[i]}`, kind: "open", category: "research open",
      decl: id, erdos: null, erdosState: null, references: [],
    }));
    community.checked ??= {};
    community.checked[problem.checked] = { issue: 991, date, reporter: "review-fixture-positive",
      confirmed_by: ["review-fixture-confirm"], evidence: [`${repo}/issues/991`], reason: "Fixture community check" };
    community.flagged[problem.lowered] = { issue: 992, date, reporter: "review-fixture-lowered",
      confirmed_by: ["review-fixture-lower"], evidence: [`${repo}/issues/992`], reason: "Fixture lower finding" };
    maintainer.confirmed[problem.signed] = { date, note: "Fixture sign-off" };
    settled.entries[problem.elsewhere] = { issue: `${repo}/issues/993`, date, reporter: "review-fixture-elsewhere",
      confirmed_by: ["review-fixture-external"], source: "https://example.org/", reason: "Fixture known result" };
    [catalogue, community, maintainer, settled].forEach((data, i) => writeFileSync(paths[i], JSON.stringify(data)));
    const run = spawnSync("bash", ["-c",
      "node scripts/build_statements.mjs && node scripts/build_data.mjs && npx tsc --noEmit && npx vite build"],
      { stdio: "inherit" });
    if (run.error) throw run.error;
    assert.equal(run.status, 0, "build fixture Worker");
  } finally {
    paths.forEach((path, i) => writeFileSync(path, backups[i]));
  }
}

async function read(path, init) {
  const response = await fetch(base + path, init);
  assert.ok(response.ok, `${path} HTTP ${response.status}`);
  return response;
}

async function verify() {
  const explorer = "/cdn-cgi/local/explorer/api/storage/kv/namespaces";
  const { result } = await (await read(explorer)).json();
  const namespace = result.find((ns) => ns.title === "DESK_KV") ?? (result.length === 1 ? result[0] : null);
  assert.ok(namespace?.id, "local credit-ledger namespace");
  const put = (key, data) => read(`${explorer}/${namespace.id}/values/${encodeURIComponent(key)}`,
    { method: "PUT", headers: { "Content-Type": "application/octet-stream" }, body: JSON.stringify(data) });
  const list = Object.values(problem).slice(0, 4).map((id, i) => ({
    pr: i + 991, path: `proofs/${id}.lean`, kind: "proof", id, handle: "review-fixture-solver",
    agent: null, model: null, merged_at: `${date}T00:00:00Z`, polarity: "proof", hyps: null,
  }));
  await put("ledger:v1:s0", { v: "review-fixture", list });
  await put("ledger:v1:meta", { v: 1, shards: { "0": { n: list.length, v: "review-fixture" } }, count: list.length, at: date });

  const { solved } = await (await read("/api/solved")).json();
  for (const [key, expected] of Object.entries({ pending: "pending", checked: "pending", lowered: "misstated", signed: "open" })) {
    const rows = solved.filter((row) => row.problem_id === problem[key]);
    assert.equal(rows.length, 1, `accepted ledger row for ${key}`);
    assert.equal(rows[0].step, false);
    assert.equal(rows[0].outcome, expected);
  }
  assert.ok(!solved.some((row) => row.problem_id === problem.elsewhere));
  const review = await (await read("/review")).text();
  const signOff = review.split('id="sign-off"')[1]?.split('id="waiting"')[0];
  assert.ok(signOff?.includes(`/p/${problem.checked}`), "checked fixture in sign-off");
  for (const key of ["pending", "lowered", "signed", "elsewhere"]) {
    assert.ok(!signOff.includes(`/p/${problem[key]}`), `${key} excluded from sign-off`);
  }
  const credits = (await (await read("/contributors")).text()).split('id="reviewers"')[1].split("</table>")[0];
  for (const [name, reports, confirmations] of [
    ["positive", 1, 0], ["confirm", 0, 1], ["lowered", 1, 0], ["lower", 0, 1],
    ["elsewhere", 1, 0], ["external", 0, 1],
  ]) {
    const row = new RegExp(`^.*href="/a/review-fixture-${name}".*<td class="n">${reports}</td><td class="n">${confirmations}</td></tr>`);
    assert.equal(credits.split("<tr>").filter((item) => row.test(item)).length, 1, `${name} reviewer credit`);
  }
  console.log("accepted rows, review sign-off and reviewer credits verified in the built Worker");
}

if (process.argv[2] === "build") build();
else if (process.argv[2] === "verify") await verify();
else throw new Error("use build or verify");
