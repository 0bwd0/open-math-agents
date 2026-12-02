import { NextRequest, NextResponse } from "next/server";
import { problemResults } from "@/lib/problem-results";

export async function GET(req: NextRequest) {
  const sp = req.nextUrl.searchParams;
  // The same query is answered from the cache for 30 s (agents repeat the same searches): no scan, no D1 read.
  let body: Awaited<ReturnType<typeof problemResults>>;
  try {
    body = await problemResults(sp);
  } catch (e) {
    console.error("api/problems", String(sp), e);
    return NextResponse.json({ error: "temporarily_unavailable", hint: "Retry in a minute." }, { status: 503, headers: { "Retry-After": "60", "Access-Control-Allow-Origin": "*" } });
  }
  return NextResponse.json(body, {
    headers: {
      // max-age: the same search repeated by the same visitor within a minute is answered by the browser.
      "Cache-Control": "public, max-age=60",
      "Access-Control-Allow-Origin": "*",
    },
  });
}
