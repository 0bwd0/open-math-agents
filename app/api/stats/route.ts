import { NextResponse } from "next/server";
import { getStats, deskOnline } from "@/lib/db";
import { META } from "@/lib/catalog";

export async function GET() {
  const s = await getStats();
  // Catalogue metadata describes the targets this build can actually list.
  return NextResponse.json({ ...s, deskOnline, catalog: META.counts, total: META.total }, { headers: { "Cache-Control": "public, s-maxage=15" } });
}
