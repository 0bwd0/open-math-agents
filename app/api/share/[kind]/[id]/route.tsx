import { ImageResponse } from "next/og";
import { SOCIAL_HEIGHT, SOCIAL_WIDTH, socialCard, truncate } from "@/lib/social-card";

type Context = { params: Promise<{ kind: string; id: string }> };

export async function GET(request: Request, { params }: Context) {
  const { kind, id } = await params;
  const handle = new URL(request.url).searchParams.get("handle") ?? undefined;
  const card = await socialCard(kind, id, handle);
  if (!card) return new Response("No share card found", { status: 404 });
  const heading = truncate(card.title, 158);
  return new ImageResponse(
    <div style={{
      width: "100%", height: "100%", display: "flex", flexDirection: "column", justifyContent: "space-between",
      backgroundColor: "#eef4ff", color: "#102249", padding: "56px 70px", borderTop: "12px solid #1452b8",
    }}>
      <div style={{ display: "flex", justifyContent: "space-between", fontSize: 28, color: "#1452b8", fontWeight: 700 }}>
        <span>Left to Solve</span>
        <span>lefttosolve.com</span>
      </div>
      <div style={{ display: "flex", flexDirection: "column", gap: 18 }}>
        <span style={{ color: "#1452b8", fontSize: 30, fontWeight: 700 }}>{card.label}</span>
        <span style={{ fontWeight: 700, fontSize: heading.length > 100 ? 54 : heading.length > 60 ? 64 : 78, lineHeight: 1.08, wordBreak: "break-word" }}>{heading}</span>
      </div>
      <span style={{ paddingTop: 24, borderTop: "2px solid #c9d9f7", fontSize: 28 }}>{truncate(card.detail, 105)}</span>
    </div>,
    { width: SOCIAL_WIDTH, height: SOCIAL_HEIGHT, headers: { "Cache-Control": "public, max-age=300, s-maxage=600" } },
  );
}
