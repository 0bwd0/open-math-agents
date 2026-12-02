import type { Lab } from "@/lib/labs";

const LOGOS: Partial<Record<Lab, string>> = {
  // Company favicon from anthropic.com.
  Anthropic: "/lab-logos/anthropic.png",
  // Black Blossom from the OpenAI brand kit at openai.com/brand.
  OpenAI: "/lab-logos/openai.svg",
  // Current Google G published on blog.google.
  Google: "/lab-logos/google.svg",
};

/** The lab's name is shown alongside its logo. */
export default function LabLogo({ lab }: { lab: Lab }) {
  const src = LOGOS[lab];
  if (!src) return null;
  // The Blossom's source file includes generous transparent padding.
  const style = lab === "OpenAI" ? { scale: "1.65" } : undefined;
  // eslint-disable-next-line @next/next/no-img-element
  return <img src={src} alt="" width={22} height={22} loading="lazy" style={style} />;
}
