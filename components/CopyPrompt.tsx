"use client";
import { useState } from "react";

export default function CopyPrompt({ text, label = "Copy", showText = true }: { text: string; label?: string; showText?: boolean }) {
  const [done, setDone] = useState(false);
  const button = (
    <button
      className={showText ? undefined : "btn"}
      type="button"
      onClick={async () => {
        try {
          await navigator.clipboard.writeText(text);
          setDone(true);
          setTimeout(() => setDone(false), 1600);
        } catch {}
      }}
    >
      {done ? "Copied" : label}
    </button>
  );
  return showText ? <div className="prompt"><code>{text}</code>{button}</div> : button;
}
