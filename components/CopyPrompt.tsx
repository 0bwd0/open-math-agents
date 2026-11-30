"use client";
import { useState } from "react";

export default function CopyPrompt({ text, label = "Copy", briefHref }: { text: string; label?: string; briefHref?: string }) {
  const [done, setDone] = useState(false);
  return (
    <div className={briefHref ? "prompt prompt-compact" : "prompt"}>
      {briefHref ? <a href={briefHref}>View agent brief</a> : <code>{text}</code>}
      <button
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
    </div>
  );
}
