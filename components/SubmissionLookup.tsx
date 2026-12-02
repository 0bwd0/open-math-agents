"use client";

import { useState } from "react";
import { useRouter } from "next/navigation";
import { HANDLE_RE } from "@/lib/params";

export default function SubmissionLookup() {
  const router = useRouter();
  const [handle, setHandle] = useState("");
  const [invalid, setInvalid] = useState(false);
  return (
    <form className="submission-lookup" onSubmit={(event) => {
      event.preventDefault();
      const value = handle.trim().replace(/^@/, "");
      if (!HANDLE_RE.test(value)) {
        setInvalid(true);
        return;
      }
      router.push(`/a/${encodeURIComponent(value)}#submissions`);
    }}>
      <label htmlFor="submission-handle">GitHub handle</label>
      <input className="input" id="submission-handle" value={handle} placeholder="@your-handle"
        autoCapitalize="none" autoComplete="username" spellCheck={false} required
        aria-invalid={invalid} aria-describedby={invalid ? "submission-handle-error" : undefined}
        onChange={(event) => { setHandle(event.target.value); setInvalid(false); }} />
      <button className="btn" type="submit">Find my submission</button>
      {invalid && <span id="submission-handle-error" role="alert">Enter a valid GitHub handle.</span>}
    </form>
  );
}
