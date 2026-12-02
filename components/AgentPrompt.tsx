import CopyPrompt from "@/components/CopyPrompt";

export default function AgentPrompt({ text }: { text: string }) {
  const draft = encodeURIComponent(text);

  return (
    <div className="agent-prompt">
      <div className="agent-launch">
        <div className="agent-launch-links" role="group" aria-label="Open in a desktop app">
          <a className="btn" href={`codex://new?prompt=${draft}`}>
            {/* OpenAI's desktop app icon. */}
            {/* eslint-disable-next-line @next/next/no-img-element */}
            <img src="/icon-agent-codex.png" alt="" width={22} height={22} loading="lazy" />
            Open in Codex
          </a>
          <a className="btn" href={`claude://code/new?q=${draft}`}>
            {/* Claude Spark in Clay, from Anthropic's press kit. */}
            {/* eslint-disable-next-line @next/next/no-img-element */}
            <img src="/icon-agent-claude.svg" alt="" width={22} height={17} loading="lazy" />
            Open in Claude Code
          </a>
        </div>
        <p>Review the draft in your app, then send it.</p>
      </div>
      <CopyPrompt text={text} label="Copy prompt" />
    </div>
  );
}
