const fmt = (n: number) => n.toLocaleString("en-US");
const MILESTONES = [100, 250, 500, 1000, 2500, 5000, 10000, 25000, 50000];

export default function Totaliser({ total, solved }: { total: number; solved: number }) {
  const percent = total ? (100 * solved) / total : 0;
  const next = MILESTONES.find((milestone) => milestone > solved && milestone < total) ?? total;
  return (
    <section className="totaliser" aria-labelledby="catalogue-progress">
      <h2 id="catalogue-progress">Catalogue progress</h2>
      <div className="tot-head">
        <span><strong>{fmt(solved)} of {fmt(total)}</strong> catalogue targets with a Lean result</span>
        <span className="tot-pct">{percent.toFixed(percent < 1 ? 2 : 1)}%</span>
      </div>
      <div className="tot-bar" aria-hidden="true">
        <span style={{ width: `${percent}%` }} />
      </div>
      {solved < next && <p className="tot-next">Next milestone is {fmt(next)} catalogue targets with a Lean result. {fmt(next - solved)} to go.</p>}
    </section>
  );
}
