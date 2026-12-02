const SPECIAL_FAMILIES: [RegExp, string, string][] = [
  [/^(?:WeierstrassCurve\.Affine\.(?:Rat|NumberField)\.(?:weak|strong)BSD|wp-birch-and-swinnerton-dyer-conjecture)$/, "bsd", "Birch and Swinnerton-Dyer conjecture"],
  [/^NavierStokes\.navier_stokes_existence_and_smoothness_/, "navier-stokes", "Navier–Stokes existence and smoothness"],
];

export function groupProblemFamilies<T extends { id: string; title: string }>(problems: T[]) {
  const groups = new Map<string, { problem: T; family?: { title: string; variants: T[] } }>();
  // The first member sets the group's position in the active sort order.
  for (const problem of problems) {
    const [parent, child] = problem.id.split(/\.(?:variants?|parts?)\./);
    const special = SPECIAL_FAMILIES.find(([pattern]) => pattern.test(problem.id));
    const key = special?.[1] ?? parent;
    const title = special?.[2] ?? (child ? problem.title.split(" — ")[0] : problem.title);
    const existing = groups.get(key);
    if (!existing) groups.set(key, { problem });
    else {
      existing.family ??= { title: special?.[2] ?? (child ? title : problem.title), variants: [existing.problem] };
      if (!child && !special) {
        existing.family.title = problem.title;
        existing.family.variants.unshift(problem);
      } else existing.family.variants.push(problem);
    }
  }
  return [...groups.values()];
}
