import Mathlib

/-!
# Local concentration of measure on Erdős-Rényi graph

Source: https://mathoverflow.net/questions/126139

Let `G_n` be an Erdős-Rényi random graph on `n` vertices with i.i.d. `Bernoulli(c / n)` edges.
Fix `r ∈ ℕ` and a finite rooted tree `(T, o)` with at most `r` generations (every vertex of `T`
is at graph distance at most `r` from `o`). For each vertex `v` of `G_n`, let `B_{G_n}(v, r)` be
the rooted subgraph induced by the vertices at graph distance at most `r` from `v`, and define
`M_n = (1 / n) ∑_{v} χ(B_{G_n}(v, r) ≃ (T, o))`. The question asks to prove that
`|M_n - 𝔼[M_n]| → 0` almost surely as `n → ∞`.
-/

namespace OMA.S_mo_126139

/-- An unordered pair of distinct vertices in `Fin n`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- The simple graph on `Fin n` determined by edge indicator booleans. -/
def graphOfEdges {n : ℕ} (e : Edge n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, e ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
  symm := ⟨by
    rintro u v ⟨h, he⟩
    refine ⟨h.symm, ?_⟩
    simpa [Sym2.eq_swap] using he⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Vertices of `G` at graph distance at most `r` from `v` (requiring reachability). -/
def ballVerts {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {w : V | ∃ p : G.Walk v w, p.length ≤ r}

/-- The rooted `r`-ball around `v` in `G` is isomorphic as a rooted graph to `(T, o)`. -/
def IsRootedBallIso {V W : Type*} (G : SimpleGraph V) (v : V) (r : ℕ)
    (T : SimpleGraph W) (o : W) : Prop :=
  ∃ e : G.induce (ballVerts G v r) ≃g T,
    e ⟨v, SimpleGraph.Walk.nil, Nat.zero_le r⟩ = o

/-- Empirical fraction `M_n` of vertices whose rooted `r`-ball is isomorphic to `(T, o)`. -/
noncomputable def empiricalCount {n : ℕ} {V : Type*} (G : SimpleGraph (Fin n))
    (r : ℕ) (T : SimpleGraph V) (o : V) : ℝ :=
  letI := Classical.decPred (fun v : Fin n => IsRootedBallIso G v r T o)
  (1 / (n : ℝ)) * ∑ v : Fin n, if IsRootedBallIso G v r T o then (1 : ℝ) else 0

/-- Almost sure local concentration `|M_n - 𝔼[M_n]| → 0` for Erdős-Rényi graphs `G(n, c / n)`. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (c : ℝ), 0 ≤ c →
      ∀ (ε : ∀ n : ℕ, Edge n → Ω → Bool),
        (∀ n e, Measurable (ε n e)) →
        (∀ n : ℕ, 0 < n → c ≤ (n : ℝ) → ProbabilityTheory.iIndepFun (ε n) μ) →
        (∀ n : ℕ, 0 < n → c ≤ (n : ℝ) → ∀ e,
          μ {ω | ε n e ω = true} = ENNReal.ofReal (c / (n : ℝ))) →
      ∀ (r : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V) (o : V),
        T.IsTree →
        (∀ x : V, T.dist o x ≤ r) →
        ∀ᵐ ω ∂μ, Filter.Tendsto
          (fun n : ℕ =>
            |empiricalCount (graphOfEdges (fun e => ε n e ω)) r T o -
              ∫ ω', empiricalCount (graphOfEdges (fun e => ε n e ω')) r T o ∂μ|)
          Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_126139
