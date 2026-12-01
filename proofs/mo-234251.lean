import OMAStatements.S_mo_234251
import Mathlib

open OMA.S_mo_234251

private def base : I := ⟨0, by norm_num, by norm_num⟩

private noncomputable def tick {n : ℕ} (i : Fin (n+1)) : I :=
  ⟨(i.val : ℝ) / (n+1), by positivity, by
    apply (div_le_one (by positivity : 0 < (n : ℝ)+1)).2
    exact_mod_cast i.isLt.le⟩

private theorem tick_inj {n : ℕ} : Function.Injective (@tick n) := by
  intro i j h
  have h' := congrArg Subtype.val h
  change (i.val : ℝ) / (n+1) = (j.val : ℝ) / (n+1) at h'
  have h'' := (div_left_inj' (by positivity : (n : ℝ)+1 ≠ 0)).mp h'
  apply Fin.ext
  exact_mod_cast h''

private theorem stripBound {g : I → ℝ} (h : VoronoiBV (fun z : I × I => g z.2)) (a b : I) : g a ≤ g b := by
  classical
  obtain ⟨hi, lo, V, _, hV⟩ := h
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt (V / (g a - g b))
  have hd : 0 < g a - g b := sub_pos.mpr bad
  have hl := (div_lt_iff₀ hd).mp hn
  let c : Fin (n+1) ↪ I × I := ⟨fun i => (tick i, base), fun _ _ h => tick_inj (congrArg Prod.fst h)⟩
  have hmin (x : I) : ∃ i : Fin (n+1), ∀ j : Fin (n+1), dist x (tick i) ≤ dist x (tick j) := by
    obtain ⟨i, _, h⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (n+1) => dist x (tick i)) Finset.univ_nonempty
    exact ⟨i, fun j => h j (Finset.mem_univ _)⟩
  choose q hq using hmin
  let p : I × I → Fin (n+1) := fun z => q z.1
  have near : ∀ x j, dist x (c (p x)) ≤ dist x (c j) := by
    intro x j
    exact max_le_max (hq x.1 j) le_rfl
  have fixq (i : Fin (n+1)) : q (tick i) = i := by
    apply tick_inj
    apply Eq.symm
    apply dist_le_zero.mp
    simpa using hq (tick i) i
  let f := fun z : I × I => g z.2
  have mem (i : Fin (n+1)) (v : I) : g v ∈ f '' {x | p x = i} :=
    ⟨(tick i, v), fixq i, rfl⟩
  have sub (i : Fin (n+1)) : f '' {x | p x = i} ⊆ Set.range f := Set.image_subset_range _ _
  have hh (i : Fin (n+1)) : g a - g b ≤ sSup (f '' {x | p x = i}) - sInf (f '' {x | p x = i}) :=
    sub_le_sub (le_csSup (hi.mono (sub i)) (mem i a)) (csInf_le (lo.mono (sub i)) (mem i b))
  have total := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans (hV _ (by omega) c p near)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at total
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  classical
  intro g
  constructor
  · intro h u v
    exact le_antisymm (stripBound h u v) (stripBound h v u)
  · intro h
    refine ⟨⟨g base, ?_⟩, ⟨g base, ?_⟩, 1, by norm_num, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact (h _ _).le
    · rintro _ ⟨x, rfl⟩; exact (h _ _).le
    · intro n hn c p hp
      have fixp (i : Fin n) : p (c i) = i := by
        apply c.injective
        apply Eq.symm
        apply dist_le_zero.mp
        simpa using hp (c i) i
      have img (i : Fin n) : (fun z : I × I => g z.2) '' {x | p x = i} = {g base} := by
        ext y
        constructor
        · rintro ⟨z, _, rfl⟩; exact h _ _
        · rintro (rfl : y = g base); exact ⟨c i, fixp i, h _ _⟩
      simp [img]
