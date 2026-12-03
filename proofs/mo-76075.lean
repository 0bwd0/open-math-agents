import OMAStatements.S_mo_76075

namespace OMA.S_mo_76075

private lemma objective_false {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (t : ℝ) :
    objective a b c (fun _ => false) t = 0 := by
  simp [objective]

private lemma f_le_objective {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (x : Fin n → Bool) (t : ℝ) :
    f a b c t ≤ objective a b c x t :=
  Finset.inf'_le (fun x => objective a b c x t) (Finset.mem_univ x)

private lemma exists_min_objective {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (t : ℝ) :
    ∃ x : Fin n → Bool, f a b c t = objective a b c x t := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : Fin n → Bool => objective a b c x t)
  exact ⟨x, hx⟩

private lemma not_differentiableAt_add_affine {g : ℝ → ℝ} {t₀ α β : ℝ}
    (h : ¬ DifferentiableAt ℝ g t₀) :
    ¬ DifferentiableAt ℝ (fun t => g t + (α * t + β)) t₀ := by
  intro hdiff
  apply h
  have haff : DifferentiableAt ℝ (fun t => α * t + β) t₀ :=
    (differentiableAt_id.const_mul α).add (differentiableAt_const β)
  have hsub := hdiff.sub haff
  have heq : ((fun t => g t + (α * t + β)) - fun t => α * t + β) = g := by
    ext t; simp
  rwa [heq] at hsub

private lemma not_differentiableAt_comp_sub {g : ℝ → ℝ} {t₀ Δ : ℝ}
    (h : ¬ DifferentiableAt ℝ g t₀) :
    ¬ DifferentiableAt ℝ (fun t => g (t - Δ)) (t₀ + Δ) := by
  intro hdiff
  apply h
  have htr : DifferentiableAt ℝ (fun t => t + Δ) t₀ :=
    differentiableAt_id.add (differentiableAt_const Δ)
  have hcomp := hdiff.comp t₀ htr
  have heq : ((fun t => g (t - Δ)) ∘ (fun t => t + Δ)) = g := by
    ext t; simp
  rwa [heq] at hcomp

private lemma not_differentiableAt_of_eqOn_Ioo {g₁ g₂ : ℝ → ℝ} {l r t₀ : ℝ}
    (ht : t₀ ∈ Set.Ioo l r) (heq : ∀ t ∈ Set.Ioo l r, g₁ t = g₂ t)
    (h : ¬ DifferentiableAt ℝ g₁ t₀) : ¬ DifferentiableAt ℝ g₂ t₀ := by
  intro hdiff
  apply h
  have hev : g₁ =ᶠ[nhds t₀] g₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo l r, isOpen_Ioo.mem_nhds ht, heq⟩
  exact hdiff.congr_of_eventuallyEq hev

private lemma base_instance :
    ∃ (a b : Fin 1 → ℝ) (c : Fin 1 → Fin 1 → ℝ) (R : ℝ) (S : Finset ℝ),
      0 < R ∧ (∀ i j, c i j ≤ 0) ∧ (∀ i, c i i = 0) ∧
      S.card = 1 ∧ ∀ t ∈ S, t ∈ Set.Ioo 0 R ∧ t ∈ breakpoints a b c := by
  refine ⟨fun _ => -(1 / 2 : ℝ), fun _ => 1, fun _ _ => 0, 1, {1 / 2},
    by norm_num, fun _ _ => le_rfl, fun _ => rfl, Finset.card_singleton _, ?_⟩
  intro t ht
  rw [Finset.mem_singleton.mp ht]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have hf_eq : ∀ u : ℝ, f (fun _ : Fin 1 => -(1 / 2 : ℝ)) (fun _ => 1) (fun _ _ => 0) u =
      min 0 (u - 1 / 2) := fun u => by
    apply le_antisymm
    · refine le_min ?_ ?_
      · simpa [objective] using
          f_le_objective (fun _ : Fin 1 => -(1 / 2 : ℝ)) (fun _ => 1) (fun _ _ => 0) (fun _ => false) u
      · have h := f_le_objective (fun _ : Fin 1 => -(1 / 2 : ℝ)) (fun _ => 1) (fun _ _ => 0) (fun _ => true) u
        simpa [objective, sub_eq_add_neg, add_comm] using h
    · obtain ⟨x, hx⟩ := exists_min_objective (fun _ : Fin 1 => -(1 / 2 : ℝ)) (fun _ => 1) (fun _ _ => 0) u
      rw [hx]
      cases h0 : x 0
      · simp [objective, h0]
      · simp [objective, h0]
        linarith [min_le_right (0 : ℝ) (u - 1 / 2)]
  intro hdiff
  have hdiff' : DifferentiableAt ℝ (fun u : ℝ => min 0 (u - 1 / 2)) (1 / 2) := by
    convert hdiff using 1; ext u; exact (hf_eq u).symm
  have hderiv := hdiff'.hasDerivAt
  have hleft : deriv (fun u : ℝ => min 0 (u - 1 / 2)) (1 / 2) = 1 := by
    have h1 : HasDerivWithinAt (fun u : ℝ => min 0 (u - 1 / 2)) 1 (Set.Iio (1 / 2)) (1 / 2) := by
      have hlin : HasDerivWithinAt (fun u : ℝ => u - 1 / 2) 1 (Set.Iio (1 / 2)) (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).hasDerivWithinAt
      refine hlin.congr (fun u hu => min_eq_right (by linarith [Set.mem_Iio.mp hu])) (by norm_num)
    have hdw : HasDerivWithinAt (fun u : ℝ => min 0 (u - 1 / 2))
        (deriv (fun u : ℝ => min 0 (u - 1 / 2)) (1 / 2)) (Set.Iio (1 / 2)) (1 / 2) :=
      hderiv.hasDerivWithinAt
    exact hdw.unique (uniqueDiffWithinAt_Iio (1 / 2 : ℝ)) h1
  have hright : deriv (fun u : ℝ => min 0 (u - 1 / 2)) (1 / 2) = 0 := by
    have h1 : HasDerivWithinAt (fun u : ℝ => min 0 (u - 1 / 2)) 0 (Set.Ioi (1 / 2)) (1 / 2) := by
      have hcon : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ioi (1 / 2)) (1 / 2) :=
        (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).hasDerivWithinAt
      refine hcon.congr (fun u hu => min_eq_left (by linarith [Set.mem_Ioi.mp hu])) (by norm_num)
    have hdw : HasDerivWithinAt (fun u : ℝ => min 0 (u - 1 / 2))
        (deriv (fun u : ℝ => min 0 (u - 1 / 2)) (1 / 2)) (Set.Ioi (1 / 2)) (1 / 2) :=
      hderiv.hasDerivWithinAt
    exact hdw.unique (uniqueDiffWithinAt_Ioi (1 / 2 : ℝ)) h1
  linarith

private lemma double_step {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (R : ℝ)
    (S : Finset ℝ) (hR : 0 < R) (hc : ∀ i j, c i j ≤ 0) (hcdiag : ∀ i, c i i = 0)
    (hS : ∀ t ∈ S, t ∈ Set.Ioo 0 R ∧ t ∈ breakpoints a b c) :
    ∃ (a' b' : Fin (n + 2) → ℝ) (c' : Fin (n + 2) → Fin (n + 2) → ℝ) (R' : ℝ) (S' : Finset ℝ),
      0 < R' ∧ (∀ i j, c' i j ≤ 0) ∧ (∀ i, c' i i = 0) ∧
      S'.card = 2 * S.card ∧ ∀ t ∈ S', t ∈ Set.Ioo 0 R' ∧ t ∈ breakpoints a' b' c' := by
  let Δ : ℝ := 4 * R + 4
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  let S_abs : ℝ := ∑ i : Fin n, |b i|
  have hS_abs_nn : 0 ≤ S_abs := Finset.sum_nonneg fun i _ => abs_nonneg _
  let M : ℝ := Δ * S_abs + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let a' : Fin (n + 2) → ℝ := fun u =>
    if hu : u.val < n then
      if 0 ≤ b ⟨u.val, hu⟩ then a ⟨u.val, hu⟩ else a ⟨u.val, hu⟩ - Δ * b ⟨u.val, hu⟩
    else if u.val = n then M * (Δ / 2) else -M * (Δ / 2)
  let b' : Fin (n + 2) → ℝ := fun u =>
    if hu : u.val < n then b ⟨u.val, hu⟩
    else if u.val = n then -M else M
  let c' : Fin (n + 2) → Fin (n + 2) → ℝ := fun u v =>
    if hu : u.val < n then
      if hv : v.val < n then c ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
    else if u.val = n then
      if hv : v.val < n then (if 0 ≤ b ⟨v.val, hv⟩ then -Δ * b ⟨v.val, hv⟩ else 0) else 0
    else
      if hv : v.val < n then (if 0 ≤ b ⟨v.val, hv⟩ then 0 else Δ * b ⟨v.val, hv⟩) else 0
  have hc' : ∀ u v, c' u v ≤ 0 := by
    intro u v
    dsimp only [c']
    split_ifs <;> first | exact hc _ _ | exact le_rfl | nlinarith
  have hc'diag : ∀ u, c' u u = 0 := by
    intro u
    dsimp only [c']
    split_ifs with hu <;> simp [hcdiag]
  let idxW : Fin (n + 2) := ⟨n, by omega⟩
  let idxZ : Fin (n + 2) := ⟨n + 1, by omega⟩
  let emb : Fin n → Fin (n + 2) := fun i => ⟨i.val, by omega⟩
  have hsum_split : ∀ (g : Fin (n + 2) → ℝ),
      ∑ u : Fin (n + 2), g u = (∑ i : Fin n, g (emb i)) + g idxW + g idxZ := by
    intro g
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  have hobj_expand : ∀ (x : Fin (n + 2) → Bool) (t : ℝ),
      let xold : Fin n → Bool := fun i => x (emb i)
      let xw : ℝ := if x idxW then 1 else 0
      let xz : ℝ := if x idxZ then 1 else 0
      objective a' b' c' x t =
        objective a b c xold t
        + (∑ i : Fin n, (if 0 ≤ b i then 0 else -Δ * b i) * (if xold i then 1 else 0))
        + (M * (Δ / 2) + (-M) * t) * xw
        + (-M * (Δ / 2) + M * t) * xz
        + xw * (∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0))
        + xz * (∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0)) := by
    intro x t xold xw xz
    dsimp only [objective]
    rw [hsum_split (fun u => (a' u + b' u * t) * (if x u then 1 else 0))]
    rw [hsum_split (fun u => ∑ v : Fin (n + 2), c' u v * (if x u then 1 else 0) * (if x v then 1 else 0))]
    have hlin_old : ∑ i : Fin n, (a' (emb i) + b' (emb i) * t) * (if x (emb i) then 1 else 0) =
        (∑ i : Fin n, (a i + b i * t) * (if xold i then 1 else 0)) +
          ∑ i : Fin n, (if 0 ≤ b i then 0 else -Δ * b i) * (if xold i then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a', b', emb, xold]
      rw [dif_pos i.isLt, dif_pos i.isLt]
      split_ifs <;> ring
    have hlin_w : (a' idxW + b' idxW * t) * (if x idxW then 1 else 0) =
        (M * (Δ / 2) + (-M) * t) * xw := by
      dsimp only [a', b', idxW, xw]
      rw [dif_neg (by omega), dif_neg (by omega), if_pos rfl, if_pos rfl]
    have hlin_z : (a' idxZ + b' idxZ * t) * (if x idxZ then 1 else 0) =
        (-M * (Δ / 2) + M * t) * xz := by
      dsimp only [a', b', idxZ, xz]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hquad_old : ∑ i : Fin n, ∑ v : Fin (n + 2),
          c' (emb i) v * (if x (emb i) then 1 else 0) * (if x v then 1 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, c i j * (if xold i then 1 else 0) * (if xold j then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum_split]
      have h1 : ∀ j : Fin n, c' (emb i) (emb j) = c i j := fun j => by
        dsimp only [c', emb]; rw [dif_pos i.isLt, dif_pos j.isLt]
      have h2 : c' (emb i) idxW = 0 := by
        dsimp only [c', emb, idxW]; rw [dif_pos i.isLt, dif_neg (by omega)]
      have h3 : c' (emb i) idxZ = 0 := by
        dsimp only [c', emb, idxZ]; rw [dif_pos i.isLt, dif_neg (by omega)]
      simp_rw [h1, h2, h3]
      simp [xold]
    have hquad_w : ∑ v : Fin (n + 2),
          c' idxW v * (if x idxW then 1 else 0) * (if x v then 1 else 0) =
        xw * ∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0) := by
      rw [hsum_split, Finset.mul_sum]
      have h1 : ∀ j : Fin n, c' idxW (emb j) = if 0 ≤ b j then -Δ * b j else 0 := fun j => by
        dsimp only [c', idxW, emb]; rw [dif_neg (by omega), if_pos rfl, dif_pos j.isLt]
      have h2 : c' idxW idxW = 0 := by
        dsimp only [c', idxW]; rw [dif_neg (by omega), if_pos rfl, dif_neg (by omega)]
      have h3 : c' idxW idxZ = 0 := by
        dsimp only [c', idxW, idxZ]; rw [dif_neg (by omega), if_pos rfl, dif_neg (by omega)]
      simp_rw [h1, h2, h3]
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [xw, xold]; ring
    have hquad_z : ∑ v : Fin (n + 2),
          c' idxZ v * (if x idxZ then 1 else 0) * (if x v then 1 else 0) =
        xz * ∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0) := by
      rw [hsum_split, Finset.mul_sum]
      have h1 : ∀ j : Fin n, c' idxZ (emb j) = if 0 ≤ b j then 0 else Δ * b j := fun j => by
        dsimp only [c', idxZ, emb]; rw [dif_neg (by omega), if_neg (by omega), dif_pos j.isLt]
      have h2 : c' idxZ idxW = 0 := by
        dsimp only [c', idxZ, idxW]; rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega)]
      have h3 : c' idxZ idxZ = 0 := by
        dsimp only [c', idxZ]; rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega)]
      simp_rw [h1, h2, h3]
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [xz, xold]; ring
    rw [hlin_old, hlin_w, hlin_z, hquad_old, hquad_w, hquad_z]
    ring
  have hsum_pos_bound : ∀ (xold : Fin n → Bool),
      -(Δ * S_abs) ≤ ∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0) := by
    intro xold
    have h1 : -(Δ * S_abs) = ∑ i : Fin n, -(Δ * |b i|) := by
      dsimp only [S_abs]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hb hx
    · rw [abs_of_nonneg hb]; linarith
    · nlinarith [abs_nonneg (b i)]
    · nlinarith [abs_nonneg (b i)]
    · nlinarith [abs_nonneg (b i)]
  have hsum_neg_bound : ∀ (xold : Fin n → Bool),
      -(Δ * S_abs) ≤ ∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0) := by
    intro xold
    have h1 : -(Δ * S_abs) = ∑ i : Fin n, -(Δ * |b i|) := by
      dsimp only [S_abs]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hb hx
    · nlinarith [abs_nonneg (b i)]
    · nlinarith [abs_nonneg (b i)]
    · rw [abs_of_neg (lt_of_not_ge hb)]; linarith
    · nlinarith [abs_nonneg (b i)]
  have hsum_pos_nonpos : ∀ (xold : Fin n → Bool),
      ∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0) ≤ 0 := fun xold =>
    Finset.sum_nonpos fun i _ => by split_ifs with hb <;> nlinarith
  have hsum_neg_nonpos : ∀ (xold : Fin n → Bool),
      ∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0) ≤ 0 := fun xold =>
    Finset.sum_nonpos fun i _ => by
      split_ifs with hb
      · linarith
      · linarith
      · have : b i < 0 := lt_of_not_ge hb; nlinarith
      · linarith
  -- Interval 1: t ∈ Ioo 0 R -> f'(t) = f(t) + (M * t - M * (Δ / 2))
  have hf_left : ∀ t ∈ Set.Ioo 0 R,
      f a' b' c' t = f a b c t + (M * t + (-M * (Δ / 2))) := by
    intro t ht
    have ht_gap : 1 ≤ Δ / 2 - t := by dsimp only [Δ]; linarith [ht.2]
    apply le_antisymm
    · obtain ⟨xold, hxold⟩ := exists_min_objective a b c t
      let x01 : Fin (n + 2) → Bool := fun u =>
        if hu : u.val < n then xold ⟨u.val, hu⟩ else if u.val = n then false else true
      have hle := f_le_objective a' b' c' x01 t
      have hx01_val : objective a' b' c' x01 t = objective a b c xold t + (M * t + (-M * (Δ / 2))) := by
        have hex := hobj_expand x01 t
        have hrestr : (fun i : Fin n => x01 (emb i)) = xold := by
          ext i; dsimp only [x01, emb]; rw [dif_pos i.isLt]
        have hw0 : x01 idxW = false := by
          dsimp only [x01, idxW]; rw [dif_neg (by omega), if_pos rfl]
        have hz1 : x01 idxZ = true := by
          dsimp only [x01, idxZ]; rw [dif_neg (by omega), if_neg (by omega)]
        rw [hex, hrestr, hw0, hz1]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one, one_mul]
        have hcancel : (∑ i : Fin n, (if 0 ≤ b i then 0 else -Δ * b i) * (if xold i then 1 else 0)) +
            (∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0)) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => by split_ifs <;> ring
        linarith
      rw [hxold, ← hx01_val]
      exact hle
    · obtain ⟨x, hx⟩ := exists_min_objective a' b' c' t
      rw [hx, hobj_expand x t]
      let xold : Fin n → Bool := fun i => x (emb i)
      have hfold : f a b c t ≤ objective a b c xold t := f_le_objective a b c xold t
      have hw_term : 0 ≤ (M * (Δ / 2) + (-M) * t) * (if x idxW then 1 else 0) +
          (if x idxW then 1 else 0) *
            ∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0) := by
        cases x idxW
        · simp
        · simp only [↓reduceIte, mul_one, one_mul]
          have hb1 := hsum_pos_bound xold
          have hM1 : M ≤ M * (Δ / 2) + (-M) * t := by nlinarith
          dsimp only [M] at hM1 ⊢
          linarith
      have hz_term : -M * (Δ / 2) + M * t +
            (∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0)) ≤
          (-M * (Δ / 2) + M * t) * (if x idxZ then 1 else 0) +
            (if x idxZ then 1 else 0) *
              ∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0) := by
        cases x idxZ
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]
          have hb1 := hsum_neg_nonpos xold
          nlinarith
        · simp only [↓reduceIte, mul_one, one_mul, le_refl]
      have hcancel : (∑ i : Fin n, (if 0 ≤ b i then 0 else -Δ * b i) * (if xold i then 1 else 0)) +
          (∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => by split_ifs <;> ring
      linarith
  -- Interval 2: t ∈ Ioo Δ (Δ + R) -> f'(t) = f(t - Δ) + (-M * t + M * (Δ / 2))
  have hf_right : ∀ t ∈ Set.Ioo Δ (Δ + R),
      f a' b' c' t = f a b c (t - Δ) + ((-M) * t + M * (Δ / 2)) := by
    intro t ht
    have ht_gap : 1 ≤ t - Δ / 2 := by dsimp only [Δ]; linarith [ht.1]
    have hshift : ∀ (xold : Fin n → Bool),
        objective a b c xold (t - Δ) =
          objective a b c xold t
          + (∑ i : Fin n, (if 0 ≤ b i then 0 else -Δ * b i) * (if xold i then 1 else 0))
          + (∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0)) := fun xold => by
      dsimp only [objective]
      have hsum : (∑ i : Fin n, (a i + b i * (t - Δ)) * (if xold i then 1 else 0)) =
          (∑ i : Fin n, (a i + b i * t) * (if xold i then 1 else 0))
          + (∑ i : Fin n, (if 0 ≤ b i then 0 else -Δ * b i) * (if xold i then 1 else 0))
          + (∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      linarith
    apply le_antisymm
    · obtain ⟨xold, hxold⟩ := exists_min_objective a b c (t - Δ)
      let x10 : Fin (n + 2) → Bool := fun u =>
        if hu : u.val < n then xold ⟨u.val, hu⟩ else if u.val = n then true else false
      have hle := f_le_objective a' b' c' x10 t
      have hx10_val : objective a' b' c' x10 t =
          objective a b c xold (t - Δ) + ((-M) * t + M * (Δ / 2)) := by
        have hex := hobj_expand x10 t
        have hrestr : (fun i : Fin n => x10 (emb i)) = xold := by
          ext i; dsimp only [x10, emb]; rw [dif_pos i.isLt]
        have hw1 : x10 idxW = true := by
          dsimp only [x10, idxW]; rw [dif_neg (by omega), if_pos rfl]
        have hz0 : x10 idxZ = false := by
          dsimp only [x10, idxZ]; rw [dif_neg (by omega), if_neg (by omega)]
        rw [hex, hrestr, hw1, hz0]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one, one_mul]
        linarith [hshift xold]
      rw [hxold, ← hx10_val]
      exact hle
    · obtain ⟨x, hx⟩ := exists_min_objective a' b' c' t
      rw [hx, hobj_expand x t]
      let xold : Fin n → Bool := fun i => x (emb i)
      have hfold : f a b c (t - Δ) ≤ objective a b c xold (t - Δ) := f_le_objective a b c xold (t - Δ)
      have hw_term : M * (Δ / 2) + (-M) * t +
            (∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0)) ≤
          (M * (Δ / 2) + (-M) * t) * (if x idxW then 1 else 0) +
            (if x idxW then 1 else 0) *
              ∑ i : Fin n, (if 0 ≤ b i then -Δ * b i else 0) * (if xold i then 1 else 0) := by
        cases x idxW
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]
          have hb1 := hsum_pos_nonpos xold
          nlinarith
        · simp only [↓reduceIte, mul_one, one_mul, le_refl]
      have hz_term : 0 ≤ (-M * (Δ / 2) + M * t) * (if x idxZ then 1 else 0) +
          (if x idxZ then 1 else 0) *
            ∑ i : Fin n, (if 0 ≤ b i then 0 else Δ * b i) * (if xold i then 1 else 0) := by
        cases x idxZ
        · simp
        · simp only [↓reduceIte, mul_one, one_mul]
          have hb1 := hsum_neg_bound xold
          have hM1 : M ≤ -M * (Δ / 2) + M * t := by nlinarith
          dsimp only [M] at hM1 ⊢
          linarith
      linarith [hshift xold]
  let S2 : Finset ℝ := S.image (· + Δ)
  have hdisj : Disjoint S S2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp ht2
    have h1 := (hS t ht1).1
    have h2 := (hS s hs).1
    dsimp only [Δ] at hs_eq
    linarith
  have hS2_card : S2.card = S.card :=
    Finset.card_image_of_injective S (fun x y h => by linarith)
  refine ⟨a', b', c', Δ + R, S ∪ S2, by linarith, hc', hc'diag, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hS2_card]; ring
  · intro t ht
    rcases Finset.mem_union.mp ht with ht1 | ht2
    · have ⟨ht_ioo, ht_bp⟩ := hS t ht1
      refine ⟨⟨ht_ioo.1, by linarith [ht_ioo.2]⟩, ?_⟩
      exact not_differentiableAt_of_eqOn_Ioo ht_ioo (fun u hu => (hf_left u hu).symm)
        (not_differentiableAt_add_affine ht_bp)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht2
      have ⟨hs_ioo, hs_bp⟩ := hS s hs
      have hmem_r : s + Δ ∈ Set.Ioo Δ (Δ + R) := ⟨by linarith [hs_ioo.1], by linarith [hs_ioo.2]⟩
      refine ⟨⟨by linarith [hs_ioo.1], by linarith [hs_ioo.2]⟩, ?_⟩
      exact not_differentiableAt_of_eqOn_Ioo hmem_r (fun u hu => (hf_right u hu).symm)
        (not_differentiableAt_add_affine (not_differentiableAt_comp_sub hs_bp))

private lemma exp_breakpoints (k : ℕ) :
    ∃ (a b : Fin (2 * k + 1) → ℝ) (c : Fin (2 * k + 1) → Fin (2 * k + 1) → ℝ)
      (R : ℝ) (S : Finset ℝ),
      0 < R ∧ (∀ i j, c i j ≤ 0) ∧ (∀ i, c i i = 0) ∧
      S.card = 2 ^ k ∧ ∀ t ∈ S, t ∈ Set.Ioo 0 R ∧ t ∈ breakpoints a b c := by
  induction k with
  | zero =>
    simpa using base_instance
  | succ k ih =>
    obtain ⟨a, b, c, R, S, hR, hc, hcdiag, hcard, hS⟩ := ih
    obtain ⟨a', b', c', R', S', hR', hc', hc'diag, hcard', hS'⟩ :=
      double_step a b c R S hR hc hcdiag hS
    have hdim : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    refine ⟨a' ∘ Fin.cast hdim.symm, b' ∘ Fin.cast hdim.symm,
      fun i j => c' (Fin.cast hdim.symm i) (Fin.cast hdim.symm j),
      R', S', hR', fun i j => hc' _ _, fun i => hc'diag _, by rw [hcard', hcard, pow_succ'], ?_⟩
    intro t ht
    have ⟨ht_ioo, ht_bp⟩ := hS' t ht
    refine ⟨ht_ioo, ?_⟩
    have hf_eq : f (a' ∘ Fin.cast hdim.symm) (b' ∘ Fin.cast hdim.symm)
        (fun i j => c' (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)) = f a' b' c' := by
      ext u
      let e : (Fin (2 * (k + 1) + 1) → Bool) ≃ (Fin (2 * k + 1 + 2) → Bool) :=
        Equiv.arrowCongr (Fin.castOrderIso hdim.symm).toEquiv (Equiv.refl Bool)
      have hobj_e : ∀ x, objective (a' ∘ Fin.cast hdim.symm) (b' ∘ Fin.cast hdim.symm)
          (fun i j => c' (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)) x u =
          objective a' b' c' (e x) u := fun x => by
        dsimp only [objective, e, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
        congr 1
        · exact Fintype.sum_equiv (Fin.castOrderIso hdim.symm).toEquiv _ _ fun i => by simp
        · exact Fintype.sum_equiv (Fin.castOrderIso hdim.symm).toEquiv _ _ fun i =>
            Fintype.sum_equiv (Fin.castOrderIso hdim.symm).toEquiv _ _ fun j => by simp
      apply le_antisymm
      · obtain ⟨y, hy⟩ := exists_min_objective a' b' c' u
        rw [hy, ← Equiv.apply_symm_apply e y, ← hobj_e (e.symm y)]
        exact f_le_objective _ _ _ (e.symm y) u
      · obtain ⟨x, hx⟩ := exists_min_objective (a' ∘ Fin.cast hdim.symm) (b' ∘ Fin.cast hdim.symm)
          (fun i j => c' (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)) u
        rw [hx, hobj_e x]
        exact f_le_objective a' b' c' (e x) u
    change ¬ DifferentiableAt ℝ (f _ _ _) t
    rwa [hf_eq]

private lemma degree3_reduction {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (R : ℝ) (S : Finset ℝ) (hR : 0 < R) (hc : ∀ i j, c i j ≤ 0) (hcdiag : ∀ i, c i i = 0)
    (hS : ∀ t ∈ S, t ∈ Set.Ioo 0 R ∧ t ∈ breakpoints a b c) :
    ∃ (a₂ b₂ : Fin (n * n) → ℝ) (c₂ : Fin (n * n) → Fin (n * n) → ℝ),
      (∀ u v, c₂ u v ≤ 0) ∧
      (∀ u, {v : Fin (n * n) | c₂ u v ≠ 0 ∨ c₂ v u ≠ 0}.ncard ≤ 3) ∧
      (S.card : ℕ∞) ≤ (breakpoints a₂ b₂ c₂).encard := by
  let M : ℝ := (∑ i : Fin n, (|a i| + |b i| * R)) + (∑ i : Fin n, ∑ j : Fin n, |c i j|) + 1
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : 0 ≤ ∑ i : Fin n, (|a i| + |b i| * R) :=
      Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_of_lt hR))
    have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |c i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let aP : Fin n × Fin n → ℝ := fun p =>
    (if p.2.val = 0 then a p.1 else 0) +
    (if p.2.val + 1 < n then M else 0) +
    (if 0 < p.2.val then M else 0)
  let bP : Fin n × Fin n → ℝ := fun p => if p.2.val = 0 then b p.1 else 0
  let cP : Fin n × Fin n → Fin n × Fin n → ℝ := fun p q =>
    if p.1 = q.1 ∧ q.2.val = p.2.val + 1 then -2 * M
    else if p.1 ≠ p.2 ∧ q.1 = p.2 ∧ q.2 = p.1 then c p.1 p.2
    else 0
  let a₂ : Fin (n * n) → ℝ := fun u => aP (e.symm u)
  let b₂ : Fin (n * n) → ℝ := fun u => bP (e.symm u)
  let c₂ : Fin (n * n) → Fin (n * n) → ℝ := fun u v => cP (e.symm u) (e.symm v)
  have hc₂ : ∀ u v, c₂ u v ≤ 0 := fun u v => by
    dsimp only [c₂, cP]
    split_ifs
    · linarith
    · exact hc _ _
    · exact le_rfl
  have hdeg : ∀ u, {v : Fin (n * n) | c₂ u v ≠ 0 ∨ c₂ v u ≠ 0}.ncard ≤ 3 := by
    intro u
    let p := e.symm u
    let T : Finset (Fin (n * n)) :=
      (if h : p.2.val + 1 < n then {e (p.1, ⟨p.2.val + 1, h⟩)} else ∅) ∪
      (if h : 0 < p.2.val then {e (p.1, ⟨p.2.val - 1, by omega⟩)} else ∅) ∪
      {e (p.2, p.1)}
    have hsub : {v : Fin (n * n) | c₂ u v ≠ 0 ∨ c₂ v u ≠ 0} ⊆ (T : Set (Fin (n * n))) := by
      intro v hv
      change v ∈ T
      let q := e.symm v
      have hqv : v = e q := (e.apply_symm_apply v).symm
      rw [hqv]
      simp only [Set.mem_ofPred_eq, c₂, cP] at hv
      change (if p.1 = q.1 ∧ q.2.val = p.2.val + 1 then -2 * M
        else if p.1 ≠ p.2 ∧ q.1 = p.2 ∧ q.2 = p.1 then c p.1 p.2 else 0) ≠ 0 ∨
        (if q.1 = p.1 ∧ p.2.val = q.2.val + 1 then -2 * M
        else if q.1 ≠ q.2 ∧ p.1 = q.2 ∧ p.2 = q.1 then c q.1 q.2 else 0) ≠ 0 at hv
      rcases hv with h1 | h2
      · by_cases hchain : p.1 = q.1 ∧ q.2.val = p.2.val + 1
        · have hlt : p.2.val + 1 < n := by omega
          have hqeq : q = (p.1, ⟨p.2.val + 1, hlt⟩) :=
            Prod.ext hchain.1.symm (Fin.ext hchain.2)
          dsimp only [T]
          rw [hqeq, Finset.mem_union, Finset.mem_union, dif_pos hlt]
          exact Or.inl (Or.inl (Finset.mem_singleton_self _))
        · rw [if_neg hchain] at h1
          by_cases hcross : p.1 ≠ p.2 ∧ q.1 = p.2 ∧ q.2 = p.1
          · have hqeq : q = (p.2, p.1) := Prod.ext hcross.2.1 hcross.2.2
            dsimp only [T]
            rw [hqeq, Finset.mem_union]
            exact Or.inr (Finset.mem_singleton_self _)
          · rw [if_neg hcross] at h1; exact absurd rfl h1
      · by_cases hchain : q.1 = p.1 ∧ p.2.val = q.2.val + 1
        · have hpos : 0 < p.2.val := by omega
          have hqeq : q = (p.1, ⟨p.2.val - 1, by omega⟩) :=
            Prod.ext hchain.1 (Fin.ext (by dsimp only; omega))
          dsimp only [T]
          rw [hqeq, Finset.mem_union, Finset.mem_union, dif_pos hpos]
          exact Or.inl (Or.inr (Finset.mem_singleton_self _))
        · rw [if_neg hchain] at h2
          by_cases hcross : q.1 ≠ q.2 ∧ p.1 = q.2 ∧ p.2 = q.1
          · have hqeq : q = (p.2, p.1) := Prod.ext hcross.2.2.symm hcross.2.1.symm
            dsimp only [T]
            rw [hqeq, Finset.mem_union]
            exact Or.inr (Finset.mem_singleton_self _)
          · rw [if_neg hcross] at h2; exact absurd rfl h2
    have hT_card : T.card ≤ 3 := by
      dsimp only [T]
      have h1 : (if h : p.2.val + 1 < n then ({e (p.1, ⟨p.2.val + 1, h⟩)} : Finset _) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have h2 : (if h : 0 < p.2.val then ({e (p.1, ⟨p.2.val - 1, by omega⟩)} : Finset _) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have h3 := Finset.card_union_le
        (if h : p.2.val + 1 < n then ({e (p.1, ⟨p.2.val + 1, h⟩)} : Finset _) else ∅)
        (if h : 0 < p.2.val then ({e (p.1, ⟨p.2.val - 1, by omega⟩)} : Finset _) else ∅)
      have h4 := Finset.card_union_le
        ((if h : p.2.val + 1 < n then ({e (p.1, ⟨p.2.val + 1, h⟩)} : Finset _) else ∅) ∪
         (if h : 0 < p.2.val then ({e (p.1, ⟨p.2.val - 1, by omega⟩)} : Finset _) else ∅))
        ({e (p.2, p.1)} : Finset _)
      simp only [Finset.card_singleton] at h4
      omega
    calc {v : Fin (n * n) | c₂ u v ≠ 0 ∨ c₂ v u ≠ 0}.ncard
        ≤ (T : Set (Fin (n * n))).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ 3 := hT_card
  -- Compute objective₂ on Fin n × Fin n
  have hobj_equiv : ∀ (y : Fin (n * n) → Bool) (t : ℝ),
      let yP : Fin n × Fin n → Bool := fun p => y (e p)
      let pen : ℝ := ∑ i : Fin n, ∑ j : Fin n,
        if hj : j.val + 1 < n then
          M * ((if yP (i, j) then 1 else 0) + (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) -
            2 * (if yP (i, j) then 1 else 0) * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0))
        else 0
      objective a₂ b₂ c₂ y t =
        (∑ i : Fin n, (a i + b i * t) * (if yP (i, ⟨0, hn⟩) then 1 else 0)) +
        (∑ i : Fin n, ∑ j : Fin n, c i j * (if yP (i, j) then 1 else 0) * (if yP (j, i) then 1 else 0)) +
        pen := by
    intro y t yP pen
    dsimp only [objective]
    have hlin : (∑ u : Fin (n * n), (a₂ u + b₂ u * t) * (if y u then 1 else 0)) =
        (∑ i : Fin n, (a i + b i * t) * (if yP (i, ⟨0, hn⟩) then 1 else 0)) +
        (∑ i : Fin n, ∑ j : Fin n,
          ((if j.val + 1 < n then M else 0) + (if 0 < j.val then M else 0)) *
            (if yP (i, j) then 1 else 0)) := by
      rw [← Fintype.sum_equiv e (fun p => (aP p + bP p * t) * (if yP p then 1 else 0)) _ (fun p => by
        simp [a₂, b₂, yP])]
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ i : Fin n,
          ∑ j : Fin n, (aP (i, j) + bP (i, j) * t) * (if yP (i, j) then 1 else 0) =
            (a i + b i * t) * (if yP (i, ⟨0, hn⟩) then 1 else 0) +
            ∑ j : Fin n, ((if j.val + 1 < n then M else 0) + (if 0 < j.val then M else 0)) *
              (if yP (i, j) then 1 else 0) := fun i => by
        have h0 : (a i + b i * t) * (if yP (i, ⟨0, hn⟩) then 1 else 0) =
            ∑ j : Fin n, (if j.val = 0 then a i + b i * t else 0) * (if yP (i, j) then 1 else 0) := by
          rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
          · simp
          · intro j _ hj
            have hne : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [aP, bP]; split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
    have hquad : (∑ u : Fin (n * n), ∑ v : Fin (n * n),
          c₂ u v * (if y u then 1 else 0) * (if y v then 1 else 0)) =
        (∑ i : Fin n, ∑ j : Fin n, c i j * (if yP (i, j) then 1 else 0) * (if yP (j, i) then 1 else 0)) +
        (∑ i : Fin n, ∑ j : Fin n,
          if hj : j.val + 1 < n then
            (-2 * M) * (if yP (i, j) then 1 else 0) * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0)
          else 0) := by
      rw [← Fintype.sum_equiv e (fun p => ∑ q : Fin n × Fin n,
          cP p q * (if yP p then 1 else 0) * (if yP q then 1 else 0)) _ (fun p => by
        refine Fintype.sum_equiv e (fun q => cP p q * (if yP p then 1 else 0) * (if yP q then 1 else 0)) _
          (fun q => by simp [c₂, yP]))]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i j : Fin n,
          ∑ q : Fin n × Fin n, cP (i, j) q * (if yP (i, j) then 1 else 0) * (if yP q then 1 else 0) =
            c i j * (if yP (i, j) then 1 else 0) * (if yP (j, i) then 1 else 0) +
            if hj : j.val + 1 < n then
              (-2 * M) * (if yP (i, j) then 1 else 0) * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0)
            else 0 := fun i j => by
        by_cases hj : j.val + 1 < n
        · rw [dif_pos hj]
          let q1 : Fin n × Fin n := (i, ⟨j.val + 1, hj⟩)
          let q2 : Fin n × Fin n := (j, i)
          have hq12 : q1 ≠ q2 := by
            intro h
            have h1 : i = j := congrArg Prod.fst h
            have h2 : (⟨j.val + 1, hj⟩ : Fin n) = i := congrArg Prod.snd h
            have h1v : i.val = j.val := congrArg Fin.val h1
            have h2v : j.val + 1 = i.val := congrArg Fin.val h2
            omega
          have hzero : ∀ q : Fin n × Fin n, q ≠ q1 → q ≠ q2 →
              cP (i, j) q * (if yP (i, j) then 1 else 0) * (if yP q then 1 else 0) = 0 := fun q h1 h2 => by
            have hc0 : cP (i, j) q = 0 := by
              dsimp only [cP]
              rw [if_neg (fun h => h1 (Prod.ext h.1.symm (Fin.ext h.2))),
                if_neg (fun h => h2 (Prod.ext h.2.1 h.2.2))]
            simp [hc0]
          have hsum2 : ∑ q : Fin n × Fin n,
              cP (i, j) q * (if yP (i, j) then 1 else 0) * (if yP q then 1 else 0) =
              cP (i, j) q1 * (if yP (i, j) then 1 else 0) * (if yP q1 then 1 else 0) +
              cP (i, j) q2 * (if yP (i, j) then 1 else 0) * (if yP q2 then 1 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({q1, q2} : Finset _))]
            · rw [Finset.sum_pair hq12]
            · intro q _ hq
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              exact hzero q hq.1 hq.2
          rw [hsum2]
          have hcq1 : cP (i, j) q1 = -2 * M := by dsimp only [cP, q1]; rw [if_pos ⟨rfl, rfl⟩]
          have hcq2 : cP (i, j) q2 = c i j := by
            dsimp only [cP, q2]
            rw [if_neg (fun h => hq12 (Prod.ext h.1.symm (Fin.ext h.2)).symm)]
            by_cases hij : i = j
            · subst hij; simp [hcdiag]
            · rw [if_pos ⟨hij, rfl, rfl⟩]
          rw [hcq1, hcq2]; ring
        · rw [dif_neg hj, add_zero]
          let q2 : Fin n × Fin n := (j, i)
          rw [Finset.sum_eq_single q2]
          · have hcq2 : cP (i, j) q2 = c i j := by
              dsimp only [cP, q2]
              rw [if_neg (fun h => hj (by omega))]
              by_cases hij : i = j
              · subst hij; simp [hcdiag]
              · rw [if_pos ⟨hij, rfl, rfl⟩]
            rw [hcq2]
          · intro q _ hq
            have hc0 : cP (i, j) q = 0 := by
              dsimp only [cP]
              rw [if_neg (fun h => hj (by omega)), if_neg (fun h => hq (Prod.ext h.2.1 h.2.2))]
            simp [hc0]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_add_distrib]
    have hpen_shift : ∀ i : Fin n,
        ∑ j : Fin n, (if 0 < j.val then M else 0) * (if yP (i, j) then 1 else 0) =
        ∑ j : Fin n, if hj : j.val + 1 < n then M * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) else 0 := by
      intro i
      have h1 : ∀ j : Fin n, (if 0 < j.val then M else 0) * (if yP (i, j) then 1 else 0) =
          if 0 < j.val then M * (if yP (i, j) then 1 else 0) else 0 := fun j => by split_ifs <;> ring
      simp_rw [h1]
      have h2 : ∑ j : Fin n, (if 0 < j.val then M * (if yP (i, j) then 1 else 0) else 0) =
          ∑ k ∈ Finset.range (n - 1), M * (if yP (i, ⟨k + 1, by omega⟩) then 1 else 0) := by
        have hn' : n = (n - 1) + 1 := by omega
        have hfin : ∑ j : Fin n, (if 0 < j.val then M * (if yP (i, j) then 1 else 0) else 0) =
            ∑ j : Fin ((n - 1) + 1),
              (if 0 < j.val then M * (if yP (i, Fin.cast hn'.symm j) then 1 else 0) else 0) :=
          Fintype.sum_equiv (Fin.castOrderIso hn').toEquiv _ _ fun j => by simp
        rw [hfin, Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
          Nat.succ_pos]
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          if hk : k < n - 1 then M * (if yP (i, ⟨k + 1, by omega⟩) then 1 else 0) else 0)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [dif_pos (Finset.mem_range.mp hk)]
      have h3 : ∑ j : Fin n, (if hj : j.val + 1 < n then M * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) else 0) =
          ∑ k ∈ Finset.range (n - 1), M * (if yP (i, ⟨k + 1, by omega⟩) then 1 else 0) := by
        have hn' : n = (n - 1) + 1 := by omega
        have hfin : ∑ j : Fin n, (if hj : j.val + 1 < n then M * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) else 0) =
            ∑ j : Fin ((n - 1) + 1),
              (if hj : j.val + 1 < n then M * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) else 0) :=
          Fintype.sum_equiv (Fin.castOrderIso hn').toEquiv _ _ fun j => by simp
        rw [hfin, Fin.sum_univ_castSucc]
        simp only [Fin.val_last, show ¬ (n - 1 + 1 < n) by omega, ↓reduceDIte, add_zero,
          Fin.val_castSucc]
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          if hk : k + 1 < n then M * (if yP (i, ⟨k + 1, hk⟩) then 1 else 0) else 0)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n - 1 := Finset.mem_range.mp hk
        rw [dif_pos (by omega)]
      rw [h2, h3]
    have hpen_eq : (∑ i : Fin n, ∑ j : Fin n,
          ((if j.val + 1 < n then M else 0) + (if 0 < j.val then M else 0)) *
            (if yP (i, j) then 1 else 0)) +
        (∑ i : Fin n, ∑ j : Fin n,
          if hj : j.val + 1 < n then
            (-2 * M) * (if yP (i, j) then 1 else 0) * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0)
          else 0) = pen := by
      dsimp only [pen]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hadd1 : ∑ j : Fin n,
          ((if j.val + 1 < n then M else 0) + (if 0 < j.val then M else 0)) *
            (if yP (i, j) then 1 else 0) =
          (∑ j : Fin n, (if j.val + 1 < n then M else 0) * (if yP (i, j) then 1 else 0)) +
          (∑ j : Fin n, (if 0 < j.val then M else 0) * (if yP (i, j) then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => add_mul _ _ _
      rw [hadd1, hpen_shift i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hlin, hquad]
    linarith
  have hf_eq_on : ∀ t ∈ Set.Ioo 0 R, f a₂ b₂ c₂ t = f a b c t := by
    intro t ht
    apply le_antisymm
    · obtain ⟨x, hx⟩ := exists_min_objective a b c t
      let y : Fin (n * n) → Bool := fun u => x (e.symm u).1
      have hle := f_le_objective a₂ b₂ c₂ y t
      have hy_val : objective a₂ b₂ c₂ y t = objective a b c x t := by
        rw [hobj_equiv y t]
        have hyP : ∀ p : Fin n × Fin n, y (e p) = x p.1 := fun p => by
          dsimp only [y]; rw [Equiv.symm_apply_apply]
        simp_rw [hyP]
        have hpen0 : ∑ i : Fin n, ∑ j : Fin n,
            (if hj : j.val + 1 < n then
              M * ((if x i then 1 else 0) + (if x i then 1 else 0) -
                2 * (if x i then 1 else 0) * (if x i then 1 else 0))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs
          · cases x i <;> norm_num
          · rfl
        rw [hpen0, add_zero]
        rfl
      rw [hx, ← hy_val]; exact hle
    · obtain ⟨y, hy⟩ := exists_min_objective a₂ b₂ c₂ t
      let yP : Fin n × Fin n → Bool := fun p => y (e p)
      by_cases hconst : ∀ i j : Fin n, yP (i, j) = yP (i, ⟨0, hn⟩)
      · let x : Fin n → Bool := fun i => yP (i, ⟨0, hn⟩)
        have hval : objective a₂ b₂ c₂ y t = objective a b c x t := by
          rw [hobj_equiv y t]
          have h1 : ∀ i j : Fin n, y (e (i, j)) = x i := fun i j => hconst i j
          simp_rw [h1]
          have hpen0 : ∑ i : Fin n, ∑ j : Fin n,
              (if hj : j.val + 1 < n then
                M * ((if x i then 1 else 0) + (if x i then 1 else 0) -
                  2 * (if x i then 1 else 0) * (if x i then 1 else 0))
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            split_ifs
            · cases x i <;> norm_num
            · rfl
          rw [hpen0, add_zero]; rfl
        rw [hy, hval]
        exact f_le_objective a b c x t
      · -- Not constant on some chain -> penalty >= M, so objective₂ y t >= 1 > 0 >= f a b c t!
        push Not at hconst
        obtain ⟨i₀, j₀, hne⟩ := hconst
        have hex_step : ∃ j : Fin n, ∃ hj : j.val + 1 < n, yP (i₀, j) ≠ yP (i₀, ⟨j.val + 1, hj⟩) := by
          by_contra hall
          push Not at hall
          have hind : ∀ k (hk : k < n), yP (i₀, ⟨k, hk⟩) = yP (i₀, ⟨0, hn⟩) := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk
              have hk' : k < n := by omega
              rw [← hall ⟨k, hk'⟩ hk, ihk hk']
          exact hne (hind j₀.val j₀.isLt)
        obtain ⟨j₁, hj₁, hstep_ne⟩ := hex_step
        have hpen_nn : ∀ i j : Fin n,
            0 ≤ if hj : j.val + 1 < n then
              M * ((if yP (i, j) then 1 else 0) + (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) -
                2 * (if yP (i, j) then 1 else 0) * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0))
            else 0 := fun i j => by
          by_cases hj : j.val + 1 < n
          · rw [dif_pos hj]
            cases yP (i, j) <;> cases yP (i, ⟨j.val + 1, hj⟩) <;> norm_num <;> linarith
          · rw [dif_neg hj]
        have hpen_ge : M ≤ ∑ i : Fin n, ∑ j : Fin n,
            if hj : j.val + 1 < n then
              M * ((if yP (i, j) then 1 else 0) + (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0) -
                2 * (if yP (i, j) then 1 else 0) * (if yP (i, ⟨j.val + 1, hj⟩) then 1 else 0))
            else 0 := by
          have hsingle : M = if hj : j₁.val + 1 < n then
              M * ((if yP (i₀, j₁) then 1 else 0) + (if yP (i₀, ⟨j₁.val + 1, hj⟩) then 1 else 0) -
                2 * (if yP (i₀, j₁) then 1 else 0) * (if yP (i₀, ⟨j₁.val + 1, hj⟩) then 1 else 0))
            else 0 := by
            rw [dif_pos hj₁]
            cases h1 : yP (i₀, j₁) <;> cases h2 : yP (i₀, ⟨j₁.val + 1, hj₁⟩)
            · exact absurd (h1.trans h2.symm) hstep_ne
            · simp
            · simp
            · exact absurd (h1.trans h2.symm) hstep_ne
          rw [hsingle]
          have h1 := Finset.single_le_sum (fun j _ => hpen_nn i₀ j) (Finset.mem_univ j₁)
          have h2 := Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hpen_nn i j)
            (Finset.mem_univ i₀)
          exact le_trans h1 h2
        have hlin_lb : -(∑ i : Fin n, (|a i| + |b i| * R)) ≤
            ∑ i : Fin n, (a i + b i * t) * (if yP (i, ⟨0, hn⟩) then 1 else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          cases yP (i, ⟨0, hn⟩)
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
            have : 0 ≤ |a i| + |b i| * R :=
              add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_of_lt hR))
            linarith
          · simp only [↓reduceIte, mul_one]
            have h1 : -|a i| ≤ a i := neg_abs_le (a i)
            have h2 : -(|b i| * R) ≤ b i * t := by
              have hbt : -(|b i| * t) ≤ b i * t := by
                have := neg_abs_le (b i * t)
                rwa [abs_mul, abs_of_pos ht.1] at this
              have htr : |b i| * t ≤ |b i| * R :=
                mul_le_mul_of_nonneg_left (le_of_lt ht.2) (abs_nonneg _)
              linarith
            linarith
        have hquad_lb : -(∑ i : Fin n, ∑ j : Fin n, |c i j|) ≤
            ∑ i : Fin n, ∑ j : Fin n,
              c i j * (if yP (i, j) then 1 else 0) * (if yP (j, i) then 1 else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          cases yP (i, j) <;> cases yP (j, i) <;> simp <;> linarith [neg_abs_le (c i j), abs_nonneg (c i j)]
        have hy_ge : 1 ≤ objective a₂ b₂ c₂ y t := by
          rw [hobj_equiv y t]
          dsimp only [M] at hpen_ge
          linarith
        have hf_le0 : f a b c t ≤ 0 := by
          simpa [objective_false] using f_le_objective a b c (fun _ => false) t
        rw [hy]
        linarith
  refine ⟨a₂, b₂, c₂, hc₂, hdeg, ?_⟩
  have hsub : (S : Set ℝ) ⊆ breakpoints a₂ b₂ c₂ := by
    intro t ht
    have ⟨ht_ioo, ht_bp⟩ := hS t (Finset.mem_coe.mp ht)
    exact not_differentiableAt_of_eqOn_Ioo ht_ioo (fun u hu => (hf_eq_on u hu).symm) ht_bp
  calc (S.card : ℕ∞) = (S : Set ℝ).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ (breakpoints a₂ b₂ c₂).encard := Set.encard_le_encard hsub

private lemma w_disproof :
    ¬ ∃ p : Polynomial ℕ, ∀ (n K : ℕ) (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ),
      (∀ i j, c i j ≤ 0) →
      (∀ i, {j : Fin n | c i j ≠ 0 ∨ c j i ≠ 0}.ncard ≤ K) →
      (breakpoints a b c).encard < ((p.eval n * 2 ^ K : ℕ) : ℕ∞) := by
  rintro ⟨p, hp⟩
  let d : ℕ := p.natDegree
  let C : ℕ := ∑ i ∈ Finset.range (d + 1), p.coeff i
  have hp_bound : ∀ m : ℕ, 1 ≤ m → p.eval m ≤ C * m ^ d := by
    intro m hm
    rw [Polynomial.eval_eq_sum_range]
    dsimp only [C]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left (p.coeff i) (Nat.pow_le_pow_right hm hid)
  have htend : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ (2 * d)) / (2 : ℝ) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : (1 : ℝ) < 2)
  let B : ℝ := 8 * (C : ℝ) * (9 : ℝ) ^ d + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hev := (tendsto_order.mp htend).2 (1 / B) (div_pos one_pos hB_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₀, hk₀⟩ := hev
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hlt_real : ((k : ℝ) ^ (2 * d)) / (2 : ℝ) ^ k < 1 / B := hk₀ k (le_max_left _ _)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_gt : p.eval ((2 * k + 1) * (2 * k + 1)) * 2 ^ 3 ≤ 2 ^ k := by
    have hm1 : 1 ≤ (2 * k + 1) * (2 * k + 1) := by nlinarith
    have hm_le : (2 * k + 1) * (2 * k + 1) ≤ 9 * k ^ 2 := by nlinarith
    have hpe : p.eval ((2 * k + 1) * (2 * k + 1)) ≤ C * (9 * k ^ 2) ^ d :=
      le_trans (hp_bound _ hm1) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm_le d))
    have hmul_nat : C * (9 * k ^ 2) ^ d * 2 ^ 3 = 8 * C * 9 ^ d * k ^ (2 * d) := by
      rw [mul_pow, ← pow_mul]; ring
    have hnat_le : p.eval ((2 * k + 1) * (2 * k + 1)) * 2 ^ 3 ≤ 8 * C * 9 ^ d * k ^ (2 * d) := by
      rw [← hmul_nat]; exact Nat.mul_le_mul_right (2 ^ 3) hpe
    have hreal_gt : (8 * (C : ℝ) * (9 : ℝ) ^ d) * (k : ℝ) ^ (2 * d) < (2 : ℝ) ^ k := by
      have h1 : (k : ℝ) ^ (2 * d) * B < (2 : ℝ) ^ k := by
        have := (div_lt_div_iff₀ h2k_pos hB_pos).mp hlt_real
        linarith
      have h2 : (8 * (C : ℝ) * (9 : ℝ) ^ d) ≤ B := by dsimp only [B]; linarith
      have h3 : (8 * (C : ℝ) * (9 : ℝ) ^ d) * (k : ℝ) ^ (2 * d) ≤ B * (k : ℝ) ^ (2 * d) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have hnat_lt : 8 * C * 9 ^ d * k ^ (2 * d) < 2 ^ k := by exact_mod_cast hreal_gt
    omega
  obtain ⟨a, b, c, R, S, hR, hc, hcdiag, hScard, hS⟩ := exp_breakpoints k
  obtain ⟨a₂, b₂, c₂, hc₂, hdeg, hbp_ge⟩ := degree3_reduction (by omega) a b c R S hR hc hcdiag hS
  have hbp_lt := hp ((2 * k + 1) * (2 * k + 1)) 3 a₂ b₂ c₂ hc₂ hdeg
  rw [hScard] at hbp_ge
  have hle_coe : ((p.eval ((2 * k + 1) * (2 * k + 1)) * 2 ^ 3 : ℕ) : ℕ∞) ≤ ((2 ^ k : ℕ) : ℕ∞) := by
    exact_mod_cast hpow_gt
  exact not_lt_of_ge (le_trans hle_coe hbp_ge) hbp_lt

end OMA.S_mo_76075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76075.main) := OMA.S_mo_76075.w_disproof
