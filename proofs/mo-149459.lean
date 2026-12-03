import OMAStatements.S_mo_149459

namespace Mo149459Proof

open OMA.S_mo_149459

/-! ### Part 2: Existence of a stable matching for threshold `n / 2` -/

private def GoodEdge {n : ℕ} (r : Profile n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ((r i) j).val + n / 2 < n - 1 ∧ ((r j) i).val + n / 2 < n - 1

private lemma GoodEdge.symm {n : ℕ} {r : Profile n} {i j : Fin n}
    (h : GoodEdge r i j) : GoodEdge r j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma exists_matching_on {n : ℕ} (r : Profile n) :
    ∀ k : ℕ, ∀ U : Finset (Fin n), U.card = k → Even k →
      ∃ m : Fin n → Fin n,
        (∀ i ∈ U, m i ∈ U ∧ m i ≠ i ∧ m (m i) = i) ∧
        (∀ i ∈ U, ∀ j ∈ U, GoodEdge r i j → GoodEdge r i (m i) ∨ GoodEdge r j (m j)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U hcard heven
    by_cases hU : U = ∅
    · subst hU
      exact ⟨id, by simp, by simp⟩
    · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      by_cases hgood : ∃ i ∈ U, ∃ j ∈ U, GoodEdge r i j
      · rcases hgood with ⟨i, hi, j, hj, hij⟩
        have hne_ij : i ≠ j := hij.1
        let U' : Finset (Fin n) := (U.erase i).erase j
        have hj' : j ∈ U.erase i := Finset.mem_erase.mpr ⟨hne_ij.symm, hj⟩
        have hcard1 : (U.erase i).card + 1 = U.card := Finset.card_erase_add_one hi
        have hcard2 : U'.card + 1 = (U.erase i).card := Finset.card_erase_add_one hj'
        have hlt : U'.card < k := by omega
        have heven' : Even U'.card := by
          rcases heven with ⟨c, hc⟩
          exact ⟨c - 1, by omega⟩
        rcases ih U'.card hlt U' rfl heven' with ⟨m', hm'1, hm'2⟩
        let m : Fin n → Fin n := fun x => if x = i then j else if x = j then i else m' x
        refine ⟨m, ?_, ?_⟩
        · intro x hx
          by_cases hxi : x = i
          · subst hxi
            simp [m, hj, hne_ij.symm]
          · by_cases hxj : x = j
            · subst hxj
              simp [m, hi, hne_ij, hne_ij.symm]
            · have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩
              have hmx' := hm'1 x hx'
              have hmx'_ne_j : m' x ≠ j := (Finset.mem_erase.mp hmx'.1).1
              have hmx'_ne_i : m' x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmx'.1).2).1
              have hmx'_U : m' x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hmx'.1).2).2
              simp [m, hxi, hxj, hmx'_ne_i, hmx'_ne_j, hmx'_U, hmx'.2.1, hmx'.2.2]
        · intro x hx y hy hxy
          by_cases hxi : x = i
          · subst hxi
            left
            simpa [m] using hij
          · by_cases hxj : x = j
            · subst hxj
              left
              simpa [m, hne_ij.symm] using hij.symm
            · by_cases hyi : y = i
              · subst hyi
                right
                simpa [m] using hij
              · by_cases hyj : y = j
                · subst hyj
                  right
                  simpa [m, hne_ij.symm] using hij.symm
                · have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩
                  have hy' : y ∈ U' := Finset.mem_erase.mpr ⟨hyj, Finset.mem_erase.mpr ⟨hyi, hy⟩⟩
                  simpa [m, hxi, hxj, hyi, hyj] using hm'2 x hx' y hy' hxy
      · push Not at hgood
        rcases hne with ⟨i, hi⟩
        have hcard1 : (U.erase i).card + 1 = U.card := Finset.card_erase_add_one hi
        have hpos : 0 < (U.erase i).card := by
          rcases heven with ⟨c, hc⟩
          have : 0 < U.card := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        rcases Finset.card_pos.mp hpos with ⟨j, hj'⟩
        have hne_ij : i ≠ j := (Finset.mem_erase.mp hj').1.symm
        have hj : j ∈ U := (Finset.mem_erase.mp hj').2
        let U' : Finset (Fin n) := (U.erase i).erase j
        have hcard2 : U'.card + 1 = (U.erase i).card := Finset.card_erase_add_one hj'
        have hlt : U'.card < k := by omega
        have heven' : Even U'.card := by
          rcases heven with ⟨c, hc⟩
          exact ⟨c - 1, by omega⟩
        rcases ih U'.card hlt U' rfl heven' with ⟨m', hm'1, _⟩
        let m : Fin n → Fin n := fun x => if x = i then j else if x = j then i else m' x
        refine ⟨m, ?_, ?_⟩
        · intro x hx
          by_cases hxi : x = i
          · subst hxi
            simp [m, hj, hne_ij.symm]
          · by_cases hxj : x = j
            · subst hxj
              simp [m, hi, hne_ij, hne_ij.symm]
            · have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩
              have hmx' := hm'1 x hx'
              have hmx'_ne_j : m' x ≠ j := (Finset.mem_erase.mp hmx'.1).1
              have hmx'_ne_i : m' x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmx'.1).2).1
              have hmx'_U : m' x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hmx'.1).2).2
              simp [m, hxi, hxj, hmx'_ne_i, hmx'_ne_j, hmx'_U, hmx'.2.1, hmx'.2.2]
        · intro x hx y hy hxy
          exact absurd hxy (hgood x hx y hy)

private lemma clause2 :
    ∀ n : ℕ, Even n → ∀ r : Profile n, Valid r → ∃ m, Stable r (n / 2) m := by
  intro n hn r hvalid
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
  rcases exists_matching_on r n Finset.univ huniv hn with ⟨m, hm1, hm2⟩
  refine ⟨m, ?_, ?_⟩
  · intro i
    exact (hm1 i (Finset.mem_univ i)).2
  · intro i j hij _ hblock
    rcases hblock with ⟨hi_le, hj_le⟩
    have hmi_ne : m i ≠ i := (hm1 i (Finset.mem_univ i)).2.1
    have hmj_ne : m j ≠ j := (hm1 j (Finset.mem_univ j)).2.1
    have hri_ne : ((r i) (m i)).val ≠ ((r i) i).val := by
      intro hval
      exact hmi_ne ((r i).injective (Fin.ext hval))
    have hrj_ne : ((r j) (m j)).val ≠ ((r j) j).val := by
      intro hval
      exact hmj_ne ((r j).injective (Fin.ext hval))
    have hri_lt : ((r i) (m i)).val < n - 1 := by
      have h1 := hvalid i
      have h2 := ((r i) (m i)).isLt
      omega
    have hrj_lt : ((r j) (m j)).val < n - 1 := by
      have h1 := hvalid j
      have h2 := ((r j) (m j)).isLt
      omega
    have hgood : GoodEdge r i j := ⟨hij, by omega, by omega⟩
    rcases hm2 i (Finset.mem_univ i) j (Finset.mem_univ j) hgood with hgi | hgj
    · have h1 := hgi.2.1
      rcases hn with ⟨c, hc⟩
      omega
    · have h1 := hgj.2.1
      rcases hn with ⟨c, hc⟩
      omega

/-! ### Part 1: Non-existence of a stable matching for `8 * t ≤ n + 2` -/

private def circDist (M x y : ℕ) : ℕ :=
  if x ≤ y then y - x else y + M - x

private lemma circDist_lt {M x y : ℕ} (hx : x < M) (hy : y < M) (hne : x ≠ y) :
    1 ≤ circDist M x y ∧ circDist M x y < M := by
  unfold circDist
  split_ifs <;> omega

private lemma circDist_inj {M x y₁ y₂ : ℕ} (hx : x < M) (hy₁ : y₁ < M) (hy₂ : y₂ < M)
    (heq : circDist M x y₁ = circDist M x y₂) : y₁ = y₂ := by
  unfold circDist at heq
  split_ifs at heq <;> omega

private lemma circDist_symm {M x y : ℕ} (hx : x < M) (hy : y < M) (hne : x ≠ y) :
    circDist M x y + circDist M y x = M := by
  unfold circDist
  split_ifs <;> omega

private lemma circDist_shift {M x₀ y z : ℕ} (hx₀ : x₀ < M) (hy : y < M) (hz : z < M)
    (hz_pos : 0 < circDist M x₀ z) (hlt : circDist M x₀ z < circDist M x₀ y) :
    circDist M y z = M - (circDist M x₀ y - circDist M x₀ z) := by
  unfold circDist at *
  split_ifs at * <;> omega

private def rowFun {n : ℕ} (M : ℕ) (hM : M < n) (x : Fin n) (hx : x.val < M) (y : Fin n) :
    Fin n :=
  if hyx : y = x then ⟨n - 1, by omega⟩
  else if hyM : y.val < M then
    ⟨circDist M x.val y.val - 1, by
      have hne : x.val ≠ y.val := fun h => hyx (Fin.ext h.symm)
      have := circDist_lt hx hyM hne
      omega⟩
  else ⟨y.val - 1, by omega⟩

private lemma rowFun_injective {n : ℕ} (M : ℕ) (hM : M < n) (x : Fin n) (hx : x.val < M) :
    Function.Injective (rowFun M hM x hx) := by
  intro y₁ y₂ h
  have hv := congrArg Fin.val h
  by_cases h1 : y₁ = x
  · by_cases h2 : y₂ = x
    · rw [h1, h2]
    · by_cases h3 : y₂.val < M
      · simp only [rowFun, dif_pos h1, dif_neg h2, dif_pos h3] at hv
        have hne : x.val ≠ y₂.val := fun heq => h2 (Fin.ext heq.symm)
        have := circDist_lt hx h3 hne
        omega
      · simp only [rowFun, dif_pos h1, dif_neg h2, dif_neg h3] at hv
        have := y₂.isLt
        omega
  · by_cases h4 : y₁.val < M
    · have hne₁ : x.val ≠ y₁.val := fun heq => h1 (Fin.ext heq.symm)
      have hd₁ := circDist_lt hx h4 hne₁
      by_cases h2 : y₂ = x
      · simp only [rowFun, dif_neg h1, dif_pos h4, dif_pos h2] at hv
        omega
      · by_cases h3 : y₂.val < M
        · simp only [rowFun, dif_neg h1, dif_pos h4, dif_neg h2, dif_pos h3] at hv
          have hne₂ : x.val ≠ y₂.val := fun heq => h2 (Fin.ext heq.symm)
          have hd₂ := circDist_lt hx h3 hne₂
          have heq : circDist M x.val y₁.val = circDist M x.val y₂.val := by omega
          exact Fin.ext (circDist_inj hx h4 h3 heq)
        · simp only [rowFun, dif_neg h1, dif_pos h4, dif_neg h2, dif_neg h3] at hv
          omega
    · by_cases h2 : y₂ = x
      · simp only [rowFun, dif_neg h1, dif_neg h4, dif_pos h2] at hv
        have := y₁.isLt
        omega
      · by_cases h3 : y₂.val < M
        · simp only [rowFun, dif_neg h1, dif_neg h4, dif_neg h2, dif_pos h3] at hv
          have hne₂ : x.val ≠ y₂.val := fun heq => h2 (Fin.ext heq.symm)
          have := circDist_lt hx h3 hne₂
          omega
        · simp only [rowFun, dif_neg h1, dif_neg h4, dif_neg h2, dif_neg h3] at hv
          exact Fin.ext (by omega)

private noncomputable def rowPerm {n : ℕ} (M : ℕ) (hM : M < n) (x : Fin n) (hx : x.val < M) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (rowFun M hM x hx)
    (Finite.injective_iff_bijective.mp (rowFun_injective M hM x hx))

private noncomputable def badProfile {n : ℕ} (M : ℕ) (hM : M < n) : Profile n :=
  fun x =>
    if hx : x.val < M then rowPerm M hM x hx
    else Equiv.swap x ⟨n - 1, by omega⟩

private lemma valid_badProfile {n : ℕ} (M : ℕ) (hM : M < n) : Valid (badProfile M hM) := by
  intro i
  unfold badProfile
  split_ifs with hi
  · change (rowFun M hM i hi i).val + 1 = n
    simp [rowFun]
    omega
  · simp [Equiv.swap_apply_left]
    omega

private lemma badProfile_lt_lt {n : ℕ} {M : ℕ} (hM : M < n) {x y : Fin n}
    (hx : x.val < M) (hy : y.val < M) (hyx : y ≠ x) :
    ((badProfile M hM x) y).val = circDist M x.val y.val - 1 := by
  unfold badProfile
  rw [dif_pos hx]
  change (rowFun M hM x hx y).val = _
  simp [rowFun, hyx, hy]

private lemma badProfile_lt_ge {n : ℕ} {M : ℕ} (hM : M < n) {x y : Fin n}
    (hx : x.val < M) (hy : M ≤ y.val) :
    ((badProfile M hM x) y).val = y.val - 1 := by
  have hyx : y ≠ x := fun h => by omega
  have hnot : ¬ y.val < M := by omega
  unfold badProfile
  rw [dif_pos hx]
  change (rowFun M hM x hx y).val = _
  simp [rowFun, hyx, hnot]

private lemma even_card_of_involution {α : Type*} [DecidableEq α] (m : α → α)
    (hfp : ∀ x, m x ≠ x) (hinv : ∀ x, m (m x) = x) :
    ∀ k : ℕ, ∀ A : Finset α, A.card = k → (∀ x ∈ A, m x ∈ A) → Even k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A hcard hclosed
    by_cases hA : A = ∅
    · subst hA
      rw [← hcard]
      exact ⟨0, by simp⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨x, hx⟩
      have hmx : m x ∈ A := hclosed x hx
      have hne : m x ≠ x := hfp x
      let A' : Finset α := (A.erase x).erase (m x)
      have hmx' : m x ∈ A.erase x := Finset.mem_erase.mpr ⟨hne, hmx⟩
      have hcard1 : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hx
      have hcard2 : A'.card + 1 = (A.erase x).card := Finset.card_erase_add_one hmx'
      have hlt : A'.card < k := by omega
      have hclosed' : ∀ y ∈ A', m y ∈ A' := by
        intro y hy
        have hy_ne_mx : y ≠ m x := (Finset.mem_erase.mp hy).1
        have hy_ex : y ∈ A.erase x := (Finset.mem_erase.mp hy).2
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy_ex).1
        have hy_A : y ∈ A := (Finset.mem_erase.mp hy_ex).2
        have hmy_A : m y ∈ A := hclosed y hy_A
        have hmy_ne_x : m y ≠ x := by
          intro h
          have : y = m x := by rw [← hinv y, h]
          exact hy_ne_mx this
        have hmy_ne_mx : m y ≠ m x := by
          intro h
          have : y = x := by rw [← hinv y, h, hinv x]
          exact hy_ne_x this
        exact Finset.mem_erase.mpr ⟨hmy_ne_mx, Finset.mem_erase.mpr ⟨hmy_ne_x, hmy_A⟩⟩
      rcases ih A'.card hlt A' rfl hclosed' with ⟨c, hc⟩
      exact ⟨c + 1, by omega⟩

private lemma clause1 :
    ∀ n t : ℕ, Even n → 1 ≤ t → 8 * t ≤ n + 2 →
      ∃ r : Profile n, Valid r ∧ ¬ ∃ m, Stable r t m := by
  intro n t _ ht hbound
  let M : ℕ := 4 * t - 1
  have hM : M < n := by omega
  refine ⟨badProfile M hM, valid_badProfile M hM, ?_⟩
  rintro ⟨m, ⟨hm_inv, hm_stab⟩⟩
  let C : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < M)
  have hC_card : C.card = M := by
    have hbij : (Finset.univ : Finset (Fin M)).card = C.card := by
      refine Finset.card_bij (fun k _ => ⟨k.val, by omega⟩) ?_ ?_ ?_
      · intro k _
        simp [C, k.isLt]
      · intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro y hy
        have hyM : y.val < M := (Finset.mem_filter.mp hy).2
        exact ⟨⟨y.val, hyM⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij.symm
  have hC_odd : ¬ Even C.card := by
    rintro ⟨c, hc⟩
    omega
  have hex : ∃ x₀ ∈ C, m x₀ ∉ C := by
    by_contra hall
    push Not at hall
    exact hC_odd (even_card_of_involution m (fun x => (hm_inv x).1) (fun x => (hm_inv x).2)
      C.card C rfl hall)
  rcases hex with ⟨x₀, hx₀C, hmx₀C⟩
  have hx₀M : x₀.val < M := (Finset.mem_filter.mp hx₀C).2
  have hmx₀M : M ≤ (m x₀).val := by
    by_contra hlt
    push Not at hlt
    exact hmx₀C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  let pos : Fin n → ℕ := fun y => circDist M x₀.val y.val
  let S : Finset (Fin n) := C.filter (fun y => t ≤ pos y ∧ pos y ≤ 3 * t - 1)
  have hS_card : S.card = 2 * t := by
    let g : (k : ℕ) → k < M → Fin n := fun k hk =>
      ⟨if x₀.val + k < M then x₀.val + k else x₀.val + k - M, by
        split_ifs <;> omega⟩
    have hg_pos : ∀ (k : ℕ) (hk : k < M), pos (g k hk) = k := by
      intro k hk
      simp only [pos, g, circDist]
      split_ifs <;> omega
    have hg_lt : ∀ (k : ℕ) (hk : k < M), (g k hk).val < M := by
      intro k hk
      simp only [g]
      split_ifs <;> omega
    have hbij : (Finset.Icc t (3 * t - 1)).card = S.card := by
      refine Finset.card_bij
        (fun k hk => g k (by have := Finset.mem_Icc.mp hk; omega)) ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hkM : k < M := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_lt k hkM⟩, ?_⟩
        rw [hg_pos k hkM]
        exact hk'
      · intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have h := congrArg pos hab
        rw [hg_pos a (by omega), hg_pos b (by omega)] at h
        exact h
      · intro y hy
        have hyC := (Finset.mem_filter.mp hy).1
        have hyM : y.val < M := (Finset.mem_filter.mp hyC).2
        have hyP := (Finset.mem_filter.mp hy).2
        refine ⟨pos y, Finset.mem_Icc.mpr hyP, ?_⟩
        apply Fin.ext
        simp only [g, pos, circDist]
        split_ifs <;> omega
    rw [← hbij, Nat.card_Icc]
    omega
  have hrank_bound : ∀ y ∈ S, ((badProfile M hM y) (m y)).val < 5 * t - 2 - pos y := by
    intro y hy
    have hyC := (Finset.mem_filter.mp hy).1
    have hyM : y.val < M := (Finset.mem_filter.mp hyC).2
    have hyP := (Finset.mem_filter.mp hy).2
    have hne_yx : y ≠ x₀ := by
      intro h
      have hpos0 : pos x₀ = 0 := by simp [pos, circDist]
      rw [h, hpos0] at hyP
      omega
    have hne_mxy : m x₀ ≠ y := by
      intro h
      rw [h] at hmx₀C
      exact hmx₀C hyC
    have hrx₀y : ((badProfile M hM x₀) y).val = pos y - 1 :=
      badProfile_lt_lt hM hx₀M hyM hne_yx
    have hrx₀m : ((badProfile M hM x₀) (m x₀)).val = (m x₀).val - 1 :=
      badProfile_lt_ge hM hx₀M hmx₀M
    have hfirst : ((badProfile M hM x₀) y).val + t ≤ ((badProfile M hM x₀) (m x₀)).val := by
      rw [hrx₀y, hrx₀m]
      omega
    have hnotblock := hm_stab x₀ y hne_yx.symm hne_mxy
    have hsecond : ((badProfile M hM y) (m y)).val < ((badProfile M hM y) x₀).val + t := by
      by_contra hge
      push Not at hge
      exact hnotblock ⟨hfirst, hge⟩
    have hryx₀ : ((badProfile M hM y) x₀).val = circDist M y.val x₀.val - 1 :=
      badProfile_lt_lt hM hyM hx₀M hne_yx.symm
    have hsymm : pos y + circDist M y.val x₀.val = M :=
      circDist_symm hx₀M hyM (fun h => hne_yx (Fin.ext h.symm))
    rw [hryx₀] at hsecond
    omega
  have hnot_both : ∀ a ∈ S, ∀ b ∈ S, m a = b → pos b < pos a → False := by
    intro a ha b hb hmab hlt
    have haC := (Finset.mem_filter.mp ha).1
    have haM : a.val < M := (Finset.mem_filter.mp haC).2
    have haP := (Finset.mem_filter.mp ha).2
    have hbC := (Finset.mem_filter.mp hb).1
    have hbM : b.val < M := (Finset.mem_filter.mp hbC).2
    have hbP := (Finset.mem_filter.mp hb).2
    have hne_ba : b ≠ a := by
      intro h
      subst h
      omega
    have hbound_a := hrank_bound a ha
    rw [hmab] at hbound_a
    have hrab : ((badProfile M hM a) b).val = circDist M a.val b.val - 1 :=
      badProfile_lt_lt hM haM hbM hne_ba
    have hpos_b_pos : 0 < circDist M x₀.val b.val := by
      change 0 < pos b
      omega
    have hshift : circDist M a.val b.val = M - (pos a - pos b) :=
      circDist_shift hx₀M haM hbM hpos_b_pos hlt
    rw [hrab, hshift] at hbound_a
    omega
  have hmaps : ∀ y ∈ S, m y ∈ (C.erase x₀) \ S := by
    intro y hy
    have hyC := (Finset.mem_filter.mp hy).1
    have hyM : y.val < M := (Finset.mem_filter.mp hyC).2
    have hyP := (Finset.mem_filter.mp hy).2
    have hbound_y := hrank_bound y hy
    have hmyM : (m y).val < M := by
      by_contra hge
      push Not at hge
      have hval := badProfile_lt_ge hM hyM hge
      rw [hval] at hbound_y
      omega
    have hmyC : m y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmyM⟩
    have hmy_ne_x₀ : m y ≠ x₀ := by
      intro h
      have : m x₀ = y := by rw [← h, (hm_inv y).2]
      rw [this] at hmx₀C
      exact hmx₀C hyC
    have hmy_not_S : m y ∉ S := by
      intro hmyS
      have hne : m y ≠ y := (hm_inv y).1
      have hpos_ne : pos (m y) ≠ pos y := by
        intro hpeq
        exact hne (Fin.ext (circDist_inj hx₀M hmyM hyM hpeq))
      rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
      · exact hnot_both y hy (m y) hmyS rfl hlt
      · exact hnot_both (m y) hmyS y hy (hm_inv y).2 hgt
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hmy_ne_x₀, hmyC⟩, hmy_not_S⟩
  have hcard_le : S.card ≤ ((C.erase x₀) \ S).card := by
    refine Finset.card_le_card_of_injOn m hmaps ?_
    intro a _ b _ hab
    have h1 := (hm_inv a).2
    have h2 := (hm_inv b).2
    rw [← h1, ← h2, hab]
  have hS_sub : S ⊆ C.erase x₀ := by
    intro y hy
    have hyC := (Finset.mem_filter.mp hy).1
    have hyP := (Finset.mem_filter.mp hy).2
    have hne : y ≠ x₀ := by
      intro h
      have hpos0 : pos x₀ = 0 := by simp [pos, circDist]
      rw [h, hpos0] at hyP
      omega
    exact Finset.mem_erase.mpr ⟨hne, hyC⟩
  have hsdiff_card : ((C.erase x₀) \ S).card + S.card = (C.erase x₀).card :=
    Finset.card_sdiff_add_card_eq_card hS_sub
  have herase_card : (C.erase x₀).card + 1 = C.card :=
    Finset.card_erase_add_one hx₀C
  omega

/-! ### Part 3: Correctness of the finite decision/witness algorithm -/

private lemma clause3 :
    ∀ (n t : ℕ) (r : Profile n) (m : Fin n → Fin n),
      m ∈ solutions r t ↔ Stable r t m := by
  intro n t r m
  simp [solutions]

end Mo149459Proof

theorem OMA.solution : type_of% @OMA.S_mo_149459.main :=
  ⟨Mo149459Proof.clause1, Mo149459Proof.clause2, Mo149459Proof.clause3⟩
