import OMAStatements.S_mo_198141
import Mathlib

open OMA.S_mo_198141

private lemma groupStartsAt_add_le {N : ℕ} {G : Finset (Fin N)} {π : Equiv.Perm (Fin N)} {a : ℕ}
    (hG : G.Nonempty) (h : GroupStartsAt G π a) : a + G.card ≤ N := by
  have hsub : G.image (fun x => (π x).val) ⊆ Finset.Ico a N := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact Finset.mem_Ico.mpr ⟨((h x).mp hx).1, (π x).isLt⟩
  have hinj : Function.Injective (fun x : Fin N => (π x).val) :=
    Fin.val_injective.comp π.injective
  have hcard : G.card ≤ N - a := by
    calc G.card = (G.image (fun x => (π x).val)).card := (Finset.card_image_of_injective G hinj).symm
      _ ≤ (Finset.Ico a N).card := Finset.card_le_card hsub
      _ = N - a := Nat.card_Ico a N
  have hpos : 0 < G.card := hG.card_pos
  omega

private lemma groupStartsAt_unique {N : ℕ} {G : Finset (Fin N)} {π : Equiv.Perm (Fin N)} {a b : ℕ}
    (hG : G.Nonempty) (ha : GroupStartsAt G π a) (hb : GroupStartsAt G π b) : a = b := by
  have haN : a + G.card ≤ N := groupStartsAt_add_le hG ha
  have hbN : b + G.card ≤ N := groupStartsAt_add_le hG hb
  have hpos : 0 < G.card := hG.card_pos
  have hab : b ≤ a := by
    let j : Fin N := ⟨a, by omega⟩
    have hj : π.symm j ∈ G := (ha (π.symm j)).mpr (by simp [j, hpos])
    have := ((hb (π.symm j)).mp hj).1
    simpa [j] using this
  have hba : a ≤ b := by
    let j : Fin N := ⟨b, by omega⟩
    have hj : π.symm j ∈ G := (hb (π.symm j)).mpr (by simp [j, hpos])
    have := ((ha (π.symm j)).mp hj).1
    simpa [j] using this
  omega

private lemma sum_cover_eq {N : ℕ} {G : Finset (Fin N)} {w : Equiv.Perm (Fin N) → ℝ}
    (hunif : ∀ x j : Fin N,
      (∑ π ∈ Finset.univ.filter (fun π => π x = j), w π) = 1 / (N : ℝ))
    (j : Fin N) :
    (∑ π ∈ Finset.univ.filter (fun π => π.symm j ∈ G), w π) = (G.card : ℝ) / (N : ℝ) := by
  have h1 : (∑ x ∈ G, ∑ π ∈ Finset.univ.filter (fun π => π x = j), w π) =
      (G.card : ℝ) / (N : ℝ) := by
    simp [hunif, div_eq_mul_inv]
  have h2 : (∑ x ∈ G, ∑ π ∈ Finset.univ.filter (fun π => π x = j), w π) =
      ∑ π ∈ Finset.univ.filter (fun π => π.symm j ∈ G), w π := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hiff : ∀ x : Fin N, (π x = j) ↔ (x = π.symm j) := fun x => (Equiv.eq_symm_apply π).symm
    simp_rw [hiff]
    by_cases hmem : π.symm j ∈ G
    · simp [hmem]
    · simp [hmem]
  linarith

private lemma sum_Ico_startProb_eq {N : ℕ} {G : Finset (Fin N)} {w : Equiv.Perm (Fin N) → ℝ}
    (hG : G.Nonempty)
    (hconsec : ∀ π, w π ≠ 0 → ∃ a : ℕ, GroupStartsAt G π a)
    (hunif : ∀ x j : Fin N,
      (∑ π ∈ Finset.univ.filter (fun π => π x = j), w π) = 1 / (N : ℝ))
    (j : ℕ) (hj : j < N) :
    (∑ a ∈ Finset.Ico (j + 1 - G.card) (j + 1),
      ∑ π ∈ Finset.univ.filter (fun π => GroupStartsAt G π a), w π) = (G.card : ℝ) / (N : ℝ) := by
  let jf : Fin N := ⟨j, hj⟩
  rw [← sum_cover_eq hunif jf]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hw : w π = 0
  · simp [hw]
  · rcases hconsec π hw with ⟨a₀, ha₀⟩
    have huniq : ∀ a, GroupStartsAt G π a ↔ a = a₀ := fun a =>
      ⟨fun ha => groupStartsAt_unique hG ha ha₀, fun h => h ▸ ha₀⟩
    simp_rw [huniq]
    have hmem_iff : (π.symm jf ∈ G) ↔ a₀ ∈ Finset.Ico (j + 1 - G.card) (j + 1) := by
      rw [ha₀ (π.symm jf), Equiv.apply_symm_apply, Finset.mem_Ico]
      change a₀ ≤ j ∧ j < a₀ + G.card ↔ j + 1 - G.card ≤ a₀ ∧ a₀ < j + 1
      omega
    by_cases hmem : a₀ ∈ Finset.Ico (j + 1 - G.card) (j + 1)
    · have hmem' : π.symm jf ∈ G := hmem_iff.mpr hmem
      simp [hmem, hmem']
    · have hmem' : π.symm jf ∉ G := mt hmem_iff.mp hmem
      simp [hmem, hmem']

private lemma startProb_formula {N s : ℕ} (hs : 0 < s) (q : ℕ → ℝ) (c : ℝ)
    (hsum : ∀ j < N, (∑ a ∈ Finset.Ico (j + 1 - s) (j + 1), q a) = c) :
    ∀ a < N, q a = if s ∣ a then c else 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro haN
    by_cases ha0 : a = 0
    · subst ha0
      have h0 := hsum 0 haN
      have hsub : 0 + 1 - s = 0 := by omega
      rw [hsub] at h0
      simpa using h0
    · by_cases has : a < s
      · have h1 := hsum a haN
        have h2 := hsum (a - 1) (by omega)
        have hsub1 : a + 1 - s = 0 := by omega
        have hsub2 : a - 1 + 1 - s = 0 := by omega
        have hadd2 : a - 1 + 1 = a := by omega
        rw [hsub1] at h1
        rw [hsub2, hadd2] at h2
        rw [Finset.sum_Ico_succ_top (Nat.zero_le a), h2] at h1
        have hqa : q a = 0 := by linarith
        have hndiv : ¬ (s ∣ a) := Nat.not_dvd_of_pos_of_lt (by omega) has
        simp [hqa, hndiv]
      · have h1 := hsum a haN
        have h2 := hsum (a - 1) (by omega)
        have hsub1 : a + 1 - s = a - s + 1 := by omega
        have hsub2 : a - 1 + 1 - s = a - s := by omega
        have hadd2 : a - 1 + 1 = a := by omega
        rw [hsub1] at h1
        rw [hsub2, hadd2] at h2
        have htop : (∑ i ∈ Finset.Ico (a - s) (a + 1), q i) =
            (∑ i ∈ Finset.Ico (a - s) a, q i) + q a :=
          Finset.sum_Ico_succ_top (by omega) q
        have hbot : (∑ i ∈ Finset.Ico (a - s) (a + 1), q i) =
            q (a - s) + ∑ i ∈ Finset.Ico (a - s + 1) (a + 1), q i :=
          Finset.sum_eq_sum_Ico_succ_bot (by omega) q
        have hper : q a = q (a - s) := by linarith
        rw [hper, ih (a - s) (by omega) (by omega)]
        have hdvd : (s ∣ a - s) ↔ (s ∣ a) := by
          have : a - s + s = a := Nat.sub_add_cancel (by omega)
          constructor
          · intro h
            rw [← this]
            exact dvd_add h (dvd_refl s)
          · intro h
            exact (Nat.dvd_add_iff_left (dvd_refl s)).mpr (by rwa [this])
        simp [hdvd]

theorem OMA.solution : type_of% @OMA.S_mo_198141.main := by
  intro N hN P w hfair G hG
  rcases hfair with ⟨_, _, hconsec, hunif⟩
  have hGne : G.Nonempty := P.nonempty_of_mem_parts hG
  have hs : 0 < G.card := hGne.card_pos
  have hconsecG : ∀ π, w π ≠ 0 → ∃ a : ℕ, GroupStartsAt G π a :=
    fun π hw => hconsec π hw G hG
  let q : ℕ → ℝ := fun a => ∑ π ∈ Finset.univ.filter (fun π => GroupStartsAt G π a), w π
  have hformula : ∀ a < N, q a = if G.card ∣ a then (G.card : ℝ) / (N : ℝ) else 0 :=
    startProb_formula hs q ((G.card : ℝ) / (N : ℝ))
      (fun j hj => sum_Ico_startProb_eq hGne hconsecG hunif j hj)
  refine ⟨?_, hformula⟩
  by_contra hndiv
  let a : ℕ := G.card * (N / G.card)
  have hmod_pos : 0 < N % G.card := Nat.pos_of_ne_zero (fun h => hndiv (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : N % G.card < G.card := Nat.mod_lt N hs
  have hdiv_add : a + N % G.card = N := Nat.div_add_mod N G.card
  have haN : a < N := by omega
  have hgt : N < a + G.card := by omega
  have hqa_pos : q a = (G.card : ℝ) / (N : ℝ) := by
    have h := hformula a haN
    simp only [a, dvd_mul_right, ↓reduceIte] at h
    exact h
  have hqa_zero : q a = 0 := by
    change (∑ π ∈ Finset.univ.filter (fun π => GroupStartsAt G π a), w π) = 0
    have hemp : Finset.univ.filter (fun π : Equiv.Perm (Fin N) => GroupStartsAt G π a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hstart
      have := groupStartsAt_add_le hGne hstart
      omega
    rw [hemp, Finset.sum_empty]
  have hpos : (0 : ℝ) < (G.card : ℝ) / (N : ℝ) := by positivity
  linarith
