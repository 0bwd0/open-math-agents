import OMAStatements.S_arxiv_2004_01679

namespace OMA.S_arxiv_2004_01679

private noncomputable def inc {K : ℕ} (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  if h : k.val = 0 then w k else w k - w ⟨k.val - 1, by omega⟩

private lemma inc_nonneg {K : ℕ} {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hmono : Monotone w)
    (k : Fin K) : 0 ≤ inc w k := by
  unfold inc
  split_ifs with h
  · exact hw0 k
  · have hle : (⟨k.val - 1, by omega⟩ : Fin K) ≤ k := by
      show k.val - 1 ≤ k.val
      omega
    linarith [hmono hle]

private lemma sum_Iic_inc {K : ℕ} (w : Fin K → ℝ) (ℓ : Fin K) :
    ∑ k ∈ Finset.Iic ℓ, inc w k = w ℓ := by
  rcases ℓ with ⟨m, hm⟩
  induction m with
  | zero =>
    have hset : Finset.Iic (⟨0, hm⟩ : Fin K) = {⟨0, hm⟩} := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    rw [hset, Finset.sum_singleton, inc]
    simp
  | succ m ih =>
    have hm' : m < K := by omega
    have hset : Finset.Iic (⟨m + 1, hm⟩ : Fin K) =
        insert ⟨m + 1, hm⟩ (Finset.Iic ⟨m, hm'⟩) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
      omega
    have hnotmem : (⟨m + 1, hm⟩ : Fin K) ∉ Finset.Iic (⟨m, hm'⟩ : Fin K) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnotmem, ih hm', inc]
    simp

private lemma abel_sum {K : ℕ} (a w : Fin K → ℝ) :
    ∑ ℓ : Fin K, a ℓ * w ℓ = ∑ k : Fin K, (∑ ℓ ∈ Finset.Ici k, a ℓ) * inc w k := by
  calc
    ∑ ℓ : Fin K, a ℓ * w ℓ
        = ∑ ℓ : Fin K, a ℓ * ∑ k ∈ Finset.Iic ℓ, inc w k := by
          refine Finset.sum_congr rfl fun ℓ _ => by rw [sum_Iic_inc]
    _ = ∑ ℓ : Fin K, ∑ k : Fin K, if k ≤ ℓ then a ℓ * inc w k else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun k _ => rfl
          ext k; simp
    _ = ∑ k : Fin K, ∑ ℓ : Fin K, if k ≤ ℓ then a ℓ * inc w k else 0 := Finset.sum_comm
    _ = ∑ k : Fin K, (∑ ℓ ∈ Finset.Ici k, a ℓ) * inc w k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun ℓ _ => rfl
          ext ℓ; simp

private lemma dot_comm_sum {K D : ℕ} (x v : Fin K → Fin D → ℝ) :
    dot x v = ∑ d : Fin D, ∑ ℓ : Fin K, x ℓ d * v ℓ d := by
  unfold dot
  exact Finset.sum_comm

private lemma w_main : ∀ K D : ℕ,
    UbarDual K D = {x | ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Finset.Ici k, x ℓ} ∧
    Ubar K D = {v | ∀ x ∈ UbarDual K D, 0 ≤ dot x v} := by
  intro K D
  have h1 : UbarDual K D = {x | ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Finset.Ici k, x ℓ} := by
    ext x
    simp only [UbarDual, Set.mem_ofPred_eq]
    constructor
    · intro hx k d
      let v : Fin K → Fin D → ℝ := fun ℓ j => if k ≤ ℓ ∧ j = d then 1 else 0
      have hv : v ∈ Ubar K D := by
        refine ⟨fun ℓ j => by dsimp only [v]; split_ifs <;> norm_num, ?_⟩
        intro a b hab j
        dsimp only [v]
        split_ifs with h1 h2 h2
        · exact le_refl 1
        · exact absurd ⟨le_trans h1.1 hab, h1.2⟩ h2
        · norm_num
        · exact le_refl 0
      have hdot := hx v hv
      have heval : dot x v = (∑ ℓ ∈ Finset.Ici k, x ℓ) d := by
        rw [dot_comm_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single d]
        · simp only [v, and_true, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext ℓ; simp) fun ℓ _ => rfl
        · intro j _ hjd
          refine Finset.sum_eq_zero fun ℓ _ => ?_
          simp [v, hjd]
        · intro hd; exact absurd (Finset.mem_univ d) hd
      simpa [heval] using hdot
    · intro hx v hv
      rw [dot_comm_sum]
      refine Finset.sum_nonneg fun d _ => ?_
      rw [abel_sum (fun ℓ => x ℓ d) (fun ℓ => v ℓ d)]
      refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
      · have hxk := hx k d
        simpa [Finset.sum_apply] using hxk
      · exact inc_nonneg (fun ℓ => hv.1 ℓ d) (fun a b hab => hv.2 hab d) k
  refine ⟨h1, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv x hx
    exact hx v hv
  · intro hv
    refine ⟨?_, ?_⟩
    · intro k d
      let x : Fin K → Fin D → ℝ := fun ℓ j => if ℓ = k ∧ j = d then 1 else 0
      have hx : x ∈ UbarDual K D := by
        rw [h1]
        intro m j
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun ℓ _ => ?_
        dsimp only [x]
        split_ifs <;> norm_num
      have hdot := hv x hx
      have heval : dot x v = v k d := by
        unfold dot
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single d]
          · simp [x]
          · intro j _ hjd; simp [x, hjd]
          · intro hd; exact absurd (Finset.mem_univ d) hd
        · intro ℓ _ hℓk
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [x, hℓk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simpa [heval] using hdot
    · intro a b hab d
      by_cases heq : a = b
      · subst heq; exact le_refl _
      · have hlt : a < b := lt_of_le_of_ne hab heq
        let x : Fin K → Fin D → ℝ := fun ℓ j =>
          if j = d then (if ℓ = b then 1 else if ℓ = a then -1 else 0) else 0
        have hx : x ∈ UbarDual K D := by
          rw [h1]
          intro m j
          rw [Finset.sum_apply]
          by_cases hjd : j = d
          · subst hjd
            have hsum : ∑ ℓ ∈ Finset.Ici m, x ℓ j =
                (if m ≤ b then (1 : ℝ) else 0) + (if m ≤ a then (-1 : ℝ) else 0) := by
              have hsplit : ∀ ℓ : Fin K, x ℓ j =
                  (if ℓ = b then (1 : ℝ) else 0) + (if ℓ = a then (-1 : ℝ) else 0) := by
                intro ℓ
                dsimp only [x]
                split_ifs <;> simp_all
              simp_rw [hsplit, Finset.sum_add_distrib]
              simp [Finset.sum_ite_eq']
            rw [hsum]
            by_cases hma : m ≤ a
            · have hmb : m ≤ b := le_trans hma hab
              simp [hma, hmb]
            · by_cases hmb : m ≤ b
              · simp [hma, hmb]
              · simp [hma, hmb]
          · refine le_of_eq (Finset.sum_eq_zero fun ℓ _ => ?_).symm
            simp [x, hjd]
        have hdot := hv x hx
        have heval : dot x v = v b d - v a d := by
          rw [dot_comm_sum]
          rw [Finset.sum_eq_single d]
          · have hsplit : ∀ ℓ : Fin K, x ℓ d * v ℓ d =
                (if ℓ = b then v b d else 0) + (if ℓ = a then -v a d else 0) := by
              intro ℓ
              dsimp only [x]
              split_ifs <;> simp_all
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp [sub_eq_add_neg]
          · intro j _ hjd
            refine Finset.sum_eq_zero fun ℓ _ => ?_
            simp [x, hjd]
          · intro hd; exact absurd (Finset.mem_univ d) hd
        linarith

end OMA.S_arxiv_2004_01679

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01679.main := OMA.S_arxiv_2004_01679.w_main
