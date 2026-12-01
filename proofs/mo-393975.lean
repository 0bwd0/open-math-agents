import OMAStatements.S_mo_393975
import Mathlib

open OMA.S_mo_393975

private lemma degAdd {n : ℕ} (a b : Weight n) : degree (a+b) = degree a + degree b := by
  simp [degree, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

private lemma inBox {n : ℕ} (x : Weight n) : x ∈ box n ↔ ∀ i, x i ≤ n := by
  simp [box, Fintype.mem_piFinset, Nat.lt_succ_iff]

private lemma minimalBox {n : ℕ} (hn : 2 ≤ n) (x : Weight n)
    (h : ∀ y : Weight n, y < x → n ∣ degree y → y = 0) : x ∈ box n := by
  apply (inBox x).2
  intro i
  by_contra! hi
  let y : Weight n := fun j => if i = j then n else 0
  have hy : y < x := by
    apply Pi.lt_def.mpr
    constructor
    · intro j
      by_cases e : i = j
      · subst j; simpa [y] using hi.le
      · simp [y, e]
    · exact ⟨i, by simpa [y] using hi⟩
  have hd : n ∣ degree y := by
    simp [degree, y, mul_ite]
  have he := congrFun (h y hy hd) i
  simp [y] at he
  omega

private lemma globalMin {n : ℕ} {x : Weight n} (hx : x ∈ generators n) :
    ∀ y : Weight n, y < x → n ∣ degree y → y = 0 := by
  obtain ⟨hb, _, _, hm⟩ := Finset.mem_filter.mp hx
  intro y hy hd
  exact hm y ((inBox y).2 fun i => (hy.le i).trans ((inBox x).1 hb i)) hy.le hy.ne hd

theorem OMA.solution : type_of% @OMA.S_mo_393975.main := by
  classical
  intro n hn
  let G := (generators n : Set (Weight n))
  constructor
  · intro x
    constructor
    · intro hx
      induction hx using AddSubmonoid.closure_induction with
      | mem a ha => exact (Finset.mem_filter.mp ha).2.2.1
      | zero => simp [degree]
      | add a b _ _ ha hb => rw [degAdd]; exact dvd_add ha hb
    · change n ∣ degree x → x ∈ AddSubmonoid.closure G
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        intro hd
        by_cases hz : x = 0
        · subst x; exact (AddSubmonoid.closure G).zero_mem
        by_cases hm : ∀ y : Weight n, y < x → n ∣ degree y → y = 0
        · apply AddSubmonoid.subset_closure
          exact Finset.mem_filter.mpr ⟨minimalBox hn x hm, hz, hd, fun y _ le ne => hm y (lt_of_le_of_ne le ne)⟩
        push_neg at hm
        obtain ⟨y, hy, hdy, hny⟩ := hm
        let z := x - y
        have he : z + y = x := by
          ext i
          exact Nat.sub_add_cancel (hy.le i)
        have hzlt : z < x := by
          apply lt_of_le_of_ne
          · intro i; exact Nat.sub_le _ _
          · intro eq
            apply hny
            have ee : z + y = z + 0 := by rw [he, add_zero, eq]
            exact add_left_cancel ee
        have hdz : n ∣ degree z := by
          have e : degree z + degree y = degree x := by rw [← degAdd, he]
          have e' : degree z = degree x - degree y := by omega
          rw [e']; exact Nat.dvd_sub hd hdy
        rw [← he]
        exact (AddSubmonoid.closure G).add_mem (ih z hzlt hdz) (ih y hy hdy)
  · intro S hs x hx
    have hmem := (hs x).2 (Finset.mem_filter.mp hx).2.2.1
    revert hx
    induction hmem using AddSubmonoid.closure_induction with
    | mem a ha => exact fun _ => ha
    | zero => intro h; exact ((Finset.mem_filter.mp h).2.1 rfl).elim
    | add a b ha hb ia ib =>
      intro h
      by_cases az : a = 0
      · subst a; simpa using ib (by simpa using h)
      by_cases bz : b = 0
      · subst b; simpa using ia (by simpa using h)
      have lt : a < a+b := by
        apply lt_of_le_of_ne
        · intro i; change a i ≤ a i + b i; omega
        · intro eq
          apply bz
          apply add_left_cancel (a := a)
          simpa using eq.symm
      exact (az (globalMin h a lt ((hs a).1 ha))).elim
