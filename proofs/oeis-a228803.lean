import OMAStatements.S_oeis_a228803
import Mathlib
open OMA.S_oeis_a228803
private def pair : List ℕ → ℕ × ℕ
  | [] => (0,1)
  | a :: s => ((pair s).2,(pair s).1+(pair s).2*a)
private theorem aux (s : List ℕ) (hs : digits s) : 0 < (pair s).2 ∧ (pair s).1.Coprime (pair s).2 ∧ tail s = ((pair s).1 : ℚ) / (pair s).2 := by
  induction s with
  | nil => simp [pair, tail]
  | cons a s ih =>
    obtain ⟨hq,hc,he⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    have ha : 0 < a := by rcases hs a (by simp) with h|h <;> omega
    simp only [pair,tail]
    refine ⟨by positivity, ((Nat.coprime_add_mul_left_left _ _ _).2 hc).symm, ?_⟩
    rw [he]; push_cast
    have h : ((pair s).2 : ℚ) ≠ 0 := by positivity
    field_simp [h] <;> ring
private theorem calcDen (d : ℕ) (s : List ℕ) (hs : digits s) : ((d : ℚ) + tail s).den = (pair s).2 := by
  obtain ⟨hq,hc,he⟩ := aux s hs
  let p := (pair s).1
  let q := (pair s).2
  have hh := Rat.den_div_eq_of_coprime (a := ((p + q*d : ℕ) : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq) (by norm_num; exact (Nat.coprime_add_mul_left_left p q d).2 hc)
  have eqn : (d : ℚ) + tail s = ((p + q*d : ℕ) : ℚ) / q := by
    rw [he]; change (d : ℚ) + p / q = _
    push_cast
    field_simp [show (q : ℚ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hq] <;> ring
  rw [eqn]; apply Int.ofNat.inj
  simp only [Int.cast_natCast] at hh
  exact hh
private theorem bound (s : List ℕ) (hs : digits s) : s.length ≤ (pair s).2 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ht : digits s := fun b hb => hs b (by simp [hb])
    specialize ih ht
    rcases s with _|⟨b,t⟩
    · rcases hs a (by simp) with h|h <;> simp [pair,h]
    · have hpos := (aux t (fun c hc => ht c (by simp [hc]))).1
      change (b::t).length + 1 ≤ (pair t).2 + (pair (b::t)).2 * a
      rcases hs a (by simp) with h|h <;> rw [h] <;> omega
private theorem spec (k : ℕ) (x : ℕ × ℕ) : x ∈ candidates k ↔ ∃ s, digits s ∧ s.length ≤ k ∧ pair s = x := by
  induction k generalizing x with
  | zero => simp [candidates, pair, digits, eq_comm]
  | succ k ih =>
    simp only [candidates, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (rfl|h|h)
      · exact ⟨[],by simp [digits],by simp,rfl⟩
      · obtain ⟨y,hy,rfl⟩ := h
        obtain ⟨s,hs,hl,rfl⟩ := (ih y).1 hy
        exact ⟨1::s, by simpa [digits] using hs, by simpa using hl, by simp [pair]⟩
      · obtain ⟨y,hy,rfl⟩ := h
        obtain ⟨s,hs,hl,rfl⟩ := (ih y).1 hy
        exact ⟨2::s, by simpa [digits] using hs, by simpa using hl, rfl⟩
    · rintro ⟨s,hs,hl,rfl⟩
      cases s with
      | nil => exact Or.inl rfl
      | cons a s =>
        have hm := (ih (pair s)).2 ⟨s,fun b hb => hs b (by simp [hb]),by simpa using hl,rfl⟩
        rcases hs a (by simp) with rfl|rfl
        · exact Or.inr (Or.inl ⟨_,hm,by simp [pair]⟩)
        · exact Or.inr (Or.inr ⟨_,hm,rfl⟩)
theorem OMA.solution : type_of% @OMA.S_oeis_a228803.main := by
  intro n
  simp only [occurs, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨s,hs,_,rfl⟩ := (spec n x).1 hx
    exact ⟨1,s,Or.inl rfl,hs,(calcDen 1 s hs).trans h⟩
  · rintro ⟨d,s,_,hs,h⟩
    have he := (calcDen d s hs).symm.trans h
    exact ⟨pair s,(spec n _).2 ⟨s,hs,he ▸ bound s hs,rfl⟩,he⟩
