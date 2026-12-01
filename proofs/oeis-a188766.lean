import OMAStatements.S_oeis_a188766
import Mathlib
open OMA.S_oeis_a188766

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  classical
  intro b n
  let t := (Finset.range (n+1)).filter fun p => allowed p && allowed (2*n-p)
  let f : ℕ ↪ ℕ × ℕ := ⟨fun p => (p,2*n-p), fun _ _ h => congrArg Prod.fst h⟩
  let u := t.map f
  have hu (p q : ℕ) : (p,q) ∈ u ↔ p ≤ q ∧ p+q = 2*n ∧ (p=1 ∨ p.Prime) ∧ (q=1 ∨ q.Prime) := by
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
      change (x,2*n-x) = (p,q) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa only [t,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,allowed,decide_eq_true_eq] using hx |> fun hh => (show x ≤ 2*n-x ∧ x+(2*n-x)=2*n ∧ (x=1 ∨ x.Prime) ∧ (2*n-x=1 ∨ (2*n-x).Prime) from by
        simp only [t,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,allowed,decide_eq_true_eq] at hh
        exact ⟨by omega,by omega,hh.2⟩)
    · rintro ⟨hp,he,h1,h2⟩
      have hq : 2*n-p=q := by omega
      apply Finset.mem_map.mpr
      refine ⟨p,?_,?_⟩
      · simp only [t,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,allowed,decide_eq_true_eq,hq]
        exact ⟨by omega,h1,h2⟩
      · change (p,2*n-p) = (p,q)
        rw [hq]
  have hc : u.card = countReps n := Finset.card_map _
  have composite (k : ℕ) : (1 < k ∧ ¬ k.Prime) ↔ ∃ a c : ℕ, 1 < a ∧ 1 < c ∧ k = a*c := by
    constructor
    · rintro ⟨hk,h⟩
      rw [Nat.prime_def_lt] at h
      push Not at h
      obtain ⟨a,ha,had,ha1⟩ := h hk
      obtain ⟨c,rfl⟩ := had
      refine ⟨a,c,?_,?_,rfl⟩
      · by_contra! hh
        have : a = 0 := by omega
        simp_all
      · by_contra! hh
        interval_cases c <;> simp_all
    · rintro ⟨a,c,ha,hd,rfl⟩
      constructor
      · nlinarith
      · intro h
        rcases (Nat.dvd_prime h).mp (dvd_mul_right a c) with h' | h' <;> nlinarith
  simp only [termsThrough, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h,j⟩,v | v⟩
    · exact ⟨h,j,u,hu,Or.inl (hc.trans v)⟩
    · exact ⟨h,j,u,hu,Or.inr ((composite _).mp (hc ▸ v))⟩
  · rintro ⟨h,j,s,hs,v⟩
    have e : s = u := by ext ⟨p,q⟩; exact (hs p q).trans (hu p q).symm
    rw [e,hc] at v
    exact ⟨⟨h,j⟩,v.imp_right (composite _).mpr⟩
