import OMAReductions.R_oeis_a281659_R1

/-!
# Squarefree descent for the odd part of A281659

Both quadratic forms are homogeneous. Representations therefore scale by
squares. The remaining cases are the squarefree kernels, together with the
two exceptional square classes whose primitive representatives are absent.
-/

namespace OMA.R_oeis_a281659_R1_H2_R2

open OMA.S_oeis_a281659

def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → n ≠ 71 → n ≠ 85 → ∃ x y z w : ℕ, P n x y z w

def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → ∃ x y z w : ℕ, P (71 * k ^ 2) x y z w

def H3 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → ∃ x y z w : ℕ, P (85 * k ^ 2) x y z w

lemma scale_representation (n k x y z w : ℕ) (h : P n x y z w) :
    P (k ^ 2 * n) (k * x) (k * y) (k * z) (k * w) := by
  rcases h with ⟨⟨r, hr⟩, hn⟩
  constructor
  · refine ⟨k * r, ?_⟩
    calc
      9 * (k * x) ^ 2 + 16 * (k * y) ^ 2 + 24 * (k * z) ^ 2 + 48 * (k * w) ^ 2 =
          k ^ 2 * (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2) := by ring
      _ = k ^ 2 * (r * r) := by rw [hr]
      _ = (k * r) * (k * r) := by ring
  · calc
      (k * x) ^ 2 + (k * y) ^ 2 + (k * z) ^ 2 + (k * w) ^ 2 =
          k ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by ring
      _ = k ^ 2 * n := by rw [hn]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281659_R1.H2 := by
  intro hfree h71 h85 n hn _ hn71 hn85
  obtain ⟨a, k, hka, hfreea⟩ := Nat.sq_mul_squarefree n
  have hodd : Odd (k ^ 2 * a) := by simpa only [hka] using hn
  have ha : Odd a := (Nat.odd_mul.mp hodd).2
  have hk : Odd k := by
    simpa [pow_two, Nat.odd_mul] using (Nat.odd_mul.mp hodd).1
  by_cases ha71 : a = 71
  · subst a
    have hk1 : k ≠ 1 := by
      intro h
      apply hn71
      simpa [h] using hka.symm
    have hkl : 1 < k := by
      obtain ⟨t, ht⟩ := hk
      omega
    rw [← hka]
    simpa only [Nat.mul_comm] using h71 k hk hkl
  · by_cases ha85 : a = 85
    · subst a
      have hk1 : k ≠ 1 := by
        intro h
        apply hn85
        simpa [h] using hka.symm
      have hkl : 1 < k := by
        obtain ⟨t, ht⟩ := hk
        omega
      rw [← hka]
      simpa only [Nat.mul_comm] using h85 k hk hkl
    · obtain ⟨x, y, z, w, hP⟩ := hfree a ha hfreea ha71 ha85
      refine ⟨k * x, k * y, k * z, k * w, ?_⟩
      simpa only [hka] using scale_representation a k x y z w hP

end OMA.R_oeis_a281659_R1_H2_R2
