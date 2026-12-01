import OMAStatements.S_mo_215733
import Mathlib

open OMA.S_mo_215733

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro K _ _ _ _ e n _ A hd _ x
  have hs : StrictMono e := e.monotone'.strictMono_of_injective e.toRingHom.injective
  have box (a : K) : |e a| ≤ 1 ↔ |a| ≤ 1 := by
    rw [abs_le, abs_le, ← map_one e, ← map_neg, hs.le_iff_le, hs.le_iff_le]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨k, rfl⟩, fun j => (box _).mpr ((Finset.mem_filter.mp hk).2 j)⟩
  · rintro ⟨⟨k, rfl⟩, hb⟩
    have hbox (j) := (box _).mp (hb j)
    refine ⟨point A k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hbox⟩, rfl⟩, rfl⟩
    intro i
    have hinv : A.adjugate.mulVec (point A k) = fun j => (k j : K) := by
      rw [point, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hd, one_smul, Matrix.one_mulVec]
    have hi := congrFun hinv i
    change (∑ j, A.adjugate i j * point A k j) = (k i : K) at hi
    have h : |(k i : K)| ≤ (bound A i : K) := calc
      _ = |∑ j, A.adjugate i j * point A k j| := congrArg abs hi.symm
      _ ≤ ∑ j, |A.adjugate i j * point A k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A.adjugate i j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hbox j) (abs_nonneg (A.adjugate i j))
      _ ≤ _ := Int.le_ceil _
    have hz : |k i| ≤ bound A i := by exact_mod_cast h
    obtain ⟨h1, h2⟩ := abs_le.mp hz
    refine Finset.mem_image.mpr ⟨(k i + bound A i).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
