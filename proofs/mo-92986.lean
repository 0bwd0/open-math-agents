import OMAStatements.S_mo_92986
import Mathlib
open OMA.S_mo_92986
private lemma inc_nat (p n : ℕ) [Fact p.Prime] : inc p (n : ZMod p) = (↑(n*p) : ZMod (p*p)) := by
  rw [← Int.cast_natCast n, inc, ZMod.lift_coe]; simp
theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  have inj : Function.Injective (inc p) := by
    intro x y h
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, inc_nat, inc_nat, ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.mul_right_cancel' hp.out.pos.ne' h
  refine ⟨inj, ?_⟩
  intro i
  have sur (k : (ZMod p)ˣ) : Function.Surjective (proj p k) := k.mulLeft_bijective.2.comp (ZMod.castHom_surjective (dvd_mul_right p p))
  have ker : (proj p i).ker = (inc p).range := by
    ext x
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ZMod (p*p)) = x := ⟨x.val,ZMod.natCast_zmod_val x⟩
    change (i : ZMod p) * red p n = 0 ↔ ∃ y, inc p y = ↑n
    rw [map_natCast, mul_eq_zero, or_iff_right i.ne_zero, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨k,rfl⟩; exact ⟨k, by rw [inc_nat, Nat.mul_comm k p]⟩
    · rintro ⟨y,hy⟩
      rw [← ZMod.natCast_zmod_val y, inc_nat] at hy
      have hz := congrArg (red p) hy
      simpa [Nat.cast_mul, ZMod.natCast_eq_zero_iff, eq_comm] using hz
  refine ⟨sur i, ker, ?_, ?_⟩
  · intro A _ f hf
    let q := proj p i
    let s := Function.surjInv (sur i)
    have hs := Function.rightInverse_surjInv (sur i)
    have le : q.ker ≤ f.ker := by
      rw [show q.ker = _ from ker]; rintro _ ⟨y,rfl⟩; exact DFunLike.congr_fun hf y
    let g := q.liftOfRightInverse s hs ⟨f,le⟩
    have hg : g.comp q = f := by
      ext x
      exact AddMonoidHom.liftOfRightInverse_comp_apply q s hs ⟨f,le⟩ x
    refine ⟨g,hg,?_⟩
    intro k hk; ext y; obtain ⟨x,rfl⟩ := sur i y; exact DFunLike.congr_fun (hk.trans hg.symm) x
  · intro j
    let u := j*i⁻¹
    let e := AddEquiv.ofBijective (AddMonoidHom.mulLeft (u : ZMod p)) u.mulLeft_bijective
    have he : e.toAddMonoidHom.comp (proj p i) = proj p j := by
      ext x
      change ((j : ZMod p)*↑i⁻¹)*((i : ZMod p)*red p x) = (j : ZMod p)*red p x
      rw [mul_assoc, Units.inv_mul_cancel_left]
    refine ⟨⟨e,he,?_⟩,?_⟩
    · intro a ha; ext y; obtain ⟨x,rfl⟩ := sur i y; exact DFunLike.congr_fun (ha.trans he.symm) x
    · constructor
      · rintro ⟨a,ha,hb⟩
        have h := DFunLike.congr_fun ha (1 : ZMod p)
        have v := DFunLike.congr_fun hb (1 : ZMod (p*p))
        obtain ⟨n,hn⟩ : ∃ n : ℕ, (n : ZMod (p*p)) = a 1 := ⟨_,ZMod.natCast_zmod_val _⟩
        change a (inc p 1) = inc p 1 at h
        have h1 : inc p 1 = (p : ZMod (p*p)) := by simpa using inc_nat p 1
        have hh : (n : ZMod p) = 1 := by
          apply inj
          rw [← h, h1, ← nsmul_one p, map_nsmul, ← hn, nsmul_eq_mul, inc_nat, Nat.cast_mul, mul_comm]
          simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ZMod (p*p))) (Nat.mul_comm n p)
        apply Units.ext
        change (j : ZMod p) * red p (a 1) = i * red p 1 at v
        simpa only [← hn, map_natCast, hh, map_one, mul_one] using v.symm
      · rintro rfl; exact ⟨AddEquiv.refl _,rfl,rfl⟩
