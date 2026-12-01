import OMAStatements.S_mo_314916
import Mathlib

open OMA.S_mo_314916

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314916.main) := by
  intro h
  let I : Ideal ℤ := principal 2
  have hI : I.IsMaximal := by
    apply PrincipalIdealRing.isMaximal_of_irreducible
    exact (Int.prime_iff_natAbs_prime.mpr (by decide)).irreducible
  have ht : (4 : ℤ) ∈ I := Ideal.mem_span_singleton.mpr (by decide)
  let p := Ideal.Quotient.mk (principal (4 : ℤ))
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  have hj : (imageIdeal (4 : ℤ) I).IsMaximal := by
    apply Ideal.IsMaximal.map_of_surjective_of_ker_le hp
    change RingHom.ker (Ideal.Quotient.mk (principal (4 : ℤ))) ≤ I
    rw [Ideal.mk_ker]
    exact (Ideal.span_singleton_le_iff_mem I).mpr ht
  have hq : ProjectionQI (fun a : ℤ => 4 * a) p := by
    refine ⟨fun a b hab => ?_, hp, ?_⟩
    · change 4 * a = 4 * b at hab
      omega
    intro x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun a => eq_comm
  have hs : I ^ 2 = principal (4 : ℤ) := by
    change Ideal.span {(2 : ℤ)} ^ 2 = _
    rw [Ideal.span_singleton_pow]
    norm_num [principal]
  let g := (Ideal.Quotient.mk ((imageIdeal (4 : ℤ) I) ^ 2)).comp p
  let f := Ideal.Quotient.lift (I ^ 2) g (by
    intro x hx
    have hx' : p x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hs ▸ hx)
    change Ideal.Quotient.mk _ (p x) = 0
    rw [hx', map_zero])
  have bad := h ℤ 4 I hI ht hj hq (fun _ => 0) f (by
    intro a
    symm
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hs, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _) (fun _ => rfl)
  have hn : (1 : ℤ) ∉ I := (Ideal.ne_top_iff_one I).mp hI.ne_top
  apply hn
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply bad.1
  rfl
