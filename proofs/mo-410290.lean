import OMAStatements.S_mo_410290
import Mathlib

private lemma fiber_test (R : Type*) [CommRing R] : Subsingleton (PrimeSpectrum R) ↔ ∀ z : R, IsUnit z ∨ IsNilpotent z := by
  constructor
  · intro h z
    by_cases hu : IsUnit z
    · exact Or.inl hu
    right
    obtain ⟨M, hm, hz⟩ := exists_max_ideal_of_mem_nonunits hu
    change z ∈ nilradical R
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hi
    have he := h.elim (⟨M, hm.isPrime⟩ : PrimeSpectrum R) ⟨I, hi⟩
    have he' : M = I := congrArg PrimeSpectrum.asIdeal he
    exact he' ▸ hz
  · intro h
    constructor
    intro p q
    apply PrimeSpectrum.ext
    have incl (s t : PrimeSpectrum R) : s.asIdeal ≤ t.asIdeal := by
      intro x hx
      rcases h x with hu | ⟨n, hn⟩
      · exact (s.isPrime.ne_top (s.asIdeal.eq_top_of_isUnit_mem hx hu)).elim
      · apply t.isPrime.mem_of_pow_mem n
        rw [hn]
        exact t.asIdeal.zero_mem
    exact le_antisymm (incl p q) (incl q p)

theorem OMA.solution : type_of% @OMA.S_mo_410290.main := by
  intro B A _ _ _ _ _ _ _ _ _ _
  let f := PrimeSpectrum.comap (algebraMap B A)
  constructor
  · intro hinj p
    apply (fiber_test _).mp
    let e := PrimeSpectrum.preimageEquivFiber B A p
    constructor
    intro q r
    apply e.symm.injective
    apply Subtype.ext
    apply hinj
    exact (e.symm q).property.trans (e.symm r).property.symm
  · intro hf x y hxy
    let p := f x
    let e := PrimeSpectrum.preimageEquivFiber B A p
    have hsub := (fiber_test _).mpr (hf p)
    have hxmem : x ∈ f ⁻¹' ({p} : Set (PrimeSpectrum B)) := rfl
    have hymem : y ∈ f ⁻¹' ({p} : Set (PrimeSpectrum B)) := hxy.symm
    have heq : e ⟨x, hxmem⟩ = e ⟨y, hymem⟩ := hsub.elim _ _
    exact congrArg Subtype.val (e.injective heq)
