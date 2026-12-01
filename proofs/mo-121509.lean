import OMAStatements.S_mo_121509
import Mathlib

open OMA.S_mo_121509

private lemma stableUnderSpecialization_of_isOpen_flatTopology {R : Type*} [CommRing R]
    {S : Set (PrimeSpectrum R)} (hS : (flatTopology R).IsOpen S) :
    StableUnderSpecialization S := by
  induction hS with
  | basic s hs =>
    have hgen : StableUnderGeneralization sᶜ := hs.2.stableUnderGeneralization
    rwa [← stableUnderSpecialization_compl_iff, compl_compl] at hgen
  | univ => exact stableUnderSpecialization_univ
  | inter s t _ _ ihs iht =>
    intro x y hxy hx
    exact ⟨ihs hxy hx.1, iht hxy hx.2⟩
  | sUnion T _ ih => exact stableUnderSpecialization_sUnion T ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121509.main) := by
  intro h
  let p0 : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have hopen : (flatTopology ℤ).IsOpen ({p0} : Set (PrimeSpectrum ℤ)) := by
    apply h ℤ {p0}
    intro P hP
    rcases Set.mem_singleton_iff.mp hP with rfl
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    rintro Q ⟨q, -, rfl⟩
    rw [Set.mem_singleton_iff]
    ext x
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, p0, Ideal.mem_bot]
    constructor
    · intro hx
      by_contra hne
      have hu : IsUnit (algebraMap ℤ (Localization.AtPrime (⊥ : Ideal ℤ)) x) :=
        IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal ℤ))
          (⟨x, by simpa using hne⟩ : (⊥ : Ideal ℤ).primeCompl)
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hx hu)
    · rintro rfl
      simp
  have hmax : p0.asIdeal.IsMaximal :=
    PrimeSpectrum.stableUnderSpecialization_singleton.mp
      (stableUnderSpecialization_of_isOpen_flatTopology hopen)
  have h2ne : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    omega
  have hle : Ideal.span ({(2 : ℤ)} : Set ℤ) = ⊥ :=
    (hmax.eq_of_le h2ne bot_le).symm
  have h2mem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [← hle]
    exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  rw [Ideal.mem_bot] at h2mem
  omega
