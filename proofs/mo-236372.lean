import OMAStatements.S_mo_236372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ h a b k hk ha hb hgen N _ hproper hmax
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have dich (D : Subgroup (G ⧸ N)) (hD : D.Normal) : D = ⊥ ∨ D = ⊤ := by
    have hker : N ≤ D.comap f := by
      intro x hx
      change f x ∈ D
      have : f x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [this]; exact D.one_mem
    rcases hmax (D.comap f) (by infer_instance) hker with he | he
    · left
      apply le_antisymm _ bot_le
      intro y hy
      obtain ⟨x,rfl⟩ := hf y
      have hx : x ∈ D.comap f := hy
      rw [he] at hx
      exact (QuotientGroup.eq_one_iff x).mpr hx
    · right
      apply top_unique
      intro y _
      obtain ⟨x,rfl⟩ := hf y
      have hx : x ∈ D.comap f := by rw [he]; trivial
      exact hx
  obtain ⟨C,hC,hne,hcy⟩ := h N hproper
  have htop := (dich C hC).resolve_left hne
  subst C
  letI : IsCyclic (G ⧸ N) := isCyclic_of_surjective _ (Subgroup.topEquiv.surjective)
  letI : CommGroup (G ⧸ N) := IsCyclic.commGroup
  have hnt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hproper
  letI : IsSimpleGroup (G ⧸ N) := ⟨dich⟩
  have hp : Nat.Prime (Nat.card (G ⧸ N)) := IsSimpleGroup.prime_card
  have nonid : f a ≠ 1 ∨ f b ≠ 1 := by
    by_contra! hh
    have hh' : Subgroup.closure ({a,b} : Set G) ≤ N := (Subgroup.closure_le N).mpr (by
      intro x hx
      rcases hx with rfl | hx
      · exact (QuotientGroup.eq_one_iff _).mp hh.1
      · rw [Set.mem_singleton_iff] at hx
        exact hx ▸ (QuotientGroup.eq_one_iff b).mp hh.2)
    exact hproper (top_unique (hgen ▸ hh'))
  have aux (x : G) (hx : f x ≠ 1) : orderOf (f x) = Nat.card (G ⧸ N) :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard _)).resolve_left (by simpa using hx)
  change Nat.card (G ⧸ N) = 2
  rcases nonid with hx | hx
  · have hd := orderOf_map_dvd f a
    rw [aux a hx, ha] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
  · have hd := orderOf_map_dvd f b
    rw [aux b hx, hb] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
