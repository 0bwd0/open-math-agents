import OMAStatements.S_mo_292102

namespace OMA.P292102

open Ordinal MeasureTheory Set OMA.S_mo_292102

/-- Closed unbounded sets of countable ordinals, closedness taken along sequences. -/
def IsClub (C : Set CountableOrdinal) : Prop :=
  (∀ a : CountableOrdinal, ∃ c ∈ C, a < c) ∧
    ∀ x : ℕ → CountableOrdinal, (∀ k, x k ∈ C) → ∀ s, IsLUB (range x) s → s ∈ C

lemma exists_gt (a : CountableOrdinal) : ∃ b : CountableOrdinal, a < b :=
  ⟨⟨Order.succ (a : Ordinal), (Cardinal.isSuccLimit_omega 1).succ_lt a.2⟩,
    show (a : Ordinal) < Order.succ (a : Ordinal) from Order.lt_succ _⟩

lemma exists_lub (x : ℕ → CountableOrdinal) : ∃ s, IsLUB (range x) s := by
  have hb : BddAbove (range fun k => (x k : Ordinal)) :=
    ⟨ω₁, by rintro _ ⟨k, rfl⟩; exact (x k).2.le⟩
  refine ⟨⟨⨆ k, (x k : Ordinal), Ordinal.iSup_lt_omega_one fun k => (x k).2⟩, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact le_ciSup hb k
  · intro b hb'
    show (⨆ k, (x k : Ordinal)) ≤ (b : Ordinal)
    exact ciSup_le fun k => Subtype.coe_le_coe.2 (hb' ⟨k, rfl⟩)

lemma bounded_of_countable (S : Set CountableOrdinal) (hS : S.Countable) :
    ∃ b : CountableOrdinal, ∀ x ∈ S, x < b := by
  have := hS.to_subtype
  have hb : BddAbove (range fun x : S => Order.succ ((x : CountableOrdinal) : Ordinal)) :=
    ⟨ω₁, by rintro _ ⟨x, rfl⟩; exact ((Cardinal.isSuccLimit_omega 1).succ_lt (x : CountableOrdinal).2).le⟩
  refine ⟨⟨⨆ x : S, Order.succ ((x : CountableOrdinal) : Ordinal),
    Ordinal.iSup_lt_omega_one fun x => (Cardinal.isSuccLimit_omega 1).succ_lt (x : CountableOrdinal).2⟩,
    fun x hx => ?_⟩
  show ((x : CountableOrdinal) : Ordinal) < ⨆ x : S, Order.succ ((x : CountableOrdinal) : Ordinal)
  exact (Order.lt_succ _).trans_le (le_ciSup hb ⟨x, hx⟩)

lemma not_countable_of_unbounded (D : Set CountableOrdinal)
    (hD : ∀ a, ∃ d ∈ D, a < d) : ¬ D.Countable := by
  intro hc
  obtain ⟨b, hb⟩ := bounded_of_countable D hc
  obtain ⟨d, hd, hbd⟩ := hD b
  exact lt_asymm hbd (hb d hd)

lemma club_univ : IsClub (univ : Set CountableOrdinal) :=
  ⟨fun a => let ⟨b, hb⟩ := exists_gt a; ⟨b, trivial, hb⟩, fun _ _ _ _ => trivial⟩

lemma club_Ioi (β : CountableOrdinal) : IsClub (Ioi β) := by
  refine ⟨fun a => ?_, fun x hx s hs => lt_of_lt_of_le (hx 0) (hs.1 ⟨0, rfl⟩)⟩
  obtain ⟨b, hb⟩ := exists_gt (max a β)
  exact ⟨b, (le_max_right a β).trans_lt hb, (le_max_left a β).trans_lt hb⟩

lemma club_of_closed (C : Set CountableOrdinal) (hC : IsClosed C)
    (hu : ∀ a, ∃ c ∈ C, a < c) : IsClub C := by
  refine ⟨hu, fun x hx s hs => ?_⟩
  have h1 := hs.mem_closure (range_nonempty x)
  exact (hC.closure_subset_iff.2 (by rintro _ ⟨k, rfl⟩; exact hx k)) h1

lemma club_iInter_nat (C : ℕ → Set CountableOrdinal) (hC : ∀ n, IsClub (C n)) :
    IsClub (⋂ n, C n) := by
  refine ⟨fun a => ?_, fun x hx s hs =>
    mem_iInter.2 fun n => (hC n).2 x (fun k => mem_iInter.1 (hx k) n) s hs⟩
  choose f hfC hlt using fun n => (hC n).1
  let y : ℕ → CountableOrdinal := fun j => Nat.rec a (fun j yj => f (Nat.unpair j).1 yj) j
  have hy : ∀ j, y (j + 1) = f (Nat.unpair j).1 (y j) := fun j => rfl
  have hmono : Monotone y := monotone_nat_of_le_succ fun j => by
    rw [hy]; exact (hlt _ _).le
  obtain ⟨s, hs⟩ := exists_lub y
  have ha1 : a < y 1 := hlt _ a
  refine ⟨s, mem_iInter.2 fun n => ?_, ha1.trans_le (hs.1 ⟨1, rfl⟩)⟩
  refine (hC n).2 (fun k => y (Nat.pair n k + 1))
    (fun k => by rw [hy, Nat.unpair_pair]; exact hfC _ _) s ⟨?_, fun b hb => hs.2 ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hs.1 ⟨Nat.pair n k + 1, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact (hmono ((Nat.right_le_pair n j).trans (Nat.le_succ _))).trans (hb ⟨j, rfl⟩)

lemma club_iInter_countable {ι : Type*} [Countable ι] (C : ι → Set CountableOrdinal)
    (hC : ∀ i, IsClub (C i)) : IsClub (⋂ i, C i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simpa [iInter_of_empty] using club_univ
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have : (⋂ i, C i) = ⋂ n, C (g n) := by
      ext z
      simp only [mem_iInter]
      exact ⟨fun h n => h _, fun h i => by obtain ⟨n, rfl⟩ := hg i; exact h n⟩
    rw [this]
    exact club_iInter_nat _ fun n => hC _

lemma countable_Iio_ordinal (o : Ordinal.{0}) (ho : o < ω₁) : (Iio o).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    ← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_omega_iff_card_lt]
  exact ho

lemma countable_Iic (x : CountableOrdinal) : (Iic x).Countable := by
  have h1 := (countable_Iio_ordinal (Order.succ (x : Ordinal))
    ((Cardinal.isSuccLimit_omega 1).succ_lt x.2)).preimage
    (Subtype.val_injective (p := fun o : Ordinal.{0} => o < ω₁))
  refine h1.mono fun z hz => ?_
  exact Order.lt_succ_of_le (show (z : Ordinal) ≤ x from hz)

lemma diag_unbounded (C : CountableOrdinal → Set CountableOrdinal) (hC : ∀ a, IsClub (C a)) :
    ∀ a : CountableOrdinal, ∃ d ∈ {γ : CountableOrdinal | ∀ α < γ, γ ∈ C α}, a < d := by
  intro a
  have hI : ∀ z : CountableOrdinal, IsClub (⋂ α : Iic z, C α) := fun z => by
    have := (countable_Iic z).to_subtype
    exact club_iInter_countable _ fun α => hC α
  choose f hfC hlt using fun z => (hI z).1
  let y : ℕ → CountableOrdinal := fun j => Nat.rec a (fun _ yj => f yj yj) j
  have hy : ∀ j, y (j + 1) = f (y j) (y j) := fun _ => rfl
  have hmono : Monotone y := monotone_nat_of_le_succ fun j => by
    rw [hy]; exact (hlt _ _).le
  obtain ⟨s, hs⟩ := exists_lub y
  have ha1 : a < y 1 := hlt a a
  refine ⟨s, fun α hα => ?_, ha1.trans_le (hs.1 ⟨1, rfl⟩)⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_isLUB_iff hs).1 hα
  refine (hC α).2 (fun i => y (k + i + 1)) (fun i => ?_) s ⟨?_, fun b hb => hs.2 ?_⟩
  · rw [hy]
    have h2 := hfC (y (k + i)) (y (k + i))
    rw [mem_iInter] at h2
    exact h2 ⟨α, hk.le.trans (hmono (Nat.le_add_right k i))⟩
  · rintro _ ⟨i, rfl⟩
    exact hs.1 ⟨k + i + 1, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact (hmono (by omega : j ≤ k + j + 1)).trans (hb ⟨j, rfl⟩)

/-- Sets containing a club or disjoint from a club. -/
def Good (S : Set CountableOrdinal) : Prop :=
  (∃ C, IsClub C ∧ C ⊆ S) ∨ (∃ C, IsClub C ∧ C ⊆ Sᶜ)

/-- The Dieudonné sigma-algebra. -/
def goodMS : MeasurableSpace CountableOrdinal where
  MeasurableSet' := Good
  measurableSet_empty := Or.inr ⟨univ, club_univ, by simp⟩
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  measurableSet_iUnion f hf := by
    by_cases h : ∃ i, ∃ C, IsClub C ∧ C ⊆ f i
    · obtain ⟨i, C, hC, hCi⟩ := h
      exact Or.inl ⟨C, hC, hCi.trans (subset_iUnion f i)⟩
    · have h' : ∀ i, ∃ C, IsClub C ∧ C ⊆ (f i)ᶜ := fun i =>
        (hf i).resolve_left fun hi => h ⟨i, hi⟩
      choose C hC hCs using h'
      refine Or.inr ⟨⋂ i, C i, club_iInter_nat C hC, ?_⟩
      rw [compl_iUnion]
      exact iInter_mono hCs

lemma open_good (U : Set CountableOrdinal) (hU : IsOpen U) : Good U := by
  by_cases hb : ∀ a : CountableOrdinal, ∃ c ∈ Uᶜ, a < c
  · exact Or.inr ⟨Uᶜ, club_of_closed _ hU.isClosed_compl hb, subset_rfl⟩
  · push Not at hb
    obtain ⟨a, ha⟩ := hb
    refine Or.inl ⟨Ioi a, club_Ioi a, fun x hx => ?_⟩
    by_contra hxU
    exact absurd (ha x hxU) (not_le.2 hx)

lemma borel_good (S : Set CountableOrdinal) (hS : MeasurableSet[borel CountableOrdinal] S) :
    Good S := by
  have h : borel CountableOrdinal ≤ goodMS :=
    MeasurableSpace.generateFrom_le fun t ht => open_good t ht
  exact h S hS

lemma color_club (c : CountableOrdinal → CountableOrdinal → ℕ)
    (hc : ∀ n : ℕ, MeasurableSet[borel (CountableOrdinal × CountableOrdinal)]
      {p | c p.1 p.2 = n}) (α : CountableOrdinal) :
    ∃ n, ∃ C, IsClub C ∧ C ⊆ {γ | c α γ = n} := by
  by_contra h
  have h' : ∀ n, ∃ C, IsClub C ∧ C ⊆ {γ | c α γ = n}ᶜ := fun n => by
    have hcont : Continuous fun γ : CountableOrdinal => (α, γ) :=
      continuous_const.prodMk continuous_id
    have hm : MeasurableSet[borel CountableOrdinal] {γ | c α γ = n} :=
      hcont.borel_measurable (hc n)
    exact (borel_good _ hm).resolve_left fun hn => h ⟨n, hn⟩
  choose C hC hCs using h'
  obtain ⟨γ, hγ, -⟩ := (club_iInter_nat C hC).1 α
  exact hCs (c α γ) (mem_iInter.1 hγ (c α γ)) rfl

end OMA.P292102

theorem OMA.solution : type_of% @OMA.S_mo_292102.main := by
  intro c hc
  choose e C hC hCs using OMA.P292102.color_club c hc
  have hD := OMA.P292102.diag_unbounded C hC
  have hDu := OMA.P292102.not_countable_of_unbounded _ hD
  obtain ⟨n, hn⟩ : ∃ n, ¬ ({γ | ∀ α < γ, γ ∈ C α} ∩ {α | e α = n}).Countable := by
    by_contra h
    push Not at h
    apply hDu
    have hU : {γ | ∀ α < γ, γ ∈ C α} = ⋃ n, ({γ | ∀ α < γ, γ ∈ C α} ∩ {α | e α = n}) := by
      ext x
      simp
    rw [hU]
    exact Set.countable_iUnion h
  refine ⟨_, hn, n, fun x hx y hy hxy => ?_⟩
  have h1 : c x y = e x := hCs x (hy.1 x hxy)
  rw [h1]
  exact hx.2
