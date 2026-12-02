import OMAReductions.R_erdos_1156_R1

/-!
## The cost of planting independent sets in a finite random graph

The reduction and its second-moment strategy are due to @perturbedmuffin (PR #114956).
Heckel and Riordan describe the one-set planted-graph likelihood in
*How does the chromatic number of a random graph vary?* (doi:10.1112/jlms.12794).
OpenAI Codex formalized the finite estimate for @follperson.

Encode a graph by its set of nonloop unordered edges. Deleting the edges within a
fixed seed gives weight twice as large for each erased edge and zero unless the
output avoids the block. For two seeds the normalized product moment is two to
the number of shared edges. Grouping the seeds by the size of their vertex
intersection gives the binomial sum in the statement. Cauchy–Schwarz bounds
the change in the probability of any event. Averaging over the remaining
independent seeds gives the stated bound after all deletions.
-/


namespace Planting
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weight (B x : Finset ι) : ℝ :=
  if Disjoint B x then 2 ^ B.card else 0

private def blockEquiv (B : Finset ι) :
    Finset ι ≃ ↥B.powerset × ↥(Bᶜ).powerset where
  toFun x := (⟨x ∩ B, mem_powerset.mpr inter_subset_right⟩,
              ⟨x \ B, mem_powerset.mpr (by intro e he; simpa using (mem_sdiff.mp he).2)⟩)
  invFun p := p.1.val ∪ p.2.val
  left_inv x := by ext e; simp; tauto
  right_inv := by
    rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    have hab := mem_powerset.mp ha
    have hcb := mem_powerset.mp hc
    apply Prod.ext <;> apply Subtype.ext <;> ext e <;>
      simp [mem_union, mem_inter, mem_sdiff]
    all_goals
      have h₁ : e ∈ a → e ∈ B := fun h => hab h
      have h₂ : e ∈ c → e ∉ B := fun h => mem_compl.mp (hcb h)
      tauto

private lemma split_deletion (B : Finset ι) (a : ↥B.powerset) (c : ↥(Bᶜ).powerset) :
    (a.val ∪ c.val) \ B = c.val := by
  ext e
  have h₁ : e ∈ a.val → e ∈ B := fun h => mem_powerset.mp a.property h
  have h₂ : e ∈ c.val → e ∉ B := fun h => mem_compl.mp (mem_powerset.mp c.property h)
  simp
  tauto

private lemma split_disjoint (B : Finset ι) (a : ↥B.powerset) (c : ↥(Bᶜ).powerset) :
    Disjoint B (a.val ∪ c.val) ↔ a.val = ∅ := by
  have h₁ := mem_powerset.mp a.property
  have h₂ := mem_powerset.mp c.property
  rw [disjoint_left, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e he
    exact h (h₁ he) (mem_union_left _ he)
  · intro h e he hm
    rcases mem_union.mp hm with ha | hc
    · exact h e ha
    · exact mem_compl.mp (h₂ hc) he

theorem sum_erase_block (B : Finset ι) (F : Finset ι → ℝ) :
    (∑ x : Finset ι, F (x \ B)) = ∑ x : Finset ι, weight B x * F x := by
  classical
  let E := (blockEquiv B).symm
  rw [← E.sum_comp (fun x => F (x \ B)), ← E.sum_comp (fun x => weight B x * F x)]
  simp only [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ a : ↥B.powerset, F ((a.val ∪ c.val) \ B)) =
    ∑ a : ↥B.powerset, weight B (a.val ∪ c.val) * F (a.val ∪ c.val)
  let empty : ↥B.powerset := ⟨∅, empty_mem_powerset _⟩
  have hz (a : ↥B.powerset) : a.val = ∅ ↔ a = empty := by change a.val = empty.val ↔ _; exact Subtype.ext_iff.symm
  simp only [split_deletion, weight, split_disjoint, hz]
  simp [empty, Finset.card_powerset]

theorem sum_weight (B : Finset ι) :
    (∑ x : Finset ι, weight B x) = (Fintype.card (Finset ι) : ℝ) := by
  simpa using (sum_erase_block B (fun _ => (1:ℝ))).symm

omit [Fintype ι] in
theorem weight_product (B C x : Finset ι) :
    weight B x * weight C x = 2^(B ∩ C).card * weight (B ∪ C) x := by
  by_cases h : Disjoint B x <;> by_cases k : Disjoint C x <;>
    simp [weight, h, k, disjoint_union_left]
  rw [← pow_add, ← pow_add, ← Finset.card_union_add_card_inter, add_comm (B ∪ C).card]

end Planting

namespace Planting
open Finset
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

noncomputable def density (B : σ → Finset ι) (x : Finset ι) : ℝ :=
  ∑ s, weight (B s) x

theorem density_one (B : σ → Finset ι) :
    (∑ x, density B x) = (Fintype.card (Finset ι):ℝ) * Fintype.card σ := by
  unfold density
  rw [Finset.sum_comm]
  simp [sum_weight, mul_comm]

theorem density_two (B : σ → Finset ι) (a : ℝ)
    (ha : ∀ s, (∑ t, (2:ℝ)^((B s ∩ B t).card)) = a) :
    (∑ x, (density B x)^2) =
      (Fintype.card (Finset ι):ℝ) * Fintype.card σ * a := by
  have pair (s t : σ) :
      (∑ x : Finset ι, weight (B s) x * weight (B t) x) =
      (2:ℝ)^((B s ∩ B t).card) * Fintype.card (Finset ι) := by
    simp_rw [weight_product]
    rw [← Finset.mul_sum, sum_weight]
  calc
    _ = ∑ x, ∑ s, ∑ t, weight (B s) x * weight (B t) x := by
      simp only [density, pow_two, Finset.sum_mul, Finset.mul_sum]
      congr 1; funext x; apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _; ring
    _ = ∑ s, ∑ t, ∑ x, weight (B s) x * weight (B t) x := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.sum_comm]
    _ = _ := by simp_rw [pair, ← Finset.sum_mul, ha]; simp; ring

theorem density_variance (B : σ → Finset ι) (a : ℝ)
    (ha : ∀ s, (∑ t, (2:ℝ)^((B s ∩ B t).card)) = a) :
    (∑ x, (density B x - Fintype.card σ)^2) =
      (Fintype.card (Finset ι):ℝ) * Fintype.card σ * (a - Fintype.card σ) := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, density_one, density_two B a ha]
  simp
  ring

theorem event_square {α : Type*} [Fintype α] (d : α → ℝ) (hz : ∑ x, d x = 0)
    (f : α → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (2 * ∑ x, d x * f x)^2 ≤ (Fintype.card α:ℝ) * ∑ x, (d x)^2 := by
  let g := fun x => 2 * f x - 1
  have hg (x : α) : (g x)^2 = 1 := by rcases hf x with h|h <;> norm_num [g,h]
  have he (x : α) : d x * g x = 2 * (d x * f x) - d x := by dsimp [g]; ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) d g
  simp_rw [he, hg] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, sub_zero] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rwa [mul_comm (Fintype.card α : ℝ)]

theorem sum_erase_event (B : σ → Finset ι) (F : Finset ι → ℝ) :
    (∑ x : Finset ι, ∑ s, F (x \ B s)) = ∑ x, density B x * F x := by
  rw [Finset.sum_comm]; simp_rw [sum_erase_block]; rw [Finset.sum_comm]; simp [density, Finset.sum_mul]

end Planting

namespace Planting

open scoped BigOperators
open Classical

noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

noncomputable def score {α : Type*} (E : α → Prop) (x : α) : ℝ :=
  if E x then 1 else 0

lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp [avg, Fintype.sum_prod_type, Finset.sum_div, div_div, mul_comm]

lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp]

lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  simp [avg, Fintype.card_ne_zero]

lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma abs_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (hf : ∀ x, |f x| ≤ c) : |avg f| ≤ c := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  calc
    |avg f| = |∑ x, f x| / (Fintype.card α : ℝ) := by
      simp [avg, abs_div, abs_of_pos hc]
    _ ≤ (∑ x, |f x|) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ ≤ (∑ _ : α, c) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hf x)) hc.le
    _ = c := avg_const c

lemma avg_score_card {α : Type*} [Fintype α] (E : α → Prop) :
    avg (score E) = ((Finset.univ.filter E).card : ℝ) / Fintype.card α := by
  unfold avg score
  congr 1
  simp

noncomputable def run {α σ : Type*} (f : σ → α → α) :
    (h : ℕ) → α → (Fin h → σ) → α
  | 0, x, _ => x
  | h+1, x, s => f (s 0) (run f h x (fun i => s i.succ))

private def seedEquiv (α σ : Type*) (h : ℕ) :
    (α × (Fin (h+1) → σ)) ≃ (σ × (α × (Fin h → σ))) where
  toFun z := (z.2 0, z.1, fun i => z.2 i.succ)
  invFun z := (z.2.1, Fin.cons z.1 z.2.2)
  left_inv z := by
    ext i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> simp
  right_inv z := by simp

lemma avg_run_succ {α σ : Type*} [Fintype α] [Fintype σ]
    (f : σ → α → α) (h : ℕ) (E : α → Prop) :
    avg (fun z : α × (Fin (h+1) → σ) => score E (run f (h+1) z.1 z.2)) =
      avg (fun s : σ => avg (fun z : α × (Fin h → σ) =>
        score (fun x => E (f s x)) (run f h z.1 z.2))) := by
  exact (avg_equiv (seedEquiv α σ h)
    (fun z => score E (f z.1 (run f h z.2.1 z.2.2)))).trans (avg_prod _)

lemma avg_step_swap {α σ : Type*} [Fintype α] [Fintype σ]
    (f : σ → α → α) (E : α → Prop) :
    avg (fun s : σ => avg (score (fun x => E (f s x)))) =
      avg (fun z : α × σ => score E (f z.2 z.1)) := by
  exact (avg_prod (fun z : σ × α => score E (f z.1 z.2))).symm.trans
    (avg_equiv (Equiv.prodComm σ α) (fun z => score E (f z.2 z.1)))

theorem iterate_deviation {α σ : Type*} [Fintype α] [Nonempty α]
    [Fintype σ] [Nonempty σ] (f : σ → α → α) (ε : ℝ)
    (step : ∀ E : α → Prop,
      |avg (fun z : α × σ => score E (f z.2 z.1)) - avg (score E)| ≤ ε)
    (h : ℕ) (E : α → Prop) :
    |avg (fun z : α × (Fin h → σ) => score E (run f h z.1 z.2)) - avg (score E)| ≤
      (h : ℝ) * ε := by
  induction h generalizing E with
  | zero => simp [run, avg_prod, avg_const]
  | succ h ih =>
    rw [avg_run_succ]
    let u := fun s : σ => avg (fun z : α × (Fin h → σ) =>
      score (fun x => E (f s x)) (run f h z.1 z.2))
    let v := fun s : σ => avg (score (fun x => E (f s x)))
    have hi : |avg u - avg v| ≤ (h : ℝ) * ε := by
      rw [← avg_sub]
      exact abs_avg_le _ _ (fun s => ih (fun x => E (f s x)))
    have hs : |avg v - avg (score E)| ≤ ε := by
      dsimp [v]
      rw [avg_step_swap]
      exact step E
    calc
      |avg u - avg (score E)| ≤ |avg u - avg v| + |avg v - avg (score E)| :=
        abs_sub_le _ _ _
      _ ≤ (h : ℝ) * ε + ε := add_le_add hi hs
      _ = ((h+1 : ℕ) : ℝ) * ε := by push_cast; ring

end Planting

namespace Planting
noncomputable section
open Finset
open scoped Classical

/-- The possible nonloop unordered edges on the labeled vertex set. -/
abbrev E (n : ℕ) := ↥((⊤ : SimpleGraph (Fin n)).edgeSet)

/-- The complete internal edge block of a vertex set. -/
def block {n : ℕ} (s : Finset (Fin n)) : Finset (E n) :=
  univ.filter (fun e => ∀ v ∈ e.val, v ∈ s)

@[simp] theorem mem_block {n : ℕ} (s : Finset (Fin n)) (e : E n) :
    e ∈ block s ↔ ∀ v ∈ e.val, v ∈ s := by simp [block]

theorem block_inter {n : ℕ} (s t : Finset (Fin n)) :
    block s ∩ block t = block (s ∩ t) := by
  ext e
  simp only [mem_inter,mem_block]
  exact ⟨fun ⟨hs,ht⟩ v hv => ⟨hs v hv,ht v hv⟩,
    fun h => ⟨fun v hv => (h v hv).1,fun v hv => (h v hv).2⟩⟩

theorem card_block {n : ℕ} (s : Finset (Fin n)) : (block s).card = s.card.choose 2 := by
  have eqcard : (block s).card =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => e.toFinset ⊆ s)).card := by
    apply Finset.card_nbij (fun e : E n => e.val)
    · intro e he
      apply mem_filter.mpr
      exact ⟨by simpa using e.property,by simpa only [Finset.subset_iff,Sym2.mem_toFinset] using (mem_block s e).mp he⟩
    · intro e he f hf h
      exact Subtype.ext h
    · intro e he
      obtain ⟨he,hsub⟩ := mem_filter.mp he
      have htop : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by simpa using he
      refine ⟨⟨e,htop⟩,?_,rfl⟩
      exact (mem_block s _).mpr (by simpa only [Finset.subset_iff,Sym2.mem_toFinset] using hsub)
  rw [eqcard,SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  have ht : (⊤ : SimpleGraph (Fin n)).induce (s : Set (Fin n)) = ⊤ := by
    ext u v
    simp
  rw [SimpleGraph.edgeFinset_card]
  calc
    Fintype.card ((⊤ : SimpleGraph (Fin n)).induce (s : Set (Fin n))).edgeSet =
        Fintype.card (⊤ : SimpleGraph ↥(s : Set (Fin n))).edgeSet :=
      Fintype.card_congr (Equiv.setCongr (congrArg SimpleGraph.edgeSet ht))
    _ = s.card.choose 2 := by
      rw [←SimpleGraph.edgeFinset_card]
      simpa using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := ↥s))

/-- All graphs, represented without loops or duplicated edge coordinates. -/
def toBits {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (E n) :=
  univ.filter (fun e => e.val ∈ G.edgeSet)

def fromBits {n : ℕ} (F : Finset (E n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (F : Set (E n)))

@[simp] theorem mem_toBits {n : ℕ} (G : SimpleGraph (Fin n)) (e : E n) :
    e ∈ toBits G ↔ e.val ∈ G.edgeSet := by simp [toBits]

@[simp] theorem mem_fromBits {n : ℕ} (F : Finset (E n)) (e : E n) :
    e.val ∈ (fromBits F).edgeSet ↔ e ∈ F := by
  rw [fromBits,SimpleGraph.edgeSet_fromEdgeSet]
  have hnd := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet e.property
  simp only [Set.mem_sdiff,Set.mem_image,Sym2.mem_diagSet]
  constructor
  · rintro ⟨⟨f,hf,he⟩,_⟩
    have : f=e := Subtype.ext he
    simpa [this] using hf
  · intro he
    exact ⟨⟨e,he,rfl⟩,hnd⟩

@[simp] theorem toBits_fromBits {n : ℕ} (F : Finset (E n)) : toBits (fromBits F) = F := by
  ext e
  simp

@[simp] theorem fromBits_toBits {n : ℕ} (G : SimpleGraph (Fin n)) : fromBits (toBits G) = G := by
  ext u v
  rw [fromBits,SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e,he,eqn⟩,_⟩
    have hmem := (mem_toBits G e).mp he
    simpa [eqn] using hmem
  · intro h
    have he : s(u,v) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by simpa using h.ne
    exact ⟨⟨⟨s(u,v),he⟩,(mem_toBits G _).mpr h,rfl⟩,h.ne⟩

def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ Finset (E n) where
  toFun := toBits
  invFun := fromBits
  left_inv := fromBits_toBits
  right_inv := toBits_fromBits

@[simp] theorem graphEquiv_apply (n : ℕ) (G : SimpleGraph (Fin n)) : graphEquiv n G = toBits G := rfl

@[simp] theorem toBits_deleteEdges {n : ℕ} (G : SimpleGraph (Fin n)) (D : Set (Sym2 (Fin n))) :
    toBits (G.deleteEdges D) = toBits G \ univ.filter (fun e : E n => e.val ∈ D) := by
  ext e
  simp [SimpleGraph.edgeSet_deleteEdges]

/-- Deleting all internal edges is exactly erasing the corresponding block. -/
theorem graphEquiv_deleteEdges {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    graphEquiv n (G.deleteEdges {e | ∀ v ∈ e, v ∈ s}) = graphEquiv n G \ block s := by
  simp [graphEquiv_apply,toBits_deleteEdges,block]


end
end Planting

namespace Planting
open scoped BigOperators

abbrev BSub (n b : ℕ) := {u : Finset (Fin n) // u.card = b}

noncomputable def bSubEquiv (n b : ℕ) :
    BSub n b ≃ {u // u ∈ (Finset.univ : Finset (Fin n)).powersetCard b} where
  toFun u := ⟨u.val, by simp [u.property]⟩
  invFun u := ⟨u.val, (Finset.mem_powersetCard.mp u.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_bSub (n b : ℕ) : Fintype.card (BSub n b) = n.choose b := by
  classical
  rw [Fintype.card_congr (bSubEquiv n b)]
  simp

noncomputable def overlapEquiv {n b : ℕ} (s : BSub n b) :
    BSub n b ≃ Σ j : Fin (b + 1),
      {a // a ∈ s.val.powersetCard j.val} ×
      {c // c ∈ s.valᶜ.powersetCard (b - j.val)} where
  toFun t := by
    have hj : (s.val ∩ t.val).card ≤ b :=
      by simpa only [s.property] using
        (Finset.card_le_card (Finset.inter_subset_left : s.val ∩ t.val ⊆ s.val))
    refine ⟨⟨(s.val ∩ t.val).card, by omega⟩,
      ⟨⟨s.val ∩ t.val, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, rfl⟩⟩,
       ⟨t.val \ s.val, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩⟩⟩
    · intro x hx
      simpa using (Finset.mem_sdiff.mp hx).2
    · change (t.val \ s.val).card = b - (s.val ∩ t.val).card
      have := Finset.card_sdiff_add_card_inter t.val s.val
      rw [Finset.inter_comm t.val s.val, t.property] at this
      omega
  invFun q := by
    have ha := Finset.mem_powersetCard.mp q.2.1.property
    have hc := Finset.mem_powersetCard.mp q.2.2.property
    have hd : Disjoint q.2.1.val q.2.2.val := by
      apply Finset.disjoint_left.mpr
      intro x hxa hxc
      have : x ∉ s.val := by simpa using hc.1 hxc
      exact this (ha.1 hxa)
    refine ⟨q.2.1.val ∪ q.2.2.val, ?_⟩
    rw [Finset.card_union_of_disjoint hd, ha.2, hc.2]
    have := q.1.isLt
    omega
  left_inv t := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  right_inv q := by
    rcases q with ⟨⟨j, hj⟩, ⟨a, ha⟩, ⟨c, hc⟩⟩
    have ha' := Finset.mem_powersetCard.mp ha
    have hc' := Finset.mem_powersetCard.mp hc
    have haj : a.card = j := ha'.2
    subst j
    have hi : s.val ∩ (a ∪ c) = a := by
      ext x
      have hax : x ∈ a → x ∈ s.val := fun h => ha'.1 h
      have hcx : x ∈ c → x ∉ s.val := by simpa using (fun h => hc'.1 h)
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have hs : (a ∪ c) \ s.val = c := by
      ext x
      have hax : x ∈ a → x ∈ s.val := fun h => ha'.1 h
      have hcx : x ∈ c → x ∉ s.val := by simpa using (fun h => hc'.1 h)
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    dsimp only
    simp only [hi, hs]
    congr 2
    · exact congrArg Finset.card hi
    · rw [hi]
    · rw [hi]
    · exact (Subtype.heq_iff_coe_eq (fun z => by rw [hi])).mpr rfl
    · exact (Subtype.heq_iff_coe_eq (fun z => by rw [hi])).mpr rfl


theorem overlap_weight {n b : ℕ} (s : BSub n b) (w : ℕ → ℕ) :
    ∑ t : BSub n b, w (s.val ∩ t.val).card =
      ∑ j ∈ Finset.range (b + 1), b.choose j * (n-b).choose (b-j) * w j := by
  classical
  calc
    _ = ∑ q : Σ j : Fin (b+1),
        {a // a ∈ s.val.powersetCard j.val} ×
        {c // c ∈ s.valᶜ.powersetCard (b-j.val)}, w q.1.val := by
      apply Fintype.sum_equiv (overlapEquiv s)
      intro t
      rfl
    _ = _ := by
      simp only [Fintype.sum_sigma, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, smul_eq_mul]
      simp only [s.property, Finset.card_compl, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range
        (fun j => b.choose j * (n-b).choose (b-j) * w j) (b+1)

end Planting

namespace Planting

open Classical

noncomputable def dropSeed {n b : ℕ} (s : {u : Finset (Fin n) // u.card = b})
    (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∀ v ∈ e, v ∈ s.val}

lemma run_dropSeed {n b : ℕ} (h : ℕ) (G : SimpleGraph (Fin n))
    (seeds : Fin h → {u : Finset (Fin n) // u.card = b}) :
    run dropSeed h G seeds = G.deleteEdges {e | ∃ i, ∀ v ∈ e, v ∈ (seeds i).val} := by
  induction h with
  | zero => ext u v; simp [run]
  | succ h ih =>
    simp only [run, dropSeed, ih, SimpleGraph.deleteEdges_deleteEdges]
    congr 1
    ext e
    simp [Fin.exists_fin_succ, or_comm]

/-- Abstract one-step estimate at the error required for h independent plantings. -/
def OneStepBound : Prop :=
  ∀ (n b h : ℕ), b ≤ n →
    let A := ∑ j ∈ Finset.range (b + 1),
      b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    16 * h ^ 2 * (A - n.choose b) ≤ n.choose b → 0 < h →
    ∀ E : SimpleGraph (Fin n) → Prop,
      |avg (fun z : SimpleGraph (Fin n) × {u : Finset (Fin n) // u.card = b} =>
        score E (dropSeed z.2 z.1)) - avg (score E)| ≤ (1 / 8 : ℝ) / (h : ℝ)

theorem h1_of_oneStep (step : OneStepBound) : OMA.R_erdos_1156_R1.H1 := by
  dsimp only [OMA.R_erdos_1156_R1.H1]
  intro n b h hb budget E
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hb)
  let : Nonempty {u : Finset (Fin n) // u.card = b} := ⟨⟨s, hs⟩⟩
  let Ω := SimpleGraph (Fin n) × (Fin h → {u : Finset (Fin n) // u.card = b})
  have marginal : avg (fun z : Ω => score E z.1) = avg (score E) := by
    rw [avg_prod]
    simp only [avg_const]
  by_cases hh : h = 0
  · subst h
    have eqPlant (z : SimpleGraph (Fin n) ×
        (Fin 0 → {u : Finset (Fin n) // u.card = b})) :
        z.1.deleteEdges {e | ∃ i, ∀ v ∈ e, v ∈ (z.2 i).val} = z.1 := by
      ext u v
      simp
    simp only [eqPlant, sub_self, abs_zero]
    norm_num
  · have pos : 0 < h := Nat.pos_of_ne_zero hh
    have bound := iterate_deviation (@dropSeed n b) ((1 / 8 : ℝ) / h)
      (step n b h hb budget pos) h E
    simp only [run_dropSeed] at bound
    have cancel : (h : ℝ) * ((1 / 8 : ℝ) / h) = 1 / 8 := by
      have hnz : (h : ℝ) ≠ 0 := by exact_mod_cast hh
      field_simp
    rw [cancel, ← marginal] at bound
    change |avg (score (fun z : Ω => E (z.1.deleteEdges
      {e | ∃ i, ∀ v ∈ e, v ∈ (z.2 i).val}))) -
      avg (score (fun z : Ω => E z.1))| ≤ 1 / 8 at bound
    simpa only [avg_score_card] using bound

end Planting

namespace Planting
open Finset

theorem erase_bound {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Nonempty σ]
    (B : σ → Finset ι) (a h : ℕ) (hh : 0 < h)
    (ha : ∀ s, (∑ t, (2:ℝ)^((B s ∩ B t).card)) = (a:ℝ))
    (budget : 16*h^2*(a - Fintype.card σ) ≤ Fintype.card σ)
    (E : Finset ι → Prop) :
    |avg (fun z : Finset ι × σ => score E (z.1 \ B z.2)) - avg (score E)| ≤
      (1/8 : ℝ) / h := by
  classical
  let m : ℝ := Fintype.card (Finset ι)
  let c : ℝ := Fintype.card σ
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  let d := fun x => density B x - c
  let F := score E
  let S := ∑ x, d x * F x
  have hzero : ∑ x, d x = 0 := by simp [d, c, sum_sub_distrib, density_one, mul_comm]
  have hsq : (2*S)^2 ≤ m*(m*c*(a-c)) := by
    have hf (x : Finset ι) : F x = 0 ∨ F x = 1 := by by_cases he : E x <;> simp [F, score, he]
    have hs := event_square d hzero F hf
    dsimp only [d] at hs
    rw [density_variance B a ha] at hs
    exact hs
  have hb : 16*(h:ℝ)^2*((a:ℝ)-c) ≤ c := by
    calc
      _ ≤ 16*(h:ℝ)^2*↑(a - Fintype.card σ) := by
        gcongr
        dsimp [c]
        by_cases hl : Fintype.card σ ≤ a
        · rw [Nat.cast_sub hl]
        · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
          exact sub_nonpos.mpr (by exact_mod_cast (by omega : a ≤ Fintype.card σ))
      _ ≤ _ := by dsimp [c]; exact_mod_cast budget
  have hbig : (8*(h:ℝ)*S)^2 ≤ (m*c)^2 := calc
    _ = 16*(h:ℝ)^2*(2*S)^2 := by ring
    _ ≤ 16*(h:ℝ)^2*(m*(m*c*(a-c))) := by gcongr
    _ = (m*m*c)*(16*(h:ℝ)^2*((a:ℝ)-c)) := by ring
    _ ≤ (m*m*c)*c := by gcongr
    _ = _ := by ring
  have hbound : |8*(h:ℝ)*S| ≤ m*c :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hm.le hc.le)).mp (by rwa [sq_abs])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 8*(h:ℝ))] at hbound
  have hmean : avg (fun z : Finset ι × σ => F (z.1 \ B z.2)) - avg F = S/(m*c) := by
    unfold avg
    rw [Fintype.sum_prod_type, sum_erase_event B F, Fintype.card_prod, Nat.cast_mul]
    change (∑ x, density B x * F x) / (m*c) - (∑ x, F x) / m = S/(m*c)
    dsimp only [S, d]
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    field_simp
  change |avg (fun z : Finset ι × σ => F (z.1 \ B z.2)) - avg F| ≤ _
  rw [hmean, abs_div, abs_of_pos (mul_pos hm hc), div_le_div_iff₀ (mul_pos hm hc) hh']
  linarith

end Planting

namespace Planting
open Finset

theorem oneStep : OneStepBound := by
  classical
  intro n b h hb
  let a := ∑ j ∈ Finset.range (b+1), b.choose j * (n-b).choose (b-j) * 2^j.choose 2
  change 16*h^2*(a - n.choose b) ≤ n.choose b → _
  intro budget hh event
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hb)
  let : Nonempty (BSub n b) := ⟨⟨s,hs⟩⟩
  let B : BSub n b → Finset (E n) := fun t => block t.val
  have row (s : BSub n b) : (∑ t, (2:ℝ)^((B s ∩ B t).card)) = (a:ℝ) := by
    simp only [B,block_inter,card_block]
    exact_mod_cast overlap_weight s (fun j => 2^j.choose 2)
  have hbgt : 16*h^2*(a - Fintype.card (BSub n b)) ≤ Fintype.card (BSub n b) := by
    simpa only [card_bSub] using budget
  let e := graphEquiv n
  let event' := fun x => event (e.symm x)
  have H := erase_bound B a h hh row hbgt event'
  have changeLeft : avg (fun z : SimpleGraph (Fin n) × BSub n b =>
      score event (dropSeed z.2 z.1)) =
      avg (fun z : Finset (E n) × BSub n b => score event' (z.1 \ B z.2)) := by
    rw [← avg_equiv (e.prodCongr (Equiv.refl (BSub n b)))
      (fun z : Finset (E n) × BSub n b => score event' (z.1 \ B z.2))]
    congr 1
    funext z
    change score event (dropSeed z.2 z.1) = score event' (graphEquiv n z.1 \ block z.2.val)
    rw [← graphEquiv_deleteEdges]
    change score event (dropSeed z.2 z.1) = score event ((graphEquiv n).symm ((graphEquiv n) (dropSeed z.2 z.1)))
    rw [Equiv.symm_apply_apply]
  have changeRight : avg (score event) = avg (score event') := by
    rw [← avg_equiv e (score event')]
    congr 1
    funext x
    simp [event', score]
  rw [changeLeft, changeRight]
  exact H

end Planting

theorem OMA.solution : OMA.R_erdos_1156_R1.H1 := Planting.h1_of_oneStep Planting.oneStep
