import OMAStatements.S_arxiv_2608_27425
import Mathlib

namespace WebEnergy

open OMA.S_arxiv_2608_27425 Finset Relation

variable {v e f n : ℕ} {D : Diagram v e} {w : Fin e → ℕ}

private def grad (J : HalfPlaneDual D f) (p : Fin f → ℤ) (a : Fin e) : ℤ :=
  p (J.right a) - p (J.left a)

private theorem grad_injective (J : HalfPlaneDual D f) {p q : Fin f → ℤ}
    (hp : p J.exterior = 0) (hq : q J.exterior = 0)
    (he : grad J p = grad J q) : p = q := by
  have hz : D.Circulation (fun _ => 0) := by
    intro x _
    simp [Diagram.boundary]
  obtain ⟨z,hz,huni⟩ := (J.gradients _).1 hz
  let d : {p : Fin f → ℤ // p J.exterior = 0} := ⟨fun x => p x - q x, by simp [hp,hq]⟩
  let zero : {p : Fin f → ℤ // p J.exterior = 0} := ⟨fun _ => 0,rfl⟩
  have hd : ∀ a, (0:ℤ) = d.val (J.right a) - d.val (J.left a) := by
    intro a
    have h := congrFun he a
    dsimp [grad] at h
    dsimp [d]
    omega
  have heq : d = zero := (huni d hd).trans (huni zero (by simp [zero])).symm
  funext x
  have h : p x - q x = 0 := congrFun (congrArg Subtype.val heq) x
  omega

private theorem grad_circ (J : HalfPlaneDual D f) (p : Fin f → ℤ) :
    D.Circulation (grad J p) := by
  let q : {p : Fin f → ℤ // p J.exterior = 0} := ⟨fun x => p x-p J.exterior,by simp⟩
  apply (J.gradients _).2
  refine ⟨q,fun a => by dsimp [q,grad]; omega,?_⟩
  intro t ht
  apply Subtype.ext
  apply grad_injective J t.property q.property
  funext a
  have h := ht a
  dsimp [grad,q] at h ⊢
  omega

private theorem boundary_sub (D : Diagram v e) (p q : Fin e → ℤ) (x : Fin v) :
    D.boundary (fun a => p a-q a) x = D.boundary p x-D.boundary q x := by
  simp [Diagram.boundary,mul_sub,sum_sub_distrib]

private def level (J : HalfPlaneDual D f) (h : Fin f → ℤ) (a : Fin e) : ℤ :=
  max (h (J.left a)) (h (J.right a))

private def indicator (h : Fin f → ℤ) (l : ℤ) (p : Fin f) : ℤ :=
  if l ≤ h p then 1 else 0

private theorem slice_eq (J : HalfPlaneDual D f) (h : Fin f → ℤ)
    (hb : ∀ a, -1 ≤ grad J h a ∧ grad J h a ≤ 1) (l : ℤ) (a : Fin e) :
    grad J (indicator h l) a = if level J h a = l then grad J h a else 0 := by
  have hh := hb a
  unfold grad at hh
  dsimp [grad, indicator, level]
  by_cases hl : l ≤ h (J.left a) <;> by_cases hr : l ≤ h (J.right a) <;>
    by_cases he : max (h (J.left a)) (h (J.right a)) = l <;> simp [hl,hr,he] <;> omega

private theorem adjacent_levels (J : HalfPlaneDual D f) (h : Fin f → ℤ)
    (hb : ∀ a, -1 ≤ grad J h a ∧ grad J h a ≤ 1) {a b : Fin e}
    (ha : grad J h a ≠ 0) (hb' : grad J h b ≠ 0) (hab : D.Adjacent a b) :
    level J h a = level J h b := by
  classical
  obtain ⟨x,hx,hax,hbx⟩ := hab
  let T (l : ℤ) : Finset (Fin e) := univ.filter fun r =>
    D.sign x r ≠ 0 ∧ grad J h r ≠ 0 ∧ level J h r = l
  have card_ge (r : Fin e) (hs : D.sign x r ≠ 0) (hgr : grad J h r ≠ 0) :
      2 ≤ (T (level J h r)).card := by
    have hr : r ∈ T (level J h r) := by simp [T,hs,hgr]
    by_contra! hc
    have hcard : (T (level J h r)).card = 1 := by
      have := card_pos.mpr ⟨r, hr⟩
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp hcard
    have he : r = z := by simpa [hz] using hr
    subst z
    have hv := grad_circ J (indicator h (level J h r)) x hx
    unfold Diagram.boundary at hv
    have singleton_sum :
        (∑ a : Fin e, D.sign x a * grad J (indicator h (level J h r)) a) =
          D.sign x r * grad J h r := by
      rw [sum_eq_single r]
      · rw [slice_eq J h hb,if_pos rfl]
      · intro b hb' hbr
        rw [slice_eq J h hb]
        have no : b ∉ T (level J h r) := by simp [hz,hbr]
        dsimp [T] at no
        simp only [mem_filter,mem_univ,true_and] at no
        by_cases h₁ : D.sign x b = 0
        · simp [h₁]
        by_cases h₂ : grad J h b = 0
        · simp [h₂]
        by_cases h₃ : level J h b = level J h r
        · exact (no ⟨h₁,h₂,h₃⟩).elim
        · simp [h₃]
      · simp
    rw [singleton_sum] at hv
    exact (mul_ne_zero hs hgr) hv
  by_contra unequal
  have hd : Disjoint (T (level J h a)) (T (level J h b)) := by
    apply disjoint_left.mpr
    intro c hc₁ hc₂
    have hl₁ : level J h c = level J h a := (mem_filter.mp hc₁).2.2.2
    have hl₂ : level J h c = level J h b := (mem_filter.mp hc₂).2.2.2
    exact unequal (hl₁.symm.trans hl₂)
  have hsub : T (level J h a) ∪ T (level J h b) ⊆
      univ.filter (fun c => D.tail c = some x ∨ D.head c = some x) := by
    intro c hc
    have hs : D.sign x c ≠ 0 := by
      rcases mem_union.mp hc with hh|hh
      · exact (mem_filter.mp hh).2.1
      · exact (mem_filter.mp hh).2.1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! hn
    exact hs (by simp [Diagram.sign,hn.1,hn.2])
  have hm := card_le_card hsub
  rw [card_union_of_disjoint hd,D.degree x,hx,if_pos rfl] at hm
  have h₁ := card_ge a hax ha
  have h₂ := card_ge b hbx hb'
  omega


private def differs (s : D.Stranding n w) (i j : Fin n) (a : Fin e) : Prop :=
  s.val i a ≠ s.val j a

private theorem component_symm (s : D.Stranding n w) (i j : Fin n) {a b : Fin e}
    (h : D.StrandComponent s.val i j a b) : D.StrandComponent s.val i j b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨⟨x,hx,h₁,h₂⟩,hi,hj⟩ := hstep
    exact (ReflTransGen.single ⟨⟨x,hx,h₂,h₁⟩,hj,hi⟩).trans ih

private theorem component_diff (s : D.Stranding n w) (i j : Fin n) {a b : Fin e}
    (ha : differs s i j a) (h : D.StrandComponent s.val i j a b) : differs s i j b := by
  induction h with
  | refl => exact ha
  | tail _ hw _ => exact hw.2.2

private theorem restricted_circ (s : D.Stranding n w) (i j : Fin n) (B : Finset (Fin e))
    (hB : ∀ a b, a ∈ B → differs s i j a → differs s i j b → D.Adjacent a b → b ∈ B) :
    D.Circulation (fun a => if a ∈ B then s.val i a-s.val j a else 0) := by
  intro x hx
  by_cases h : ∃ a ∈ B, D.sign x a ≠ 0 ∧ differs s i j a
  · obtain ⟨a,ha,ha₁,ha₂⟩ := h
    have hsum := s.property.2.2 i j x hx
    unfold Diagram.boundary at *
    refine Eq.trans ?_ hsum
    apply sum_congr rfl
    intro b _
    by_cases hb : b ∈ B
    · simp [hb]
    · by_cases hb₁ : D.sign x b = 0
      · simp [hb₁]
      · have he : s.val i b = s.val j b := by
          by_contra hn
          exact hb (hB a b ha ha₂ hn ⟨x,hx,ha₁,hb₁⟩)
        simp [he,hb]
  · unfold Diagram.boundary
    apply sum_eq_zero
    intro b _
    by_cases hb : b ∈ B
    · by_cases hs : D.sign x b = 0
      · simp [hs]
      · have he : s.val i b = s.val j b := by
          by_contra hn
          exact h ⟨b,hb,hs,hn⟩
        simp [he]
    · simp [hb]

private def swapBits (s : D.Stranding n w) (i j : Fin n) (B : Finset (Fin e))
    (k : Fin n) (a : Fin e) : ℤ :=
  if a ∈ B then s.val (Equiv.swap i j k) a else s.val k a

private theorem swapWeights (s : D.Stranding n w) (i j : Fin n) (B : Finset (Fin e))
    (a : Fin e) : (∑ k, swapBits s i j B k a) = w a := by
  by_cases h : a ∈ B
  · simp only [swapBits,h,if_true]
    exact (Fintype.sum_equiv (Equiv.swap i j) _ _ (fun _ => rfl)).trans (s.property.2.1 a)
  · simpa only [swapBits,h,if_false] using s.property.2.1 a

private theorem mask_circ (s : D.Stranding n w) (i j k : Fin n) (_hij : i ≠ j)
    (B : Finset (Fin e))
    (hB : ∀ a b, a ∈ B → differs s i j a → differs s i j b → D.Adjacent a b → b ∈ B) :
    D.Circulation (fun a => swapBits s i j B k a-s.val k a) := by
  have hc := restricted_circ s i j B hB
  intro x hx
  have hzero := hc x hx
  unfold Diagram.boundary at hzero ⊢
  by_cases hi : k = i
  · subst k
    have he (a : Fin e) : swapBits s i j B i a-s.val i a =
        -(if a ∈ B then s.val i a-s.val j a else 0) := by
      by_cases ha : a ∈ B <;> simp [swapBits,ha]
    simp_rw [he,mul_neg,sum_neg_distrib,hzero,neg_zero]
  · by_cases hj : k = j
    · subst k
      have he (a : Fin e) : swapBits s i j B j a-s.val j a =
          (if a ∈ B then s.val i a-s.val j a else 0) := by
        by_cases ha : a ∈ B <;> simp [swapBits,ha]
      simpa only [he] using hzero
    · simp [swapBits,hi,hj,Equiv.swap_apply_of_ne_of_ne]

private def swapStranding (s : D.Stranding n w) (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Fin e))
    (hB : ∀ a b, a ∈ B → differs s i j a → differs s i j b → D.Adjacent a b → b ∈ B) :
    D.Stranding n w := by
  refine ⟨swapBits s i j B, ?_,swapWeights s i j B, ?_⟩
  · intro k a
    by_cases h : a ∈ B
    · simpa [swapBits,h] using s.property.1 (Equiv.swap i j k) a
    · simpa [swapBits,h] using s.property.1 k a
  · intro k l x hx
    rw [boundary_sub]
    have hk := mask_circ s i j k hij B hB x hx
    have hl := mask_circ s i j l hij B hB x hx
    have hs := s.property.2.2 k l x hx
    rw [boundary_sub] at hk hl hs
    omega

private theorem swap_differs (s : D.Stranding n w) (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Fin e)) (hB) (a : Fin e) :
    differs (swapStranding s i j hij B hB) i j a ↔ differs s i j a := by
  by_cases hb : a ∈ B
  · simp [differs,swapStranding,swapBits,hb,eq_comm]
  · simp [differs,swapStranding,swapBits,hb]

private theorem swap_component (s : D.Stranding n w) (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Fin e)) (hB) (a b : Fin e) :
    D.StrandComponent (swapStranding s i j hij B hB).val i j a b ↔
      D.StrandComponent s.val i j a b := by
  unfold Diagram.StrandComponent
  change Relation.ReflTransGen
    (fun r t => D.Adjacent r t ∧ differs (swapStranding s i j hij B hB) i j r ∧
      differs (swapStranding s i j hij B hB) i j t) a b ↔
    Relation.ReflTransGen (fun r t => D.Adjacent r t ∧ differs s i j r ∧ differs s i j t) a b
  simp only [swap_differs]


private theorem swap_reachable (i j : Fin n) (hij : i < j) (B : Finset (Fin e))
    (s : D.Stranding n w) (hDiff : ∀ a ∈ B, differs s i j a)
    (hB : ∀ a b, a ∈ B → differs s i j a → differs s i j b → D.Adjacent a b → b ∈ B) :
    ∃ t : D.Stranding n w, ReflTransGen Reversal s t ∧ t.val = swapBits s i j B := by
  classical
  induction B using Finset.strongInductionOn generalizing s with
  | _ B ih =>
    by_cases hEmpty : B = ∅
    · subst B
      exact ⟨s,.refl,by funext k a; simp [swapBits]⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let C := (univ : Finset (Fin e)).filter fun b => D.StrandComponent s.val i j a b
    have memC {b : Fin e} : b ∈ C ↔ D.StrandComponent s.val i j a b := by simp [C]
    have hC : ∀ c d, c ∈ C → differs s i j c → differs s i j d → D.Adjacent c d → d ∈ C := by
      intro c d hc hf hg hcd
      exact memC.mpr (.tail (memC.mp hc) ⟨hcd,hf,hg⟩)
    have hCa : a ∈ C := memC.mpr .refl
    let u := swapStranding s i j hij.ne C hC
    have hrev : Reversal s u := by
      refine ⟨i,j,a,hij,hDiff a ha,?_⟩
      intro k b
      change swapBits s i j C k b = _
      by_cases hb : b ∈ C
      · simp [swapBits,hb,memC.mp hb]
      · have hn : ¬ D.StrandComponent s.val i j a b := fun h => hb (memC.mpr h)
        simp [swapBits,hb,hn]
    have hlt : B \ C ⊂ B := by
      apply ssubset_iff_subset_not_subset.mpr
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h ha)).2 hCa⟩
    have hDiff' : ∀ c ∈ B \ C, differs u i j c :=
      fun c hc => (swap_differs s i j hij.ne C hC c).2 (hDiff c (mem_sdiff.mp hc).1)
    have hB' : ∀ c d, c ∈ B \ C → differs u i j c → differs u i j d → D.Adjacent c d →
        d ∈ B \ C := by
      intro c d hc hh hg had
      have hhc := (swap_differs s i j hij.ne C hC c).1 hh
      have hgd := (swap_differs s i j hij.ne C hC d).1 hg
      refine mem_sdiff.mpr ⟨hB c d (mem_sdiff.mp hc).1 hhc hgd had,?_⟩
      intro hd
      obtain ⟨x,hx,hcx,hdx⟩ := had
      exact (mem_sdiff.mp hc).2 (hC d c hd hgd hhc ⟨x,hx,hdx,hcx⟩)
    obtain ⟨t,ht,he⟩ := ih (B \ C) hlt u hDiff' hB'
    refine ⟨t,(ReflTransGen.single hrev).trans ht,?_⟩
    have hclosed : ∀ b, D.StrandComponent s.val i j a b → b ∈ B := by
      intro b hc
      induction hc with
      | refl => exact ha
      | tail _ hs ih => exact hB _ _ ih hs.2.1 hs.2.2 hs.1
    have hsub : C ⊆ B := fun _ hb => hclosed _ (memC.mp hb)
    rw [he]
    funext k b
    have hu (q : Fin n) : u.val q b = swapBits s i j C q b := rfl
    by_cases hb : b ∈ B <;> by_cases hc : b ∈ C
    · simp [swapBits,hb,hc,hu]
    · simp [swapBits,hb,hc,hu]
    · exact (hb (hsub hc)).elim
    · simp [swapBits,hb,hc,hu]

private theorem reversal_symm {s t : D.Stranding n w} (h : Reversal s t) : Reversal t s := by
  classical
  obtain ⟨i,j,a,hij,ha,hs⟩ := h
  let C := (univ : Finset (Fin e)).filter fun b => D.StrandComponent s.val i j a b
  have hc {b : Fin e} : b ∈ C ↔ D.StrandComponent s.val i j a b := by simp [C]
  have hC : ∀ b c, b ∈ C → differs s i j b → differs s i j c → D.Adjacent b c → c ∈ C := by
    intro b c hb hb' hc' hbc
    exact hc.mpr (.tail (hc.mp hb) ⟨hbc,hb',hc'⟩)
  have ht : t = swapStranding s i j hij.ne C hC := by
    apply Subtype.ext
    funext k b
    simp only [hs,swapStranding,swapBits,hc]
  refine ⟨i,j,a,hij,?_ ,?_⟩
  · rw [ht]
    exact (swap_differs s i j hij.ne C hC a).2 ha
  · intro k b
    have hh : D.StrandComponent t.val i j a b ↔ D.StrandComponent s.val i j a b := by
      rw [ht]
      exact swap_component s i j hij.ne C hC a b
    by_cases hb : D.StrandComponent s.val i j a b
    · rw [if_pos (hh.mpr hb),hs,if_pos hb]
      change s.val k b = s.val (Equiv.swapCore i j (Equiv.swapCore i j k)) b
      rw [Equiv.swapCore_swapCore]
    · rw [if_neg (fun ht => hb (hh.mp ht)),hs,if_neg hb]

private theorem reachable_symm {s t : D.Stranding n w}
    (h : ReflTransGen Reversal s t) : ReflTransGen Reversal t s := by
  induction h with
  | refl => exact .refl
  | tail _ hr ih => exact (ReflTransGen.single (reversal_symm hr)).trans ih


private theorem color_boundary_sum (s : D.Stranding n w) (x : Fin v) :
    (∑ i, D.boundary (s.val i) x) = D.boundary (fun a => (w a : ℤ)) x := by
  unfold Diagram.boundary
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum,s.property.2.1]

private theorem color_boundary (s : D.Stranding n w) (i : Fin n) (x : Fin v)
    (hx : D.interior x = true) :
    (n:ℤ)*D.boundary (s.val i) x = D.boundary (fun a => (w a : ℤ)) x := by
  have b (j : Fin n) := s.property.2.2 i j x hx
  simp only [boundary_sub,sub_eq_zero] at b
  rw [← color_boundary_sum s x]
  simp_rw [← b]
  simp

private theorem color_circ (s t : D.Stranding n w) (i j : Fin n) :
    D.Circulation (fun a => s.val i a-t.val j a) := by
  intro x hx
  rw [boundary_sub,sub_eq_zero]
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have h := (color_boundary s i x hx).trans (color_boundary t j x hx).symm
  exact mul_left_cancel₀ hn h

private noncomputable def potential (J : HalfPlaneDual D f) (ref : D.Stranding n w)
    (l : Fin n) (s : D.Stranding n w) (i : Fin n) : {p : Fin f → ℤ // p J.exterior=0} :=
  ((J.gradients _).1 (color_circ s ref i l)).exists.choose

private theorem potential_spec (J : HalfPlaneDual D f) (ref : D.Stranding n w)
    (l : Fin n) (s : D.Stranding n w) (i : Fin n) (a : Fin e) :
    grad J (potential J ref l s i).val a = s.val i a-ref.val l a :=
  (((J.gradients _).1 (color_circ s ref i l)).exists.choose_spec a).symm

private theorem potential_sum (J : HalfPlaneDual D f) (ref : D.Stranding n w)
    (l : Fin n) (s t : D.Stranding n w) (x : Fin f) :
    (∑ i, (potential J ref l s i).val x) = ∑ i, (potential J ref l t i).val x := by
  have p0 (u : D.Stranding n w) : (∑ i, (potential J ref l u i).val J.exterior)=0 := by
    apply sum_eq_zero
    intro i _
    exact (potential J ref l u i).property
  apply congrFun (grad_injective J (p0 s) (p0 t) ?_) x
  funext a
  have g (u : D.Stranding n w) :
      grad J (fun x => ∑ i, (potential J ref l u i).val x) a =
      (w a : ℤ) - (n:ℤ)*ref.val l a := by
    unfold grad
    rw [← sum_sub_distrib]
    change (∑ i, grad J (potential J ref l u i).val a) = _
    simp_rw [potential_spec]
    rw [sum_sub_distrib,u.property.2.1]
    simp
  rw [g s,g t]

private theorem grad_diff_bound (J : HalfPlaneDual D f) (ref : D.Stranding n w)
    (l : Fin n) (s : D.Stranding n w) (i j : Fin n) (a : Fin e) :
    grad J (fun x => (potential J ref l s i).val x-(potential J ref l s j).val x) a
      = s.val i a-s.val j a := by
  have h₁ := potential_spec J ref l s i a
  have h₂ := potential_spec J ref l s j a
  dsimp [grad] at *
  omega


private theorem parity_gradient (J : HalfPlaneDual D f) (h : Fin f → ℤ) (a : Fin e)
    (hb : -1 ≤ grad J h a ∧ grad J h a ≤ 1) :
    grad J (fun x => -(h x % 2)) a =
      if grad J h a ≠ 0 ∧ level J h a % 2 = 1 then -grad J h a else grad J h a := by
  dsimp [grad,level] at *
  by_cases h₁ : h (J.left a) ≤ h (J.right a)
  · simp only [max_eq_right h₁]
    by_cases h₂ : h (J.left a) = h (J.right a)
    · simp [h₂]
    · have h₃ : h (J.right a) = h (J.left a)+1 := by omega
      by_cases h₄ : h (J.right a)%2=1 <;> simp [h₃] at * <;> omega
  · have hle : h (J.right a) ≤ h (J.left a) := by omega
    simp only [max_eq_left hle]
    have h₂ : h (J.left a) = h (J.right a)+1 := by omega
    by_cases h₃ : h (J.left a)%2=1 <;> simp [h₂] at * <;> omega

private theorem pair_round_difference (x y : ℤ) : (x+y)/2-(x+y-(x+y)/2) = -((x-y)%2) := by
  omega

private theorem round_pair (J : HalfPlaneDual D f) (ref : D.Stranding n w)
    (l : Fin n) (s : D.Stranding n w) {i j : Fin n} (hij : i < j) :
    let P := fun k => (potential J ref l s k).val
    ∃ t : D.Stranding n w, ReflTransGen Reversal s t ∧
      let Q := fun k => (potential J ref l t k).val
      (∀ x, Q i x = (P i x+P j x)/2) ∧
      (∀ x, Q j x = P i x+P j x-(P i x+P j x)/2) ∧
      ∀ k, k ≠ i → k ≠ j → Q k = P k := by
  classical
  let P := fun k => (potential J ref l s k).val
  let h := fun x => P i x-P j x
  have hd (a : Fin e) : grad J h a = s.val i a-s.val j a := grad_diff_bound J ref l s i j a
  have hb (a : Fin e) : -1 ≤ grad J h a ∧ grad J h a ≤ 1 := by
    rw [hd]
    have h₁ := s.property.1 i a
    have h₂ := s.property.1 j a
    omega
  let B : Finset (Fin e) := univ.filter fun a =>
    grad J h a ≠ 0 ∧ level J h a % 2 = 1
  have memB (a : Fin e) : a ∈ B ↔ grad J h a ≠ 0 ∧ level J h a % 2 = 1 := by simp [B]
  have hDiff (a : Fin e) (ha : a ∈ B) : differs s i j a := by
    have hh := (memB a).1 ha
    rw [hd] at hh
    exact fun he => hh.1 (sub_eq_zero.mpr he)
  have hB (a b : Fin e) (ha : a ∈ B) (ha₁ : differs s i j a)
      (hb₁ : differs s i j b) (hab : D.Adjacent a b) : b ∈ B := by
    have hga := (memB a).1 ha
    have hg : grad J h b ≠ 0 := by
      rw [hd,sub_ne_zero]
      exact hb₁
    have heq := adjacent_levels J h hb (a := a) (b := b) hga.1 hg hab
    exact (memB b).2 ⟨hg, (congrArg (fun z : ℤ => z % 2) heq).symm.trans hga.2⟩
  obtain ⟨t,ht,he⟩ := swap_reachable i j hij B s hDiff hB
  refine ⟨t,ht,?_⟩
  let Q := fun k => (potential J ref l t k).val
  let low := fun x => (P i x + P j x)/2
  let high := fun x => P i x + P j x - low x
  have hzero (k : Fin n) : P k J.exterior=0 := (potential J ref l s k).property
  have qzero (k : Fin n) : Q k J.exterior=0 := (potential J ref l t k).property
  have hlow : low J.exterior=0 := by simp [low,hzero]
  have hhigh : high J.exterior=0 := by simp [high,hlow,hzero]
  have qp (k : Fin n) (a : Fin e) : grad J (Q k) a = t.val k a-ref.val l a :=
    potential_spec J ref l t k a
  have pp (k : Fin n) (a : Fin e) : grad J (P k) a = s.val k a-ref.val l a :=
    potential_spec J ref l s k a
  have hsum (a : Fin e) : t.val i a+t.val j a = s.val i a+s.val j a := by
    rw [he]
    by_cases ha : a ∈ B <;> simp [swapBits,ha,add_comm]
  have hnewd (a : Fin e) : t.val i a-t.val j a = grad J (fun x => -(h x % 2)) a := by
    rw [parity_gradient J h a (hb a),he]
    by_cases ha : a ∈ B
    · simp [(memB a).mp ha,hd,swapBits,ha] <;> omega
    · have hnot : ¬ (grad J h a ≠ 0 ∧ level J h a % 2 = 1) :=
        fun hh => ha ((memB a).mpr hh)
      rw [if_neg hnot,hd]
      simp [swapBits,ha]
  have hd' (x : Fin f) : low x-high x = -(h x%2) := pair_round_difference (P i x) (P j x)
  have he' (a : Fin e) : grad J (Q i) a = grad J low a ∧ grad J (Q j) a = grad J high a := by
    have hl := qp i a
    have hr := qp j a
    have hlo := pp i a
    have hhi := pp j a
    have hs := hsum a
    have hd := hnewd a
    have hdR := hd' (J.right a)
    have hdL := hd' (J.left a)
    have hsR : low (J.right a)+high (J.right a)=P i (J.right a)+P j (J.right a) := by simp [high]
    have hsL : low (J.left a)+high (J.left a)=P i (J.left a)+P j (J.left a) := by simp [high]
    dsimp [grad] at *
    omega
  refine ⟨congrFun (grad_injective J (qzero i) hlow (funext fun a => (he' a).1)),
    congrFun (grad_injective J (qzero j) hhigh (funext fun a => (he' a).2)),?_⟩
  intro k hki hkj
  apply grad_injective J (qzero k) (hzero k)
  funext a
  rw [qp,pp,he]
  simp [swapBits,Equiv.swap_apply_of_ne_of_ne hki hkj]


private def sqScore (m a x : ℤ) : ℤ := (m*x-a)^2

private theorem rounded_score (m a b x y : ℤ) (hm : 0 < m) (hab : a < b) (hba : b - a < m) :
    let u := (x+y)/2
    let z := x+y-u
    sqScore m a u+sqScore m b z ≤ sqScore m a x+sqScore m b y ∧
    ((x-y < -1 ∨ 0 < x-y) →
      sqScore m a u+sqScore m b z < sqScore m a x+sqScore m b y) := by
  dsimp only
  let u := (x+y)/2
  let z := x+y-u
  let d := x-y
  let r := u-z
  change sqScore m a u + sqScore m b z ≤ sqScore m a x + sqScore m b y ∧
    ((d < -1 ∨ 0 < d) → sqScore m a u + sqScore m b z < sqScore m a x + sqScore m b y)
  have hr : r = -(d%2) := pair_round_difference x y
  have hrange : -1 ≤ r ∧ r ≤ 0 := by omega
  have heq :
      2*(sqScore m a x+sqScore m b y-(sqScore m a u+sqScore m b z)) =
        m*(d-r)*(m*(d+r)+2*(b-a)) := by
    dsimp [sqScore,d,r,z]
    ring
  have hpos : d < -1 ∨ 0 < d →
      0 < m*(d-r)*(m*(d+r)+2*(b-a)) := by
    intro hh
    rcases hh with hd | hd
    · have hneg : d-r<0 := by omega
      have hcomp : m*(d+r) ≤ m*(-2) :=
        mul_le_mul_of_nonneg_left (by omega) hm.le
      have hsecond : m*(d+r)+2*(b-a)<0 := by omega
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm hneg) hsecond
    · have hfirst : d-r>0 := by omega
      have hcomp : 0 ≤ m*(d+r) := mul_nonneg hm.le (by omega)
      have hsecond : 0 < m *(d+r)+2*(b-a) := by omega
      exact mul_pos (mul_pos hm hfirst) hsecond
  constructor
  · by_cases hd : d < -1 ∨ 0 < d
    · have hh := hpos hd
      omega
    · have he : d=r := by omega
      rw [he,sub_self,mul_zero,zero_mul] at heq
      omega
  · intro hd
    have hh := hpos hd
    omega

private noncomputable def energy (J : HalfPlaneDual D f) (ref s : D.Stranding n w) (l : Fin n) : ℤ :=
  ∑ x : Fin f, ∑ i : Fin n, sqScore n i.val ((potential J ref l s i).val x)

private theorem energy_nonneg (J : HalfPlaneDual D f) (ref s : D.Stranding n w) (l : Fin n) :
    0 ≤ energy J ref s l := by
  unfold energy
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro i _
  exact sq_nonneg _

private theorem unbalanced_improves (J : HalfPlaneDual D f) (ref s : D.Stranding n w)
    (l : Fin n) {i j : Fin n} (hij : i < j) (x : Fin f)
    (hx : let d := (potential J ref l s i).val x-(potential J ref l s j).val x
      d < -1 ∨ 0 < d) :
    ∃ t : D.Stranding n w, ReflTransGen Reversal s t ∧
      energy J ref t l < energy J ref s l := by
  obtain ⟨t,ht,hi,hj,hkeep⟩ := round_pair J ref l s hij
  dsimp only at hi hj hkeep
  refine ⟨t,ht,?_⟩
  let row (s : D.Stranding n w) (y : Fin f) (k : Fin n) :=
    sqScore n k.val ((potential J ref l s k).val y)
  have split_row (z : D.Stranding n w) (y : Fin f) :
      (∑ k, row z y k) = row z y i+row z y j +
        ∑ k ∈ ({i,j} : Finset (Fin n))ᶜ, row z y k := by
    rw [← sum_add_sum_compl {i,j} (row z y),sum_pair hij.ne]
  have hc (y : Fin f) :
      (∑ k ∈ ({i,j} : Finset (Fin n))ᶜ, row t y k) =
        ∑ k ∈ ({i,j} : Finset (Fin n))ᶜ, row s y k := by
    apply sum_congr rfl
    intro k hk
    have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
    dsimp [row]
    rw [hkeep k hk'.1 hk'.2]
  have hpair (y : Fin f) :
      row t y i+row t y j ≤ row s y i+row s y j ∧
      ((let d := (potential J ref l s i).val y-(potential J ref l s j).val y
        d < -1 ∨ 0 < d) →
      row t y i+row t y j < row s y i+row s y j) := by
    dsimp [row]
    rw [hi y,hj y]
    have hj' : (j.val:ℤ) < n := by exact_mod_cast j.isLt
    have hi' : (i.val:ℤ) < j.val := by exact_mod_cast hij
    have hn' : (0:ℤ) < n := by omega
    apply rounded_score _ _ _ _ _ hn' hi'
    omega
  change (∑ y, ∑ k, row t y k) < ∑ y, ∑ k, row s y k
  apply sum_lt_sum
  · intro y _
    rw [split_row t,split_row s,hc]
    exact add_le_add_left (hpair y).1 _
  · refine ⟨x,mem_univ x,?_⟩
    rw [split_row t,split_row s,hc]
    exact add_lt_add_left ((hpair x).2 hx) _

private theorem reaches_balanced (J : HalfPlaneDual D f) (ref s : D.Stranding n w) (l : Fin n) :
    ∃ t : D.Stranding n w, ReflTransGen Reversal s t ∧
      ∀ (i j : Fin n) (x : Fin f), i < j →
        let d := (potential J ref l t i).val x-(potential J ref l t j).val x;
        -1 ≤ d ∧ d ≤ 0 := by
  classical
  let P (k : ℕ) := ∃ t : D.Stranding n w,
    ReflTransGen Reversal s t ∧ (energy J ref t l).toNat = k
  have he : ∃ k, P k := ⟨_,s,.refl,rfl⟩
  obtain ⟨t,ht,hmin⟩ := Nat.find_spec he
  refine ⟨t,ht,?_⟩
  intro i j x hij
  by_contra! h
  have hbad : let d := (potential J ref l t i).val x-(potential J ref l t j).val x
      d < -1 ∨ 0 < d := by omega
  obtain ⟨u,hu,hlen⟩ := unbalanced_improves J ref t l hij x hbad
  have hlt : (energy J ref u l).toNat < (energy J ref t l).toNat := by
    have h₁ := energy_nonneg J ref u l
    have h₂ := energy_nonneg J ref t l
    omega
  exact (Nat.not_lt_of_ge (Nat.find_min' he ⟨u,ht.trans hu,rfl⟩)) (hmin ▸ hlt)


private theorem balanced_unique (P Q : Fin n → ℤ)
    (hP : ∀ i j, i < j → -1 ≤ P i-P j ∧ P i-P j ≤ 0)
    (hQ : ∀ i j, i < j → -1 ≤ Q i-Q j ∧ Q i-Q j ≤ 0)
    (hsum : (∑ i, P i) = ∑ i, Q i) : P = Q := by
  have not_lt (U V : Fin n → ℤ)
      (hu : ∀ i j, i < j → -1 ≤ U i-U j ∧ U i-U j ≤ 0)
      (hv : ∀ i j, i < j → -1 ≤ V i-V j ∧ V i-V j ≤ 0)
      (he : (∑ i, U i) = ∑ i,V i) (k : Fin n) :
      ¬ U k < V k := by
    intro hk
    have hf : ∀ i, U i ≤ V i := by
      intro i
      rcases lt_trichotomy i k with h|rfl|h
      · have hu' := hu i k h
        have hv' := hv i k h
        omega
      · omega
      · have hu' := hu k i h
        have hv' := hv k i h
        omega
    have hlt : (∑ i, U i) < ∑ i,V i :=
      sum_lt_sum (fun i _ => hf i) ⟨k,mem_univ _,hk⟩
    omega
  funext i
  have h₁ := not_lt P Q hP hQ hsum i
  have h₂ := not_lt Q P hQ hP hsum.symm i
  omega

/-- With signed face potentials, trivalence alone suffices for connectivity
of strandings by two-color component reversals. -/
theorem connected (J : HalfPlaneDual D f) (l : Fin n) (s t : D.Stranding n w) :
    ReflTransGen Reversal s t := by
  obtain ⟨s',hs,hbs⟩ := reaches_balanced J s s l
  obtain ⟨t',ht,hbt⟩ := reaches_balanced J s t l
  have hp (x : Fin f) :
      (fun i => (potential J s l s' i).val x) =
        fun i => (potential J s l t' i).val x :=
    balanced_unique _ _ (fun i j hij => hbs i j x hij) (fun i j hij => hbt i j x hij)
      (potential_sum J s l s' t' x)
  have he : s' = t' := by
    apply Subtype.ext
    funext i a
    have hp' : (potential J s l s' i).val = (potential J s l t' i).val := by
      funext x
      exact congrFun (hp x) i
    have h₁ := potential_spec J s l s' i a
    have h₂ := potential_spec J s l t' i a
    rw [hp'] at h₁
    omega
  exact hs.trans (he.symm ▸ reachable_symm ht)

end WebEnergy

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27425.main := by
  intro n v e hn D w hJ _ s t
  obtain ⟨f,⟨J⟩⟩ := hJ
  exact WebEnergy.connected J ⟨0, by omega⟩ s t

