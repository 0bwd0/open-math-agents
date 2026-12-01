import OMAStatements.S_mo_345324
import Mathlib

/-!
MathOverflow 345324 and the earlier statement in project PR #130233
(@MBMMurad) ask about a fixed upper degree and fixed positive edge expansion.
Jan Kynčl's source comment cites Lemma 3.3 of Moshkovitz and Shapira,
https://arxiv.org/abs/1502.00409, which gives the negative answer.

For the variable-parameter follow-up, coordinate minority cuts bound the
mean Hamming distance to a coordinate median. The cube weight enumerator and
Jensen's inequality give a linear lower bound on average degree divided by
edge expansion for every fixed exponential size base. Canonical paths give
matching orders in the full cube and a degree-three subgraph whose position
moves along a path and controls which data bit can change. Related
cube-connected cycles and butterfly networks are studied by Bornstein et al.,
https://doi.org/10.1007/s00224-001-1026-2.
-/

namespace OMA.S_mo_345324

open Finset

private def minority {n : ℕ} (H : CubeSubgraph n) (i : Fin n) : Finset (Word n) :=
  let F := H.vertices.filter (fun x => x i = false)
  let T := H.vertices.filter (fun x => x i = true)
  if F.card ≤ T.card then F else T

private def center {n : ℕ} (H : CubeSubgraph n) (i : Fin n) : Bool :=
  decide ((H.vertices.filter (fun x => x i = false)).card ≤
    (H.vertices.filter (fun x => x i = true)).card)

private theorem mem_minority {n : ℕ} (H : CubeSubgraph n) (i : Fin n) (x : Word n) :
    x ∈ minority H i ↔ x ∈ H.vertices ∧ x i ≠ center H i := by
  dsimp only [minority, center]
  split <;> rename_i h <;> cases hx : x i <;> simp [h,hx]

private theorem minority_half {n : ℕ} (H : CubeSubgraph n) (i : Fin n) :
    2*(minority H i).card ≤ H.vertices.card := by
  have eqv := Finset.card_filter_add_card_filter_not (s := H.vertices) (p := fun x => x i = true)
  simp only [Bool.not_eq_true] at eqv
  dsimp only [minority]
  split <;> omega

private theorem boundary_minority {n : ℕ} (H : CubeSubgraph n) (i : Fin n) :
    boundary H (minority H i) = H.edges.filter (fun e => e.1 = i) := by
  ext e
  by_cases he : e ∈ H.edges
  · obtain ⟨hb,hl,hr⟩ := H.valid e he
    simp only [boundary, mem_filter, he, true_and, mem_minority, hl, hr, true_and]
    by_cases h : e.1 = i
    · subst i
      simp [upper,hb]
    · simp [upper, Function.update_of_ne (Ne.symm h), h]
  · simp [boundary,he]

private def weight {n : ℕ} (m x : Word n) : ℕ :=
  ∑ i : Fin n, if x i ≠ m i then 1 else 0

private theorem median_weight {n : ℕ} (H : CubeSubgraph n) {h : ℝ} (hh : Expands H h) :
    h * (∑ x ∈ H.vertices, (weight (center H) x : ℝ)) ≤ H.edges.card := by
  have he (i : Fin n) := hh (minority H i)
    (fun x hx => ((mem_minority H i x).mp hx).1) (minority_half H i)
  simp_rw [boundary_minority] at he
  have hcard (i : Fin n) : ((minority H i).card : ℝ) =
      ∑ x ∈ H.vertices, if x i ≠ center H i then (1:ℝ) else 0 := by
    have eqv : minority H i = H.vertices.filter (fun x => x i ≠ center H i) := by
      ext x; simp [mem_minority]
    rw [eqv, Finset.card_filter, Nat.cast_sum]
    simp
  have hecard : ∑ i : Fin n, ((H.edges.filter (fun e => e.1 = i)).card : ℝ) = H.edges.card := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    simp
  rw [← hecard]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun i _ => he i))
  simp_rw [hcard]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [weight]

private theorem degree_sum {n : ℕ} (H : CubeSubgraph n) :
    ∑ x ∈ H.vertices, degree H x = 2*H.edges.card := by
  classical
  unfold degree
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have term (e : Edge n) (he : e ∈ H.edges) :
      ∑ x ∈ H.vertices, (if e.2 = x ∨ upper e = x then 1 else 0) = 2 := by
    obtain ⟨hz,hl,hr⟩ := H.valid e he
    have hne : e.2 ≠ upper e := by
      intro h
      have := congrFun h e.1
      simp [upper,hz] at this
    rw [← Finset.card_filter]
    have heq : H.vertices.filter (fun x => e.2 = x ∨ upper e = x) = {e.2,upper e} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [heq,Finset.card_pair hne]
  rw [Finset.sum_congr rfl term]
  simp [mul_comm]

end OMA.S_mo_345324

namespace OMA.S_mo_345324
open Finset

private theorem weight_sum {n : ℕ} (m : Word n) (q : ℝ) :
    ∑ x : Word n, q^(weight m x) = (1+q)^n := by
  let f (i : Fin n) (b : Bool) : ℝ := if b ≠ m i then q else 1
  have hw (x : Word n) : q^(weight m x) = ∏ i, f i (x i) := by
    rw [weight, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : x i = m i <;> simp [h,f]
  have hf (i : Fin n) : ∑ b : Bool, f i b = 1+q := by
    cases h : m i <;> simp [f,h,add_comm]
  simp_rw [hw]
  rw [← Fintype.prod_sum]
  simp_rw [hf]
  simp

/-- Coordinate cuts and the hypercube weight enumerator give a bound for every fugacity q. -/
theorem size_weight_bound {n : ℕ} (H : CubeSubgraph n) (hv : H.vertices.Nonempty)
    {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hq' : q < 1) (hE : Expands H h) :
    (H.vertices.card : ℝ) * Real.exp (Real.log q * ((H.edges.card : ℝ)/(h * H.vertices.card))) ≤
      (1+q)^n := by
  have hv0 : (0:ℝ) < H.vertices.card := by exact_mod_cast Finset.card_pos.mpr hv
  let N : ℝ := H.vertices.card
  let m := center H
  let d (x : Word n) : ℝ := weight m x
  have hc : (∑ _ ∈ H.vertices, N⁻¹) = 1 := by simp [N, hv0.ne']
  have hJ := convexOn_exp.map_sum_le (t := H.vertices) (w := fun _ => N⁻¹)
    (p := fun x => Real.log q * d x) (fun _ _ => inv_nonneg.mpr hv0.le) hc (fun _ _ => Set.mem_univ _)
  have hs (x : Word n) : Real.exp (Real.log q * d x) = q^(weight m x) := by
    dsimp [d]
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hq]
  simp only [smul_eq_mul, hs] at hJ
  have hx (x : Word n) : N⁻¹*(Real.log q*d x) = (Real.log q)*(N⁻¹*d x) := by ring
  simp_rw [hx] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hJ
  have hd : N⁻¹ * (∑ x ∈ H.vertices, d x) ≤ (H.edges.card : ℝ)/(h*N) := by
    rw [le_div_iff₀ (mul_pos hh hv0)]
    have hh' := median_weight H hE
    change h*(∑ x ∈ H.vertices, d x) ≤ _ at hh'
    calc
      _ = (N⁻¹*N)*(h*∑ x ∈ H.vertices, d x) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (show N ≠ 0 from hv0.ne'),one_mul]
      _ ≤ _ := hh'
  have hln := Real.log_neg hq hq'
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd hln.le)
  have huniv : (∑ x ∈ H.vertices, q^(weight m x)) ≤ (1+q)^n := by
    rw [← weight_sum m q]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hm := mul_le_mul_of_nonneg_left (he.trans hJ) hv0.le
  calc
    _ ≤ N*(N⁻¹*∑ x ∈ H.vertices, q^(weight m x)) := hm
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (show N ≠ 0 from hv0.ne'), one_mul]
    _ ≤ _ := huniv

/-- A linear lower bound on average degree divided by edge expansion for an exponential-size family. -/
theorem exponential_tradeoff {c : ℝ} (hc : 1 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ {n : ℕ} (H : CubeSubgraph n) {h : ℝ}, 0 < h →
      Expands H h → c^n ≤ (H.vertices.card : ℝ) →
      k*n*h*(H.vertices.card : ℝ) ≤ 2*(H.edges.card : ℝ) := by
  let q : ℝ := min ((c-1)/2) (1/2)
  have hq : 0 < q := lt_min (by linarith) (by norm_num)
  have hq' : q < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hqc : 1+q < c := by have := min_le_left ((c-1)/2) (1/2:ℝ); dsimp [q]; linarith
  have hqlog := Real.log_neg hq hq'
  have dpos : 0 < Real.log c-Real.log (1+q) := sub_pos.mpr
    (Real.log_lt_log (by linarith) hqc)
  refine ⟨2*(Real.log c-Real.log (1+q))/(-Real.log q), div_pos (mul_pos (by norm_num) dpos) (neg_pos.mpr hqlog), ?_⟩
  intro n H h hh hE hV
  have hcard : (0:ℝ)<H.vertices.card := (pow_pos (by linarith : (0:ℝ)<c) n).trans_le hV
  have hne : H.vertices.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
  have hbound := size_weight_bound H hne hh hq hq' hE
  have h' := (mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le).trans hbound
  have hlog := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_pow] at hlog
  field_simp [hh.ne', hcard.ne'] at hlog
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (neg_pos.mpr hqlog)]
  nlinarith

end OMA.S_mo_345324

namespace OMA.S_mo_345324
open Finset

/-- The entire n-dimensional cube, with each edge stored at its zero endpoint. -/
def fullCube (n : ℕ) : CubeSubgraph n where
  vertices := univ
  edges := univ.filter (fun e => e.2 e.1 = false)
  valid _e he := ⟨(mem_filter.mp he).2,mem_univ _,mem_univ _⟩

@[simp] theorem fullCube_card (n : ℕ) : (fullCube n).vertices.card = 2^n := by
  simp [fullCube,Word]

private theorem incident_zero {n : ℕ} (x : Word n) (e : Edge n) (hz : e.2 e.1 = false)
    (hi : e.2 = x ∨ upper e = x) : e.2 = Function.update x e.1 false := by
  funext j
  by_cases hj : j = e.1
  · subst j; simpa using hz
  · rw [Function.update_of_ne hj]
    rcases hi with h|h
    · exact congrFun h j
    · simpa [upper,Function.update_of_ne hj] using congrFun h j

theorem fullCube_degree_le {n : ℕ} (x : Word n) : degree (fullCube n) x ≤ n := by
  classical
  apply (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin n))) Prod.fst
    (fun _ _ => mem_univ _) ?_).trans_eq (by simp)
  intro e he d hd hed
  obtain ⟨he₁,he₂⟩ := mem_filter.mp he
  obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
  have he' := incident_zero x e ((fullCube n).valid _ he₁).1 he₂
  have hd' := incident_zero x d ((fullCube n).valid _ hd₁).1 hd₂
  exact Prod.ext hed (by rw [he',hd',hed])

private def mix {n : ℕ} (x y : Word n) (k : ℕ) (j : Fin n) : Bool :=
  if j.val < k then y j else x j

private theorem has_cross {n : ℕ} (S : Finset (Word n)) (x y : Word n)
    (h : decide (x ∈ S) ≠ decide (y ∈ S)) :
    ∃ i : Fin n, decide (mix x y i.val ∈ S) ≠ decide (mix x y (i.val+1) ∈ S) := by
  by_contra! he
  have all_eq (k : ℕ) (hk : k ≤ n) : decide (mix x y 0 ∈ S) = decide (mix x y k ∈ S) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (he ⟨k,by omega⟩)
  have hx : mix x y 0 = x := by funext j; simp [mix]
  have hy : mix x y n = y := by funext j; simp [mix,j.isLt]
  exact h (by simpa [hx,hy] using all_eq n le_rfl)

private def pathEdge {n : ℕ} (x y : Word n) (i : Fin n) : Edge n :=
  (i,Function.update (mix x y i.val) i false)

private theorem before_eq {n : ℕ} (x y : Word n) (i : Fin n) :
    mix x y i.val = if x i then upper (pathEdge x y i) else (pathEdge x y i).2 := by
  funext j
  by_cases hj : j=i
  · subst j; cases h : x i <;> simp [pathEdge,upper,mix,h]
  · cases h : x i <;> simp [pathEdge,upper,Function.update_of_ne hj]

private theorem after_eq {n : ℕ} (x y : Word n) (i : Fin n) :
    mix x y (i.val+1) = if y i then upper (pathEdge x y i) else (pathEdge x y i).2 := by
  funext j
  by_cases hj : j=i
  · subst j; cases h : y i <;> simp [pathEdge,upper,mix,h]
  · have hh : j.val < i.val+1 ↔ j.val < i.val := by
      have := Fin.val_ne_of_ne hj
      omega
    cases h : y i <;> simp [pathEdge,upper,Function.update_of_ne hj,mix,hh]

private theorem cross_edge {n : ℕ} {S : Finset (Word n)} {x y : Word n} {i : Fin n}
    (hi : decide (mix x y i.val ∈ S) ≠ decide (mix x y (i.val+1) ∈ S)) :
    pathEdge x y i ∈ boundary (fullCube n) S ∧ x i ≠ y i := by
  rw [before_eq,after_eq] at hi
  have he : pathEdge x y i ∈ (fullCube n).edges := by simp [fullCube,pathEdge]
  cases hx : x i <;> cases hy : y i <;> simp_all [boundary]
  tauto

private def handle {n : ℕ} (x y : Word n) (i : Fin n) : Edge n × Word n :=
  (pathEdge x y i,mix y x (i.val+1))

private def recover {n : ℕ} (c : Edge n × Word n) : Word n × Word n :=
  ((fun j => if j ≤ c.1.1 then c.2 j else c.1.2 j),
   (fun j => if j < c.1.1 then c.1.2 j else if j = c.1.1 then !(c.2 j) else c.2 j))

private theorem recover_handle {n : ℕ} (x y : Word n) (i : Fin n) (hi : x i ≠ y i) :
    recover (handle x y i) = (x,y) := by
  apply Prod.ext <;> funext j
  all_goals
    rcases lt_trichotomy j i with hj|hj|hj
    · have hv : j.val < i.val := hj
      simp [recover,handle,pathEdge,mix,ne_of_lt hj,hj,hj.le,hv]
    · subst j
      cases hx : x i <;> cases hy : y i <;> simp_all [recover,handle,pathEdge,mix]
    · have hv : i.val < j.val := hj
      simp [recover,handle,pathEdge,mix,ne_of_gt hj,not_le_of_gt hj,not_lt_of_ge hj.le,
        not_lt_of_ge hv.le]


theorem fullCube_expands (n : ℕ) : Expands (fullCube n) 1 := by
  classical
  intro S _ hs
  let A : Finset (Word n) := univ \ S
  let D := (S ×ˢ A) ∪ (A ×ˢ S)
  have hd (v : D) : decide (v.val.1 ∈ S) ≠ decide (v.val.2 ∈ S) := by
    rcases Finset.mem_union.mp v.prop with hv|hv
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp hv
      simp [ha,(Finset.mem_sdiff.mp hb).2]
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp hv
      simp [hb,(Finset.mem_sdiff.mp ha).2]
  let idx (v : D) := Classical.choose (has_cross S v.val.1 v.val.2 (hd v))
  have hcross (v : D) := cross_edge (Classical.choose_spec (has_cross S v.val.1 v.val.2 (hd v)))
  let f (v : D) : (boundary (fullCube n) S) × Word n :=
    (⟨(handle v.val.1 v.val.2 (idx v)).1,(hcross v).1⟩,(handle v.val.1 v.val.2 (idx v)).2)
  have hinj : Function.Injective f := by
    intro a b hab
    have hh : handle a.val.1 a.val.2 (idx a) = handle b.val.1 b.val.2 (idx b) :=
      congrArg (fun c : (boundary (fullCube n) S) × Word n => (c.1.val,c.2)) hab
    have hrec := congrArg recover hh
    rw [recover_handle _ _ _ (hcross a).2,recover_handle _ _ _ (hcross b).2] at hrec
    exact Subtype.ext hrec
  have hbound := Fintype.card_le_of_injective f hinj
  have hdj : Disjoint ((S ×ˢ A)) ((A ×ˢ S)) := by
    rw [Finset.disjoint_left]
    intro v hv h
    have h₁ := (Finset.mem_product.mp hv).1
    have h₂ := (Finset.mem_product.mp h).1
    exact (Finset.mem_sdiff.mp h₂).2 h₁
  have hsize : D.card = 2*S.card*((2:ℕ)^n-S.card) := by
    simp only [D,Finset.card_union_of_disjoint hdj, Finset.card_product,A,Finset.card_sdiff_of_subset
      (Finset.subset_univ _),Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    ring
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin,hsize] at hbound
  rw [fullCube_card] at hs
  have h₁ : 2^n ≤ 2*(2^n-S.card) := by omega
  have h₂ : S.card*2^n ≤ (boundary (fullCube n) S).card * 2^n := by
    calc
      _ ≤ S.card*(2*(2^n-S.card)) := Nat.mul_le_mul_left _ h₁
      _ = 2*S.card*(2^n-S.card) := by ring
      _ ≤ _ := hbound
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (by positivity)
  simpa only [one_mul] using (show (S.card:ℝ) ≤ (boundary (fullCube n) S).card by exact_mod_cast h₃)

end OMA.S_mo_345324

namespace OMA.S_mo_345324
open Finset

private abbrev State (k : ℕ) := Word k × Fin (k+1)

private def loc {k : ℕ} (x : Word k) (s : Fin (k+1)) : Word (k+k) :=
  Fin.append x (fun i => decide (i.val < s.val))

private def strip {k : ℕ} (x : Word (k+k)) : Word k := fun i => x (i.castAdd k)

private def pos {k : ℕ} (i : Fin (k+k)) : Fin k := Fin.addCases id id i

@[simp] private theorem strip_loc {k : ℕ} (x : Word k) (s : Fin (k+1)) :
    strip (loc x s) = x := by funext i; simp [strip,loc]

private theorem loc_inj {k : ℕ} : Function.Injective (fun p : State k => loc p.1 p.2) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  change loc x s = loc y t at h
  have hdata : x=y := by simpa using congrArg strip h
  apply Prod.ext hdata
  apply Fin.ext
  change s.val = t.val
  by_contra! hst
  rcases lt_or_gt_of_ne hst with hs|ht
  · let i : Fin k := ⟨s.val, by omega⟩
    have hh := congrFun h (Fin.natAdd k i)
    rw [loc,Fin.append_right,loc,Fin.append_right] at hh
    simp [i,hs] at hh
  · let i : Fin k := ⟨t.val, by omega⟩
    have hh := congrFun h (Fin.natAdd k i)
    rw [loc,Fin.append_right,loc,Fin.append_right] at hh
    simp [i,ht] at hh

private theorem separate_idx {k : ℕ} (a b : Fin k) : a.castAdd k ≠ Fin.natAdd k b := by
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
  omega

private def clockEdge {k : ℕ} (i : Fin k) (x : Word k) : Edge (k+k) :=
  (Fin.natAdd k i,loc x i.castSucc)

private def dataEdge {k : ℕ} (i : Fin k) (x : Word k) : Edge (k+k) :=
  (i.castAdd k,loc x i.castSucc)

@[simp] private theorem clock_hi {k : ℕ} (i : Fin k) (x : Word k) :
    upper (clockEdge i x) = loc x i.succ := by
  funext j
  induction j using Fin.addCases with
  | left j => simp [-Fin.natAdd_eq_addNat, upper,clockEdge,loc,Function.update_of_ne (separate_idx _ _)]
  | right j =>
    by_cases hj : j = i
    · subst j; simp [-Fin.natAdd_eq_addNat, upper,clockEdge,loc]
    · simp [-Fin.natAdd_eq_addNat, upper,clockEdge,loc, le_iff_lt_or_eq,Fin.val_ne_of_ne hj,hj]

@[simp] private theorem data_hi {k : ℕ} (i : Fin k) (x : Word k) :
    upper (dataEdge i x) = loc (upper (i,x)) i.castSucc := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    by_cases hj : j = i
    · subst j; simp [-Fin.natAdd_eq_addNat, upper,dataEdge,loc]
    · have hji : j.castAdd k ≠ i.castAdd k := fun h => hj (Fin.castAdd_injective _ _ h)
      simp [-Fin.natAdd_eq_addNat, upper,dataEdge,loc,Function.update_of_ne hji,Function.update_of_ne hj]
  | right j => simp [-Fin.natAdd_eq_addNat, upper,dataEdge,loc,Function.update_of_ne (Ne.symm (separate_idx _ _))]

private def clockSet (k : ℕ) : Finset (Edge (k+k)) :=
  univ.image (fun e : Fin k × Word k => clockEdge e.1 e.2)

private def dataSet (k : ℕ) : Finset (Edge (k+k)) :=
  (univ.filter (fun e : Fin k × Word k => e.2 e.1 = false)).image (fun e => dataEdge e.1 e.2)

/-- A finite lamplighter on a path. Its data and unary clock use k coordinates apiece. -/
def clockGraph (k : ℕ) : CubeSubgraph (k+k) where
  vertices := univ.image (fun p : State k => loc p.1 p.2)
  edges := clockSet k ∪ dataSet k
  valid e he := by
    rcases mem_union.mp he with he|he
    · obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp he
      refine ⟨by simp [-Fin.natAdd_eq_addNat, clockEdge,loc],mem_image.mpr ⟨(x,i.castSucc),mem_univ _,rfl⟩,?_⟩
      exact mem_image.mpr ⟨(x,i.succ),mem_univ _,(clock_hi _ _).symm⟩
    · obtain ⟨⟨i,x⟩,hm,rfl⟩ := mem_image.mp he
      refine ⟨by simpa [dataEdge,loc] using (mem_filter.mp hm).2,
        mem_image.mpr ⟨(x,i.castSucc),mem_univ _,rfl⟩,?_⟩
      exact mem_image.mpr ⟨(upper (i,x),i.castSucc),mem_univ _,(data_hi _ _).symm⟩

@[simp] theorem clockGraph_card (k : ℕ) : (clockGraph k).vertices.card = 2^k*(k+1) := by
  rw [clockGraph,Finset.card_image_of_injective _ loc_inj]
  simp [State,Word]

private theorem clock_mem {k : ℕ} (x : Word k) (i : Fin k) :
    clockEdge i x ∈ (clockGraph k).edges :=
  mem_union_left _ (mem_image.mpr ⟨(i,x),mem_univ _,rfl⟩)

private theorem data_mem {k : ℕ} (x : Word k) (i : Fin k) (hx : x i = false) :
    dataEdge i x ∈ (clockGraph k).edges :=
  mem_union_right _ (mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩)

theorem clockGraph_degree_le {k : ℕ} (z : Word (k+k)) : degree (clockGraph k) z ≤ 3 := by
  classical
  by_cases hz : z ∈ (clockGraph k).vertices
  · obtain ⟨⟨x,s⟩,_,rfl⟩ := Finset.mem_image.mp hz
    let dirs : Finset ℕ := {s.val,k+s.val,k+(s.val-1)}
    have hdir (e : Edge (k+k)) (he : e ∈ (clockGraph k).edges) (hi : e.2 = loc x s ∨ upper e = loc x s) :
        e.1.val ∈ dirs := by
      rcases mem_union.mp he with he|he
      · obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp he
        rcases hi with hi|hi
        · have ht := congrArg Prod.snd (@loc_inj _ (y,i.castSucc) (x,s) hi)
          dsimp only at ht
          simp [dirs,clockEdge,← ht,add_comm]
        · rw [clock_hi] at hi
          have ht := congrArg Prod.snd (@loc_inj _ (y,i.succ) (x,s) hi)
          dsimp only at ht
          simp [dirs,clockEdge,← ht,add_comm]
      · obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp he
        rcases hi with hi|hi
        · have ht := congrArg Prod.snd (@loc_inj _ (y,i.castSucc) (x,s) hi)
          dsimp only at ht
          simp [dirs,dataEdge,← ht]
        · rw [data_hi] at hi
          have ht := congrArg Prod.snd (@loc_inj _ (upper (i,y),i.castSucc) (x,s) hi)
          dsimp only at ht
          simp [dirs,dataEdge,← ht]
    have hle : degree (clockGraph k) (loc x s) ≤ dirs.card := by
      apply Finset.card_le_card_of_injOn (fun e : Edge (k+k) => e.1.val)
      · exact fun e he => hdir e (mem_filter.mp he).1 (mem_filter.mp he).2
      · intro e he d hd hed
        have hed' : e.1 = d.1 := Fin.ext hed
        obtain ⟨he₁,he₂⟩ := mem_filter.mp he
        obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
        have he' := incident_zero (loc x s) e ((clockGraph k).valid _ he₁).1 he₂
        have hd' := incident_zero (loc x s) d ((clockGraph k).valid _ hd₁).1 hd₂
        exact Prod.ext hed' (by rw [he',hd',hed'])
    exact hle.trans Finset.card_le_three
  · have he : ((clockGraph k).edges.filter (fun e => e.2 = z ∨ upper e = z)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hl|hl⟩ := mem_filter.mp he
      · exact hz (hl ▸ ((clockGraph k).valid _ he).2.1)
      · exact hz (hl ▸ ((clockGraph k).valid _ he).2.2)
    simp [degree,he]

end OMA.S_mo_345324

namespace OMA.S_mo_345324
open Finset

private theorem path_cross {k : ℕ} (f : Fin (k+1) → Bool) {a b : Fin (k+1)} (h : f a ≠ f b) :
    ∃ i : Fin k, f i.castSucc ≠ f i.succ := by
  by_contra! he
  have hconst (i : Fin (k+1)) : f 0 = f i := Fin.induction rfl (fun j hj => hj.trans (he j)) i
  exact h ((hconst a).symm.trans (hconst b))

private theorem clock_cross {k : ℕ} {S : Finset (Word (k+k))} (x : Word k) (i : Fin k)
    (hc : decide (loc x i.castSucc ∈ S) ≠ decide (loc x i.succ ∈ S)) :
    clockEdge i x ∈ boundary (clockGraph k) S :=
  mem_filter.mpr ⟨clock_mem _ _,by
    change decide (loc x i.castSucc ∈ S) ≠ decide (upper (clockEdge i x) ∈ S)
    rwa [clock_hi]⟩

private theorem mix_invol {k : ℕ} (x y : Word k) (r : ℕ) :
    mix (mix x y r) (mix y x r) r = x := by
  funext i
  by_cases h : i.val < r <;> simp [mix,h]

private inductive Stage | start | finish | data | move deriving DecidableEq
private instance : Fintype Stage where
  elems := {.start,.finish,.data,.move}
  complete r := by cases r <;> simp

private def decodeRoute {k : ℕ} (r : Stage) (e : Edge (k+k)) (u : Word k) : Word k × Word k :=
  let i := pos e.1
  let b := strip e.2
  match r with
  | .start => (b,u)
  | .finish => (u,b)
  | .data => recover ((i,b),u)
  | .move => (mix b u (i.val+1),mix u b (i.val+1))

private theorem route {k : ℕ} (S : Finset (Word (k+k))) (x y : Word k)
    (s t : Fin (k+1)) (h : decide (loc x s ∈ S) ≠ decide (loc y t ∈ S)) :
    ∃ (e : Edge (k+k)) (r : Stage) (u : Word k), e ∈ boundary (clockGraph k) S ∧
      decodeRoute r e u = (x,y) := by
  let B (x : Word k) (s : Fin (k+1)) := decide (loc x s ∈ S)
  by_cases hstart : B x s ≠ B x 0
  · obtain ⟨i,hi⟩ := path_cross (B x) hstart
    exact ⟨clockEdge i x,.start,y,clock_cross x i hi,by simp [decodeRoute,clockEdge]⟩
  by_cases hend : B y (Fin.last k) ≠ B y t
  · obtain ⟨i,hi⟩ := path_cross (B y) hend
    exact ⟨clockEdge i y,.finish,x,clock_cross y i hi,by simp [decodeRoute,clockEdge]⟩
  have hx : mix x y 0 = x := by funext j; simp [mix]
  have hy : mix x y k = y := by funext j; simp [mix,j.isLt]
  have hmid : B (mix x y 0) 0 ≠ B (mix x y k) (Fin.last k) := by
    rw [hx,hy]
    exact fun he => h ((not_not.mp hstart).trans (he.trans (not_not.mp hend)))
  obtain ⟨i,hi⟩ := path_cross (fun p : Fin (k+1) => B (mix x y p.val) p)
    (a := 0) (b := Fin.last k) hmid
  change B (mix x y i.val) i.castSucc ≠ B (mix x y (i.val+1)) i.succ at hi
  by_cases hm : B (mix x y i.val) i.castSucc = B (mix x y (i.val+1)) i.castSucc
  · have hh : B (mix x y (i.val+1)) i.castSucc ≠ B (mix x y (i.val+1)) i.succ := by
      rwa [hm] at hi
    refine ⟨clockEdge i (mix x y (i.val+1)),.move,mix y x (i.val+1),clock_cross _ _ hh,?_⟩
    simp only [decodeRoute,clockEdge,strip_loc,pos,Fin.addCases_right,id_eq,mix_invol]
  · let A : Finset (Word k) := univ.filter (fun z => loc z i.castSucc ∈ S)
    have hd := @cross_edge k A x y i (by simpa [A,B] using hm)
    let e := pathEdge x y i
    have he : e.2 i = false := by simp [e,pathEdge]
    have hcut : dataEdge i e.2 ∈ boundary (clockGraph k) S := by
      apply mem_filter.mpr
      refine ⟨data_mem _ _ he,?_⟩
      have hdiff := (mem_filter.mp hd.1).2
      change decide (loc e.2 i.castSucc ∈ S) ≠ decide (upper (dataEdge i e.2) ∈ S)
      rw [data_hi]
      simpa only [mem_filter,mem_univ,true_and,A,e,pathEdge] using hdiff
    refine ⟨dataEdge i e.2,.data,mix y x (i.val+1),hcut,?_⟩
    simp only [decodeRoute,dataEdge,strip_loc,pos,Fin.addCases_left]
    exact recover_handle x y i hd.2

end OMA.S_mo_345324

namespace OMA.S_mo_345324
open Finset

/-- The clock construction has edge expansion at least 1/(4(k+1)). -/
theorem clockGraph_expands (k : ℕ) : Expands (clockGraph k) (1/(4*((k:ℝ)+1))) := by
  classical
  intro S hS hs
  let A := univ.filter (fun v : State k => loc v.1 v.2 ∈ S)
  have memA (p : State k) : p ∈ A ↔ loc p.1 p.2 ∈ S := by simp [A]
  have hA : A.card = S.card := by
    have eqv : A.image (fun p => loc p.1 p.2) = S := by
      ext z
      constructor
      · rintro hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact (memA p).mp hp
      · intro hz
        obtain ⟨p,_,rfl⟩ := mem_image.mp (hS hz)
        exact mem_image.mpr ⟨p,(memA p).mpr hz,rfl⟩
    simpa [Finset.card_image_of_injective _ loc_inj] using congrArg Finset.card eqv
  let A' : Finset (State k) := univ \ A
  let D := (A ×ˢ A') ∪ (A' ×ˢ A)
  have hpack (v : D) : ∃ (e : Edge (k+k)) (r : Stage) (u : Word k),
      e ∈ boundary (clockGraph k) S ∧ decodeRoute r e u = (v.val.1.1,v.val.2.1) := by
    apply route S _ _ v.val.1.2 v.val.2.2
    rcases mem_union.mp v.prop with hv|hv
    · obtain ⟨ha,hb⟩ := mem_product.mp hv
      have h₁ := (memA _).mp ha
      have h₂ := (memA _).not.mp (mem_sdiff.mp hb).2
      simp [h₁,h₂]
    · obtain ⟨ha,hb⟩ := mem_product.mp hv
      have h₁ := (memA _).not.mp (mem_sdiff.mp ha).2
      have h₂ := (memA _).mp hb
      simp [h₁,h₂]
  choose e r u he hu using hpack
  let P := (((boundary (clockGraph k) S) × Stage) × Word k) × (Fin (k+1) × Fin (k+1))
  let f (v : D) : P := (((⟨e v,he v⟩,r v),u v),v.val.1.2,v.val.2.2)
  let dec (p : P) : State k × State k :=
    let d := decodeRoute p.1.1.2 p.1.1.1.val p.1.2
    ((d.1,p.2.1),(d.2,p.2.2))
  have hleft (v : D) : dec (f v) = v.val := by simp [dec,f,hu]
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (by simpa only [hleft] using congrArg dec hab)
  let N := 2^k*(k+1)
  have hn : Fintype.card (State k) = N := by simp [State,Word,N]
  have hdj : Disjoint (A ×ˢ A') (A' ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp (mem_product.mp hv').1).2 (mem_product.mp hv).1
  have hsize : D.card = 2*S.card*(N-S.card) := by
    simp only [D,card_union_of_disjoint hdj,card_product,A',card_sdiff_of_subset (subset_univ _),
      card_univ,hn,hA]
    ring
  have hh := Fintype.card_le_of_injective f hinj
  have hstage : Fintype.card Stage = 4 := by decide
  simp only [P,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    hstage,hsize] at hh
  change 2*S.card ≤ (clockGraph k).vertices.card at hs
  rw [clockGraph_card] at hs
  have hhalf : N ≤ 2*(N-S.card) := by change 2*S.card ≤ N at hs; omega
  have hcut : S.card*N ≤ (4*(k+1)*(boundary (clockGraph k) S).card)*N := by
    calc
      _ ≤ S.card*(2*(N-S.card)) := Nat.mul_le_mul_left _ hhalf
      _ = _ := by ring
      _ ≤ _ := hh
      _ = _ := by dsimp [N]; ring
  have hsmall := Nat.le_of_mul_le_mul_right hcut (show 0 < N by dsimp [N]; positivity)
  have hr : (S.card:ℝ) ≤ 4*((k:ℝ)+1)*(boundary (clockGraph k) S).card := by exact_mod_cast hsmall
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

end OMA.S_mo_345324

namespace OMA.S_mo_345324

theorem max_degree_tradeoff {c : ℝ} (hc : 1 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ {n : ℕ} (G : CubeSubgraph n) {h : ℝ} (D : ℕ),
      0 < h → Expands G h → c^n ≤ (G.vertices.card : ℝ) →
      (∀ x ∈ G.vertices, degree G x ≤ D) → a*n*h ≤ D := by
  obtain ⟨a,ha,H⟩ := exponential_tradeoff hc
  refine ⟨a,ha,?_⟩
  intro n G h D hh hE hV hD
  have hcard := (pow_pos (by linarith : (0:ℝ)<c) n).trans_le hV
  have hd : 2*G.edges.card ≤ D*G.vertices.card := by
    rw [← degree_sum]
    simpa [mul_comm] using Finset.sum_le_sum hD
  apply (mul_le_mul_iff_left₀ hcard).mp
  exact (H G hh hE hV).trans (by exact_mod_cast hd)

end OMA.S_mo_345324

open OMA.S_mo_345324 in
theorem OMA.solution : type_of% @OMA.S_mo_345324.main := by
  refine ⟨fun _ hc => max_degree_tradeoff hc, ?_, ?_, ?_⟩
  · rintro ⟨D,h,c,hh,hc,N,H⟩
    obtain ⟨a,ha,hbound⟩ := max_degree_tradeoff hc
    obtain ⟨m,hm⟩ := exists_nat_gt ((D:ℝ)/(a*h))
    let n := max m N
    obtain ⟨G,hV,hD,hE⟩ := H n (le_max_right ..)
    have hn : (m:ℝ) ≤ n := by exact_mod_cast le_max_left m N
    have hlarge := (div_lt_iff₀ (mul_pos ha hh)).mp (hm.trans_le hn)
    have := hbound G D hh hE hV hD
    nlinarith
  · exact fun n => ⟨fullCube n, fullCube_card n, fun x _ => fullCube_degree_le x, fullCube_expands n⟩
  · exact fun k => ⟨clockGraph k, clockGraph_card k, fun x _ => clockGraph_degree_le x, clockGraph_expands k⟩
