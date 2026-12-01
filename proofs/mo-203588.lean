import OMAStatements.S_mo_203588
import Mathlib
open OMA.S_mo_203588
private def Good {m} (rs : List (Row m)) (x : Fin m → ℝ) := ∀ r ∈ rs, 0 ≤ val r x
private lemma subst_val {m} (s : Row m) (r : Row (m+1)) (y : Fin m → ℝ) : val (substRow s r) y = val r (Fin.cons (val s y) y) := by
  simp only [val, substRow, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_add_distrib, mul_add, ← mul_assoc, Finset.mul_sum]
  ring
private lemma root_zero {m} (r : Row (m+1)) (y : Fin m → ℝ) (h : r.v 0 ≠ 0) : val r (Fin.cons (val (root r) y) y) = 0 := by
  simp only [val, root, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ, mul_add, Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ h, neg_mul, Finset.sum_neg_distrib]
  ring
private lemma move_val {m} (r : Row (m+1)) (y : Fin m → ℝ) (u t : ℝ) : val r (Fin.cons t y) = val r (Fin.cons u y) + r.v 0 * (t-u) := by
  simp only [val, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ]; ring
private lemma corner {m} (rs : List (Row (m+1))) (x : Fin (m+1) → ℝ) (hx : Good rs x) :
    ∃ s ∈ ((⟨0,fun _ => 0⟩ : Row m) :: rs.map root), Good rs (Fin.cons (val s (Fin.tail x)) (Fin.tail x)) := by
  classical
  let y := Fin.tail x
  let u := x 0
  have hu : Good rs (Fin.cons u y) := by simpa [u,y,Fin.cons_self_tail] using hx
  let z : Row m := ⟨0,fun _ => 0⟩
  let L := rs.toFinset.filter (fun r => 0 < r.v 0)
  let U := rs.toFinset.filter (fun r => r.v 0 < 0)
  let f := fun r : Row (m+1) => val (root r) y
  have rel (r : Row (m+1)) (hr : r.v 0 ≠ 0) (t : ℝ) : val r (Fin.cons t y) = r.v 0 * (t-f r) := by rw [move_val r y (f r) t, root_zero r y hr, zero_add]
  by_cases hl : L.Nonempty
  · obtain ⟨r,hr,hm⟩ := L.exists_max_image f hl
    obtain ⟨hrm,hrp⟩ := Finset.mem_filter.mp hr
    have hr' : r ∈ rs := List.mem_toFinset.mp hrm
    have H := hu r hr'
    rw [rel r hrp.ne' u] at H
    have leu : f r ≤ u := sub_nonneg.mp (nonneg_of_mul_nonneg_right H hrp)
    refine ⟨root r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr',rfl⟩), ?_⟩
    intro q hq
    by_cases hp : 0 < q.v 0
    · rw [rel q hp.ne' (f r)]; exact mul_nonneg hp.le (sub_nonneg.mpr (hm q (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq,hp⟩)))
    · rw [move_val q y u (f r)]; exact add_nonneg (hu q hq) (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hp) (sub_nonpos.mpr leu))
  · by_cases hh : U.Nonempty
    · obtain ⟨r,hr,hm⟩ := U.exists_min_image f hh
      obtain ⟨hrm,hrp⟩ := Finset.mem_filter.mp hr
      have hr' : r ∈ rs := List.mem_toFinset.mp hrm
      have H := hu r hr'
      rw [rel r hrp.ne u] at H
      have leu : u ≤ f r := sub_nonpos.mp (nonpos_of_mul_nonneg_right H hrp)
      refine ⟨root r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr',rfl⟩), ?_⟩
      intro q hq
      by_cases hp : q.v 0 < 0
      · rw [rel q hp.ne (f r)]; exact mul_nonneg_of_nonpos_of_nonpos hp.le (sub_nonpos.mpr (hm q (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq,hp⟩)))
      · rw [move_val q y u (f r)]; exact add_nonneg (hu q hq) (mul_nonneg (le_of_not_gt hp) (sub_nonneg.mpr leu))
    · refine ⟨z, List.mem_cons_self, ?_⟩
      intro q hq
      have hp : ¬0 < q.v 0 := fun h => hl ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq,h⟩⟩
      have hn : ¬q.v 0 < 0 := fun h => hh ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq,h⟩⟩
      have he : q.v 0 = 0 := by linarith
      rw [move_val q y u, he, zero_mul, add_zero]; exact hu q hq
private lemma solver (m : ℕ) (rs : List (Row m)) : (∀ x ∈ solve m rs, Good rs x) ∧ ((∃ x, Good rs x) → ∃ x, x ∈ solve m rs) := by
  induction m with
  | zero =>
    simp only [solve]; split <;> rename_i h
    · exact ⟨fun x _ r hr => by simpa [val] using of_decide_eq_true (List.all_eq_true.mp h r hr), fun _ => ⟨_,List.mem_cons_self⟩⟩
    · refine ⟨by simp, ?_⟩
      rintro ⟨x,hx⟩; exfalso; apply h; apply List.all_eq_true.mpr; intro r hr; simpa [val] using hx r hr
  | succ m ih =>
    constructor
    · intro x hx
      obtain ⟨s,hs,y,hy,rfl⟩ := (by simpa only [solve,List.mem_flatMap,List.mem_map] using hx : ∃ s ∈ _, ∃ y ∈ solve m (rs.map (substRow s)), Fin.cons (val s y) y = x)
      intro r hr; rw [← subst_val]; exact (ih _).1 y hy _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    · rintro ⟨x,hx⟩
      obtain ⟨s,hs,H⟩ := corner rs x hx
      obtain ⟨y,hy⟩ := (ih (rs.map (substRow s))).2 ⟨Fin.tail x, by
        intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr; rw [subst_val]; exact H q hq⟩
      exact ⟨_,List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩
private lemma box_good {n} (k : Cell n) (x : Cell n → ℝ) : Good (boxRows k) x ↔ 0 ≤ x k ∧ x k ≤ 1 := by
  simp [Good,boxRows,val,ite_mul]
private lemma eq_good {n} (w : Cell n → Bool) (t : ℝ) (x : Cell n → ℝ) : Good (eqRows w t) x ↔ (∑ q, if w q then x q else 0) = t := by
  have aux : (∑ q, if w q then -x q else 0) = -(∑ q, if w q then x q else 0) := by rw [← Finset.sum_neg_distrib]; congr 1; ext q; split <;> simp_all
  simp [Good,eqRows,val,ite_mul,aux]; constructor <;> intro h <;> (try constructor) <;> linarith
private lemma append_good {m} (l s : List (Row m)) (x : Fin m → ℝ) : Good (l++s) x ↔ Good l x ∧ Good s x := by simp [Good,or_imp,forall_and]
private lemma family_good {m k} (f : Fin k → List (Row m)) (x : Fin m → ℝ) : Good (List.ofFn f).flatten x ↔ ∀ i, Good (f i) x := by simp [Good,List.mem_flatten,List.mem_ofFn]; grind
private lemma correct {n} (a b : Fin (2*n-1) → ℝ) (x : Cell n → ℝ) : Good (rows n a b) x ↔ Fits n a b x := by simp [rows,append_good,family_good,box_good,eq_good,Fits,and_assoc]
theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  intro n hn a b hab
  have H := solver (n*n) (rows n a b)
  constructor
  · intro x hx; exact (correct a b x).mp (H.1 x hx)
  · constructor
    · intro h; cases he : solve (n*n) (rows n a b) with
      | nil => simp [he] at h
      | cons x xs => exact ⟨x,(correct a b x).mp (H.1 x (by simp [he]))⟩
    · rintro ⟨x,hx⟩; obtain ⟨y,hy⟩ := H.2 ⟨x,(correct a b x).mpr hx⟩; cases he : solve (n*n) (rows n a b) <;> simp_all
