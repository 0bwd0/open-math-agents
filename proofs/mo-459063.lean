import OMAStatements.S_mo_459063
import Mathlib
open OMA.S_mo_459063
private theorem bounded {s : Multiset ℕ} (h : ∀ x ∈ s, 1 < x) : s.card ≤ s.prod ∧ ∀ x ∈ s, x ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    obtain ⟨hc, hx⟩ := ih (fun x h' => h x (by simp [h']))
    have hp : 0 < s.prod := Multiset.prod_pos (fun x hx => by have := h x (by simp [hx]); omega)
    simp only [Multiset.card_cons, Multiset.prod_cons, Multiset.mem_cons]
    constructor
    · nlinarith [Nat.mul_le_mul_right s.prod (show 2 ≤ a by omega)]
    · rintro x (rfl | h')
      · exact Nat.le_mul_of_pos_right _ hp
      · exact (hx x h').trans (Nat.le_mul_of_pos_left _ (by omega))
private instance (b m j : ℕ) [hb : Fact (1 < b)] : Finite (Rest b m j) := by
  classical
  let U := (Finset.range (m+1)).val
  let T := m • U
  apply Finite.of_injective (β := T.powerset.toFinset) (fun (s : Rest b m j) => ⟨s.val, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ s.val
    · obtain ⟨hc,hh⟩ := bounded (fun x hx => (s.property.2 x hx).1)
      have hp : 0 < b^j := pow_pos (by have := hb.out; omega) _
      have hm : s.val.prod ≤ m := (Nat.le_mul_of_pos_right _ hp).trans_eq s.property.1
      have hu : x ∈ U := Finset.mem_range.mpr (by have := hh x hx; omega)
      have hp' := Multiset.count_pos.mpr hu
      rw [Multiset.count_nsmul]; exact (Multiset.count_le_card x s.val).trans (hc.trans (hm.trans (Nat.le_mul_of_pos_right _ hp')))
    · simp [Multiset.count_eq_zero.mpr hx]))⟩)
  intro a c e
  have hv : a.val = c.val := congrArg (fun z => z.val) e
  exact Subtype.ext hv
private abbrev V (b m : ℕ) := Σ j : Fin (m+1), Rest b m j × Nat.Partition j.val
private theorem veq {b m} (x y : V b m) (h : x.2.1.val = y.2.1.val) (h' : x.2.2.parts = y.2.2.parts) : x = y := by
  rcases x with ⟨i,a,t⟩
  rcases y with ⟨j,c,u⟩
  change t.parts = u.parts at h'
  have e : i = j := Fin.ext (t.parts_sum.symm.trans ((congrArg Multiset.sum h').trans u.parts_sum))
  subst j
  cases Subtype.ext h
  cases Nat.Partition.ext h'
  rfl
private theorem prods (b : ℕ) (s : Multiset ℕ) : (s.map (b^·)).prod = b^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [pow_add, ih]
theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  classical
  intro b m hb hm
  let P := fun x : ℕ => ∃ i : ℕ, x = b^i
  let L := fun x : ℕ => Nat.log b x
  have inv : ∀ x, P x → b^(L x) = x := by
    rintro x ⟨i,rfl⟩; simp [L,Nat.log_pow hb]
  have undo (s : Multiset ℕ) : ((s.filter P).map L).map (b^·) = s.filter P := by
    rw [Multiset.map_map, ← Multiset.map_id (s.filter P)]
    exact Multiset.map_congr (Multiset.map_id _) (fun x hx => inv x (Multiset.mem_filter.mp hx).2)
  letI : Fact (1 < b) := ⟨hb⟩
  let split (s : Factors m) : V b m := by
    let a := s.val.filter P
    let c := s.val.filter (fun x => ¬ P x)
    have he : a+c = s.val := Multiset.filter_add_not _ _
    let t := a.map L
    have hp : a.prod = b^t.sum := (congrArg Multiset.prod (undo s.val)).symm.trans (prods b t)
    have H : c.prod * b^t.sum = m := by rw [← hp, mul_comm, ← Multiset.prod_add, he, s.property.1]
    have hc : 0 < c.prod := Multiset.prod_pos (fun x hx => by have := s.property.2 x (Multiset.mem_filter.mp hx).1; omega)
    have hj := Nat.lt_pow_self hb (n := t.sum)
    have hle := (Nat.le_mul_of_pos_left (b^t.sum) hc).trans_eq H
    refine ⟨⟨t.sum, by omega⟩, ⟨c,H,?_⟩, ⟨t,?_,rfl⟩⟩
    · intro x hx; exact ⟨s.property.2 x (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩
    · intro x hx; obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
      have h := inv y (Multiset.mem_filter.mp hy).2
      have h' := s.property.2 y (Multiset.mem_filter.mp hy).1
      by_contra! e; have hz : L y = 0 := by omega
      simp [hz] at h; omega
  let join (v : V b m) : Factors m := by
    obtain ⟨j,c,t⟩ := v
    refine ⟨c.val + t.parts.map (b^·), ?_, ?_⟩
    · simpa only [Multiset.prod_add, prods,t.parts_sum] using c.property.1
    · intro x hx; rcases Multiset.mem_add.mp hx with h|h
      · exact (c.property.2 x h).1
      · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h; exact one_lt_pow₀ hb (by have := t.parts_pos hy; omega)
  have E : Factors m ≃ V b m := {
    toFun := split
    invFun := join
    left_inv := by
      intro s; apply Subtype.ext
      change s.val.filter (fun x => ¬ P x) + ((s.val.filter P).map L).map (b^·) = _
      rw [undo,add_comm,Multiset.filter_add_not]
    right_inv := by
      rintro ⟨j,c,t⟩
      let u := t.parts.map (b^·)
      have hu : ∀ x ∈ u, P x := by intro x hx; obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx; exact ⟨i,rfl⟩
      have hc : ∀ x ∈ c.val, ¬P x := fun x hx => (c.property.2 x hx).2
      apply veq
      · change (c.val+u).filter (fun x => ¬P x) = c.val
        rw [Multiset.filter_add,Multiset.filter_eq_self.mpr hc,Multiset.filter_eq_nil.mpr (by intro x hx h; exact h (hu x hx)),add_zero]
      · change ((c.val+u).filter P).map L = t.parts
        rw [Multiset.filter_add,Multiset.filter_eq_nil.mpr hc,Multiset.filter_eq_self.mpr hu,zero_add]
        simp [u,L,Multiset.map_map,Function.comp_def,Nat.log_pow hb] }
  rw [Nat.card_congr E, Nat.card_sigma]; simp [Nat.card_prod]
