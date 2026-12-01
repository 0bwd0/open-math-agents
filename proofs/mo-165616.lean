import OMAStatements.S_mo_165616
import Mathlib
open Finset
 theorem OMA.solution : type_of% @OMA.S_mo_165616.main := by
  intro n p hn hnp hp
  dsimp only
  let P := (Ioc n (2*p)).filter Nat.Prime
  let S := P.image (fun x : ℕ => (x : ZMod p))
  have memP (x) : x ∈ P ↔ (n < x ∧ x ≤ 2*p) ∧ Nat.Prime x := by simp [P]
  have pp : p ∈ P := (memP p).2 ⟨⟨hnp,by omega⟩,hp⟩
  obtain ⟨q,hq,hpq,hqb⟩ := Nat.bertrand p hp.ne_zero
  have qp : q ∈ P := (memP q).2 ⟨⟨by omega,hqb⟩,hq⟩
  have hsub : ({p,q} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have two := card_le_card hsub
  rw [card_pair hpq.ne] at two
  refine ⟨two, ?_⟩
  have oddp := hp.odd_of_ne_two (by omega)
  have sc : S.card = P.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    obtain ⟨⟨hx1,hx2⟩,hxp⟩ := (memP x).1 hx
    obtain ⟨⟨hy1,hy2⟩,hyp⟩ := (memP y).1 hy
    obtain ⟨a,ha⟩ := hxp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hyp.odd_of_ne_two (by omega)
    have e := (ZMod.natCast_eq_natCast_iff x y p).1 he
    rw [Nat.ModEq] at e
    have A := Nat.mod_add_div x p
    have B := Nat.mod_add_div y p
    have X : x / p ≤ 1 := by apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul hp.pos).2; omega
    have Y : y / p ≤ 1 := by apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul hp.pos).2; omega
    obtain ⟨c,hc⟩ := oddp
    interval_cases x / p <;> interval_cases y / p <;> simp_all <;> omega
  have sn : S.Nonempty := ⟨_,mem_image_of_mem _ pp⟩
  open scoped Pointwise in
  have growth (t : ℕ) : min p (1+t*(P.card-1)) ≤ (t • S).card := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [succ_nsmul]
      have h := ZMod.cauchy_davenport hp (sn.nsmul (n := t)) sn
      rw [sc] at h
      rw [Nat.succ_mul]; omega
  intro t m ht hm
  change p-1 ≤ t*(P.card-1) at ht
  haveI : NeZero p := ⟨hp.ne_zero⟩
  open scoped Pointwise in
  have full : t • S = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]; have := growth t; have := card_le_univ (t • S); rw [ZMod.card] at this; omega
  open scoped Pointwise in
  have lift (j : ℕ) (z : ZMod p) (hz : z ∈ j • S) : ∃ l : List ℕ, (l.sum : ZMod p) = z ∧ l.sum ≤ 2*p*j ∧ ∀ x ∈ l, x ∈ P := by
    induction j generalizing z with
    | zero => simp at hz; subst z; exact ⟨[], by simp⟩
    | succ j ih =>
      rw [succ_nsmul] at hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨l,hl,hb,ha⟩ := ih u hu
      refine ⟨x::l, by simp [hl,add_comm], ?_, by simpa using And.intro hx ha⟩
      simp only [List.sum_cons,Nat.mul_succ]; have := ((memP x).1 hx).1.2; omega
  obtain ⟨l,he,hb,ha⟩ := lift t m (by rw [full]; simp)
  have le : l.sum ≤ m := by omega
  have dvd : p ∣ m-l.sum := (ZMod.natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_sub le,he,sub_self])
  obtain ⟨a,ha'⟩ := dvd
  refine ⟨l ++ List.replicate a p, ?_, ?_⟩
  · simp [Nat.mul_comm a p]; omega
  · intro x hx
    have hxP : x ∈ P := by
      rcases List.mem_append.mp hx with h|h
      · exact ha x h
      · have := List.eq_of_mem_replicate h; subst x; exact pp
    obtain ⟨⟨h,_⟩,pr⟩ := (memP x).1 hxP
    exact ⟨⟨h,pr.isPrimePow⟩,by rw [Nat.totient_prime pr]; omega⟩
