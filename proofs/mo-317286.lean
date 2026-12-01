import OMAStatements.S_mo_317286
import Mathlib
open OMA.S_mo_317286
private def ren {S T : Type} (u : S → T) (c : Context S) : Context T :=
  ⟨c.n, u ∘ c.letter, c.words⟩
private lemma push {S G H : Type} [Group G] [Group H] {c : Context S} {g : S → G}
    (h : c.Holds g) (φ : G →* H) : c.Holds (φ ∘ g) := by
  refine ⟨fun i j => (h.1 i j).map φ, ?_⟩
  intro w hw
  have e := congrArg φ (h.2 w hw)
  rw [MonoidHom.map_list_prod, map_one, List.map_map] at e
  refine Eq.trans (congrArg List.prod (List.map_congr_left ?_)) e
  intro ⟨i,b⟩ _; cases b <;> simp
private def cross {T : Type} (x y : T) : Context T := ⟨2, ![x,y], []⟩
private theorem cross_iff {T H : Type} [Group H] (x y : T) (f : T → H) :
    (cross x y).Holds f ↔ Commute (f x) (f y) := by
  constructor
  · intro h; exact h.1 (0 : Fin 2) (1 : Fin 2)
  · intro h; constructor
    · intro i j; fin_cases i <;> fin_cases j <;> first | exact h | exact h.symm | apply Commute.refl
    · intro w hw; cases hw
private abbrev A := Multiplicative (ZMod 3)
private def tab (a b : A) : Context A :=
  ⟨3, ![a,b,a*b], [[(0,true),(1,true),(2,false)]]⟩
private theorem tab_mul {H : Type} [Group H] {a b : A} {f : A → H}
    (h : (tab a b).Holds f) : f a * f b = f (a*b) := by
  have e := h.2 _ (List.mem_cons_self ..)
  simpa [tab, ← mul_assoc, mul_inv_eq_one] using e
private lemma tab_id (a b : A) : (tab a b).Holds id := by
  constructor
  · intro i j; apply Commute.all
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    simp [tab]

theorem OMA.solution : type_of% @OMA.S_mo_317286.main := by
  classical
  intro G _ _ hG ⟨x,y,hxy⟩
  obtain ⟨S,hS,C,g,hgen,hrel,hlift⟩ := hG
  letI := Fintype.ofFinite S
  refine ⟨G × A, inferInstance, inferInstance, ?_, ⟨(x,1),(y,1), fun h => hxy (congrArg Prod.fst h)⟩, ?_⟩
  · let l : S → S ⊕ A := Sum.inl
    let r : A → S ⊕ A := Sum.inr
    let k : S ⊕ A → G × A := Sum.elim (fun s => (g s,1)) (fun a => (1,a))
    let D := C.map (ren l) ++ (Finset.univ.toList : List (S × A)).map (fun p => cross (l p.1) (r p.2)) ++ (Finset.univ.toList : List (A × A)).map (fun p => ren r (tab p.1 p.2))
    have memD (c : Context (S ⊕ A)) : c ∈ D ↔ ((∃ t ∈ C, ren l t = c) ∨ (∃ p : S × A, cross (l p.1) (r p.2) = c)) ∨ (∃ p : A × A, ren r (tab p.1 p.2) = c) := by
      simp only [D,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    refine ⟨S ⊕ A, inferInstance, D, k, ?_, ?_, ?_⟩
    · apply top_unique; intro p _
      let U := Subgroup.closure (Set.range k)
      have left : Subgroup.closure (Set.range g) ≤ U.comap (MonoidHom.inl G A) := (Subgroup.closure_le _).mpr (by rintro _ ⟨s,rfl⟩; exact Subgroup.subset_closure ⟨l s,rfl⟩)
      have hl : (p.1,(1:A)) ∈ U := left (by rw [hgen]; trivial : p.1 ∈ Subgroup.closure (Set.range g))
      have hr : ((1:G),p.2) ∈ U := Subgroup.subset_closure ⟨r p.2,rfl⟩
      simpa [Prod.mk_mul_mk] using U.mul_mem hl hr
    · intro c hc
      rcases (memD c).1 hc with ((⟨t,ht,rfl⟩ | ⟨⟨s,a⟩,rfl⟩) | ⟨⟨a,b⟩,rfl⟩)
      · exact push (hrel t ht) (MonoidHom.inl G A)
      · apply (cross_iff ..).2
        change (g s,(1:A)) * ((1:G),a) = ((1:G),a) * (g s,(1:A))
        simp [Prod.mk_mul_mk]
      · exact push (tab_id a b) (MonoidHom.inr G A)
    · intro H _ f hf
      obtain ⟨φ,hφ⟩ := hlift H (f ∘ l) (fun c hc => hf (ren l c) ((memD _).2 (Or.inl (Or.inl ⟨c,hc,rfl⟩))))
      have hm (a b : A) : f (r a) * f (r b) = f (r (a*b)) := tab_mul (f := f ∘ r) (hf _ ((memD _).2 (Or.inr ⟨(a,b),rfl⟩)))
      let ψ : A →* H := { toFun := f ∘ r, map_one' := mul_left_cancel (a := f (r 1)) (by simpa using hm 1 1), map_mul' := fun a b => (hm a b).symm }
      have comm (v : G) (a : A) : Commute (φ v) (ψ a) := by
        have hv : v ∈ Subgroup.closure (Set.range g) := by simp [hgen]
        induction hv using Subgroup.closure_induction with
        | mem z hz => obtain ⟨s,rfl⟩ := hz; rw [hφ]; exact (cross_iff (l s) (r a) f).1 (hf _ ((memD _).2 (Or.inl (Or.inr ⟨(s,a),rfl⟩))))
        | one => simp
        | mul u v _ _ hu hv => simpa using hu.mul_left hv
        | inv u _ hu => simpa using hu.inv_left
      refine ⟨φ.noncommCoprod ψ comm, ?_⟩
      rintro (s|a)
      · change φ (g s) * ψ 1 = _; simpa using hφ s
      · change φ 1 * ψ a = _; simp [ψ,r]
  · intro n he
    rw [Nat.card_prod] at he
    change Nat.card G * Nat.card (ZMod 3) = _ at he
    rw [Nat.card_zmod] at he
    have hd : 3 ∣ 2^n := he ▸ dvd_mul_left 3 _
    have := Nat.prime_three.dvd_of_dvd_pow hd
    omega
