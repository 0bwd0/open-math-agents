import OMAStatements.S_mo_301400

namespace OMA.X_mo_301400
open OMA.S_mo_301400 SimpleGraph Matrix
def bits (a b c d e f : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false,a,b,c],![a,false,d,e],![b,d,false,f],![c,e,f,false]]
def ranks : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3],![1,3,0,2],![0,2,3,1]]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma certificate : ∀ a b c d e f : Bool, ∃ j : Fin 3, ∀ x y z : Fin 4,
    bits a b c d e f x y = true → bits a b c d e f y z = true →
    ranks j x < ranks j y → ranks j y < ranks j z → bits a b c d e f x z = true := by decide
lemma ordering (G : SimpleGraph (Fin 4)) : ∃ r : Fin 4 → Fin 4, Function.Injective r ∧
    ∀ x y z, G.Adj x y → G.Adj y z → r x < r y → r y < r z → G.Adj x z := by
  classical
  let a (x y : Fin 4) := decide (G.Adj x y)
  have eq (x y : Fin 4) : bits (a 0 1) (a 0 2) (a 0 3) (a 1 2) (a 1 3) (a 2 3) x y = true ↔ G.Adj x y := by
    fin_cases x <;> fin_cases y <;> simp [bits,a] <;> exact G.adj_comm _ _
  obtain ⟨j,hj⟩ := certificate (a 0 1) (a 0 2) (a 0 3) (a 1 2) (a 1 3) (a 2 3)
  exact ⟨ranks j,(fun {_ _} => (by decide : ∀ i : Fin 3, ∀ x y : Fin 4, ranks i x = ranks i y → x = y) j _ _),
    fun x y z h h' l l' => (eq x z).mp (hj x y z ((eq x y).mpr h) ((eq y z).mpr h') l l')⟩
end OMA.X_mo_301400
open OMA.S_mo_301400 OMA.X_mo_301400 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_301400.main := by
  constructor
  · intro O ho
    classical
    let G := cycleGraph 5
    have adj : ∀ i : Fin 5, G.Adj i (i+1) := by dsimp [G]; decide
    have two (i : Fin 5) : G.dist i (i+1+1) = 2 := by
      change (G.edist i (i+1+1)).toNat = 2
      rw [G.edist_eq_two_iff.mpr ⟨(by decide : ∀ i : Fin 5, i ≠ i+1+1) i,
        (by dsimp [G]; decide : ∀ i : Fin 5, ¬ G.Adj i (i+1+1)) i,
        i+1,adj i,(adj (i+1)).symm⟩]
      rfl
    have same : ∀ a b c d e : Bool, a=b ∨ b=c ∨ c=d ∨ d=e ∨ e=a := by decide
    let f (i : Fin 5) := decide (O i (i+1))
    have aux : ∃ i : Fin 5, f i = f (i+1) := by
      rcases same (f 0) (f 1) (f 2) (f 3) (f 4) with h|h|h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
    obtain ⟨i,hi⟩ := aux
    have hiff : O i (i+1) ↔ O (i+1) (i+1+1) := by simpa [f] using congrArg (fun b : Bool => b = true) hi
    by_cases he : O i (i+1)
    · exact ⟨i,i+1,i+1+1,he,hiff.mp he,two i⟩
    · exact ⟨i+1+1,i+1,i,(ho.2 _ _ (adj (i+1)).symm).mpr (he ∘ hiff.mpr),
        (ho.2 _ _ (adj i).symm).mpr he,(G.dist_comm ..).trans (two i)⟩
  · intro k hk G h
    let f : Fin k ↪ Fin 4 := Fin.castLEEmb (by omega)
    obtain ⟨r,hr,ht⟩ := ordering (G.map f)
    let O (x y : Fin k) := G.Adj x y ∧ r (f x) < r (f y)
    have hO : IsOrientation G O := by
      refine ⟨fun _ _ h => h.1,?_⟩
      intro x y h
      have ne : r (f x) ≠ r (f y) := fun e => h.ne (f.injective (hr e))
      dsimp [O]
      simp only [h,h.symm,true_and,not_lt]; omega
    obtain ⟨x,y,z,hxy,hyz,hd⟩ := h O hO
    have hxz := ht _ _ _ (map_adj_apply.mpr hxy.1) (map_adj_apply.mpr hyz.1) hxy.2 hyz.2
    have hd' := dist_eq_one_iff_adj.mpr (map_adj_apply.mp hxz)
    omega
