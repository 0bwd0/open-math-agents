import OMAReductions.R_mo_42187_R1
import Mathlib

-- Credit: @chenran818
-- Exact rational Laplacian comparisons and seven explicit competitor certificates.
namespace OMA.R_mo_42187_R1_H2_R1
open OMA.S_mo_42187
open SimpleGraph Matrix
theorem connected_of_rank {V : Type*} (G : SimpleGraph V) (root : V) (rank : V → ℕ)
    (h : ∀ v : V, v ≠ root → ∃ w, G.Adj v w ∧ rank w < rank v) : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root,?_⟩
  have aux : ∀ k : ℕ, ∀ v : V, rank v = k → G.Reachable v root := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v he
      by_cases hv : v=root
      · subst v
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨w,hw,hr⟩ := h v hv
        exact hw.reachable.trans (ih (rank w) (by omega) w rfl)
  intro w
  exact (aux _ w rfl).symm

theorem three_conn_rank {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 4 ≤ n)
    (root : Fin (n+1) → Fin (n+1) → Fin n)
    (rank : Fin (n+1) → Fin (n+1) → Fin n → ℕ)
    (hr : ∀ a b, (root a b).val ≠ a.val ∧ (root a b).val ≠ b.val)
    (hdesc : ∀ a b (v : Fin n), v.val ≠ a.val → v.val ≠ b.val → v ≠ root a b →
      ∃ w : Fin n, w.val ≠ a.val ∧ w.val ≠ b.val ∧ G.Adj v w ∧ rank a b w < rank a b v) :
    4 ≤ n ∧ ∀ S : Finset (Fin n), S.card ≤ 2 → (G.induce ((S : Set (Fin n))ᶜ)).Connected := by
  refine ⟨hn,?_⟩
  intro S hS
  obtain ⟨a,b,hab⟩ : ∃ a b : Fin (n+1), ∀ v : Fin n, v ∉ S ↔ v.val ≠ a.val ∧ v.val ≠ b.val := by
    have hc : S.card=0 ∨ S.card=1 ∨ S.card=2 := by omega
    rcases hc with hc|hc|hc
    · have he := Finset.card_eq_zero.mp hc
      subst S
      exact ⟨⟨n,by omega⟩,⟨n,by omega⟩,fun v => by simp [Nat.ne_of_lt v.isLt]⟩
    · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hc
      refine ⟨u.castSucc,⟨n,by omega⟩,?_⟩
      intro v
      simp [Fin.ext_iff,Nat.ne_of_lt v.isLt]
    · obtain ⟨u,w,_,rfl⟩ := Finset.card_eq_two.mp hc
      refine ⟨u.castSucc,w.castSucc,?_⟩
      intro v
      simp [Fin.ext_iff]
  let R : ↥((S : Set (Fin n))ᶜ) := ⟨root a b, (hab _).mpr (hr a b)⟩
  apply connected_of_rank (G.induce ((S : Set (Fin n))ᶜ)) R (fun v => rank a b v.1)
  intro v hv
  have hmem := (hab v.1).mp v.2
  have hne : v.1 ≠ root a b := fun h => hv (Subtype.ext h)
  obtain ⟨w,hwa,hwb,hadj,hl⟩ := hdesc a b v.1 hmem.1 hmem.2 hne
  exact ⟨⟨w,(hab w).mpr ⟨hwa,hwb⟩⟩,hadj,hl⟩


set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test6 :
    ∃ (J : SimpleGraph (Fin 6)) (_ : DecidableRel J.Adj),
      (4 ≤ 6 ∧ ∀ S : Finset (Fin 6), S.card ≤ 2 → (J.induce ((S : Set (Fin 6))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 5 => if i=j then ∑ v : Fin 6, if J.Adj (Fin.castLE (by decide : 5 ≤ 6) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 5 ≤ 6) i) (Fin.castLE (by decide : 5 ≤ 6) j) then -1 else 0 : Matrix (Fin 5) (Fin 5) ℚ) = 75 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 6 => (a.val,b.val) ∈ ([(0,1), (0,2), (0,3), (1,2), (1,4), (2,5), (3,4), (3,5), (4,5)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 7 → Fin 7 → Fin 6 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [2171136, 1187840, 2170880, 2162944, 2109696, 73984, 2171136, 1187840, 2232576, 2232320, 2294016, 2101504, 135424, 2232576, 2170880, 2232320, 2232336, 3276816, 2101264, 135184, 2232336, 2162944, 2294016, 3276816, 2228496, 2097424, 131344, 2228496, 2109696, 2101504, 2101264, 2097424, 2101520, 4368, 2101520, 73984, 135424, 135184, 131344, 4368, 135440, 135440, 2171136, 2232576, 2232336, 2228496, 2101520, 135440, 2232592]
    let rank : Fin 7 → Fin 7 → Fin 6 → ℕ := fun a b v =>
      (table[a.val*7+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 5) (Fin 5) ℚ := !![1, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0;
      (-1/3), (-1/2), 1, 0, 0;
      (-1/3), (-1/8), (-1/4), 1, 0;
      0, (-3/8), (-1/4), (-1/2), 1]
    let U : Matrix (Fin 5) (Fin 5) ℚ := !![3, -1, -1, -1, 0;
      0, (8/3), (-4/3), (-1/3), -1;
      0, 0, 2, (-1/2), (-1/2);
      0, 0, 0, (5/2), (-5/4);
      0, 0, 0, 0, (15/8)]
    have hLU : L*U = (fun i j : Fin 5 => if i=j then ∑ v : Fin 6, if J.Adj (Fin.castLE (by decide : 5 ≤ 6) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 5 ≤ 6) i) (Fin.castLE (by decide : 5 ≤ 6) j) then -1 else 0 : Matrix (Fin 5) (Fin 5) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test7 :
    ∃ (J : SimpleGraph (Fin 7)) (_ : DecidableRel J.Adj),
      (4 ≤ 7 ∧ ∀ S : Finset (Fin 7), S.card ≤ 2 → (J.induce ((S : Set (Fin 7))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 6 => if i=j then ∑ v : Fin 7, if J.Adj (Fin.castLE (by decide : 6 ≤ 7) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 6 ≤ 7) i) (Fin.castLE (by decide : 6 ≤ 7) j) then -1 else 0 : Matrix (Fin 6) (Fin 6) ℚ) = 209 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 7 => (a.val,b.val) ∈ ([(0,1), (0,2), (0,3), (1,2), (1,4), (2,5), (3,5), (3,6), (4,5), (4,6), (5,6)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 8 → Fin 8 → Fin 7 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [35729664, 34742272, 35729408, 35717376, 52441344, 33632512, 2175232, 35729664, 34742272, 35852544, 35852288, 52625664, 35655936, 33755392, 2298112, 35852544, 35729408, 35852288, 35786768, 53608464, 35655696, 33689616, 2232336, 35786768, 35717376, 52625664, 53608464, 52560144, 52429072, 50462992, 2228496, 52560144, 52441344, 35655936, 35655696, 52429072, 35655952, 33558800, 2101520, 35655952, 33632512, 33755392, 33689616, 50462992, 33558800, 33689872, 135440, 33689872, 2175232, 2298112, 2232336, 2228496, 2101520, 135440, 2232592, 2232592, 35729664, 35852544, 35786768, 52560144, 35655952, 33689872, 2232592, 35787024]
    let rank : Fin 8 → Fin 8 → Fin 7 → ℕ := fun a b v =>
      (table[a.val*8+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 6) (Fin 6) ℚ := !![1, 0, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0, 0;
      (-1/3), (-1/2), 1, 0, 0, 0;
      (-1/3), (-1/8), (-1/4), 1, 0, 0;
      0, (-3/8), (-1/4), (-1/10), 1, 0;
      0, 0, (-1/2), (-1/2), (-5/9), 1]
    let U : Matrix (Fin 6) (Fin 6) ℚ := !![3, -1, -1, -1, 0, 0;
      0, (8/3), (-4/3), (-1/3), -1, 0;
      0, 0, 2, (-1/2), (-1/2), -1;
      0, 0, 0, (5/2), (-1/4), (-5/4);
      0, 0, 0, 0, (99/40), (-11/8);
      0, 0, 0, 0, 0, (19/9)]
    have hLU : L*U = (fun i j : Fin 6 => if i=j then ∑ v : Fin 7, if J.Adj (Fin.castLE (by decide : 6 ≤ 7) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 6 ≤ 7) i) (Fin.castLE (by decide : 6 ≤ 7) j) then -1 else 0 : Matrix (Fin 6) (Fin 6) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test8 :
    ∃ (J : SimpleGraph (Fin 8)) (_ : DecidableRel J.Adj),
      (4 ≤ 8 ∧ ∀ S : Finset (Fin 8), S.card ≤ 2 → (J.induce ((S : Set (Fin 8))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 7 => if i=j then ∑ v : Fin 8, if J.Adj (Fin.castLE (by decide : 7 ≤ 8) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 7 ≤ 8) i) (Fin.castLE (by decide : 7 ≤ 8) j) then -1 else 0 : Matrix (Fin 7) (Fin 7) ℚ) = 336 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 8 => (a.val,b.val) ∈ ([(0,1), (0,2), (0,6), (1,3), (1,5), (2,4), (2,7), (3,4), (3,5), (4,7), (5,6), (6,7)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 9 → Fin 9 → Fin 8 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [840045312, 305209344, 840044544, 840172544, 839914496, 872551168, 806490880, 34738944, 840045312, 305209344, 555888896, 555954176, 555876608, 555757824, 553791744, 541208832, 19017984, 555888896, 840044544, 555954176, 555950096, 555941904, 555753488, 553852944, 1076043792, 19079184, 555950096, 840172544, 555876608, 555941904, 555876624, 555745552, 553779472, 539099408, 19005712, 555876624, 839914496, 555757824, 555753488, 555745552, 555753744, 553656592, 538976528, 18882832, 555753744, 872551168, 553791744, 553852944, 553779472, 553656592, 553787664, 537010448, 16916752, 553787664, 806490880, 541208832, 1076043792, 539099408, 538976528, 537010448, 539107600, 2236688, 539107600, 34738944, 19017984, 19079184, 19005712, 18882832, 16916752, 2236688, 19013904, 19013904, 840045312, 555888896, 555950096, 555876624, 555753744, 553787664, 539107600, 19013904, 555884816]
    let rank : Fin 9 → Fin 9 → Fin 8 → ℕ := fun a b v =>
      (table[a.val*9+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 7) (Fin 7) ℚ := !![1, 0, 0, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0, 0, 0;
      (-1/3), (-1/8), 1, 0, 0, 0, 0;
      0, (-3/8), (-1/21), 1, 0, 0, 0;
      0, 0, (-8/21), (-2/5), 1, 0, 0;
      0, (-3/8), (-1/21), (-29/55), (-3/11), 1, 0;
      (-1/3), (-1/8), (-1/7), (-3/55), (-1/11), (-14/19), 1]
    let U : Matrix (Fin 7) (Fin 7) ℚ := !![3, -1, -1, 0, 0, 0, -1;
      0, (8/3), (-1/3), -1, 0, -1, (-1/3);
      0, 0, (21/8), (-1/8), -1, (-1/8), (-3/8);
      0, 0, 0, (55/21), (-22/21), (-29/21), (-1/7);
      0, 0, 0, 0, (11/5), (-3/5), (-1/5);
      0, 0, 0, 0, 0, (19/11), (-14/11);
      0, 0, 0, 0, 0, 0, (336/209)]
    have hLU : L*U = (fun i j : Fin 7 => if i=j then ∑ v : Fin 8, if J.Adj (Fin.castLE (by decide : 7 ≤ 8) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 7 ≤ 8) i) (Fin.castLE (by decide : 7 ≤ 8) j) then -1 else 0 : Matrix (Fin 7) (Fin 7) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test9 :
    ∃ (J : SimpleGraph (Fin 9)) (_ : DecidableRel J.Adj),
      (4 ≤ 9 ∧ ∀ S : Finset (Fin 9), S.card ≤ 2 → (J.induce ((S : Set (Fin 9))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 8 => if i=j then ∑ v : Fin 9, if J.Adj (Fin.castLE (by decide : 8 ≤ 9) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 8 ≤ 9) i) (Fin.castLE (by decide : 8 ≤ 9) j) then -1 else 0 : Matrix (Fin 8) (Fin 8) ℚ) = 928 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 9 => (a.val,b.val) ∈ ([(0,1), (0,5), (0,6), (1,2), (1,8), (2,3), (2,8), (3,4), (3,8), (4,5), (4,7), (5,6), (6,7), (7,8)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 10 → Fin 10 → Fin 9 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [4886569216, 4885450752, 4886568960, 4886561024, 4886372608, 4882374912, 4836237568, 4383252736, 1162027264, 4886569216, 4885450752, 13439742976, 13439741952, 13439730688, 13439616000, 13438764032, 17986368512, 17197839360, 554841088, 13439742976, 4886568960, 13439741952, 9144774672, 9144762384, 9144643600, 9143791632, 9396432912, 8607903760, 554840080, 9144774672, 4886561024, 13439730688, 9144762384, 9144762896, 9144631824, 9143779856, 9396421136, 8607891984, 554828304, 9144762896, 4886372608, 13439616000, 9144643600, 9144631824, 9144644112, 9143595536, 9396302352, 8607773200, 554709520, 9144644112, 4882374912, 13438764032, 9143791632, 9143779856, 9143595536, 9143792144, 9395515920, 8606986768, 553857552, 9143792144, 4836237568, 17986368512, 9396432912, 9396421136, 9396302352, 9395515920, 9396433424, 8591127056, 806498832, 9396433424, 4383252736, 17197839360, 8607903760, 8607891984, 8607773200, 8606986768, 8591127056, 8607904272, 17969680, 8607904272, 1162027264, 554841088, 554840080, 554828304, 554709520, 553857552, 806498832, 17969680, 554840592, 554840592, 4886569216, 13439742976, 9144774672, 9144762896, 9144644112, 9143792144, 9396433424, 8607904272, 554840592, 9144775184]
    let rank : Fin 10 → Fin 10 → Fin 9 → ℕ := fun a b v =>
      (table[a.val*10+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 8) (Fin 8) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0, 0, 0, 0;
      0, (-3/8), 1, 0, 0, 0, 0, 0;
      0, 0, (-8/21), 1, 0, 0, 0, 0;
      0, 0, 0, (-21/55), 1, 0, 0, 0;
      (-1/3), (-1/8), (-1/21), (-1/55), (-7/18), 1, 0, 0;
      (-1/3), (-1/8), (-1/21), (-1/55), (-1/144), (-5/8), 1, 0;
      0, 0, 0, 0, (-55/144), (-7/40), (-5/7), 1]
    let U : Matrix (Fin 8) (Fin 8) ℚ := !![3, -1, 0, 0, 0, -1, -1, 0;
      0, (8/3), -1, 0, 0, (-1/3), (-1/3), 0;
      0, 0, (21/8), -1, 0, (-1/8), (-1/8), 0;
      0, 0, 0, (55/21), -1, (-1/21), (-1/21), 0;
      0, 0, 0, 0, (144/55), (-56/55), (-1/55), -1;
      0, 0, 0, 0, 0, (20/9), (-25/18), (-7/18);
      0, 0, 0, 0, 0, 0, (7/4), (-5/4);
      0, 0, 0, 0, 0, 0, 0, (58/35)]
    have hLU : L*U = (fun i j : Fin 8 => if i=j then ∑ v : Fin 9, if J.Adj (Fin.castLE (by decide : 8 ≤ 9) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 8 ≤ 9) i) (Fin.castLE (by decide : 8 ≤ 9) j) then -1 else 0 : Matrix (Fin 8) (Fin 8) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test10 :
    ∃ (J : SimpleGraph (Fin 10)) (_ : DecidableRel J.Adj),
      (4 ≤ 10 ∧ ∀ S : Finset (Fin 10), S.card ≤ 2 → (J.induce ((S : Set (Fin 10))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 9 => if i=j then ∑ v : Fin 10, if J.Adj (Fin.castLE (by decide : 9 ≤ 10) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 9 ≤ 10) i) (Fin.castLE (by decide : 9 ≤ 10) j) then -1 else 0 : Matrix (Fin 9) (Fin 9) ℚ) = 1445 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 10 => (a.val,b.val) ∈ ([(0,1), (0,5), (0,6), (1,2), (1,6), (2,3), (2,9), (3,4), (3,9), (4,5), (4,8), (5,8), (6,7), (7,8), (7,9)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 11 → Fin 11 → Fin 10 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [150881902848, 82194862080, 219601453056, 150881960192, 150881706240, 150877708544, 155428528384, 154639999232, 137997000960, 13442949376, 150881902848, 82194862080, 215303205888, 215303204864, 215303193600, 215303078912, 219597259776, 284274340864, 283485811712, 206713271296, 9144775680, 215303205888, 219601453056, 215303204864, 215303204880, 215303192592, 215303077904, 219597258768, 284274339856, 283485810704, 206713270288, 9144774672, 215303204880, 150881960192, 215303193600, 215303192592, 215303193104, 215303062032, 219597242896, 215554851344, 214766322192, 206713258512, 9144762896, 215303193104, 150881706240, 215303078912, 215303077904, 215303062032, 215303074320, 219596993040, 215554732560, 214766203408, 206713139728, 9144644112, 215303074320, 150877708544, 219597259776, 219597258768, 219597242896, 219596993040, 219597255184, 228707283472, 227650318864, 206712353296, 13438824976, 219597255184, 155428528384, 284274340864, 284274339856, 215554851344, 215554732560, 228707283472, 215554863632, 214749557264, 207233364496, 9396433424, 215554863632, 154639999232, 283485811712, 283485810704, 214766322192, 214766203408, 227650318864, 214749557264, 214766334480, 206176399888, 8607904272, 214766334480, 137997000960, 206713271296, 206713270288, 206713258512, 206713139728, 206712353296, 207233364496, 206176399888, 206713270800, 554840592, 206713270800, 13442949376, 9144775680, 9144774672, 9144762896, 9144644112, 13438824976, 9396433424, 8607904272, 554840592, 9144775184, 9144775184, 150881902848, 215303205888, 215303204880, 215303193104, 215303074320, 219597255184, 215554863632, 214766334480, 206713270800, 9144775184, 215303205392]
    let rank : Fin 11 → Fin 11 → Fin 10 → ℕ := fun a b v =>
      (table[a.val*11+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 9) (Fin 9) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0, 0, 0, 0, 0;
      0, (-3/8), 1, 0, 0, 0, 0, 0, 0;
      0, 0, (-8/21), 1, 0, 0, 0, 0, 0;
      0, 0, 0, (-21/55), 1, 0, 0, 0, 0;
      (-1/3), (-1/8), (-1/21), (-1/55), (-7/18), 1, 0, 0, 0;
      (-1/3), (-1/2), (-4/21), (-4/55), (-1/36), (-1/4), 1, 0, 0;
      0, 0, 0, 0, 0, 0, (-4/7), 1, 0;
      0, 0, 0, 0, (-55/144), (-5/8), (-3/14), (-1/2), 1]
    let U : Matrix (Fin 9) (Fin 9) ℚ := !![3, -1, 0, 0, 0, -1, -1, 0, 0;
      0, (8/3), -1, 0, 0, (-1/3), (-4/3), 0, 0;
      0, 0, (21/8), -1, 0, (-1/8), (-1/2), 0, 0;
      0, 0, 0, (55/21), -1, (-1/21), (-4/21), 0, 0;
      0, 0, 0, 0, (144/55), (-56/55), (-4/55), 0, -1;
      0, 0, 0, 0, 0, (20/9), (-5/9), 0, (-25/18);
      0, 0, 0, 0, 0, 0, (7/4), -1, (-3/8);
      0, 0, 0, 0, 0, 0, 0, (17/7), (-17/14);
      0, 0, 0, 0, 0, 0, 0, 0, (17/16)]
    have hLU : L*U = (fun i j : Fin 9 => if i=j then ∑ v : Fin 10, if J.Adj (Fin.castLE (by decide : 9 ≤ 10) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 9 ≤ 10) i) (Fin.castLE (by decide : 9 ≤ 10) j) then -1 else 0 : Matrix (Fin 9) (Fin 9) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test11 :
    ∃ (J : SimpleGraph (Fin 11)) (_ : DecidableRel J.Adj),
      (4 ≤ 11 ∧ ∀ S : Finset (Fin 11), S.card ≤ 2 → (J.induce ((S : Set (Fin 11))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 10 => if i=j then ∑ v : Fin 11, if J.Adj (Fin.castLE (by decide : 10 ≤ 11) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 10 ≤ 11) i) (Fin.castLE (by decide : 10 ≤ 11) j) then -1 else 0 : Matrix (Fin 10) (Fin 10) ℚ) = 3965 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 11 => (a.val,b.val) ∈ ([(0,1), (0,5), (0,6), (1,2), (1,6), (2,9), (2,10), (3,4), (3,9), (3,10), (4,5), (4,8), (5,8), (6,7), (7,8), (7,9), (9,10)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 12 → Fin 12 → Fin 11 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [2349905228032, 1181707608064, 4617647964160, 2349905215744, 2349904965888, 2349901033728, 2354452902144, 2357959340288, 2337021374720, 2212466274560, 150881972480, 2349905228032, 1181707608064, 4613349716992, 4613349715968, 4613349704704, 4613349590016, 4617643770880, 4682320852224, 4681532323072, 4604759782400, 4407191287040, 215303205888, 4613349716992, 4617647964160, 4613349715968, 4613349715984, 4613349703696, 4613349589008, 4617643769872, 4682320850960, 4681532321808, 4604759781392, 4407191285776, 215303204880, 4613349715984, 2349905215744, 4613349704704, 4613349703696, 3513838076432, 3513837945360, 3518132126224, 3514089734672, 3513301205520, 3505248141840, 3307679646224, 215303193104, 3513838076432, 2349904965888, 4613349590016, 4613349589008, 3513837945360, 3513837961744, 3518131880464, 3514089619984, 3513301090832, 3505248027152, 3307679531536, 215303078416, 3513837961744, 2349901033728, 4617643770880, 4617643769872, 3518132126224, 3518131880464, 3518132142608, 3527242236432, 3530480239120, 3505247306256, 3311973712400, 219597259280, 3518132142608, 2354452902144, 4682320852224, 4682320850960, 3514089734672, 3514089619984, 3527242236432, 3514089746960, 3513284440592, 3505768247824, 3307931316752, 215554863632, 3514089746960, 2357959340288, 4681532323072, 4681532321808, 3513301205520, 3513301090832, 3530480239120, 3513284440592, 3513301217808, 3504711283216, 3307142787600, 214766334480, 3513301217808, 2337021374720, 4604759782400, 4604759781392, 3505248141840, 3505248027152, 3505247306256, 3505768247824, 3504711283216, 3505248154128, 3299089723920, 206713270800, 3505248154128, 2212466274560, 4407191287040, 4407191285776, 3307679646224, 3307679531536, 3311973712400, 3307931316752, 3307142787600, 3299089723920, 3307679658512, 9144775184, 3307679658512, 150881972480, 215303205888, 215303204880, 215303193104, 215303078416, 219597259280, 215554863632, 214766334480, 206713270800, 9144775184, 215303205392, 215303205392, 2349905228032, 4613349716992, 4613349715984, 3513838076432, 3513837961744, 3518132142608, 3514089746960, 3513301217808, 3505248154128, 3307679658512, 215303205392, 3513838088720]
    let rank : Fin 12 → Fin 12 → Fin 11 → ℕ := fun a b v =>
      (table[a.val*12+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 10) (Fin 10) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0, 0, 0, 0, 0, 0;
      0, (-3/8), 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, (-1/3), 1, 0, 0, 0, 0, 0;
      (-1/3), (-1/8), (-1/21), 0, (-3/8), 1, 0, 0, 0, 0;
      (-1/3), (-1/2), (-4/21), 0, 0, (-88/377), 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, (-377/672), 1, 0, 0;
      0, 0, 0, 0, (-3/8), (-231/377), (-121/672), (-793/1639), 1, 0;
      0, 0, (-8/21), (-1/3), (-1/8), (-1/13), (-29/224), (-69/149), (-22/31), 1]
    let U : Matrix (Fin 10) (Fin 10) ℚ := !![3, -1, 0, 0, 0, -1, -1, 0, 0, 0;
      0, (8/3), -1, 0, 0, (-1/3), (-4/3), 0, 0, 0;
      0, 0, (21/8), 0, 0, (-1/8), (-1/2), 0, 0, -1;
      0, 0, 0, 3, -1, 0, 0, 0, 0, -1;
      0, 0, 0, 0, (8/3), -1, 0, 0, -1, (-1/3);
      0, 0, 0, 0, 0, (377/168), (-11/21), 0, (-11/8), (-29/168);
      0, 0, 0, 0, 0, 0, (672/377), -1, (-121/377), (-3/13);
      0, 0, 0, 0, 0, 0, 0, (1639/672), (-793/672), (-253/224);
      0, 0, 0, 0, 0, 0, 0, 0, (1891/1639), (-122/149);
      0, 0, 0, 0, 0, 0, 0, 0, 0, (65/31)]
    have hLU : L*U = (fun i j : Fin 10 => if i=j then ∑ v : Fin 11, if J.Adj (Fin.castLE (by decide : 10 ≤ 11) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 10 ≤ 11) i) (Fin.castLE (by decide : 10 ≤ 11) j) then -1 else 0 : Matrix (Fin 10) (Fin 10) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem test12 :
    ∃ (J : SimpleGraph (Fin 12)) (_ : DecidableRel J.Adj),
      (4 ≤ 12 ∧ ∀ S : Finset (Fin 12), S.card ≤ 2 → (J.induce ((S : Set (Fin 12))ᶜ)).Connected) ∧
      Matrix.det (fun i j : Fin 11 => if i=j then ∑ v : Fin 12, if J.Adj (Fin.castLE (by decide : 11 ≤ 12) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 11 ≤ 12) i) (Fin.castLE (by decide : 11 ≤ 12) j) then -1 else 0 : Matrix (Fin 11) (Fin 11) ℚ) = 6000 := by
  let J := SimpleGraph.fromRel (fun a b : Fin 12 => (a.val,b.val) ∈ ([(0,1), (0,5), (0,6), (1,2), (1,6), (2,3), (2,9), (3,4), (3,9), (4,5), (4,8), (5,8), (6,7), (7,10), (7,11), (8,10), (9,11), (10,11)] : List (ℕ × ℕ)))
  let : DecidableRel J.Adj := inferInstance
  refine ⟨J,inferInstance,?_,?_⟩
  · let root : Fin 13 → Fin 13 → Fin 12 := fun a b =>
      if a.val≠0 ∧ b.val≠0 then 0 else if a.val≠1 ∧ b.val≠1 then 1 else 2
    let table : List ℕ := [56230269886720, 38565387046912, 56367710031872, 56230271058176, 56230270738688, 56230265692416, 57330301608192, 57329244643584, 56213090017536, 56092830933248, 52931735003392, 3453711753472, 56230269886720, 38565387046912, 56359115699200, 56359115698176, 56359115687168, 56359115576576, 56367704790272, 73951821837312, 73950764872704, 56350525764608, 56084237792256, 53060580815872, 3582557565952, 56359115699200, 56367710031872, 56359115698176, 56359115698192, 56359115685904, 56359115575312, 56367704789008, 73951821836304, 73950764871696, 56350525763600, 56084237791248, 53060580814864, 3582557564944, 56359115698192, 56230271058176, 56359115687168, 56359115685904, 56290396209680, 56290396078608, 56298985292304, 73883102347792, 73882045383184, 56281806275088, 56084237779472, 52991861326352, 3513838076432, 56290396209680, 56230270738688, 56359115576576, 56359115575312, 56290396078608, 56290396090896, 56298984976912, 73883102229008, 73882045264400, 56281806156304, 56084237660688, 52991861207568, 3513837957648, 56290396090896, 56230265692416, 56367704790272, 56367704789008, 56298985292304, 56298984976912, 56298985239056, 76095278035472, 76093952635408, 56281805369872, 56092826808848, 53004745323024, 3522427105808, 56298985239056, 57330301608192, 73951821837312, 73951821836304, 73883102347792, 73883102229008, 76095278035472, 73883102360080, 73882028618256, 76073804116496, 73676943929872, 70584835912208, 3514358182416, 73883102360080, 57329244643584, 73950764872704, 73950764871696, 73882045383184, 73882045264400, 76093952635408, 73882028618256, 73882045395472, 76072478716432, 73675886965264, 70583510512144, 3513301217808, 73882045395472, 56213090017536, 56350525764608, 56350525763600, 56281806275088, 56281806156304, 56281805369872, 76073804116496, 76072478716432, 56281806287376, 56075647857168, 52983271404048, 3505248154128, 56281806287376, 56092830933248, 56084237792256, 56084237791248, 56084237779472, 56084237660688, 56092826808848, 73676943929872, 73675886965264, 56075647857168, 56084237791760, 52785702908432, 3307679658512, 56084237791760, 52931735003392, 53060580815872, 53060580814864, 52991861326352, 52991861207568, 53004745323024, 70584835912208, 70583510512144, 52983271404048, 52785702908432, 52991861338640, 215303205392, 52991861338640, 3453711753472, 3582557565952, 3582557564944, 3513838076432, 3513837957648, 3522427105808, 3514358182416, 3513301217808, 3505248154128, 3307679658512, 215303205392, 3513838088720, 3513838088720, 56230269886720, 56359115699200, 56359115698192, 56290396209680, 56290396090896, 56298985239056, 73883102360080, 73882045395472, 56281806287376, 56084237791760, 52991861338640, 3513838088720, 56290396221968]
    let rank : Fin 13 → Fin 13 → Fin 12 → ℕ := fun a b v =>
      (table[a.val*13+b.val]! / 16^v.val) % 16
    apply three_conn_rank J (by decide) root rank
    · decide
    · intro a
      fin_cases a <;> decide
  · let L : Matrix (Fin 11) (Fin 11) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      (-1/3), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, (-3/8), 1, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, (-8/21), 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, (-21/55), 1, 0, 0, 0, 0, 0, 0;
      (-1/3), (-1/8), (-1/21), (-1/55), (-7/18), 1, 0, 0, 0, 0, 0;
      (-1/3), (-1/2), (-4/21), (-4/55), (-1/36), (-1/4), 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, (-4/7), 1, 0, 0, 0;
      0, 0, 0, 0, (-55/144), (-5/8), (-3/14), (-3/34), 1, 0, 0;
      0, 0, (-8/21), (-29/55), (-29/144), (-1/8), (-3/14), (-3/34), (-129/449), 1, 0;
      0, 0, 0, 0, 0, 0, 0, (-7/17), (-296/449), (-9/34), 1]
    let U : Matrix (Fin 11) (Fin 11) ℚ := !![3, -1, 0, 0, 0, -1, -1, 0, 0, 0, 0;
      0, (8/3), -1, 0, 0, (-1/3), (-4/3), 0, 0, 0, 0;
      0, 0, (21/8), -1, 0, (-1/8), (-1/2), 0, 0, -1, 0;
      0, 0, 0, (55/21), -1, (-1/21), (-4/21), 0, 0, (-29/21), 0;
      0, 0, 0, 0, (144/55), (-56/55), (-4/55), 0, -1, (-29/55), 0;
      0, 0, 0, 0, 0, (20/9), (-5/9), 0, (-25/18), (-5/18), 0;
      0, 0, 0, 0, 0, 0, (7/4), -1, (-3/8), (-3/8), 0;
      0, 0, 0, 0, 0, 0, 0, (17/7), (-3/14), (-3/14), -1;
      0, 0, 0, 0, 0, 0, 0, 0, (449/272), (-129/272), (-37/34);
      0, 0, 0, 0, 0, 0, 0, 0, 0, (680/449), (-180/449);
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (30/17)]
    have hLU : L*U = (fun i j : Fin 11 => if i=j then ∑ v : Fin 12, if J.Adj (Fin.castLE (by decide : 11 ≤ 12) i) v then (1:ℚ) else 0 else if J.Adj (Fin.castLE (by decide : 11 ≤ 12) i) (Fin.castLE (by decide : 11 ≤ 12) j) then -1 else 0 : Matrix (Fin 11) (Fin 11) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [L,U, Matrix.mul_apply, Fin.sum_univ_succ, J, SimpleGraph.fromRel_adj, Fin.castLE, Fin.mk.injEq] <;> decide
    have hL : L.IsLowerTriangular := by decide
    have hU : U.IsUpperTriangular := by decide
    rw [←hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L,U, Fin.prod_univ_succ]

theorem prism_min_size {n : ℕ} (G : SimpleGraph (Fin n))
    (h : HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)))) :
    6 ≤ n := by
  classical
  obtain ⟨f,hf,hd,_⟩ := h
  choose a ha using (fun w => (hf w).1)
  have hinj : Function.Injective a := by
    intro u v huv
    by_contra hne
    have huv' : a u ∈ f v := by rw [huv]; exact ha v
    exact Set.disjoint_left.mp (hd u v hne) (ha u) huv'
  simpa using Fintype.card_le_of_injective a hinj

theorem competitor (n : ℕ) (hn : 6 ≤ n) (hN : n ≤ 12) :
    ∃ (J : SimpleGraph (Fin n)) (_ : DecidableRel J.Adj), IsThreeConnected J ∧
      Matrix.det (fun i j : Fin (n-1) =>
        if i=j then ∑ v : Fin n, if J.Adj (Fin.castLE (Nat.sub_le n 1) i) v then (1:ℚ) else 0
        else if J.Adj (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j)
          then -1 else 0 : Matrix (Fin (n-1)) (Fin (n-1)) ℚ) =
        ([0,0,0,0,16,45,75,209,336,928,1445,3965,6000] : List ℚ)[n]! := by
  interval_cases n
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12

/-- The classical matrix-tree theorem, restricted to orders 6 through 12.
The diagonal entries are degrees, off-diagonal entries minus adjacency,
and we remove the last vertex's row and column. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    6 ≤ n → n ≤ 12 →
    (spanTreeCount G : ℚ) = Matrix.det (fun i j : Fin (n-1) =>
      if i=j then ∑ v : Fin n, if G.Adj (Fin.castLE (Nat.sub_le n 1) i) v then (1:ℚ) else 0
      else if G.Adj (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j)
        then -1 else 0 : Matrix (Fin (n-1)) (Fin (n-1)) ℚ)

/-- The finite strict lower-bound certificate for the nonplanar prism-containing
edge-minimal catalogue. It suffices to compare rational determinants to the explicit
competitor bounds, without counting spanning trees or finding competitors. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    6 ≤ n → n ≤ 12 → IsThreeConnected G →
    (∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) →
    ¬ IsPlanar G →
    HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))) →
    ([0,0,0,0,16,45,75,209,336,928,1445,3965,6000] : List ℚ)[n]! <
      Matrix.det (fun i j : Fin (n-1) =>
        if i=j then ∑ v : Fin n, if G.Adj (Fin.castLE (Nat.sub_le n 1) i) v then (1:ℚ) else 0
        else if G.Adj (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j)
          then -1 else 0 : Matrix (Fin (n-1)) (Fin (n-1)) ℚ)

theorem main : H1 → H2 → OMA.R_mo_42187_R1.H2 := by
  classical
  intro h1 h2 n G hN hg hmin hnp hp
  have hn := prism_min_size G hp
  obtain ⟨J,dJ,hJ,hdetJ⟩ := competitor n hn hN
  have hG := h2 n G hn hN hg hmin hnp hp
  have hTe := h1 n G hn hN
  have hJe := @h1 n J dJ hn hN
  rw [←hTe,←hdetJ,←hJe] at hG
  refine ⟨J,hJ,?_⟩
  exact_mod_cast hG

end OMA.R_mo_42187_R1_H2_R1
