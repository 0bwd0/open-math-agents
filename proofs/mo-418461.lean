import OMAStatements.S_mo_418461

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418461.main) := by
  intro h
  let X : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; 0,0,1,0; 0,0,0,0; 0,0,0,0]
  let Y : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; -1,0,0,0; 0,1,0,1; -3,0,0,0]
  let u : Fin 4 → ℂ := ![0,1,0,1]
  let v : Fin 4 → ℂ := ![0,3,0,1]
  have hc : X * Y - Y * X + 1 = vecMulVec u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, Y, u, v, mul_apply, Fin.sum_univ_succ, vecMulVec_apply]
  have hX : X ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, pow_succ, mul_apply, Fin.sum_univ_succ]
  have hu : u ≠ 0 := by
    intro h'
    have he := congrFun h' (1 : Fin 4)
    norm_num [u] at he
  have hv : v ≠ 0 := by
    intro h'
    have he := congrFun h' (1 : Fin 4)
    norm_num [v] at he
  have hr : (vecMulVec u v).rank = 1 := by
    apply le_antisymm (rank_vecMulVec_le u v)
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have hzmap : (vecMulVec u v).mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    apply vecMulVec_ne_zero hu hv
    ext i j
    have he := LinearMap.congr_fun hzmap (Pi.single j (1 : ℂ))
    have hei := congrFun he i
    simpa [mulVecLin_apply, mulVec_single] using hei
  have hcomm : (X * Y - Y * X + 1).rank = 1 := by rw [hc, hr]
  have hn := h 4 X Y ⟨3, hX⟩ hcomm
  exact hn hX
