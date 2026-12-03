import OMAStatements.S_mo_331957

open OMA.S_mo_331957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331957.main) := by
  intro h
  let x : ℝ × ℝ := (3 / 5, 0)
  let y : ℝ × ℝ := (2 / 3, 1 / 3)
  have hspec := h x y 1 5 (by norm_num [x, dot]) (by norm_num [y, dot])
    (by norm_num [x, y, cross]) (by norm_num) (by norm_num)
  have hsx : Real.sqrt (1 - dot x x) = 4 / 5 := by
    rw [show 1 - dot x x = (4 / 5 : ℝ) ^ 2 by norm_num [x, dot], Real.sqrt_sq (by norm_num)]
  have hsy : Real.sqrt (1 - dot y y) = 2 / 3 := by
    rw [show 1 - dot y y = (2 / 3 : ℝ) ^ 2 by norm_num [y, dot], Real.sqrt_sq (by norm_num)]
  have hmx : OMA.S_mo_331957.midpoint x 1 5 = (3 / 25, 0) := by
    simp only [OMA.S_mo_331957.midpoint, hsx]
    ext <;> norm_num [x]
  have hmy : OMA.S_mo_331957.midpoint y 1 5 = (2 / 13, 1 / 13) := by
    simp only [OMA.S_mo_331957.midpoint, hsy]
    ext <;> norm_num [y]
  rw [hmx, hmy] at hspec
  rcases hspec with h1 | h2
  · norm_num [sinSq, dot, sub, cross, x, y] at h1
  · norm_num [sinSq, dot, sub, cross, x, y] at h2
