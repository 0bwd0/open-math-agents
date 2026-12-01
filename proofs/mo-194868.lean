import OMAStatements.S_mo_194868
import Mathlib

open OMA.S_mo_194868

private theorem dictator {n : ℕ} (hn : 1 ≤ n) (c r : ℝ) (hc : 1 ≤ c) (hr : 2 < r) :
    ∃ G : (Fin n → Bool) → (Fin n → Bool) → Bool, goodGame c r G := by
  let k : Fin n := ⟨0, by omega⟩
  let G : (Fin n → Bool) → (Fin n → Bool) → Bool := fun u _ => u k
  have hnr : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hcp : 0 < c := by linarith
  have hlo : 1 ≤ (n : ℝ) ^ (1 / (r*c)) := Real.one_le_rpow hnr (by positivity)
  have hhi : (n : ℝ) ^ (1/c) ≤ n :=
    Real.rpow_le_self_of_one_le hnr ((div_le_iff₀ hcp).mpr (by simpa using hc))
  have count (u v : Fin n → Bool) (b : Bool) (hb : u k ≠ b) : neighbours G u v b = 1 := by
    have ha (i : Fin n) : G (flipBit u i) v = b ↔ i = k := by
      by_cases h : i = k
      · simp [G, flipBit, h]
        cases e : u k <;> cases b <;> simp_all
      · simp [G, flipBit, h, hb]
    simp [neighbours, ha, G, hb, Finset.filter_eq']
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u v h
    rw [count u v false (by change u k = true at h; simp [h])]
    simpa using hlo
  · intro u v h
    rw [count u v true (by change u k = false at h; simp [h])]
    simpa using hlo
  · let z : Fin n → Bool := fun _ => false
    let o : Fin n → Bool := fun _ => true
    have hneq : G z z ≠ G o o := by simp [G, z, o]
    refine ⟨z, z, o, o, hneq, ?_, ?_⟩ <;> simpa [hdist, z, o] using hhi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194868.main) := by
  intro h
  exact h 1 3 (by norm_num) (by norm_num) 8 (by norm_num)
    (dictator (n := 8) (by norm_num) 1 3 (by norm_num) (by norm_num))
