import OMAReductions.R_oeis_a075248_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a075248_R1_H2_R1.H1 := by
  intro n d u v hn hd hfive hu hv huv
  let x := (n + d) / 5
  have hx : 5 * x = n + d := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hfive
  have hxpos : 0 < x := by omega
  obtain ⟨U, hU⟩ := hu
  obtain ⟨V, hV⟩ := hv
  change n * x = u * U at hU
  change n * x = v * V at hV
  have huU : 0 < u * U := hU ▸ Nat.mul_pos hn hxpos
  have hvV : 0 < v * V := hV ▸ Nat.mul_pos hn hxpos
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun h => by simp [h] at huU)
  have hU0 : 0 < U := Nat.pos_of_ne_zero (fun h => by simp [h] at huU)
  have hV0 : 0 < V := Nat.pos_of_ne_zero (fun h => by simp [h] at hvV)
  obtain ⟨t, ht⟩ := huv
  have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at ht; omega)
  have hcombine : d * t * U * V = (n * x) * V + (n * x) * U := calc
    _ = (u + v) * U * V := by rw [← ht]
    _ = (u * U) * V + (v * V) * U := by ring
    _ = _ := by rw [← hU, ← hV]
  have hbalance : d * (U * t) * (V * t) = n * x * (U * t + V * t) := calc
    _ = (d * t * U * V) * t := by ring
    _ = ((n * x) * V + (n * x) * U) * t := by rw [hcombine]
    _ = _ := by ring
  refine ⟨x, U * t, V * t, hxpos, Nat.mul_pos hU0 ht0, Nat.mul_pos hV0 ht0, ?_⟩
  calc
    5 * x * (U * t) * (V * t) =
        n * (U * t) * (V * t) + d * (U * t) * (V * t) := by rw [hx]; ring
    _ = n * (x * (U * t) + (U * t) * (V * t) + (V * t) * x) := by rw [hbalance]; ring
