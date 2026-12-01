import OMAStatements.S_mo_503425
import Mathlib
open OMA.S_mo_503425
private abbrev full (A : Type) [MetricSpace A] : Pair := ⟨A, inferInstance, Set.univ⟩
private def constMap (P Q : Pair) (x : Q.E) (hx : x ∈ Q.X) : Map P Q :=
  ⟨fun _ => x, (LipschitzWith.const x).weaken (by norm_num), fun _ _ => hx⟩
private theorem map_eq {P Q : Pair} {u v : Map P Q} (h : u.f = v.f) : u = v := by
  cases u; cases v; congr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503425.main) := by
  rintro ⟨e, he, ⟨L⟩⟩
  let d := e/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hd' : d < e := by dsimp [d]; linarith
  let D := full (Set.Icc (0:ℝ) d)
  let R := full ℝ
  let a : Set.Icc (0:ℝ) d := ⟨0, le_rfl, hd.le⟩
  let b : Set.Icc (0:ℝ) d := ⟨d, hd.le, le_rfl⟩
  let B : Balls e D := ⟨Metric.ball a e, a, Set.mem_univ _, rfl⟩
  let p (x : ℝ) : Map D R := constMap D R x (Set.mem_univ _)
  have uniq (U V : Balls e D) : U = V := by
    have all (W : Balls e D) : W.val = Set.univ := by
      obtain ⟨c, _, hc⟩ := W.property
      rw [hc, Set.eq_univ_iff_forall]
      intro y
      change |(y : Set.Icc (0:ℝ) d).val - (c : Set.Icc (0:ℝ) d).val| < e
      have hy := y.property
      have hh := c.property
      exact abs_lt.mpr ⟨by linarith [hy.1, hh.2], by linarith [hy.2, hh.1]⟩
    exact Subtype.ext ((all U).trans (all V).symm)
  have step (x : ℝ) : L.act (p x) B = L.act (p (x+d)) B := by
    let g : Map D R := ⟨fun y => x + (y : Set.Icc (0:ℝ) d).val, by
                            apply LipschitzWith.of_dist_le_mul
                            intro y z
                            change dist (x + (y : Set.Icc (0:ℝ) d).val) (x + (z : Set.Icc (0:ℝ) d).val) ≤ (1:ℝ) * dist y.val z.val
                            simp, fun _ _ => Set.mem_univ _⟩
    let i : Map D D := constMap D D a (Set.mem_univ _)
    let j : Map D D := constMap D D b (Set.mem_univ _)
    have hi : g.comp i = p x := by
      apply map_eq
      funext z
      exact add_zero x
    have hj : g.comp j = p (x+d) := rfl
    rw [← hi, ← hj, L.comp, L.comp, uniq (L.act i B) (L.act j B)]
  have eq : L.act (p 0) B = L.act (p (2*e)) B := by
    calc
      _ = _ := step 0
      _ = _ := step (0+d)
      _ = _ := step (0+d+d)
      _ = _ := step (0+d+d+d)
      _ = _ := by congr 2; dsimp [d]; ring
  have mem (x : ℝ) : x ∈ (L.act (p x) B).val := by
    exact L.incl (p x) B (x := a) (Metric.mem_ball_self he)
  have h := mem 0
  rw [eq] at h
  have k := mem (2*e)
  obtain ⟨c, _, hc⟩ := (L.act (p (2*e)) B).property
  rw [hc] at h k
  let t : ℝ := c
  change |(0:ℝ) - t| < e at h
  change |2*e - t| < e at k
  linarith [(abs_lt.mp h).1, (abs_lt.mp k).2]
