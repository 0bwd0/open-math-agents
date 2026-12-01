import OMAStatements.S_mo_378391
import Mathlib
open OMA.S_mo_378391
namespace Four
abbrev P := Fin 2 → ℚ
def p : Fin 4 → P := ![![0,0], ![1,0], ![2,3], ![4,7]]
def s (x y : P) := (x 0-y 0)^2+(x 1-y 1)^2
def mirror (x u v : P) : P := fun i => u i + 2 * ((x 0-u 0)*(v 0-u 0)+(x 1-u 1)*(v 1-u 1)) / s u v * (v i-u i) - (x i-u i)
def q (a c d i : Fin 4) : P := if i=a then mirror (p i) (p c) (p d) else p i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ∀ a b : Fin 4, a < b → ∃ c d : Fin 4, (∀ i j : Fin 4, q a c d i 0 = q a c d j 0 → q a c d i 1 = q a c d j 1 → i=j) ∧ s (p a) (p b) ≠ s (q a c d a) (q a c d b) ∧ ∀ i j : Fin 4, i < j → (i,j) ≠ (a,b) → s (p i) (p j) = s (q a c d i) (q a c d j) := by decide +kernel
def up (x : P) : Pt 2 := fun i => x i
theorem cast_sq (x y : P) : sq (up x) (up y) = (s x y : ℝ) := by simp [OMA.S_mo_378391.sq,up,s,Fin.sum_univ_two]
theorem coord {x y : P} (h : up x = up y) (i : Fin 2) : x i = y i := by
 have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
 exact_mod_cast hi
end Four
open Four
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
 intro H
 have hp : Function.Injective (fun i => up (p i)) := by
  intro i j h
  have hh : ∀ i j : Fin 4, p i 0 = p j 0 → i=j := by decide
  exact hh i j (coord h 0)
 obtain ⟨E, hlt, hc, hd⟩ := (H 2 4 (by decide) (by decide) _ hp).1
 let U := Finset.univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2
 have hu : U.card = 6 := by decide
 have hm : ¬ U ⊆ E := by intro h; have := Finset.card_le_card h; omega
 obtain ⟨⟨a,b⟩, hu', he⟩ := Finset.not_subset.mp hm
 obtain ⟨c,d,hi,hn,hs⟩ := facts a b (Finset.mem_filter.mp hu').2
 have hi' : Function.Injective (fun i => up (q a c d i)) := fun {i j} h => hi i j (coord h 0) (coord h 1)
 have heq := hd _ hi' (by
  intro ⟨i,j⟩ hij
  change sq (up _) (up _) = sq (up _) (up _)
  rw [cast_sq,cast_sq,hs i j (hlt _ hij) (fun h => he (h ▸ hij))]) a b
 change sq (up _) (up _) = sq (up _) (up _) at heq
 rw [cast_sq,cast_sq] at heq
 exact hn (by exact_mod_cast heq)
