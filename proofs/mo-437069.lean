import OMAStatements.S_mo_437069
import Mathlib
namespace ReachBound
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def branch (x a : V) : ℕ → Finset V
| 0 => {x}
| r+1 => insert x (((G.neighborFinset x).erase a).biUnion (fun z => branch z x r))
private theorem size (l : ℕ) (hr : G.IsRegularOfDegree (l+1)) (r : ℕ) (x a : V) (ha : G.Adj x a) : (branch G x a r).card ≤ ∑ i ∈ Finset.range (r+1), l^i := by
 induction r generalizing x a with
 | zero => simp [branch]
 | succ r ih =>
  have hm := (G.mem_neighborFinset x a).2 ha
  have he : ((G.neighborFinset x).erase a).card = l := by rw [Finset.card_erase_of_mem hm,G.card_neighborFinset_eq_degree,hr x]; omega
  calc
   _ ≤ (((G.neighborFinset x).erase a).biUnion (fun z => branch G z x r)).card + 1 := Finset.card_insert_le _ _
   _ ≤ (∑ z ∈ (G.neighborFinset x).erase a, (branch G z x r).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
   _ ≤ (∑ _z ∈ (G.neighborFinset x).erase a, ∑ i ∈ Finset.range (r+1), l^i) + 1 := by gcongr with z hz; exact ih z x ((G.mem_neighborFinset x z).1 (Finset.mem_of_mem_erase hz)).symm
   _ = _ := by rw [Finset.sum_range_succ' (fun i => l^i) (r+1)]; simp [he, pow_succ', ← Finset.mul_sum]
private theorem step (hc : G.Connected) {x y : V} (h : x ≠ y) : ∃ z, G.Adj x z ∧ G.dist z y + 1 ≤ G.dist x y := by
 obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist x y
 cases q with
 | nil => contradiction
 | cons e q => exact ⟨_,e, by rw [← hq]; exact Nat.add_le_add_right (G.dist_le q) 1⟩
private theorem cover (hc : G.Connected) (r : ℕ) (x a y : V) (h : G.dist x y ≤ r) (k : G.dist x y ≤ G.dist a y) : y ∈ branch G x a r := by
 by_cases e : x = y
 · subst y; cases r <;> simp [branch]
 obtain ⟨z,hz,hd⟩ := step G hc e
 cases r with
 | zero => omega
 | succ r =>
  have ne : z ≠ a := by intro he; subst z; omega
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨z,Finset.mem_erase.2 ⟨ne,(G.mem_neighborFinset x z).2 hz⟩,cover hc r z x y (by omega) (by omega)⟩)
end ReachBound
open ReachBound
theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
 intro V _ _ G _ hc l hl hr v
 have bound (r : ℕ) : (Finset.univ.filter (fun w => G.dist v w ≤ r)).card ≤ 1+(l+1)*∑ i ∈ Finset.range r,l^i := by
  cases r with
  | zero =>
   have hs : (Finset.univ.filter (fun w => G.dist v w ≤ 0)) ⊆ {v} := by
    intro y hy; by_contra hn; have ne : v ≠ y := by intro h; subst y; simp at hn
    obtain ⟨z,_,hz⟩ := step G hc ne
    have := (Finset.mem_filter.1 hy).2; omega
   simpa using Finset.card_le_card hs
  | succ r =>
   let t := (G.neighborFinset v).biUnion (fun z => branch G z v r)
   have hs : (Finset.univ.filter (fun w => G.dist v w ≤ r+1)) ⊆ insert v t := by
    intro y hy; by_cases h : v = y
    · subst y; simp
    obtain ⟨z,hz,hd⟩ := step G hc h
    have hh := (Finset.mem_filter.1 hy).2
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨z,(G.mem_neighborFinset v z).2 hz,cover G hc r z v y (by omega) (by omega)⟩)
   have ht : t.card ≤ (l+1)*∑ i ∈ Finset.range (r+1),l^i := calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ G.neighborFinset v, ∑ i ∈ Finset.range (r+1),l^i := by gcongr with z hz; exact size G l hr r z v ((G.mem_neighborFinset v z).1 hz).symm
    _ = _ := by simp [G.card_neighborFinset_eq_degree,hr v]
   have := (Finset.card_le_card hs).trans (Finset.card_insert_le v t); omega
 constructor
 · intro r; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast bound r
 · intro M p hm hp hn
   let r := Nat.log l M
   have geom (n : ℕ) : (l-1)*(∑ i ∈ Finset.range n,l^i)+1=l^n := by
    induction n with
    | zero => simp
    | succ n ih =>
     rw [Finset.sum_range_succ,pow_succ]
     have h1 : l-1+1=l := by omega
     nlinarith [congrArg (fun a : ℕ => a*l^n) h1]
   have hpow : l^r ≤ M := Nat.pow_log_le_self _ hm.ne_zero
   have hnum := Nat.mul_le_mul_left (l-1) (bound r)
   have hh : (l-1)*(Finset.univ.filter (fun w => G.dist v w ≤ r)).card ≤ (l+1)*M := by nlinarith [congrArg (fun a => (l+1)*a) (geom r), Nat.mul_le_mul_left (l+1) hpow, Nat.sub_le l 1]
   have hM : (0:ℝ)<M := by exact_mod_cast hm.pos
   have hP : (0:ℝ)<p := by exact_mod_cast hp.pos
   have hL : (0:ℝ)<(l-1:ℕ) := by exact_mod_cast (show 0<l-1 by omega)
   rw [hn]; push_cast; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
   have hh' : ((l-1:ℕ):ℝ)*((Finset.univ.filter (fun w => G.dist v w ≤ r)).card:ℝ) ≤ ((l+1:ℕ):ℝ)*M := by exact_mod_cast hh
   push_cast at hh'; dsimp [r] at hh'; nlinarith [mul_le_mul_of_nonneg_right hh' (show 0 ≤ (M:ℝ)*p by positivity)]
