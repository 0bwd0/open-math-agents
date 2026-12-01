import OMAStatements.S_mo_334579
import Mathlib
open OMA.S_mo_334579 Set
private lemma mix_bound {x y : V} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hs : s ∈ Icc 0 1) : ‖mix x y s‖ ≤ r := by
  unfold mix
  calc
    _ ≤ _ := norm_add_le _ _
    _ = (1-s)*‖x‖ + s*‖y‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
    _ ≤ (1-s)*r + s*r := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2)) (mul_le_mul_of_nonneg_left hy hs.1)
    _ = _ := by ring
private lemma mix_error {x y x' y' : V} {s t r e d : ℝ} (hs : s ∈ Icc 0 1) (h : |s-t| ≤ d) (hx : ‖x'‖ ≤ r) (hy : ‖y'‖ ≤ r) (he : ‖x-x'‖ ≤ e) (hf : ‖y-y'‖ ≤ e) : ‖mix x y s - mix x' y' t‖ ≤ e + d*(2*r) := by
  have H : mix x y s - mix x' y' t = mix (x-x') (y-y') s + (s-t) • (y'-x') := by unfold mix; module
  rw [H]
  refine (norm_add_le _ _).trans (add_le_add (mix_bound he hf hs) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul h ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) ((abs_nonneg _).trans h)
private lemma grid {s : ℝ} (hs : s ∈ Icc 0 1) {n : ℕ} (hn : 0 < n) : ∃ i : Fin (n+1), (i.val:ℝ)/n ≤ s ∧ |s-(i.val:ℝ)/n| ≤ 1/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have H : s*n ≤ (n:ℝ) := by nlinarith [hs.2]
  have hfloor := Nat.floor_le_floor H
  rw [Nat.floor_natCast] at hfloor
  refine ⟨⟨⌊s*n⌋₊, by omega⟩, ?_⟩
  have hle := Nat.floor_le (mul_nonneg hs.1 hn'.le)
  have hu := Nat.lt_floor_add_one (s*(n:ℝ))
  dsimp
  have hq := (div_le_iff₀ hn').2 hle
  refine ⟨hq, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hq)]
  field_simp
  linarith
private lemma coord {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) : (i.val:ℝ)/n ∈ Icc 0 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨by positivity, (div_le_iff₀ hn').2 (by rw [one_mul]; exact_mod_cast (Nat.le_of_lt_succ i.isLt))⟩
private lemma hit (a b : Fin 3 → V) {T : ℝ} (ht : T ∈ Icc 0 1) {p : Cube} (hp : p ∈ box T) (hval : ‖point a b p‖ = 1) {n : ℕ} (hn : 0 < n) : detected a b T n := by
  have ht' : p.1 ∈ Icc 0 1 := ⟨hp.1.1,hp.1.2.trans ht.2⟩
  obtain ⟨i,hi,hi'⟩ := grid ht' hn
  obtain ⟨j,hj,hj'⟩ := grid hp.2.1 hn
  obtain ⟨k,hk,hk'⟩ := grid hp.2.2 hn
  refine ⟨i,j,k,hi.trans hp.1.2, ?_⟩
  let R := bound a b
  have hb (l : Fin 3) : ‖a l‖ ≤ R ∧ ‖b l‖ ≤ R := by
    have h := Finset.single_le_sum (f := fun i => ‖a i‖ + ‖b i‖) (fun m _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ l)
    dsimp [R,bound]; constructor <;> linarith [norm_nonneg (a l),norm_nonneg (b l)]
  let v := fun (l : Fin 3) (t : ℝ) => mix (a l) (b l) t
  let t := (i.val:ℝ)/n
  have hv (l) : ‖v l t‖ ≤ R := mix_bound (hb l).1 (hb l).2 (coord hn i)
  have he (l) : ‖v l p.1 - v l t‖ ≤ 0 + (1/n)*(2*R) := mix_error ht' hi' (hb l).1 (hb l).2 (by simp) (by simp)
  have hedge := mix_error hp.2.2 hk' (hv 1) (hv 2) (he 1) (he 2)
  have he' : ‖v 0 p.1 - v 0 t‖ ≤ 0 + (1/(n:ℝ))*(2*R) + (1/n)*(2*R) := by
    have hR : 0 ≤ R := (norm_nonneg _).trans (hv 0)
    linarith [he 0, mul_nonneg (by positivity : 0 ≤ 1/(n:ℝ)) (by linarith : 0 ≤ 2*R)]
  have H := mix_error hp.2.1 hj' (hv 0) (mix_bound (hv 1) (hv 2) (coord hn k)) he' hedge
  rw [← hval,abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans (H.trans ?_)
  dsimp [R]; ring_nf; rfl
private lemma miss (a b : Fin 3 → V) {T : ℝ} (ht : T ∈ Icc 0 1) (h : ¬ ∃ p ∈ box T, ‖point a b p‖ = 1) : ∃ N : ℕ, ∀ n ≥ N, ¬ detected a b T n := by
  have hc : IsCompact (box T) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (box T).Nonempty := ⟨(0,0,0), ⟨⟨le_rfl,ht.1⟩,by norm_num,by norm_num⟩⟩
  let f := fun p => |‖point a b p‖ - 1|
  have hf : Continuous f := by unfold f point mix; fun_prop
  obtain ⟨q,hq,hm⟩ := hc.exists_isMinOn hne hf.continuousOn
  have hpos : 0 < f q := abs_pos.mpr (sub_ne_zero.mpr (fun z => h ⟨q,hq,z⟩))
  obtain ⟨N,hN⟩ := exists_nat_gt (6*bound a b / f q)
  refine ⟨N+1,fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hlt : (N:ℝ) < n := by exact_mod_cast (show N < n by omega)
  have hh := (div_lt_iff₀ hpos).1 (hN.trans hlt)
  rintro ⟨i,j,k,ht',hdet⟩
  have hm' := hm (show ((i.val:ℝ)/n,(j.val:ℝ)/n,(k.val:ℝ)/n) ∈ box T from ⟨⟨(coord hn0 i).1,ht'⟩,coord hn0 j,coord hn0 k⟩)
  have := hm'.trans hdet
  have := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).1 this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a b T ht
  refine ⟨⟨?_,?_⟩,miss a b ht⟩
  · rintro ⟨p,hp,hv⟩ n hn
    exact hit a b ht hp hv hn
  · intro hall
    by_contra h
    obtain ⟨N,hN⟩ := miss a b ht h
    exact hN (N+1) (by omega) (hall _ (by omega))
