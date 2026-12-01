import OMAStatements.S_mo_375222
import Mathlib
open OMA.S_mo_375222
private lemma rd (a b : ℝ) : dist (a:ℂ) (b:ℂ) = |a-b| := by rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
private lemma splitGap (a u v b c : ℝ) (hu : 0<u) (hv : 0<v) (hb : b=4 ∨ b=5) (hc : c=4 ∨ c=5) (h : v ≤ u/2 ∨ u ≤ v/2 ∨ (u=v ∧ b≠c)) : u ≤ |a+b*u-(a+c*v)| := by
  rw [le_abs]
  rcases h with H|H|⟨rfl,H⟩
  · left; rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> linarith
  · right; rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> linarith
  · rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> first | exact (H rfl).elim | left; linarith | right; linarith
private lemma geometric {i j : ℕ} (h : i < j) : (1/2:ℝ)^j ≤ (1/2:ℝ)^i / 2 := by
  have H := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (show i+1 ≤ j by omega)
  simpa [pow_succ, div_eq_mul_inv] using H
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_375222.main := by
  classical
  intro C d hC hd ha group
  have h1 := hd 1 (by decide)
  let a := (1+d 1)/2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (20/(1-a))
  have hM' := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hM
  have hMp : 0 < (M:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 1-a by linarith)]
  let h := 2*a/M
  have he : h*(M:ℝ) = 2*a := div_mul_cancel₀ _ hMp.ne'
  have hp : 0 < h := by dsimp [h]; positivity
  have hsmall : 10*h < 1-a := by
    rw [show 10*h = 20*a/M by dsimp [h]; ring]
    apply (div_lt_iff₀ hMp).2
    nlinarith [hM']
  let p (i : ℕ) : ℂ := ((-a+i*h : ℝ) : ℂ)
  let B := (Finset.range (M+1)).image p
  have pmem (i : ℕ) (hi : i ≤ M) : p i ∈ B := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  let g (i : ℕ) := 2*h*(1/2:ℝ)^i
  have gp i : 0 < g i := by dsimp [g]; positivity
  have gle i : g i ≤ 2*h := by
    dsimp [g]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have half {i j : ℕ} (hh : i<j) : g j ≤ g i/2 := by
    dsimp [g]; linarith only [mul_le_mul_of_nonneg_left (geometric hh) (show 0 ≤ 2*h by positivity)]
  let q (b : ℝ) (i : ℕ) : ℂ := ((a+b*g i : ℝ) : ℂ)
  refine ⟨B.card+2, ?_⟩
  intro n
  let I := Finset.range (n+1)
  let S := B ∪ (I.image (q 4) ∪ I.image (q 5))
  have pS i (hi : i ≤ M) : p i ∈ S := Finset.mem_union_left _ (pmem i hi)
  have qS b (hb : b=4 ∨ b=5) i (hi : i ≤ n) : q b i ∈ S := by
    apply Finset.mem_union_right
    have hi' : i ∈ I := Finset.mem_range.mpr (by omega)
    rcases hb with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi')
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi')
  have pbound i (hi : i ≤ M) : -a ≤ (p i).re ∧ (p i).re ≤ a := by
    change -a ≤ -a+i*h ∧ -a+i*h ≤ a
    have := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ M by exact_mod_cast hi) hp.le
    constructor <;> nlinarith [show 0 ≤ (i:ℝ)*h by positivity]
  have disk : ∀ x ∈ S, ‖x‖ < 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hl,hu⟩ := pbound i (by have := Finset.mem_range.mp hi; omega)
      change -a ≤ -a+i*h at hl; change -a+i*h ≤ a at hu
      simp only [p, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    · rcases Finset.mem_union.mp hx with hx|hx <;> obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx <;> simp only [q, Complex.norm_real, Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith [gle i, gp i]
  obtain ⟨T,ht,htn,sep,cov⟩ := group S ⟨_,pS 0 (by omega)⟩ disk
  let r := d T.card
  have hc := Finset.card_pos.mpr htn
  have rp : 0 < r := (hd _ hc).1
  have r1 : r ≤ d 1 := ha.antitoneOn (by simp) (by simpa using hc) hc
  have center (x) (hx : x ∈ S) : ∃ y ∈ T, dist x y ≤ r := (cov x hx).exists
  have far (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hne : x ≠ y) : 3*r ≤ dist x y := (mul_le_mul_of_nonneg_right hC rp.le).trans (sep x hx y hy hne)
  have rh : r ≤ h := by
    by_contra! hr
    obtain ⟨u,hu,hu0⟩ := center _ (pS 0 (by omega))
    have allp : ∀ i ≤ M, dist (p i) u ≤ r := by
      intro i; induction i with
      | zero => exact fun _ => hu0
      | succ i ih =>
        intro hi
        obtain ⟨v,hv,hv'⟩ := center _ (pS _ hi)
        have step : dist (p i) (p (i+1)) = h := by
          simp only [p, rd, Nat.cast_add, Nat.cast_one]; rw [abs_of_nonpos] <;> linarith
        by_cases eq : u=v
        · simpa [eq] using hv'
        · have F := far u hu v hv eq
          have H := dist_triangle u (p i) v
          have H' := dist_triangle (p i) (p (i+1)) v
          rw [dist_comm u (p i)] at H
          linarith only [F,H,H',hv',step,ih (by omega),hr]
    have H := dist_triangle (p 0) u (p M)
    have hm := allp M le_rfl
    have hm' : dist u (p M) ≤ r := by simpa [dist_comm] using hm
    have L : 2*a ≤ dist (p 0) (p M) := by
      simp only [p, rd, Nat.cast_zero, zero_mul, add_zero]; apply le_trans _ (neg_le_abs _); linarith
    have da : d 1 < a := by dsimp [a]; linarith
    linarith only [H,L,hm,hm',hu0,r1,da]
  have impossible (i : ℕ) (hi : i ≤ n) (lo : r < g i) (up : g i ≤ 2*r) : False := by
    have isolated (b : ℝ) (hb : b=4 ∨ b=5) (x : ℂ) (hx : x ∈ S) (hdist : dist (q b i) x ≤ r) : x=q b i := by
      by_contra hn
      suffices g i ≤ dist (q b i) x by linarith
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        have H := (pbound j (by have := Finset.mem_range.mp hj; omega)).2
        change -a+j*h ≤ a at H
        simp only [q,p,rd]; apply le_trans _ (le_abs_self _); rcases hb with rfl|rfl <;> linarith [gp i]
      · have calcq (c : ℝ) (hc' : c=4 ∨ c=5) (j : ℕ) (hne : q c j ≠ q b i) : g i ≤ dist (q b i) (q c j) := by
          simp only [q,rd]; apply splitGap _ _ _ _ _ (gp _) (gp _) hb hc'
          rcases lt_trichotomy i j with hij|rfl|hji
          · exact Or.inl (half hij)
          · exact Or.inr (Or.inr ⟨rfl, fun e => hne (by rw [e])⟩)
          · exact Or.inr (Or.inl (half hji))
        rcases Finset.mem_union.mp hx with hx|hx <;> obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
        · exact calcq 4 (Or.inl rfl) j hn
        · exact calcq 5 (Or.inr rfl) j hn
    obtain ⟨u,hu,hU⟩ := center _ (qS 4 (Or.inl rfl) i hi)
    obtain ⟨v,hv,hV⟩ := center _ (qS 5 (Or.inr rfl) i hi)
    have U := isolated 4 (Or.inl rfl) _ (ht hu) hU
    have V := isolated 5 (Or.inr rfl) _ (ht hv) hV
    rw [U] at hu; rw [V] at hv
    have E : dist (q 4 i) (q 5 i) = g i := by simp only [q,rd]; rw [abs_of_nonpos] <;> linarith [gp i]
    have F := far _ hu _ hv (dist_pos.mp (E.symm ▸ gp i)); linarith only [F,E,up,rp]
  have H : ∀ j ≤ n, r < g j / 2 := by
    intro j; induction j with
    | zero => intro _; by_contra! hh; exact impossible 0 (by omega) (by simp [g]; linarith) (by linarith)
    | succ j hj =>
      intro hle; by_contra! hh
      apply impossible (j+1) hle _ (by linarith)
      have := hj (by omega)
      rwa [show g (j+1)=g j/2 by dsimp [g]; rw [pow_succ]; ring]
  have small := H n le_rfl
  have count : T.card ≤ B.card+2+2*n := by
    have H0 := Finset.card_le_card ht
    have H' := Finset.card_union_le B (I.image (q 4) ∪ I.image (q 5))
    have H'' := Finset.card_union_le (I.image (q 4)) (I.image (q 5))
    have H3 := Finset.card_image_le (s := I) (f := q 4); have H4 := Finset.card_image_le (s := I) (f := q 5)
    dsimp only [S] at H0
    have HI : I.card=n+1 := Finset.card_range _
    omega
  apply (ha.antitoneOn (show T.card ∈ Set.Ici 1 from hc) (show B.card+2+2*n ∈ Set.Ici 1 from by change 1 ≤ _; omega) count).trans
  change r ≤ _
  dsimp only [g] at small
  linarith only [small,mul_le_mul_of_nonneg_right (show h ≤ 1 by linarith) (show 0 ≤ (1/2:ℝ)^n by positivity)]
