import OMAStatements.S_mo_13921

noncomputable section

namespace OMA.Wiener

open MeasureTheory ProbabilityTheory Set Matrix OMA.S_mo_13921
open scoped NNReal

theorem unit_phase (w x : ℝ) : ‖phase w x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (s t x : ℝ) : phase (s+t) x = phase s x * phase t x := by
  simp [phase,add_mul,Complex.exp_add]

theorem test_int {f : ℝ → ℝ} (hf : Integrable f) (w : ℝ) :
    Integrable (fun x => f x • phase w x) := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.smul (by unfold phase; fun_prop))
  filter_upwards with x
  simp [norm_smul,unit_phase]

theorem mix_int {m : ℕ} (a b : Fin m → ℝ) : Integrable (mixture a b) :=
  integrable_finsetSum _ (fun i _ => (integrable_gaussianPDFReal (b i) 1).const_mul _)

theorem pdf_sample (b w : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    sample (gaussianPDFReal b v) w = (Real.exp ((1-(v:ℝ))*w^2/2):ℂ) * phase w b := by
  have h : (∫ x, gaussianPDFReal b v x • phase w x) = charFun (gaussianReal b v) w := by
    rw [charFun_apply_real,integral_gaussianReal_eq_integral_smul hv]
    simp [phase]
  rw [sample,h,charFun_gaussianReal,phase,Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mix_sample {m : ℕ} (a b : Fin m → ℝ) (w : ℝ) :
    sample (mixture a b) w = ∑ i, (a i:ℂ)*phase w (b i) := by
  have hi (i : Fin m) : Integrable (fun x => a i • (gaussianPDFReal (b i) 1 x • phase w x)) :=
    (test_int (integrable_gaussianPDFReal (b i) 1) w).smul (a i)
  have pull (i : Fin m) : (∫ x, a i • (gaussianPDFReal (b i) 1 x • phase w x)) =
      a i • (∫ x, gaussianPDFReal (b i) 1 x • phase w x) :=
    integral_smul (a i) (fun x => gaussianPDFReal (b i) 1 x • phase w x)
  calc sample (mixture a b) w = ∑ i, (a i:ℂ) * sample (gaussianPDFReal (b i) 1) w := by
         simp only [sample,mixture,Finset.sum_smul,mul_smul]
         rw [integral_finsetSum (f := fun i x => a i • (gaussianPDFReal (b i) 1 x • phase w x))
           Finset.univ (fun i _ => hi i)]
         simp only [pull,Finset.mul_sum]
         simp only [Complex.real_smul]
         apply Finset.sum_congr rfl
         intro i _
         ring
       _ = _ := by simp [pdf_sample _ _ _ one_ne_zero]

theorem diff_le {m : ℕ} {f : ℝ → ℝ} (hf : Integrable f) (a b : Fin m → ℝ) (w : ℝ) :
    ‖sample f w-sample (mixture a b) w‖ ≤ Real.exp (w^2/2) * error f a b := by
  rw [sample,sample,← mul_sub,← integral_sub (test_int hf w) (test_int (mix_int a b) w),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [← sub_smul,norm_smul,unit_phase,mul_one,Real.norm_eq_abs]

theorem annihilator {m : ℕ} (t : ℝ) (b : Fin m → ℝ) :
    ∃ v : Fin (m+1) → ℂ, v ≠ 0 ∧ ∀ k, ∑ j, phase (-(j.val:ℝ)*t) (b k)*v j = 0 := by
  let A : Matrix (Fin m) (Fin (m+1)) ℂ := Matrix.of fun k j => phase (-(j.val:ℝ)*t) (b k)
  have hn : ¬ Function.Injective A.mulVecLin := by
    intro hin
    have := LinearMap.finrank_le_finrank_of_injective hin
    simp at this
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨u-v,sub_ne_zero.mpr hne,?_⟩
  intro k
  have hz : A.mulVecLin (u-v) = 0 := by rw [map_sub,he,sub_self]
  exact congrFun hz k

theorem kernel_sum {m : ℕ} {a b : Fin m → ℝ} {s t : ℝ} {v : Fin (m+1) → ℂ}
    (hv : ∀ k, ∑ j, phase (-(j.val:ℝ)*t) (b k)*v j = 0) (i : Fin (m+1)) :
    ∑ j, sample (mixture a b) (s+((i.val:ℝ)-j.val)*t) * v j = 0 := by
  have h (j : Fin (m+1)) : s+((i.val:ℝ)-j.val)*t = (s+i.val*t)+(-(j.val:ℝ)*t) := by ring
  simp_rw [h,mix_sample,phase_add,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  calc ∑ j, ((a k:ℂ) * (phase s (b k) * phase (i.val*t) (b k) * phase (-(j.val:ℝ)*t) (b k))) * v j =
           ((a k:ℂ)*phase s (b k)*phase (i.val*t) (b k)) *
             ∑ j, phase (-(j.val:ℝ)*t) (b k)*v j := by
               rw [Finset.mul_sum]
               apply Finset.sum_congr rfl
               intro j _
               ring
       _ = 0 := by rw [hv,mul_zero]

theorem bound {m : ℕ} {f : ℝ → ℝ} (hf : Integrable f) (s t B : ℝ) (hB : 0 ≤ B)
    (hoff : ∀ i j : Fin (m+1), i ≠ j → ‖sample f (s+((i.val:ℝ)-j.val)*t)‖ ≤ B)
    (a b : Fin m → ℝ) :
    ‖sample f s‖ ≤ m*B + (m+1)*Real.exp ((|s|+m*|t|)^2/2) * error f a b := by
  obtain ⟨v,hv,hker⟩ := annihilator t b
  obtain ⟨i,_,hmax'⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  have hmax (j) : ‖v j‖ ≤ ‖v i‖ := hmax' j (Finset.mem_univ _)
  have hi : 0 < ‖v i‖ := by
    by_contra! h
    apply hv
    funext j
    exact norm_le_zero_iff.mp ((hmax j).trans h)
  let w (j : Fin (m+1)) : ℝ := s+((i.val:ℝ)-j.val)*t
  let H := Real.exp ((|s|+m*|t|)^2/2)
  let E := error f a b
  have hE : 0 ≤ E := integral_nonneg fun x => abs_nonneg _
  have hw (j) : Real.exp ((w j)^2/2) ≤ H := by
    have h₁ : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have h₂ : (j.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hd : |(i.val:ℝ)-j.val| ≤ m := abs_le.mpr ⟨by linarith [Nat.cast_nonneg i.val (α:=ℝ)],
      by linarith [Nat.cast_nonneg j.val (α:=ℝ)]⟩
    have ht : |w j| ≤ |s|+m*|t| := (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
    apply Real.exp_le_exp.mpr
    nlinarith [sq_abs (w j),sq_le_sq' (by linarith [abs_nonneg (w j)]) ht]
  have hn : ‖∑ j, sample f (w j)*v j‖ ≤ (m+1)*(H*E*‖v i‖) := by
    have hz := kernel_sum (a:=a) (s:=s) hker i
    calc ‖∑ j, sample f (w j)*v j‖ =
          ‖∑ j, (sample f (w j)-sample (mixture a b) (w j))*v j‖ := by
            simp only [sub_mul,Finset.sum_sub_distrib]
            change _ = ‖_ - ∑ j, sample (mixture a b) (s+((i.val:ℝ)-j.val)*t)*v j‖
            rw [hz,sub_zero]
         _ ≤ ∑ _j : Fin (m+1), H*E*‖v i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
           rw [norm_mul]
           exact mul_le_mul ((diff_le hf a b (w j)).trans (mul_le_mul_of_nonneg_right (hw j) hE))
             (hmax j) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hE))
         _ = _ := by simp
  have ho : ‖∑ j ∈ Finset.univ.erase i, sample f (w j)*v j‖ ≤ m*(B*‖v i‖) := by
    calc _ ≤ ∑ _j ∈ Finset.univ.erase i, B*‖v i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => by
               rw [norm_mul]
               exact mul_le_mul (hoff i j (Finset.ne_of_mem_erase hj).symm) (hmax j) (norm_nonneg _) hB)
         _ = _ := by simp
  have he := Finset.sum_erase_add (s:=Finset.univ) (fun j => sample f (w j)*v j) (Finset.mem_univ i)
  have hdiag : sample f s*v i = (∑ j, sample f (w j)*v j) - ∑ j ∈ Finset.univ.erase i, sample f (w j)*v j := by
    have hwi : w i = s := by simp [w]
    rw [hwi] at he
    linear_combination he
  have hbound := (norm_sub_le _ _).trans (add_le_add hn ho)
  rw [← hdiag,norm_mul] at hbound
  change ‖sample f s‖ ≤ m*B+(m+1)*H*E
  apply (le_of_mul_le_mul_right _ hi)
  linarith only [hbound]

theorem wide (m : ℕ) (a b : Fin m → ℝ) :
    1 / ((2*((m:ℝ)+1))^(m^2+1)) ≤ error (gaussianPDFReal 0 2) a b := by
  let u : ℝ := 2*((m:ℝ)+1)
  have hu : 1 < u := by dsimp [u]; linarith [Nat.cast_nonneg m (α:=ℝ)]
  let t := Real.sqrt (2*Real.log u)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2=2*Real.log u := Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos hu).le)
  have hs (w : ℝ) : ‖sample (gaussianPDFReal 0 2) w‖ = Real.exp (-w^2/2) := by
    rw [pdf_sample _ _ _ (by norm_num),norm_mul,unit_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    congr 1
    norm_num
  have hB : ∀ i j : Fin (m+1), i ≠ j → ‖sample (gaussianPDFReal 0 2) (0+((i.val:ℝ)-j.val)*t)‖ ≤ 1/u := by
    intro i j hij
    have hd : 1 ≤ ((i.val:ℝ)-j.val)^2 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h|h
      · have hc : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
        nlinarith [sq_nonneg ((j.val:ℝ)-i.val-1)]
      · have hc : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
        nlinarith [sq_nonneg ((i.val:ℝ)-j.val-1)]
    rw [hs,zero_add,← Real.exp_log (show 0 < u from zero_lt_one.trans hu),one_div,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [mul_pow,ht2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (Real.log_pos hu).le]
  have hh := bound (integrable_gaussianPDFReal 0 2) 0 t (1/u) (by positivity) hB a b
  have hQ : Real.exp ((|0|+(m:ℝ)*|t|)^2/2) = u^(m^2) := by
    rw [abs_zero,zero_add,abs_of_nonneg ht,mul_pow,ht2]
    convert Real.exp_nat_mul (Real.log u) (m^2) using 1 <;> push_cast <;> try ring
    rw [Real.exp_log (zero_lt_one.trans hu)]
  rw [hs,hQ] at hh
  norm_num at hh
  have hmu : (m:ℝ)*(1/u) ≤ 1/2 := by
    rw [mul_one_div, div_le_iff₀ (zero_lt_one.trans hu)]
    dsimp [u]; linarith
  have hp : 0 < u^(m^2) := pow_pos (zero_lt_one.trans hu) _
  change 1 / u^(m^2+1) ≤ _
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans hu) _)).mpr
  rw [pow_succ]
  change 1 ≤ error (gaussianPDFReal 0 2) a b*(u^(m^2)*u)
  have haux : 1 ≤ (m:ℝ)*(1/u) + ((m:ℝ)+1)*u^(m^2)*error (gaussianPDFReal 0 2) a b := by
    simpa using hh
  dsimp [u] at haux ⊢
  nlinarith only [haux,hmu]

end OMA.Wiener

end

theorem OMA.solution : type_of% @OMA.S_mo_13921.main := by
  exact ⟨fun _ _ hf => OMA.Wiener.bound hf, OMA.Wiener.wide⟩
