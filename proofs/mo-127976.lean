import OMAStatements.S_mo_127976
import Mathlib

open OMA.S_mo_127976

private lemma isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  have h : openCube n = Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, Set.mem_Ioo]
  rw [h]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

private lemma isCompact_closedCube (n : ℕ) : IsCompact (closedCube n) := by
  have h : closedCube n = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [closedCube, Set.mem_Icc, Pi.le_def, forall_and]
  rw [h]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma nonempty_closedCube (n : ℕ) : (closedCube n).Nonempty := by
  refine ⟨fun _ => 1 / 2, fun _ => ?_⟩
  constructor <;> norm_num

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : ℝ}
    (hmax : IsLocalMax f a) (hc : ContinuousAt f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra h
  push Not at h
  have hmin : IsLocalMin f a := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hc
  have heq : f =ᶠ[nhds a] fun _ => f a := by
    filter_upwards [hmax, hmin] with t ht1 ht2
    exact le_antisymm ht1 ht2
  have hderiv_eq : deriv f =ᶠ[nhds a] fun _ => (0 : ℝ) := by
    filter_upwards [heq.deriv] with t ht
    simpa [deriv_const] using ht
  have hdd : deriv (deriv f) a = 0 := by
    rw [hderiv_eq.deriv_eq, deriv_const]
  linarith

private lemma contDiff_update_slice {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (fun t : ℝ => Function.update x i t) := by
  rw [contDiff_pi]
  intro j
  by_cases hij : j = i
  · subst hij
    have : (fun t : ℝ => Function.update x j t j) = id := by
      ext t
      simp
    rw [this]
    exact contDiff_id
  · have : (fun t : ℝ => Function.update x i t j) = fun _ => x j := by
      ext t
      exact Function.update_of_ne hij t x
    rw [this]
    exact contDiff_const

private lemma slice_contDiffAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffOn ℝ 2 f (openCube n)) (hx : x ∈ openCube n) (i : Fin n) :
    ContDiffAt ℝ 2 (fun t : ℝ => f (Function.update x i t)) (x i) := by
  have hfa : ContDiffAt ℝ 2 f x :=
    (hf x hx).contDiffAt ((isOpen_openCube n).mem_nhds hx)
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hfa' : ContDiffAt ℝ 2 f (Function.update x i (x i)) := by rwa [hupd]
  exact hfa'.comp (x i) (contDiff_update_slice x i).contDiffAt

private lemma deriv_deriv_sub_const_mul {f g : ℝ → ℝ} {a c : ℝ}
    (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a) :
    deriv (deriv (fun t => f t - c * g t)) a =
      deriv (deriv f) a - c * deriv (deriv g) a := by
  have hfev : ∀ᶠ t in nhds a, DifferentiableAt ℝ f t :=
    (hf.eventually (by decide)).mono (fun t ht => ht.differentiableAt (by decide))
  have hgev : ∀ᶠ t in nhds a, DifferentiableAt ℝ g t :=
    (hg.eventually (by decide)).mono (fun t ht => ht.differentiableAt (by decide))
  have hd_eq : deriv (fun t => f t - c * g t) =ᶠ[nhds a]
      fun t => deriv f t - c * deriv g t := by
    filter_upwards [hfev, hgev] with t hft hgt
    exact ((hft.hasDerivAt).sub ((hgt.hasDerivAt).const_mul c)).deriv
  rw [hd_eq.deriv_eq]
  have hdf : DifferentiableAt ℝ (deriv f) a :=
    (hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hdg : DifferentiableAt ℝ (deriv g) a :=
    (hg.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  exact ((hdf.hasDerivAt).sub ((hdg.hasDerivAt).const_mul c)).deriv

private lemma max_principle {n : ℕ} {u w : (Fin n → ℝ) → ℝ}
    (hu_cont : ContinuousOn u (closedCube n))
    (hu_c2 : ContDiffOn ℝ 2 u (openCube n))
    (hu_pde : ∀ x ∈ openCube n, -laplacian u x = 1)
    (hu_bd : ∀ x ∈ closedCube n \ openCube n, u x = 0)
    (hw_cont : ContinuousOn w (closedCube n))
    (hw_c2 : ContDiffOn ℝ 2 w (openCube n))
    (hw_super : ∀ x ∈ openCube n, 1 ≤ -laplacian w x)
    (hw_nonneg : ∀ x ∈ closedCube n, 0 ≤ w x) :
    ∀ x ∈ closedCube n, u x ≤ w x := by
  intro x hx
  have hstep : ∀ ε : ℝ, 0 < ε → u x ≤ (1 + ε) * w x := by
    intro ε hε
    let h : (Fin n → ℝ) → ℝ := fun y => u y - (1 + ε) * w y
    have hh_cont : ContinuousOn h (closedCube n) :=
      hu_cont.sub (hw_cont.const_mul (1 + ε))
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      (isCompact_closedCube n).exists_isMaxOn (nonempty_closedCube n) hh_cont
    have hx₀_not_open : x₀ ∉ openCube n := by
      intro hx₀_open
      have hterm : ∀ i : Fin n,
          deriv (deriv (fun t => u (Function.update x₀ i t))) (x₀ i) -
          (1 + ε) * deriv (deriv (fun t => w (Function.update x₀ i t))) (x₀ i) ≤ 0 := by
        intro i
        have hfu : ContDiffAt ℝ 2 (fun t => u (Function.update x₀ i t)) (x₀ i) :=
          slice_contDiffAt hu_c2 hx₀_open i
        have hfw : ContDiffAt ℝ 2 (fun t => w (Function.update x₀ i t)) (x₀ i) :=
          slice_contDiffAt hw_c2 hx₀_open i
        rw [← deriv_deriv_sub_const_mul hfu hfw]
        apply deriv_deriv_nonpos_of_isLocalMax
        · have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhds (x₀ i) :=
            isOpen_Ioo.mem_nhds (hx₀_open i)
          filter_upwards [hIoo] with t ht
          have hmem : Function.update x₀ i t ∈ closedCube n := by
            intro j
            by_cases hij : j = i
            · subst hij
              simpa using ⟨le_of_lt ht.1, le_of_lt ht.2⟩
            · rw [Function.update_of_ne hij]
              exact hx₀_mem j
          have hle := hx₀_max hmem
          simpa [h, Function.update_eq_self] using hle
        · exact (hfu.sub (contDiffAt_const.mul hfw)).continuousAt
      have hsum : ∑ i : Fin n,
          (deriv (deriv (fun t => u (Function.update x₀ i t))) (x₀ i) -
           (1 + ε) * deriv (deriv (fun t => w (Function.update x₀ i t))) (x₀ i)) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => hterm i)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
      have hu1 := hu_pde x₀ hx₀_open
      have hw1 := hw_super x₀ hx₀_open
      simp only [laplacian] at hu1 hw1
      nlinarith
    have hbd : u x₀ = 0 := hu_bd x₀ ⟨hx₀_mem, hx₀_not_open⟩
    have hw0 : 0 ≤ w x₀ := hw_nonneg x₀ hx₀_mem
    have hmax_le : h x ≤ h x₀ := hx₀_max hx
    have hx₀_nonpos : h x₀ ≤ 0 := by
      dsimp only [h]
      rw [hbd]
      nlinarith
    have : h x ≤ 0 := le_trans hmax_le hx₀_nonpos
    dsimp only [h] at this
    linarith
  have hwx : 0 ≤ w x := hw_nonneg x hx
  by_contra hlt
  push Not at hlt
  by_cases hwz : w x = 0
  · have := hstep 1 one_pos
    rw [hwz] at this hlt
    linarith
  · have hwpos : 0 < w x := lt_of_le_of_ne hwx (Ne.symm hwz)
    let ε := (u x - w x) / (2 * w x)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hle := hstep ε hε
    have hcalc : (1 + ε) * w x = w x + (u x - w x) / 2 := by
      dsimp only [ε]
      field_simp
    linarith

private lemma case_one (u : (Fin 1 → ℝ) → ℝ)
    (hu_cont : ContinuousOn u (closedCube 1))
    (hu_c2 : ContDiffOn ℝ 2 u (openCube 1))
    (hu_pde : ∀ x ∈ openCube 1, -laplacian u x = 1)
    (hu_bd : ∀ x ∈ closedCube 1 \ openCube 1, u x = 0) :
    ∀ x ∈ closedCube 1, u x ≤ 1 / (2 * Real.log (2 * (1 : ℕ))) := by
  let w : (Fin 1 → ℝ) → ℝ := fun x => (1 / 2) * (x 0) * (1 - x 0)
  have hw_c2 : ContDiff ℝ 2 w := by
    have h0 : ContDiff ℝ 2 (fun x : Fin 1 → ℝ => x 0) := contDiff_apply ℝ ℝ 0
    exact (contDiff_const.mul h0).mul (contDiff_const.sub h0)
  have hw_nonneg : ∀ x ∈ closedCube 1, 0 ≤ w x := by
    intro x hx
    have h0 := hx 0
    dsimp only [w]
    nlinarith
  have hw_super : ∀ x ∈ openCube 1, 1 ≤ -laplacian w x := by
    intro x _
    have hslice : (fun t : ℝ => w (Function.update x 0 t)) = fun t => (1 / 2) * t * (1 - t) := by
      ext t
      simp [w]
    have hd1 : deriv (fun t : ℝ => (1 / 2) * t * (1 - t)) = fun t => 1 / 2 - t := by
      ext t
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * t * (1 - t))
          (((1 / 2) * 1) * (1 - t) + (1 / 2) * t * (0 - 1)) t :=
        ((hasDerivAt_id t).const_mul (1 / 2)).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      rw [h1.deriv]
      ring
    have hd2 : deriv (fun t : ℝ => 1 / 2 - t) (x 0) = -1 := by
      have h2 : HasDerivAt (fun t : ℝ => 1 / 2 - t) (0 - 1) (x 0) :=
        (hasDerivAt_const (x 0) (1 / 2 : ℝ)).sub (hasDerivAt_id (x 0))
      rw [h2.deriv]
      norm_num
    have hlap : laplacian w x = -1 := by
      simp only [laplacian, Fin.sum_univ_one]
      rw [hslice, hd1, hd2]
    linarith
  intro x hx
  have hle : u x ≤ w x :=
    max_principle hu_cont hu_c2 hu_pde hu_bd hw_c2.continuous.continuousOn
      hw_c2.contDiffOn hw_super hw_nonneg x hx
  have hw_bound : w x ≤ 1 / 8 := by
    dsimp only [w]
    nlinarith [sq_nonneg (x 0 - 1 / 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h18 : (1 : ℝ) / 8 ≤ 1 / (2 * Real.log (2 * (1 : ℕ))) := by
    rw [Nat.cast_one, mul_one]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact le_trans hle (le_trans hw_bound h18)

private lemma case_ge_two {n : ℕ} (hn : 2 ≤ n) (u : (Fin n → ℝ) → ℝ)
    (hu_cont : ContinuousOn u (closedCube n))
    (hu_c2 : ContDiffOn ℝ 2 u (openCube n))
    (hu_pde : ∀ x ∈ openCube n, -laplacian u x = 1)
    (hu_bd : ∀ x ∈ closedCube n \ openCube n, u x = 0) :
    ∀ x ∈ closedCube n, u x ≤ 1 / (2 * Real.log (2 * n)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_gt1 : (1 : ℝ) < 2 * (n : ℝ) := by linarith
  let β : ℝ := 2 * Real.log (2 * (n : ℝ))
  have hβ_pos : 0 < β := mul_pos two_pos (Real.log_pos h2n_gt1)
  let M : ℝ := Real.cosh (β / 2)
  have hM_eq : M = (n : ℝ) + 1 / (4 * (n : ℝ)) := by
    have hhalf : β / 2 = Real.log (2 * (n : ℝ)) := by
      dsimp only [β]
      ring
    dsimp only [M]
    rw [hhalf, Real.cosh_eq, Real.exp_log (by positivity), Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
    ring
  have hM_pos : 0 < M := by linarith [Real.one_le_cosh (β / 2)]
  have hM_add_le : M + 1 ≤ 2 * (n : ℝ) := by
    rw [hM_eq]
    have hinv : 1 / (4 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hM_le_2n : M ≤ 2 * (n : ℝ) := by linarith
  let S : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, Real.cosh (β * (x i - 1 / 2))
  have hS_ge_n : ∀ x : Fin n → ℝ, (n : ℝ) ≤ S x := by
    intro x
    have h1 : ∑ _i : Fin n, (1 : ℝ) ≤ S x :=
      Finset.sum_le_sum (fun i _ => Real.one_le_cosh _)
    simpa using h1
  have hS_pos : ∀ x : Fin n → ℝ, 0 < S x := fun x => lt_of_lt_of_le hn_pos (hS_ge_n x)
  have hS_le_nM : ∀ x ∈ closedCube n, S x ≤ (n : ℝ) * M := by
    intro x hx
    have h1 : S x ≤ ∑ _i : Fin n, M := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [M]
      rw [Real.cosh_le_cosh]
      have hxi := hx i
      have habs : |x i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hβ_pos, abs_of_pos (by positivity : 0 < β / 2)]
      nlinarith
    simpa using h1
  let w : (Fin n → ℝ) → ℝ := fun x => (2 / β ^ 2) * (Real.log ((n : ℝ) * M) - Real.log (S x))
  have hS_c2 : ContDiff ℝ 2 S := by
    refine ContDiff.sum (fun i _ => ?_)
    have hlin : ContDiff ℝ 2 (fun x : Fin n → ℝ => β * (x i - 1 / 2)) :=
      contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)
    exact Real.contDiff_cosh.comp hlin
  have hw_c2 : ContDiff ℝ 2 w := by
    have hlogS : ContDiff ℝ 2 (fun x => Real.log (S x)) :=
      hS_c2.log (fun x => ne_of_gt (hS_pos x))
    exact contDiff_const.mul (contDiff_const.sub hlogS)
  have hw_nonneg : ∀ x ∈ closedCube n, 0 ≤ w x := by
    intro x hx
    dsimp only [w]
    apply mul_nonneg (by positivity)
    have hle := hS_le_nM x hx
    have hlog : Real.log (S x) ≤ Real.log ((n : ℝ) * M) :=
      Real.log_le_log (hS_pos x) hle
    linarith
  have hw_super : ∀ x ∈ openCube n, 1 ≤ -laplacian w x := by
    intro x hx
    have hx_closed : x ∈ closedCube n := fun i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    have hslice_deriv2 : ∀ i : Fin n,
        deriv (deriv (fun t : ℝ => w (Function.update x i t))) (x i) =
          -2 * (Real.cosh (β * (x i - 1 / 2)) * S x -
            (Real.sinh (β * (x i - 1 / 2))) ^ 2) / (S x) ^ 2 := by
      intro i
      let A : ℝ := S x - Real.cosh (β * (x i - 1 / 2))
      have hS_upd : ∀ t : ℝ, S (Function.update x i t) = A + Real.cosh (β * (t - 1 / 2)) := by
        intro t
        have hsum := Finset.add_sum_erase Finset.univ
          (fun j => Real.cosh (β * (Function.update x i t j - 1 / 2))) (Finset.mem_univ i)
        have hsumx := Finset.add_sum_erase Finset.univ
          (fun j => Real.cosh (β * (x j - 1 / 2))) (Finset.mem_univ i)
        have herase :
            ∑ j ∈ Finset.univ.erase i, Real.cosh (β * (Function.update x i t j - 1 / 2)) =
            ∑ j ∈ Finset.univ.erase i, Real.cosh (β * (x j - 1 / 2)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        dsimp only [S, A]
        rw [← hsum, ← hsumx, herase, Function.update_self]
        ring
      have hA_pos : ∀ t : ℝ, 0 < A + Real.cosh (β * (t - 1 / 2)) := by
        intro t
        rw [← hS_upd t]
        exact hS_pos (Function.update x i t)
      have hA_eq : A + Real.cosh (β * (x i - 1 / 2)) = S x := by
        dsimp only [A]
        ring
      have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => w (Function.update x i s))
          (-(2 / β) * (Real.sinh (β * (t - 1 / 2)) / (A + Real.cosh (β * (t - 1 / 2))))) t := by
        intro t
        have hw_eq : (fun s : ℝ => w (Function.update x i s)) =
            fun s => (2 / β ^ 2) * (Real.log ((n : ℝ) * M) -
              Real.log (A + Real.cosh (β * (s - 1 / 2)))) := by
          ext s
          simp only [w, hS_upd s]
        rw [hw_eq]
        have hlin : HasDerivAt (fun s : ℝ => β * (s - 1 / 2)) β t := by
          simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul β
        have hcosh : HasDerivAt (fun s : ℝ => A + Real.cosh (β * (s - 1 / 2)))
            (Real.sinh (β * (t - 1 / 2)) * β) t := by
          simpa using (hlin.cosh).const_add A
        have hlog : HasDerivAt (fun s : ℝ => Real.log (A + Real.cosh (β * (s - 1 / 2))))
            (Real.sinh (β * (t - 1 / 2)) * β / (A + Real.cosh (β * (t - 1 / 2)))) t :=
          hcosh.log (ne_of_gt (hA_pos t))
        have hsub := (hasDerivAt_const t (Real.log ((n : ℝ) * M))).sub hlog
        have hmul := hsub.const_mul (2 / β ^ 2)
        have hval : (2 / β ^ 2) * (0 - Real.sinh (β * (t - 1 / 2)) * β / (A + Real.cosh (β * (t - 1 / 2)))) =
            -(2 / β) * (Real.sinh (β * (t - 1 / 2)) / (A + Real.cosh (β * (t - 1 / 2)))) := by
          have hβne : β ≠ 0 := ne_of_gt hβ_pos
          have hAne : A + Real.cosh (β * (t - 1 / 2)) ≠ 0 := ne_of_gt (hA_pos t)
          field_simp
          ring
        rw [← hval]
        exact hmul
      have hd1_eq : deriv (fun s : ℝ => w (Function.update x i s)) =
          fun t => -(2 / β) * (Real.sinh (β * (t - 1 / 2)) / (A + Real.cosh (β * (t - 1 / 2)))) := by
        ext t
        exact (h1 t).deriv
      rw [hd1_eq]
      have hlin : HasDerivAt (fun s : ℝ => β * (s - 1 / 2)) β (x i) := by
        simpa using ((hasDerivAt_id (x i)).sub_const (1 / 2 : ℝ)).const_mul β
      have hsinh : HasDerivAt (fun s : ℝ => Real.sinh (β * (s - 1 / 2)))
          (Real.cosh (β * (x i - 1 / 2)) * β) (x i) := hlin.sinh
      have hcosh : HasDerivAt (fun s : ℝ => A + Real.cosh (β * (s - 1 / 2)))
          (Real.sinh (β * (x i - 1 / 2)) * β) (x i) := by
        simpa using hlin.cosh.const_add A
      have hdiv := hsinh.div hcosh (ne_of_gt (hA_pos (x i)))
      have hmul : HasDerivAt (fun t : ℝ => -(2 / β) * (Real.sinh (β * (t - 1 / 2)) / (A + Real.cosh (β * (t - 1 / 2)))))
          (-(2 / β) * ((Real.cosh (β * (x i - 1 / 2)) * β * (A + Real.cosh (β * (x i - 1 / 2))) -
            Real.sinh (β * (x i - 1 / 2)) * (Real.sinh (β * (x i - 1 / 2)) * β)) /
            (A + Real.cosh (β * (x i - 1 / 2))) ^ 2)) (x i) :=
        hdiv.const_mul (-(2 / β))
      rw [hmul.deriv, hA_eq]
      have hβne : β ≠ 0 := ne_of_gt hβ_pos
      have hSne : S x ≠ 0 := ne_of_gt (hS_pos x)
      field_simp
    have hlap_eq : -laplacian w x =
        2 * ((S x) ^ 2 - ∑ i : Fin n, (Real.sinh (β * (x i - 1 / 2))) ^ 2) / (S x) ^ 2 := by
      simp only [laplacian, hslice_deriv2]
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change -(-2 * (S x * S x - ∑ i : Fin n, Real.sinh (β * (x i - 1 / 2)) ^ 2) / S x ^ 2) = _
      ring
    rw [hlap_eq]
    have hci_bound : ∀ i : Fin n,
        (Real.cosh (β * (x i - 1 / 2))) ^ 2 ≤ (M + 1) * Real.cosh (β * (x i - 1 / 2)) - M := by
      intro i
      have hge1 : 1 ≤ Real.cosh (β * (x i - 1 / 2)) := Real.one_le_cosh _
      have hleM : Real.cosh (β * (x i - 1 / 2)) ≤ M := by
        dsimp only [M]
        rw [Real.cosh_le_cosh]
        have hxi := hx_closed i
        have habs : |x i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos hβ_pos, abs_of_pos (by positivity : 0 < β / 2)]
        nlinarith
      nlinarith
    have hsum_c2 : ∑ i : Fin n, (Real.cosh (β * (x i - 1 / 2))) ^ 2 ≤ (M + 1) * S x - (n : ℝ) * M := by
      have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hci_bound i)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      simpa [S] using h
    have hsum_s2 : ∑ i : Fin n, (Real.sinh (β * (x i - 1 / 2))) ^ 2 =
        (∑ i : Fin n, (Real.cosh (β * (x i - 1 / 2))) ^ 2) - (n : ℝ) := by
      have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
        show (Real.sinh (β * (x i - 1 / 2))) ^ 2 = (Real.cosh (β * (x i - 1 / 2))) ^ 2 - 1 by
          linarith [Real.cosh_sq_sub_sinh_sq (β * (x i - 1 / 2))])
      rw [h, Finset.sum_sub_distrib]
      simp
    have hSge := hS_ge_n x
    have hnum : (S x) ^ 2 ≤ 2 * ((S x) ^ 2 - ∑ i : Fin n, (Real.sinh (β * (x i - 1 / 2))) ^ 2) := by
      rw [hsum_s2]
      have h1 : (S x) ^ 2 - ((∑ i : Fin n, (Real.cosh (β * (x i - 1 / 2))) ^ 2) - (n : ℝ)) ≥
          (S x) ^ 2 - (M + 1) * (S x - (n : ℝ)) := by
        nlinarith
      have h2 : (S x) ^ 2 - (M + 1) * (S x - (n : ℝ)) ≥ (S x) ^ 2 - 2 * (n : ℝ) * (S x - (n : ℝ)) := by
        nlinarith
      nlinarith [sq_nonneg (S x - 2 * (n : ℝ))]
    rw [le_div_iff₀ (sq_pos_of_pos (hS_pos x))]
    linarith
  intro x hx
  have hle : u x ≤ w x :=
    max_principle hu_cont hu_c2 hu_pde hu_bd hw_c2.continuous.continuousOn
      hw_c2.contDiffOn hw_super hw_nonneg x hx
  have hw_le : w x ≤ 1 / (2 * Real.log (2 * (n : ℝ))) := by
    dsimp only [w]
    have hlogS : Real.log (n : ℝ) ≤ Real.log (S x) :=
      Real.log_le_log hn_pos (hS_ge_n x)
    have hlog_mul : Real.log ((n : ℝ) * M) = Real.log (n : ℝ) + Real.log M :=
      Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hM_pos)
    have hlogM : Real.log M ≤ β / 2 := by
      have h1 : Real.log M ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log hM_pos hM_le_2n
      dsimp only [β]
      linarith
    have hdiff : Real.log ((n : ℝ) * M) - Real.log (S x) ≤ β / 2 := by
      linarith
    have hmul : (2 / β ^ 2) * (Real.log ((n : ℝ) * M) - Real.log (S x)) ≤ (2 / β ^ 2) * (β / 2) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hsimp : (2 / β ^ 2) * (β / 2) = 1 / β := by
      have hβne : β ≠ 0 := ne_of_gt hβ_pos
      field_simp
    exact le_trans hmul (le_of_eq hsimp)
  exact le_trans hle hw_le

theorem OMA.solution : type_of% @OMA.S_mo_127976.main := by
  intro n hn u hu_cont hu_c2 hu_pde hu_bd x hx
  by_cases h1 : n = 1
  · subst h1
    exact case_one u hu_cont hu_c2 hu_pde hu_bd x hx
  · have hn2 : 2 ≤ n := by omega
    exact case_ge_two hn2 u hu_cont hu_c2 hu_pde hu_bd x hx
