import OMAStatements.S_mo_301111
import Mathlib

open OMA.S_mo_301111
open scoped BigOperators

private lemma separate {n : ℕ} (s : Finset (L n ≃ₗ[ℤ] L n)) :
    ∃ x : L n, ∀ g ∈ s, ∀ h ∈ s, g x = h x → g = h := by
  classical
  let p (g : L n ≃ₗ[ℤ] L n) (i : Fin n) : Polynomial ℤ :=
    ∑ j : Fin n, Polynomial.monomial j.val (g (Pi.single j 1) i)
  have hp {g h : L n ≃ₗ[ℤ] L n} (hne : g ≠ h) : ∃ i, p g i ≠ p h i := by
    by_contra! he
    apply hne
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro j
    ext i
    have hh := congrArg (fun f : Polynomial ℤ => f.coeff j.val) (he i)
    simpa [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Pi.basisFun_apply,Fin.val_inj] using hh
  let bad (g h : L n ≃ₗ[ℤ] L n) : Set ℤ := {t | g ≠ h ∧ ∀ i, (p g i).eval t = (p h i).eval t}
  have hb (g h) : (bad g h).Finite := by
    by_cases e : g = h
    · simp [bad,e]
    · obtain ⟨i,hi⟩ := hp e
      apply (Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr hi)).subset
      intro t ht
      simpa [Polynomial.IsRoot] using sub_eq_zero.mpr (ht.2 i)
  obtain ⟨t,ht⟩ := ((s.finite_toSet.biUnion fun g _ => s.finite_toSet.biUnion fun h _ => hb g h)).exists_notMem
  let x : L n := ∑ j : Fin n, t ^ j.val • Pi.single j 1
  refine ⟨x,fun g hg h hh e => ?_⟩
  by_contra ne
  apply ht
  refine Set.mem_iUnion₂.mpr ⟨g,hg,Set.mem_iUnion₂.mpr ⟨h,hh,ne,?_⟩⟩
  intro i
  have ee := congrFun e i
  simpa only [p,x,Polynomial.eval_finset_sum,Polynomial.eval_monomial,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using ee

private lemma coefficients {G S V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (orb : G → S) (io : Function.Injective orb) (f : V →ₗ[ℂ] ℂ) : ∃ T : V →ₗ[ℂ] (S → ℂ), (∀ w g, T w (orb g) = f (ρ g⁻¹ w)) ∧ (∀ w z, (¬ ∃ h, orb h = z) → T w z = 0) := by
  classical
  let T : V →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun z => if h : ∃ g, orb g = z then f.comp (ρ h.choose⁻¹) else 0
  refine ⟨T,?_,?_⟩
  · intro w g
    have ex : ∃ h, orb h = orb g := ⟨g,rfl⟩
    change ((if h : ∃ h, orb h = orb g then f.comp (ρ h.choose⁻¹) else 0) : V →ₗ[ℂ] ℂ) w = _
    rw [dif_pos ex,io ex.choose_spec]; rfl
  · intro w z nh
    change ((if h : ∃ h, orb h = z then f.comp (ρ h.choose⁻¹) else 0) : V →ₗ[ℂ] ℂ) w = _
    rw [dif_neg nh]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_301111.main := by
  classical
  intro n hn A hA _ V _ _ _ _ ρ irr B
  letI := Fintype.ofFinite (orth A)
  obtain ⟨x,hx⟩ := separate (Finset.univ.image (fun g : orth A => g.val))
  have inj : Function.Injective (fun g : orth A => g.val x) := by
    intro g h e
    exact Subtype.ext (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ h)) e)
  have scale (k : ℤ) (v : L n) : q A (k • v) = k^2 * q A v := by
    simp only [q, Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
    ring
  have xn : x ≠ 0 := by
    intro e
    let neg : orth A := ⟨LinearEquiv.neg ℤ, fun v => by change q A (-v) = q A v; simpa using scale (-1) v⟩
    have eq : neg = 1 := inj (by simp [e])
    let i : Fin n := ⟨0,hn⟩
    have ee := congrArg (fun g : orth A => g.val (fun _ => 1) i) eq
    change -(1:ℤ) = 1 at ee
    omega
  have pos : 0 < q A x := by simpa [q] using hA.dotProduct_mulVec_pos xn
  let k : ℤ := B+1
  have hk : 0 < k := by dsimp [k]; omega
  let y := k • x
  have iy : Function.Injective (fun g : orth A => g.val y) := by
    intro g h e
    apply inj
    ext i
    apply mul_left_cancel₀ hk.ne'
    have ee := congrFun e i
    simpa only [y,map_smul,Pi.smul_apply,smul_eq_mul] using ee
  let d := q A y
  refine ⟨d,?_,?_⟩
  · change (B : ℤ) < q A (k • x)
    rw [scale]
    have : (B : ℤ) < k := by dsimp [k]; omega
    nlinarith [mul_nonneg (show 0 ≤ k^2 by positivity) (show 0 ≤ q A x - 1 by omega),sq_nonneg (k-1)]
  let orb (g : orth A) : Shell A d := move g ⟨y,rfl⟩
  have io : Function.Injective orb := fun _ _ e => iy (congrArg Subtype.val e)
  let b := Module.Free.chooseBasis ℂ V
  obtain ⟨j⟩ := b.index_nonempty
  let v := b j
  let f := b.coord j
  have hf : f v = 1 := by simp [v,f,Module.Basis.coord_apply]
  obtain ⟨T,onorb,offorb⟩ := coefficients ρ orb io f
  have inter (g : orth A) (w : V) (z : Shell A d) : T (ρ g w) (move g z) = T w z := by
    by_cases hz : ∃ h, orb h = z
    · obtain ⟨h,rfl⟩ := hz
      change T (ρ g w) (orb (g*h)) = _
      rw [onorb,onorb,← Module.End.mul_apply,← map_mul]; group
    · have nh : ¬ ∃ h, orb h = move g z := by
        rintro ⟨h,e⟩
        apply hz
        refine ⟨g⁻¹*h,Subtype.ext ?_⟩
        exact (congrArg (fun u : Shell A d => g.val.symm u.val) e).trans (g.val.symm_apply_apply _)
      rw [offorb _ _ nh,offorb _ _ hz]
  have stable : ∀ g, ∀ w ∈ T.ker, ρ g w ∈ T.ker := by
    intro g w hw
    apply LinearMap.mem_ker.mpr
    ext z : 1
    have ee := inter g w (move g⁻¹ z)
    have ez : move g (move g⁻¹ z) = z := Subtype.ext (g.val.apply_symm_apply _)
    simpa [ez,LinearMap.mem_ker.mp hw] using ee
  refine ⟨T,LinearMap.ker_eq_bot.mp ((irr T.ker stable).resolve_right ?_),inter⟩
  intro et
  have mem : v ∈ T.ker := by rw [et]; trivial
  have ee := congrFun (LinearMap.mem_ker.mp mem) (orb 1)
  simpa [onorb,hf] using ee
