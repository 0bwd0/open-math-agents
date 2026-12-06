import OMAStatements.S_arxiv_2312_16766
import Mathlib

-- Disproof: every Rep is finite dimensional, so injective envelopes cannot exist. The trivial
-- module T in degree 0 is simple, and B N (T plus N copies of the adjoint representation in
-- degrees -1, ..., -N, with x t^k sending depth k to T by k times the trace pairing) has T as an
-- essential socle. Injectivity of the envelope I extends T -> I to an injective map B N -> I,
-- so 1 + 3N <= dim I for every N.

namespace OMA.P2312
open OMA.S_arxiv_2312_16766
open scoped ComplexOrder Matrix

lemma mem_sl_of_trace (A : Mat) (h : A.trace = 0) : A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LinearMap.mem_ker.2 h

lemma trace_of_mem (x : Sl) : (x : Mat).trace = 0 :=
  LinearMap.mem_ker.1 x.2

lemma coe_bracket (x y : Sl) : ((⁅x, y⁆ : Sl) : Mat) = (x : Mat) * (y : Mat) - (y : Mat) * (x : Mat) :=
  rfl

lemma tr1 (x y w : Mat) :
    (x * (y * w - w * y)).trace = ((x * y - y * x) * w).trace := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc x w y, Matrix.trace_mul_comm (x * w) y]

lemma tr2 (x y w : Mat) :
    (y * (x * w - w * x)).trace = -((x * y - y * x) * w).trace := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc y w x, Matrix.trace_mul_comm (y * w) x]
  ring

/-! The trivial module in degree zero. -/

noncomputable def projT (i : ℤ) : Module.End ℂ ℂ := if i = 0 then LinearMap.id else 0

noncomputable abbrev T : Rep where
  V := ℂ
  proj := projT
  orthogonal i j v := by
    unfold projT
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  grading := ⟨{0}, fun i hi => by simp at hi; simp [projT, hi], fun v => by simp [projT]⟩
  act := fun _ => 0
  shifts := by intros; simp
  bracket := by intros; simp

lemma T_simple : Simple T := by
  refine ⟨(inferInstance : Nontrivial ℂ), ?_⟩
  intro U i _hi
  by_cases h : i.map = 0
  · exact Or.inl h
  · right
    obtain ⟨u, hu⟩ : ∃ u, i.map u ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (LinearMap.ext hc)
    intro z
    let z' : ℂ := z
    let c : ℂ := i.map u
    have hc : c ≠ 0 := hu
    refine ⟨(z' / c) • u, ?_⟩
    rw [LinearMap.map_smul]
    change (z' / c) * c = z'
    field_simp

/-! The module with trivial socle and N copies of the adjoint representation below it. -/

noncomputable def get {N : ℕ} (w : Fin N → Sl) (a : ℕ) : Sl := if h : a < N then w ⟨a, h⟩ else 0

noncomputable def projB (N : ℕ) (i : ℤ) : Module.End ℂ (ℂ × (Fin N → Sl)) where
  toFun v := (if i = 0 then v.1 else 0, fun c : Fin N => if i = -(((c : ℕ) : ℤ) + 1) then v.2 c else 0)
  map_add' a b := by
    refine Prod.ext ?_ (funext fun c => ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      split_ifs <;> simp
  map_smul' r a := by
    refine Prod.ext ?_ (funext fun c => ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      RingHom.id_apply] <;> split_ifs <;> simp

lemma projB_apply (N : ℕ) (i : ℤ) (v : ℂ × (Fin N → Sl)) :
    projB N i v = (if i = 0 then v.1 else 0, fun c : Fin N => if i = -(((c : ℕ) : ℤ) + 1) then v.2 c else 0) := rfl

noncomputable def actFun (N k : ℕ) (x : Sl) (v : ℂ × (Fin N → Sl)) : ℂ × (Fin N → Sl) :=
  ((k : ℂ) * ((x : Mat) * (get v.2 (k - 1) : Mat)).trace, fun c => ⁅x, get v.2 (c.val + k)⁆)

lemma get_add {N : ℕ} (w w' : Fin N → Sl) (a : ℕ) : get (w + w') a = get w a + get w' a := by
  unfold get; split_ifs <;> simp

lemma get_smul {N : ℕ} (r : ℂ) (w : Fin N → Sl) (a : ℕ) : get (r • w) a = r • get w a := by
  unfold get; split_ifs <;> simp

lemma get_zero {N : ℕ} (a : ℕ) : get (0 : Fin N → Sl) a = 0 := by
  unfold get; split_ifs <;> simp

lemma get_lie {N : ℕ} (x : Sl) (w : Fin N → Sl) (k a : ℕ) :
    get (fun c : Fin N => ⁅x, get w (c.val + k)⁆) a = ⁅x, get w (a + k)⁆ := by
  rw [show get (fun c : Fin N => ⁅x, get w (c.val + k)⁆) a =
      if h : a < N then ⁅x, get w (a + k)⁆ else 0 from rfl]
  split_ifs with h
  · rfl
  · have : get w (a + k) = 0 := by unfold get; rw [dif_neg (by omega)]
    rw [this, lie_zero]

lemma get_proj {N : ℕ} (i : ℤ) (v : ℂ × (Fin N → Sl)) (a : ℕ) :
    get (projB N i v).2 a = if i = -((a : ℤ) + 1) then get v.2 a else 0 := by
  unfold get; rw [projB_apply]; split_ifs <;> simp_all

noncomputable def actB (N k : ℕ) : Sl →ₗ[ℂ] Module.End ℂ (ℂ × (Fin N → Sl)) :=
  LinearMap.mk₂ ℂ (actFun N k)
    (fun x y v => by
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [actFun, add_mul, Matrix.trace_add, mul_add]
      · simp [actFun, add_lie])
    (fun r x v => by
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [actFun, Matrix.trace_smul]; ring
      · simp [actFun, smul_lie])
    (fun x v w => by
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [actFun, get_add, Matrix.trace_add, mul_add]
      · simp [actFun, get_add, lie_add])
    (fun r x v => by
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [actFun, get_smul, Matrix.trace_smul]; ring
      · simp [actFun, get_smul, lie_smul])

lemma actB_apply (N k : ℕ) (x : Sl) (v : ℂ × (Fin N → Sl)) : actB N k x v = actFun N k x v := rfl


lemma act_fst (N k : ℕ) (x : Sl) (v : ℂ × (Fin N → Sl)) :
    (actB N k x v).1 = (k : ℂ) * ((x : Mat) * (get v.2 (k - 1) : Mat)).trace := rfl

lemma act_snd (N k : ℕ) (x : Sl) (v : ℂ × (Fin N → Sl)) (c : Fin N) :
    (actB N k x v).2 c = ⁅x, get v.2 (c.val + k)⁆ := rfl

lemma act_get (N k : ℕ) (x : Sl) (v : ℂ × (Fin N → Sl)) (a : ℕ) :
    get (actB N k x v).2 a = ⁅x, get v.2 (a + k)⁆ := get_lie x v.2 k a

noncomputable abbrev B (N : ℕ) : Rep where
  V := ℂ × (Fin N → Sl)
  proj := projB N
  orthogonal i j v := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      refine Prod.ext ?_ (funext fun c => ?_) <;> simp only [projB_apply] <;> split_ifs <;> simp_all
    · rw [if_neg hij]
      refine Prod.ext ?_ (funext fun c => ?_) <;>
        simp only [projB_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;> split_ifs <;> simp_all
  grading := by
    refine ⟨insert 0 (Finset.univ.image (fun c : Fin N => -(((c : ℕ) : ℤ) + 1))), ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hi
      apply LinearMap.ext
      intro v
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [projB_apply, hi.1]
      · have := hi.2 c
        simp only [projB_apply, LinearMap.zero_apply, Prod.snd_zero, Pi.zero_apply]
        rw [if_neg (fun h => this h.symm)]
    · intro v
      refine Prod.ext ?_ (funext fun c => ?_)
      · rw [Prod.fst_sum]
        simp only [projB_apply]
        rw [Finset.sum_ite_eq']
        simp
      · rw [Prod.snd_sum, Finset.sum_apply]
        simp only [projB_apply]
        rw [Finset.sum_ite_eq']
        rw [if_pos]
        simp
  act := actB N
  shifts n x j v := by
    refine Prod.ext ?_ (funext fun c => ?_)
    · simp only [act_fst, get_proj]
      simp only [projB_apply, act_fst]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · by_cases hj : j = 0
        · rw [if_pos hj, if_pos (by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; omega)]
        · rw [if_neg hj, if_neg (by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; omega)]
          simp
    · simp only [act_snd, get_proj]
      simp only [projB_apply, act_snd]
      by_cases hj : j = -(((c : ℕ) : ℤ) + 1)
      · rw [if_pos hj, if_pos (by push_cast; omega)]
      · rw [if_neg hj, if_neg (by push_cast; omega)]
        simp
  bracket m n x y v := by
    refine Prod.ext ?_ (funext fun c => ?_)
    · simp only [Prod.fst_sub, act_fst, act_get, coe_bracket]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [zero_add, Nat.cast_zero, zero_mul, zero_sub, Nat.zero_sub]
        rw [tr2]
        ring_nf
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp only [add_zero, Nat.cast_zero, zero_mul, sub_zero, Nat.zero_sub]
        rw [tr1]
      have e1 : m - 1 + n = m + n - 1 := by omega
      have e2 : n - 1 + m = m + n - 1 := by omega
      rw [e1, e2, tr1, tr2]
      push_cast
      ring
    · simp only [Prod.snd_sub, Pi.sub_apply, act_snd, act_get]
      rw [show c.val + m + n = c.val + (m + n) by omega, show c.val + n + m = c.val + (m + n) by omega,
        lie_lie]

noncomputable def u (N : ℕ) : Hom T (B N) where
  map := LinearMap.inl ℂ ℂ (Fin N → Sl)
  grade i v := by
    refine Prod.ext ?_ (funext fun c => ?_)
    · change (projT i v : ℂ) = (if i = 0 then v else 0)
      unfold projT
      split_ifs <;> simp
    · change (0 : Sl) = (if i = -(((c : ℕ) : ℤ) + 1) then 0 else 0)
      simp
  equivariant n x v := by
    have h0 : T.act n x v = 0 := rfl
    rw [h0]
    refine Prod.ext ?_ (funext fun c => ?_)
    · change (0 : ℂ) = (n : ℂ) * ((x : Mat) * (get (0 : Fin N → Sl) (n - 1) : Mat)).trace
      simp [get_zero]
    · change (0 : Sl) = ⁅x, get (0 : Fin N → Sl) (c.val + n)⁆
      simp [get_zero]

def compHom {X Y Z : Rep} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  map := g.map ∘ₗ f.map
  grade i v := by
    change g.map (f.map (X.proj i v)) = Z.proj i (g.map (f.map v))
    rw [f.grade, g.grade]
  equivariant n x v := by
    change g.map (f.map (X.act n x v)) = Z.act n x (g.map (f.map v))
    rw [f.equivariant, g.equivariant]

instance : Nontrivial Sl :=
  ⟨⟨⟨!![0, 1; 0, 0], mem_sl_of_trace _ (by simp [Matrix.trace_fin_two])⟩, 0, by
    intro h
    have := congrArg (fun z : Sl => (z : Mat) 0 1) h
    simp at this⟩⟩

theorem no_cps (h : CPSHighestWeight) : False := by
  obtain ⟨a, f, hf⟩ := h.coversSimples T T_simple
  obtain ⟨I, i, hEnv, -⟩ := h.envelopes a
  have hiinj := hEnv.1
  have hIinj := hEnv.2.1
  set N := Module.finrank ℂ I.V + 1 with hN
  obtain ⟨g, hg⟩ := hIinj T (B N) (u N) (compHom i f) LinearMap.inl_injective
  have key : ∀ s : ℂ, s ≠ 0 → g.map ((s, 0) : ℂ × (Fin N → Sl)) ≠ 0 := by
    intro s hs h0
    have h3 := hg s
    change g.map (s, 0) = i.map (f.map s) at h3
    rw [h0] at h3
    have h1 : f.map s = 0 := hiinj (by rw [← h3]; exact i.map.map_zero.symm)
    exact hs (hf.1 (by rw [h1]; exact f.map.map_zero.symm))
  have ginj : Function.Injective g.map := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    by_cases h2 : v.2 = 0
    · have hv1 : v.1 ≠ 0 := fun h1 => hne (Prod.ext h1 h2)
      apply key v.1 hv1
      have : v = (v.1, 0) := Prod.ext rfl h2
      rw [← this]
      exact hv
    · have hne' : (Finset.univ.filter fun c : Fin N => v.2 c ≠ 0).Nonempty := by
        by_contra hc
        apply h2
        funext c
        by_contra hc2
        exact hc ⟨c, by simpa using hc2⟩
      obtain ⟨K, hK, hKmax⟩ := Finset.exists_max_image _ (fun c : Fin N => c.val) hne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK hKmax
      have hA : ((v.2 K : Sl) : Mat) ≠ 0 := fun hA => hK (Subtype.ext hA)
      let x : Sl := ⟨((v.2 K : Sl) : Mat)ᴴ, mem_sl_of_trace _ (by
        rw [Matrix.trace_conjTranspose, trace_of_mem]; simp)⟩
      have htr : (((v.2 K : Sl) : Mat)ᴴ * ((v.2 K : Sl) : Mat)).trace ≠ 0 := fun h =>
        hA (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
      have hact : actB N (K.val + 1) x v =
          (((K.val + 1 : ℕ) : ℂ) * (((v.2 K : Sl) : Mat)ᴴ * ((v.2 K : Sl) : Mat)).trace, 0) := by
        refine Prod.ext ?_ (funext fun c => ?_)
        · rw [act_fst]
          have : get v.2 (K.val + 1 - 1) = v.2 K := by
            unfold get
            rw [dif_pos (by omega)]
            rfl
          rw [this]
        · rw [act_snd]
          have : get v.2 (c.val + (K.val + 1)) = 0 := by
            unfold get
            split_ifs with hc
            · by_contra hc2
              have := hKmax ⟨_, hc⟩ hc2
              simp at this
              omega
            · rfl
          rw [this, lie_zero]
          rfl
      have hs : (((K.val + 1 : ℕ) : ℂ) * (((v.2 K : Sl) : Mat)ᴴ * ((v.2 K : Sl) : Mat)).trace) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) htr
      apply key _ hs
      rw [← hact]
      have h5 := g.equivariant (K.val + 1) x v
      change g.map (actB N (K.val + 1) x v) = I.act (K.val + 1) x (g.map v) at h5
      rw [h5]
      change I.act (K.val + 1) x (g.map v) = 0
      rw [hv, map_zero]
  have h6 := LinearMap.finrank_le_finrank_of_injective ginj
  change Module.finrank ℂ (ℂ × (Fin N → Sl)) ≤ Module.finrank ℂ I.V at h6
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self] at h6
  have hsl : 0 < Module.finrank ℂ Sl := Module.finrank_pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h6
  nlinarith

end OMA.P2312

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16766.main) := fun ⟨h⟩ => OMA.P2312.no_cps h
