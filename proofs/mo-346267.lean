import OMAStatements.S_mo_346267

/-!
Proof of mo-346267 (E7 / E7* and E6 / E6* minimal vectors are mutually the farthest points).

Plan.  With `M(x) = max_a <x, a>` the points of the sphere farthest from a finite subset `A` of
the sphere are the minimizers of `M` (`farthest_eq`).
* `A` = roots: for a root `w` maximizing `<x, w>`, every root `u` with `<u, w> = 1` has
  `0 ≤ <x, u> ≤ <x, w>` because `w - u` is a root; summing against the second and fourth moment
  identities of the root system (`RootData.i1`, `RootData.i2`, checked by `ring` on the explicit
  list of roots) gives the bound and its equality case (`root_main`, `root_eq`).
* `A` = dual minimal vectors: they give the linear forms `± (x i + x j)`; an elementary
  box argument around the largest and the smallest coordinate (`box_sum`, `d7_core`, `d6_core`)
  gives the bound and its equality case.
-/

namespace OMA.P_mo_346267
open OMA.S_mo_346267

def dz (u : Fin 8 → ℤ) (x : Fin 8 → ℝ) : ℝ :=
  u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 + u 5 * x 5 + u 6 * x 6 + u 7 * x 7

def dr (y x : Fin 8 → ℝ) : ℝ :=
  y 0 * x 0 + y 1 * x 1 + y 2 * x 2 + y 3 * x 3 + y 4 * x 4 + y 5 * x 5 + y 6 * x 6 + y 7 * x 7
def nsq (x : Fin 8 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2

theorem inner_dr (x y : E) : inner ℝ x y = dr (fun k => x k) (fun k => y k) := by
  simp [PiLp.inner_apply, Fin.sum_univ_eight, dr]
  ring

theorem norm_nsq (x : E) : ‖x‖ ^ 2 = nsq (fun k => x k) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, nsq]

theorem smul_coord (c : ℝ) (x : E) (k : Fin 8) : (c • x) k = c * x k := by
  simp

def mk (f : Fin 8 → ℝ) : E := WithLp.toLp 2 f

theorem mk_coord (f : Fin 8 → ℝ) (k : Fin 8) : (mk f) k = f k := by
  simp [mk]

theorem dist_sq (x a : E) (hx : ‖x‖ ^ 2 = 2) (ha : ‖a‖ ^ 2 = 2) :
    dist x a ^ 2 = 4 - 2 * inner ℝ x a := by
  rw [dist_eq_norm, norm_sub_sq_real]
  linarith

theorem farthest_eq (S A H : Set E) (c : ℝ)
    (hS : ∀ x ∈ S, ‖x‖ ^ 2 = 2) (hA : ∀ a ∈ A, ‖a‖ ^ 2 = 2)
    (hne : H.Nonempty) (hHS : H ⊆ S)
    (h1 : ∀ y ∈ S, ∃ a ∈ A, c ≤ inner ℝ y a)
    (h2 : ∀ h ∈ H, ∀ a ∈ A, inner ℝ h a ≤ c)
    (h3 : ∀ x ∈ S, (∀ a ∈ A, inner ℝ x a ≤ c) → x ∈ H) :
    Farthest S A = H := by
  obtain ⟨h0, hh0⟩ := hne
  have hAne : A.Nonempty := by
    obtain ⟨a, ha, -⟩ := h1 h0 (hHS hh0)
    exact ⟨a, ha⟩
  have key : ∀ y a z b : E, ‖y‖ ^ 2 = 2 → ‖a‖ ^ 2 = 2 → ‖z‖ ^ 2 = 2 → ‖b‖ ^ 2 = 2 →
      (inner ℝ z b ≤ inner ℝ y a ↔ dist y a ≤ dist z b) := by
    intro y a z b hy ha hz hb
    have e1 := dist_sq y a hy ha
    have e2 := dist_sq z b hz hb
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, e1, e2]
    constructor <;> intro h <;> linarith
  ext x
  constructor
  · rintro ⟨hxS, hx⟩
    apply h3 x hxS
    intro a ha
    obtain ⟨a1, ha1, hc1⟩ := h1 h0 (hHS hh0)
    have hh0n := hS h0 (hHS hh0)
    have e1 : dist h0 a1 ≤ Metric.infDist h0 A :=
      (Metric.le_infDist hAne).mpr fun b hb =>
        (key h0 a1 h0 b hh0n (hA a1 ha1) hh0n (hA b hb)).mp ((h2 h0 hh0 b hb).trans hc1)
    have e2 := hx h0 (hHS hh0)
    have e3 : Metric.infDist x A ≤ dist x a := Metric.infDist_le_dist_of_mem ha
    have e4 : inner ℝ x a ≤ inner ℝ h0 a1 :=
      (key h0 a1 x a hh0n (hA a1 ha1) (hS x hxS) (hA a ha)).mpr (e1.trans (e2.trans e3))
    exact e4.trans (h2 h0 hh0 a1 ha1)
  · intro hxH
    refine ⟨hHS hxH, fun y hy => ?_⟩
    obtain ⟨a0, ha0, hc0⟩ := h1 y hy
    exact (Metric.infDist_le_dist_of_mem ha0).trans ((Metric.le_infDist hAne).mpr fun b hb =>
      (key y a0 x b (hS y hy) (hA a0 ha0) (hS x (hHS hxH)) (hA b hb)).mp
        ((h2 x hxH b hb).trans hc0))


def di (u w : Fin 8 → ℤ) : ℤ :=
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 + u 4 * w 4 + u 5 * w 5 + u 6 * w 6 + u 7 * w 7

/-- the combinatorial facts on a list of doubled roots -/
def Facts (L : List (Fin 8 → ℤ)) : Prop :=
  ∀ u ∈ L, -u ∈ L ∧ di u u = 8 ∧ ∀ w ∈ L,
    (di u w = -8 ∨ di u w = -4 ∨ di u w = 0 ∨ di u w = 4 ∨ di u w = 8) ∧
    (di u w = 8 → u = w) ∧ (di u w = 4 → w - u ∈ L) ∧
    (di u w = 0 → ∃ s ∈ L, di s w = 4 ∧ di s u = 4)

def cst (w : Fin 8 → ℤ) : Fin 8 → ℝ := fun k => (w k : ℝ)

theorem dz_cst (u w : Fin 8 → ℤ) : dz u (cst w) = (di u w : ℝ) := by
  simp [dz, di, cst]
theorem dr_cst (w : Fin 8 → ℤ) (x : Fin 8 → ℝ) : dr (cst w) x = dz w x := by
  simp [dr, dz, cst]
theorem nsq_cst (w : Fin 8 → ℤ) : nsq (cst w) = (di w w : ℝ) := by
  simp [nsq, di, cst]
  ring
theorem dz_neg (u : Fin 8 → ℤ) (x : Fin 8 → ℝ) : dz (-u) x = - dz u x := by
  simp [dz]
  ring
theorem dz_sub (w u : Fin 8 → ℤ) (x : Fin 8 → ℝ) : dz (w - u) x = dz w x - dz u x := by
  simp [dz]
  ring
theorem di_neg (u w : Fin 8 → ℤ) : di (-u) w = - di u w := by
  simp [di]
  ring
theorem di_sub_left (s u w : Fin 8 → ℤ) : di (s - u) w = di s w - di u w := by
  simp [di]
  ring
theorem di_comm (u w : Fin 8 → ℤ) : di u w = di w u := by
  simp [di]
  ring

theorem lsum_lin {ι : Type} (L : List ι) (f1 f2 f3 f4 : ι → ℝ) (a b c d : ℝ) :
    (L.map fun u => a * f1 u + b * f2 u + c * f3 u + d * f4 u).sum =
      a * (L.map f1).sum + b * (L.map f2).sum + c * (L.map f3).sum + d * (L.map f4).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

structure RootData (L : List (Fin 8 → ℤ)) (V : (Fin 8 → ℝ) → Prop) (κ α : ℝ) : Prop where
  facts : Facts L
  vmem : ∀ w ∈ L, V (cst w)
  i1 : ∀ x y, V x → (L.map fun u => dz u y * dz u x).sum = 4 * κ * dr y x
  i2 : ∀ x y, V x → V y →
    (L.map fun u => dz u y ^ 2 * dz u x ^ 2).sum = 16 * α * (nsq x * nsq y + 2 * dr y x ^ 2)

def gg (w : Fin 8 → ℤ) (x : Fin 8 → ℝ) (u : Fin 8 → ℤ) : ℝ :=
  384 * dz w x * (dz u (cst w) * dz u x) + dz w x ^ 2 * (dz u (cst w) ^ 2 * dz u (cst w) ^ 2)
   + (-(16 * dz w x ^ 2)) * (dz u (cst w) * dz u (cst w)) + (-96) * (dz u (cst w) ^ 2 * dz u x ^ 2)

theorem gg_eq (w : Fin 8 → ℤ) (x : Fin 8 → ℝ) (u : Fin 8 → ℤ) :
    gg w x u = 384 * dz w x * ((di u w : ℝ) * dz u x) + dz w x ^ 2 * ((di u w : ℝ) ^ 4)
      - 16 * dz w x ^ 2 * ((di u w : ℝ) ^ 2) - 96 * ((di u w : ℝ) ^ 2 * dz u x ^ 2) := by
  unfold gg
  rw [dz_cst]
  ring

theorem gg_nonneg {L : List (Fin 8 → ℤ)} (hF : Facts L) {x : Fin 8 → ℝ} {w : Fin 8 → ℤ}
    (hw : w ∈ L) (hmax : ∀ u ∈ L, dz u x ≤ dz w x) (u : Fin 8 → ℤ) (hu : u ∈ L) :
    0 ≤ gg w x u := by
  obtain ⟨hneg, -, hall⟩ := hF u hu
  obtain ⟨hval, h8, h4, -⟩ := hall w hw
  rw [gg_eq]
  rcases hval with h | h | h | h | h
  · have h' : di (-u) w = 8 := by rw [di_neg, h]; norm_num
    have huw := ((hF (-u) hneg).2.2 w hw).2.1 h'
    have hX : dz u x = - dz w x := by rw [← huw, dz_neg]; ring
    rw [h, hX]
    push_cast
    apply le_of_eq
    ring
  · have h' : di (-u) w = 4 := by rw [di_neg, h]; norm_num
    have hm := ((hF (-u) hneg).2.2 w hw).2.2.1 h'
    have b1 := hmax _ hm
    rw [dz_sub, dz_neg] at b1
    have b2 := hmax _ hneg
    rw [dz_neg] at b2
    rw [h]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ - dz u x by linarith) (show 0 ≤ dz w x + dz u x by linarith)]
  · rw [h]
    simp
  · have hm := h4 h
    have b1 := hmax _ hm
    rw [dz_sub] at b1
    have b2 := hmax u hu
    rw [h]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ dz u x by linarith) (show 0 ≤ dz w x - dz u x by linarith)]
  · have huw := h8 h
    subst huw
    rw [h]
    push_cast
    apply le_of_eq
    ring

theorem gg_sum {L : List (Fin 8 → ℤ)} {V : (Fin 8 → ℝ) → Prop} {κ α : ℝ} (D : RootData L V κ α)
    {x : Fin 8 → ℝ} (hx : V x) {w : Fin 8 → ℤ} (hw : w ∈ L) :
    (L.map (gg w x)).sum = 1024 * κ * dz w x ^ 2 - 12288 * α * nsq x := by
  have e1 := D.i1 x (cst w) hx
  have e2 := D.i2 (cst w) (cst w) (D.vmem w hw) (D.vmem w hw)
  have e3 := D.i1 (cst w) (cst w) (D.vmem w hw)
  have e4 := D.i2 x (cst w) hx (D.vmem w hw)
  have h8 : ((di w w : ℤ) : ℝ) = 8 := by rw [(D.facts w hw).2.1]; norm_num
  have hn : nsq (cst w) = 8 := by rw [nsq_cst, h8]
  have hd : dr (cst w) (cst w) = 8 := by rw [dr_cst, dz_cst, h8]
  have hl := lsum_lin L (fun u => dz u (cst w) * dz u x)
    (fun u => dz u (cst w) ^ 2 * dz u (cst w) ^ 2) (fun u => dz u (cst w) * dz u (cst w))
    (fun u => dz u (cst w) ^ 2 * dz u x ^ 2) (384 * dz w x) (dz w x ^ 2)
    (-(16 * dz w x ^ 2)) (-96)
  rw [show (L.map (gg w x)).sum = (L.map fun u => 384 * dz w x * (dz u (cst w) * dz u x)
    + dz w x ^ 2 * (dz u (cst w) ^ 2 * dz u (cst w) ^ 2)
    + (-(16 * dz w x ^ 2)) * (dz u (cst w) * dz u (cst w))
    + (-96) * (dz u (cst w) ^ 2 * dz u x ^ 2)).sum from rfl, hl, e1, e2, e3, e4, hn, hd, dr_cst]
  ring

theorem root_main {L : List (Fin 8 → ℤ)} {V : (Fin 8 → ℝ) → Prop} {κ α : ℝ}
    (D : RootData L V κ α) {x : Fin 8 → ℝ} (hx : V x) {w : Fin 8 → ℤ} (hw : w ∈ L)
    (hmax : ∀ u ∈ L, dz u x ≤ dz w x) (u : Fin 8 → ℤ) (hu : u ∈ L) :
    0 ≤ gg w x u ∧ gg w x u ≤ 1024 * κ * dz w x ^ 2 - 12288 * α * nsq x := by
  refine ⟨gg_nonneg D.facts hw hmax u hu, ?_⟩
  rw [← gg_sum D hx hw]
  refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hy
  exact gg_nonneg D.facts hw hmax u' hu'

theorem root_eq {L : List (Fin 8 → ℤ)} {V : (Fin 8 → ℝ) → Prop} {κ α : ℝ}
    (D : RootData L V κ α) {x : Fin 8 → ℝ} (hx : V x) {w : Fin 8 → ℤ} (hw : w ∈ L)
    (hmax : ∀ u ∈ L, dz u x ≤ dz w x)
    (hle : 1024 * κ * dz w x ^ 2 - 12288 * α * nsq x ≤ 0) (u : Fin 8 → ℤ) (hu : u ∈ L) :
    ∃ n : ℤ, dz u x = n * dz w x := by
  have g0 : ∀ u ∈ L, gg w x u = 0 := fun u hu =>
    le_antisymm ((root_main D hx hw hmax u hu).2.trans hle) (root_main D hx hw hmax u hu).1
  have C : ∀ u ∈ L, di u w = 4 → dz u x = 0 ∨ dz u x = dz w x := by
    intro u hu h
    have h1 := g0 u hu
    rw [gg_eq, h] at h1
    push_cast at h1
    have h2 : dz u x * (dz w x - dz u x) = 0 := by linear_combination h1 / 1536
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      exact h3
    · right
      linarith
  obtain ⟨hneg, -, hall⟩ := D.facts u hu
  obtain ⟨hval, h8, h4, h0⟩ := hall w hw
  rcases hval with h | h | h | h | h
  · have h' : di (-u) w = 8 := by rw [di_neg, h]; norm_num
    have huw := ((D.facts (-u) hneg).2.2 w hw).2.1 h'
    refine ⟨-1, ?_⟩
    rw [← huw, dz_neg]
    push_cast
    ring
  · have h' : di (-u) w = 4 := by rw [di_neg, h]; norm_num
    have h1 := C (-u) hneg h'
    rw [dz_neg] at h1
    rcases h1 with h1 | h1
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
  · obtain ⟨s, hs, hsw, hsu⟩ := h0 h
    have hsu' : s - u ∈ L := ((D.facts u hu).2.2 s hs).2.2.1 (by rw [di_comm]; exact hsu)
    have h1 := C s hs hsw
    have h2 := C (s - u) hsu' (by rw [di_sub_left, hsw, h]; norm_num)
    rw [dz_sub] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
  · rcases C u hu h with h1 | h1
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  · have huw := h8 h
    subst huw
    exact ⟨1, by push_cast; ring⟩

theorem inner_half (x r : E) (u : Fin 8 → ℤ) (h : ∀ k, r k = (u k : ℝ) / 2) :
    inner ℝ x r = dz u (fun k => x k) / 2 := by
  rw [inner_dr]
  simp only [dr, dz, h]
  ring

theorem norm_half (r : E) (u : Fin 8 → ℤ) (h : ∀ k, r k = (u k : ℝ) / 2) (h8 : di u u = 8) :
    ‖r‖ ^ 2 = 2 := by
  have e : ((di u u : ℤ) : ℝ) = 8 := by rw [h8]; norm_num
  rw [norm_nsq]
  simp only [nsq, h]
  simp only [di] at e
  push_cast at e
  linear_combination e / 4

/-- the dual minimal vectors, generic form -/
def DualOf (Vf : (Fin 8 → ℝ) → Prop) (ν : ℝ) (R : Set E) : Set E :=
  {v | Vf (fun k => v k) ∧ ‖v‖ ^ 2 = ν ∧ ∀ r ∈ R, ∃ n : ℤ, inner ℝ v r = (n : ℝ)}

/-- the sphere, generic form -/
def SphOf (Vf : (Fin 8 → ℝ) → Prop) : Set E := {x | Vf (fun k => x k) ∧ ‖x‖ ^ 2 = 2}

theorem dual_le_one {Vf : (Fin 8 → ℝ) → Prop} {ν : ℝ} {R : Set E} (hν : 2 * ν < 4)
    (hR : ∀ r ∈ R, ‖r‖ ^ 2 = 2) {v : E} (hv : v ∈ DualOf Vf ν R) {r : E} (hr : r ∈ R) :
    inner ℝ v r ≤ 1 := by
  obtain ⟨-, hn, hint⟩ := hv
  obtain ⟨n, hn'⟩ := hint r hr
  have h1 := abs_real_inner_le_norm v r
  have h2 : |inner ℝ v r| ^ 2 ≤ (‖v‖ * ‖r‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, hn, hR r hr, hn'] at h2
  rw [hn']
  by_contra hc
  rw [not_le] at hc
  have h3 : (1 : ℤ) < n := by exact_mod_cast hc
  have h4 : (2 : ℝ) ≤ n := by exact_mod_cast h3
  nlinarith

theorem smul_sphere {Vf : (Fin 8 → ℝ) → Prop} {ν lam : ℝ} {R : Set E}
    (hVs : ∀ (c : ℝ) (f : Fin 8 → ℝ), Vf f → Vf (fun k => c * f k))
    (hlamν : lam ^ 2 * ν = 2) : scaled lam (DualOf Vf ν R) ⊆ SphOf Vf := by
  rintro _ ⟨v, ⟨hvV, hvn, -⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · have := hVs lam _ hvV
    simpa using this
  · rw [norm_smul, mul_pow, hvn, Real.norm_eq_abs, sq_abs]
    exact hlamν

theorem root_side {L : List (Fin 8 → ℤ)} {Vf : (Fin 8 → ℝ) → Prop} {κ α : ℝ}
    (D : RootData L Vf κ α) (lam ν : ℝ) (R : Set E)
    (hR1 : ∀ r ∈ R, ∃ u ∈ L, ∀ k, r k = (u k : ℝ) / 2)
    (hR2 : ∀ u ∈ L, mk (fun k => (u k : ℝ) / 2) ∈ R)
    (w0 : Fin 8 → ℤ) (hw0 : w0 ∈ L)
    (hVs : ∀ (c : ℝ) (f : Fin 8 → ℝ), Vf f → Vf (fun k => c * f k))
    (hlam : 0 < lam) (hlamν : lam ^ 2 * ν = 2) (hκ : κ * lam ^ 2 = 6 * α) (hα : 0 < α)
    (hν : 2 * ν < 4) (v0 : E) (hv0 : v0 ∈ DualOf Vf ν R) :
    Farthest (SphOf Vf) R = scaled lam (DualOf Vf ν R) := by
  have hRn : ∀ r ∈ R, ‖r‖ ^ 2 = 2 := by
    intro r hr
    obtain ⟨u, hu, h⟩ := hR1 r hr
    exact norm_half r u h (D.facts u hu).2.1
  have hκ0 : 0 < κ := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg (show 0 ≤ -κ by linarith) (sq_nonneg lam)]
  have hW : ∀ y : E, y ∈ SphOf Vf → ∃ w ∈ L,
      (∀ u ∈ L, dz u (fun k => y k) ≤ dz w (fun k => y k)) ∧ 2 * lam ≤ dz w (fun k => y k) := by
    rintro y ⟨hyV, hyn⟩
    obtain ⟨w, hw, hmax⟩ := L.toFinset.exists_max_image (fun u => dz u (fun k => y k))
      ⟨w0, List.mem_toFinset.mpr hw0⟩
    have hw' := List.mem_toFinset.mp hw
    have hmax' : ∀ u ∈ L, dz u (fun k => y k) ≤ dz w (fun k => y k) :=
      fun u hu => hmax u (List.mem_toFinset.mpr hu)
    refine ⟨w, hw', hmax', ?_⟩
    have h1 := (root_main D hyV hw' hmax' w hw').1.trans (root_main D hyV hw' hmax' w hw').2
    rw [← norm_nsq, hyn] at h1
    have hT0 : 0 ≤ dz w (fun k => y k) := by
      have := hmax' _ (D.facts w hw').1
      rw [dz_neg] at this
      linarith
    have h2 : 0 ≤ κ * (dz w (fun k => y k) ^ 2 - 4 * lam ^ 2) := by nlinarith
    have h3 : 0 ≤ dz w (fun k => y k) ^ 2 - 4 * lam ^ 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_pos hκ0 (neg_pos.mpr hc)]
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (show 0 < 2 * lam - dz w (fun k => y k) by linarith)
      (show 0 < 2 * lam + dz w (fun k => y k) by linarith)]
  apply farthest_eq (SphOf Vf) R (scaled lam (DualOf Vf ν R)) lam
  · exact fun x hx => hx.2
  · exact hRn
  · exact ⟨lam • v0, v0, hv0, rfl⟩
  · exact smul_sphere hVs hlamν
  · intro y hy
    obtain ⟨w, hw, hmax, hT⟩ := hW y hy
    refine ⟨mk (fun k => (w k : ℝ) / 2), hR2 w hw, ?_⟩
    rw [inner_half y _ w (fun k => mk_coord _ k)]
    linarith
  · rintro _ ⟨v, hv, rfl⟩ a ha
    rw [real_inner_smul_left]
    have := dual_le_one hν hRn hv ha
    nlinarith
  · intro x hx hall
    obtain ⟨w, hw, hmax, hT⟩ := hW x hx
    have hT2 : dz w (fun k => x k) = 2 * lam := by
      have := hall _ (hR2 w hw)
      rw [inner_half x _ w (fun k => mk_coord _ k)] at this
      linarith
    have hle : 1024 * κ * dz w (fun k => x k) ^ 2 - 12288 * α * nsq (fun k => x k) ≤ 0 := by
      rw [← norm_nsq, hx.2, hT2]
      have e : 1024 * κ * (2 * lam) ^ 2 - 12288 * α * 2 = 4096 * (κ * lam ^ 2) - 24576 * α := by
        ring
      rw [e, hκ]
      linarith
    have hl0 : lam ≠ 0 := hlam.ne'
    refine ⟨lam⁻¹ • x, ⟨?_, ?_, ?_⟩, ?_⟩
    · have := hVs lam⁻¹ _ hx.1
      simpa using this
    · rw [norm_smul, mul_pow, hx.2, Real.norm_eq_abs, sq_abs]
      field_simp
      linarith
    · intro r hr
      obtain ⟨u, hu, h⟩ := hR1 r hr
      obtain ⟨n, hn⟩ := root_eq D hx.1 hw hmax hle u hu
      refine ⟨n, ?_⟩
      rw [real_inner_smul_left, inner_half x r u h, hn, hT2]
      field_simp
    · show lam • (lam⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hl0, one_smul]

theorem ar7 (a b m S : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 * m)
    (h5a : 5 * a + b ≤ 6 * m) (h5b : a + 5 * b ≤ 6 * m) (hd1 : a - b ≤ m) (hd2 : b - a ≤ m)
    (s1 : S ≤ a ^ 2 + b ^ 2 + (a - b) * (b - a) + 6 * (a * b))
    (s2 : S ≤ a ^ 2 + b ^ 2 + ((m - a) - b) * (b - a) + 6 * ((m - a) * b))
    (s3 : S ≤ a ^ 2 + b ^ 2 + (a - (m - b)) * (b - a) + 6 * (a * (m - b)))
    (s4 : S ≤ a ^ 2 + b ^ 2 + ((m - a) - (m - b)) * (b - a) + 6 * ((m - a) * (m - b))) :
    S ≤ 2 * m ^ 2 := by
  have hm : 0 ≤ m := by linarith
  rcases le_total a (m / 2) with ha2 | ha2 <;> rcases le_total b (m / 2) with hb2 | hb2
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hb2), mul_nonneg hm (sub_nonneg.mpr ha2)]
  · nlinarith [mul_nonneg (show 0 ≤ 7 * m - 6 * b by linarith) (sub_nonneg.mpr ha2),
      mul_nonneg (show 0 ≤ 2 * b - m by linarith) (show 0 ≤ 3 * m - 2 * b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 7 * m - 6 * a by linarith) (sub_nonneg.mpr hb2),
      mul_nonneg (show 0 ≤ 2 * a - m by linarith) (show 0 ≤ 3 * m - 2 * a by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ a + b - m by linarith) (show 0 ≤ 2 * m - (a + b) by linarith)]

theorem ar7eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2)
    (h5a : 5 * a + b ≤ 6) (h5b : a + 5 * b ≤ 6) (hd1 : a - b ≤ 1) (hd2 : b - a ≤ 1)
    (s1 : 2 ≤ a ^ 2 + b ^ 2 + (a - b) * (b - a) + 6 * (a * b))
    (s2 : 2 ≤ a ^ 2 + b ^ 2 + ((1 - a) - b) * (b - a) + 6 * ((1 - a) * b))
    (s3 : 2 ≤ a ^ 2 + b ^ 2 + (a - (1 - b)) * (b - a) + 6 * (a * (1 - b)))
    (s4 : 2 ≤ a ^ 2 + b ^ 2 + ((1 - a) - (1 - b)) * (b - a) + 6 * ((1 - a) * (1 - b))) :
    (a = 1 / 2 ∧ b = 1 / 2) ∨ (a = 1 ∧ b = 1) := by
  rcases le_total a (1 / 2) with ha2 | ha2 <;> rcases le_total b (1 / 2) with hb2 | hb2
  · left
    exact ⟨le_antisymm ha2 (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb2)]),
      le_antisymm hb2 (by nlinarith [mul_nonneg hb (sub_nonneg.mpr ha2)])⟩
  · have hb' : b ≤ 1 / 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith [mul_nonneg (show 0 ≤ 7 - 6 * b by linarith) (sub_nonneg.mpr ha2),
        mul_pos (show 0 < 2 * b - 1 by linarith) (show 0 < 3 - 2 * b by linarith)]
    have hb3 : b = 1 / 2 := le_antisymm hb' hb2
    subst hb3
    left
    exact ⟨le_antisymm ha2 (by nlinarith), rfl⟩
  · have ha' : a ≤ 1 / 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith [mul_nonneg (show 0 ≤ 7 - 6 * a by linarith) (sub_nonneg.mpr hb2),
        mul_pos (show 0 < 2 * a - 1 by linarith) (show 0 < 3 - 2 * a by linarith)]
    have ha3 : a = 1 / 2 := le_antisymm ha' ha2
    subst ha3
    left
    exact ⟨rfl, le_antisymm hb2 (by nlinarith)⟩
  · by_cases h : a + b ≤ 1
    · left
      exact ⟨by linarith, by linarith⟩
    · rw [not_le] at h
      have hs : a + b = 2 := by
        apply le_antisymm hab
        by_contra h2
        rw [not_le] at h2
        nlinarith [mul_pos (show 0 < a + b - 1 by linarith) (show 0 < 2 - (a + b) by linarith)]
      have hb3 : b = 2 - a := by linarith
      subst hb3
      have h1 : a ≤ 1 := by
        by_contra h2
        rw [not_le] at h2
        nlinarith [mul_pos (show 0 < a - 1 by linarith) (show 0 < 3 - 2 * a by linarith)]
      have h2 : 1 ≤ a := by
        by_contra h2
        rw [not_le] at h2
        nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < 2 * a - 1 by linarith)]
      right
      exact ⟨by linarith, by linarith⟩

theorem ar6 (a b m p T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ham : a ≤ m) (hbm : b ≤ m)
    (hpa : p ^ 2 ≤ (m - a) ^ 2) (hpb : p ^ 2 ≤ (m - b) ^ 2) (hpab : p ^ 2 ≤ (m - a) * (m - b))
    (t1 : T ≤ a ^ 2 + b ^ 2 + (a - b) * (b - a) + 4 * (a * b))
    (t2 : T ≤ a ^ 2 + b ^ 2 + ((m - a) - b) * (b - a) + 4 * ((m - a) * b))
    (t3 : T ≤ a ^ 2 + b ^ 2 + (a - (m - b)) * (b - a) + 4 * (a * (m - b)))
    (t4 : T ≤ a ^ 2 + b ^ 2 + ((m - a) - (m - b)) * (b - a) + 4 * ((m - a) * (m - b))) :
    2 * p ^ 2 + T ≤ 2 * m ^ 2 := by
  have hm : 0 ≤ m := by linarith
  rcases le_total a (m / 2) with ha2 | ha2 <;> rcases le_total b (m / 2) with hb2 | hb2
  · rcases le_total b a with hba | hba
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hba), mul_nonneg ha (show 0 ≤ m - 2 * a by linarith)]
    · nlinarith [mul_nonneg hb (sub_nonneg.mpr hba), mul_nonneg hb (show 0 ≤ m - 2 * b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 5 * m - 4 * b by linarith) (sub_nonneg.mpr ha2),
      mul_nonneg (show 0 ≤ 2 * b - m by linarith) (show 0 ≤ 5 * m - 4 * b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 5 * m - 4 * a by linarith) (sub_nonneg.mpr hb2),
      mul_nonneg (show 0 ≤ 2 * a - m by linarith) (show 0 ≤ 5 * m - 4 * a by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ a + b - m by linarith) (show 0 ≤ 2 * m - (a + b) by linarith)]

theorem ar6eq (a b p T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ham : a ≤ 1) (hbm : b ≤ 1)
    (hpa : p ^ 2 ≤ (1 - a) ^ 2) (hpb : p ^ 2 ≤ (1 - b) ^ 2) (hpab : p ^ 2 ≤ (1 - a) * (1 - b))
    (t1 : T ≤ a ^ 2 + b ^ 2 + (a - b) * (b - a) + 4 * (a * b))
    (t2 : T ≤ a ^ 2 + b ^ 2 + ((1 - a) - b) * (b - a) + 4 * ((1 - a) * b))
    (t3 : T ≤ a ^ 2 + b ^ 2 + (a - (1 - b)) * (b - a) + 4 * (a * (1 - b)))
    (t4 : T ≤ a ^ 2 + b ^ 2 + ((1 - a) - (1 - b)) * (b - a) + 4 * ((1 - a) * (1 - b)))
    (hS : 2 * p ^ 2 + T = 2) :
    (a = 0 ∧ b = 0 ∧ p ^ 2 = 1) ∨ (a = 1 / 2 ∧ b = 1 / 2 ∧ p ^ 2 = 1 / 4) ∨
      (a = 1 ∧ b = 1 ∧ p = 0) := by
  have half : a = 1 / 2 → b = 1 / 2 → p ^ 2 = 1 / 4 := by
    intro h1 h2
    subst h1 h2
    apply le_antisymm <;> nlinarith
  rcases le_total a (1 / 2) with ha2 | ha2 <;> rcases le_total b (1 / 2) with hb2 | hb2
  · rcases le_total b a with hba | hba
    · have h1 : a * (1 - 2 * a) ≤ 0 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hba)]
      have h2 : 0 ≤ a * (1 - 2 * a) := mul_nonneg ha (by linarith)
      rcases mul_eq_zero.mp (le_antisymm h1 h2) with h3 | h3
      · have hb0 : b = 0 := by linarith
        subst h3 hb0
        left
        exact ⟨rfl, rfl, by apply le_antisymm <;> nlinarith⟩
      · have ha3 : a = 1 / 2 := by linarith
        have hb3 : b = 1 / 2 := by
          apply le_antisymm hb2
          subst ha3
          nlinarith
        right
        left
        exact ⟨ha3, hb3, half ha3 hb3⟩
    · have h1 : b * (1 - 2 * b) ≤ 0 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hba)]
      have h2 : 0 ≤ b * (1 - 2 * b) := mul_nonneg hb (by linarith)
      rcases mul_eq_zero.mp (le_antisymm h1 h2) with h3 | h3
      · have ha0 : a = 0 := by linarith
        subst h3 ha0
        left
        exact ⟨rfl, rfl, by apply le_antisymm <;> nlinarith⟩
      · have hb3 : b = 1 / 2 := by linarith
        have ha3 : a = 1 / 2 := by
          apply le_antisymm ha2
          subst hb3
          nlinarith
        right
        left
        exact ⟨ha3, hb3, half ha3 hb3⟩
  · have hb' : b ≤ 1 / 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith [mul_nonneg (show 0 ≤ 5 - 4 * b by linarith) (sub_nonneg.mpr ha2),
        mul_pos (show 0 < 2 * b - 1 by linarith) (show 0 < 5 - 4 * b by linarith)]
    have hb3 : b = 1 / 2 := le_antisymm hb' hb2
    have ha3 : a = 1 / 2 := by
      apply le_antisymm ha2
      subst hb3
      nlinarith
    right
    left
    exact ⟨ha3, hb3, half ha3 hb3⟩
  · have ha' : a ≤ 1 / 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith [mul_nonneg (show 0 ≤ 5 - 4 * a by linarith) (sub_nonneg.mpr hb2),
        mul_pos (show 0 < 2 * a - 1 by linarith) (show 0 < 5 - 4 * a by linarith)]
    have ha3 : a = 1 / 2 := le_antisymm ha' ha2
    have hb3 : b = 1 / 2 := by
      apply le_antisymm hb2
      subst ha3
      nlinarith
    right
    left
    exact ⟨ha3, hb3, half ha3 hb3⟩
  · by_cases h : a + b ≤ 1
    · right
      left
      have ha3 : a = 1 / 2 := by linarith
      have hb3 : b = 1 / 2 := by linarith
      exact ⟨ha3, hb3, half ha3 hb3⟩
    · rw [not_le] at h
      have hs : 2 ≤ a + b := by
        by_contra h2
        rw [not_le] at h2
        nlinarith [mul_pos (show 0 < a + b - 1 by linarith) (show 0 < 2 - (a + b) by linarith)]
      have ha3 : a = 1 := by linarith
      have hb3 : b = 1 := by linarith
      subst ha3 hb3
      right
      right
      refine ⟨rfl, rfl, ?_⟩
      have h0 : p ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg p)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h0

theorem box_sum (J : Finset (Fin 8)) (z : Fin 8 → ℝ) (k0 k1 : Fin 8) (h0 : k0 ∈ J) (h1 : k1 ∈ J)
    (h01 : k0 ≠ k1) (hs : ∑ k ∈ J, z k = 0) (n : ℕ) (hn : J.card = n + 2) (α β : ℝ)
    (hb : ∀ k ∈ J, k ≠ k0 → k ≠ k1 → z k ≤ α ∧ -β ≤ z k) :
    (-z k0 - z k1 ≤ n * α ∧ -(n * β) ≤ -z k0 - z k1) ∧
    ∀ k ∈ J, k ≠ k0 → k ≠ k1 → 0 ≤ (α - z k) * (z k + β) ∧
      (α - z k) * (z k + β) ≤ z k0 ^ 2 + z k1 ^ 2 + (α - β) * (-z k0 - z k1) + n * (α * β)
        - ∑ k ∈ J, z k ^ 2 := by
  have h1' : k1 ∈ J.erase k0 := Finset.mem_erase.mpr ⟨h01.symm, h1⟩
  have hR : ∀ k ∈ (J.erase k0).erase k1, z k ≤ α ∧ -β ≤ z k := by
    intro k hk
    have hk1 := Finset.mem_erase.mp hk
    have hk0 := Finset.mem_erase.mp hk1.2
    exact hb k hk0.2 hk0.1 hk1.1
  have hcard : ((J.erase k0).erase k1).card = n := by
    rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h0, hn]
    rfl
  have e1 : ∀ g : Fin 8 → ℝ, ∑ k ∈ J, g k = g k0 + g k1 + ∑ k ∈ (J.erase k0).erase k1, g k := by
    intro g
    rw [← Finset.add_sum_erase J g h0, ← Finset.add_sum_erase (J.erase k0) g h1']
    ring
  have es := e1 z
  have eq : ∑ k ∈ J, z k ^ 2 = z k0 ^ 2 + z k1 ^ 2 + ∑ k ∈ (J.erase k0).erase k1, z k ^ 2 :=
    e1 (fun k => z k ^ 2)
  have hsumR : ∑ k ∈ (J.erase k0).erase k1, z k = -z k0 - z k1 := by linarith
  have hg : ∑ k ∈ (J.erase k0).erase k1, (α - z k) * (z k + β) =
      (α - β) * (-z k0 - z k1) + n * (α * β) - ∑ k ∈ (J.erase k0).erase k1, z k ^ 2 := by
    rw [← hsumR, ← hcard, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hu : ∑ k ∈ (J.erase k0).erase k1, z k ≤ n * α := by
    have := Finset.sum_le_sum (s := (J.erase k0).erase k1) (f := z) (g := fun _ => α)
      fun k hk => (hR k hk).1
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    exact this
  have hl : n * (-β) ≤ ∑ k ∈ (J.erase k0).erase k1, z k := by
    have := Finset.sum_le_sum (s := (J.erase k0).erase k1) (f := fun _ => -β) (g := z)
      fun k hk => (hR k hk).2
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    exact this
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro k hkJ hk0 hk1
  have hkR : k ∈ (J.erase k0).erase k1 :=
    Finset.mem_erase.mpr ⟨hk1, Finset.mem_erase.mpr ⟨hk0, hkJ⟩⟩
  have hnn : ∀ i ∈ (J.erase k0).erase k1, 0 ≤ (α - z i) * (z i + β) := fun i hi =>
    mul_nonneg (by linarith [(hR i hi).1]) (by linarith [(hR i hi).2])
  refine ⟨hnn k hkR, ?_⟩
  have := Finset.single_le_sum hnn hkR
  rw [hg] at this
  linarith

/-- the shape of a root of E7, for a function -/
def IsRootF (f : Fin 8 → ℝ) : Prop :=
  (∃ i j : Fin 8, i ≠ j ∧
      ∀ k, f k = (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) ∨
    (∀ k, f k = 1 / 2 ∨ f k = -(1 / 2))

set_option maxHeartbeats 1600000 in
theorem d7_core (f : Fin 8 → ℝ) (hV : ∑ k, f k = 0) (m : ℝ)
    (hp : ∀ i j, i ≠ j → |f i + f j| ≤ m) :
    ∑ k, f k ^ 2 ≤ 2 * m ^ 2 ∧ (m = 1 → ∑ k, f k ^ 2 = 2 → IsRootF f) := by
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  obtain ⟨k1, -, hk1⟩ := Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have hmax : ∀ k, f k ≤ f k0 := fun k => hk0 k (Finset.mem_univ k)
  have hmin : ∀ k, f k1 ≤ f k := fun k => hk1 k (Finset.mem_univ k)
  have ha : 0 ≤ f k0 := by
    have h8 : ∑ k : Fin 8, f k ≤ ∑ _k : Fin 8, f k0 := Finset.sum_le_sum fun k _ => hmax k
    rw [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
    push_cast at h8
    linarith
  have hb : 0 ≤ -f k1 := by
    have h8 : ∑ _k : Fin 8, f k1 ≤ ∑ k : Fin 8, f k := Finset.sum_le_sum fun k _ => hmin k
    rw [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
    push_cast at h8
    linarith
  by_cases hk : k0 = k1
  · subst hk
    have hall : ∀ k, f k = 0 := fun k => by linarith [hmax k, hmin k]
    have hz : ∑ k, f k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k]; norm_num
    refine ⟨by rw [hz]; positivity, fun _ h2 => ?_⟩
    rw [hz] at h2
    norm_num at h2
  · have hp0 : ∀ k, k ≠ k0 → f k ≤ m - f k0 := fun k hk' => by
      have := (abs_le.mp (hp k0 k (Ne.symm hk'))).2
      linarith
    have hp1 : ∀ k, k ≠ k1 → -(m + f k1) ≤ f k := fun k hk' => by
      have := (abs_le.mp (hp k1 k (Ne.symm hk'))).1
      linarith
    obtain ⟨k2, h20, h21⟩ : ∃ k, k ≠ k0 ∧ k ≠ k1 :=
      (by decide : ∀ a b : Fin 8, ∃ k, k ≠ a ∧ k ≠ b) k0 k1
    have hcard : (Finset.univ : Finset (Fin 8)).card = 6 + 2 := by simp
    have B := fun (α β : ℝ) (hb' : ∀ k ∈ Finset.univ, k ≠ k0 → k ≠ k1 → f k ≤ α ∧ -β ≤ f k) =>
      box_sum Finset.univ f k0 k1 (Finset.mem_univ _) (Finset.mem_univ _) hk hV 6 hcard α β hb'
    obtain ⟨-, C1⟩ := B (f k0) (-f k1) (fun k _ _ _ => ⟨hmax k, by linarith [hmin k]⟩)
    obtain ⟨⟨u2, -⟩, C2⟩ := B (m - f k0) (-f k1) (fun k _ h0 _ => ⟨hp0 k h0, by linarith [hmin k]⟩)
    obtain ⟨⟨-, l3⟩, C3⟩ := B (f k0) (m + f k1) (fun k _ _ h1 => ⟨hmax k, hp1 k h1⟩)
    obtain ⟨-, C4⟩ := B (m - f k0) (m + f k1) (fun k _ h0 h1 => ⟨hp0 k h0, hp1 k h1⟩)
    simp only [Nat.cast_ofNat] at C1 C2 C3 C4 u2 l3
    have q1 := C1 k2 (Finset.mem_univ _) h20 h21
    have q2 := C2 k2 (Finset.mem_univ _) h20 h21
    have q3 := C3 k2 (Finset.mem_univ _) h20 h21
    have q4 := C4 k2 (Finset.mem_univ _) h20 h21
    have hab : f k0 + -f k1 ≤ 2 * m := by linarith [hp0 k2 h20, hp1 k2 h21]
    have hd := abs_le.mp (hp k0 k1 hk)
    have s1 : ∑ k, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2 + (f k0 - -f k1) * (-f k1 - f k0)
        + 6 * (f k0 * -f k1) := by linarith [q1.1, q1.2]
    have s2 : ∑ k, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2 + ((m - f k0) - -f k1) * (-f k1 - f k0)
        + 6 * ((m - f k0) * -f k1) := by linarith [q2.1, q2.2]
    have s3 : ∑ k, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2 + (f k0 - (m - -f k1)) * (-f k1 - f k0)
        + 6 * (f k0 * (m - -f k1)) := by linarith [q3.1, q3.2]
    have s4 : ∑ k, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2
        + ((m - f k0) - (m - -f k1)) * (-f k1 - f k0)
        + 6 * ((m - f k0) * (m - -f k1)) := by linarith [q4.1, q4.2]
    refine ⟨ar7 (f k0) (-f k1) m _ ha hb hab (by linarith) (by linarith) (by linarith)
      (by linarith) s1 s2 s3 s4, fun hm hS => ?_⟩
    subst hm
    rw [hS] at s1 s2 s3 s4
    rcases ar7eq (f k0) (-f k1) ha hb (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) s1 s2 s3 s4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e2' : f k1 = -(1 / 2) := by linarith
      right
      intro k
      by_cases h0 : k = k0
      · left
        rw [h0]
        exact e1
      by_cases h1 : k = k1
      · right
        rw [h1]
        exact e2'
      obtain ⟨p1, p2⟩ := C1 k (Finset.mem_univ k) h0 h1
      rw [e1, e2'] at p1 p2
      rw [hS] at p2
      have hz : (1 / 2 - f k) * (f k + 1 / 2) = 0 :=
        le_antisymm (by linarith) (by linarith)
      rcases mul_eq_zero.mp hz with h | h
      · left
        linarith
      · right
        linarith
    · have e2' : f k1 = -1 := by linarith
      left
      refine ⟨k0, k1, hk, fun k => ?_⟩
      by_cases h0 : k = k0
      · rw [h0, if_pos rfl, if_neg hk, e1]
        norm_num
      by_cases h1 : k = k1
      · rw [h1, if_neg (Ne.symm hk), if_pos rfl, e2']
        norm_num
      obtain ⟨p1, -⟩ := C4 k (Finset.mem_univ k) h0 h1
      rw [e1, e2'] at p1
      have h2 : f k ^ 2 ≤ 0 := by nlinarith
      have h3 : f k = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h2 (sq_nonneg _))
      rw [if_neg h0, if_neg h1, h3]
      norm_num

/-- the coordinates `2, ..., 7` -/
def J6 : Finset (Fin 8) := {2, 3, 4, 5, 6, 7}

theorem int01 (f : Fin 8 → ℝ) (hall : ∀ k ∈ J6, f k = 0) (h01 : f 0 + f 1 = 0)
    (hp2 : f 0 ^ 2 = 1) : IsRootF f := by
  have hJm : ∀ k : Fin 8, k ∈ J6 ↔ k ≠ 0 ∧ k ≠ 1 := by decide
  have h : (f 0 - 1) * (f 0 + 1) = 0 := by nlinarith
  left
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨0, 1, by decide, fun k => ?_⟩
    by_cases h0 : k = 0
    · rw [h0, if_pos rfl, if_neg (by decide)]
      linarith
    by_cases h1 : k = 1
    · rw [h1, if_neg (by decide), if_pos rfl]
      linarith
    rw [if_neg h0, if_neg h1, hall k ((hJm k).mpr ⟨h0, h1⟩)]
    norm_num
  · refine ⟨1, 0, by decide, fun k => ?_⟩
    by_cases h0 : k = 0
    · rw [h0, if_neg (by decide), if_pos rfl]
      linarith
    by_cases h1 : k = 1
    · rw [h1, if_pos rfl, if_neg (by decide)]
      linarith
    rw [if_neg h1, if_neg h0, hall k ((hJm k).mpr ⟨h0, h1⟩)]
    norm_num

set_option maxHeartbeats 1600000 in
theorem d6_core (f : Fin 8 → ℝ) (hV : ∑ k, f k = 0) (h01 : f 0 + f 1 = 0) (m : ℝ)
    (hp : ∀ i j, i ≠ j → i ∈ J6 ∨ j ∈ J6 → |f i + f j| ≤ m) :
    ∑ k, f k ^ 2 ≤ 2 * m ^ 2 ∧ (m = 1 → ∑ k, f k ^ 2 = 2 → IsRootF f) := by
  have hJ : ∀ g : Fin 8 → ℝ, ∑ k ∈ J6, g k = g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
    intro g
    simp [J6]
    ring
  have hJm : ∀ k : Fin 8, k ∈ J6 ↔ k ≠ 0 ∧ k ≠ 1 := by decide
  have hU : ∀ g : Fin 8 → ℝ, ∑ k, g k = g 0 + g 1 + ∑ k ∈ J6, g k := by
    intro g
    rw [hJ, Fin.sum_univ_eight]
    ring
  have hsJ : ∑ k ∈ J6, f k = 0 := by
    have := hU f
    linarith
  have e1 : f 1 = -f 0 := by linarith
  have hS : ∑ k, f k ^ 2 = 2 * f 0 ^ 2 + ∑ k ∈ J6, f k ^ 2 := by
    have h : ∑ k, f k ^ 2 = f 0 ^ 2 + f 1 ^ 2 + ∑ k ∈ J6, f k ^ 2 := hU (fun k => f k ^ 2)
    rw [h, e1]
    ring
  obtain ⟨k0, hk0J, hk0⟩ := Finset.exists_max_image J6 f ⟨2, by decide⟩
  obtain ⟨k1, hk1J, hk1⟩ := Finset.exists_min_image J6 f ⟨2, by decide⟩
  have hc6 : J6.card = 6 := by decide
  have ha : 0 ≤ f k0 := by
    have h8 := Finset.sum_le_sum (s := J6) (f := f) (g := fun _ => f k0) fun k hk => hk0 k hk
    rw [hsJ, Finset.sum_const, hc6, nsmul_eq_mul] at h8
    push_cast at h8
    linarith
  have hb : 0 ≤ -f k1 := by
    have h8 := Finset.sum_le_sum (s := J6) (f := fun _ => f k1) (g := f) fun k hk => hk1 k hk
    rw [hsJ, Finset.sum_const, hc6, nsmul_eq_mul] at h8
    push_cast at h8
    linarith
  have hq0 : ∀ k ∈ J6, |f 0 + f k| ≤ m := fun k hk =>
    hp 0 k (Ne.symm ((hJm k).mp hk).1) (Or.inr hk)
  have hq1 : ∀ k ∈ J6, |f 1 + f k| ≤ m := fun k hk =>
    hp 1 k (Ne.symm ((hJm k).mp hk).2) (Or.inr hk)
  have a0 := abs_le.mp (hq0 k0 hk0J)
  have a1 := abs_le.mp (hq1 k0 hk0J)
  have b0 := abs_le.mp (hq0 k1 hk1J)
  have b1 := abs_le.mp (hq1 k1 hk1J)
  rw [e1] at a1 b1
  have ham : f k0 ≤ m := by linarith
  have hbm : -f k1 ≤ m := by linarith
  have hA : |f 0| ≤ m - f k0 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hB : |f 0| ≤ m - -f k1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpa : f 0 ^ 2 ≤ (m - f k0) ^ 2 := by
    rw [← sq_abs (f 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hpb : f 0 ^ 2 ≤ (m - -f k1) ^ 2 := by
    rw [← sq_abs (f 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hpab : f 0 ^ 2 ≤ (m - f k0) * (m - -f k1) := by
    rw [← sq_abs (f 0), sq]
    exact mul_le_mul hA hB (abs_nonneg _) (by linarith)
  by_cases hk : k0 = k1
  · subst hk
    have hall : ∀ k ∈ J6, f k = 0 := fun k hkJ => by linarith [hk0 k hkJ, hk1 k hkJ]
    have hz : ∑ k ∈ J6, f k ^ 2 = 0 := Finset.sum_eq_zero fun k hkJ => by
      rw [hall k hkJ]
      norm_num
    have hk00 : f k0 = 0 := hall k0 hk0J
    rw [hk00] at hpa
    refine ⟨by rw [hS, hz]; nlinarith, fun hm h2 => ?_⟩
    subst hm
    rw [hS, hz] at h2
    exact int01 f hall h01 (by nlinarith)
  · have hp0 : ∀ k ∈ J6, k ≠ k0 → f k ≤ m - f k0 := fun k hkJ hk' => by
      have := (abs_le.mp (hp k0 k (Ne.symm hk') (Or.inl hk0J))).2
      linarith
    have hp1 : ∀ k ∈ J6, k ≠ k1 → -(m + f k1) ≤ f k := fun k hkJ hk' => by
      have := (abs_le.mp (hp k1 k (Ne.symm hk') (Or.inl hk1J))).1
      linarith
    obtain ⟨k2, h2J, h20, h21⟩ : ∃ k ∈ J6, k ≠ k0 ∧ k ≠ k1 :=
      (by decide : ∀ a b : Fin 8, ∃ k ∈ J6, k ≠ a ∧ k ≠ b) k0 k1
    have hcard : J6.card = 4 + 2 := by decide
    have B := fun (α β : ℝ) (hb' : ∀ k ∈ J6, k ≠ k0 → k ≠ k1 → f k ≤ α ∧ -β ≤ f k) =>
      box_sum J6 f k0 k1 hk0J hk1J hk hsJ 4 hcard α β hb'
    obtain ⟨-, C1⟩ := B (f k0) (-f k1) (fun k hkJ _ _ => ⟨hk0 k hkJ, by linarith [hk1 k hkJ]⟩)
    obtain ⟨-, C2⟩ := B (m - f k0) (-f k1)
      (fun k hkJ h0 _ => ⟨hp0 k hkJ h0, by linarith [hk1 k hkJ]⟩)
    obtain ⟨-, C3⟩ := B (f k0) (m + f k1) (fun k hkJ _ h1 => ⟨hk0 k hkJ, hp1 k hkJ h1⟩)
    obtain ⟨-, C4⟩ := B (m - f k0) (m + f k1) (fun k hkJ h0 h1 => ⟨hp0 k hkJ h0, hp1 k hkJ h1⟩)
    simp only [Nat.cast_ofNat] at C1 C2 C3 C4
    have q1 := C1 k2 h2J h20 h21
    have q2 := C2 k2 h2J h20 h21
    have q3 := C3 k2 h2J h20 h21
    have q4 := C4 k2 h2J h20 h21
    have t1 : ∑ k ∈ J6, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2 + (f k0 - -f k1) * (-f k1 - f k0)
        + 4 * (f k0 * -f k1) := by linarith [q1.1, q1.2]
    have t2 : ∑ k ∈ J6, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2
        + ((m - f k0) - -f k1) * (-f k1 - f k0)
        + 4 * ((m - f k0) * -f k1) := by linarith [q2.1, q2.2]
    have t3 : ∑ k ∈ J6, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2 + (f k0 - (m - -f k1)) * (-f k1 - f k0)
        + 4 * (f k0 * (m - -f k1)) := by linarith [q3.1, q3.2]
    have t4 : ∑ k ∈ J6, f k ^ 2 ≤ f k0 ^ 2 + (-f k1) ^ 2
        + ((m - f k0) - (m - -f k1)) * (-f k1 - f k0)
        + 4 * ((m - f k0) * (m - -f k1)) := by linarith [q4.1, q4.2]
    refine ⟨by rw [hS]; exact ar6 (f k0) (-f k1) m (f 0) _ ha hb ham hbm hpa hpb hpab t1 t2 t3 t4,
      fun hm h2 => ?_⟩
    subst hm
    rw [hS] at h2
    rcases ar6eq (f k0) (-f k1) (f 0) _ ha hb ham hbm hpa hpb hpab t1 t2 t3 t4 h2 with
      ⟨e2, e3, e4⟩ | ⟨e2, e3, e4⟩ | ⟨e2, e3, e4⟩
    · have e3' : f k1 = 0 := by linarith
      refine int01 f (fun k hkJ => ?_) h01 e4
      by_cases h0 : k = k0
      · rw [h0]
        exact e2
      by_cases h1 : k = k1
      · rw [h1]
        exact e3'
      obtain ⟨p1, -⟩ := C1 k hkJ h0 h1
      rw [e2, e3'] at p1
      have h3 : f k ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h3 (sq_nonneg _))
    · have e3' : f k1 = -(1 / 2) := by linarith
      have hf0 : f 0 = 1 / 2 ∨ f 0 = -(1 / 2) := by
        have h : (f 0 - 1 / 2) * (f 0 + 1 / 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp h with h | h
        · left
          linarith
        · right
          linarith
      right
      intro k
      by_cases hk0' : k = 0
      · rw [hk0']
        exact hf0
      by_cases hk1' : k = 1
      · rw [hk1', e1]
        rcases hf0 with h | h
        · right
          linarith
        · left
          linarith
      have hkJ : k ∈ J6 := (hJm k).mpr ⟨hk0', hk1'⟩
      by_cases h0 : k = k0
      · left
        rw [h0]
        exact e2
      by_cases h1 : k = k1
      · right
        rw [h1]
        exact e3'
      obtain ⟨p1, p2⟩ := C1 k hkJ h0 h1
      rw [e2, e3'] at p1 p2
      have hT : ∑ k ∈ J6, f k ^ 2 = 3 / 2 := by linarith
      rw [hT] at p2
      have hz : (1 / 2 - f k) * (f k + 1 / 2) = 0 :=
        le_antisymm (by linarith) (by linarith)
      rcases mul_eq_zero.mp hz with h | h
      · left
        linarith
      · right
        linarith
    · have e3' : f k1 = -1 := by linarith
      left
      refine ⟨k0, k1, hk, fun k => ?_⟩
      by_cases h0 : k = k0
      · rw [h0, if_pos rfl, if_neg hk, e2]
        norm_num
      by_cases h1 : k = k1
      · rw [h1, if_neg (Ne.symm hk), if_pos rfl, e3']
        norm_num
      have h3 : f k = 0 := by
        by_cases hkJ : k ∈ J6
        · obtain ⟨p1, -⟩ := C4 k hkJ h0 h1
          rw [e2, e3'] at p1
          have h2' : f k ^ 2 ≤ 0 := by nlinarith
          exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h2' (sq_nonneg _))
        · have hk01 : k = 0 ∨ k = 1 := by
            by_contra hc
            rw [not_or] at hc
            exact hkJ ((hJm k).mpr hc)
          rcases hk01 with h | h
          · rw [h]
            exact e4
          · rw [h, e1, e4]
            norm_num
      rw [if_neg h0, if_neg h1, h3]
      norm_num

def Vf7 (f : Fin 8 → ℝ) : Prop := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 = 0
def Vf6 (f : Fin 8 → ℝ) : Prop := Vf7 f ∧ f 0 + f 1 = 0

theorem vf7_iff (f : Fin 8 → ℝ) : Vf7 f ↔ ∑ k, f k = 0 := by
  rw [Fin.sum_univ_eight]
  rfl
theorem dr_sum (y x : Fin 8 → ℝ) : dr y x = ∑ k, y k * x k := by
  rw [Fin.sum_univ_eight]
  rfl
theorem vf7_smul (c : ℝ) (f : Fin 8 → ℝ) (h : Vf7 f) : Vf7 (fun k => c * f k) := by
  simp only [Vf7] at h ⊢
  linear_combination c * h
theorem vf6_smul (c : ℝ) (f : Fin 8 → ℝ) (h : Vf6 f) : Vf6 (fun k => c * f k) := by
  refine ⟨vf7_smul c f h.1, ?_⟩
  have := h.2
  simp only
  linear_combination c * this

theorem sq_sum_eq (x : E) (h : ‖x‖ ^ 2 = 2) : ∑ k, x k ^ 2 = 2 := by
  rw [Fin.sum_univ_eight]
  rw [norm_nsq] at h
  exact h

theorem half_vf {Vf : (Fin 8 → ℝ) → Prop}
    (hVs : ∀ (c : ℝ) (f : Fin 8 → ℝ), Vf f → Vf (fun k => c * f k)) (r : E) (u : Fin 8 → ℤ)
    (h : ∀ k, r k = (u k : ℝ) / 2) (hv : Vf (cst u)) : Vf (fun k => r k) := by
  have e : (fun k => r k) = fun k => (1 / 2 : ℝ) * cst u k := funext fun k => by
    rw [h k]
    simp only [cst]
    ring
  rw [e]
  exact hVs _ _ hv

theorem dual_side {L : List (Fin 8 → ℤ)} {Vf : (Fin 8 → ℝ) → Prop} {κ α : ℝ}
    (D : RootData L Vf κ α) (lam ν : ℝ) (R : Set E)
    (hR1 : ∀ r ∈ R, ∃ u ∈ L, ∀ k, r k = (u k : ℝ) / 2)
    (hR2 : ∀ u ∈ L, mk (fun k => (u k : ℝ) / 2) ∈ R)
    (w0 : Fin 8 → ℤ) (hw0 : w0 ∈ L)
    (hVs : ∀ (c : ℝ) (f : Fin 8 → ℝ), Vf f → Vf (fun k => c * f k))
    (hlam : 0 < lam) (hlamν : lam ^ 2 * ν = 2) (hν : 2 * ν < 4)
    (hcov : ∀ y ∈ SphOf Vf, ∃ v ∈ DualOf Vf ν R, 1 ≤ inner ℝ y v)
    (hchar : ∀ x ∈ SphOf Vf, (∀ v ∈ DualOf Vf ν R, inner ℝ x v ≤ 1) → x ∈ R) :
    Farthest (SphOf Vf) (scaled lam (DualOf Vf ν R)) = R := by
  have hRS : R ⊆ SphOf Vf := by
    intro r hr
    obtain ⟨u, hu, h⟩ := hR1 r hr
    exact ⟨half_vf hVs r u h (D.vmem u hu), norm_half r u h (D.facts u hu).2.1⟩
  have hRn : ∀ r ∈ R, ‖r‖ ^ 2 = 2 := fun r hr => (hRS hr).2
  apply farthest_eq (SphOf Vf) (scaled lam (DualOf Vf ν R)) R lam
  · exact fun x hx => hx.2
  · exact fun a ha => (smul_sphere hVs hlamν ha).2
  · exact ⟨_, hR2 w0 hw0⟩
  · exact hRS
  · intro y hy
    obtain ⟨v, hv, h1⟩ := hcov y hy
    refine ⟨lam • v, ⟨v, hv, rfl⟩, ?_⟩
    rw [real_inner_smul_right]
    nlinarith
  · rintro h hh _ ⟨v, hv, rfl⟩
    rw [real_inner_smul_right, real_inner_comm]
    have := dual_le_one hν hRn hv hh
    nlinarith
  · intro x hx hall
    apply hchar x hx
    intro v hv
    have := hall (lam • v) ⟨v, hv, rfl⟩
    rw [real_inner_smul_right] at this
    by_contra hc
    rw [not_le] at hc
    nlinarith

noncomputable def wf (i j : Fin 8) (σ : ℝ) : Fin 8 → ℝ :=
  fun k => σ * ((if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) - 1 / 4)
noncomputable def wv (i j : Fin 8) (σ : ℝ) : E := mk (wf i j σ)

theorem wv_fun (i j : Fin 8) (σ : ℝ) : (fun k => (wv i j σ) k) = wf i j σ :=
  funext fun k => mk_coord _ k

theorem ite_sum (i : Fin 8) (y : Fin 8 → ℝ) :
    ∑ k, y k * (if k = i then (1 : ℝ) else 0) = y i := by
  simp

theorem ite_sum1 (i : Fin 8) : ∑ k : Fin 8, (if k = i then (1 : ℝ) else 0) = 1 := by
  simp

theorem wf_dr (i j : Fin 8) (σ : ℝ) (y : Fin 8 → ℝ) (hy : Vf7 y) :
    dr y (wf i j σ) = σ * (y i + y j) := by
  rw [dr_sum]
  have h : ∀ k, y k * wf i j σ k = σ * (y k * (if k = i then (1 : ℝ) else 0))
      + σ * (y k * (if k = j then (1 : ℝ) else 0)) + (-(σ / 4)) * y k := fun k => by
    simp only [wf]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ite_sum, (vf7_iff y).mp hy]
  ring

theorem wv_inner (i j : Fin 8) (σ : ℝ) (y : E) (hy : Vf7 (fun k => y k)) :
    inner ℝ y (wv i j σ) = σ * (y i + y j) := by
  rw [inner_dr, wv_fun]
  exact wf_dr i j σ _ hy

theorem wv_sum (i j : Fin 8) (σ : ℝ) : Vf7 (fun k => (wv i j σ) k) := by
  rw [wv_fun, vf7_iff]
  have h : ∀ k, wf i j σ k = σ * (if k = i then (1 : ℝ) else 0)
      + σ * (if k = j then (1 : ℝ) else 0) + (-(σ / 4)) := fun k => by
    simp only [wf]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ite_sum1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem wv_norm (i j : Fin 8) (hij : i ≠ j) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖wv i j σ‖ ^ 2 = 3 / 2 := by
  rw [← real_inner_self_eq_norm_sq, wv_inner i j σ _ (wv_sum i j σ)]
  have e1 : (wv i j σ) i = σ * (1 + 0 - 1 / 4) := by
    rw [wv, mk_coord]
    simp [wf, hij]
  have e2 : (wv i j σ) j = σ * (0 + 1 - 1 / 4) := by
    rw [wv, mk_coord]
    simp [wf, Ne.symm hij]
  rw [e1, e2]
  linear_combination (3 / 2) * hσ

theorem root_vf7 (r : E) (hr : r ∈ E7roots) : Vf7 (fun k => r k) := by
  rw [vf7_iff]
  rcases hr with ⟨a, b, -, h⟩ | ⟨-, h⟩
  · simp only [h, Finset.sum_sub_distrib, ite_sum1]
    norm_num
  · exact h

theorem wv_mem (i j : Fin 8) (hij : i ≠ j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    wv i j (s : ℝ) ∈ DualOf Vf7 (3 / 2) E7roots := by
  have hs2 : ((s : ℤ) : ℝ) ^ 2 = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  refine ⟨wv_sum i j _, wv_norm i j hij _ hs2, fun r hr => ?_⟩
  rw [real_inner_comm, wv_inner i j _ r (root_vf7 r hr)]
  rcases hr with ⟨a, b, -, h⟩ | ⟨h, -⟩
  · refine ⟨s * (((if i = a then 1 else 0) - (if i = b then 1 else 0))
      + ((if j = a then 1 else 0) - (if j = b then 1 else 0))), ?_⟩
    rw [h i, h j]
    push_cast
    ring
  · rcases h i with h1 | h1 <;> rcases h j with h2 | h2
    · exact ⟨s, by rw [h1, h2]; ring⟩
    · exact ⟨0, by rw [h1, h2]; push_cast; ring⟩
    · exact ⟨0, by rw [h1, h2]; push_cast; ring⟩
    · exact ⟨-s, by rw [h1, h2]; push_cast; ring⟩

theorem cov_core (f : Fin 8 → ℝ) (P : Fin 8 → Fin 8 → Prop) [DecidableRel P] (i0 j0 : Fin 8)
    (h0 : P i0 j0)
    (core : ∀ m : ℝ, (∀ i j, P i j → |f i + f j| ≤ m) → ∑ k, f k ^ 2 ≤ 2 * m ^ 2)
    (hS : ∑ k, f k ^ 2 = 2) : ∃ i j, P i j ∧ 1 ≤ |f i + f j| := by
  obtain ⟨p, hp, hmax⟩ := (Finset.univ.filter fun p : Fin 8 × Fin 8 => P p.1 p.2).exists_max_image
    (fun p => |f p.1 + f p.2|) ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  by_contra hc
  rw [not_le] at hc
  have := core _ (fun i j hij => hmax (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  nlinarith [abs_nonneg (f p.1 + f p.2)]

theorem pair7 (x : E) (hx : Vf7 (fun k => x k)) (i j : Fin 8) (hij : i ≠ j) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    ∃ v ∈ DualOf Vf7 (3 / 2) E7roots, inner ℝ x v = (s : ℝ) * (x i + x j) :=
  ⟨_, wv_mem i j hij s hs, wv_inner i j _ x hx⟩

theorem cov7 (y : E) (hy : y ∈ SphOf Vf7) :
    ∃ v ∈ DualOf Vf7 (3 / 2) E7roots, 1 ≤ inner ℝ y v := by
  obtain ⟨i, j, hij, h⟩ := cov_core (fun k => y k) (fun i j => i ≠ j) 0 1 (by decide)
    (fun m hm => (d7_core (fun k => y k) ((vf7_iff _).mp hy.1) m hm).1) (sq_sum_eq y hy.2)
  rcases le_abs.mp h with h1 | h1
  · obtain ⟨v, hv, e⟩ := pair7 y hy.1 i j hij 1 (Or.inl rfl)
    refine ⟨v, hv, ?_⟩
    rw [e]
    push_cast
    linarith
  · obtain ⟨v, hv, e⟩ := pair7 y hy.1 i j hij (-1) (Or.inr rfl)
    refine ⟨v, hv, ?_⟩
    rw [e]
    push_cast
    linarith

theorem char7 (x : E) (hx : x ∈ SphOf Vf7)
    (h : ∀ v ∈ DualOf Vf7 (3 / 2) E7roots, inner ℝ x v ≤ 1) : x ∈ E7roots := by
  have hp : ∀ i j : Fin 8, i ≠ j → |x i + x j| ≤ 1 := by
    intro i j hij
    obtain ⟨v1, hv1, e1⟩ := pair7 x hx.1 i j hij 1 (Or.inl rfl)
    obtain ⟨v2, hv2, e2⟩ := pair7 x hx.1 i j hij (-1) (Or.inr rfl)
    have h1 := h v1 hv1
    have h2 := h v2 hv2
    rw [e1] at h1
    rw [e2] at h2
    push_cast at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases (d7_core (fun k => x k) ((vf7_iff _).mp hx.1) 1 hp).2 rfl (sq_sum_eq x hx.2) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, (vf7_iff _).mp hx.1⟩

theorem proj6 (w : E) (hw : w ∈ DualOf Vf7 (3 / 2) E7roots) (t : ℝ) (ht : w 0 + w 1 = t)
    (ht2 : t ^ 2 = 1 / 4) :
    (w - (2 / 3 * t) • wv 0 1 1) ∈ DualOf Vf6 (4 / 3) E6roots ∧
      ∀ x : E, Vf6 (fun k => x k) → inner ℝ x (w - (2 / 3 * t) • wv 0 1 1) = inner ℝ x w := by
  have hv0 : wv 0 1 1 ∈ DualOf Vf7 (3 / 2) E7roots := by
    have := wv_mem 0 1 (by decide) 1 (Or.inl rfl)
    rwa [Int.cast_one] at this
  have i0 : inner ℝ w (wv 0 1 1) = t := by
    rw [wv_inner 0 1 1 w hw.1, one_mul, ht]
  have hv01 : (wv 0 1 1) 0 + (wv 0 1 1) 1 = 3 / 2 := by
    have := wv_inner 0 1 1 (wv 0 1 1) hv0.1
    rw [real_inner_self_eq_norm_sq, hv0.2.1, one_mul] at this
    linarith
  have hc : ∀ k, (w - (2 / 3 * t) • wv 0 1 1) k = w k - 2 / 3 * t * (wv 0 1 1) k := fun k => by
    simp
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have a := hw.1
    have b := hv0.1
    simp only [Vf7] at a b ⊢
    simp only [hc]
    linear_combination a - (2 / 3 * t) * b
  · simp only [hc]
    linear_combination ht - (2 / 3 * t) * hv01
  · rw [norm_sub_sq_real, real_inner_smul_right, i0, norm_smul, mul_pow, hw.2.1, hv0.2.1,
      Real.norm_eq_abs, sq_abs]
    linear_combination (-2 / 3) * ht2
  · rintro r ⟨hr7, hr01⟩
    obtain ⟨n, hn⟩ := hw.2.2 r hr7
    refine ⟨n, ?_⟩
    rw [inner_sub_left, real_inner_smul_left, hn, real_inner_comm r (wv 0 1 1),
      wv_inner 0 1 1 r (root_vf7 r hr7), hr01]
    ring
  · intro x hx
    rw [inner_sub_right, real_inner_smul_right, wv_inner 0 1 1 x hx.1, hx.2]
    ring

theorem aJ (i : Fin 8) : ((if (0 : Fin 8) = i then (1 : ℝ) else 0)
    + (if (1 : Fin 8) = i then (1 : ℝ) else 0)) = if i ∈ J6 then 0 else 1 := by
  fin_cases i <;> simp [J6]

theorem tval (i j : Fin 8) (σ : ℝ) (hσ : σ ^ 2 = 1) (hJ : i ∈ J6 ∨ j ∈ J6) :
    (wf i j σ 0 + wf i j σ 1) ^ 2 = 1 / 4 := by
  have e : wf i j σ 0 + wf i j σ 1 = σ * (((if (0 : Fin 8) = i then (1 : ℝ) else 0)
      + (if (1 : Fin 8) = i then (1 : ℝ) else 0)) + ((if (0 : Fin 8) = j then (1 : ℝ) else 0)
      + (if (1 : Fin 8) = j then (1 : ℝ) else 0)) - 1 / 2) := by
    simp only [wf]
    ring
  rw [e, aJ i, aJ j]
  by_cases hi : i ∈ J6 <;> by_cases hj : j ∈ J6
  · rw [if_pos hi, if_pos hj]
    linear_combination (1 / 4) * hσ
  · rw [if_pos hi, if_neg hj]
    linear_combination (1 / 4) * hσ
  · rw [if_neg hi, if_pos hj]
    linear_combination (1 / 4) * hσ
  · rcases hJ with h | h
    · exact absurd h hi
    · exact absurd h hj

theorem pair6 (x : E) (hx : Vf6 (fun k => x k)) (i j : Fin 8) (hij : i ≠ j)
    (hJ : i ∈ J6 ∨ j ∈ J6) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ v ∈ DualOf Vf6 (4 / 3) E6roots, inner ℝ x v = (s : ℝ) * (x i + x j) := by
  have hs2 : ((s : ℤ) : ℝ) ^ 2 = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have ht : (wv i j (s : ℝ)) 0 + (wv i j (s : ℝ)) 1 = wf i j s 0 + wf i j s 1 := by
    rw [wv, mk_coord, mk_coord]
  obtain ⟨hq, hq2⟩ := proj6 _ (wv_mem i j hij s hs) _ ht (tval i j _ hs2 hJ)
  exact ⟨_, hq, by rw [hq2 x hx, wv_inner i j _ x hx.1]⟩

theorem cov6 (y : E) (hy : y ∈ SphOf Vf6) :
    ∃ v ∈ DualOf Vf6 (4 / 3) E6roots, 1 ≤ inner ℝ y v := by
  obtain ⟨i, j, ⟨hij, hJ⟩, h⟩ := cov_core (fun k => y k)
    (fun i j => i ≠ j ∧ (i ∈ J6 ∨ j ∈ J6)) 0 2 (by decide)
    (fun m hm => (d6_core (fun k => y k) ((vf7_iff _).mp hy.1.1) hy.1.2 m
      (fun i j h1 h2 => hm i j ⟨h1, h2⟩)).1) (sq_sum_eq y hy.2)
  rcases le_abs.mp h with h1 | h1
  · obtain ⟨v, hv, e⟩ := pair6 y hy.1 i j hij hJ 1 (Or.inl rfl)
    refine ⟨v, hv, ?_⟩
    rw [e]
    push_cast
    linarith
  · obtain ⟨v, hv, e⟩ := pair6 y hy.1 i j hij hJ (-1) (Or.inr rfl)
    refine ⟨v, hv, ?_⟩
    rw [e]
    push_cast
    linarith

theorem char6 (x : E) (hx : x ∈ SphOf Vf6)
    (h : ∀ v ∈ DualOf Vf6 (4 / 3) E6roots, inner ℝ x v ≤ 1) : x ∈ E6roots := by
  have hp : ∀ i j : Fin 8, i ≠ j → i ∈ J6 ∨ j ∈ J6 → |x i + x j| ≤ 1 := by
    intro i j hij hJ
    obtain ⟨v1, hv1, e1⟩ := pair6 x hx.1 i j hij hJ 1 (Or.inl rfl)
    obtain ⟨v2, hv2, e2⟩ := pair6 x hx.1 i j hij hJ (-1) (Or.inr rfl)
    have h1 := h v1 hv1
    have h2 := h v2 hv2
    rw [e1] at h1
    rw [e2] at h2
    push_cast at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, hx.1.2⟩
  rcases (d6_core (fun k => x k) ((vf7_iff _).mp hx.1.1) hx.1.2 1 hp).2 rfl
    (sq_sum_eq x hx.2) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, (vf7_iff _).mp hx.1.1⟩

/-- one half of the doubled roots of E7 (the other half is the negatives) -/
def H7 : List (Fin 8 → ℤ) :=
  [![2,-2,0,0,0,0,0,0],
  ![2,0,-2,0,0,0,0,0],
  ![2,0,0,-2,0,0,0,0],
  ![2,0,0,0,-2,0,0,0],
  ![2,0,0,0,0,-2,0,0],
  ![2,0,0,0,0,0,-2,0],
  ![2,0,0,0,0,0,0,-2],
  ![0,2,-2,0,0,0,0,0],
  ![0,2,0,-2,0,0,0,0],
  ![0,2,0,0,-2,0,0,0],
  ![0,2,0,0,0,-2,0,0],
  ![0,2,0,0,0,0,-2,0],
  ![0,2,0,0,0,0,0,-2],
  ![0,0,2,-2,0,0,0,0],
  ![0,0,2,0,-2,0,0,0],
  ![0,0,2,0,0,-2,0,0],
  ![0,0,2,0,0,0,-2,0],
  ![0,0,2,0,0,0,0,-2],
  ![0,0,0,2,-2,0,0,0],
  ![0,0,0,2,0,-2,0,0],
  ![0,0,0,2,0,0,-2,0],
  ![0,0,0,2,0,0,0,-2],
  ![0,0,0,0,2,-2,0,0],
  ![0,0,0,0,2,0,-2,0],
  ![0,0,0,0,2,0,0,-2],
  ![0,0,0,0,0,2,-2,0],
  ![0,0,0,0,0,2,0,-2],
  ![0,0,0,0,0,0,2,-2],
  ![1,1,1,1,-1,-1,-1,-1],
  ![1,1,1,-1,1,-1,-1,-1],
  ![1,1,1,-1,-1,1,-1,-1],
  ![1,1,1,-1,-1,-1,1,-1],
  ![1,1,1,-1,-1,-1,-1,1],
  ![1,1,-1,1,1,-1,-1,-1],
  ![1,1,-1,1,-1,1,-1,-1],
  ![1,1,-1,1,-1,-1,1,-1],
  ![1,1,-1,1,-1,-1,-1,1],
  ![1,1,-1,-1,1,1,-1,-1],
  ![1,1,-1,-1,1,-1,1,-1],
  ![1,1,-1,-1,1,-1,-1,1],
  ![1,1,-1,-1,-1,1,1,-1],
  ![1,1,-1,-1,-1,1,-1,1],
  ![1,1,-1,-1,-1,-1,1,1],
  ![1,-1,1,1,1,-1,-1,-1],
  ![1,-1,1,1,-1,1,-1,-1],
  ![1,-1,1,1,-1,-1,1,-1],
  ![1,-1,1,1,-1,-1,-1,1],
  ![1,-1,1,-1,1,1,-1,-1],
  ![1,-1,1,-1,1,-1,1,-1],
  ![1,-1,1,-1,1,-1,-1,1],
  ![1,-1,1,-1,-1,1,1,-1],
  ![1,-1,1,-1,-1,1,-1,1],
  ![1,-1,1,-1,-1,-1,1,1],
  ![1,-1,-1,1,1,1,-1,-1],
  ![1,-1,-1,1,1,-1,1,-1],
  ![1,-1,-1,1,1,-1,-1,1],
  ![1,-1,-1,1,-1,1,1,-1],
  ![1,-1,-1,1,-1,1,-1,1],
  ![1,-1,-1,1,-1,-1,1,1],
  ![1,-1,-1,-1,1,1,1,-1],
  ![1,-1,-1,-1,1,1,-1,1],
  ![1,-1,-1,-1,1,-1,1,1],
  ![1,-1,-1,-1,-1,1,1,1]]
/-- one half of the doubled roots of E6 -/
def H6 : List (Fin 8 → ℤ) :=
  [![2,-2,0,0,0,0,0,0],
  ![0,0,2,-2,0,0,0,0],
  ![0,0,2,0,-2,0,0,0],
  ![0,0,2,0,0,-2,0,0],
  ![0,0,2,0,0,0,-2,0],
  ![0,0,2,0,0,0,0,-2],
  ![0,0,0,2,-2,0,0,0],
  ![0,0,0,2,0,-2,0,0],
  ![0,0,0,2,0,0,-2,0],
  ![0,0,0,2,0,0,0,-2],
  ![0,0,0,0,2,-2,0,0],
  ![0,0,0,0,2,0,-2,0],
  ![0,0,0,0,2,0,0,-2],
  ![0,0,0,0,0,2,-2,0],
  ![0,0,0,0,0,2,0,-2],
  ![0,0,0,0,0,0,2,-2],
  ![1,-1,1,1,1,-1,-1,-1],
  ![1,-1,1,1,-1,1,-1,-1],
  ![1,-1,1,1,-1,-1,1,-1],
  ![1,-1,1,1,-1,-1,-1,1],
  ![1,-1,1,-1,1,1,-1,-1],
  ![1,-1,1,-1,1,-1,1,-1],
  ![1,-1,1,-1,1,-1,-1,1],
  ![1,-1,1,-1,-1,1,1,-1],
  ![1,-1,1,-1,-1,1,-1,1],
  ![1,-1,1,-1,-1,-1,1,1],
  ![1,-1,-1,1,1,1,-1,-1],
  ![1,-1,-1,1,1,-1,1,-1],
  ![1,-1,-1,1,1,-1,-1,1],
  ![1,-1,-1,1,-1,1,1,-1],
  ![1,-1,-1,1,-1,1,-1,1],
  ![1,-1,-1,1,-1,-1,1,1],
  ![1,-1,-1,-1,1,1,1,-1],
  ![1,-1,-1,-1,1,1,-1,1],
  ![1,-1,-1,-1,1,-1,1,1],
  ![1,-1,-1,-1,-1,1,1,1]]
def L7 : List (Fin 8 → ℤ) := H7 ++ H7.map (fun u => -u)
def L6 : List (Fin 8 → ℤ) := H6 ++ H6.map (fun u => -u)

theorem facts7 : Facts L7 := by
  unfold Facts
  decide +kernel
theorem facts6 : Facts L6 := by
  unfold Facts
  decide +kernel
theorem vsum7 : ∀ w ∈ L7, w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = 0 := by
  decide +kernel
theorem vsum6 : ∀ w ∈ L6, w ∈ L7 ∧ w 0 + w 1 = 0 := by
  decide +kernel
theorem l7l6 : ∀ w ∈ L7, w 0 + w 1 = 0 → w ∈ L6 := by
  decide +kernel
theorem w7mem : ![2, -2, 0, 0, 0, 0, 0, 0] ∈ L7 := by
  decide +kernel
theorem w6mem : ![2, -2, 0, 0, 0, 0, 0, 0] ∈ L6 := by
  decide +kernel
theorem bint : ∀ a b : Fin 8, a ≠ b →
    (fun k : Fin 8 => (if k = a then (2 : ℤ) else 0) - (if k = b then (2 : ℤ) else 0)) ∈ L7 := by
  decide +kernel
theorem bhalf : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (if b0 then (1 : ℤ) else -1) + (if b1 then (1 : ℤ) else -1) + (if b2 then (1 : ℤ) else -1)
      + (if b3 then (1 : ℤ) else -1) + (if b4 then (1 : ℤ) else -1) + (if b5 then (1 : ℤ) else -1)
      + (if b6 then (1 : ℤ) else -1) + (if b7 then (1 : ℤ) else -1) = 0 →
    ![(if b0 then (1 : ℤ) else -1), (if b1 then (1 : ℤ) else -1), (if b2 then (1 : ℤ) else -1),
      (if b3 then (1 : ℤ) else -1), (if b4 then (1 : ℤ) else -1), (if b5 then (1 : ℤ) else -1),
      (if b6 then (1 : ℤ) else -1), (if b7 then (1 : ℤ) else -1)] ∈ L7 := by
  decide +kernel
theorem bconv : ∀ u ∈ L7,
    (∃ a b : Fin 8, a ≠ b ∧
      ∀ k, u k = (if k = a then (2 : ℤ) else 0) - (if k = b then (2 : ℤ) else 0)) ∨
    ((∀ k, u k = 1 ∨ u k = -1) ∧ u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 = 0) := by
  decide +kernel

theorem sum_sym (H : List (Fin 8 → ℤ)) (g : (Fin 8 → ℤ) → ℝ) (hg : ∀ u, g (-u) = g u) :
    ((H ++ H.map (fun u => -u)).map g).sum = 2 * (H.map g).sum := by
  rw [List.map_append, List.sum_append, List.map_map]
  have : (g ∘ fun u => -u) = g := funext hg
  rw [this]
  ring

set_option maxHeartbeats 4000000 in
theorem I1_7 (x y : Fin 8 → ℝ) (hx : x 7 = -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6)) :
    (H7.map fun u => dz u y * dz u x).sum = 72 * dr y x := by
  simp only [H7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dz, dr, hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring
set_option maxHeartbeats 40000000 in
theorem I2_7 (x y : Fin 8 → ℝ) (hx : x 7 = -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6))
    (hy : y 7 = -(y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)) :
    (H7.map fun u => dz u y ^ 2 * dz u x ^ 2).sum = 64 * (nsq x * nsq y + 2 * dr y x ^ 2) := by
  simp only [H7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dz, dr, nsq, hx, hy]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring
set_option maxHeartbeats 40000000 in
theorem I2_6 (x y : Fin 8 → ℝ) (hx1 : x 1 = -x 0) (hx : x 7 = -(x 2 + x 3 + x 4 + x 5 + x 6))
    (hy1 : y 1 = -y 0) (hy : y 7 = -(y 2 + y 3 + y 4 + y 5 + y 6)) :
    (H6.map fun u => dz u y ^ 2 * dz u x ^ 2).sum = 48 * (nsq x * nsq y + 2 * dr y x ^ 2) := by
  simp only [H6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dz, dr, nsq, hx, hy,
    hx1, hy1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring
set_option maxHeartbeats 4000000 in
theorem I1_6 (x y : Fin 8 → ℝ) (hx1 : x 1 = -x 0) (hx : x 7 = -(x 2 + x 3 + x 4 + x 5 + x 6)) :
    (H6.map fun u => dz u y * dz u x).sum = 48 * dr y x := by
  simp only [H6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dz, dr, hx, hx1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

theorem D7 : RootData L7 Vf7 36 8 where
  facts := facts7
  vmem := by
    intro w hw
    simp only [Vf7, cst]
    exact_mod_cast vsum7 w hw
  i1 := by
    intro x y hx
    simp only [Vf7] at hx
    rw [show L7 = H7 ++ H7.map (fun u => -u) from rfl,
      sum_sym _ _ (fun u => by simp only [dz_neg]; ring), I1_7 x y (by linarith)]
    ring
  i2 := by
    intro x y hx hy
    simp only [Vf7] at hx hy
    rw [show L7 = H7 ++ H7.map (fun u => -u) from rfl,
      sum_sym _ _ (fun u => by simp only [dz_neg]; ring), I2_7 x y (by linarith) (by linarith)]
    ring

theorem D6 : RootData L6 Vf6 24 6 where
  facts := facts6
  vmem := by
    intro w hw
    have h := vsum6 w hw
    have h7 := vsum7 w h.1
    refine ⟨?_, ?_⟩
    · simp only [Vf7, cst]
      exact_mod_cast h7
    · simp only [cst]
      exact_mod_cast h.2
  i1 := by
    intro x y hx
    obtain ⟨h7, h01⟩ := hx
    simp only [Vf7] at h7
    rw [show L6 = H6 ++ H6.map (fun u => -u) from rfl,
      sum_sym _ _ (fun u => by simp only [dz_neg]; ring),
      I1_6 x y (by linarith) (by linarith)]
    ring
  i2 := by
    intro x y hx hy
    obtain ⟨h7, h01⟩ := hx
    obtain ⟨g7, g01⟩ := hy
    simp only [Vf7] at h7 g7
    rw [show L6 = H6 ++ H6.map (fun u => -u) from rfl,
      sum_sym _ _ (fun u => by simp only [dz_neg]; ring),
      I2_6 x y (by linarith) (by linarith) (by linarith) (by linarith)]
    ring

theorem hR1_7 : ∀ r ∈ E7roots, ∃ u ∈ L7, ∀ k, r k = (u k : ℝ) / 2 := by
  intro r hr
  rcases hr with ⟨a, b, hab, h⟩ | ⟨h, hsum⟩
  · refine ⟨_, bint a b hab, fun k => ?_⟩
    rw [h k]
    push_cast
    split_ifs <;> norm_num
  · have hu : ∀ k, r k = ((if decide (r k = 1 / 2) = true then (1 : ℤ) else -1 : ℤ) : ℝ) / 2 := by
      intro k
      rcases h k with h1 | h1
      · simp [h1]
      · rw [h1]
        norm_num
    have hs : (((if decide (r 0 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 1 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 2 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 3 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 4 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 5 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 6 = 1 / 2) = true then (1 : ℤ) else -1)
        + (if decide (r 7 = 1 / 2) = true then (1 : ℤ) else -1) : ℤ) : ℝ) = 0 := by
      rw [Fin.sum_univ_eight] at hsum
      have h0 := hu 0
      have h1 := hu 1
      have h2 := hu 2
      have h3 := hu 3
      have h4 := hu 4
      have h5 := hu 5
      have h6 := hu 6
      have h7 := hu 7
      push_cast at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
      linarith
    have hs' := bhalf (decide (r 0 = 1 / 2)) (decide (r 1 = 1 / 2)) (decide (r 2 = 1 / 2)) (decide (r 3 = 1 / 2))
      (decide (r 4 = 1 / 2)) (decide (r 5 = 1 / 2)) (decide (r 6 = 1 / 2)) (decide (r 7 = 1 / 2)) (by exact_mod_cast hs)
    refine ⟨_, hs', fun k => ?_⟩
    fin_cases k
    · exact hu 0
    · exact hu 1
    · exact hu 2
    · exact hu 3
    · exact hu 4
    · exact hu 5
    · exact hu 6
    · exact hu 7

theorem hR2_7 : ∀ u ∈ L7, mk (fun k => (u k : ℝ) / 2) ∈ E7roots := by
  intro u hu
  rcases bconv u hu with ⟨a, b, hab, h⟩ | ⟨h, hs⟩
  · left
    refine ⟨a, b, hab, fun k => ?_⟩
    rw [mk_coord, h k]
    push_cast
    split_ifs <;> norm_num
  · right
    refine ⟨fun k => ?_, ?_⟩
    · rw [mk_coord]
      rcases h k with h1 | h1 <;> rw [h1] <;> norm_num
    · rw [Fin.sum_univ_eight]
      simp only [mk_coord]
      have e : ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 : ℤ) : ℝ) = 0 := by
        exact_mod_cast hs
      push_cast at e
      linarith

theorem hR1_6 : ∀ r ∈ E6roots, ∃ u ∈ L6, ∀ k, r k = (u k : ℝ) / 2 := by
  rintro r ⟨hr, h01⟩
  obtain ⟨u, hu, h⟩ := hR1_7 r hr
  refine ⟨u, l7l6 u hu ?_, h⟩
  rw [h 0, h 1] at h01
  have e : ((u 0 + u 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  exact_mod_cast e

theorem hR2_6 : ∀ u ∈ L6, mk (fun k => (u k : ℝ) / 2) ∈ E6roots := by
  intro u hu
  have h := vsum6 u hu
  refine ⟨hR2_7 u h.1, ?_⟩
  rw [mk_coord, mk_coord]
  have e : ((u 0 + u 1 : ℤ) : ℝ) = 0 := by exact_mod_cast h.2
  push_cast at e
  linarith

theorem sph7_eq : sphere7 = SphOf Vf7 := by
  ext x
  simp only [sphere7, SphOf, Set.mem_setOf_eq, vf7_iff]
theorem dual7_eq : E7dualMin = DualOf Vf7 (3 / 2) E7roots := by
  ext x
  simp only [E7dualMin, DualOf, Set.mem_setOf_eq, vf7_iff]
theorem sph6_eq : sphere6 = SphOf Vf6 := by
  ext x
  simp only [sphere6, SphOf, Vf6, Set.mem_setOf_eq, vf7_iff, and_assoc]
theorem dual6_eq : E6dualMin = DualOf Vf6 (4 / 3) E6roots := by
  ext x
  simp only [E6dualMin, DualOf, Vf6, Set.mem_setOf_eq, vf7_iff, and_assoc]

theorem main_proof :
    (Farthest sphere7 E7roots = scaled (Real.sqrt (4 / 3)) E7dualMin ∧
      Farthest sphere7 (scaled (Real.sqrt (4 / 3)) E7dualMin) = E7roots) ∧
    (Farthest sphere6 E6roots = scaled (Real.sqrt (3 / 2)) E6dualMin ∧
      Farthest sphere6 (scaled (Real.sqrt (3 / 2)) E6dualMin) = E6roots) := by
  have hl7 : (0 : ℝ) < Real.sqrt (4 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hq7 : Real.sqrt (4 / 3) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
  have hl6 : (0 : ℝ) < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hq6 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hv7 : wv 0 1 1 ∈ DualOf Vf7 (3 / 2) E7roots := by
    have := wv_mem 0 1 (by decide) 1 (Or.inl rfl)
    rwa [Int.cast_one] at this
  have hv7' : wv 0 2 1 ∈ DualOf Vf7 (3 / 2) E7roots := by
    have := wv_mem 0 2 (by decide) 1 (Or.inl rfl)
    rwa [Int.cast_one] at this
  have ht : (wv 0 2 1) 0 + (wv 0 2 1) 1 = wf 0 2 1 0 + wf 0 2 1 1 := by
    rw [wv, mk_coord, mk_coord]
  have hv6 := (proj6 _ hv7' _ ht (tval 0 2 1 (by norm_num) (Or.inr (by decide)))).1
  rw [sph7_eq, dual7_eq, sph6_eq, dual6_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact root_side D7 _ (3 / 2) E7roots hR1_7 hR2_7 _ w7mem vf7_smul hl7
      (by rw [hq7]; norm_num) (by rw [hq7]; norm_num) (by norm_num) (by norm_num) _ hv7
  · exact dual_side D7 _ (3 / 2) E7roots hR1_7 hR2_7 _ w7mem vf7_smul hl7
      (by rw [hq7]; norm_num) (by norm_num) cov7 char7
  · exact root_side D6 _ (4 / 3) E6roots hR1_6 hR2_6 _ w6mem vf6_smul hl6
      (by rw [hq6]; norm_num) (by rw [hq6]; norm_num) (by norm_num) (by norm_num) _ hv6
  · exact dual_side D6 _ (4 / 3) E6roots hR1_6 hR2_6 _ w6mem vf6_smul hl6
      (by rw [hq6]; norm_num) (by norm_num) cov6 char6

end OMA.P_mo_346267

theorem OMA.solution : type_of% @OMA.S_mo_346267.main := by
  exact OMA.P_mo_346267.main_proof
