import OMAStatements.S_mo_104444

/-!
# Five-term geometric progressions modulo a composite integer

Peter Montgomery asks for integer lifts of a modular geometric progression
of length five, of height O(N^(2/3)), whose integer Hankel determinant is
nonzero. This file proves an unconditional upper bound 3 N^(5/6) for every
positive modulus. It obtains the conjectured exponent on both sides of
perfect cubes and for moduli that split into three comparable coprime factors.
The determinant of any qualifying progression is divisible by N². Consequently
its height B satisfies N² ≤ 6 B³, so 2/3 is the smallest possible exponent.

For the general bound, Dirichlet approximation supplies a small multiplier
that controls the fifth lift while preserving a nonzero determinant. In the
three-factor construction the Chinese remainder theorem combines local ratios
0, 1 and −1, and the resulting integer determinant is exactly 4 N². Two
residual claims split the other composite moduli according to whether they
have a divisor between N^(1/3) and N^(2/3).

Montgomery's question: https://mathoverflow.net/questions/104444 .
The four-term base construction is discussed by Koo, Jo and Kwon,
https://eprint.iacr.org/2011/292 . The catalog statement is by @mradon1337.
@i-kacba's desk note discusses the distinct conditional route in Coxon's paper.
-/

namespace MO104444
open OMA.S_mo_104444

/-- An arbitrary last lift works. The fourth entry has one wrap, and the
integer Hankel determinant is independent of which lift of the fifth is chosen. -/
theorem certificate (N : ℕ) (m q k : ℤ) :
    let a : Fin 5 → ℤ := ![q, q*m, q*m^2, q*(m^3-N), q*m^4-k*N]
    (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      hankelDet a = -q^3 * (N : ℤ)^2 := by
  dsimp only
  constructor
  · refine ⟨(q : ZMod N), (m : ZMod N), ?_⟩
    intro i
    fin_cases i <;> simp [Matrix.cons_val, Fin.isValue]
  · simp [hankelDet, Matrix.det_fin_three, Matrix.cons_val, Fin.isValue]
    ring

/-- Row differences at the common ratio make both of the first two rows
multiples of the modulus, so its square divides the integer determinant. -/
theorem det_divisibility (N : ℕ) (a : Fin 5 → ℤ)
    (gp : ∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i : ℕ)) :
    (N : ℤ)^2 ∣ hankelDet a := by
  obtain ⟨c,r,h⟩ := gp
  let m : ℤ := ZMod.cast r
  have hm : (m : ZMod N) = r := ZMod.intCast_zmod_cast r
  have step (j k : Fin 5) (next : (k : ℕ) = j.val+1) :
      (N : ℤ) ∣ a k - m*a j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm,h,h,next,pow_succ]
    ring
  obtain ⟨x0,h0⟩ := step 0 1 (by decide)
  obtain ⟨x1,h1⟩ := step 1 2 (by decide)
  obtain ⟨x2,h2⟩ := step 2 3 (by decide)
  obtain ⟨x3,h3⟩ := step 3 4 (by decide)
  use x3*x1*a 0 + x2*x0*a 2 + x1*x2*a 1 - x1*x1*a 2 - x2*x2*a 0 - x3*x0*a 1
  simp [hankelDet,Matrix.det_fin_three,Matrix.cons_val]
  rw [sub_eq_iff_eq_add.mp h3,sub_eq_iff_eq_add.mp h2,sub_eq_iff_eq_add.mp h1,
    sub_eq_iff_eq_add.mp h0]
  ring

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Transfer the five ordinary absolute-value estimates on the explicit lifts. -/
theorem bounded_certificate {N : ℕ} (hn : 0 < N) {m q k : ℤ} (hq : q ≠ 0) {B : ℝ}
    (b0 : |(q : ℝ)| ≤ B) (b1 : |(q : ℝ)*m| ≤ B)
    (b2 : |(q : ℝ)*m^2| ≤ B) (b3 : |(q : ℝ)*(m^3-N)| ≤ B)
    (b4 : |(q : ℝ)*m^4-k*N| ≤ B) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ B) ∧ hankelDet a ≠ 0 := by
  let a : Fin 5 → ℤ := ![q,q*m,q*m^2,q*(m^3-N),q*m^4-k*N]
  have h := certificate N m q k
  refine ⟨a,h.1,?_,?_⟩
  · intro i
    fin_cases i <;> simp only [a] <;> push_cast <;> assumption
  · have positive : (N : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show hankelDet a = _ from h.2]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq)) (pow_ne_zero _ positive)

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Every integral height bound B on a nonsingular five-term geometric
progression must satisfy N² ≤ 6 B³. This gives the lower exponent 2/3. -/
theorem necessary_height (N : ℕ) (a : Fin 5 → ℤ) {B : ℤ}
    (gp : ∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i:ℕ))
    (bounds : ∀ i, |a i| ≤ B) (nonzero : hankelDet a ≠ 0) : (N:ℤ)^2 ≤ 6*B^3 := by
  have div := det_divisibility N a gp
  have le := Int.le_of_dvd (abs_pos.mpr nonzero) ((dvd_abs _ _).mpr div)
  have nonneg : 0 ≤ B := (abs_nonneg (a 0)).trans (bounds 0)
  have product (i j k : Fin 5) : -(B^3) ≤ a i*a j*a k ∧ a i*a j*a k ≤ B^3 := by
    apply abs_le.mp
    rw [abs_mul,abs_mul]
    calc |a i| * |a j| * |a k| ≤ B*B*B := by gcongr <;> first | apply bounds | positivity
         _ = _ := by ring
  have total : |hankelDet a| ≤ 6*B^3 := by
    simp [hankelDet, Matrix.det_fin_three,Matrix.cons_val,abs_le]
    constructor <;> linarith only [(product 4 2 0).1,(product 4 2 0).2,
      (product 4 1 1).1,(product 4 1 1).2,(product 3 3 0).1,(product 3 3 0).2,
      (product 3 1 2).1,(product 3 1 2).2,(product 2 3 1).1,(product 2 3 1).2,
      (product 2 2 2).1,(product 2 2 2).2]
  exact le.trans total

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- For every positive modulus, a multiplier supplied by Dirichlet approximation
bounds all five entries by 3 N^(5/6) while the determinant stays nonzero. -/
theorem general_upper (N : ℕ) (hn : 0 < N) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 3*(N:ℝ)^((5:ℝ)/6)) ∧ hankelDet a ≠ 0 := by
  let w : ℝ := (N : ℝ)^((1:ℝ)/6)
  have npos : 0 < (N : ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have w1 : 1 ≤ w := Real.one_le_rpow n1 (by norm_num)
  have w0 : 0 ≤ w := by linarith
  have power (j : ℕ) : w^j = (N:ℝ)^(((1:ℝ)/6)*j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  have w6 : w^6 = N := by rw [power]; norm_num
  have w5 : w^5 = (N:ℝ)^((5:ℝ)/6) := by rw [power]; norm_num
  let m : ℕ := ⌊w^2⌋₊
  let Q : ℕ := ⌊w⌋₊
  have hm : (m:ℝ) ≤ w^2 := Nat.floor_le (sq_nonneg w)
  have hm1 : w^2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have m0 : 0 ≤ (m:ℝ) := by positivity
  have Qpos : 0 < Q := Nat.floor_pos.mpr w1
  have hQ : (Q:ℝ) ≤ w := Nat.floor_le w0
  have hQ1 : w < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have m2 : (m:ℝ)^2 ≤ w^4 := by
    calc _ ≤ (w^2)^2 := by gcongr
         _ = _ := by ring
  have m3 : (m:ℝ)^3 ≤ N := by
    calc _ ≤ (w^2)^3 := by gcongr
         _ = w^6 := by ring
         _ = _ := w6
  have diff : |(m:ℝ)^3 - N| ≤ 3*w^4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr m3), ← w6]
    have mid : w^2*(m:ℝ) ≤ w^4 := by
      calc _ ≤ w^2*w^2 := by gcongr
           _ = _ := by ring
    calc
      _ = (w^2-m)*(w^4+w^2*m+(m:ℝ)^2) := by ring
      _ ≤ 1*(w^4+w^4+w^4) := by gcongr <;> linarith
      _ = _ := by ring
  obtain ⟨k,q,hq,hqQ,approx⟩ := Real.exists_int_int_abs_mul_sub_le ((m:ℝ)^4 / N) Qpos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have qw : (q:ℝ) ≤ w := le_trans (by exact_mod_cast hqQ) hQ
  have last : |(q:ℝ)*m^4 - k*N| ≤ w^5 := by
    calc
      _ = |(q:ℝ)*((m:ℝ)^4/N)-k| * N := by
        calc
          _ = |((q:ℝ)*((m:ℝ)^4/N)-k)*N| := by congr 1; field_simp
          _ = _ := by rw [abs_mul,abs_of_pos npos]
      _ ≤ (1/((Q:ℝ)+1))*N := by gcongr
      _ ≤ w^5 := by
        rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
        calc (N:ℝ) = w^5*w := by rw [← w6]; ring
             _ ≤ _ := by gcongr
  rw [← w5]
  apply bounded_certificate (m := (m:ℤ)) (q := q) (k := k) hn hq.ne' <;> push_cast
  · rw [abs_of_pos qp]
    calc (q:ℝ) ≤ w^1 := by simpa using qw
         _ ≤ w^5 := pow_le_pow_right₀ w1 (by decide)
         _ ≤ _ := by nlinarith [show 0 ≤ w^5 by positivity]
  · rw [abs_of_nonneg (by positivity)]
    calc (q:ℝ)*m ≤ w*w^2 := by gcongr
         _ = w^3 := by ring
         _ ≤ w^5 := pow_le_pow_right₀ w1 (by decide)
         _ ≤ _ := by nlinarith [show 0 ≤ w^5 by positivity]
  · rw [abs_of_nonneg (by positivity)]
    calc (q:ℝ)*m^2 ≤ w*w^4 := by gcongr
         _ ≤ _ := by nlinarith [show 0 ≤ w^5 by positivity]
  · rw [abs_mul,abs_of_pos qp]
    calc (q:ℝ)*_ ≤ w*(3*w^4) := by gcongr
         _ = _ := by ring
  · exact last.trans (by nlinarith [show 0 ≤ w^5 by positivity])

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Both sides of any perfect cube admit the sharp exponent in a window
of radius equal to its cube root. -/
theorem near_cube (N m : ℕ) (hn : 0 < N) (close : |(m:ℤ)^3-N| ≤ m) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ 4*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  let x : ℝ := (N:ℝ)^((1:ℝ)/3)
  have npos : 0 < (N:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have x1 : 1 ≤ x := Real.one_le_rpow n1 (by norm_num)
  have x0 : 0 ≤ x := by linarith
  have power (j : ℕ) : x^j = (N:ℝ)^(((1:ℝ)/3)*j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  have x3 : x^3 = N := by rw [power]; norm_num
  have x2 : x^2 = (N:ℝ)^((2:ℝ)/3) := by rw [power]; norm_num
  have near : |(m:ℝ)^3-N| ≤ m := by exact_mod_cast close
  have m0 : 0 ≤ (m:ℝ) := by positivity
  have mx : (m:ℝ) ≤ 2*x := by
    by_contra! lo
    have cube := pow_lt_pow_left₀ lo (by positivity : 0≤2*x) (by decide : 3≠0)
    have bound := (abs_le.mp near).2
    have small : (m:ℝ) ≤ (m:ℝ)^3/2 := by
      nlinarith [mul_nonneg m0 (mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith) (show 0 ≤ (m:ℝ)+2 by linarith))]
    nlinarith [x3, show 0 < x^3 by positivity]
  have mx2 : (m:ℝ)^2 ≤ 4*x^2 := by
    calc _ ≤ (2*x)^2 := by gcongr
         _ = _ := by ring
  have bound : (m:ℝ) ≤ 4*x^2 := by nlinarith [sq_nonneg (x-1)]
  rw [← x2]
  apply bounded_certificate (m := (m:ℤ)) (q := 1) (k := (m:ℤ)) hn (by norm_num) <;> push_cast <;> norm_num
  · nlinarith [sq_nonneg (x-1)]
  · simpa [abs_of_nonneg m0] using bound
  · simpa using mx2
  · exact near.trans bound
  · calc
      _ = |(m:ℝ)*((m:ℝ)^3-N)| := by congr 1; ring
      _ = (m:ℝ)*|(m:ℝ)^3-N| := by rw [abs_mul,abs_of_nonneg m0]
      _ ≤ (m:ℝ)*m := by gcongr
      _ ≤ _ := by nlinarith [mx2]

end MO104444

namespace MO104444
open OMA.S_mo_104444

/-- Coprime factors with comparably sized complementary products give the
optimal exponent. The three local ratios are zero, one and negative one. -/
theorem triple (u v w : ℕ) (uv : u.Coprime v) (uw : u.Coprime w) (vw : v.Coprime w) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod (u*v*w), ∀ i : Fin 5, (a i : ZMod (u*v*w)) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, |a i| ≤ (u:ℤ)*v+u*w+v*w) ∧ hankelDet a = 4*((u:ℤ)*v*w)^2 := by
  let e := ZMod.chineseRemainder (Nat.coprime_mul_iff_left.mpr ⟨uw,vw⟩)
  let f := ZMod.chineseRemainder uv
  let r : ZMod (u*v*w) := e.symm (f.symm (0,1),-1)
  let a : Fin 5 → ℤ := ![(u:ℤ)*v+u*w+v*w,(u:ℤ)*w-u*v,(u:ℤ)*w+u*v,(u:ℤ)*w-u*v,(u:ℤ)*w+u*v]
  let t0 : ZMod (u*v*w) →+* ZMod u := ((RingHom.fst _ _).comp f.toRingHom).comp ((RingHom.fst _ _).comp e.toRingHom)
  let t1 : ZMod (u*v*w) →+* ZMod v := ((RingHom.snd _ _).comp f.toRingHom).comp ((RingHom.fst _ _).comp e.toRingHom)
  let t2 : ZMod (u*v*w) →+* ZMod w := (RingHom.snd _ _).comp e.toRingHom
  have h0 : t0 r = 0 := by simp [t0,r]
  have h1 : t1 r = 1 := by simp [t1,r]
  have h2 : t2 r = -1 := by simp [t2,r]
  refine ⟨a, ⟨(a 0 : ZMod (u*v*w)),r,?_⟩,?_,?_⟩
  · intro i
    apply e.injective
    apply Prod.ext
    · apply f.injective
      apply Prod.ext
      · change t0 (a i : ZMod (u*v*w)) = t0 (_*_)
        rw [map_mul,map_pow,h0,map_intCast,map_intCast]
        fin_cases i <;> norm_num [a,Matrix.cons_val]
      · change t1 (a i : ZMod (u*v*w)) = t1 (_*_)
        rw [map_mul,map_pow,h1,map_intCast,map_intCast]
        fin_cases i <;> norm_num [a,Matrix.cons_val]
    · change t2 (a i : ZMod (u*v*w)) = t2 (_*_)
      rw [map_mul,map_pow,h2,map_intCast,map_intCast]
      fin_cases i <;> norm_num [a,Matrix.cons_val] <;> ring
  · intro i
    have huv : 0 ≤ (u:ℤ)*v := by positivity
    have huw : 0 ≤ (u:ℤ)*w := by positivity
    have hvw : 0 ≤ (v:ℤ)*w := by positivity
    fin_cases i <;> simp [a,Matrix.cons_val,abs_le] <;> omega
  · simp [a,hankelDet,Matrix.det_fin_three,Matrix.cons_val]
    ring

end MO104444

namespace OMA.R_mo_104444_R1
open OMA.S_mo_104444

/-- Remaining moduli with a divisor between the cube root and its square:
exclude the near-cube and three-factor certificates proved above. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime →
    (∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →
    (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →
    (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →
      4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

/-- Remaining moduli without a divisor in that middle range. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime →
    (¬∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2) →
    (∀ m : ℕ, (m:ℤ) < |(m:ℤ)^3-N|) →
    (∀ u v w : ℕ, N = u*v*w → u.Coprime v → u.Coprime w → v.Coprime w →
      4*(N:ℝ)^((2:ℝ)/3) < (u:ℝ)*v+u*w+v*w) →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0

/-- The original bound implies both independent residual statements. -/
theorem necessary (h : type_of% @OMA.S_mo_104444.main) : H1 ∧ H2 := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨⟨C,hC,fun N hn hp _ _ _ => h N hn hp⟩,⟨C,hC,fun N hn hp _ _ _ => h N hn hp⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_104444.main := by
  rintro ⟨C,hC,h1⟩ ⟨D,hD,h2⟩
  let K := max 4 (max C D)
  have four : 4 ≤ K := le_max_left _ _
  have hCK : C ≤ K := (le_max_left C D).trans (le_max_right _ _)
  have hDK : D ≤ K := (le_max_right C D).trans (le_max_right _ _)
  refine ⟨K,by linarith,?_⟩
  intro N hn hp
  have increase {B : ℝ} (hB : B ≤ K) (h : ∃ a : Fin 5 → ℤ,
      (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ B*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0) :
      ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
        (∀ i : Fin 5, (|a i| : ℝ) ≤ K*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
    obtain ⟨a,gp,bounds,nz⟩ := h
    exact ⟨a,gp,fun i => (bounds i).trans (mul_le_mul_of_nonneg_right hB (by positivity)),nz⟩
  by_cases near : ∃ m : ℕ, |(m:ℤ)^3-N| ≤ m
  · obtain ⟨m,hit⟩ := near
    exact increase four (MO104444.near_cube N m (by omega) hit)
  push_neg at near
  by_cases triple : ∃ u v w : ℕ, N = u*v*w ∧ u.Coprime v ∧ u.Coprime w ∧ v.Coprime w ∧
      (u:ℝ)*v+u*w+v*w ≤ 4*(N:ℝ)^((2:ℝ)/3)
  · obtain ⟨u,v,w,rfl,uv,uw,vw,short⟩ := triple
    obtain ⟨a,gp,bounds,det⟩ := MO104444.triple u v w uv uw vw
    apply increase four
    refine ⟨a,gp,fun i => le_trans (by exact_mod_cast bounds i) short,?_⟩
    have nonzero : 0 < (u:ℤ)*v*w := by exact_mod_cast (show 0 < u*v*w by omega)
    rw [det]
    positivity
  push_neg at triple
  by_cases balanced : ∃ d : ℕ, d ∣ N ∧ N ≤ d^3 ∧ d^3 ≤ N^2
  · exact increase hCK (h1 N hn hp balanced near triple)
  · exact increase hDK (h2 N hn hp balanced near triple)

end OMA.R_mo_104444_R1
