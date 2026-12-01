import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2

/-! Kernel verification of byte-packed ternary weighing matrices. -/

namespace WeighingMatrix.Catalogue

/-- Spread the low 128 bits of a compact sign mask to one bit per byte.
The masks retain each group of consecutive bits at its new destination. -/
def spread128 (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 448)) &&& 0xffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff
  let x := (x ||| (x <<< 224)) &&& 0xffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff
  let x := (x ||| (x <<< 112)) &&& 0xffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff
  let x := (x ||| (x <<< 56)) &&& 0xff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff
  let x := (x ||| (x <<< 28)) &&& 0xf0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f
  let x := (x ||| (x <<< 14)) &&& 0x3000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003
  let x := (x ||| (x <<< 7)) &&& 0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  x

def row (p q : ℕ) : ℕ × ℕ := (spread128 p, spread128 q)

/-- A cyclic shift of each quarter of the row, with a separate choice of direction per quarter. -/
def rotate_quarters (m p dirs step : ℕ) : ℕ :=
  let mask := 2^m - 1
  let piece (j : ℕ) :=
    let r := if dirs.testBit j then step else (m - step)
    let y := (p >>> (m*j)) &&& mask
    (((y <<< r) ||| (y >>> (m-r))) &&& mask) <<< (m*j)
  piece 0 ||| piece 1 ||| piece 2 ||| piece 3

/-- Four seed rows encode the circulant and reverse-circulant blocks of a Goethals–Seidel array. -/
def rotating_rows (m : ℕ) (seeds : Array (ℕ × ℕ × ℕ)) : Array (ℕ × ℕ) :=
  Array.ofFn (fun i : Fin (4*m) =>
    let (p,q,dirs) := seeds[i.val/m]!
    row (rotate_quarters m p dirs (i.val%m)) (rotate_quarters m q dirs (i.val%m)))

/-- One binary digit per byte lets reduction modulo 255 count set bits in up to 254 bytes. -/
def mask : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 256 * mask n

def digit : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | i + 1, x => digit i (x / 256)

theorem digit_lt (i x : ℕ) : digit i x < 2 := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ i ih => exact ih _

theorem digit_and (i x y : ℕ) : digit i (x &&& y) = digit i x * digit i y := by
  induction i generalizing x y with
  | zero =>
    simp only [digit]
    have h : (x &&& y) % 2 = (x % 2 &&& y % 2) := Nat.and_mod_two_pow (n := 1)
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;>
      rcases Nat.mod_two_eq_zero_or_one y with f | f <;> rw [e, f] <;> decide
  | succ i ih =>
    have e : (x &&& y) / 256 = (x / 256 &&& y / 256) :=
      Nat.and_div_two_pow (n := 8)
    simpa [digit, e] using ih (x / 256) (y / 256)

theorem count_mask (n x : ℕ) (hn : n < 255) :
    (x &&& mask n) % 255 = ∑ i : Fin n, digit i.val x := by
  induction n generalizing x with
  | zero => simp [mask]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let z := x &&& mask (n+1)
    have hdiv : z / 256 = (x / 256 &&& mask n) := by
      have h := Nat.and_div_two_pow (a := x) (b := mask (n+1)) (n := 8)
      change z / 256 = (x / 256 &&& mask (n+1) / 256) at h
      have hmask : mask (n+1) / 256 = mask n := by simp only [mask]; omega
      rwa [hmask] at h
    have hmod : z % 256 = x % 2 := by
      have h := Nat.and_mod_two_pow (a := x) (b := mask (n+1)) (n := 8)
      change z % 256 = (x % 256 &&& mask (n+1) % 256) at h
      simpa [mask, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256)] using h
    have hre := Nat.mod_add_div z 256
    rw [hdiv, hmod] at hre
    have hsize : (∑ i : Fin n, digit i.val (x/256)) ≤ n := by
      calc
        _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun i _ => by have := digit_lt i.val (x/256); omega)
        _ = _ := by simp
    have he := ih (x/256) (by omega)
    change z % 255 = x % 2 + ∑ i : Fin n, digit i.val (x/256)
    omega

def entry (r : ℕ × ℕ) (i : ℕ) : ℤ := (digit i r.1 : ℤ) - digit i r.2

def overlap (n a b : ℕ) : ℤ := ((a &&& b &&& mask n) % 255 : ℕ)

def dot (n : ℕ) (r s : ℕ × ℕ) : ℤ :=
  overlap n r.1 s.1 - overlap n r.1 s.2 - overlap n r.2 s.1 + overlap n r.2 s.2

theorem overlap_eq (n a b : ℕ) (hn : n < 255) :
    overlap n a b = ∑ i : Fin n, (digit i.val a : ℤ) * digit i.val b := by
  simp [overlap, count_mask _ _ hn, digit_and]

theorem dot_eq (n : ℕ) (r s : ℕ × ℕ) (hn : n < 255) :
    dot n r s = ∑ i : Fin n, entry r i.val * entry s i.val := by
  simp only [dot, overlap_eq _ _ _ hn, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [entry]
  ring

/-- The list can be read directly from an external catalogue. Every row pair is checked by
kernel reduction, and only the externally supplied integers enter the resulting witness. -/
theorem weighing_rows (n w : ℕ) (rows : Array (ℕ × ℕ)) (hn : n < 255)
    (h : (List.range n).all (fun i => (List.range (i+1)).all
      (fun j => dot n rows[i]! rows[j]! == (if i = j then (w : ℤ) else 0))) = true) :
    IsWeighingMatrix (n := n) w (fun i j => entry rows[i.val]! j.val) := by
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => entry rows[i.val]! j.val
  change IsWeighingMatrix w W
  refine ⟨fun i j => ?_, ?_⟩
  · dsimp [W, entry]
    have h₁ := digit_lt j.val rows[i.val]!.1
    have h₂ := digit_lt j.val rows[i.val]!.2
    omega
  · rw [List.all_eq_true] at h
    have lower (i j : Fin n) (hji : j ≤ i) :
        (∑ k : Fin n, W i k * W j k) = if i = j then (w : ℤ) else 0 := by
      have e := h i.val (List.mem_range.mpr i.isLt)
      rw [List.all_eq_true] at e
      have hij : j.val < i.val+1 := by omega
      have := e j.val (List.mem_range.mpr hij)
      simpa [dot_eq _ _ _ hn, W, Fin.ext_iff] using this
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simpa using lower i i le_rfl
    · simp only [hij, if_false, smul_zero]
      rcases le_total j i with e | e
      · simpa [hij] using lower i j e
      · simpa [Ne.symm hij, mul_comm] using lower j i e

theorem of_rows (n w : ℕ) (rows : Array (ℕ × ℕ)) (hn : n < 255)
    (h : (List.range n).all (fun i => (List.range (i+1)).all
      (fun j => dot n rows[i]! rows[j]! == (if i = j then (w : ℤ) else 0))) = true) :
    ∃ W, IsWeighingMatrix (n := n) w W := ⟨_, weighing_rows n w rows hn h⟩

/-- Equal-weight direct sums preserve the ternary entry and Gram conditions. -/
theorem add_orders {a b w : ℕ}
    (hA : ∃ A, IsWeighingMatrix (n := a) w A)
    (hB : ∃ B, IsWeighingMatrix (n := b) w B) :
    ∃ W, IsWeighingMatrix (n := a + b) w W := by
  obtain ⟨A, ha⟩ := hA
  obtain ⟨B, hb⟩ := hB
  let M := Matrix.fromBlocks A 0 0 B
  let e := (finSumFinEquiv (m := a) (n := b)).symm
  have entries : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
    rintro (i|i) (j|j)
    exacts [ha.1 i j, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), hb.1 i j]
  have gram : M * M.transpose = (w : ℤ) • 1 := by
    simp [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ha.2, hb.2,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  refine ⟨M.submatrix e e, fun i j => entries (e i) (e j), ?_⟩
  change M.submatrix e e * M.transpose.submatrix e e = _
  rw [Matrix.submatrix_mul_equiv, gram]
  change (w : ℤ) • (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ).submatrix e e = _
  rw [Matrix.submatrix_one_equiv]

/-- At a fixed weight, orders with multipliers r through 2r−1 generate every multiplier ≥ r. -/
theorem of_interval (r w : ℕ) (hr : 0 < r)
    (hs : ∀ j, r ≤ j → j < 2*r → ∃ W, IsWeighingMatrix (n := 4*j) w W)
    (m : ℕ) (hm : r ≤ m) : ∃ W, IsWeighingMatrix (n := 4*m) w W := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m < 2*r
    · exact hs m hm hsmall
    · have hpart := ih (m-r) (by omega) (by omega)
      have hboth := add_orders (hs r le_rfl (by omega)) hpart
      rwa [show 4*r + 4*(m-r) = 4*m by omega] at hboth

end WeighingMatrix.Catalogue

/- Finite witnesses from Macías-Quintero, arXiv:2610.33976 (2026). -/
namespace WeighingMatrix.Catalogue

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W4_1 : ∃ W, IsWeighingMatrix (n := 4) 1 W :=
  of_rows 4 1 (rotating_rows 1 #[
    (0x1, 0x0, 15),
    (0x2, 0x0, 15),
    (0x4, 0x0, 15),
    (0x8, 0x0, 15)]) (by decide) (by decide +kernel)

theorem weight1 (m : ℕ) (hw : 1 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 1 W := by
  apply of_interval 1 1 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W4_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W4_2 : ∃ W, IsWeighingMatrix (n := 4) 2 W :=
  of_rows 4 2 (rotating_rows 1 #[
    (0x3, 0x0, 15),
    (0x1, 0x2, 15),
    (0xc, 0x0, 15),
    (0x4, 0x8, 15)]) (by decide) (by decide +kernel)

theorem weight2 (m : ℕ) (hw : 2 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 2 W := by
  apply of_interval 1 2 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W4_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W4_3 : ∃ W, IsWeighingMatrix (n := 4) 3 W :=
  of_rows 4 3 (rotating_rows 1 #[
    (0xe, 0x0, 15),
    (0x4, 0x9, 15),
    (0x8, 0x3, 15),
    (0x2, 0x5, 15)]) (by decide) (by decide +kernel)

theorem weight3 (m : ℕ) (hw : 3 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 3 W := by
  apply of_interval 1 3 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W4_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W4_4 : ∃ W, IsWeighingMatrix (n := 4) 4 W :=
  of_rows 4 4 (rotating_rows 1 #[
    (0xf, 0x0, 15),
    (0x5, 0xa, 15),
    (0x3, 0xc, 15),
    (0x9, 0x6, 15)]) (by decide) (by decide +kernel)

theorem weight4 (m : ℕ) (hw : 4 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 4 W := by
  apply of_interval 1 4 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W4_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W8_5 : ∃ W, IsWeighingMatrix (n := 8) 5 W :=
  of_rows 8 5 (rotating_rows 2 #[
    (0x2, 0xb1, 15),
    (0xc8, 0x24, 15),
    (0x2b, 0x10, 15),
    (0x82, 0x4c, 15)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_5 : ∃ W, IsWeighingMatrix (n := 12) 5 W :=
  of_rows 12 5 (rotating_rows 3 #[
    (0x4, 0x981, 3),
    (0xa20, 0x108, 3),
    (0x126, 0x40, 12),
    (0x804, 0x228, 12)]) (by decide) (by decide +kernel)

theorem weight5 (m : ℕ) (hw : 5 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 5 W := by
  apply of_interval 2 5 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W8_5
  · exact W12_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W8_6 : ∃ W, IsWeighingMatrix (n := 8) 6 W :=
  of_rows 8 6 #[
    row 0xee 0x0,
    row 0x44 0x99,
    row 0x88 0x33,
    row 0x22 0x55,
    row 0xe 0xe0,
    row 0x94 0x49,
    row 0x38 0x83,
    row 0x52 0x25] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_6 : ∃ W, IsWeighingMatrix (n := 12) 6 W :=
  of_rows 12 6 (rotating_rows 3 #[
    (0x4, 0x983, 3),
    (0xa20, 0x118, 3),
    (0x126, 0xc0, 12),
    (0x804, 0x628, 12)]) (by decide) (by decide +kernel)

theorem weight6 (m : ℕ) (hw : 6 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 6 W := by
  apply of_interval 2 6 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W8_6
  · exact W12_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W8_7 : ∃ W, IsWeighingMatrix (n := 8) 7 W :=
  of_rows 8 7 #[
    row 0xfe 0x0,
    row 0x2c 0xd1,
    row 0x58 0xa3,
    row 0xb0 0x47,
    row 0x62 0x8d,
    row 0xc4 0x1b,
    row 0x8a 0x35,
    row 0x16 0x69] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_7 : ∃ W, IsWeighingMatrix (n := 12) 7 W :=
  of_rows 12 7 (rotating_rows 3 #[
    (0x4, 0x9a3, 1),
    (0xa24, 0x118, 2),
    (0x126, 0x8c0, 4),
    (0x904, 0x628, 8)]) (by decide) (by decide +kernel)

theorem weight7 (m : ℕ) (hw : 7 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 7 W := by
  apply of_interval 2 7 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W8_7
  · exact W12_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W8_8 : ∃ W, IsWeighingMatrix (n := 8) 8 W :=
  of_rows 8 8 #[
    row 0xff 0x0,
    row 0x55 0xaa,
    row 0x33 0xcc,
    row 0x99 0x66,
    row 0xf 0xf0,
    row 0xa5 0x5a,
    row 0xc3 0x3c,
    row 0x69 0x96] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_8 : ∃ W, IsWeighingMatrix (n := 12) 8 W :=
  of_rows 12 8 (rotating_rows 3 #[
    (0xc, 0xda1, 1),
    (0xa24, 0x149, 2),
    (0x52e, 0x840, 4),
    (0x906, 0x2a8, 8)]) (by decide) (by decide +kernel)

theorem weight8 (m : ℕ) (hw : 8 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 8 W := by
  apply of_interval 2 8 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W8_8
  · exact W12_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_9 : ∃ W, IsWeighingMatrix (n := 12) 9 W :=
  of_rows 12 9 (rotating_rows 3 #[
    (0x20c, 0x9e1, 5),
    (0xea4, 0x109, 10),
    (0x527, 0x850, 5),
    (0x904, 0x2b9, 10)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_9 : ∃ W, IsWeighingMatrix (n := 16) 9 W :=
  of_rows 16 9 #[
    row 0xeee0 0x0,
    row 0x4440 0x9990,
    row 0x8880 0x3330,
    row 0x2220 0x5550,
    row 0xe00 0xe00e,
    row 0x9409 0x4904,
    row 0x3803 0x8308,
    row 0x5205 0x2502,
    row 0xe000 0xee,
    row 0x4099 0x9044,
    row 0x8033 0x3088,
    row 0x2055 0x5022,
    row 0xe0 0xe0e,
    row 0x949 0x494,
    row 0x383 0x838,
    row 0x525 0x252] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_9 : ∃ W, IsWeighingMatrix (n := 20) 9 W :=
  of_rows 20 9 (rotating_rows 5 #[
    (0x34, 0x7203, 9),
    (0x98290, 0x61, 6),
    (0x4501c, 0x80c00, 6),
    (0xa4000, 0x1a260, 9)]) (by decide) (by decide +kernel)

theorem weight9 (m : ℕ) (hw : 9 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 9 W := by
  apply of_interval 3 9 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W12_9
  · exact W16_9
  · exact W20_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_10 : ∃ W, IsWeighingMatrix (n := 12) 10 W :=
  of_rows 12 10 (rotating_rows 3 #[
    (0x20c, 0xde1, 5),
    (0xea4, 0x149, 10),
    (0x52f, 0x850, 5),
    (0x906, 0x2b9, 10)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_10 : ∃ W, IsWeighingMatrix (n := 16) 10 W :=
  of_rows 16 10 #[
    row 0x202 0xb1b1,
    row 0x101 0x7272,
    row 0xc8c8 0x2424,
    row 0xc4c4 0x1818,
    row 0x2b2b 0x1010,
    row 0x1717 0x2020,
    row 0x8282 0x4c4c,
    row 0x4141 0x8c8c,
    row 0xb102 0x2b1,
    row 0x7201 0x172,
    row 0x24c8 0xc824,
    row 0x18c4 0xc418,
    row 0x102b 0x2b10,
    row 0x2017 0x1720,
    row 0x4c82 0x824c,
    row 0x8c41 0x418c] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_10 : ∃ W, IsWeighingMatrix (n := 20) 10 W :=
  of_rows 20 10 (rotating_rows 5 #[
    (0x10014, 0xc7009, 3),
    (0x99280, 0x4520, 3),
    (0x523c, 0x2480, 12),
    (0xa0018, 0x48262, 12)]) (by decide) (by decide +kernel)

theorem weight10 (m : ℕ) (hw : 10 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 10 W := by
  apply of_interval 3 10 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W12_10
  · exact W16_10
  · exact W20_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_11 : ∃ W, IsWeighingMatrix (n := 12) 11 W :=
  of_rows 12 11 #[
    row 0xffe 0x0,
    row 0x474 0xb89,
    row 0x8e8 0x713,
    row 0x1d2 0xe25,
    row 0x3a4 0xc4b,
    row 0x748 0x897,
    row 0xe90 0x12f,
    row 0xd22 0x25d,
    row 0xa46 0x4b9,
    row 0x48e 0x971,
    row 0x91c 0x2e3,
    row 0x23a 0x5c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_11 : ∃ W, IsWeighingMatrix (n := 16) 11 W :=
  of_rows 16 11 (rotating_rows 4 #[
    (0x1c, 0x8ea3, 1),
    (0xb0ca, 0x831, 2),
    (0x4c8e, 0xa300, 4),
    (0xca08, 0x34b0, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_11 : ∃ W, IsWeighingMatrix (n := 20) 11 W :=
  of_rows 20 11 (rotating_rows 5 #[
    (0x10014, 0xc700b, 3),
    (0x99280, 0x4560, 3),
    (0x523c, 0x2c80, 12),
    (0xa0018, 0x58262, 12)]) (by decide) (by decide +kernel)

theorem weight11 (m : ℕ) (hw : 11 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 11 W := by
  apply of_interval 3 11 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W12_11
  · exact W16_11
  · exact W20_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W12_12 : ∃ W, IsWeighingMatrix (n := 12) 12 W :=
  of_rows 12 12 #[
    row 0xfff 0x0,
    row 0x476 0xb89,
    row 0x8ec 0x713,
    row 0x1da 0xe25,
    row 0x3b4 0xc4b,
    row 0x768 0x897,
    row 0xed0 0x12f,
    row 0xda2 0x25d,
    row 0xb46 0x4b9,
    row 0x68e 0x971,
    row 0xd1c 0x2e3,
    row 0xa3a 0x5c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_12 : ∃ W, IsWeighingMatrix (n := 16) 12 W :=
  of_rows 16 12 #[
    row 0xeeee 0x0,
    row 0x4444 0x9999,
    row 0x8888 0x3333,
    row 0x2222 0x5555,
    row 0xe0e 0xe0e0,
    row 0x9494 0x4949,
    row 0x3838 0x8383,
    row 0x5252 0x2525,
    row 0xee 0xee00,
    row 0x9944 0x4499,
    row 0x3388 0x8833,
    row 0x5522 0x2255,
    row 0xe00e 0xee0,
    row 0x4994 0x9449,
    row 0x8338 0x3883,
    row 0x2552 0x5225] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_12 : ∃ W, IsWeighingMatrix (n := 20) 12 W :=
  of_rows 20 12 (rotating_rows 5 #[
    (0x10014, 0xc720b, 1),
    (0x99290, 0x4560, 2),
    (0x523c, 0x82c80, 4),
    (0xa4018, 0x58262, 8)]) (by decide) (by decide +kernel)

theorem weight12 (m : ℕ) (hw : 12 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 12 W := by
  apply of_interval 3 12 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W12_12
  · exact W16_12
  · exact W20_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_13 : ∃ W, IsWeighingMatrix (n := 16) 13 W :=
  of_rows 16 13 (rotating_rows 4 #[
    (0x118, 0xaec7, 9),
    (0xb08c, 0x4a71, 6),
    (0x48ae, 0x9701, 6),
    (0x894a, 0x74b0, 9)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_13 : ∃ W, IsWeighingMatrix (n := 20) 13 W :=
  of_rows 20 13 (rotating_rows 5 #[
    (0x80a8, 0xe7241, 1),
    (0x9a112, 0x4c25, 2),
    (0x5227c, 0xa0500, 4),
    (0x4501c, 0xaa61, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_13 : ∃ W, IsWeighingMatrix (n := 24) 13 W :=
  of_rows 24 13 (rotating_rows 6 #[
    (0x402a0, 0xe38901, 1),
    (0x8d0824, 0x2304a, 2),
    (0x2a08f8, 0x901400, 4),
    (0x824038, 0x4a8c1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_13 : ∃ W, IsWeighingMatrix (n := 28) 13 W :=
  of_rows 28 13 (rotating_rows 7 #[
    (0x21150b2, 0x1080300, 1),
    (0x209906, 0xd010021, 2),
    (0x42c8220, 0x3000145, 4),
    (0x6463408, 0x84090, 8)]) (by decide) (by decide +kernel)

theorem weight13 (m : ℕ) (hw : 13 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 13 W := by
  apply of_interval 4 13 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W16_13
  · exact W20_13
  · exact W24_13
  · exact W28_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_14 : ∃ W, IsWeighingMatrix (n := 16) 14 W :=
  of_rows 16 14 #[
    row 0xfefe 0x0,
    row 0x2c2c 0xd1d1,
    row 0x5858 0xa3a3,
    row 0xb0b0 0x4747,
    row 0x6262 0x8d8d,
    row 0xc4c4 0x1b1b,
    row 0x8a8a 0x3535,
    row 0x1616 0x6969,
    row 0xfe 0xfe00,
    row 0xd12c 0x2cd1,
    row 0xa358 0x58a3,
    row 0x47b0 0xb047,
    row 0x8d62 0x628d,
    row 0x1bc4 0xc41b,
    row 0x358a 0x8a35,
    row 0x6916 0x1669] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_14 : ∃ W, IsWeighingMatrix (n := 20) 14 W :=
  of_rows 20 14 (rotating_rows 5 #[
    (0x80b0, 0xe7243, 1),
    (0x9a212, 0x4c65, 2),
    (0x5427c, 0xa0d00, 4),
    (0x8501c, 0x1aa61, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_14 : ∃ W, IsWeighingMatrix (n := 24) 14 W :=
  of_rows 24 14 #[
    row 0x4004 0x9a39a3,
    row 0x1001 0x4d64d6,
    row 0x2002 0x34d34d,
    row 0xa24a24 0x118118,
    row 0xc0ac0a 0xb00b0,
    row 0x611611 0x68068,
    row 0x126126 0x8c08c0,
    row 0x53053 0x580580,
    row 0x8d08d 0x340340,
    row 0x904904 0x628628,
    row 0x282282 0xc30c30,
    row 0x441441 0xa18a18,
    row 0x9a3004 0x49a3,
    row 0x4d6001 0x14d6,
    row 0x34d002 0x234d,
    row 0x118a24 0xa24118,
    row 0xb0c0a 0xc0a0b0,
    row 0x68611 0x611068,
    row 0x8c0126 0x1268c0,
    row 0x580053 0x53580,
    row 0x34008d 0x8d340,
    row 0x628904 0x904628,
    row 0xc30282 0x282c30,
    row 0xa18441 0x441a18] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_14 : ∃ W, IsWeighingMatrix (n := 28) 14 W :=
  of_rows 28 14 (rotating_rows 7 #[
    (0x4718b01, 0xb020000, 1),
    (0x8c4080, 0xb118016, 2),
    (0x3406308, 0x18c6, 4),
    (0x202c58, 0x68223, 8)]) (by decide) (by decide +kernel)

theorem weight14 (m : ℕ) (hw : 14 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 14 W := by
  apply of_interval 4 14 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W16_14
  · exact W20_14
  · exact W24_14
  · exact W28_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_15 : ∃ W, IsWeighingMatrix (n := 16) 15 W :=
  of_rows 16 15 #[
    row 0xfffe 0x0,
    row 0xd2d0 0x2d2d,
    row 0xa6a2 0x5959,
    row 0x4e46 0xb1b1,
    row 0x9c8c 0x6363,
    row 0x3a1a 0xc5c5,
    row 0x7434 0x8b8b,
    row 0xe868 0x1717,
    row 0xfe 0xfe01,
    row 0x2dd0 0xd02f,
    row 0x59a2 0xa25d,
    row 0xb146 0x46b9,
    row 0x638c 0x8c73,
    row 0xc51a 0x1ae5,
    row 0x8b34 0x34cb,
    row 0x1768 0x6897] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_15 : ∃ W, IsWeighingMatrix (n := 20) 15 W :=
  of_rows 20 15 (rotating_rows 5 #[
    (0x80b0, 0xe7343, 1),
    (0x9a21a, 0x4c65, 2),
    (0x5427c, 0xa8d00, 4),
    (0x8541c, 0x1aa61, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_15 : ∃ W, IsWeighingMatrix (n := 24) 15 W :=
  of_rows 24 15 (rotating_rows 6 #[
    (0x40068, 0xe38913, 1),
    (0x8d0a24, 0x234c1, 2),
    (0x4288f8, 0x913400, 4),
    (0xa24038, 0x4d08c1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_15 : ∃ W, IsWeighingMatrix (n := 28) 15 W :=
  of_rows 28 15 (rotating_rows 7 #[
    (0xa0320ee, 0x1000411, 1),
    (0x10b708, 0x18108c1, 2),
    (0xc1b8200, 0x84610c, 4),
    (0xdc10608, 0x2380050, 8)]) (by decide) (by decide +kernel)

theorem weight15 (m : ℕ) (hw : 15 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 15 W := by
  apply of_interval 4 15 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W16_15
  · exact W20_15
  · exact W24_15
  · exact W28_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W16_16 : ∃ W, IsWeighingMatrix (n := 16) 16 W :=
  of_rows 16 16 #[
    row 0xffff 0x0,
    row 0x5555 0xaaaa,
    row 0x3333 0xcccc,
    row 0x9999 0x6666,
    row 0xf0f 0xf0f0,
    row 0xa5a5 0x5a5a,
    row 0xc3c3 0x3c3c,
    row 0x6969 0x9696,
    row 0xff 0xff00,
    row 0xaa55 0x55aa,
    row 0xcc33 0x33cc,
    row 0x6699 0x9966,
    row 0xf00f 0xff0,
    row 0x5aa5 0xa55a,
    row 0x3cc3 0xc33c,
    row 0x9669 0x6996] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_16 : ∃ W, IsWeighingMatrix (n := 20) 16 W :=
  of_rows 20 16 (rotating_rows 5 #[
    (0x180b4, 0xc7a43, 1),
    (0xbb292, 0x4465, 2),
    (0x5523e, 0xa0d80, 4),
    (0xa5018, 0x1aae3, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_16 : ∃ W, IsWeighingMatrix (n := 24) 16 W :=
  of_rows 24 16 #[
    row 0xc00c 0xda1da1,
    row 0x21021 0x6d26d2,
    row 0x12012 0xb4cb4c,
    row 0xa24a24 0x149149,
    row 0xc0ac0a 0x194194,
    row 0x611611 0xe20e2,
    row 0x52e52e 0x840840,
    row 0x273273 0x480480,
    row 0x89d89d 0x300300,
    row 0x906906 0x2a82a8,
    row 0x283283 0x470470,
    row 0x445445 0x918918,
    row 0xda100c 0xcda1,
    row 0x6d2021 0x216d2,
    row 0xb4c012 0x12b4c,
    row 0x149a24 0xa24149,
    row 0x194c0a 0xc0a194,
    row 0xe2611 0x6110e2,
    row 0x84052e 0x52e840,
    row 0x480273 0x273480,
    row 0x30089d 0x89d300,
    row 0x2a8906 0x9062a8,
    row 0x470283 0x283470,
    row 0x918445 0x445918] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_16 : ∃ W, IsWeighingMatrix (n := 28) 16 W :=
  of_rows 28 16 (rotating_rows 7 #[
    (0xa02b678, 0x885, 1),
    (0x10bc11, 0x28002ec, 2),
    (0x9be0000, 0x441610a, 4),
    (0xf088a00, 0xb34050, 8)]) (by decide) (by decide +kernel)

theorem weight16 (m : ℕ) (hw : 16 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 16 W := by
  apply of_interval 4 16 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W16_16
  · exact W20_16
  · exact W24_16
  · exact W28_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_17 : ∃ W, IsWeighingMatrix (n := 20) 17 W :=
  of_rows 20 17 (rotating_rows 5 #[
    (0x180b4, 0xe7a43, 1),
    (0xbb292, 0x4c65, 2),
    (0x5527e, 0xa0d80, 4),
    (0xa501c, 0x1aae3, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_17 : ∃ W, IsWeighingMatrix (n := 24) 17 W :=
  of_rows 24 17 (rotating_rows 6 #[
    (0xc0268, 0xe3c911, 1),
    (0x9d8a24, 0x23449, 2),
    (0x4a88fc, 0x911600, 4),
    (0xa24038, 0x4529c3, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_17 : ∃ W, IsWeighingMatrix (n := 28) 17 W :=
  of_rows 28 17 (rotating_rows 7 #[
    (0x426c327, 0x8580010, 1),
    (0x8285380, 0x6d40806, 2),
    (0x309e860, 0x4109b, 4),
    (0x4e01b42, 0x20620a1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_17 : ∃ W, IsWeighingMatrix (n := 32) 17 W :=
  of_rows 32 17 (rotating_rows 8 #[
    (0x47180da, 0x8e2020, 1),
    (0xb810da20, 0x47002080, 2),
    (0x80da008e, 0x2201071, 4),
    (0xda024700, 0x2080b804, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_17 : ∃ W, IsWeighingMatrix (n := 36) 17 W :=
  of_rows 36 17 (rotating_rows 9 #[
    (0x8bc906a0, 0x54240000, 1),
    (0xc82214000, 0x279400083, 2),
    (0x60a80a109, 0x110f2, 4),
    (0x500009e0a, 0x3072011, 8)]) (by decide) (by decide +kernel)

theorem weight17 (m : ℕ) (hw : 17 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 17 W := by
  apply of_interval 5 17 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W20_17
  · exact W24_17
  · exact W28_17
  · exact W32_17
  · exact W36_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_18 : ∃ W, IsWeighingMatrix (n := 20) 18 W :=
  of_rows 20 18 (rotating_rows 5 #[
    (0x180b4, 0xe7b0b, 1),
    (0xbb298, 0x4d65, 2),
    (0x5527e, 0x8ad80, 4),
    (0xa441c, 0x5aae3, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_18 : ∃ W, IsWeighingMatrix (n := 24) 18 W :=
  of_rows 24 18 #[
    row 0x20c20c 0x9e19e1,
    row 0x821821 0x5d25d2,
    row 0x412412 0x3cc3cc,
    row 0xea4ea4 0x109109,
    row 0xe4ae4a 0x94094,
    row 0xf11f11 0x62062,
    row 0x527527 0x850850,
    row 0x257257 0x488488,
    row 0x88f88f 0x320320,
    row 0x904904 0x2b92b9,
    row 0x282282 0x47c47c,
    row 0x441441 0x93a93a,
    row 0x9e120c 0x20c9e1,
    row 0x5d2821 0x8215d2,
    row 0x3cc412 0x4123cc,
    row 0x109ea4 0xea4109,
    row 0x94e4a 0xe4a094,
    row 0x62f11 0xf11062,
    row 0x850527 0x527850,
    row 0x488257 0x257488,
    row 0x32088f 0x88f320,
    row 0x2b9904 0x9042b9,
    row 0x47c282 0x28247c,
    row 0x93a441 0x44193a] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_18 : ∃ W, IsWeighingMatrix (n := 28) 18 W :=
  of_rows 28 18 (rotating_rows 7 #[
    (0x12d29bc, 0x821401, 1),
    (0x891e28, 0x16200d3, 2),
    (0xe4f0408, 0xa05234, 4),
    (0x7814584, 0x3c8209, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_18 : ∃ W, IsWeighingMatrix (n := 32) 18 W :=
  of_rows 32 18 #[
    row 0xeee0eee0 0x0,
    row 0x44404440 0x99909990,
    row 0x88808880 0x33303330,
    row 0x22202220 0x55505550,
    row 0xe000e00 0xe00ee00e,
    row 0x94099409 0x49044904,
    row 0x38033803 0x83088308,
    row 0x52055205 0x25022502,
    row 0xe000e000 0xee00ee,
    row 0x40994099 0x90449044,
    row 0x80338033 0x30883088,
    row 0x20552055 0x50225022,
    row 0xe000e0 0xe0e0e0e,
    row 0x9490949 0x4940494,
    row 0x3830383 0x8380838,
    row 0x5250525 0x2520252,
    row 0xeee0 0xeee00000,
    row 0x99904440 0x44409990,
    row 0x33308880 0x88803330,
    row 0x55502220 0x22205550,
    row 0xe00e0e00 0xe00e00e,
    row 0x49049409 0x94094904,
    row 0x83083803 0x38038308,
    row 0x25025205 0x52052502,
    row 0xeee000 0xe00000ee,
    row 0x90444099 0x40999044,
    row 0x30888033 0x80333088,
    row 0x50222055 0x20555022,
    row 0xe0e00e0 0xe00e0e,
    row 0x4940949 0x9490494,
    row 0x8380383 0x3830838,
    row 0x2520525 0x5250252] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_18 : ∃ W, IsWeighingMatrix (n := 36) 18 W :=
  of_rows 36 18 (rotating_rows 9 #[
    (0x110b25d1, 0x44044028, 1),
    (0xc0103a220, 0x210405192, 2),
    (0xa4f442101, 0x20a08042, 4),
    (0xe88108408, 0x145270002, 8)]) (by decide) (by decide +kernel)

theorem weight18 (m : ℕ) (hw : 18 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 18 W := by
  apply of_interval 5 18 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W20_18
  · exact W24_18
  · exact W28_18
  · exact W32_18
  · exact W36_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_19 : ∃ W, IsWeighingMatrix (n := 20) 19 W :=
  of_rows 20 19 #[
    row 0xffffe 0x0,
    row 0x615e4 0x9ea19,
    row 0xc2bc8 0x3d433,
    row 0x85792 0x7a865,
    row 0xaf26 0xf50c9,
    row 0x15e4c 0xea193,
    row 0x2bc98 0xd4327,
    row 0x57930 0xa864f,
    row 0xaf260 0x50c9f,
    row 0x5e4c2 0xa193d,
    row 0xbc984 0x4327b,
    row 0x7930a 0x864f5,
    row 0xf2614 0xc9eb,
    row 0xe4c2a 0x193d5,
    row 0xc9856 0x327a9,
    row 0x930ae 0x64f51,
    row 0x2615e 0xc9ea1,
    row 0x4c2bc 0x93d43,
    row 0x98578 0x27a87,
    row 0x30af2 0x4f50d] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_19 : ∃ W, IsWeighingMatrix (n := 24) 19 W :=
  of_rows 24 19 (rotating_rows 6 #[
    (0x41164, 0xf3ca0b, 1),
    (0x9d0928, 0x4272c5, 2),
    (0x5249fc, 0x88b401, 4),
    (0x92243c, 0x2d49c1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_19 : ∃ W, IsWeighingMatrix (n := 28) 19 W :=
  of_rows 28 19 (rotating_rows 7 #[
    (0xdc85417, 0x2010168, 1),
    (0x1174b82, 0x420b428, 2),
    (0xa5c104, 0x21a2ea1, 4),
    (0x2e41090, 0xd01446e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_19 : ∃ W, IsWeighingMatrix (n := 32) 19 W :=
  of_rows 32 19 (rotating_rows 8 #[
    (0x597a6880, 0x26800500, 1),
    (0x804d8005, 0x2f320068, 2),
    (0xb803280, 0x50004d7a, 4),
    (0x80502f26, 0xb8059, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_19 : ∃ W, IsWeighingMatrix (n := 36) 19 W :=
  of_rows 36 19 (rotating_rows 9 #[
    (0xc8042741d, 0x208000960, 1),
    (0x4243a04, 0x420ac13a, 2),
    (0xae0750400, 0x105821210, 4),
    (0xe8801041, 0xb05700190, 8)]) (by decide) (by decide +kernel)

theorem weight19 (m : ℕ) (hw : 19 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 19 W := by
  apply of_interval 5 19 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W20_19
  · exact W24_19
  · exact W28_19
  · exact W32_19
  · exact W36_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W20_20 : ∃ W, IsWeighingMatrix (n := 20) 20 W :=
  of_rows 20 20 #[
    row 0xfffff 0x0,
    row 0x615e6 0x9ea19,
    row 0xc2bcc 0x3d433,
    row 0x8579a 0x7a865,
    row 0xaf36 0xf50c9,
    row 0x15e6c 0xea193,
    row 0x2bcd8 0xd4327,
    row 0x579b0 0xa864f,
    row 0xaf360 0x50c9f,
    row 0x5e6c2 0xa193d,
    row 0xbcd84 0x4327b,
    row 0x79b0a 0x864f5,
    row 0xf3614 0xc9eb,
    row 0xe6c2a 0x193d5,
    row 0xcd856 0x327a9,
    row 0x9b0ae 0x64f51,
    row 0x3615e 0xc9ea1,
    row 0x6c2bc 0x93d43,
    row 0xd8578 0x27a87,
    row 0xb0af2 0x4f50d] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_20 : ∃ W, IsWeighingMatrix (n := 24) 20 W :=
  of_rows 24 20 #[
    row 0x20c20c 0xde1de1,
    row 0x821821 0x7d27d2,
    row 0x412412 0xbccbcc,
    row 0xea4ea4 0x149149,
    row 0xe4ae4a 0x194194,
    row 0xf11f11 0xe20e2,
    row 0x52f52f 0x850850,
    row 0x277277 0x488488,
    row 0x89f89f 0x320320,
    row 0x906906 0x2b92b9,
    row 0x283283 0x47c47c,
    row 0x445445 0x93a93a,
    row 0xde120c 0x20cde1,
    row 0x7d2821 0x8217d2,
    row 0xbcc412 0x412bcc,
    row 0x149ea4 0xea4149,
    row 0x194e4a 0xe4a194,
    row 0xe2f11 0xf110e2,
    row 0x85052f 0x52f850,
    row 0x488277 0x277488,
    row 0x32089f 0x89f320,
    row 0x2b9906 0x9062b9,
    row 0x47c283 0x28347c,
    row 0x93a445 0x44593a] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_20 : ∃ W, IsWeighingMatrix (n := 28) 20 W :=
  of_rows 28 20 (rotating_rows 7 #[
    (0xa22ad67, 0x4804218, 1),
    (0x418b384, 0x2824c5a, 2),
    (0xad9c481, 0x106310a, 4),
    (0xce20a24, 0x3159051, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_20 : ∃ W, IsWeighingMatrix (n := 32) 20 W :=
  of_rows 32 20 #[
    row 0x2020202 0xb1b1b1b1,
    row 0x1010101 0x72727272,
    row 0xc8c8c8c8 0x24242424,
    row 0xc4c4c4c4 0x18181818,
    row 0x2b2b2b2b 0x10101010,
    row 0x17171717 0x20202020,
    row 0x82828282 0x4c4c4c4c,
    row 0x41414141 0x8c8c8c8c,
    row 0xb102b102 0x2b102b1,
    row 0x72017201 0x1720172,
    row 0x24c824c8 0xc824c824,
    row 0x18c418c4 0xc418c418,
    row 0x102b102b 0x2b102b10,
    row 0x20172017 0x17201720,
    row 0x4c824c82 0x824c824c,
    row 0x8c418c41 0x418c418c,
    row 0xb1b10202 0x202b1b1,
    row 0x72720101 0x1017272,
    row 0x2424c8c8 0xc8c82424,
    row 0x1818c4c4 0xc4c41818,
    row 0x10102b2b 0x2b2b1010,
    row 0x20201717 0x17172020,
    row 0x4c4c8282 0x82824c4c,
    row 0x8c8c4141 0x41418c8c,
    row 0x2b1b102 0xb10202b1,
    row 0x1727201 0x72010172,
    row 0xc82424c8 0x24c8c824,
    row 0xc41818c4 0x18c4c418,
    row 0x2b10102b 0x102b2b10,
    row 0x17202017 0x20171720,
    row 0x824c4c82 0x4c82824c,
    row 0x418c8c41 0x8c41418c] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_20 : ∃ W, IsWeighingMatrix (n := 36) 20 W :=
  of_rows 36 20 (rotating_rows 9 #[
    (0x4844eea08, 0x301801401, 1),
    (0x3024100a, 0xe40180375, 2),
    (0xd70200c60, 0x280041313, 4),
    (0x41439060, 0xeb80c90, 8)]) (by decide) (by decide +kernel)

theorem weight20 (m : ℕ) (hw : 20 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 20 W := by
  apply of_interval 5 20 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W20_20
  · exact W24_20
  · exact W28_20
  · exact W32_20
  · exact W36_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_21 : ∃ W, IsWeighingMatrix (n := 24) 21 W :=
  of_rows 24 21 (rotating_rows 6 #[
    (0xc1164, 0xf3ea0b, 1),
    (0xbd8928, 0x4272c5, 2),
    (0x5249fe, 0x88b601, 4),
    (0x92243c, 0x2d4bc3, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_21 : ∃ W, IsWeighingMatrix (n := 28) 21 W :=
  of_rows 28 21 (rotating_rows 7 #[
    (0x64be32e, 0x1140441, 1),
    (0x844d708, 0x7a120c6, 2),
    (0xb0b8250, 0x9049af, 4),
    (0x5c11e88, 0x8362132, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_21 : ∃ W, IsWeighingMatrix (n := 32) 21 W :=
  of_rows 32 21 #[
    row 0xfefefe00 0x0,
    row 0x2c2c2c00 0xd1d1d100,
    row 0x58585800 0xa3a3a300,
    row 0xb0b0b000 0x47474700,
    row 0x62626200 0x8d8d8d00,
    row 0xc4c4c400 0x1b1b1b00,
    row 0x8a8a8a00 0x35353500,
    row 0x16161600 0x69696900,
    row 0xfe0000 0xfe0000fe,
    row 0xd12c00d1 0x2cd1002c,
    row 0xa35800a3 0x58a30058,
    row 0x47b00047 0xb04700b0,
    row 0x8d62008d 0x628d0062,
    row 0x1bc4001b 0xc41b00c4,
    row 0x358a0035 0x8a35008a,
    row 0x69160069 0x16690016,
    row 0xfe000000 0xfefe,
    row 0x2c00d1d1 0xd1002c2c,
    row 0x5800a3a3 0xa3005858,
    row 0xb0004747 0x4700b0b0,
    row 0x62008d8d 0x8d006262,
    row 0xc4001b1b 0x1b00c4c4,
    row 0x8a003535 0x35008a8a,
    row 0x16006969 0x69001616,
    row 0xfe00 0xfe00fe,
    row 0xd12cd1 0x2cd12c,
    row 0xa358a3 0x58a358,
    row 0x47b047 0xb047b0,
    row 0x8d628d 0x628d62,
    row 0x1bc41b 0xc41bc4,
    row 0x358a35 0x8a358a,
    row 0x691669 0x166916] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_21 : ∃ W, IsWeighingMatrix (n := 36) 21 W :=
  of_rows 36 21 (rotating_rows 9 #[
    (0x28e07470e, 0x800089011, 1),
    (0x2022a1c48, 0xc0c0023a3, 2),
    (0xe2c3a0002, 0x90451581, 4),
    (0x8704b0300, 0x8f148051, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_21 : ∃ W, IsWeighingMatrix (n := 40) 21 W :=
  of_rows 40 21 (rotating_rows 10 #[
    (0xe46510292c, 0x1902800002, 1),
    (0xa3134b000, 0xc504c0080a, 2),
    (0x2812c13028, 0x2c4e51, 4),
    (0x4b000c5064, 0x8a00a391, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_21 : ∃ W, IsWeighingMatrix (n := 44) 21 W :=
  of_rows 44 21 (rotating_rows 11 #[
    (0x1501490fb, 0x8406304, 9),
    (0x4200007d80c, 0x81400182292, 6),
    (0x24a3ec00021, 0x180c1000540, 6),
    (0x1f630205000, 0x60849508000, 9)]) (by decide) (by decide +kernel)

theorem weight21 (m : ℕ) (hw : 21 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 21 W := by
  apply of_interval 6 21 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W24_21
  · exact W28_21
  · exact W32_21
  · exact W36_21
  · exact W40_21
  · exact W44_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_22 : ∃ W, IsWeighingMatrix (n := 24) 22 W :=
  of_rows 24 22 #[
    row 0xffeffe 0x0,
    row 0x474474 0xb89b89,
    row 0x8e88e8 0x713713,
    row 0x1d21d2 0xe25e25,
    row 0x3a43a4 0xc4bc4b,
    row 0x748748 0x897897,
    row 0xe90e90 0x12f12f,
    row 0xd22d22 0x25d25d,
    row 0xa46a46 0x4b94b9,
    row 0x48e48e 0x971971,
    row 0x91c91c 0x2e32e3,
    row 0x23a23a 0x5c55c5,
    row 0xffe 0xffe000,
    row 0xb89474 0x474b89,
    row 0x7138e8 0x8e8713,
    row 0xe251d2 0x1d2e25,
    row 0xc4b3a4 0x3a4c4b,
    row 0x897748 0x748897,
    row 0x12fe90 0xe9012f,
    row 0x25dd22 0xd2225d,
    row 0x4b9a46 0xa464b9,
    row 0x97148e 0x48e971,
    row 0x2e391c 0x91c2e3,
    row 0x5c523a 0x23a5c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_22 : ∃ W, IsWeighingMatrix (n := 28) 22 W :=
  of_rows 28 22 (rotating_rows 7 #[
    (0x9f293b4, 0x4086441, 1),
    (0x43f1a48, 0xa8060a7, 2),
    (0x72d00a1, 0x8907e4a, 4),
    (0x6912a20, 0x82e50cf, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_22 : ∃ W, IsWeighingMatrix (n := 32) 22 W :=
  of_rows 32 22 #[
    row 0x1c001c 0x8ea38ea3,
    row 0x890089 0x47564756,
    row 0x430043 0x2bac2bac,
    row 0x260026 0x1d591d59,
    row 0xb0cab0ca 0x8310831,
    row 0xd095d095 0x4680468,
    row 0xe03ae03a 0x2c402c4,
    row 0x70657065 0x1920192,
    row 0x4c8e4c8e 0xa300a300,
    row 0x29472947 0x56005600,
    row 0x132b132b 0xac00ac00,
    row 0x861d861d 0x59005900,
    row 0xca08ca08 0x34b034b0,
    row 0x95049504 0x62d062d0,
    row 0x3a023a02 0xc1e0c1e0,
    row 0x65016501 0x98709870,
    row 0x8ea3001c 0x1c8ea3,
    row 0x47560089 0x894756,
    row 0x2bac0043 0x432bac,
    row 0x1d590026 0x261d59,
    row 0x831b0ca 0xb0ca0831,
    row 0x468d095 0xd0950468,
    row 0x2c4e03a 0xe03a02c4,
    row 0x1927065 0x70650192,
    row 0xa3004c8e 0x4c8ea300,
    row 0x56002947 0x29475600,
    row 0xac00132b 0x132bac00,
    row 0x5900861d 0x861d5900,
    row 0x34b0ca08 0xca0834b0,
    row 0x62d09504 0x950462d0,
    row 0xc1e03a02 0x3a02c1e0,
    row 0x98706501 0x65019870] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_22 : ∃ W, IsWeighingMatrix (n := 36) 22 W :=
  of_rows 36 22 (rotating_rows 9 #[
    (0xc15021a7b, 0xa000a484, 1),
    (0x504f652, 0x810a1090d, 2),
    (0xd81ec5000, 0x252128340, 4),
    (0x3d92a0414, 0x426c00182, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_22 : ∃ W, IsWeighingMatrix (n := 40) 22 W :=
  of_rows 40 22 #[
    row 0x1001410014 0xc700bc700b,
    row 0x800908009 0x6381663816,
    row 0x8001280012 0x31c0d31c0d,
    row 0x4000540005 0x1cc1a1cc1a,
    row 0x2000a2000a 0x8e4158e415,
    row 0x9928099280 0x456004560,
    row 0xc8920c8920 0x62c0062c0,
    row 0xe0640e0640 0x31a0031a0,
    row 0x740a0740a0 0x1b4001b40,
    row 0x3a1403a140 0xea000ea0,
    row 0x523c0523c 0x2c8002c80,
    row 0x270e0270e 0x584005840,
    row 0x498704987 0x342003420,
    row 0x14d3014d3 0x6a0006a00,
    row 0x287902879 0x550005500,
    row 0xa0018a0018 0x5826258262,
    row 0x4800c4800c 0xb0321b0321,
    row 0x9000690006 0x6839068390,
    row 0x2800328003 0xd01c8d01c8,
    row 0x5001150011 0xa80e4a80e4,
    row 0xc700b10014 0x10014c700b,
    row 0x6381608009 0x800963816,
    row 0x31c0d80012 0x8001231c0d,
    row 0x1cc1a40005 0x400051cc1a,
    row 0x8e4152000a 0x2000a8e415,
    row 0x456099280 0x9928004560,
    row 0x62c0c8920 0xc8920062c0,
    row 0x31a0e0640 0xe0640031a0,
    row 0x1b40740a0 0x740a001b40,
    row 0xea03a140 0x3a14000ea0,
    row 0x2c800523c 0x523c02c80,
    row 0x58400270e 0x270e05840,
    row 0x342004987 0x498703420,
    row 0x6a00014d3 0x14d306a00,
    row 0x550002879 0x287905500,
    row 0x58262a0018 0xa001858262,
    row 0xb03214800c 0x4800cb0321,
    row 0x6839090006 0x9000668390,
    row 0xd01c828003 0x28003d01c8,
    row 0xa80e450011 0x50011a80e4] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_22 : ∃ W, IsWeighingMatrix (n := 44) 22 W :=
  of_rows 44 22 (rotating_rows 11 #[
    (0x64220b5e090, 0xa804081800, 1),
    (0x4084c48103, 0x2082a0006bc, 2),
    (0x9ea24054010, 0x60400109882, 4),
    (0x120c0882054, 0x13d410321, 8)]) (by decide) (by decide +kernel)

theorem weight22 (m : ℕ) (hw : 22 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 22 W := by
  apply of_interval 6 22 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W24_22
  · exact W28_22
  · exact W32_22
  · exact W36_22
  · exact W40_22
  · exact W44_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_23 : ∃ W, IsWeighingMatrix (n := 24) 23 W :=
  of_rows 24 23 #[
    row 0xfffffe 0x0,
    row 0xa66bc 0xf59941,
    row 0x14cd78 0xeb3283,
    row 0x299af0 0xd66507,
    row 0x5335e0 0xacca0f,
    row 0xa66bc0 0x59941f,
    row 0x4cd782 0xb3283d,
    row 0x99af04 0x66507b,
    row 0x335e0a 0xcca0f5,
    row 0x66bc14 0x9941eb,
    row 0xcd7828 0x3283d7,
    row 0x9af052 0x6507ad,
    row 0x35e0a6 0xca0f59,
    row 0x6bc14c 0x941eb3,
    row 0xd78298 0x283d67,
    row 0xaf0532 0x507acd,
    row 0x5e0a66 0xa0f599,
    row 0xbc14cc 0x41eb33,
    row 0x78299a 0x83d665,
    row 0xf05334 0x7accb,
    row 0xe0a66a 0xf5995,
    row 0xc14cd6 0x1eb329,
    row 0x8299ae 0x3d6651,
    row 0x5335e 0x7acca1] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_23 : ∃ W, IsWeighingMatrix (n := 28) 23 W :=
  of_rows 28 23 (rotating_rows 7 #[
    (0xd4b9d1d, 0x2106062, 1),
    (0xc154ec0, 0x3a0b13a, 2),
    (0x2e74141, 0x818aaae, 4),
    (0x3b00e90, 0xc45f06a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_23 : ∃ W, IsWeighingMatrix (n := 32) 23 W :=
  of_rows 32 23 (rotating_rows 8 #[
    (0x3847956e, 0x40206890, 1),
    (0x20e6e68, 0x71019095, 2),
    (0xd46e0120, 0xb900e47, 4),
    (0x6e0b7140, 0x90d40238, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_23 : ∃ W, IsWeighingMatrix (n := 36) 23 W :=
  of_rows 36 23 (rotating_rows 9 #[
    (0x9ec39282c, 0x610060102, 1),
    (0x406f05900, 0xb810e0494, 2),
    (0x148b08601, 0x8040b790e, 4),
    (0x16402e0c2, 0x810a5013d, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_23 : ∃ W, IsWeighingMatrix (n := 40) 23 W :=
  of_rows 40 23 (rotating_rows 10 #[
    (0x904ae5c08d, 0x21082602, 1),
    (0x8430423609, 0x3a80080970, 2),
    (0x748d00210, 0xc8202c10ae, 4),
    (0x237203a800, 0x8081d84241, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_23 : ∃ W, IsWeighingMatrix (n := 44) 23 W :=
  of_rows 44 23 (rotating_rows 11 #[
    (0x902635f5001, 0x58020a800, 1),
    (0x80381000c15, 0x58c400003ea, 2),
    (0x2be00480600, 0xd400030218d, 4),
    (0x3a8163002, 0x57e00c81, 8)]) (by decide) (by decide +kernel)

theorem weight23 (m : ℕ) (hw : 23 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 23 W := by
  apply of_interval 6 23 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W24_23
  · exact W28_23
  · exact W32_23
  · exact W36_23
  · exact W40_23
  · exact W44_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W24_24 : ∃ W, IsWeighingMatrix (n := 24) 24 W :=
  of_rows 24 24 #[
    row 0xffffff 0x0,
    row 0x476476 0xb89b89,
    row 0x8ec8ec 0x713713,
    row 0x1da1da 0xe25e25,
    row 0x3b43b4 0xc4bc4b,
    row 0x768768 0x897897,
    row 0xed0ed0 0x12f12f,
    row 0xda2da2 0x25d25d,
    row 0xb46b46 0x4b94b9,
    row 0x68e68e 0x971971,
    row 0xd1cd1c 0x2e32e3,
    row 0xa3aa3a 0x5c55c5,
    row 0xfff 0xfff000,
    row 0xb89476 0x476b89,
    row 0x7138ec 0x8ec713,
    row 0xe251da 0x1dae25,
    row 0xc4b3b4 0x3b4c4b,
    row 0x897768 0x768897,
    row 0x12fed0 0xed012f,
    row 0x25dda2 0xda225d,
    row 0x4b9b46 0xb464b9,
    row 0x97168e 0x68e971,
    row 0x2e3d1c 0xd1c2e3,
    row 0x5c5a3a 0xa3a5c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_24 : ∃ W, IsWeighingMatrix (n := 28) 24 W :=
  of_rows 28 24 (rotating_rows 7 #[
    (0xaa7e9b2, 0x150060d, 1),
    (0x81a990c, 0x7c506d3, 2),
    (0xe4c8a40, 0x183751f, 4),
    (0x6431f0a, 0x1bca055, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_24 : ∃ W, IsWeighingMatrix (n := 32) 24 W :=
  of_rows 32 24 #[
    row 0xeeeeeeee 0x0,
    row 0x44444444 0x99999999,
    row 0x88888888 0x33333333,
    row 0x22222222 0x55555555,
    row 0xe0e0e0e 0xe0e0e0e0,
    row 0x94949494 0x49494949,
    row 0x38383838 0x83838383,
    row 0x52525252 0x25252525,
    row 0xee00ee 0xee00ee00,
    row 0x99449944 0x44994499,
    row 0x33883388 0x88338833,
    row 0x55225522 0x22552255,
    row 0xe00ee00e 0xee00ee0,
    row 0x49944994 0x94499449,
    row 0x83388338 0x38833883,
    row 0x25522552 0x52255225,
    row 0xeeee 0xeeee0000,
    row 0x99994444 0x44449999,
    row 0x33338888 0x88883333,
    row 0x55552222 0x22225555,
    row 0xe0e00e0e 0xe0ee0e0,
    row 0x49499494 0x94944949,
    row 0x83833838 0x38388383,
    row 0x25255252 0x52522525,
    row 0xee0000ee 0xeeee00,
    row 0x44999944 0x99444499,
    row 0x88333388 0x33888833,
    row 0x22555522 0x55222255,
    row 0xee0e00e 0xe00e0ee0,
    row 0x94494994 0x49949449,
    row 0x38838338 0x83383883,
    row 0x52252552 0x25525225] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_24 : ∃ W, IsWeighingMatrix (n := 36) 24 W :=
  of_rows 36 24 (rotating_rows 9 #[
    (0x513ca8d8a, 0xc317000, 1),
    (0x9811714b8, 0x27a000146, 2),
    (0xb1629010c, 0xe8008af2, 4),
    (0xc50749e01, 0x58a60a2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_24 : ∃ W, IsWeighingMatrix (n := 40) 24 W :=
  of_rows 40 24 #[
    row 0x1001410014 0xc720bc720b,
    row 0x800908009 0x6391663916,
    row 0x8001280012 0x31c8d31c8d,
    row 0x4000540005 0x1cc5a1cc5a,
    row 0x2000a2000a 0x8e4358e435,
    row 0x9929099290 0x456004560,
    row 0xc8928c8928 0x62c0062c0,
    row 0xe0644e0644 0x31a0031a0,
    row 0x740a2740a2 0x1b4001b40,
    row 0x3a1413a141 0xea000ea0,
    row 0x523c0523c 0x82c8082c80,
    row 0x270e0270e 0x4584045840,
    row 0x498704987 0x2342023420,
    row 0x14d3014d3 0x16a0016a00,
    row 0x287902879 0xd5000d500,
    row 0xa4018a4018 0x5826258262,
    row 0x4a00c4a00c 0xb0321b0321,
    row 0x9100691006 0x6839068390,
    row 0x2880328803 0xd01c8d01c8,
    row 0x5041150411 0xa80e4a80e4,
    row 0xc720b10014 0x10014c720b,
    row 0x6391608009 0x800963916,
    row 0x31c8d80012 0x8001231c8d,
    row 0x1cc5a40005 0x400051cc5a,
    row 0x8e4352000a 0x2000a8e435,
    row 0x456099290 0x9929004560,
    row 0x62c0c8928 0xc8928062c0,
    row 0x31a0e0644 0xe0644031a0,
    row 0x1b40740a2 0x740a201b40,
    row 0xea03a141 0x3a14100ea0,
    row 0x82c800523c 0x523c82c80,
    row 0x458400270e 0x270e45840,
    row 0x2342004987 0x498723420,
    row 0x16a00014d3 0x14d316a00,
    row 0xd50002879 0x28790d500,
    row 0x58262a4018 0xa401858262,
    row 0xb03214a00c 0x4a00cb0321,
    row 0x6839091006 0x9100668390,
    row 0xd01c828803 0x28803d01c8,
    row 0xa80e450411 0x50411a80e4] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_24 : ∃ W, IsWeighingMatrix (n := 44) 24 W :=
  of_rows 44 24 (rotating_rows 11 #[
    (0xa1219be448, 0x24014041801, 1),
    (0x500a224083, 0xb0804800b7c, 2),
    (0x1f712009050, 0x60800414486, 4),
    (0x890c12c2120, 0x23ec14050, 8)]) (by decide) (by decide +kernel)

theorem weight24 (m : ℕ) (hw : 24 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 24 W := by
  apply of_interval 6 24 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W24_24
  · exact W28_24
  · exact W32_24
  · exact W36_24
  · exact W40_24
  · exact W44_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_25 : ∃ W, IsWeighingMatrix (n := 28) 25 W :=
  of_rows 28 25 (rotating_rows 7 #[
    (0xfd17831, 0x2a86cc, 1),
    (0x2b7d88d, 0xd082670, 2),
    (0x86c502a, 0x5932fc5, 4),
    (0x62b3401, 0x990cafe, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_25 : ∃ W, IsWeighingMatrix (n := 32) 25 W :=
  of_rows 32 25 (rotating_rows 8 #[
    (0xdac8e8ac, 0x24071700, 1),
    (0x70adac17, 0x891200e8, 2),
    (0x8bac1207, 0x7400adc8, 4),
    (0xac748924, 0x8b70da, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_25 : ∃ W, IsWeighingMatrix (n := 36) 25 W :=
  of_rows 36 25 (rotating_rows 9 #[
    (0xb98a11725, 0x42600e802, 1),
    (0x80f3a4a74, 0xa084048b, 2),
    (0x68c944380, 0x1700b9c28, 4),
    (0x928b82884, 0x13460373, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_25 : ∃ W, IsWeighingMatrix (n := 40) 25 W :=
  of_rows 40 25 (rotating_rows 10 #[
    (0xb1c802837c, 0x4a04040483, 1),
    (0x13c6df101, 0x82920ca0, 2),
    (0x2b7c0a440, 0x40483f1880, 4),
    (0xdf10100928, 0x20c0a012c7, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_25 : ∃ W, IsWeighingMatrix (n := 44) 25 W :=
  of_rows 44 25 (rotating_rows 11 #[
    (0x18806476c95, 0x1020389020, 1),
    (0x82324af12, 0x4c0100100ed, 2),
    (0x5b925420080, 0xa4608046019, 4),
    (0x92b48d30008, 0x40b70020c4, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_25 : ∃ W, IsWeighingMatrix (n := 48) 25 W :=
  of_rows 48 25 (rotating_rows 12 #[
    (0x200e14fa6020, 0x8001aa019080, 1),
    (0x2ac002020019, 0x943800080fa6, 2),
    (0xb2f0208001aa, 0x4c0080002e14, 4),
    (0x204c0943800, 0x80b2f2ac200, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_25 : ∃ W, IsWeighingMatrix (n := 52) 25 W :=
  of_rows 52 25 (rotating_rows 13 #[
    (0x60020013ba618, 0x4804024049a0, 1),
    (0x4000cc31202, 0x82413409dd, 2),
    (0x5dc9860120100, 0xa022680006800, 4),
    (0x30c5010002090, 0x4d02ee4010c00, 8)]) (by decide) (by decide +kernel)

theorem weight25 (m : ℕ) (hw : 25 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 25 W := by
  apply of_interval 7 25 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W28_25
  · exact W32_25
  · exact W36_25
  · exact W40_25
  · exact W44_25
  · exact W48_25
  · exact W52_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_26 : ∃ W, IsWeighingMatrix (n := 28) 26 W :=
  of_rows 28 26 (rotating_rows 7 #[
    (0x5dd761f, 0xa028960, 1),
    (0x2874f92, 0xd70b06c, 2),
    (0x9a7e10a, 0x2580ef5, 4),
    (0x3e4b5d0, 0xc134a2e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_26 : ∃ W, IsWeighingMatrix (n := 32) 26 W :=
  of_rows 32 26 #[
    row 0x1180118 0xaec7aec7,
    row 0x8810881 0x576e576e,
    row 0x4420442 0xab3dab3d,
    row 0x2240224 0x5d9b5d9b,
    row 0xb08cb08c 0x4a714a71,
    row 0xd016d016 0x25e825e8,
    row 0xe023e023 0x1ad41ad4,
    row 0x70497049 0x85b285b2,
    row 0x48ae48ae 0x97019701,
    row 0x21572157 0xce08ce08,
    row 0x12ab12ab 0x6d046d04,
    row 0x845d845d 0x3b023b02,
    row 0x894a894a 0x74b074b0,
    row 0x1c251c25 0xe2d0e2d0,
    row 0x261a261a 0xd1e0d1e0,
    row 0x43854385 0xb870b870,
    row 0xaec70118 0x118aec7,
    row 0x576e0881 0x881576e,
    row 0xab3d0442 0x442ab3d,
    row 0x5d9b0224 0x2245d9b,
    row 0x4a71b08c 0xb08c4a71,
    row 0x25e8d016 0xd01625e8,
    row 0x1ad4e023 0xe0231ad4,
    row 0x85b27049 0x704985b2,
    row 0x970148ae 0x48ae9701,
    row 0xce082157 0x2157ce08,
    row 0x6d0412ab 0x12ab6d04,
    row 0x3b02845d 0x845d3b02,
    row 0x74b0894a 0x894a74b0,
    row 0xe2d01c25 0x1c25e2d0,
    row 0xd1e0261a 0x261ad1e0,
    row 0xb8704385 0x4385b870] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_26 : ∃ W, IsWeighingMatrix (n := 36) 26 W :=
  of_rows 36 26 (rotating_rows 9 #[
    (0x744ca31b3, 0x8b001024c, 1),
    (0x5f6681, 0xa65a09918, 2),
    (0x8c6ced000, 0x409302f32, 4),
    (0xd9a069916, 0x2646000e8, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_26 : ∃ W, IsWeighingMatrix (n := 40) 26 W :=
  of_rows 40 26 #[
    row 0x80a8080a8 0xe7241e7241,
    row 0x8025080250 0x7392273922,
    row 0x4012140121 0x39e8439e84,
    row 0x2028220282 0x9cd489cd48,
    row 0x1014410144 0xce4b0ce4b0,
    row 0x9a1129a112 0x4c2504c25,
    row 0xc9209c9209 0x645206452,
    row 0xe0834e0834 0x708907089,
    row 0x7044a7044a 0x391403914,
    row 0x3c0853c085 0x1e0a01e0a,
    row 0x5227c5227c 0xa0500a0500,
    row 0x2c32e2c32e 0x5088050880,
    row 0x9078790787 0x2904029040,
    row 0x489d3489d3 0x9202092020,
    row 0xa10f9a10f9 0x4c2004c200,
    row 0x4501c4501c 0xaa610aa61,
    row 0x8280e8280e 0x1173011730,
    row 0x940709407 0x24b8824b88,
    row 0x1481314813 0x425c4425c4,
    row 0x2241922419 0x850e2850e2,
    row 0xe7241080a8 0x80a8e7241,
    row 0x7392280250 0x8025073922,
    row 0x39e8440121 0x4012139e84,
    row 0x9cd4820282 0x202829cd48,
    row 0xce4b010144 0x10144ce4b0,
    row 0x4c259a112 0x9a11204c25,
    row 0x6452c9209 0xc920906452,
    row 0x7089e0834 0xe083407089,
    row 0x39147044a 0x7044a03914,
    row 0x1e0a3c085 0x3c08501e0a,
    row 0xa05005227c 0x5227ca0500,
    row 0x508802c32e 0x2c32e50880,
    row 0x2904090787 0x9078729040,
    row 0x92020489d3 0x489d392020,
    row 0x4c200a10f9 0xa10f94c200,
    row 0xaa614501c 0x4501c0aa61,
    row 0x117308280e 0x8280e11730,
    row 0x24b8809407 0x940724b88,
    row 0x425c414813 0x14813425c4,
    row 0x850e222419 0x22419850e2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_26 : ∃ W, IsWeighingMatrix (n := 44) 26 W :=
  of_rows 44 26 (rotating_rows 11 #[
    (0x6752781c808, 0xa905a2000, 1),
    (0x4125cc04344, 0xbc8a0000039, 2),
    (0x4e002140241, 0x116000b9c9e, 4),
    (0x1022ef2005, 0x9c104b3a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_26 : ∃ W, IsWeighingMatrix (n := 48) 26 W :=
  of_rows 48 26 #[
    row 0x402a00402a0 0xe38901e38901,
    row 0x800141800141 0x71c48271c482,
    row 0x400882400882 0x38e24438e244,
    row 0x200444200444 0x1c79081c7908,
    row 0x100a08100a08 0x8e34908e3490,
    row 0x80510080510 0xc71260c71260,
    row 0x8d08248d0824 0x2304a02304a,
    row 0xc48052c48052 0x31085031085,
    row 0xe04089e04089 0x38122038122,
    row 0x702124702124 0x1c21101c211,
    row 0x381212381212 0xe42800e428,
    row 0x1e04091e0409 0x7814007814,
    row 0x2a08f82a08f8 0x901400901400,
    row 0x141c5c141c5c 0x482200482200,
    row 0x882e0e882e0e 0x244100244100,
    row 0x444707444707 0x908080908080,
    row 0xa083a3a083a3 0x490040490040,
    row 0x5101f15101f1 0x260800260800,
    row 0x824038824038 0x4a8c104a8c1,
    row 0x5201c05201c 0x85c60085c60,
    row 0x8900e08900e 0x122e10122e10,
    row 0x124007124007 0x211708211708,
    row 0x212023212023 0x428384428384,
    row 0x409031409031 0x8141c28141c2,
    row 0xe389010402a0 0x402a0e38901,
    row 0x71c482800141 0x80014171c482,
    row 0x38e244400882 0x40088238e244,
    row 0x1c7908200444 0x2004441c7908,
    row 0x8e3490100a08 0x100a088e3490,
    row 0xc71260080510 0x80510c71260,
    row 0x2304a8d0824 0x8d082402304a,
    row 0x31085c48052 0xc48052031085,
    row 0x38122e04089 0xe04089038122,
    row 0x1c211702124 0x70212401c211,
    row 0xe428381212 0x38121200e428,
    row 0x78141e0409 0x1e0409007814,
    row 0x9014002a08f8 0x2a08f8901400,
    row 0x482200141c5c 0x141c5c482200,
    row 0x244100882e0e 0x882e0e244100,
    row 0x908080444707 0x444707908080,
    row 0x490040a083a3 0xa083a3490040,
    row 0x2608005101f1 0x5101f1260800,
    row 0x4a8c1824038 0x82403804a8c1,
    row 0x85c6005201c 0x5201c085c60,
    row 0x122e1008900e 0x8900e122e10,
    row 0x211708124007 0x124007211708,
    row 0x428384212023 0x212023428384,
    row 0x8141c2409031 0x4090318141c2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_26 : ∃ W, IsWeighingMatrix (n := 52) 26 W :=
  of_rows 52 26 (rotating_rows 13 #[
    (0xe2402cb0d22c, 0x1011040420900, 1),
    (0x4108e2458210, 0xe801011200586, 2),
    (0x30d48b0808410, 0x42240047100b, 4),
    (0x9160213a00202, 0x48018681041c4, 8)]) (by decide) (by decide +kernel)

theorem weight26 (m : ℕ) (hw : 26 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 26 W := by
  apply of_interval 7 26 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W28_26
  · exact W32_26
  · exact W36_26
  · exact W40_26
  · exact W44_26
  · exact W48_26
  · exact W52_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_27 : ∃ W, IsWeighingMatrix (n := 28) 27 W :=
  of_rows 28 27 #[
    row 0xffffffe 0x0,
    row 0x237c5a4 0xdc83a59,
    row 0x42fab48 0xbd054b3,
    row 0x81f7292 0x7e08d65,
    row 0x18e3d26 0xe71c2c9,
    row 0x1555e4c 0xeaaa193,
    row 0xe39c9a 0xf1c6325,
    row 0xc41f934 0x3be064b,
    row 0xa82f668 0x57d0897,
    row 0x704ecd2 0x8fb112d,
    row 0xf8b488c 0x74b373,
    row 0xf56910a 0xa966f5,
    row 0xee52606 0x11ac9f9,
    row 0xc7a4c62 0x385939d,
    row 0xabc9854 0x54327ab,
    row 0x7393438 0x8c64bc7,
    row 0x3f26b10 0xc0c94ef,
    row 0x5ecd2a0 0xa112d5f,
    row 0x9d9a5c0 0x6225a3f,
    row 0x6911be2 0x966e41d,
    row 0xd2217d4 0x2cde82b,
    row 0xa4c0fb8 0x593f047,
    row 0x498c71e 0xb2738e1,
    row 0x930aaae 0x64f5551,
    row 0x26871ce 0xc978e31,
    row 0x4d620fc 0x929df03,
    row 0x9a5417a 0x25abe85,
    row 0x34b8276 0x4b47d89] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_27 : ∃ W, IsWeighingMatrix (n := 32) 27 W :=
  of_rows 32 27 (rotating_rows 8 #[
    (0x43bb531b, 0x1440ace0, 1),
    (0x1611bac, 0xee14e053, 2),
    (0x651b1440, 0x9ae061bb, 4),
    (0x1b9aee14, 0xe0650143, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_27 : ∃ W, IsWeighingMatrix (n := 36) 27 W :=
  of_rows 36 27 (rotating_rows 9 #[
    (0xf6af0c148, 0x950d0031, 1),
    (0xe16de9080, 0x1e9206260, 2),
    (0x35209143, 0x8c76ebc, 4),
    (0xa40047a12, 0x1881b85ed, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_27 : ∃ W, IsWeighingMatrix (n := 40) 27 W :=
  of_rows 40 27 (rotating_rows 10 #[
    (0x271fa89811, 0x9080562022, 1),
    (0x5007204588, 0x2fe8408a26, 2),
    (0xb2011a1005, 0x8c221c9fa, 4),
    (0x44232fe42, 0x8ac85009c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_27 : ∃ W, IsWeighingMatrix (n := 44) 27 W :=
  of_rows 44 27 (rotating_rows 11 #[
    (0xc23d4c40353, 0x1002b01040c, 1),
    (0x1a9885a9820, 0xe5601206080, 2),
    (0x8d4c020ac, 0x2103310f53, 4),
    (0x6a604395880, 0x8180106a611, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_27 : ∃ W, IsWeighingMatrix (n := 48) 27 W :=
  of_rows 48 27 #[
    row 0x20c20c20c000 0x9e19e19e1000,
    row 0x821821821000 0x5d25d25d2000,
    row 0x412412412000 0x3cc3cc3cc000,
    row 0xea4ea4ea4000 0x109109109000,
    row 0xe4ae4ae4a000 0x94094094000,
    row 0xf11f11f11000 0x62062062000,
    row 0x527527527000 0x850850850000,
    row 0x257257257000 0x488488488000,
    row 0x88f88f88f000 0x320320320000,
    row 0x904904904000 0x2b92b92b9000,
    row 0x282282282000 0x47c47c47c000,
    row 0x441441441000 0x93a93a93a000,
    row 0x9e120c0009e1 0x20c9e100020c,
    row 0x5d28210005d2 0x8215d2000821,
    row 0x3cc4120003cc 0x4123cc000412,
    row 0x109ea4000109 0xea4109000ea4,
    row 0x94e4a000094 0xe4a094000e4a,
    row 0x62f11000062 0xf11062000f11,
    row 0x850527000850 0x527850000527,
    row 0x488257000488 0x257488000257,
    row 0x32088f000320 0x88f32000088f,
    row 0x2b99040002b9 0x9042b9000904,
    row 0x47c28200047c 0x28247c000282,
    row 0x93a44100093a 0x44193a000441,
    row 0x20c0009e19e1 0x9e100020c20c,
    row 0x8210005d25d2 0x5d2000821821,
    row 0x4120003cc3cc 0x3cc000412412,
    row 0xea4000109109 0x109000ea4ea4,
    row 0xe4a000094094 0x94000e4ae4a,
    row 0xf11000062062 0x62000f11f11,
    row 0x527000850850 0x850000527527,
    row 0x257000488488 0x488000257257,
    row 0x88f000320320 0x32000088f88f,
    row 0x9040002b92b9 0x2b9000904904,
    row 0x28200047c47c 0x47c000282282,
    row 0x44100093a93a 0x93a000441441,
    row 0x9e120c9e1 0x20c9e120c,
    row 0x5d28215d2 0x8215d2821,
    row 0x3cc4123cc 0x4123cc412,
    row 0x109ea4109 0xea4109ea4,
    row 0x94e4a094 0xe4a094e4a,
    row 0x62f11062 0xf11062f11,
    row 0x850527850 0x527850527,
    row 0x488257488 0x257488257,
    row 0x32088f320 0x88f32088f,
    row 0x2b99042b9 0x9042b9904,
    row 0x47c28247c 0x28247c282,
    row 0x93a44193a 0x44193a441] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_27 : ∃ W, IsWeighingMatrix (n := 52) 27 W :=
  of_rows 52 27 (rotating_rows 13 #[
    (0x7000c945c2524, 0x2500032208c0, 1),
    (0x1ca49910, 0x52614811802e1, 2),
    (0x43a1490a40000, 0x844a30000e325, 4),
    (0x292422549804a, 0x46021d0000e00, 8)]) (by decide) (by decide +kernel)

theorem weight27 (m : ℕ) (hw : 27 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 27 W := by
  apply of_interval 7 27 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W28_27
  · exact W32_27
  · exact W36_27
  · exact W40_27
  · exact W44_27
  · exact W48_27
  · exact W52_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W28_28 : ∃ W, IsWeighingMatrix (n := 28) 28 W :=
  of_rows 28 28 #[
    row 0xfffffff 0x0,
    row 0x237c5a6 0xdc83a59,
    row 0x42fab4c 0xbd054b3,
    row 0x81f729a 0x7e08d65,
    row 0x18e3d36 0xe71c2c9,
    row 0x1555e6c 0xeaaa193,
    row 0xe39cda 0xf1c6325,
    row 0xc41f9b4 0x3be064b,
    row 0xa82f768 0x57d0897,
    row 0x704eed2 0x8fb112d,
    row 0xf8b4c8c 0x74b373,
    row 0xf56990a 0xa966f5,
    row 0xee53606 0x11ac9f9,
    row 0xc7a6c62 0x385939d,
    row 0xabcd854 0x54327ab,
    row 0x739b438 0x8c64bc7,
    row 0x3f36b10 0xc0c94ef,
    row 0x5eed2a0 0xa112d5f,
    row 0x9dda5c0 0x6225a3f,
    row 0x6991be2 0x966e41d,
    row 0xd3217d4 0x2cde82b,
    row 0xa6c0fb8 0x593f047,
    row 0x4d8c71e 0xb2738e1,
    row 0x9b0aaae 0x64f5551,
    row 0x36871ce 0xc978e31,
    row 0x6d620fc 0x929df03,
    row 0xda5417a 0x25abe85,
    row 0xb4b8276 0x4b47d89] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_28 : ∃ W, IsWeighingMatrix (n := 32) 28 W :=
  of_rows 32 28 #[
    row 0xfefefefe 0x0,
    row 0x2c2c2c2c 0xd1d1d1d1,
    row 0x58585858 0xa3a3a3a3,
    row 0xb0b0b0b0 0x47474747,
    row 0x62626262 0x8d8d8d8d,
    row 0xc4c4c4c4 0x1b1b1b1b,
    row 0x8a8a8a8a 0x35353535,
    row 0x16161616 0x69696969,
    row 0xfe00fe 0xfe00fe00,
    row 0xd12cd12c 0x2cd12cd1,
    row 0xa358a358 0x58a358a3,
    row 0x47b047b0 0xb047b047,
    row 0x8d628d62 0x628d628d,
    row 0x1bc41bc4 0xc41bc41b,
    row 0x358a358a 0x8a358a35,
    row 0x69166916 0x16691669,
    row 0xfefe 0xfefe0000,
    row 0xd1d12c2c 0x2c2cd1d1,
    row 0xa3a35858 0x5858a3a3,
    row 0x4747b0b0 0xb0b04747,
    row 0x8d8d6262 0x62628d8d,
    row 0x1b1bc4c4 0xc4c41b1b,
    row 0x35358a8a 0x8a8a3535,
    row 0x69691616 0x16166969,
    row 0xfe0000fe 0xfefe00,
    row 0x2cd1d12c 0xd12c2cd1,
    row 0x58a3a358 0xa35858a3,
    row 0xb04747b0 0x47b0b047,
    row 0x628d8d62 0x8d62628d,
    row 0xc41b1bc4 0x1bc4c41b,
    row 0x8a35358a 0x358a8a35,
    row 0x16696916 0x69161669] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_28 : ∃ W, IsWeighingMatrix (n := 36) 28 W :=
  of_rows 36 28 (rotating_rows 9 #[
    (0xac866fd81, 0x531810212, 1),
    (0x366b0281, 0x4c194257e, 2),
    (0xbf604ca60, 0x4084b3419, 4),
    (0xc0a0530a6, 0x95f80d59, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_28 : ∃ W, IsWeighingMatrix (n := 40) 28 W :=
  of_rows 40 28 #[
    row 0x80b0080b0 0xe7243e7243,
    row 0x8024180241 0x7392673926,
    row 0x4012240122 0x39e8c39e8c,
    row 0x2028420284 0x9cd589cd58,
    row 0x1014810148 0xce4b1ce4b1,
    row 0x9a2129a212 0x4c6504c65,
    row 0xc9029c9029 0x64d2064d2,
    row 0xe0854e0854 0x718907189,
    row 0x7048a7048a 0x3b1403b14,
    row 0x3c1053c105 0x1e2a01e2a,
    row 0x5427c5427c 0xa0d00a0d00,
    row 0x2872e2872e 0x5188051880,
    row 0x90b8790b87 0x2b0402b040,
    row 0x491d3491d3 0x9602096020,
    row 0xa20f9a20f9 0x4c6004c600,
    row 0x8501c8501c 0x1aa611aa61,
    row 0xa80e0a80e 0x3173031730,
    row 0x1140711407 0x64b8864b88,
    row 0x2481324813 0xc25c4c25c4,
    row 0x4241942419 0x8d0e28d0e2,
    row 0xe7243080b0 0x80b0e7243,
    row 0x7392680241 0x8024173926,
    row 0x39e8c40122 0x4012239e8c,
    row 0x9cd5820284 0x202849cd58,
    row 0xce4b110148 0x10148ce4b1,
    row 0x4c659a212 0x9a21204c65,
    row 0x64d2c9029 0xc9029064d2,
    row 0x7189e0854 0xe085407189,
    row 0x3b147048a 0x7048a03b14,
    row 0x1e2a3c105 0x3c10501e2a,
    row 0xa0d005427c 0x5427ca0d00,
    row 0x518802872e 0x2872e51880,
    row 0x2b04090b87 0x90b872b040,
    row 0x96020491d3 0x491d396020,
    row 0x4c600a20f9 0xa20f94c600,
    row 0x1aa618501c 0x8501c1aa61,
    row 0x317300a80e 0xa80e31730,
    row 0x64b8811407 0x1140764b88,
    row 0xc25c424813 0x24813c25c4,
    row 0x8d0e242419 0x424198d0e2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_28 : ∃ W, IsWeighingMatrix (n := 44) 28 W :=
  of_rows 44 28 (rotating_rows 11 #[
    (0x382230eed25, 0x80140311018, 1),
    (0x80483a92e22, 0x1890000c1dd, 2),
    (0x5dd49600500, 0xa220610708c, 4),
    (0xa4b44462400, 0x30bba011c1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_28 : ∃ W, IsWeighingMatrix (n := 48) 28 W :=
  of_rows 48 28 #[
    row 0x4004004004 0x9a39a39a39a3,
    row 0x1001001001 0x4d64d64d64d6,
    row 0x2002002002 0x34d34d34d34d,
    row 0xa24a24a24a24 0x118118118118,
    row 0xc0ac0ac0ac0a 0xb00b00b00b0,
    row 0x611611611611 0x68068068068,
    row 0x126126126126 0x8c08c08c08c0,
    row 0x53053053053 0x580580580580,
    row 0x8d08d08d08d 0x340340340340,
    row 0x904904904904 0x628628628628,
    row 0x282282282282 0xc30c30c30c30,
    row 0x441441441441 0xa18a18a18a18,
    row 0x9a30049a3004 0x49a30049a3,
    row 0x4d60014d6001 0x14d60014d6,
    row 0x34d00234d002 0x234d00234d,
    row 0x118a24118a24 0xa24118a24118,
    row 0xb0c0a0b0c0a 0xc0a0b0c0a0b0,
    row 0x68611068611 0x611068611068,
    row 0x8c01268c0126 0x1268c01268c0,
    row 0x580053580053 0x53580053580,
    row 0x34008d34008d 0x8d34008d340,
    row 0x628904628904 0x904628904628,
    row 0xc30282c30282 0x282c30282c30,
    row 0xa18441a18441 0x441a18441a18,
    row 0x9a39a3004004 0x40049a39a3,
    row 0x4d64d6001001 0x10014d64d6,
    row 0x34d34d002002 0x200234d34d,
    row 0x118118a24a24 0xa24a24118118,
    row 0xb00b0c0ac0a 0xc0ac0a0b00b0,
    row 0x68068611611 0x611611068068,
    row 0x8c08c0126126 0x1261268c08c0,
    row 0x580580053053 0x53053580580,
    row 0x34034008d08d 0x8d08d340340,
    row 0x628628904904 0x904904628628,
    row 0xc30c30282282 0x282282c30c30,
    row 0xa18a18441441 0x441441a18a18,
    row 0x49a39a3004 0x9a30040049a3,
    row 0x14d64d6001 0x4d60010014d6,
    row 0x234d34d002 0x34d00200234d,
    row 0xa24118118a24 0x118a24a24118,
    row 0xc0a0b00b0c0a 0xb0c0ac0a0b0,
    row 0x611068068611 0x68611611068,
    row 0x1268c08c0126 0x8c01261268c0,
    row 0x53580580053 0x580053053580,
    row 0x8d34034008d 0x34008d08d340,
    row 0x904628628904 0x628904904628,
    row 0x282c30c30282 0xc30282282c30,
    row 0x441a18a18441 0xa18441441a18] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_28 : ∃ W, IsWeighingMatrix (n := 52) 28 W :=
  of_rows 52 28 (rotating_rows 13 #[
    (0x132c43ab2029, 0x104420804ca00, 1),
    (0xa081900052026, 0x468411401d59, 2),
    (0xcd580a4209082, 0x3202800c80b10, 4),
    (0x14990011a208, 0x50066ae820026, 8)]) (by decide) (by decide +kernel)

theorem weight28 (m : ℕ) (hw : 28 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 28 W := by
  apply of_interval 7 28 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W28_28
  · exact W32_28
  · exact W36_28
  · exact W40_28
  · exact W44_28
  · exact W48_28
  · exact W52_28

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_29 : ∃ W, IsWeighingMatrix (n := 32) 29 W :=
  of_rows 32 29 (rotating_rows 8 #[
    (0x35b1d1be, 0xca4e0c40, 1),
    (0x3956be0c, 0xc6a940d1, 2),
    (0xc5bea94e, 0x184056b1, 4),
    (0xbe18c6ca, 0x40c53935, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_29 : ∃ W, IsWeighingMatrix (n := 36) 29 W :=
  of_rows 36 29 (rotating_rows 9 #[
    (0x44abde65a, 0x325021901, 1),
    (0x81244b50c, 0x7a89a02f3, 2),
    (0x679684d40, 0x9840522af, 4),
    (0x2d4c1ea64, 0x80b3e0489, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_29 : ∃ W, IsWeighingMatrix (n := 40) 29 W :=
  of_rows 40 29 (rotating_rows 10 #[
    (0xdf00580f96, 0x2090854069, 1),
    (0x867de5950, 0x500821a603, 2),
    (0xe039620908, 0x54699f405, 4),
    (0xe581550082, 0x1a7800877c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_29 : ∃ W, IsWeighingMatrix (n := 44) 29 W :=
  of_rows 44 29 (rotating_rows 11 #[
    (0x4a178115cf, 0x34c8020a30, 1),
    (0x26a42e7841, 0x3d058118022, 2),
    (0x22173cb0320, 0x4108c14805e, 4),
    (0xb9e820f401a, 0x46044009825, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_29 : ∃ W, IsWeighingMatrix (n := 48) 29 W :=
  of_rows 48 29 (rotating_rows 12 #[
    (0xe48158180cfa, 0x25002204305, 1),
    (0x200893cfa204, 0xd4520305180, 2),
    (0xccfa520002, 0x102305893158, 4),
    (0xcfa1020d4025, 0x30500c200e48, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_29 : ∃ W, IsWeighingMatrix (n := 52) 29 W :=
  of_rows 52 29 (rotating_rows 13 #[
    (0x82010936bb070, 0x2008200944f00, 1),
    (0x840820e04a2, 0x1212009e01b5d, 2),
    (0xdd6c1c1004080, 0x2293c02040424, 4),
    (0x8381148484401, 0x7806eb4021040, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_29 : ∃ W, IsWeighingMatrix (n := 56) 29 W :=
  of_rows 56 29 (rotating_rows 14 #[
    (0xaf1c03a746, 0x35040405808, 9),
    (0x90540009d18101, 0x47a8000602300e, 6),
    (0xb8067460003504, 0x40418080000af1, 6),
    (0x9d1901047a8000, 0x6022e019054000, 9)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_29 : ∃ W, IsWeighingMatrix (n := 60) 29 W :=
  of_rows 60 29 (rotating_rows 15 #[
    (0x524010028ed9045, 0x803880006122200, 1),
    (0x204948228c24, 0x11380110051db, 2),
    (0xedc441167002000, 0x121888000928400, 4),
    (0x208a2430004401c, 0x4401db88000a920, 8)]) (by decide) (by decide +kernel)

theorem weight29 (m : ℕ) (hw : 29 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 29 W := by
  apply of_interval 8 29 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W32_29
  · exact W36_29
  · exact W40_29
  · exact W44_29
  · exact W48_29
  · exact W52_29
  · exact W56_29
  · exact W60_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_30 : ∃ W, IsWeighingMatrix (n := 32) 30 W :=
  of_rows 32 30 (rotating_rows 8 #[
    (0x71ed6c3d, 0x8a1093c2, 1),
    (0x4473d93, 0xdba8c26c, 2),
    (0x1b3da810, 0xe4c247ed, 4),
    (0x3de4db8a, 0xc21b0471, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_30 : ∃ W, IsWeighingMatrix (n := 36) 30 W :=
  of_rows 36 30 (rotating_rows 9 #[
    (0x82f92f571, 0x4502c088e, 1),
    (0x68682e204, 0x939451d7a, 2),
    (0xaf5c4a20b, 0x1023b41e4, 4),
    (0xb88824e8a, 0x47579a105, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_30 : ∃ W, IsWeighingMatrix (n := 40) 30 W :=
  of_rows 40 30 #[
    row 0x80b0080b0 0xe7343e7343,
    row 0x8024180241 0x739a6739a6,
    row 0x4012240122 0x39ecc39ecc,
    row 0x2028420284 0x9cd789cd78,
    row 0x1014810148 0xce6b1ce6b1,
    row 0x9a21a9a21a 0x4c6504c65,
    row 0xc902dc902d 0x64d2064d2,
    row 0xe0856e0856 0x718907189,
    row 0x7048b7048b 0x3b1403b14,
    row 0x3c1153c115 0x1e2a01e2a,
    row 0x5427c5427c 0xa8d00a8d00,
    row 0x2872e2872e 0xd1880d1880,
    row 0x90b8790b87 0x6b0406b040,
    row 0x491d3491d3 0xb6020b6020,
    row 0xa20f9a20f9 0x5c6005c600,
    row 0x8541c8541c 0x1aa611aa61,
    row 0xe80e0e80e 0x3173031730,
    row 0x1340713407 0x64b8864b88,
    row 0x2581325813 0xc25c4c25c4,
    row 0x42c1942c19 0x8d0e28d0e2,
    row 0xe7343080b0 0x80b0e7343,
    row 0x739a680241 0x80241739a6,
    row 0x39ecc40122 0x4012239ecc,
    row 0x9cd7820284 0x202849cd78,
    row 0xce6b110148 0x10148ce6b1,
    row 0x4c659a21a 0x9a21a04c65,
    row 0x64d2c902d 0xc902d064d2,
    row 0x7189e0856 0xe085607189,
    row 0x3b147048b 0x7048b03b14,
    row 0x1e2a3c115 0x3c11501e2a,
    row 0xa8d005427c 0x5427ca8d00,
    row 0xd18802872e 0x2872ed1880,
    row 0x6b04090b87 0x90b876b040,
    row 0xb6020491d3 0x491d3b6020,
    row 0x5c600a20f9 0xa20f95c600,
    row 0x1aa618541c 0x8541c1aa61,
    row 0x317300e80e 0xe80e31730,
    row 0x64b8813407 0x1340764b88,
    row 0xc25c425813 0x25813c25c4,
    row 0x8d0e242c19 0x42c198d0e2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_30 : ∃ W, IsWeighingMatrix (n := 44) 30 W :=
  of_rows 44 30 (rotating_rows 11 #[
    (0xfcb82604895, 0x3461001468, 1),
    (0x10da7c4a802, 0xc8258234409, 2),
    (0xc80254b0184, 0x2011a34fe09, 4),
    (0x12a4032081a, 0x8d1900437e5, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_30 : ∃ W, IsWeighingMatrix (n := 48) 30 W :=
  of_rows 48 30 #[
    row 0x40068040068 0xe38913e38913,
    row 0x800811800811 0x71c4a671c4a6,
    row 0x400422400422 0x38e24d38e24d,
    row 0x200205200205 0x1c791a1c791a,
    row 0x10010a10010a 0x8e34b48e34b4,
    row 0x80094080094 0xc71269c71269,
    row 0x8d0a248d0a24 0x234c10234c1,
    row 0xc48452c48452 0x319a00319a0,
    row 0xe04889e04889 0x38350038350,
    row 0x702164702164 0x1c68801c688,
    row 0x381292381292 0xed0400ed04,
    row 0x1e05091e0509 0x7a42007a42,
    row 0x4288f84288f8 0x913400913400,
    row 0x211c5c211c5c 0x4a62004a6200,
    row 0x122e0e122e0e 0x24d10024d100,
    row 0x85707085707 0x91a08091a080,
    row 0x4a3a304a3a3 0x4b40404b4040,
    row 0x8141f18141f1 0x269800269800,
    row 0xa24038a24038 0x4d08c14d08c1,
    row 0x45201c45201c 0x988c60988c60,
    row 0x88900e88900e 0x344e10344e10,
    row 0x164007164007 0x682708682708,
    row 0x292023292023 0xd01384d01384,
    row 0x509031509031 0xa601c2a601c2,
    row 0xe38913040068 0x40068e38913,
    row 0x71c4a6800811 0x80081171c4a6,
    row 0x38e24d400422 0x40042238e24d,
    row 0x1c791a200205 0x2002051c791a,
    row 0x8e34b410010a 0x10010a8e34b4,
    row 0xc71269080094 0x80094c71269,
    row 0x234c18d0a24 0x8d0a240234c1,
    row 0x319a0c48452 0xc484520319a0,
    row 0x38350e04889 0xe04889038350,
    row 0x1c688702164 0x70216401c688,
    row 0xed04381292 0x38129200ed04,
    row 0x7a421e0509 0x1e0509007a42,
    row 0x9134004288f8 0x4288f8913400,
    row 0x4a6200211c5c 0x211c5c4a6200,
    row 0x24d100122e0e 0x122e0e24d100,
    row 0x91a080085707 0x8570791a080,
    row 0x4b404004a3a3 0x4a3a34b4040,
    row 0x2698008141f1 0x8141f1269800,
    row 0x4d08c1a24038 0xa240384d08c1,
    row 0x988c6045201c 0x45201c988c60,
    row 0x344e1088900e 0x88900e344e10,
    row 0x682708164007 0x164007682708,
    row 0xd01384292023 0x292023d01384,
    row 0xa601c2509031 0x509031a601c2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_30 : ∃ W, IsWeighingMatrix (n := 52) 30 W :=
  of_rows 52 30 (rotating_rows 13 #[
    (0xfe5208b418021, 0x1a8210106440, 1),
    (0x10854fc042083, 0x220ab00881a0c, 2),
    (0x9828085580084, 0x6081102a7e822, 4),
    (0x10b040882035, 0x2204c14421fca, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_30 : ∃ W, IsWeighingMatrix (n := 56) 30 W :=
  of_rows 56 30 #[
    row 0xa0320eea0320ee 0x10004111000411,
    row 0x501b05d501b05d 0x8002220800222,
    row 0x280d83b280d83b 0x4001440400144,
    row 0x1504c761504c76 0x2000890200089,
    row 0xb8066d0b8066d 0x80020128002012,
    row 0x84c035b84c035b 0x40010244001024,
    row 0x42601b742601b7 0x20008482000848,
    row 0x10b708010b708 0x18108c118108c1,
    row 0x86e840086e84 0xc091600c09160,
    row 0x141d820141d82 0x6062300606230,
    row 0xa3b0100a3b01 0x83004988300498,
    row 0x536c000536c0 0xc08090cc08090c,
    row 0x2ada0002ada0 0x60412066041206,
    row 0x15b900015b90 0x30224033022403,
    row 0xc1b8200c1b8200 0x84610c084610c,
    row 0x61741006174100 0x4890860489086,
    row 0x30ec08030ec080 0x3128030312803,
    row 0x19da00019da000 0x80254418025441,
    row 0xdb50000db5000 0x4048a604048a60,
    row 0x76c800076c800 0x20905302090530,
    row 0x82dc40082dc400 0x11202981120298,
    row 0xdc10608dc10608 0x23800502380050,
    row 0xba08304ba08304 0x44c002844c0028,
    row 0x76041827604182 0x88600148860014,
    row 0xed02081ed02081 0x123000a123000a,
    row 0xda83040da83040 0x24180052418005,
    row 0xb641820b641820 0x480c042480c042,
    row 0x6e20c106e20c10 0x91040219104021,
    row 0x1000411a0320ee 0xa0320ee1000411,
    row 0x800222501b05d 0x501b05d0800222,
    row 0x400144280d83b 0x280d83b0400144,
    row 0x2000891504c76 0x1504c760200089,
    row 0x80020120b8066d 0xb8066d8002012,
    row 0x400102484c035b 0x84c035b4001024,
    row 0x200084842601b7 0x42601b72000848,
    row 0x18108c1010b708 0x10b70818108c1,
    row 0xc091600086e84 0x86e840c09160,
    row 0x6062300141d82 0x141d820606230,
    row 0x830049800a3b01 0xa3b018300498,
    row 0xc08090c00536c0 0x536c0c08090c,
    row 0x6041206002ada0 0x2ada06041206,
    row 0x30224030015b90 0x15b903022403,
    row 0x84610cc1b8200 0xc1b8200084610c,
    row 0x4890866174100 0x61741000489086,
    row 0x31280330ec080 0x30ec0800312803,
    row 0x802544119da000 0x19da0008025441,
    row 0x4048a600db5000 0xdb50004048a60,
    row 0x2090530076c800 0x76c8002090530,
    row 0x112029882dc400 0x82dc4001120298,
    row 0x2380050dc10608 0xdc106082380050,
    row 0x44c0028ba08304 0xba0830444c0028,
    row 0x88600147604182 0x76041828860014,
    row 0x123000aed02081 0xed02081123000a,
    row 0x2418005da83040 0xda830402418005,
    row 0x480c042b641820 0xb641820480c042,
    row 0x91040216e20c10 0x6e20c109104021] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_30 : ∃ W, IsWeighingMatrix (n := 60) 30 W :=
  of_rows 60 30 (rotating_rows 15 #[
    (0x23f522404126520, 0x840a100c0800081, 1),
    (0x60105f8b2900100, 0x8489a0400408824, 2),
    (0x120994834080403, 0x400204bf14890, 4),
    (0xca4000821224205, 0x102241180411fa, 8)]) (by decide) (by decide +kernel)

theorem weight30 (m : ℕ) (hw : 30 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 30 W := by
  apply of_interval 8 30 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W32_30
  · exact W36_30
  · exact W40_30
  · exact W44_30
  · exact W48_30
  · exact W52_30
  · exact W56_30
  · exact W60_30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_31 : ∃ W, IsWeighingMatrix (n := 32) 31 W :=
  of_rows 32 31 #[
    row 0xfffffffe 0x0,
    row 0x243a8f6c 0xdbc57091,
    row 0x48751ed8 0xb78ae123,
    row 0x90ea3db0 0x6f15c247,
    row 0x21d47b62 0xde2b848d,
    row 0x43a8f6c4 0xbc57091b,
    row 0x8751ed88 0x78ae1237,
    row 0xea3db12 0xf15c246d,
    row 0x1d47b624 0xe2b848db,
    row 0x3a8f6c48 0xc57091b7,
    row 0x751ed890 0x8ae1236f,
    row 0xea3db120 0x15c246df,
    row 0xd47b6242 0x2b848dbd,
    row 0xa8f6c486 0x57091b79,
    row 0x51ed890e 0xae1236f1,
    row 0xa3db121c 0x5c246de3,
    row 0x47b6243a 0xb848dbc5,
    row 0x8f6c4874 0x7091b78b,
    row 0x1ed890ea 0xe1236f15,
    row 0x3db121d4 0xc246de2b,
    row 0x7b6243a8 0x848dbc57,
    row 0xf6c48750 0x91b78af,
    row 0xed890ea2 0x1236f15d,
    row 0xdb121d46 0x246de2b9,
    row 0xb6243a8e 0x48dbc571,
    row 0x6c48751e 0x91b78ae1,
    row 0xd890ea3c 0x236f15c3,
    row 0xb121d47a 0x46de2b85,
    row 0x6243a8f6 0x8dbc5709,
    row 0xc48751ec 0x1b78ae13,
    row 0x890ea3da 0x36f15c25,
    row 0x121d47b6 0x6de2b849] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_31 : ∃ W, IsWeighingMatrix (n := 36) 31 W :=
  of_rows 36 31 (rotating_rows 9 #[
    (0xaa1a753fc, 0x5e088c03, 1),
    (0xa0cabf846, 0x4b34007a9, 2),
    (0xcaff1a182, 0x3100e5469, 4),
    (0xfe1892c0b, 0x1e568354, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_31 : ∃ W, IsWeighingMatrix (n := 40) 31 W :=
  of_rows 40 31 (rotating_rows 10 #[
    (0x7e83ba3852, 0x812c44c600, 1),
    (0x918bf14931, 0x6e2408028e, 2),
    (0xb8852902c4, 0x466002fc3b, 4),
    (0x149196e204, 0x802e2919fa, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_31 : ∃ W, IsWeighingMatrix (n := 44) 31 W :=
  of_rows 44 31 (rotating_rows 11 #[
    (0x88dc0d774d2, 0x205288b08, 1),
    (0x14162269511, 0xe06801842ee, 2),
    (0x3bb34900014, 0xc44c22c4703, 4),
    (0x9a588b81801, 0x61077450446, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_31 : ∃ W, IsWeighingMatrix (n := 48) 31 W :=
  of_rows 48 31 (rotating_rows 12 #[
    (0xf15c24a30633, 0x6a05000810c, 1),
    (0x50d47633008, 0x9212b010ca30, 2),
    (0x8626332b0050, 0x8010cd47c24, 4),
    (0x63308092106a, 0x10c862050f15, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_31 : ∃ W, IsWeighingMatrix (n := 52) 31 W :=
  of_rows 52 31 (rotating_rows 13 #[
    (0x301006ac3b4ea, 0x2010113c4101, 1),
    (0x101101a9d49e2, 0x2c0008020361d, 2),
    (0xdc353a8040404, 0x23c840480c01a, 4),
    (0xa7511e4b00040, 0x80ee18404602, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_31 : ∃ W, IsWeighingMatrix (n := 56) 31 W :=
  of_rows 56 31 (rotating_rows 14 #[
    (0x3ca89a70380a9, 0x244240184240, 1),
    (0x12109e002a4061, 0xac892000901c0e, 2),
    (0x381c0a94800424, 0x4300240278289a, 4),
    (0x2a50c0ac88009, 0x900e0712100f2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_31 : ∃ W, IsWeighingMatrix (n := 60) 31 W :=
  of_rows 60 31 (rotating_rows 15 #[
    (0x4f505061212e124, 0xa08380008400880, 1),
    (0x800215e70921080, 0xc1582084402425, 2),
    (0x521384930416000, 0x8422002bc9418, 4),
    (0xc24801083055041, 0x1100a426000a7a8, 8)]) (by decide) (by decide +kernel)

theorem weight31 (m : ℕ) (hw : 31 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 31 W := by
  apply of_interval 8 31 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W32_31
  · exact W36_31
  · exact W40_31
  · exact W44_31
  · exact W48_31
  · exact W52_31
  · exact W56_31
  · exact W60_31

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W32_32 : ∃ W, IsWeighingMatrix (n := 32) 32 W :=
  of_rows 32 32 #[
    row 0xffffffff 0x0,
    row 0x55555555 0xaaaaaaaa,
    row 0x33333333 0xcccccccc,
    row 0x99999999 0x66666666,
    row 0xf0f0f0f 0xf0f0f0f0,
    row 0xa5a5a5a5 0x5a5a5a5a,
    row 0xc3c3c3c3 0x3c3c3c3c,
    row 0x69696969 0x96969696,
    row 0xff00ff 0xff00ff00,
    row 0xaa55aa55 0x55aa55aa,
    row 0xcc33cc33 0x33cc33cc,
    row 0x66996699 0x99669966,
    row 0xf00ff00f 0xff00ff0,
    row 0x5aa55aa5 0xa55aa55a,
    row 0x3cc33cc3 0xc33cc33c,
    row 0x96699669 0x69966996,
    row 0xffff 0xffff0000,
    row 0xaaaa5555 0x5555aaaa,
    row 0xcccc3333 0x3333cccc,
    row 0x66669999 0x99996666,
    row 0xf0f00f0f 0xf0ff0f0,
    row 0x5a5aa5a5 0xa5a55a5a,
    row 0x3c3cc3c3 0xc3c33c3c,
    row 0x96966969 0x69699696,
    row 0xff0000ff 0xffff00,
    row 0x55aaaa55 0xaa5555aa,
    row 0x33cccc33 0xcc3333cc,
    row 0x99666699 0x66999966,
    row 0xff0f00f 0xf00f0ff0,
    row 0xa55a5aa5 0x5aa5a55a,
    row 0xc33c3cc3 0x3cc3c33c,
    row 0x69969669 0x96696996] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_32 : ∃ W, IsWeighingMatrix (n := 36) 32 W :=
  of_rows 36 32 (rotating_rows 9 #[
    (0x4b35cf1b9, 0xb44230a44, 1),
    (0x881a77385, 0x75c588878, 2),
    (0xf6e62d08, 0xd0910d2d7, 4),
    (0xdce85d768, 0x2207a2096, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_32 : ∃ W, IsWeighingMatrix (n := 40) 32 W :=
  of_rows 40 32 #[
    row 0x180b4180b4 0xc7a43c7a43,
    row 0x8824988249 0x63d2663d26,
    row 0xc0132c0132 0x35e8c35e8c,
    row 0x6028560285 0x1ed581ed58,
    row 0x3014a3014a 0x8f4b18f4b1,
    row 0xbb292bb292 0x446504465,
    row 0xd9929d9929 0x60d2060d2,
    row 0xe8e54e8e54 0x318903189,
    row 0xf44aaf44aa 0x1b1401b14,
    row 0x7e1457e145 0xe2a00e2a,
    row 0x5523e5523e 0xa0d80a0d80,
    row 0x2a70f2a70f 0x518c0518c0,
    row 0x9499794997 0x2b0602b060,
    row 0x494db494db 0x9622096220,
    row 0xa287da287d 0x4c7004c700,
    row 0xa5018a5018 0x1aae31aae3,
    row 0x4a80c4a80c 0x3177131771,
    row 0x9140691406 0x64bb864bb8,
    row 0x2c8032c803 0xc27ccc27cc,
    row 0x5241152411 0x8d1e68d1e6,
    row 0xc7a43180b4 0x180b4c7a43,
    row 0x63d2688249 0x8824963d26,
    row 0x35e8cc0132 0xc013235e8c,
    row 0x1ed5860285 0x602851ed58,
    row 0x8f4b13014a 0x3014a8f4b1,
    row 0x4465bb292 0xbb29204465,
    row 0x60d2d9929 0xd9929060d2,
    row 0x3189e8e54 0xe8e5403189,
    row 0x1b14f44aa 0xf44aa01b14,
    row 0xe2a7e145 0x7e14500e2a,
    row 0xa0d805523e 0x5523ea0d80,
    row 0x518c02a70f 0x2a70f518c0,
    row 0x2b06094997 0x949972b060,
    row 0x96220494db 0x494db96220,
    row 0x4c700a287d 0xa287d4c700,
    row 0x1aae3a5018 0xa50181aae3,
    row 0x317714a80c 0x4a80c31771,
    row 0x64bb891406 0x9140664bb8,
    row 0xc27cc2c803 0x2c803c27cc,
    row 0x8d1e652411 0x524118d1e6] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_32 : ∃ W, IsWeighingMatrix (n := 44) 32 W :=
  of_rows 44 32 (rotating_rows 11 #[
    (0xb4f18b200b7, 0xb0e4044940, 1),
    (0x4fe585b889, 0xa301a0a0640, 2),
    (0x8122dc34390, 0x488503cb462, 4),
    (0x16e9128c058, 0x28102413da7, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_32 : ∃ W, IsWeighingMatrix (n := 48) 32 W :=
  of_rows 48 32 #[
    row 0xc00c00c00c 0xda1da1da1da1,
    row 0x21021021021 0x6d26d26d26d2,
    row 0x12012012012 0xb4cb4cb4cb4c,
    row 0xa24a24a24a24 0x149149149149,
    row 0xc0ac0ac0ac0a 0x194194194194,
    row 0x611611611611 0xe20e20e20e2,
    row 0x52e52e52e52e 0x840840840840,
    row 0x273273273273 0x480480480480,
    row 0x89d89d89d89d 0x300300300300,
    row 0x906906906906 0x2a82a82a82a8,
    row 0x283283283283 0x470470470470,
    row 0x445445445445 0x918918918918,
    row 0xda100cda100c 0xcda100cda1,
    row 0x6d20216d2021 0x216d20216d2,
    row 0xb4c012b4c012 0x12b4c012b4c,
    row 0x149a24149a24 0xa24149a24149,
    row 0x194c0a194c0a 0xc0a194c0a194,
    row 0xe26110e2611 0x6110e26110e2,
    row 0x84052e84052e 0x52e84052e840,
    row 0x480273480273 0x273480273480,
    row 0x30089d30089d 0x89d30089d300,
    row 0x2a89062a8906 0x9062a89062a8,
    row 0x470283470283 0x283470283470,
    row 0x918445918445 0x445918445918,
    row 0xda1da100c00c 0xc00cda1da1,
    row 0x6d26d2021021 0x210216d26d2,
    row 0xb4cb4c012012 0x12012b4cb4c,
    row 0x149149a24a24 0xa24a24149149,
    row 0x194194c0ac0a 0xc0ac0a194194,
    row 0xe20e2611611 0x6116110e20e2,
    row 0x84084052e52e 0x52e52e840840,
    row 0x480480273273 0x273273480480,
    row 0x30030089d89d 0x89d89d300300,
    row 0x2a82a8906906 0x9069062a82a8,
    row 0x470470283283 0x283283470470,
    row 0x918918445445 0x445445918918,
    row 0xcda1da100c 0xda100c00cda1,
    row 0x216d26d2021 0x6d20210216d2,
    row 0x12b4cb4c012 0xb4c012012b4c,
    row 0xa24149149a24 0x149a24a24149,
    row 0xc0a194194c0a 0x194c0ac0a194,
    row 0x6110e20e2611 0xe26116110e2,
    row 0x52e84084052e 0x84052e52e840,
    row 0x273480480273 0x480273273480,
    row 0x89d30030089d 0x30089d89d300,
    row 0x9062a82a8906 0x2a89069062a8,
    row 0x283470470283 0x470283283470,
    row 0x445918918445 0x918445445918] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_32 : ∃ W, IsWeighingMatrix (n := 52) 32 W :=
  of_rows 52 32 (rotating_rows 13 #[
    (0x2390b7dda0002, 0x4c2b482200020, 1),
    (0x259388005100, 0x7da2864040ed0, 2),
    (0x5b8009432d20, 0x80400809c42df, 4),
    (0x14021f68985, 0x1002dc096472, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_32 : ∃ W, IsWeighingMatrix (n := 56) 32 W :=
  of_rows 56 32 #[
    row 0xa02b678a02b678 0x8850000885,
    row 0x5015b715015b71 0x240a000240a,
    row 0x2908de32908de3 0x12140001214,
    row 0x14866c714866c7 0x9280000928,
    row 0xb4330f0b4330f 0x4d000004d0,
    row 0x84a199e84a199e 0x22210002221,
    row 0x4252cbc4252cbc 0x11420001142,
    row 0x10bc11010bc11 0x28002ec28002ec,
    row 0x878c800878c8 0x14005361400536,
    row 0x1431a401431a4 0xa00a1b0a00a1b,
    row 0xa239200a2392 0x840144d840144d,
    row 0x507890050789 0x42028664202866,
    row 0x28f440028f44 0xa0010b3a0010b3,
    row 0x15e220015e22 0x50021595002159,
    row 0x9be00009be0000 0x441610a441610a,
    row 0xcdc4000cdc4000 0x22290852229085,
    row 0x678c000678c000 0x90528429052842,
    row 0xb31c000b31c000 0x48a142148a1421,
    row 0xd83c000d83c000 0x2540a502540a50,
    row 0x6c780006c78000 0x12845281284528,
    row 0x36f000036f0000 0x89082948908294,
    row 0xf088a00f088a00 0xb340500b34050,
    row 0xe244500e244500 0x15980281598028,
    row 0xc720280c720280 0x28cc01428cc014,
    row 0x8e921008e92100 0x516400a516400a,
    row 0x1e490801e49080 0xa1b0005a1b0005,
    row 0x3c268003c26800 0x42d804242d8042,
    row 0x79114007911400 0x846c021846c021,
    row 0x885a02b678 0xa02b6780000885,
    row 0x240a5015b71 0x5015b71000240a,
    row 0x12142908de3 0x2908de30001214,
    row 0x92814866c7 0x14866c70000928,
    row 0x4d00b4330f 0xb4330f00004d0,
    row 0x222184a199e 0x84a199e0002221,
    row 0x11424252cbc 0x4252cbc0001142,
    row 0x28002ec010bc11 0x10bc1128002ec,
    row 0x140053600878c8 0x878c81400536,
    row 0xa00a1b01431a4 0x1431a40a00a1b,
    row 0x840144d00a2392 0xa2392840144d,
    row 0x42028660050789 0x507894202866,
    row 0xa0010b30028f44 0x28f44a0010b3,
    row 0x50021590015e22 0x15e225002159,
    row 0x441610a9be0000 0x9be0000441610a,
    row 0x2229085cdc4000 0xcdc40002229085,
    row 0x9052842678c000 0x678c0009052842,
    row 0x48a1421b31c000 0xb31c00048a1421,
    row 0x2540a50d83c000 0xd83c0002540a50,
    row 0x12845286c78000 0x6c780001284528,
    row 0x890829436f0000 0x36f00008908294,
    row 0xb34050f088a00 0xf088a000b34050,
    row 0x1598028e244500 0xe2445001598028,
    row 0x28cc014c720280 0xc72028028cc014,
    row 0x516400a8e92100 0x8e92100516400a,
    row 0xa1b00051e49080 0x1e49080a1b0005,
    row 0x42d80423c26800 0x3c2680042d8042,
    row 0x846c0217911400 0x7911400846c021] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_32 : ∃ W, IsWeighingMatrix (n := 60) 32 W :=
  of_rows 60 32 (rotating_rows 15 #[
    (0x51301c90c62c043, 0x8000414c10112a0, 1),
    (0x650419160218202, 0x1271000095018c5, 2),
    (0x518d010e0001053, 0x20204a803228724, 4),
    (0x8086404049c4000, 0x2540a3199412898, 8)]) (by decide) (by decide +kernel)

theorem weight32 (m : ℕ) (hw : 32 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 32 W := by
  apply of_interval 8 32 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W32_32
  · exact W36_32
  · exact W40_32
  · exact W44_32
  · exact W48_32
  · exact W52_32
  · exact W56_32
  · exact W60_32

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_33 : ∃ W, IsWeighingMatrix (n := 36) 33 W :=
  of_rows 36 33 (rotating_rows 9 #[
    (0xd617b6f15, 0x28e0490e2, 1),
    (0xc0cd62a48, 0x3d229c5b7, 2),
    (0xf6c551581, 0x938a6a5e, 4),
    (0x8a848f451, 0x717b703ac, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_33 : ∃ W, IsWeighingMatrix (n := 40) 33 W :=
  of_rows 40 33 (rotating_rows 10 #[
    (0xc348cb76bc, 0x2c12108943, 1),
    (0x42761af022, 0x1881a50edd, 2),
    (0xddabc06921, 0x22143d848c, 4),
    (0xaf088188b0, 0x50f764270d, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_33 : ∃ W, IsWeighingMatrix (n := 44) 33 W :=
  of_rows 44 33 (rotating_rows 11 #[
    (0x1859d34bbc4, 0x8286242402a, 1),
    (0x48c431e2048, 0x97328015697, 2),
    (0xf4af1250189, 0x900a886674, 4),
    (0x7881225cc14, 0x55e95230c2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_33 : ∃ W, IsWeighingMatrix (n := 48) 33 W :=
  of_rows 48 33 #[
    row 0xffeffeffe000 0x0,
    row 0x474474474000 0xb89b89b89000,
    row 0x8e88e88e8000 0x713713713000,
    row 0x1d21d21d2000 0xe25e25e25000,
    row 0x3a43a43a4000 0xc4bc4bc4b000,
    row 0x748748748000 0x897897897000,
    row 0xe90e90e90000 0x12f12f12f000,
    row 0xd22d22d22000 0x25d25d25d000,
    row 0xa46a46a46000 0x4b94b94b9000,
    row 0x48e48e48e000 0x971971971000,
    row 0x91c91c91c000 0x2e32e32e3000,
    row 0x23a23a23a000 0x5c55c55c5000,
    row 0xffe000000 0xffe000000ffe,
    row 0xb89474000b89 0x474b89000474,
    row 0x7138e8000713 0x8e87130008e8,
    row 0xe251d2000e25 0x1d2e250001d2,
    row 0xc4b3a4000c4b 0x3a4c4b0003a4,
    row 0x897748000897 0x748897000748,
    row 0x12fe9000012f 0xe9012f000e90,
    row 0x25dd2200025d 0xd2225d000d22,
    row 0x4b9a460004b9 0xa464b9000a46,
    row 0x97148e000971 0x48e97100048e,
    row 0x2e391c0002e3 0x91c2e300091c,
    row 0x5c523a0005c5 0x23a5c500023a,
    row 0xffe000000000 0xffeffe,
    row 0x474000b89b89 0xb89000474474,
    row 0x8e8000713713 0x7130008e88e8,
    row 0x1d2000e25e25 0xe250001d21d2,
    row 0x3a4000c4bc4b 0xc4b0003a43a4,
    row 0x748000897897 0x897000748748,
    row 0xe9000012f12f 0x12f000e90e90,
    row 0xd2200025d25d 0x25d000d22d22,
    row 0xa460004b94b9 0x4b9000a46a46,
    row 0x48e000971971 0x97100048e48e,
    row 0x91c0002e32e3 0x2e300091c91c,
    row 0x23a0005c55c5 0x5c500023a23a,
    row 0xffe000 0xffe000ffe,
    row 0xb89474b89 0x474b89474,
    row 0x7138e8713 0x8e87138e8,
    row 0xe251d2e25 0x1d2e251d2,
    row 0xc4b3a4c4b 0x3a4c4b3a4,
    row 0x897748897 0x748897748,
    row 0x12fe9012f 0xe9012fe90,
    row 0x25dd2225d 0xd2225dd22,
    row 0x4b9a464b9 0xa464b9a46,
    row 0x97148e971 0x48e97148e,
    row 0x2e391c2e3 0x91c2e391c,
    row 0x5c523a5c5 0x23a5c523a] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_33 : ∃ W, IsWeighingMatrix (n := 52) 33 W :=
  of_rows 52 33 (rotating_rows 13 #[
    (0x6581aad08e017, 0x1a06002561400, 1),
    (0x800834c02f2b0, 0x6ab00b2800847, 2),
    (0x710805c059800, 0x86a50001a66ab, 4),
    (0xbc351aac340, 0xa003886002cb0, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_33 : ∃ W, IsWeighingMatrix (n := 56) 33 W :=
  of_rows 56 33 (rotating_rows 14 #[
    (0x3ca7221100748b, 0xc1004d40200910, 1),
    (0x159129ed22c080, 0xc2260412440401, 2),
    (0x401348b81044d4, 0x809104a7b221, 4),
    (0xd22c020c227040, 0x24410041590f29, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_33 : ∃ W, IsWeighingMatrix (n := 60) 33 W :=
  of_rows 60 33 (rotating_rows 15 #[
    (0xd40ec807196c404, 0x21501008c090010, 1),
    (0x2011e0562021812, 0x40261508008632d, 2),
    (0xda6310102a10402, 0x240c0043c0ab201, 4),
    (0x8808481900990a8, 0x21b4c48046a07, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_33 : ∃ W, IsWeighingMatrix (n := 64) 33 W :=
  of_rows 64 33 #[
    row 0x1c001c001c0000 0x8ea38ea38ea30000,
    row 0x89008900890000 0x4756475647560000,
    row 0x43004300430000 0x2bac2bac2bac0000,
    row 0x26002600260000 0x1d591d591d590000,
    row 0xb0cab0cab0ca0000 0x831083108310000,
    row 0xd095d095d0950000 0x468046804680000,
    row 0xe03ae03ae03a0000 0x2c402c402c40000,
    row 0x7065706570650000 0x192019201920000,
    row 0x4c8e4c8e4c8e0000 0xa300a300a3000000,
    row 0x2947294729470000 0x5600560056000000,
    row 0x132b132b132b0000 0xac00ac00ac000000,
    row 0x861d861d861d0000 0x5900590059000000,
    row 0xca08ca08ca080000 0x34b034b034b00000,
    row 0x9504950495040000 0x62d062d062d00000,
    row 0x3a023a023a020000 0xc1e0c1e0c1e00000,
    row 0x6501650165010000 0x9870987098700000,
    row 0x8ea3001c00008ea3 0x1c8ea30000001c,
    row 0x4756008900004756 0x89475600000089,
    row 0x2bac004300002bac 0x432bac00000043,
    row 0x1d59002600001d59 0x261d5900000026,
    row 0x831b0ca00000831 0xb0ca08310000b0ca,
    row 0x468d09500000468 0xd09504680000d095,
    row 0x2c4e03a000002c4 0xe03a02c40000e03a,
    row 0x192706500000192 0x7065019200007065,
    row 0xa3004c8e0000a300 0x4c8ea30000004c8e,
    row 0x5600294700005600 0x2947560000002947,
    row 0xac00132b0000ac00 0x132bac000000132b,
    row 0x5900861d00005900 0x861d59000000861d,
    row 0x34b0ca08000034b0 0xca0834b00000ca08,
    row 0x62d09504000062d0 0x950462d000009504,
    row 0xc1e03a020000c1e0 0x3a02c1e000003a02,
    row 0x9870650100009870 0x6501987000006501,
    row 0x1c00008ea38ea3 0x8ea30000001c001c,
    row 0x89000047564756 0x4756000000890089,
    row 0x4300002bac2bac 0x2bac000000430043,
    row 0x2600001d591d59 0x1d59000000260026,
    row 0xb0ca000008310831 0x8310000b0cab0ca,
    row 0xd095000004680468 0x4680000d095d095,
    row 0xe03a000002c402c4 0x2c40000e03ae03a,
    row 0x7065000001920192 0x192000070657065,
    row 0x4c8e0000a300a300 0xa30000004c8e4c8e,
    row 0x2947000056005600 0x5600000029472947,
    row 0x132b0000ac00ac00 0xac000000132b132b,
    row 0x861d000059005900 0x59000000861d861d,
    row 0xca08000034b034b0 0x34b00000ca08ca08,
    row 0x9504000062d062d0 0x62d0000095049504,
    row 0x3a020000c1e0c1e0 0xc1e000003a023a02,
    row 0x6501000098709870 0x9870000065016501,
    row 0x8ea3001c8ea3 0x1c8ea3001c,
    row 0x475600894756 0x8947560089,
    row 0x2bac00432bac 0x432bac0043,
    row 0x1d5900261d59 0x261d590026,
    row 0x831b0ca0831 0xb0ca0831b0ca,
    row 0x468d0950468 0xd0950468d095,
    row 0x2c4e03a02c4 0xe03a02c4e03a,
    row 0x19270650192 0x706501927065,
    row 0xa3004c8ea300 0x4c8ea3004c8e,
    row 0x560029475600 0x294756002947,
    row 0xac00132bac00 0x132bac00132b,
    row 0x5900861d5900 0x861d5900861d,
    row 0x34b0ca0834b0 0xca0834b0ca08,
    row 0x62d0950462d0 0x950462d09504,
    row 0xc1e03a02c1e0 0x3a02c1e03a02,
    row 0x987065019870 0x650198706501] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_33 : ∃ W, IsWeighingMatrix (n := 68) 33 W :=
  of_rows 68 33 (rotating_rows 17 #[
    (0x48022237d8340c209, 0x4c48010841050, 1),
    (0x82460802584120842, 0x7d888000020a0c1a0, 2),
    (0x2c1b082400013120, 0x210804140401288df, 4),
    (0x610490841f6220000, 0x8280160e09189004, 8)]) (by decide) (by decide +kernel)

theorem weight33 (m : ℕ) (hw : 33 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 33 W := by
  apply of_interval 9 33 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W36_33
  · exact W40_33
  · exact W44_33
  · exact W48_33
  · exact W52_33
  · exact W56_33
  · exact W60_33
  · exact W64_33
  · exact W68_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_34 : ∃ W, IsWeighingMatrix (n := 36) 34 W :=
  of_rows 36 34 (rotating_rows 9 #[
    (0xb758fa5ec, 0x40a705a03, 1),
    (0x1cddbd82d, 0xe320407d2, 2),
    (0xa5fb1029c, 0x5a00eed63, 4),
    (0xf62d38c81, 0x1d2c736e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_34 : ∃ W, IsWeighingMatrix (n := 40) 34 W :=
  of_rows 40 34 #[
    row 0x180b4180b4 0xe7a43e7a43,
    row 0x8824988249 0x73d2673d26,
    row 0xc0132c0132 0x3de8c3de8c,
    row 0x6028560285 0x9ed589ed58,
    row 0x3014a3014a 0xcf4b1cf4b1,
    row 0xbb292bb292 0x4c6504c65,
    row 0xd9929d9929 0x64d2064d2,
    row 0xe8e54e8e54 0x718907189,
    row 0xf44aaf44aa 0x3b1403b14,
    row 0x7e1457e145 0x1e2a01e2a,
    row 0x5527e5527e 0xa0d80a0d80,
    row 0x2a72f2a72f 0x518c0518c0,
    row 0x94b9794b97 0x2b0602b060,
    row 0x495db495db 0x9622096220,
    row 0xa28fda28fd 0x4c7004c700,
    row 0xa501ca501c 0x1aae31aae3,
    row 0x4a80e4a80e 0x3177131771,
    row 0x9140791407 0x64bb864bb8,
    row 0x2c8132c813 0xc27ccc27cc,
    row 0x5241952419 0x8d1e68d1e6,
    row 0xe7a43180b4 0x180b4e7a43,
    row 0x73d2688249 0x8824973d26,
    row 0x3de8cc0132 0xc01323de8c,
    row 0x9ed5860285 0x602859ed58,
    row 0xcf4b13014a 0x3014acf4b1,
    row 0x4c65bb292 0xbb29204c65,
    row 0x64d2d9929 0xd9929064d2,
    row 0x7189e8e54 0xe8e5407189,
    row 0x3b14f44aa 0xf44aa03b14,
    row 0x1e2a7e145 0x7e14501e2a,
    row 0xa0d805527e 0x5527ea0d80,
    row 0x518c02a72f 0x2a72f518c0,
    row 0x2b06094b97 0x94b972b060,
    row 0x96220495db 0x495db96220,
    row 0x4c700a28fd 0xa28fd4c700,
    row 0x1aae3a501c 0xa501c1aae3,
    row 0x317714a80e 0x4a80e31771,
    row 0x64bb891407 0x9140764bb8,
    row 0xc27cc2c813 0x2c813c27cc,
    row 0x8d1e652419 0x524198d1e6] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_34 : ∃ W, IsWeighingMatrix (n := 44) 34 W :=
  of_rows 44 34 (rotating_rows 11 #[
    (0xd332f2f0a54, 0x2c8005070a2, 1),
    (0x4019952a20e, 0x9e8268515e1, 2),
    (0xc3c9504d001, 0x38228b32cbc, 4),
    (0x4a87067a164, 0x14587900699, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_34 : ∃ W, IsWeighingMatrix (n := 48) 34 W :=
  of_rows 48 34 #[
    row 0xc02680c0268 0xe3c911e3c911,
    row 0x840911840911 0x71e4a271e4a2,
    row 0xc004a2c004a2 0x38f24538f245,
    row 0x600245600245 0x1e790a1e790a,
    row 0x30090a30090a 0x8f34948f3494,
    row 0x180494180494 0xc79268c79268,
    row 0x9d8a249d8a24 0x23449023449,
    row 0xccc452ccc452 0x318a40318a4,
    row 0xe46889e46889 0x38152038152,
    row 0xf03164f03164 0x1c28901c289,
    row 0x7a12927a1292 0xe52400e524,
    row 0x3f05093f0509 0x7a12007a12,
    row 0x4a88fc4a88fc 0x911600911600,
    row 0x251c5e251c5e 0x4a23004a2300,
    row 0x922e0f922e0f 0x245180245180,
    row 0x485727485727 0x90a0c090a0c0,
    row 0x24a3b324a3b3 0x494840494840,
    row 0x9141f99141f9 0x268c00268c00,
    row 0xa24038a24038 0x4529c34529c3,
    row 0x45201c45201c 0x889ce1889ce1,
    row 0x88900e88900e 0x164e70164e70,
    row 0x164007164007 0x292f18292f18,
    row 0x292023292023 0x50978c50978c,
    row 0x509031509031 0xa243c6a243c6,
    row 0xe3c9110c0268 0xc0268e3c911,
    row 0x71e4a2840911 0x84091171e4a2,
    row 0x38f245c004a2 0xc004a238f245,
    row 0x1e790a600245 0x6002451e790a,
    row 0x8f349430090a 0x30090a8f3494,
    row 0xc79268180494 0x180494c79268,
    row 0x234499d8a24 0x9d8a24023449,
    row 0x318a4ccc452 0xccc4520318a4,
    row 0x38152e46889 0xe46889038152,
    row 0x1c289f03164 0xf0316401c289,
    row 0xe5247a1292 0x7a129200e524,
    row 0x7a123f0509 0x3f0509007a12,
    row 0x9116004a88fc 0x4a88fc911600,
    row 0x4a2300251c5e 0x251c5e4a2300,
    row 0x245180922e0f 0x922e0f245180,
    row 0x90a0c0485727 0x48572790a0c0,
    row 0x49484024a3b3 0x24a3b3494840,
    row 0x268c009141f9 0x9141f9268c00,
    row 0x4529c3a24038 0xa240384529c3,
    row 0x889ce145201c 0x45201c889ce1,
    row 0x164e7088900e 0x88900e164e70,
    row 0x292f18164007 0x164007292f18,
    row 0x50978c292023 0x29202350978c,
    row 0xa243c6509031 0x509031a243c6] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_34 : ∃ W, IsWeighingMatrix (n := 52) 34 W :=
  of_rows 52 34 (rotating_rows 13 #[
    (0x3e58023858c17, 0x80a20006a6288, 1),
    (0xb4f982e353, 0x804a00511c2c, 2),
    (0x9a1b05e500800, 0x6560a21a7c008, 4),
    (0x60bb2b0201014, 0x1444d0c0027cb, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_34 : ∃ W, IsWeighingMatrix (n := 56) 34 W :=
  of_rows 56 34 #[
    row 0x426c327426c327 0x85800108580010,
    row 0xa1341cea1341ce 0x42c002042c0020,
    row 0x519a09d519a09d 0xa060040a060040,
    row 0x28cf03a28cf03a 0x50300015030001,
    row 0x15658741565874 0x28180022818002,
    row 0xbb0c690bb0c69 0x140c004140c004,
    row 0x84d865384d8653 0xb040080b04008,
    row 0x82853808285380 0x6d408066d40806,
    row 0xc142700c142700 0x36a100336a1003,
    row 0x60a0e8060a0e80 0x9a520419a52041,
    row 0x3051d003051d00 0xcc280e0cc280e0,
    row 0x182ba00182ba00 0x66141306614130,
    row 0xc174800c17480 0xb308218b308218,
    row 0x70a980070a980 0xd88440cd88440c,
    row 0x309e860309e860 0x4109b004109b,
    row 0x19394301939430 0x8284d008284d,
    row 0xc74a180c74a18 0x1014660101466,
    row 0x6e850c06e850c 0x4a330004a33,
    row 0x83d028683d0286 0x85590008559,
    row 0xc1a6103c1a6103 0x102ec00102ec,
    row 0x614d0c1614d0c1 0x221360022136,
    row 0x4e01b424e01b42 0x20620a120620a1,
    row 0x9c00da19c00da1 0x40330504033050,
    row 0x3a026d03a026d0 0x80198288019828,
    row 0x74033287403328 0x20cc14020cc14,
    row 0xe801994e801994 0x50460a050460a,
    row 0xd202c8ad202c8a 0x9803050980305,
    row 0xa603605a603605 0x10c01c210c01c2,
    row 0x8580010426c327 0x426c3278580010,
    row 0x42c0020a1341ce 0xa1341ce42c0020,
    row 0xa060040519a09d 0x519a09da060040,
    row 0x503000128cf03a 0x28cf03a5030001,
    row 0x28180021565874 0x15658742818002,
    row 0x140c0040bb0c69 0xbb0c69140c004,
    row 0xb0400884d8653 0x84d86530b04008,
    row 0x6d408068285380 0x82853806d40806,
    row 0x36a1003c142700 0xc14270036a1003,
    row 0x9a5204160a0e80 0x60a0e809a52041,
    row 0xcc280e03051d00 0x3051d00cc280e0,
    row 0x6614130182ba00 0x182ba006614130,
    row 0xb3082180c17480 0xc17480b308218,
    row 0xd88440c070a980 0x70a980d88440c,
    row 0x4109b309e860 0x309e860004109b,
    row 0x8284d1939430 0x1939430008284d,
    row 0x1014660c74a18 0xc74a180101466,
    row 0x4a3306e850c 0x6e850c0004a33,
    row 0x855983d0286 0x83d02860008559,
    row 0x102ecc1a6103 0xc1a610300102ec,
    row 0x22136614d0c1 0x614d0c10022136,
    row 0x20620a14e01b42 0x4e01b4220620a1,
    row 0x40330509c00da1 0x9c00da14033050,
    row 0x80198283a026d0 0x3a026d08019828,
    row 0x20cc147403328 0x7403328020cc14,
    row 0x50460ae801994 0xe801994050460a,
    row 0x980305d202c8a 0xd202c8a0980305,
    row 0x10c01c2a603605 0xa60360510c01c2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_34 : ∃ W, IsWeighingMatrix (n := 60) 34 W :=
  of_rows 60 34 (rotating_rows 15 #[
    (0x48b2a2532304a16, 0x9180004585c0, 1),
    (0x80309a2650b008b, 0x148a20002e06460, 2),
    (0x831328584004600, 0x68801701344a894, 4),
    (0x942cd1005228004, 0xb81062600c2459, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_34 : ∃ W, IsWeighingMatrix (n := 64) 34 W :=
  of_rows 64 34 #[
    row 0x47180da047180da 0x8e2020008e2020,
    row 0x2b840b502b840b5 0x47104000471040,
    row 0x15c206b015c206b 0xa3088000a30880,
    row 0x802e10d6802e10d6 0xd1040100d10401,
    row 0x401708ad401708ad 0xe8020200e80202,
    row 0x208b045b208b045b 0x74010400740104,
    row 0x10c502b610c502b6 0x3a8008003a8008,
    row 0x8e2016d08e2016d 0x1d4010001d4010,
    row 0xb810da20b810da20 0x4700208047002080,
    row 0x5c08b5105c08b510 0xa3004040a3004040,
    row 0x2e046b082e046b08 0xd1008020d1008020,
    row 0x1702d6041702d604 0xe8000110e8000110,
    row 0x8b01ad028b01ad02 0x7400020874000208,
    row 0xc5805b01c5805b01 0x3a0004043a000404,
    row 0xe240b680e240b680 0x1d0008021d000802,
    row 0x71206d4071206d40 0x8e0010018e001001,
    row 0x80da008e80da008e 0x220107102201071,
    row 0x40b5004740b50047 0x14008b8014008b8,
    row 0x206b00a3206b00a3 0x8080045c8080045c,
    row 0x10d600d110d600d1 0x4001022e4001022e,
    row 0x8ad00e808ad00e8 0x2002011720020117,
    row 0x45b0074045b0074 0x1004808b1004808b,
    row 0x2b6003a02b6003a 0x80840c5080840c5,
    row 0x16d001d016d001d 0x41020e2041020e2,
    row 0xda024700da024700 0x2080b8042080b804,
    row 0xb501a300b501a300 0x40405c0240405c02,
    row 0x6b80d1006b80d100 0x80202e0180202e01,
    row 0xd640e800d640e800 0x110178001101780,
    row 0xad207400ad207400 0x2088b4002088b40,
    row 0x5b103a005b103a00 0x404c5200404c520,
    row 0xb6081d00b6081d00 0x802e2100802e210,
    row 0x6d048e006d048e00 0x1001710810017108,
    row 0x8e2020047180da 0x47180da008e2020,
    row 0x47104002b840b5 0x2b840b500471040,
    row 0xa30880015c206b 0x15c206b00a30880,
    row 0xd10401802e10d6 0x802e10d600d10401,
    row 0xe80202401708ad 0x401708ad00e80202,
    row 0x740104208b045b 0x208b045b00740104,
    row 0x3a800810c502b6 0x10c502b6003a8008,
    row 0x1d401008e2016d 0x8e2016d001d4010,
    row 0x47002080b810da20 0xb810da2047002080,
    row 0xa30040405c08b510 0x5c08b510a3004040,
    row 0xd10080202e046b08 0x2e046b08d1008020,
    row 0xe80001101702d604 0x1702d604e8000110,
    row 0x740002088b01ad02 0x8b01ad0274000208,
    row 0x3a000404c5805b01 0xc5805b013a000404,
    row 0x1d000802e240b680 0xe240b6801d000802,
    row 0x8e00100171206d40 0x71206d408e001001,
    row 0x220107180da008e 0x80da008e02201071,
    row 0x14008b840b50047 0x40b50047014008b8,
    row 0x8080045c206b00a3 0x206b00a38080045c,
    row 0x4001022e10d600d1 0x10d600d14001022e,
    row 0x2002011708ad00e8 0x8ad00e820020117,
    row 0x1004808b045b0074 0x45b00741004808b,
    row 0x80840c502b6003a 0x2b6003a080840c5,
    row 0x41020e2016d001d 0x16d001d041020e2,
    row 0x2080b804da024700 0xda0247002080b804,
    row 0x40405c02b501a300 0xb501a30040405c02,
    row 0x80202e016b80d100 0x6b80d10080202e01,
    row 0x1101780d640e800 0xd640e80001101780,
    row 0x2088b40ad207400 0xad20740002088b40,
    row 0x404c5205b103a00 0x5b103a000404c520,
    row 0x802e210b6081d00 0xb6081d000802e210,
    row 0x100171086d048e00 0x6d048e0010017108] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_34 : ∃ W, IsWeighingMatrix (n := 68) 34 W :=
  of_rows 68 34 (rotating_rows 17 #[
    (0x91c0e40824b31a840, 0x80810500108801a8, 1),
    (0x1416071350800844, 0x82048202003512598, 2),
    (0x8cd26a10010104140, 0x1108006a303899020, 4),
    (0xd4200884208121010, 0xd44669005052381, 8)]) (by decide) (by decide +kernel)

theorem weight34 (m : ℕ) (hw : 34 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 34 W := by
  apply of_interval 9 34 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W36_34
  · exact W40_34
  · exact W44_34
  · exact W48_34
  · exact W52_34
  · exact W56_34
  · exact W60_34
  · exact W64_34
  · exact W68_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_35 : ∃ W, IsWeighingMatrix (n := 36) 35 W :=
  of_rows 36 35 (rotating_rows 9 #[
    (0x5d5633f9e, 0xa2a8cc061, 1),
    (0x629773c60, 0x8d688c39f, 2),
    (0xfce7b44a3, 0x3184bb58, 4),
    (0xcf01a3545, 0x30fe58aba, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_35 : ∃ W, IsWeighingMatrix (n := 40) 35 W :=
  of_rows 40 35 (rotating_rows 10 #[
    (0x3aa79259ed, 0xc1582d2202, 1),
    (0x20cae7b748, 0xcf34180896, 2),
    (0x349edd0582, 0x896022ba79, 4),
    (0x7b625cf305, 0x808d220cea, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_35 : ∃ W, IsWeighingMatrix (n := 44) 35 W :=
  of_rows 44 35 (rotating_rows 11 #[
    (0xdd213f6b850, 0x22ccc094480, 1),
    (0x6797428128, 0x79068a406d7, 2),
    (0xf5a140d1330, 0xa52032e84f, 4),
    (0xa0149e4116, 0x901eb419ee9, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_35 : ∃ W, IsWeighingMatrix (n := 48) 35 W :=
  of_rows 48 35 (rotating_rows 12 #[
    (0x684f4c3183f5, 0x1410b2002c0a, 1),
    (0x26810b3f5002, 0x997414c0a318, 2),
    (0xc63f54140b2, 0x200c0a10bf4c, 4),
    (0x3f5200997141, 0xc0a0c6268684, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_35 : ∃ W, IsWeighingMatrix (n := 52) 35 W :=
  of_rows 52 35 (rotating_rows 13 #[
    (0x6a02bd867860e, 0x41424980950, 1),
    (0x48500acc1c4c0, 0x37a84012a033c, 2),
    (0x1e61838200509, 0x192540056af6, 4),
    (0x30700c8dea008, 0x4a80f31214d40, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_35 : ∃ W, IsWeighingMatrix (n := 56) 35 W :=
  of_rows 56 35 (rotating_rows 14 #[
    (0x42363e5611a23, 0x80049c0a00250c, 1),
    (0x1c8210688e800, 0xbe370009431584, 2),
    (0x10d5a23c0009c0, 0x800a50c084363e, 4),
    (0x688e002be36001, 0x943043501c8108, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_35 : ∃ W, IsWeighingMatrix (n := 60) 35 W :=
  of_rows 60 35 (rotating_rows 15 #[
    (0x8081a5034470ecd, 0x80840bb0d010, 1),
    (0x42102007669761, 0x814a2002808688e, 2),
    (0xb88a3b344000210, 0x437540420406940, 4),
    (0x1d9a86ea0528004, 0xa02171141084040, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_35 : ∃ W, IsWeighingMatrix (n := 64) 35 W :=
  of_rows 64 35 #[
    row 0xfe00 0xfe00fefe000000fe,
    row 0xd100d1d100002cd1 0x2c002c2c0000d12c,
    row 0xa300a3a3000058a3 0x580058580000a358,
    row 0x470047470000b047 0xb000b0b0000047b0,
    row 0x8d008d8d0000628d 0x6200626200008d62,
    row 0x1b001b1b0000c41b 0xc400c4c400001bc4,
    row 0x3500353500008a35 0x8a008a8a0000358a,
    row 0x6900696900001669 0x1600161600006916,
    row 0xfe 0xfefefe0000fe00,
    row 0xd1d1d10000d12c 0x2c2c2c00002cd1,
    row 0xa3a3a30000a358 0x585858000058a3,
    row 0x474747000047b0 0xb0b0b00000b047,
    row 0x8d8d8d00008d62 0x6262620000628d,
    row 0x1b1b1b00001bc4 0xc4c4c40000c41b,
    row 0x3535350000358a 0x8a8a8a00008a35,
    row 0x69696900006916 0x16161600001669,
    row 0xfefe0000fe000000 0xfe0000fe0000,
    row 0x2c2cd1002cd10000 0xd1d12c00d12c0000,
    row 0x5858a30058a30000 0xa3a35800a3580000,
    row 0xb0b04700b0470000 0x4747b00047b00000,
    row 0x62628d00628d0000 0x8d8d62008d620000,
    row 0xc4c41b00c41b0000 0x1b1bc4001bc40000,
    row 0x8a8a35008a350000 0x35358a00358a0000,
    row 0x1616690016690000 0x6969160069160000,
    row 0xfefe000000fe0000 0xfefe000000,
    row 0x2c2c00d1d12c0000 0xd1d1002c2cd10000,
    row 0x585800a3a3580000 0xa3a3005858a30000,
    row 0xb0b0004747b00000 0x474700b0b0470000,
    row 0x6262008d8d620000 0x8d8d0062628d0000,
    row 0xc4c4001b1bc40000 0x1b1b00c4c41b0000,
    row 0x8a8a0035358a0000 0x3535008a8a350000,
    row 0x1616006969160000 0x6969001616690000,
    row 0xfe00fe00fefe 0xfe00000000,
    row 0x2cd12c002c2c 0xd12cd100d1d1,
    row 0x58a358005858 0xa358a300a3a3,
    row 0xb047b000b0b0 0x47b047004747,
    row 0x628d62006262 0x8d628d008d8d,
    row 0xc41bc400c4c4 0x1bc41b001b1b,
    row 0x8a358a008a8a 0x358a35003535,
    row 0x166916001616 0x691669006969,
    row 0xfe00fefefe 0xfe0000000000,
    row 0xd12c002c2c2c 0x2cd100d1d1d1,
    row 0xa35800585858 0x58a300a3a3a3,
    row 0x47b000b0b0b0 0xb04700474747,
    row 0x8d6200626262 0x628d008d8d8d,
    row 0x1bc400c4c4c4 0xc41b001b1b1b,
    row 0x358a008a8a8a 0x8a3500353535,
    row 0x691600161616 0x166900696969,
    row 0xfe0000000000fe00 0xfe0000fefe0000,
    row 0x2cd10000d1d12c00 0xd12c00002c2cd100,
    row 0x58a30000a3a35800 0xa35800005858a300,
    row 0xb04700004747b000 0x47b00000b0b04700,
    row 0x628d00008d8d6200 0x8d62000062628d00,
    row 0xc41b00001b1bc400 0x1bc40000c4c41b00,
    row 0x8a35000035358a00 0x358a00008a8a3500,
    row 0x1669000069691600 0x6916000016166900,
    row 0xfe0000000000fe 0xfe000000fefe0000,
    row 0xd12c0000d1d1002c 0x2cd100002c2c00d1,
    row 0xa3580000a3a30058 0x58a30000585800a3,
    row 0x47b00000474700b0 0xb0470000b0b00047,
    row 0x8d6200008d8d0062 0x628d00006262008d,
    row 0x1bc400001b1b00c4 0xc41b0000c4c4001b,
    row 0x358a00003535008a 0x8a3500008a8a0035,
    row 0x6916000069690016 0x1669000016160069] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_35 : ∃ W, IsWeighingMatrix (n := 68) 35 W :=
  of_rows 68 35 (rotating_rows 17 #[
    (0x582e0011691aa8a44, 0x610820802e002020, 1),
    (0x2080e83514881700, 0x5100210c0404148d5, 2),
    (0xd5892291108600820, 0x7408080741a0045, 4),
    (0x4522003a144000c21, 0x10106ac480820b05c, 8)]) (by decide) (by decide +kernel)

theorem weight35 (m : ℕ) (hw : 35 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 35 W := by
  apply of_interval 9 35 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W36_35
  · exact W40_35
  · exact W44_35
  · exact W48_35
  · exact W52_35
  · exact W56_35
  · exact W60_35
  · exact W64_35
  · exact W68_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W36_36 : ∃ W, IsWeighingMatrix (n := 36) 36 W :=
  of_rows 36 36 #[
    row 0xffffbffff 0x40000,
    row 0xd18b7462f 0x2e748b9d0,
    row 0xa316e8c5f 0x5ce9173a0,
    row 0x462dd18bf 0xb9d22e740,
    row 0x8c5b6317d 0x73a49ce82,
    row 0x18b6c62fb 0xe74939d04,
    row 0x316d4c5f5 0xce92b3a0a,
    row 0x62da58be9 0x9d25a7416,
    row 0xc5b4717d1 0x3a4b8e82e,
    row 0x8b68e2fa3 0x74971d05c,
    row 0x16d1c5f47 0xe92e3a0b8,
    row 0x2da34be8d 0xd25cb4172,
    row 0x5b4657d19 0xa4b9a82e6,
    row 0xb68c6fa31 0x4973905ce,
    row 0x6d18df463 0x92e720b9c,
    row 0xda317e8c5 0x25ce8173a,
    row 0xb462fd18b 0x4b9d02e74,
    row 0x68c5fa317 0x973a05ce8,
    row 0x3fffe 0xffffc0001,
    row 0x2e743462d 0xd18bcb9d2,
    row 0x5ce828c5b 0xa317d73a4,
    row 0xb9d0118b7 0x462fee748,
    row 0x73a0a316d 0x8c5f5ce92,
    row 0xe741062db 0x18bef9d24,
    row 0xce828c5b5 0x317d73a4a,
    row 0x9d0598b69 0x62fa67496,
    row 0x3a0bb16d1 0xc5f44e92e,
    row 0x741722da3 0x8be8dd25c,
    row 0xe82e05b47 0x17d1fa4b8,
    row 0xd05c8b68d 0x2fa374972,
    row 0xa0b996d19 0x5f46692e6,
    row 0x4173ada31 0xbe8c525ce,
    row 0x82e71b463 0x7d18e4b9c,
    row 0x5ceb68c5 0xfa314973a,
    row 0xb9d2d18b 0xf462d2e74,
    row 0x173a1a317 0xe8c5e5ce8] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_36 : ∃ W, IsWeighingMatrix (n := 40) 36 W :=
  of_rows 40 36 #[
    row 0x180b4180b4 0xe7b0be7b0b,
    row 0x8824988249 0x73d9673d96,
    row 0xc0132c0132 0x3dccd3dccd,
    row 0x6028560285 0x9ec7a9ec7a,
    row 0x3014a3014a 0xcf635cf635,
    row 0xbb298bb298 0x4d6504d65,
    row 0xd992cd992c 0x66d2066d2,
    row 0xe8e46e8e46 0x71a9071a9,
    row 0xf44a3f44a3 0x3b5403b54,
    row 0x7e1517e151 0x1eaa01eaa,
    row 0x5527e5527e 0x8ad808ad80,
    row 0x2a72f2a72f 0xc58c0c58c0,
    row 0x94b9794b97 0x6346063460,
    row 0x495db495db 0x36a2036a20,
    row 0xa28fda28fd 0x1d7001d700,
    row 0xa441ca441c 0x5aae35aae3,
    row 0x4e00e4e00e 0xb1771b1771,
    row 0x9300793007 0x6cbb86cbb8,
    row 0x2981329813 0xd27ccd27cc,
    row 0x50c1950c19 0xad1e6ad1e6,
    row 0xe7b0b180b4 0x180b4e7b0b,
    row 0x73d9688249 0x8824973d96,
    row 0x3dccdc0132 0xc01323dccd,
    row 0x9ec7a60285 0x602859ec7a,
    row 0xcf6353014a 0x3014acf635,
    row 0x4d65bb298 0xbb29804d65,
    row 0x66d2d992c 0xd992c066d2,
    row 0x71a9e8e46 0xe8e46071a9,
    row 0x3b54f44a3 0xf44a303b54,
    row 0x1eaa7e151 0x7e15101eaa,
    row 0x8ad805527e 0x5527e8ad80,
    row 0xc58c02a72f 0x2a72fc58c0,
    row 0x6346094b97 0x94b9763460,
    row 0x36a20495db 0x495db36a20,
    row 0x1d700a28fd 0xa28fd1d700,
    row 0x5aae3a441c 0xa441c5aae3,
    row 0xb17714e00e 0x4e00eb1771,
    row 0x6cbb893007 0x930076cbb8,
    row 0xd27cc29813 0x29813d27cc,
    row 0xad1e650c19 0x50c19ad1e6] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_36 : ∃ W, IsWeighingMatrix (n := 44) 36 W :=
  of_rows 44 36 (rotating_rows 11 #[
    (0xd5cca329fe4, 0x2a20048601b, 1),
    (0x401757f210c, 0xa68a80de53, 2),
    (0xe53f9115001, 0x18406eeab28, 4),
    (0xfc830829951, 0x37ca5006ae, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_36 : ∃ W, IsWeighingMatrix (n := 48) 36 W :=
  of_rows 48 36 #[
    row 0x20c20c20c20c 0x9e19e19e19e1,
    row 0x821821821821 0x5d25d25d25d2,
    row 0x412412412412 0x3cc3cc3cc3cc,
    row 0xea4ea4ea4ea4 0x109109109109,
    row 0xe4ae4ae4ae4a 0x94094094094,
    row 0xf11f11f11f11 0x62062062062,
    row 0x527527527527 0x850850850850,
    row 0x257257257257 0x488488488488,
    row 0x88f88f88f88f 0x320320320320,
    row 0x904904904904 0x2b92b92b92b9,
    row 0x282282282282 0x47c47c47c47c,
    row 0x441441441441 0x93a93a93a93a,
    row 0x9e120c9e120c 0x20c9e120c9e1,
    row 0x5d28215d2821 0x8215d28215d2,
    row 0x3cc4123cc412 0x4123cc4123cc,
    row 0x109ea4109ea4 0xea4109ea4109,
    row 0x94e4a094e4a 0xe4a094e4a094,
    row 0x62f11062f11 0xf11062f11062,
    row 0x850527850527 0x527850527850,
    row 0x488257488257 0x257488257488,
    row 0x32088f32088f 0x88f32088f320,
    row 0x2b99042b9904 0x9042b99042b9,
    row 0x47c28247c282 0x28247c28247c,
    row 0x93a44193a441 0x44193a44193a,
    row 0x9e19e120c20c 0x20c20c9e19e1,
    row 0x5d25d2821821 0x8218215d25d2,
    row 0x3cc3cc412412 0x4124123cc3cc,
    row 0x109109ea4ea4 0xea4ea4109109,
    row 0x94094e4ae4a 0xe4ae4a094094,
    row 0x62062f11f11 0xf11f11062062,
    row 0x850850527527 0x527527850850,
    row 0x488488257257 0x257257488488,
    row 0x32032088f88f 0x88f88f320320,
    row 0x2b92b9904904 0x9049042b92b9,
    row 0x47c47c282282 0x28228247c47c,
    row 0x93a93a441441 0x44144193a93a,
    row 0x20c9e19e120c 0x9e120c20c9e1,
    row 0x8215d25d2821 0x5d28218215d2,
    row 0x4123cc3cc412 0x3cc4124123cc,
    row 0xea4109109ea4 0x109ea4ea4109,
    row 0xe4a094094e4a 0x94e4ae4a094,
    row 0xf11062062f11 0x62f11f11062,
    row 0x527850850527 0x850527527850,
    row 0x257488488257 0x488257257488,
    row 0x88f32032088f 0x32088f88f320,
    row 0x9042b92b9904 0x2b99049042b9,
    row 0x28247c47c282 0x47c28228247c,
    row 0x44193a93a441 0x93a44144193a] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_36 : ∃ W, IsWeighingMatrix (n := 52) 36 W :=
  of_rows 52 36 (rotating_rows 13 #[
    (0x414d426d9d478, 0x80001c8260887, 1),
    (0x27025068f0130, 0xc85400110f6ce, 2),
    (0xb9b51e2000072, 0x64221d283509, 4),
    (0xa3c0323215000, 0x443dcd89c0829, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_36 : ∃ W, IsWeighingMatrix (n := 56) 36 W :=
  of_rows 56 36 #[
    row 0x12d29bc12d29bc 0x8214010821401,
    row 0x886b4f8886b4f8 0x410a020410a02,
    row 0x4437a714437a71 0x2085040208504,
    row 0x2319d632319d63 0x80042888004288,
    row 0x908cec7908cec7 0x41021104102110,
    row 0x494670f494670f 0x20810a020810a0,
    row 0x25a139e25a139e 0x10428401042840,
    row 0x891e280891e28 0x16200d316200d3,
    row 0x44bc14044bc14 0x8a101698a10169,
    row 0x22788a022788a 0xc408274c408274,
    row 0x81131858113185 0x620443a620443a,
    row 0x408a3c2408a3c2 0xb10081db10081d,
    row 0x20447a120447a1 0x588104e588104e,
    row 0x1120f501120f50 0x2c420272c42027,
    row 0xe4f0408e4f0408 0xa052340a05234,
    row 0x73e020473e0204 0x840891a840891a,
    row 0xb9c4102b9c4102 0x421048d421048d,
    row 0x5d8c0815d8c081 0xa022246a022246,
    row 0x2f1e0402f1e040 0x50411235041123,
    row 0x963d020963d020 0x28808d128808d1,
    row 0xca78810ca78810 0x15024681502468,
    row 0x78145847814584 0x3c820903c8209,
    row 0xf10a282f10a282 0x4e414404e4144,
    row 0xe287101e287101 0x9700a209700a2,
    row 0xc7418c0c7418c0 0x10ba01110ba011,
    row 0x8ea2c208ea2c20 0x205d048205d048,
    row 0x1e516101e51610 0x412c824412c824,
    row 0x3c28b083c28b08 0x81944128194412,
    row 0x82140112d29bc 0x12d29bc0821401,
    row 0x410a02886b4f8 0x886b4f80410a02,
    row 0x2085044437a71 0x4437a710208504,
    row 0x80042882319d63 0x2319d638004288,
    row 0x4102110908cec7 0x908cec74102110,
    row 0x20810a0494670f 0x494670f20810a0,
    row 0x104284025a139e 0x25a139e1042840,
    row 0x16200d30891e28 0x891e2816200d3,
    row 0x8a10169044bc14 0x44bc148a10169,
    row 0xc408274022788a 0x22788ac408274,
    row 0x620443a8113185 0x8113185620443a,
    row 0xb10081d408a3c2 0x408a3c2b10081d,
    row 0x588104e20447a1 0x20447a1588104e,
    row 0x2c420271120f50 0x1120f502c42027,
    row 0xa05234e4f0408 0xe4f04080a05234,
    row 0x840891a73e0204 0x73e0204840891a,
    row 0x421048db9c4102 0xb9c4102421048d,
    row 0xa0222465d8c081 0x5d8c081a022246,
    row 0x50411232f1e040 0x2f1e0405041123,
    row 0x28808d1963d020 0x963d02028808d1,
    row 0x1502468ca78810 0xca788101502468,
    row 0x3c82097814584 0x781458403c8209,
    row 0x4e4144f10a282 0xf10a28204e4144,
    row 0x9700a2e287101 0xe28710109700a2,
    row 0x10ba011c7418c0 0xc7418c010ba011,
    row 0x205d0488ea2c20 0x8ea2c20205d048,
    row 0x412c8241e51610 0x1e51610412c824,
    row 0x81944123c28b08 0x3c28b088194412] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_36 : ∃ W, IsWeighingMatrix (n := 60) 36 W :=
  of_rows 60 36 (rotating_rows 15 #[
    (0x1812573f022092f, 0x81a8c00401640, 1),
    (0x862a90304978080, 0x79d40200b206044, 2),
    (0x910224bc0406a30, 0x80590120615cf, 4),
    (0x125e0101e750040, 0x2c81220618a8c09, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_36 : ∃ W, IsWeighingMatrix (n := 64) 36 W :=
  of_rows 64 36 #[
    row 0xeee0eee0eee0eee0 0x0,
    row 0x4440444044404440 0x9990999099909990,
    row 0x8880888088808880 0x3330333033303330,
    row 0x2220222022202220 0x5550555055505550,
    row 0xe000e000e000e00 0xe00ee00ee00ee00e,
    row 0x9409940994099409 0x4904490449044904,
    row 0x3803380338033803 0x8308830883088308,
    row 0x5205520552055205 0x2502250225022502,
    row 0xe000e000e000e000 0xee00ee00ee00ee,
    row 0x4099409940994099 0x9044904490449044,
    row 0x8033803380338033 0x3088308830883088,
    row 0x2055205520552055 0x5022502250225022,
    row 0xe000e000e000e0 0xe0e0e0e0e0e0e0e,
    row 0x949094909490949 0x494049404940494,
    row 0x383038303830383 0x838083808380838,
    row 0x525052505250525 0x252025202520252,
    row 0xeee00000eee0 0xeee00000eee00000,
    row 0x9990444099904440 0x4440999044409990,
    row 0x3330888033308880 0x8880333088803330,
    row 0x5550222055502220 0x2220555022205550,
    row 0xe00e0e00e00e0e00 0xe00e00e0e00e00e,
    row 0x4904940949049409 0x9409490494094904,
    row 0x8308380383083803 0x3803830838038308,
    row 0x2502520525025205 0x5205250252052502,
    row 0xeee00000eee000 0xe00000eee00000ee,
    row 0x9044409990444099 0x4099904440999044,
    row 0x3088803330888033 0x8033308880333088,
    row 0x5022205550222055 0x2055502220555022,
    row 0xe0e00e00e0e00e0 0xe00e0e00e00e0e,
    row 0x494094904940949 0x949049409490494,
    row 0x838038308380383 0x383083803830838,
    row 0x252052502520525 0x525025205250252,
    row 0xeee0eee0 0xeee0eee000000000,
    row 0x9990999044404440 0x4440444099909990,
    row 0x3330333088808880 0x8880888033303330,
    row 0x5550555022202220 0x2220222055505550,
    row 0xe00ee00e0e000e00 0xe000e00e00ee00e,
    row 0x4904490494099409 0x9409940949044904,
    row 0x8308830838033803 0x3803380383088308,
    row 0x2502250252055205 0x5205520525022502,
    row 0xee00eee000e000 0xe000e00000ee00ee,
    row 0x9044904440994099 0x4099409990449044,
    row 0x3088308880338033 0x8033803330883088,
    row 0x5022502220552055 0x2055205550225022,
    row 0xe0e0e0e00e000e0 0xe000e00e0e0e0e,
    row 0x494049409490949 0x949094904940494,
    row 0x838083803830383 0x383038308380838,
    row 0x252025205250525 0x525052502520252,
    row 0xeee000000000eee0 0xeee0eee00000,
    row 0x4440999099904440 0x9990444044409990,
    row 0x8880333033308880 0x3330888088803330,
    row 0x2220555055502220 0x5550222022205550,
    row 0xe00e00ee00e0e00 0xe00e0e000e00e00e,
    row 0x9409490449049409 0x4904940994094904,
    row 0x3803830883083803 0x8308380338038308,
    row 0x5205250225025205 0x2502520552052502,
    row 0xe00000ee00eee000 0xeee000e00000ee,
    row 0x4099904490444099 0x9044409940999044,
    row 0x8033308830888033 0x3088803380333088,
    row 0x2055502250222055 0x5022205520555022,
    row 0xe00e0e0e0e00e0 0xe0e00e000e00e0e,
    row 0x949049404940949 0x494094909490494,
    row 0x383083808380383 0x838038303830838,
    row 0x525025202520525 0x252052505250252] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_36 : ∃ W, IsWeighingMatrix (n := 68) 36 W :=
  of_rows 68 36 (rotating_rows 17 #[
    (0x6529c0a321108d01a, 0x1046080000a0023c1, 1),
    (0x23294da0340500, 0x98a00c41047830884, 2),
    (0x90883406862082000, 0x5008f0594a7028c, 4),
    (0x680d002826280208c, 0x11e0c84400008ca53, 8)]) (by decide) (by decide +kernel)

theorem weight36 (m : ℕ) (hw : 36 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 36 W := by
  apply of_interval 9 36 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W36_36
  · exact W40_36
  · exact W44_36
  · exact W48_36
  · exact W52_36
  · exact W56_36
  · exact W60_36
  · exact W64_36
  · exact W68_36

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_37 : ∃ W, IsWeighingMatrix (n := 40) 37 W :=
  of_rows 40 37 (rotating_rows 10 #[
    (0xca7eb70c8b, 0x3581487164, 1),
    (0x1432922e1c, 0xebcd6591c3, 2),
    (0x61c8b35814, 0x9c164ca7eb, 4),
    (0x22e70ebcd6, 0x5918714329, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_37 : ∃ W, IsWeighingMatrix (n := 44) 37 W :=
  of_rows 44 37 (rotating_rows 11 #[
    (0xfe2454e9ad3, 0x1d0211612c, 1),
    (0x8818fd69a2c, 0x544700961d3, 2),
    (0x65cb4ce0408, 0x1a24b31f915, 4),
    (0x5a63455100e, 0x258cba207f1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_37 : ∃ W, IsWeighingMatrix (n := 48) 37 W :=
  of_rows 48 37 (rotating_rows 12 #[
    (0xa808b327e6b4, 0x4c74c400949, 1),
    (0x19780a6b4400, 0xe6819094927e, 2),
    (0x3f26b419074c, 0x194980a8b3, 4),
    (0x6b4001e6804c, 0x9493f2197a80, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_37 : ∃ W, IsWeighingMatrix (n := 52) 37 W :=
  of_rows 52 37 (rotating_rows 13 #[
    (0x587886e2aa672, 0x2784090d04004, 1),
    (0x9203c34ce4682, 0x6c203c8009155, 2),
    (0xd5419c81e5024, 0x20b0011e1a21b, 4),
    (0x3391059b084f0, 0x26aa2480b0f, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_37 : ∃ W, IsWeighingMatrix (n := 56) 37 W :=
  of_rows 56 37 (rotating_rows 14 #[
    (0xf9973ca283a200, 0x468c351600000, 1),
    (0x561b4cf8800580, 0xa9e4b100000a0e, 2),
    (0x382a2002c40c35, 0xd0000d33f3ca, 4),
    (0x8800034a9e411a, 0xe0a561be65, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_37 : ∃ W, IsWeighingMatrix (n := 60) 37 W :=
  of_rows 60 37 (rotating_rows 15 #[
    (0x48ab5910398e27, 0x2610268a002048, 1),
    (0xac80a2407139400, 0x135a0c810242073, 2),
    (0x6702389c190409a, 0x1481214482d64, 4),
    (0x1c4e00284d68130, 0x4090ce06b200245, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_37 : ∃ W, IsWeighingMatrix (n := 64) 37 W :=
  of_rows 64 37 (rotating_rows 16 #[
    (0xc080526f84331e0a, 0x20249008c40151, 1),
    (0x49280811e0a08c4, 0x7b25020001518433, 2),
    (0xe6101e0a02002490, 0x118801518081526f, 4),
    (0x1e0a11887b250020, 0x151e6100492c080, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_37 : ∃ W, IsWeighingMatrix (n := 68) 37 W :=
  of_rows 68 37 (rotating_rows 17 #[
    (0x592056a03a0b0ca06, 0x20000806853070010, 1),
    (0x2c0200935940c2983, 0x80ad0000a0021d058, 2),
    (0x8d05b28180004201a, 0x60ca40040049b5a80, 4),
    (0x65033065202b44000, 0x80084682cb008b240, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_37 : ∃ W, IsWeighingMatrix (n := 72) 37 W :=
  of_rows 72 37 (rotating_rows 18 #[
    (0x2e223418a260011a72, 0x80580245100400000d, 1),
    (0x45120223a469c80100, 0xa8c160d00000349800, 2),
    (0xc91a72834002451, 0x400000d088eb418a, 4),
    (0x469c80100a8c160160, 0x34003245120b888, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_37 : ∃ W, IsWeighingMatrix (n := 76) 37 W :=
  of_rows 76 37 (rotating_rows 19 #[
    (0x22da130ba4050007809, 0x9404442410000020604, 1),
    (0x104840b6883c0480000, 0xcba1944051030200a00, 2),
    (0x2801e026880a10904, 0x8181016d14c2e9, 4),
    (0xf012000032e864a022, 0x40c08005004121116d0, 8)]) (by decide) (by decide +kernel)

theorem weight37 (m : ℕ) (hw : 37 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 37 W := by
  apply of_interval 10 37 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W40_37
  · exact W44_37
  · exact W48_37
  · exact W52_37
  · exact W56_37
  · exact W60_37
  · exact W64_37
  · exact W68_37
  · exact W72_37
  · exact W76_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_38 : ∃ W, IsWeighingMatrix (n := 40) 38 W :=
  of_rows 40 38 #[
    row 0xffffeffffe 0x0,
    row 0x615e4615e4 0x9ea199ea19,
    row 0xc2bc8c2bc8 0x3d4333d433,
    row 0x8579285792 0x7a8657a865,
    row 0xaf260af26 0xf50c9f50c9,
    row 0x15e4c15e4c 0xea193ea193,
    row 0x2bc982bc98 0xd4327d4327,
    row 0x5793057930 0xa864fa864f,
    row 0xaf260af260 0x50c9f50c9f,
    row 0x5e4c25e4c2 0xa193da193d,
    row 0xbc984bc984 0x4327b4327b,
    row 0x7930a7930a 0x864f5864f5,
    row 0xf2614f2614 0xc9eb0c9eb,
    row 0xe4c2ae4c2a 0x193d5193d5,
    row 0xc9856c9856 0x327a9327a9,
    row 0x930ae930ae 0x64f5164f51,
    row 0x2615e2615e 0xc9ea1c9ea1,
    row 0x4c2bc4c2bc 0x93d4393d43,
    row 0x9857898578 0x27a8727a87,
    row 0x30af230af2 0x4f50d4f50d,
    row 0xffffe 0xffffe00000,
    row 0x9ea19615e4 0x615e49ea19,
    row 0x3d433c2bc8 0xc2bc83d433,
    row 0x7a86585792 0x857927a865,
    row 0xf50c90af26 0xaf26f50c9,
    row 0xea19315e4c 0x15e4cea193,
    row 0xd43272bc98 0x2bc98d4327,
    row 0xa864f57930 0x57930a864f,
    row 0x50c9faf260 0xaf26050c9f,
    row 0xa193d5e4c2 0x5e4c2a193d,
    row 0x4327bbc984 0xbc9844327b,
    row 0x864f57930a 0x7930a864f5,
    row 0xc9ebf2614 0xf26140c9eb,
    row 0x193d5e4c2a 0xe4c2a193d5,
    row 0x327a9c9856 0xc9856327a9,
    row 0x64f51930ae 0x930ae64f51,
    row 0xc9ea12615e 0x2615ec9ea1,
    row 0x93d434c2bc 0x4c2bc93d43,
    row 0x27a8798578 0x9857827a87,
    row 0x4f50d30af2 0x30af24f50d] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_38 : ∃ W, IsWeighingMatrix (n := 44) 38 W :=
  of_rows 44 38 (rotating_rows 11 #[
    (0x539858bd277, 0x2c632742900, 1),
    (0x4983953be85, 0xb42c688017a, 2),
    (0x2f49dd8d0c9, 0xd0a40072e16, 4),
    (0x4efa16d0963, 0x2005e92629c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_38 : ∃ W, IsWeighingMatrix (n := 48) 38 W :=
  of_rows 48 38 #[
    row 0x41164041164 0xf3ca0bf3ca0b,
    row 0x820889820889 0x79e51679e516,
    row 0x410452410452 0x3cf2ac3cf2ac,
    row 0x208a24208a24 0x9e71599e7159,
    row 0x104509104509 0xcf38b2cf38b2,
    row 0x82292082292 0xe79465e79465,
    row 0x9d09289d0928 0x4272c54272c5,
    row 0xcc8254cc8254 0x2335a22335a2,
    row 0xe4448ae4448a 0x139b11139b11,
    row 0xf02905f02905 0xbc6680bc668,
    row 0x781262781262 0x5ec9405ec94,
    row 0x3e04913e0491 0x80f94a80f94a,
    row 0x5249fc5249fc 0x88b40188b401,
    row 0x289cde289cde 0x456220456220,
    row 0x152e4f152e4f 0xa2c110a2c110,
    row 0x8a4f278a4f27 0x519088519088,
    row 0x4497b34497b3 0x2b20442b2044,
    row 0xa123f9a123f9 0x165802165802,
    row 0x92243c92243c 0x2d49c12d49c1,
    row 0x25121e25121e 0x58ace058ace0,
    row 0x4a810f4a810f 0xb05e50b05e50,
    row 0x9140a79140a7 0x662f08662f08,
    row 0x24a07324a073 0xc91784c91784,
    row 0x485839485839 0x9683c29683c2,
    row 0xf3ca0b041164 0x41164f3ca0b,
    row 0x79e516820889 0x82088979e516,
    row 0x3cf2ac410452 0x4104523cf2ac,
    row 0x9e7159208a24 0x208a249e7159,
    row 0xcf38b2104509 0x104509cf38b2,
    row 0xe79465082292 0x82292e79465,
    row 0x4272c59d0928 0x9d09284272c5,
    row 0x2335a2cc8254 0xcc82542335a2,
    row 0x139b11e4448a 0xe4448a139b11,
    row 0xbc668f02905 0xf029050bc668,
    row 0x5ec94781262 0x78126205ec94,
    row 0x80f94a3e0491 0x3e049180f94a,
    row 0x88b4015249fc 0x5249fc88b401,
    row 0x456220289cde 0x289cde456220,
    row 0xa2c110152e4f 0x152e4fa2c110,
    row 0x5190888a4f27 0x8a4f27519088,
    row 0x2b20444497b3 0x4497b32b2044,
    row 0x165802a123f9 0xa123f9165802,
    row 0x2d49c192243c 0x92243c2d49c1,
    row 0x58ace025121e 0x25121e58ace0,
    row 0xb05e504a810f 0x4a810fb05e50,
    row 0x662f089140a7 0x9140a7662f08,
    row 0xc9178424a073 0x24a073c91784,
    row 0x9683c2485839 0x4858399683c2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_38 : ∃ W, IsWeighingMatrix (n := 52) 38 W :=
  of_rows 52 38 (rotating_rows 13 #[
    (0xac7e6bb4080bc, 0x5381844090042, 1),
    (0x4437c68178048, 0xbac8394085a04, 2),
    (0x90282f01ca611, 0x90010be359ae, 4),
    (0x5e0482eb2a70, 0x21481510d58f, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_38 : ∃ W, IsWeighingMatrix (n := 56) 38 W :=
  of_rows 56 38 #[
    row 0xdc85417dc85417 0x20101682010168,
    row 0x6f40a2e6f40a2e 0x10080d110080d1,
    row 0xb6a055cb6a055c 0x8060230806023,
    row 0xda502b9da502b9 0x5010460501046,
    row 0xec2a172ec2a172 0x28080d028080d,
    row 0x76150e576150e5 0x804041a804041a,
    row 0xbb0a84bbb0a84b 0x40202344020234,
    row 0x1174b821174b82 0x420b428420b428,
    row 0x9b970109b9701 0xa006894a006894,
    row 0x4dee4004dee40 0x510118a510118a,
    row 0x36dca0036dca0 0x28823052882305,
    row 0x81b791081b7910 0x14406c214406c2,
    row 0x41db28841db288 0xa20d210a20d21,
    row 0x20ee58420ee584 0x8411a508411a50,
    row 0xa5c1040a5c104 0x21a2ea121a2ea1,
    row 0x84b808284b8082 0x11477501147750,
    row 0x43720014372001 0x88dba8088dba8,
    row 0xa0e5040a0e5040 0x51ad94051ad94,
    row 0x51c882051c8820 0x23768a023768a,
    row 0x29944102994410 0x806bb05806bb05,
    row 0x152c208152c208 0x40d1dc240d1dc2,
    row 0x2e410902e41090 0xd01446ed01446e,
    row 0x5c228085c22808 0xa308237a308237,
    row 0xb811404b811404 0x468415b468415b,
    row 0x7208a027208a02 0x8d400ed8d400ed,
    row 0xe404501e404501 0x1aa20761aa2076,
    row 0xcb002c0cb002c0 0x345103b345103b,
    row 0x96821209682120 0x682885d682885d,
    row 0x2010168dc85417 0xdc854172010168,
    row 0x10080d16f40a2e 0x6f40a2e10080d1,
    row 0x806023b6a055c 0xb6a055c0806023,
    row 0x501046da502b9 0xda502b90501046,
    row 0x28080dec2a172 0xec2a172028080d,
    row 0x804041a76150e5 0x76150e5804041a,
    row 0x4020234bb0a84b 0xbb0a84b4020234,
    row 0x420b4281174b82 0x1174b82420b428,
    row 0xa00689409b9701 0x9b9701a006894,
    row 0x510118a04dee40 0x4dee40510118a,
    row 0x2882305036dca0 0x36dca02882305,
    row 0x14406c281b7910 0x81b791014406c2,
    row 0xa20d2141db288 0x41db2880a20d21,
    row 0x8411a5020ee584 0x20ee5848411a50,
    row 0x21a2ea10a5c104 0xa5c10421a2ea1,
    row 0x114775084b8082 0x84b80821147750,
    row 0x88dba84372001 0x4372001088dba8,
    row 0x51ad94a0e5040 0xa0e5040051ad94,
    row 0x23768a51c8820 0x51c8820023768a,
    row 0x806bb052994410 0x2994410806bb05,
    row 0x40d1dc2152c208 0x152c20840d1dc2,
    row 0xd01446e2e41090 0x2e41090d01446e,
    row 0xa3082375c22808 0x5c22808a308237,
    row 0x468415bb811404 0xb811404468415b,
    row 0x8d400ed7208a02 0x7208a028d400ed,
    row 0x1aa2076e404501 0xe4045011aa2076,
    row 0x345103bcb002c0 0xcb002c0345103b,
    row 0x682885d9682120 0x9682120682885d] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_38 : ∃ W, IsWeighingMatrix (n := 60) 38 W :=
  of_rows 60 38 (rotating_rows 15 #[
    (0x42aca60c2425c4f, 0x340240c11202230, 1),
    (0x6046a86e27a240, 0x60ca80591180484, 2),
    (0x1091713d00b1030, 0x12288c0d50a983, 4),
    (0xb89e02458329a01, 0x446021201812156, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_38 : ∃ W, IsWeighingMatrix (n := 64) 38 W :=
  of_rows 64 38 #[
    row 0x597a6880597a6880 0x2680050026800500,
    row 0xac3d3401ac3d3401 0x1340820013408200,
    row 0x569e1a02569e1a02 0x8920410089204100,
    row 0x2b4f0d042b4f0d04 0xc410a000c410a000,
    row 0x95a7860895a78608 0x6208500062085000,
    row 0xcad34310cad34310 0x3104280031042800,
    row 0x65e9a12065e9a120 0x9802140098021400,
    row 0xb2f4d040b2f4d040 0x4c010a004c010a00,
    row 0x804d8005804d8005 0x2f3200682f320068,
    row 0x40a6018240a60182 0x9719003497190034,
    row 0x2053024120530241 0xcb8c001acb8c001a,
    row 0x10a904a010a904a0 0xe546000de546000d,
    row 0x8d4085008d40850 0xf2230086f2230086,
    row 0x46a1028046a1028 0x7991004379910043,
    row 0x235201402352014 0xbcc800a1bcc800a1,
    row 0x19a400a019a400a 0x5e6400d05e6400d0,
    row 0xb8032800b803280 0x50004d7a50004d7a,
    row 0x8501194085011940 0x2800a63d2800a63d,
    row 0xc2028c20c2028c20 0x1400539e1400539e,
    row 0x6104461061044610 0xa00a94f0a00a94f,
    row 0xb0082308b0082308 0x500d4a70500d4a7,
    row 0x5810910458109104 0x82006ad382006ad3,
    row 0x2c20c8022c20c802 0x410035e9410035e9,
    row 0x1640640116406401 0xa0009af4a0009af4,
    row 0x80502f2680502f26 0xb8059000b8059,
    row 0x128971301289713 0x8540ac008540ac,
    row 0x214cb890214cb89 0xc2205600c22056,
    row 0x40ae5c4040ae5c4 0x61102b0061102b,
    row 0x805f2620805f262 0xb0089500b00895,
    row 0x1082793110827931 0x5804ca005804ca,
    row 0x2041bc982041bc98 0x2c0265002c0265,
    row 0x40a05e4c40a05e4c 0x1601b2001601b2,
    row 0x26800500597a6880 0x597a688026800500,
    row 0x13408200ac3d3401 0xac3d340113408200,
    row 0x89204100569e1a02 0x569e1a0289204100,
    row 0xc410a0002b4f0d04 0x2b4f0d04c410a000,
    row 0x6208500095a78608 0x95a7860862085000,
    row 0x31042800cad34310 0xcad3431031042800,
    row 0x9802140065e9a120 0x65e9a12098021400,
    row 0x4c010a00b2f4d040 0xb2f4d0404c010a00,
    row 0x2f320068804d8005 0x804d80052f320068,
    row 0x9719003440a60182 0x40a6018297190034,
    row 0xcb8c001a20530241 0x20530241cb8c001a,
    row 0xe546000d10a904a0 0x10a904a0e546000d,
    row 0xf223008608d40850 0x8d40850f2230086,
    row 0x79910043046a1028 0x46a102879910043,
    row 0xbcc800a102352014 0x2352014bcc800a1,
    row 0x5e6400d0019a400a 0x19a400a5e6400d0,
    row 0x50004d7a0b803280 0xb80328050004d7a,
    row 0x2800a63d85011940 0x850119402800a63d,
    row 0x1400539ec2028c20 0xc2028c201400539e,
    row 0xa00a94f61044610 0x610446100a00a94f,
    row 0x500d4a7b0082308 0xb00823080500d4a7,
    row 0x82006ad358109104 0x5810910482006ad3,
    row 0x410035e92c20c802 0x2c20c802410035e9,
    row 0xa0009af416406401 0x16406401a0009af4,
    row 0xb805980502f26 0x80502f26000b8059,
    row 0x8540ac01289713 0x1289713008540ac,
    row 0xc220560214cb89 0x214cb8900c22056,
    row 0x61102b040ae5c4 0x40ae5c40061102b,
    row 0xb008950805f262 0x805f26200b00895,
    row 0x5804ca10827931 0x10827931005804ca,
    row 0x2c02652041bc98 0x2041bc98002c0265,
    row 0x1601b240a05e4c 0x40a05e4c001601b2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_38 : ∃ W, IsWeighingMatrix (n := 68) 38 W :=
  of_rows 68 38 (rotating_rows 17 #[
    (0xde490a019d1084429, 0x132414820e010040, 1),
    (0x8250524f488530700, 0x300a099020080e884, 2),
    (0x108b910a44c810520, 0x807040102927a2806, 4),
    (0x2214c0380c0280264, 0x80200845e0941bc92, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_38 : ∃ W, IsWeighingMatrix (n := 72) 38 W :=
  of_rows 72 38 #[
    row 0xc8042741dc8042741d 0x208000960208000960,
    row 0x640213a3a640213a3a 0x9000004c19000004c1,
    row 0x320129c74320129c74 0x480000382480000382,
    row 0x190094ee8190094ee8 0x240020105240020105,
    row 0xc806a7d00c806a7d0 0x12001000b12001000b,
    row 0x8640353a18640353a1 0x90008016090008016,
    row 0x43203a94343203a943 0x4800402c04800402c,
    row 0x21901d48721901d487 0x820002058820002058,
    row 0x90880eb0e90880eb0e 0x4100010b04100010b0,
    row 0x4243a04004243a04 0x420ac13a0420ac13a,
    row 0x6107402006107402 0x2105829d02105829d,
    row 0x308e80100308e801 0x1483054e01483054e,
    row 0x185d10000185d100 0xa420aa700a420aa7,
    row 0x4c3a080004c3a080 0x801201753801201753,
    row 0x2634240002634240 0x400902da9400902da9,
    row 0x1328620001328620 0x2004859d42004859d4,
    row 0x990e10000990e10 0x10024b0ea10024b0ea,
    row 0x4e1c080004e1c08 0x84116075084116075,
    row 0xae0750400ae0750400 0x105821210105821210,
    row 0x570e88200570e88200 0x83070808083070808,
    row 0x2b9d240002b9d24000 0x46098404046098404,
    row 0x95ba1200095ba12000 0x2414c20202414c202,
    row 0xcaf409000caf409000 0x102e60010102e6001,
    row 0xe56844800e56844800 0x8593100008593100,
    row 0x72d0c240072d0c2400 0x800b09880800b09880,
    row 0xb921c1200b921c1200 0x401604c40401604c40,
    row 0x5cc3a08005cc3a0800 0x202c02620202c02620,
    row 0xe88010410e8801041 0xb05700190b05700190,
    row 0x1d04009201d0400920 0x60ab800c860ab800c8,
    row 0x3a02004903a0200490 0xc115c0064c115c0064,
    row 0x740100248740100248 0x82cac003282cac0032,
    row 0xe800a0024e800a0024 0x5e54001905e540019,
    row 0xd08050012d08050012 0xb728010c0b728010c,
    row 0xa1c008009a1c008009 0x163940086163940086,
    row 0x43a00410443a004104 0x2c5c800432c5c80043,
    row 0x871002082871002082 0x582e40121582e40121,
    row 0x208000960c8042741d 0xc8042741d208000960,
    row 0x9000004c1640213a3a 0x640213a3a9000004c1,
    row 0x480000382320129c74 0x320129c74480000382,
    row 0x240020105190094ee8 0x190094ee8240020105,
    row 0x12001000b0c806a7d0 0xc806a7d012001000b,
    row 0x900080168640353a1 0x8640353a1090008016,
    row 0x4800402c43203a943 0x43203a94304800402c,
    row 0x82000205821901d487 0x21901d487820002058,
    row 0x4100010b090880eb0e 0x90880eb0e4100010b0,
    row 0x420ac13a004243a04 0x4243a040420ac13a,
    row 0x2105829d006107402 0x610740202105829d,
    row 0x1483054e00308e801 0x308e80101483054e,
    row 0xa420aa700185d100 0x185d10000a420aa7,
    row 0x801201753004c3a080 0x4c3a080801201753,
    row 0x400902da9002634240 0x2634240400902da9,
    row 0x2004859d4001328620 0x13286202004859d4,
    row 0x10024b0ea000990e10 0x990e1010024b0ea,
    row 0x841160750004e1c08 0x4e1c08084116075,
    row 0x105821210ae0750400 0xae0750400105821210,
    row 0x83070808570e88200 0x570e88200083070808,
    row 0x460984042b9d24000 0x2b9d24000046098404,
    row 0x2414c20295ba12000 0x95ba1200002414c202,
    row 0x102e6001caf409000 0xcaf4090000102e6001,
    row 0x8593100e56844800 0xe56844800008593100,
    row 0x800b0988072d0c2400 0x72d0c2400800b09880,
    row 0x401604c40b921c1200 0xb921c1200401604c40,
    row 0x202c026205cc3a0800 0x5cc3a0800202c02620,
    row 0xb057001900e8801041 0xe8801041b05700190,
    row 0x60ab800c81d0400920 0x1d040092060ab800c8,
    row 0xc115c00643a0200490 0x3a0200490c115c0064,
    row 0x82cac0032740100248 0x74010024882cac0032,
    row 0x5e540019e800a0024 0xe800a002405e540019,
    row 0xb728010cd08050012 0xd080500120b728010c,
    row 0x163940086a1c008009 0xa1c008009163940086,
    row 0x2c5c8004343a004104 0x43a0041042c5c80043,
    row 0x582e40121871002082 0x871002082582e40121] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_38 : ∃ W, IsWeighingMatrix (n := 76) 38 W :=
  of_rows 76 38 (rotating_rows 19 #[
    (0x4086ba286a2344c8300, 0xa30041380040904000, 1),
    (0x3904ac206418000812, 0xac28a018a0200044689, 2),
    (0xc8b1120c000314104e0, 0x24080100015840e8a1a, 4),
    (0x9060048102b0a285180, 0x8001916200e4120435, 8)]) (by decide) (by decide +kernel)

theorem weight38 (m : ℕ) (hw : 38 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 38 W := by
  apply of_interval 10 38 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W40_38
  · exact W44_38
  · exact W48_38
  · exact W52_38
  · exact W56_38
  · exact W60_38
  · exact W64_38
  · exact W68_38
  · exact W72_38
  · exact W76_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_39 : ∃ W, IsWeighingMatrix (n := 40) 39 W :=
  of_rows 40 39 #[
    row 0xfffffffffe 0x0,
    row 0x9ea1a9ea18 0x615e5615e5,
    row 0x3d4363d432 0xc2bc9c2bc9,
    row 0x7a86c7a864 0x8579385793,
    row 0xf50d8f50c8 0xaf270af27,
    row 0xea1b2ea192 0x15e4d15e4d,
    row 0xd4366d4326 0x2bc992bc99,
    row 0xa86cea864e 0x5793157931,
    row 0x50d9e50c9e 0xaf261af261,
    row 0xa1b3ca193c 0x5e4c35e4c3,
    row 0x4367a4327a 0xbc985bc985,
    row 0x86cf4864f4 0x7930b7930b,
    row 0xd9ea0c9ea 0xf2615f2615,
    row 0x1b3d4193d4 0xe4c2be4c2b,
    row 0x367a8327a8 0xc9857c9857,
    row 0x6cf5064f50 0x930af930af,
    row 0xd9ea0c9ea0 0x2615f2615f,
    row 0xb3d4293d42 0x4c2bd4c2bd,
    row 0x67a8627a86 0x9857998579,
    row 0xcf50c4f50c 0x30af330af3,
    row 0xffffe 0xffffe00001,
    row 0x615e59ea18 0x9ea18615e7,
    row 0xc2bc93d432 0x3d432c2bcd,
    row 0x857937a864 0x7a8648579b,
    row 0xaf27f50c8 0xf50c80af37,
    row 0x15e4dea192 0xea19215e6d,
    row 0x2bc99d4326 0xd43262bcd9,
    row 0x57931a864e 0xa864e579b1,
    row 0xaf26150c9e 0x50c9eaf361,
    row 0x5e4c3a193c 0xa193c5e6c3,
    row 0xbc9854327a 0x4327abcd85,
    row 0x7930b864f4 0x864f479b0b,
    row 0xf26150c9ea 0xc9eaf3615,
    row 0xe4c2b193d4 0x193d4e6c2b,
    row 0xc9857327a8 0x327a8cd857,
    row 0x930af64f50 0x64f509b0af,
    row 0x2615fc9ea0 0xc9ea03615f,
    row 0x4c2bd93d42 0x93d426c2bd,
    row 0x9857927a86 0x27a86d8579,
    row 0x30af34f50c 0x4f50cb0af3] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_39 : ∃ W, IsWeighingMatrix (n := 44) 39 W :=
  of_rows 44 39 (rotating_rows 11 #[
    (0x8bdaf8cbb94, 0x74250530441, 1),
    (0x4157a1ca260, 0xbea85e20997, 2),
    (0x74ce510b941, 0x33106f46be, 4),
    (0x728066faba1, 0x882e990545e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_39 : ∃ W, IsWeighingMatrix (n := 48) 39 W :=
  of_rows 48 39 (rotating_rows 12 #[
    (0x181a7545f9f9, 0x80858a9a0604, 1),
    (0x28d40c9f99a0, 0xd7288060445f, 2),
    (0x7d19f988058a, 0x82c60440ca75, 4),
    (0x9f982cd72808, 0x6047d128d181, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_39 : ∃ W, IsWeighingMatrix (n := 52) 39 W :=
  of_rows 52 39 (rotating_rows 13 #[
    (0xec25a4033b74e, 0x2c80a28c4830, 1),
    (0xa0486ee9d462, 0x84b268106019d, 2),
    (0x5cc5d39340028, 0xa3120c2437690, 4),
    (0xba7518a12c059, 0x4182e60281d84, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_39 : ∃ W, IsWeighingMatrix (n := 56) 39 W :=
  of_rows 56 39 (rotating_rows 14 #[
    (0x48d0063daba1ce, 0x22014002505e21, 1),
    (0x145898738941, 0x630002278876ae, 2),
    (0xbab61ce0089400, 0x4149e211624063, 4),
    (0x87390526300880, 0x7886ead0015234, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_39 : ∃ W, IsWeighingMatrix (n := 60) 39 W :=
  of_rows 60 39 (rotating_rows 15 #[
    (0xf2dc88f023b0212, 0xd235204140a000, 1),
    (0xc095769c1090281, 0x1e2289610000476, 2),
    (0x3710084912c5481, 0x40a08002ed3a23c, 4),
    (0x42481407888691, 0x40006e23025796e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_39 : ∃ W, IsWeighingMatrix (n := 64) 39 W :=
  of_rows 64 39 #[
    row 0x118011801180000 0xaec7aec7aec70000,
    row 0x881088108810000 0x576e576e576e0000,
    row 0x442044204420000 0xab3dab3dab3d0000,
    row 0x224022402240000 0x5d9b5d9b5d9b0000,
    row 0xb08cb08cb08c0000 0x4a714a714a710000,
    row 0xd016d016d0160000 0x25e825e825e80000,
    row 0xe023e023e0230000 0x1ad41ad41ad40000,
    row 0x7049704970490000 0x85b285b285b20000,
    row 0x48ae48ae48ae0000 0x9701970197010000,
    row 0x2157215721570000 0xce08ce08ce080000,
    row 0x12ab12ab12ab0000 0x6d046d046d040000,
    row 0x845d845d845d0000 0x3b023b023b020000,
    row 0x894a894a894a0000 0x74b074b074b00000,
    row 0x1c251c251c250000 0xe2d0e2d0e2d00000,
    row 0x261a261a261a0000 0xd1e0d1e0d1e00000,
    row 0x4385438543850000 0xb870b870b8700000,
    row 0xaec701180000aec7 0x118aec700000118,
    row 0x576e08810000576e 0x881576e00000881,
    row 0xab3d04420000ab3d 0x442ab3d00000442,
    row 0x5d9b022400005d9b 0x2245d9b00000224,
    row 0x4a71b08c00004a71 0xb08c4a710000b08c,
    row 0x25e8d016000025e8 0xd01625e80000d016,
    row 0x1ad4e02300001ad4 0xe0231ad40000e023,
    row 0x85b27049000085b2 0x704985b200007049,
    row 0x970148ae00009701 0x48ae9701000048ae,
    row 0xce0821570000ce08 0x2157ce0800002157,
    row 0x6d0412ab00006d04 0x12ab6d04000012ab,
    row 0x3b02845d00003b02 0x845d3b020000845d,
    row 0x74b0894a000074b0 0x894a74b00000894a,
    row 0xe2d01c250000e2d0 0x1c25e2d000001c25,
    row 0xd1e0261a0000d1e0 0x261ad1e00000261a,
    row 0xb87043850000b870 0x4385b87000004385,
    row 0x1180000aec7aec7 0xaec7000001180118,
    row 0x8810000576e576e 0x576e000008810881,
    row 0x4420000ab3dab3d 0xab3d000004420442,
    row 0x22400005d9b5d9b 0x5d9b000002240224,
    row 0xb08c00004a714a71 0x4a710000b08cb08c,
    row 0xd016000025e825e8 0x25e80000d016d016,
    row 0xe02300001ad41ad4 0x1ad40000e023e023,
    row 0x7049000085b285b2 0x85b2000070497049,
    row 0x48ae000097019701 0x9701000048ae48ae,
    row 0x21570000ce08ce08 0xce08000021572157,
    row 0x12ab00006d046d04 0x6d04000012ab12ab,
    row 0x845d00003b023b02 0x3b020000845d845d,
    row 0x894a000074b074b0 0x74b00000894a894a,
    row 0x1c250000e2d0e2d0 0xe2d000001c251c25,
    row 0x261a0000d1e0d1e0 0xd1e00000261a261a,
    row 0x43850000b870b870 0xb870000043854385,
    row 0xaec70118aec7 0x118aec70118,
    row 0x576e0881576e 0x881576e0881,
    row 0xab3d0442ab3d 0x442ab3d0442,
    row 0x5d9b02245d9b 0x2245d9b0224,
    row 0x4a71b08c4a71 0xb08c4a71b08c,
    row 0x25e8d01625e8 0xd01625e8d016,
    row 0x1ad4e0231ad4 0xe0231ad4e023,
    row 0x85b2704985b2 0x704985b27049,
    row 0x970148ae9701 0x48ae970148ae,
    row 0xce082157ce08 0x2157ce082157,
    row 0x6d0412ab6d04 0x12ab6d0412ab,
    row 0x3b02845d3b02 0x845d3b02845d,
    row 0x74b0894a74b0 0x894a74b0894a,
    row 0xe2d01c25e2d0 0x1c25e2d01c25,
    row 0xd1e0261ad1e0 0x261ad1e0261a,
    row 0xb8704385b870 0x4385b8704385] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_39 : ∃ W, IsWeighingMatrix (n := 68) 39 W :=
  of_rows 68 39 (rotating_rows 17 #[
    (0xb8e12ce4840d10056, 0x7005113280041001, 1),
    (0x991150e3a00ad4002, 0x24e6801c020022068, 2),
    (0xb024015800e1444c, 0xa00104006871cb392, 4),
    (0x802b50008939a0e00, 0x80085812644571c2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_39 : ∃ W, IsWeighingMatrix (n := 72) 39 W :=
  of_rows 72 39 (rotating_rows 18 #[
    (0x1b14eac45b8188030, 0x424a01419001600040, 1),
    (0x4c14146c0200c00058, 0x11ab82921001016e06, 2),
    (0x303b480300a4841419, 0xd000004051b00eac4, 4),
    (0x200c0340011ab90928, 0x100c0ed4c14006c5, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_39 : ∃ W, IsWeighingMatrix (n := 76) 39 W :=
  of_rows 76 39 (rotating_rows 19 #[
    (0x44008494711f8d4028c, 0x792000a022a8010, 1),
    (0x8009220046014614045, 0x1c524c0001400823f1a, 2),
    (0x2c7e300a31800064800, 0x51014a004040089251c, 4),
    (0x80518a2028714900003, 0x5002058fc60024a2004, 8)]) (by decide) (by decide +kernel)

theorem weight39 (m : ℕ) (hw : 39 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 39 W := by
  apply of_interval 10 39 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W40_39
  · exact W44_39
  · exact W48_39
  · exact W52_39
  · exact W56_39
  · exact W60_39
  · exact W64_39
  · exact W68_39
  · exact W72_39
  · exact W76_39

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W40_40 : ∃ W, IsWeighingMatrix (n := 40) 40 W :=
  of_rows 40 40 #[
    row 0xffffffffff 0x0,
    row 0x615e6615e6 0x9ea199ea19,
    row 0xc2bccc2bcc 0x3d4333d433,
    row 0x8579a8579a 0x7a8657a865,
    row 0xaf360af36 0xf50c9f50c9,
    row 0x15e6c15e6c 0xea193ea193,
    row 0x2bcd82bcd8 0xd4327d4327,
    row 0x579b0579b0 0xa864fa864f,
    row 0xaf360af360 0x50c9f50c9f,
    row 0x5e6c25e6c2 0xa193da193d,
    row 0xbcd84bcd84 0x4327b4327b,
    row 0x79b0a79b0a 0x864f5864f5,
    row 0xf3614f3614 0xc9eb0c9eb,
    row 0xe6c2ae6c2a 0x193d5193d5,
    row 0xcd856cd856 0x327a9327a9,
    row 0x9b0ae9b0ae 0x64f5164f51,
    row 0x3615e3615e 0xc9ea1c9ea1,
    row 0x6c2bc6c2bc 0x93d4393d43,
    row 0xd8578d8578 0x27a8727a87,
    row 0xb0af2b0af2 0x4f50d4f50d,
    row 0xfffff 0xfffff00000,
    row 0x9ea19615e6 0x615e69ea19,
    row 0x3d433c2bcc 0xc2bcc3d433,
    row 0x7a8658579a 0x8579a7a865,
    row 0xf50c90af36 0xaf36f50c9,
    row 0xea19315e6c 0x15e6cea193,
    row 0xd43272bcd8 0x2bcd8d4327,
    row 0xa864f579b0 0x579b0a864f,
    row 0x50c9faf360 0xaf36050c9f,
    row 0xa193d5e6c2 0x5e6c2a193d,
    row 0x4327bbcd84 0xbcd844327b,
    row 0x864f579b0a 0x79b0a864f5,
    row 0xc9ebf3614 0xf36140c9eb,
    row 0x193d5e6c2a 0xe6c2a193d5,
    row 0x327a9cd856 0xcd856327a9,
    row 0x64f519b0ae 0x9b0ae64f51,
    row 0xc9ea13615e 0x3615ec9ea1,
    row 0x93d436c2bc 0x6c2bc93d43,
    row 0x27a87d8578 0xd857827a87,
    row 0x4f50db0af2 0xb0af24f50d] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_40 : ∃ W, IsWeighingMatrix (n := 44) 40 W :=
  of_rows 44 40 (rotating_rows 11 #[
    (0x70bf54d3d0d, 0x8f00a324272, 1),
    (0xa0a1e86e48, 0xd5f1e1391a7, 2),
    (0x72d4363c028, 0x8929c943fd5, 4),
    (0xa1b12757c78, 0x4e4e5828385, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_40 : ∃ W, IsWeighingMatrix (n := 48) 40 W :=
  of_rows 48 40 #[
    row 0x20c20c20c20c 0xde1de1de1de1,
    row 0x821821821821 0x7d27d27d27d2,
    row 0x412412412412 0xbccbccbccbcc,
    row 0xea4ea4ea4ea4 0x149149149149,
    row 0xe4ae4ae4ae4a 0x194194194194,
    row 0xf11f11f11f11 0xe20e20e20e2,
    row 0x52f52f52f52f 0x850850850850,
    row 0x277277277277 0x488488488488,
    row 0x89f89f89f89f 0x320320320320,
    row 0x906906906906 0x2b92b92b92b9,
    row 0x283283283283 0x47c47c47c47c,
    row 0x445445445445 0x93a93a93a93a,
    row 0xde120cde120c 0x20cde120cde1,
    row 0x7d28217d2821 0x8217d28217d2,
    row 0xbcc412bcc412 0x412bcc412bcc,
    row 0x149ea4149ea4 0xea4149ea4149,
    row 0x194e4a194e4a 0xe4a194e4a194,
    row 0xe2f110e2f11 0xf110e2f110e2,
    row 0x85052f85052f 0x52f85052f850,
    row 0x488277488277 0x277488277488,
    row 0x32089f32089f 0x89f32089f320,
    row 0x2b99062b9906 0x9062b99062b9,
    row 0x47c28347c283 0x28347c28347c,
    row 0x93a44593a445 0x44593a44593a,
    row 0xde1de120c20c 0x20c20cde1de1,
    row 0x7d27d2821821 0x8218217d27d2,
    row 0xbccbcc412412 0x412412bccbcc,
    row 0x149149ea4ea4 0xea4ea4149149,
    row 0x194194e4ae4a 0xe4ae4a194194,
    row 0xe20e2f11f11 0xf11f110e20e2,
    row 0x85085052f52f 0x52f52f850850,
    row 0x488488277277 0x277277488488,
    row 0x32032089f89f 0x89f89f320320,
    row 0x2b92b9906906 0x9069062b92b9,
    row 0x47c47c283283 0x28328347c47c,
    row 0x93a93a445445 0x44544593a93a,
    row 0x20cde1de120c 0xde120c20cde1,
    row 0x8217d27d2821 0x7d28218217d2,
    row 0x412bccbcc412 0xbcc412412bcc,
    row 0xea4149149ea4 0x149ea4ea4149,
    row 0xe4a194194e4a 0x194e4ae4a194,
    row 0xf110e20e2f11 0xe2f11f110e2,
    row 0x52f85085052f 0x85052f52f850,
    row 0x277488488277 0x488277277488,
    row 0x89f32032089f 0x32089f89f320,
    row 0x9062b92b9906 0x2b99069062b9,
    row 0x28347c47c283 0x47c28328347c,
    row 0x44593a93a445 0x93a44544593a] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_40 : ∃ W, IsWeighingMatrix (n := 52) 40 W :=
  of_rows 52 40 (rotating_rows 13 #[
    (0x66e0bea2993a6, 0x891b414100818, 1),
    (0x5058ece74c080, 0x2fa712103114c, 2),
    (0x9944e9b890d05, 0x820607662fa, 4),
    (0x9d30040be9123, 0x40c4ca1416cdc, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_40 : ∃ W, IsWeighingMatrix (n := 56) 40 W :=
  of_rows 56 40 #[
    row 0xa22ad67a22ad67 0x48042184804218,
    row 0xd0156cfd0156cf 0x25001302500130,
    row 0x690ab1f690ab1f 0x12800e012800e0,
    row 0x34855be34855be 0x88420418842041,
    row 0x1b42afc1b42afc 0x44210034421003,
    row 0x8ca35798ca3579 0x22108062210806,
    row 0x4651af34651af3 0x900840c900840c,
    row 0x418b384418b384 0x2824c5a2824c5a,
    row 0x20c678220c6782 0x151182d151182d,
    row 0x1160f811160f81 0xa8b0560a8b056,
    row 0x8b1f4008b1f40 0x84460ab84460ab,
    row 0x45be20045be20 0x43201d543201d5,
    row 0x22fc90022fc90 0xa09036aa09036a,
    row 0x81179888117988 0x50486355048635,
    row 0xad9c481ad9c481 0x106310a106310a,
    row 0x573e240573e240 0x8c188508c1885,
    row 0xaa7d120aa7d120 0x582c420582c42,
    row 0xd4f8890d4f8890 0x3056210305621,
    row 0x6bf24086bf2408 0x800cb50800cb50,
    row 0xb5e5204b5e5204 0x40185a840185a8,
    row 0x5bcc9025bcc902 0x20322942032294,
    row 0xce20a24ce20a24 0x31590513159051,
    row 0x9e105129e10512 0x60ac86860ac868,
    row 0x3e082893e08289 0xc154434c154434,
    row 0x7c061447c06144 0x83a821a83a821a,
    row 0xf9010a2f9010a2 0x6d410d06d410d,
    row 0xf282811f282811 0xd680c60d680c6,
    row 0xe641448e641448 0x18b602318b6023,
    row 0x4804218a22ad67 0xa22ad674804218,
    row 0x2500130d0156cf 0xd0156cf2500130,
    row 0x12800e0690ab1f 0x690ab1f12800e0,
    row 0x884204134855be 0x34855be8842041,
    row 0x44210031b42afc 0x1b42afc4421003,
    row 0x22108068ca3579 0x8ca35792210806,
    row 0x900840c4651af3 0x4651af3900840c,
    row 0x2824c5a418b384 0x418b3842824c5a,
    row 0x151182d20c6782 0x20c6782151182d,
    row 0xa8b0561160f81 0x1160f810a8b056,
    row 0x84460ab08b1f40 0x8b1f4084460ab,
    row 0x43201d5045be20 0x45be2043201d5,
    row 0xa09036a022fc90 0x22fc90a09036a,
    row 0x50486358117988 0x81179885048635,
    row 0x106310aad9c481 0xad9c481106310a,
    row 0x8c1885573e240 0x573e24008c1885,
    row 0x582c42aa7d120 0xaa7d1200582c42,
    row 0x305621d4f8890 0xd4f88900305621,
    row 0x800cb506bf2408 0x6bf2408800cb50,
    row 0x40185a8b5e5204 0xb5e520440185a8,
    row 0x20322945bcc902 0x5bcc9022032294,
    row 0x3159051ce20a24 0xce20a243159051,
    row 0x60ac8689e10512 0x9e1051260ac868,
    row 0xc1544343e08289 0x3e08289c154434,
    row 0x83a821a7c06144 0x7c0614483a821a,
    row 0x6d410df9010a2 0xf9010a206d410d,
    row 0xd680c6f282811 0xf2828110d680c6,
    row 0x18b6023e641448 0xe64144818b6023] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_40 : ∃ W, IsWeighingMatrix (n := 60) 40 W :=
  of_rows 60 40 (rotating_rows 15 #[
    (0x95071cda92b9800, 0xad8e3204400480, 1),
    (0x98fc150c000880, 0xb67036a02405257, 2),
    (0xf52460006d438c8, 0x88120382a4736, 4),
    (0x30000112d9c056c, 0x901ea48263ca83, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_40 : ∃ W, IsWeighingMatrix (n := 64) 40 W :=
  of_rows 64 40 #[
    row 0x202020202020202 0xb1b1b1b1b1b1b1b1,
    row 0x101010101010101 0x7272727272727272,
    row 0xc8c8c8c8c8c8c8c8 0x2424242424242424,
    row 0xc4c4c4c4c4c4c4c4 0x1818181818181818,
    row 0x2b2b2b2b2b2b2b2b 0x1010101010101010,
    row 0x1717171717171717 0x2020202020202020,
    row 0x8282828282828282 0x4c4c4c4c4c4c4c4c,
    row 0x4141414141414141 0x8c8c8c8c8c8c8c8c,
    row 0xb102b102b102b102 0x2b102b102b102b1,
    row 0x7201720172017201 0x172017201720172,
    row 0x24c824c824c824c8 0xc824c824c824c824,
    row 0x18c418c418c418c4 0xc418c418c418c418,
    row 0x102b102b102b102b 0x2b102b102b102b10,
    row 0x2017201720172017 0x1720172017201720,
    row 0x4c824c824c824c82 0x824c824c824c824c,
    row 0x8c418c418c418c41 0x418c418c418c418c,
    row 0xb1b10202b1b10202 0x202b1b10202b1b1,
    row 0x7272010172720101 0x101727201017272,
    row 0x2424c8c82424c8c8 0xc8c82424c8c82424,
    row 0x1818c4c41818c4c4 0xc4c41818c4c41818,
    row 0x10102b2b10102b2b 0x2b2b10102b2b1010,
    row 0x2020171720201717 0x1717202017172020,
    row 0x4c4c82824c4c8282 0x82824c4c82824c4c,
    row 0x8c8c41418c8c4141 0x41418c8c41418c8c,
    row 0x2b1b10202b1b102 0xb10202b1b10202b1,
    row 0x172720101727201 0x7201017272010172,
    row 0xc82424c8c82424c8 0x24c8c82424c8c824,
    row 0xc41818c4c41818c4 0x18c4c41818c4c418,
    row 0x2b10102b2b10102b 0x102b2b10102b2b10,
    row 0x1720201717202017 0x2017172020171720,
    row 0x824c4c82824c4c82 0x4c82824c4c82824c,
    row 0x418c8c41418c8c41 0x8c41418c8c41418c,
    row 0xb1b1b1b102020202 0x2020202b1b1b1b1,
    row 0x7272727201010101 0x101010172727272,
    row 0x24242424c8c8c8c8 0xc8c8c8c824242424,
    row 0x18181818c4c4c4c4 0xc4c4c4c418181818,
    row 0x101010102b2b2b2b 0x2b2b2b2b10101010,
    row 0x2020202017171717 0x1717171720202020,
    row 0x4c4c4c4c82828282 0x828282824c4c4c4c,
    row 0x8c8c8c8c41414141 0x414141418c8c8c8c,
    row 0x2b102b1b102b102 0xb102b10202b102b1,
    row 0x172017272017201 0x7201720101720172,
    row 0xc824c82424c824c8 0x24c824c8c824c824,
    row 0xc418c41818c418c4 0x18c418c4c418c418,
    row 0x2b102b10102b102b 0x102b102b2b102b10,
    row 0x1720172020172017 0x2017201717201720,
    row 0x824c824c4c824c82 0x4c824c82824c824c,
    row 0x418c418c8c418c41 0x8c418c41418c418c,
    row 0x202b1b1b1b10202 0xb1b102020202b1b1,
    row 0x101727272720101 0x7272010101017272,
    row 0xc8c824242424c8c8 0x2424c8c8c8c82424,
    row 0xc4c418181818c4c4 0x1818c4c4c4c41818,
    row 0x2b2b101010102b2b 0x10102b2b2b2b1010,
    row 0x1717202020201717 0x2020171717172020,
    row 0x82824c4c4c4c8282 0x4c4c828282824c4c,
    row 0x41418c8c8c8c4141 0x8c8c414141418c8c,
    row 0xb10202b102b1b102 0x2b1b102b10202b1,
    row 0x7201017201727201 0x172720172010172,
    row 0x24c8c824c82424c8 0xc82424c824c8c824,
    row 0x18c4c418c41818c4 0xc41818c418c4c418,
    row 0x102b2b102b10102b 0x2b10102b102b2b10,
    row 0x2017172017202017 0x1720201720171720,
    row 0x4c82824c824c4c82 0x824c4c824c82824c,
    row 0x8c41418c418c8c41 0x418c8c418c41418c] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_40 : ∃ W, IsWeighingMatrix (n := 68) 40 W :=
  of_rows 68 40 (rotating_rows 17 #[
    (0x3006abd83c0048c7, 0x400095024c0512230, 1),
    (0x481500180918e6028, 0xb7aaa000644601e00, 2),
    (0x3c1231d00025409, 0xa03488c000c1aaf6, 4),
    (0x24638501adeaa8001, 0x9118001e120540600, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_40 : ∃ W, IsWeighingMatrix (n := 72) 40 W :=
  of_rows 72 40 #[
    row 0x4844eea084844eea08 0x301801401301801401,
    row 0x246277410246277410 0x180c00a02180c00a02,
    row 0x12711ba2012711ba20 0xc06204040c0620404,
    row 0x938adc400938adc40 0x60310208060310208,
    row 0x49c56e80049c56e80 0x301a80100301a8010,
    row 0x824e2b700824e2b700 0x180d40200180d4020,
    row 0x412735a01412735a01 0x80c04a04080c04a040,
    row 0x2093bac022093bac02 0xc06005080c06005080,
    row 0x9009dd6049009dd604 0x603002900603002900,
    row 0x3024100a03024100a 0xe40180375e40180375,
    row 0x1c10200501c102005 0x7200c05ba7200c05ba,
    row 0x80a08410280a084102 0x3940408dd3940408dd,
    row 0xc01048081c01048081 0x1ce00116e1ce00116e,
    row 0x604810140604810140 0x8e30020b78e30020b7,
    row 0x3024200a03024200a0 0x47180415b47180415b,
    row 0x181200250181200250 0x238c081ad238c081ad,
    row 0xc09004280c0900428 0x9186101d69186101d6,
    row 0x60480814060480814 0xc883200ebc883200eb,
    row 0xd70200c60d70200c60 0x280041313280041313,
    row 0x6b84006306b8400630 0x1400a09891400a0989,
    row 0xb58820218b58820218 0xa01105c40a01105c4,
    row 0xda903000cda903000c 0x502082e20502082e2,
    row 0xed2018006ed2018006 0x28424071028424071,
    row 0x76c00c00376c00c003 0x810812138810812138,
    row 0xbb0046101bb0046101 0x40900909c40900909c,
    row 0x5d80831805d8083180 0xa0200484ea0200484e,
    row 0xae81018c0ae81018c0 0x504002427504002427,
    row 0x41439060041439060 0xeb80c9000eb80c90,
    row 0x80a1c830080a1c830 0x135c06480135c0648,
    row 0x10050e41810050e418 0x25ae0224025ae0224,
    row 0x20028720c20028720c 0x46d70012046d70012,
    row 0x400163806400163806 0x87698009087698009,
    row 0x804091c03804091c03 0x103b4c104103b4c104,
    row 0xa048f0100a048f01 0x205d86082205d86082,
    row 0x15024780015024780 0x402ec3041402ec3041,
    row 0x228322c00228322c0 0x805741920805741920,
    row 0x3018014014844eea08 0x4844eea08301801401,
    row 0x180c00a02246277410 0x246277410180c00a02,
    row 0xc062040412711ba20 0x12711ba200c0620404,
    row 0x603102080938adc40 0x938adc40060310208,
    row 0x301a8010049c56e80 0x49c56e800301a8010,
    row 0x180d4020824e2b700 0x824e2b7000180d4020,
    row 0x80c04a040412735a01 0x412735a0180c04a040,
    row 0xc060050802093bac02 0x2093bac02c06005080,
    row 0x6030029009009dd604 0x9009dd604603002900,
    row 0xe4018037503024100a 0x3024100ae40180375,
    row 0x7200c05ba01c102005 0x1c1020057200c05ba,
    row 0x3940408dd80a084102 0x80a0841023940408dd,
    row 0x1ce00116ec01048081 0xc010480811ce00116e,
    row 0x8e30020b7604810140 0x6048101408e30020b7,
    row 0x47180415b3024200a0 0x3024200a047180415b,
    row 0x238c081ad181200250 0x181200250238c081ad,
    row 0x9186101d60c0900428 0xc09004289186101d6,
    row 0xc883200eb060480814 0x60480814c883200eb,
    row 0x280041313d70200c60 0xd70200c60280041313,
    row 0x1400a09896b8400630 0x6b84006301400a0989,
    row 0xa01105c4b58820218 0xb588202180a01105c4,
    row 0x502082e2da903000c 0xda903000c0502082e2,
    row 0x28424071ed2018006 0xed2018006028424071,
    row 0x81081213876c00c003 0x76c00c003810812138,
    row 0x40900909cbb0046101 0xbb004610140900909c,
    row 0xa0200484e5d8083180 0x5d8083180a0200484e,
    row 0x504002427ae81018c0 0xae81018c0504002427,
    row 0xeb80c90041439060 0x4143906000eb80c90,
    row 0x135c0648080a1c830 0x80a1c8300135c0648,
    row 0x25ae022410050e418 0x10050e418025ae0224,
    row 0x46d7001220028720c 0x20028720c046d70012,
    row 0x87698009400163806 0x400163806087698009,
    row 0x103b4c104804091c03 0x804091c03103b4c104,
    row 0x205d8608200a048f01 0xa048f01205d86082,
    row 0x402ec3041015024780 0x15024780402ec3041,
    row 0x8057419200228322c0 0x228322c0805741920] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_40 : ∃ W, IsWeighingMatrix (n := 76) 40 W :=
  of_rows 76 40 (rotating_rows 19 #[
    (0x20c0605a2e8c7044aa8, 0x1005841000849a003, 1),
    (0x10434c060a255400109, 0x68b4001000d001d18e0, 2),
    (0x838c512aa0020016104, 0x484006800d80c10168b, 4),
    (0x8955090801a2d000080, 0x3400707188410d10603, 8)]) (by decide) (by decide +kernel)

theorem weight40 (m : ℕ) (hw : 40 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 40 W := by
  apply of_interval 10 40 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W40_40
  · exact W44_40
  · exact W48_40
  · exact W52_40
  · exact W56_40
  · exact W60_40
  · exact W64_40
  · exact W68_40
  · exact W72_40
  · exact W76_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_41 : ∃ W, IsWeighingMatrix (n := 44) 41 W :=
  of_rows 44 41 (rotating_rows 11 #[
    (0x89beb78d17a, 0x72410872e05, 1),
    (0x211b20bd0e5, 0xdae49f02f1a, 2),
    (0xac65e893842, 0x539817647ad, 4),
    (0x2f4a736bb92, 0xc0b58c8444d, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_41 : ∃ W, IsWeighingMatrix (n := 48) 41 W :=
  of_rows 48 41 (rotating_rows 12 #[
    (0xbacf63182cbd, 0x44309c045342, 1),
    (0x1c89aecbd045, 0xe37611342182, 2),
    (0x20ccbd61109c, 0x5103429aef63, 4),
    (0xcbd510e37443, 0x34220c1c8bac, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_41 : ∃ W, IsWeighingMatrix (n := 52) 41 W :=
  of_rows 52 41 (rotating_rows 13 #[
    (0x98a5df05b8ac2, 0x652207840139, 1),
    (0x408ca31585c20, 0x9f714c02722dc, 2),
    (0x1da2b08a60881, 0x82184e651977c, 4),
    (0x561410e7dc0ca, 0x9c8ed1023314, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_41 : ∃ W, IsWeighingMatrix (n := 56) 41 W :=
  of_rows 56 41 (rotating_rows 14 #[
    (0xa5ba0610e831bb, 0x4a409905104e04, 1),
    (0x4caed2c6ed441, 0xc30012938103a0, 2),
    (0x2e31bb04a4990, 0x4114e04bb4a061, 4),
    (0xc6ed045c301290, 0x38100b804ca96e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_41 : ∃ W, IsWeighingMatrix (n := 60) 41 W :=
  of_rows 60 41 (rotating_rows 15 #[
    (0xf8acd419793100c, 0x753008202c4810, 1),
    (0x82016a3c8064058, 0x305695c24082f26, 2),
    (0x327a40312b84020, 0x8d012042d47b506, 4),
    (0x20191a00c1583a9, 0x902064f60807c56, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_41 : ∃ W, IsWeighingMatrix (n := 64) 41 W :=
  of_rows 64 41 (rotating_rows 16 #[
    (0xc5a1d9904c219ae0, 0x2a0024280100211f, 1),
    (0xa12c2d19ae00100, 0x84cd002a211f4c21, 2),
    (0x42199ae0002a2428, 0x40211fc2d1d990, 4),
    (0x9ae0004084cd2a00, 0x211f42190a12c5a1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_41 : ∃ W, IsWeighingMatrix (n := 68) 41 W :=
  of_rows 68 41 (rotating_rows 17 #[
    (0x7c9788a8789100034, 0x83484442034058400, 1),
    (0x88443d27c00681a02, 0x42a2425830801c488, 2),
    (0x8891800d212c11108, 0x202c61001e93e22a1, 4),
    (0x1a101610a890690, 0xc2004448e2110f92f, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_41 : ∃ W, IsWeighingMatrix (n := 72) 41 W :=
  of_rows 72 41 (rotating_rows 18 #[
    (0xdc56fa40461809108, 0x720a001081120500b0, 1),
    (0x840151d8244204481, 0x812f82827402c11860, 2),
    (0x30c491080a09c0108, 0x4091100b054762fa40, 4),
    (0x244210244812f9c828, 0x402c00c31084003715, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_41 : ∃ W, IsWeighingMatrix (n := 76) 41 W :=
  of_rows 76 41 (rotating_rows 19 #[
    (0x9d8a81001242906833d, 0x6061020800a00007442, 1),
    (0x2092a373419e94000, 0x1001010c0c3a2148520, 2),
    (0x82509a0cf4218188200, 0x141d10a546e04004, 4),
    (0xd067a00028400430308, 0xe88504a1000824ec54, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_41 : ∃ W, IsWeighingMatrix (n := 80) 41 W :=
  of_rows 80 41 (rotating_rows 20 #[
    (0x840081cbfb1040900e09, 0x42000e340428a0042020, 1),
    (0x901638801000e0928a00, 0x6fe9c000214202010409, 2),
    (0x4810400e0900021e3404, 0x28a42020880101cbfb, 4),
    (0xe090028a6fe9c42000, 0x42020481049016384008, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_41 : ∃ W, IsWeighingMatrix (n := 84) 41 W :=
  of_rows 84 41 (rotating_rows 21 #[
    (0x2488604405ec05b580024, 0x800790001010880a20181, 1),
    (0x10000c224b0004884405, 0x7404453c00040303602da, 2),
    (0xada036000929e00000040, 0x501108806046112411017, 4),
    (0xc0012280885d0111000f2, 0x100c0d6d018040004910c, 8)]) (by decide) (by decide +kernel)

theorem weight41 (m : ℕ) (hw : 41 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 41 W := by
  apply of_interval 11 41 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W44_41
  · exact W48_41
  · exact W52_41
  · exact W56_41
  · exact W60_41
  · exact W64_41
  · exact W68_41
  · exact W72_41
  · exact W76_41
  · exact W80_41
  · exact W84_41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_42 : ∃ W, IsWeighingMatrix (n := 44) 42 W :=
  of_rows 44 42 (rotating_rows 11 #[
    (0xb62ec3dd27d, 0x49d11c22c82, 1),
    (0xf118d93e845, 0x6e726417ba, 2),
    (0xaee9f4e4c47, 0x51120b1b3b0, 4),
    (0x4faa201ba4e, 0x9055dfc45b1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_42 : ∃ W, IsWeighingMatrix (n := 48) 42 W :=
  of_rows 48 42 #[
    row 0xc11640c1164 0xf3ea0bf3ea0b,
    row 0x860889860889 0x79f51679f516,
    row 0xc10452c10452 0x3ef2ac3ef2ac,
    row 0x608a24608a24 0x9f71599f7159,
    row 0x304509304509 0xcfb8b2cfb8b2,
    row 0x182292182292 0xe7d465e7d465,
    row 0xbd8928bd8928 0x4272c54272c5,
    row 0xdcc254dcc254 0x2335a22335a2,
    row 0xec648aec648a 0x139b11139b11,
    row 0xf43905f43905 0xbc6680bc668,
    row 0xfa1262fa1262 0x5ec9405ec94,
    row 0x7f04917f0491 0x80f94a80f94a,
    row 0x5249fe5249fe 0x88b60188b601,
    row 0x289cdf289cdf 0x456320456320,
    row 0x152e6f152e6f 0xa2c190a2c190,
    row 0x8a4f378a4f37 0x5190c85190c8,
    row 0x4497bb4497bb 0x2b28442b2844,
    row 0xa123fda123fd 0x165c02165c02,
    row 0x92243c92243c 0x2d4bc32d4bc3,
    row 0x25121e25121e 0x58ade158ade1,
    row 0x4a810f4a810f 0xb05ef0b05ef0,
    row 0x9140a79140a7 0x662f58662f58,
    row 0x24a07324a073 0xc91f8cc91f8c,
    row 0x485839485839 0x9687c69687c6,
    row 0xf3ea0b0c1164 0xc1164f3ea0b,
    row 0x79f516860889 0x86088979f516,
    row 0x3ef2acc10452 0xc104523ef2ac,
    row 0x9f7159608a24 0x608a249f7159,
    row 0xcfb8b2304509 0x304509cfb8b2,
    row 0xe7d465182292 0x182292e7d465,
    row 0x4272c5bd8928 0xbd89284272c5,
    row 0x2335a2dcc254 0xdcc2542335a2,
    row 0x139b11ec648a 0xec648a139b11,
    row 0xbc668f43905 0xf439050bc668,
    row 0x5ec94fa1262 0xfa126205ec94,
    row 0x80f94a7f0491 0x7f049180f94a,
    row 0x88b6015249fe 0x5249fe88b601,
    row 0x456320289cdf 0x289cdf456320,
    row 0xa2c190152e6f 0x152e6fa2c190,
    row 0x5190c88a4f37 0x8a4f375190c8,
    row 0x2b28444497bb 0x4497bb2b2844,
    row 0x165c02a123fd 0xa123fd165c02,
    row 0x2d4bc392243c 0x92243c2d4bc3,
    row 0x58ade125121e 0x25121e58ade1,
    row 0xb05ef04a810f 0x4a810fb05ef0,
    row 0x662f589140a7 0x9140a7662f58,
    row 0xc91f8c24a073 0x24a073c91f8c,
    row 0x9687c6485839 0x4858399687c6] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_42 : ∃ W, IsWeighingMatrix (n := 52) 42 W :=
  of_rows 52 42 (rotating_rows 13 #[
    (0xb0f1234d469df, 0x4c0c8800b9620, 1),
    (0x8225e193be05c, 0x5892066c406a3, 2),
    (0x62b277d033220, 0x1d05882f0c48d, 4),
    (0x4ef8e81624981, 0xb10315a08961e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_42 : ∃ W, IsWeighingMatrix (n := 56) 42 W :=
  of_rows 56 42 #[
    row 0x64be32e64be32e 0x11404411140441,
    row 0x335d1dc335d1dc 0x8a020308a0203,
    row 0x99ae8b999ae8b9 0x4501060450106,
    row 0x4dd74724dd7472 0x22808c022808c,
    row 0x27e9a6527e9a65 0x80160188016018,
    row 0x92f4d4b92f4d4b 0x41090304109030,
    row 0xc978697c978697 0x20848602084860,
    row 0x844d708844d708 0x7a120c67a120c6,
    row 0x4326e044326e04 0xbc081a3bc081a3,
    row 0xa191c82a191c82 0x5e043515e04351,
    row 0x50cb90150cb901 0xaf00668af00668,
    row 0x28672c028672c0 0xd680c34d680c34,
    row 0x15325a015325a0 0xea4181aea4181a,
    row 0xa98b900a98b90 0xf42300df42300d,
    row 0xb0b8250b0b8250 0x9049af09049af,
    row 0x59701285970128 0x40e4d7040e4d7,
    row 0x2ce40942ce4094 0x21b26b021b26b,
    row 0x17ca00a17ca00a 0x80319758031975,
    row 0x8b950058b95005 0x4060cfa4060cfa,
    row 0xc52c842c52c842 0x20c263d20c263d,
    row 0x625c421625c421 0x118135e118135e,
    row 0x5c11e885c11e88 0x83621328362132,
    row 0xb80af04b80af04 0x6b109906b1099,
    row 0x72057827205782 0xc5a84c0c5a84c,
    row 0xe502b81e502b81 0x182d426182d426,
    row 0xca835c0ca835c0 0x3114a133114a13,
    row 0x9643aa09643aa0 0x61885496188549,
    row 0x2e23d102e23d10 0xc0c42e4c0c42e4,
    row 0x114044164be32e 0x64be32e1140441,
    row 0x8a0203335d1dc 0x335d1dc08a0203,
    row 0x45010699ae8b9 0x99ae8b90450106,
    row 0x22808c4dd7472 0x4dd7472022808c,
    row 0x801601827e9a65 0x27e9a658016018,
    row 0x410903092f4d4b 0x92f4d4b4109030,
    row 0x2084860c978697 0xc9786972084860,
    row 0x7a120c6844d708 0x844d7087a120c6,
    row 0xbc081a34326e04 0x4326e04bc081a3,
    row 0x5e04351a191c82 0xa191c825e04351,
    row 0xaf0066850cb901 0x50cb901af00668,
    row 0xd680c3428672c0 0x28672c0d680c34,
    row 0xea4181a15325a0 0x15325a0ea4181a,
    row 0xf42300d0a98b90 0xa98b90f42300d,
    row 0x9049afb0b8250 0xb0b825009049af,
    row 0x40e4d75970128 0x5970128040e4d7,
    row 0x21b26b2ce4094 0x2ce4094021b26b,
    row 0x803197517ca00a 0x17ca00a8031975,
    row 0x4060cfa8b95005 0x8b950054060cfa,
    row 0x20c263dc52c842 0xc52c84220c263d,
    row 0x118135e625c421 0x625c421118135e,
    row 0x83621325c11e88 0x5c11e888362132,
    row 0x6b1099b80af04 0xb80af0406b1099,
    row 0xc5a84c7205782 0x72057820c5a84c,
    row 0x182d426e502b81 0xe502b81182d426,
    row 0x3114a13ca835c0 0xca835c03114a13,
    row 0x61885499643aa0 0x9643aa06188549,
    row 0xc0c42e42e23d10 0x2e23d10c0c42e4] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_42 : ∃ W, IsWeighingMatrix (n := 60) 42 W :=
  of_rows 60 42 (rotating_rows 15 #[
    (0xc3e30c7889bb6, 0x80414808752449, 1),
    (0x2508600ddb10ea, 0xe18e40212248f11, 2),
    (0x44786ed88040520, 0x2b8491250c078c3, 4),
    (0x376c570b8638402, 0x489288f00940061, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_42 : ∃ W, IsWeighingMatrix (n := 64) 42 W :=
  of_rows 64 42 #[
    row 0xfefefe00fefefe00 0x0,
    row 0x2c2c2c002c2c2c00 0xd1d1d100d1d1d100,
    row 0x5858580058585800 0xa3a3a300a3a3a300,
    row 0xb0b0b000b0b0b000 0x4747470047474700,
    row 0x6262620062626200 0x8d8d8d008d8d8d00,
    row 0xc4c4c400c4c4c400 0x1b1b1b001b1b1b00,
    row 0x8a8a8a008a8a8a00 0x3535350035353500,
    row 0x1616160016161600 0x6969690069696900,
    row 0xfe000000fe0000 0xfe0000fefe0000fe,
    row 0xd12c00d1d12c00d1 0x2cd1002c2cd1002c,
    row 0xa35800a3a35800a3 0x58a3005858a30058,
    row 0x47b0004747b00047 0xb04700b0b04700b0,
    row 0x8d62008d8d62008d 0x628d0062628d0062,
    row 0x1bc4001b1bc4001b 0xc41b00c4c41b00c4,
    row 0x358a0035358a0035 0x8a35008a8a35008a,
    row 0x6916006969160069 0x1669001616690016,
    row 0xfe000000fe000000 0xfefe0000fefe,
    row 0x2c00d1d12c00d1d1 0xd1002c2cd1002c2c,
    row 0x5800a3a35800a3a3 0xa3005858a3005858,
    row 0xb0004747b0004747 0x4700b0b04700b0b0,
    row 0x62008d8d62008d8d 0x8d0062628d006262,
    row 0xc4001b1bc4001b1b 0x1b00c4c41b00c4c4,
    row 0x8a0035358a003535 0x35008a8a35008a8a,
    row 0x1600696916006969 0x6900161669001616,
    row 0xfe000000fe00 0xfe00fe00fe00fe,
    row 0xd12cd100d12cd1 0x2cd12c002cd12c,
    row 0xa358a300a358a3 0x58a3580058a358,
    row 0x47b0470047b047 0xb047b000b047b0,
    row 0x8d628d008d628d 0x628d6200628d62,
    row 0x1bc41b001bc41b 0xc41bc400c41bc4,
    row 0x358a3500358a35 0x8a358a008a358a,
    row 0x69166900691669 0x16691600166916,
    row 0xfefefe00 0xfefefe0000000000,
    row 0xd1d1d1002c2c2c00 0x2c2c2c00d1d1d100,
    row 0xa3a3a30058585800 0x58585800a3a3a300,
    row 0x47474700b0b0b000 0xb0b0b00047474700,
    row 0x8d8d8d0062626200 0x626262008d8d8d00,
    row 0x1b1b1b00c4c4c400 0xc4c4c4001b1b1b00,
    row 0x353535008a8a8a00 0x8a8a8a0035353500,
    row 0x6969690016161600 0x1616160069696900,
    row 0xfe0000fe00fe0000 0xfe0000fe0000fe,
    row 0x2cd1002cd12c00d1 0xd12c00d12cd1002c,
    row 0x58a30058a35800a3 0xa35800a358a30058,
    row 0xb04700b047b00047 0x47b00047b04700b0,
    row 0x628d00628d62008d 0x8d62008d628d0062,
    row 0xc41b00c41bc4001b 0x1bc4001bc41b00c4,
    row 0x8a35008a358a0035 0x358a00358a35008a,
    row 0x1669001669160069 0x6916006916690016,
    row 0xfefefe000000 0xfe0000000000fefe,
    row 0xd1002c2c2c00d1d1 0x2c00d1d1d1002c2c,
    row 0xa30058585800a3a3 0x5800a3a3a3005858,
    row 0x4700b0b0b0004747 0xb00047474700b0b0,
    row 0x8d00626262008d8d 0x62008d8d8d006262,
    row 0x1b00c4c4c4001b1b 0xc4001b1b1b00c4c4,
    row 0x35008a8a8a003535 0x8a00353535008a8a,
    row 0x6900161616006969 0x1600696969001616,
    row 0xfe00fe0000fe00 0xfe0000fe00fe,
    row 0x2cd12c00d12cd1 0xd12cd1002cd12c,
    row 0x58a35800a358a3 0xa358a30058a358,
    row 0xb047b00047b047 0x47b04700b047b0,
    row 0x628d62008d628d 0x8d628d00628d62,
    row 0xc41bc4001bc41b 0x1bc41b00c41bc4,
    row 0x8a358a00358a35 0x358a35008a358a,
    row 0x16691600691669 0x69166900166916] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_42 : ∃ W, IsWeighingMatrix (n := 68) 42 W :=
  of_rows 68 42 (rotating_rows 17 #[
    (0x4205afb311c6053c0, 0x8504ca02092c08, 1),
    (0xa64134084a7810104, 0x19be8200258108e30, 2),
    (0x63894f0010014132, 0x90404b021a042becc, 4),
    (0x29e04820066fa0010, 0x9604031c69904840b, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_42 : ∃ W, IsWeighingMatrix (n := 72) 42 W :=
  of_rows 72 42 #[
    row 0x28e07470e28e07470e 0x800089011800089011,
    row 0x94703a21d94703a21d 0x400044822400044822,
    row 0x4a383d03a4a383d03a 0x204002444204002444,
    row 0x251c1e874251c1e874 0x102001288102001288,
    row 0x128e0f4e8128e0f4e8 0x81020910081020910,
    row 0x890707bd0890707bd0 0x40810421040810421,
    row 0x4483a3da14483a3da1 0x20408242020408242,
    row 0xa201d1f43a201d1f43 0x10224084010224084,
    row 0x5140e8e875140e8e87 0x8112108008112108,
    row 0x2022a1c482022a1c48 0xc0c0023a3c0c0023a3,
    row 0x101143a24101143a24 0xe020045d1e020045d1,
    row 0x84887412084887412 0x7010089e87010089e8,
    row 0x4244e80904244e809 0x3808110f43808110f4,
    row 0x2521d10402521d104 0x1c042207a1c042207a,
    row 0x1293a08201293a082 0xe020423d0e020423d,
    row 0x94b42410094b4241 0x7010851e07010851e,
    row 0x800a68720800a68720 0x3809088f03809088f,
    row 0x404510e90404510e90 0x818061147818061147,
    row 0xe2c3a0002e2c3a0002 0x90451581090451581,
    row 0xf10750001f10750001 0x48888bc0048888bc0,
    row 0x788e88100788e88100 0x8211244e08211244e0,
    row 0xbc1d04080bc1d04080 0x412212270412212270,
    row 0x5e3a020405e3a02040 0x20c42903820c429038,
    row 0x2f74010202f7401020 0x90085481c90085481c,
    row 0x17e84081017e840810 0x48108a40e48108a40e,
    row 0x8bd0c04088bd0c0408 0x242105207242105207,
    row 0xc5a1c0204c5a1c0204 0x124222903124222903,
    row 0x8704b03008704b0300 0x8f14805108f148051,
    row 0xe82780800e8278080 0x117884128117884128,
    row 0x1d411c0401d411c040 0x223c42094223c42094,
    row 0x3a208e0203a208e020 0x445e0104a445e0104a,
    row 0x741047010741047010 0x882f00825882f00825,
    row 0xe84803808e84803808 0x109780512109780512,
    row 0xd0a401c04d0a401c04 0x210bc0289210bc0289,
    row 0xa19200e02a19200e02 0x4245e01444245e0144,
    row 0x438920601438920601 0x8462d00a28462d00a2,
    row 0x80008901128e07470e 0x28e07470e800089011,
    row 0x40004482294703a21d 0x94703a21d400044822,
    row 0x2040024444a383d03a 0x4a383d03a204002444,
    row 0x102001288251c1e874 0x251c1e874102001288,
    row 0x81020910128e0f4e8 0x128e0f4e8081020910,
    row 0x40810421890707bd0 0x890707bd0040810421,
    row 0x204082424483a3da1 0x4483a3da1020408242,
    row 0x10224084a201d1f43 0xa201d1f43010224084,
    row 0x81121085140e8e87 0x5140e8e87008112108,
    row 0xc0c0023a32022a1c48 0x2022a1c48c0c0023a3,
    row 0xe020045d1101143a24 0x101143a24e020045d1,
    row 0x7010089e8084887412 0x848874127010089e8,
    row 0x3808110f404244e809 0x4244e8093808110f4,
    row 0x1c042207a02521d104 0x2521d1041c042207a,
    row 0xe020423d01293a082 0x1293a0820e020423d,
    row 0x7010851e0094b4241 0x94b424107010851e,
    row 0x3809088f800a68720 0x800a6872003809088f,
    row 0x818061147404510e90 0x404510e90818061147,
    row 0x90451581e2c3a0002 0xe2c3a0002090451581,
    row 0x48888bc0f10750001 0xf10750001048888bc0,
    row 0x8211244e0788e88100 0x788e881008211244e0,
    row 0x412212270bc1d04080 0xbc1d04080412212270,
    row 0x20c4290385e3a02040 0x5e3a0204020c429038,
    row 0x90085481c2f7401020 0x2f740102090085481c,
    row 0x48108a40e17e840810 0x17e84081048108a40e,
    row 0x2421052078bd0c0408 0x8bd0c0408242105207,
    row 0x124222903c5a1c0204 0xc5a1c0204124222903,
    row 0x8f1480518704b0300 0x8704b030008f148051,
    row 0x1178841280e8278080 0xe8278080117884128,
    row 0x223c420941d411c040 0x1d411c040223c42094,
    row 0x445e0104a3a208e020 0x3a208e020445e0104a,
    row 0x882f00825741047010 0x741047010882f00825,
    row 0x109780512e84803808 0xe84803808109780512,
    row 0x210bc0289d0a401c04 0xd0a401c04210bc0289,
    row 0x4245e0144a19200e02 0xa19200e024245e0144,
    row 0x8462d00a2438920601 0x4389206018462d00a2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_42 : ∃ W, IsWeighingMatrix (n := 76) 42 W :=
  of_rows 76 42 (rotating_rows 19 #[
    (0x280408d4d3bb6828038, 0x110130108449700100, 1),
    (0xa101804029401c0892e, 0x16562011000080776d0, 2),
    (0x85b76a00e002204c042, 0x3a48800400080523534, 4),
    (0x5007074910595880880, 0x2010b6ee840614020, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_42 : ∃ W, IsWeighingMatrix (n := 80) 42 W :=
  of_rows 80 42 #[
    row 0xe46510292ce46510292c 0x19028000021902800002,
    row 0xf232801658f232801658 0xc814000040c81400004,
    row 0x79194808b179194808b1 0x640a000080640a00008,
    row 0x3c8ca405623c8ca40562 0x83005000108300500010,
    row 0x1e465a02c41e465a02c4 0x41a020002041a0200020,
    row 0x8f232501898f23250189 0x20d010004020d0100040,
    row 0x47919283124791928312 0x90680000809068000080,
    row 0x23e8c1422523e8c14225 0xc814000100c814000100,
    row 0x91d460a04b91d460a04b 0x640a000200640a000200,
    row 0xc8ca305096c8ca305096 0x32050000013205000001,
    row 0xa3134b0000a3134b000 0xc504c0080ac504c0080a,
    row 0x5389960000538996000 0x62826010056282601005,
    row 0x2bc42c40002bc42c400 0x31413022023141302202,
    row 0x15e258800015e258800 0x98a090410198a0904101,
    row 0x808f1b1000808f1b1000 0x4c704082804c70408280,
    row 0x40678624004067862400 0xa618210140a618210140,
    row 0xa013cc4800a013cc4800 0x530c1200a0530c1200a0,
    row 0x5009e894005009e89400 0x29a604005029a6040050,
    row 0x2804f12c002804f12c00 0x14d308002814d3080028,
    row 0x14227258001422725800 0x8a498004148a49800414,
    row 0x2812c130282812c13028 0x2c4e5100002c4e51,
    row 0x14258098141425809814 0x4e272800004e2728,
    row 0xa0b104c0a0a0b104c0a 0x8f119400008f1194,
    row 0x5162824050516282405 0x10788ca00010788ca,
    row 0x2ac4c120202ac4c1202 0x203c465000203c465,
    row 0x1589609010158960901 0x409e232000409e232,
    row 0x80b123068080b1230680 0x804f119000804f119,
    row 0x40625981404062598140 0x10027a8c0010027a8c,
    row 0xa004b4c0a0a004b4c0a0 0x20013d460020013d46,
    row 0x50096260505009626050 0x189ca30000189ca3,
    row 0x4b000c50644b000c5064 0x8a00a391008a00a391,
    row 0x96000628329600062832 0x1050053c801050053c8,
    row 0x2c400314192c40031419 0x2028029e402028029e4,
    row 0x5880098a0c5880098a0c 0x4014014f204014014f2,
    row 0xb10004c506b10004c506 0x800a808790800a80879,
    row 0x62400a608362400a6083 0x100054063c100054063c,
    row 0xc480053241c480053241 0x20202a011e20202a011e,
    row 0x8940029b208940029b20 0x401015008f401015008f,
    row 0x12c0014d9012c0014d90 0x80280282478028028247,
    row 0x258008a4c8258008a4c8 0x540143230054014323,
    row 0x1902800002e46510292c 0xe46510292c1902800002,
    row 0xc81400004f232801658 0xf2328016580c81400004,
    row 0x640a0000879194808b1 0x79194808b10640a00008,
    row 0x83005000103c8ca40562 0x3c8ca405628300500010,
    row 0x41a02000201e465a02c4 0x1e465a02c441a0200020,
    row 0x20d01000408f23250189 0x8f2325018920d0100040,
    row 0x90680000804791928312 0x47919283129068000080,
    row 0xc81400010023e8c14225 0x23e8c14225c814000100,
    row 0x640a00020091d460a04b 0x91d460a04b640a000200,
    row 0x3205000001c8ca305096 0xc8ca3050963205000001,
    row 0xc504c0080a0a3134b000 0xa3134b000c504c0080a,
    row 0x62826010050538996000 0x5389960006282601005,
    row 0x314130220202bc42c400 0x2bc42c4003141302202,
    row 0x98a0904101015e258800 0x15e25880098a0904101,
    row 0x4c70408280808f1b1000 0x808f1b10004c70408280,
    row 0xa6182101404067862400 0x4067862400a618210140,
    row 0x530c1200a0a013cc4800 0xa013cc4800530c1200a0,
    row 0x29a60400505009e89400 0x5009e8940029a6040050,
    row 0x14d30800282804f12c00 0x2804f12c0014d3080028,
    row 0x8a498004141422725800 0x14227258008a49800414,
    row 0x2c4e512812c13028 0x2812c1302800002c4e51,
    row 0x4e27281425809814 0x142580981400004e2728,
    row 0x8f11940a0b104c0a 0xa0b104c0a00008f1194,
    row 0x10788ca0516282405 0x51628240500010788ca,
    row 0x203c46502ac4c1202 0x2ac4c1202000203c465,
    row 0x409e2320158960901 0x158960901000409e232,
    row 0x804f11980b1230680 0x80b1230680000804f119,
    row 0x10027a8c4062598140 0x40625981400010027a8c,
    row 0x20013d46a004b4c0a0 0xa004b4c0a00020013d46,
    row 0x189ca35009626050 0x50096260500000189ca3,
    row 0x8a00a3914b000c5064 0x4b000c5064008a00a391,
    row 0x1050053c89600062832 0x960006283201050053c8,
    row 0x2028029e42c40031419 0x2c4003141902028029e4,
    row 0x4014014f25880098a0c 0x5880098a0c04014014f2,
    row 0x800a80879b10004c506 0xb10004c5060800a80879,
    row 0x100054063c62400a6083 0x62400a6083100054063c,
    row 0x20202a011ec480053241 0xc48005324120202a011e,
    row 0x401015008f8940029b20 0x8940029b20401015008f,
    row 0x802802824712c0014d90 0x12c0014d908028028247,
    row 0x54014323258008a4c8 0x258008a4c80054014323] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_42 : ∃ W, IsWeighingMatrix (n := 84) 42 W :=
  of_rows 84 42 (rotating_rows 21 #[
    (0x4a211200a001401e1cb77, 0xc884000000128143488, 1),
    (0x800001108a4396ee00940, 0xa00822602869100a00f, 2),
    (0x78028072ddc1130100000, 0x148050d2208845280280, 4),
    (0xe5bb80a4000280201910, 0xa1a443c01420000094422, 8)]) (by decide) (by decide +kernel)

theorem weight42 (m : ℕ) (hw : 42 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 42 W := by
  apply of_interval 11 42 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W44_42
  · exact W48_42
  · exact W52_42
  · exact W56_42
  · exact W60_42
  · exact W64_42
  · exact W68_42
  · exact W72_42
  · exact W76_42
  · exact W80_42
  · exact W84_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_43 : ∃ W, IsWeighingMatrix (n := 44) 43 W :=
  of_rows 44 43 #[
    row 0xffffffffffe 0x0,
    row 0x6b10747dca4 0x94ef8b82359,
    row 0xd620e8fb948 0x29df17046b3,
    row 0xac41d1f7292 0x53be2e08d65,
    row 0x5883a3ee526 0xa77c5c11ac9,
    row 0xb10747dca4c 0x4ef8b823593,
    row 0x620e8fb949a 0x9df17046b25,
    row 0xc41d1f72934 0x3be2e08d64b,
    row 0x883a3ee526a 0x77c5c11ac95,
    row 0x10747dca4d6 0xef8b8235929,
    row 0x20e8fb949ac 0xdf17046b253,
    row 0x41d1f729358 0xbe2e08d64a7,
    row 0x83a3ee526b0 0x7c5c11ac94f,
    row 0x747dca4d62 0xf8b8235929d,
    row 0xe8fb949ac4 0xf17046b253b,
    row 0x1d1f7293588 0xe2e08d64a77,
    row 0x3a3ee526b10 0xc5c11ac94ef,
    row 0x747dca4d620 0x8b8235929df,
    row 0xe8fb949ac40 0x17046b253bf,
    row 0xd1f72935882 0x2e08d64a77d,
    row 0xa3ee526b106 0x5c11ac94ef9,
    row 0x47dca4d620e 0xb8235929df1,
    row 0x8fb949ac41c 0x7046b253be3,
    row 0x1f72935883a 0xe08d64a77c5,
    row 0x3ee526b1074 0xc11ac94ef8b,
    row 0x7dca4d620e8 0x8235929df17,
    row 0xfb949ac41d0 0x46b253be2f,
    row 0xf72935883a2 0x8d64a77c5d,
    row 0xee526b10746 0x11ac94ef8b9,
    row 0xdca4d620e8e 0x235929df171,
    row 0xb949ac41d1e 0x46b253be2e1,
    row 0x72935883a3e 0x8d64a77c5c1,
    row 0xe526b10747c 0x1ac94ef8b83,
    row 0xca4d620e8fa 0x35929df1705,
    row 0x949ac41d1f6 0x6b253be2e09,
    row 0x2935883a3ee 0xd64a77c5c11,
    row 0x526b10747dc 0xac94ef8b823,
    row 0xa4d620e8fb8 0x5929df17047,
    row 0x49ac41d1f72 0xb253be2e08d,
    row 0x935883a3ee4 0x64a77c5c11b,
    row 0x26b10747dca 0xc94ef8b8235,
    row 0x4d620e8fb94 0x929df17046b,
    row 0x9ac41d1f728 0x253be2e08d7,
    row 0x35883a3ee52 0x4a77c5c11ad] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_43 : ∃ W, IsWeighingMatrix (n := 48) 43 W :=
  of_rows 48 43 (rotating_rows 12 #[
    (0xf3a7f1b1ab24, 0xc180e4e4449, 1),
    (0xb80ae7b244e4, 0x47f418449b1a, 2),
    (0xac6b2441880e, 0x139449ae77f1, 4),
    (0xb2413947f0c1, 0x449ac6b80f3a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_43 : ∃ W, IsWeighingMatrix (n := 52) 43 W :=
  of_rows 52 43 (rotating_rows 13 #[
    (0x5f1fb14a6ed18, 0xa0e04ea410202, 1),
    (0x2e431f5a31208, 0xd1bce08404537, 2),
    (0x765346270413a, 0x88208098fbec5, 4),
    (0x68c441346f41c, 0x1013b28b90be3, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_43 : ∃ W, IsWeighingMatrix (n := 56) 43 W :=
  of_rows 56 43 (rotating_rows 14 #[
    (0x5107dab53c573, 0x408b82448c280c, 1),
    (0x920c45015cd230, 0x2df0881a032d4f, 2),
    (0xf9585732207824, 0x62680c11407da, 4),
    (0x15cc1892df1022, 0xa033e56920c144, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_43 : ∃ W, IsWeighingMatrix (n := 60) 43 W :=
  of_rows 60 43 (rotating_rows 15 #[
    (0xd9d51f0640bb258, 0x262a20192804402, 1),
    (0x3009573592c2500, 0xc1f0a8ca2014817, 2),
    (0xf408c9615190806, 0x53100aae6c7c1, 4),
    (0x64b000a707c1315, 0x8805e810c026cea, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_43 : ∃ W, IsWeighingMatrix (n := 64) 43 W :=
  of_rows 64 43 (rotating_rows 16 #[
    (0xe0cd07a598a30d70, 0x132505021503200, 1),
    (0x505d9830d702150, 0x52f02640320098a3, 2),
    (0xe28c0d7026405050, 0x5423200d98307a5, 4),
    (0xd70054252f00132, 0x3200e28c0505e0cd, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_43 : ∃ W, IsWeighingMatrix (n := 68) 43 W :=
  of_rows 68 43 (rotating_rows 17 #[
    (0x9430247cc5486f464, 0x60005a8120201008b, 1),
    (0x902b41851e8c90100, 0x67c48000e01162a43, 2),
    (0x612a3d19000076a04, 0x80404022e0c2891f3, 4),
    (0x7a32402019f12c000, 0x8045b095240ad2860, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_43 : ∃ W, IsWeighingMatrix (n := 72) 43 W :=
  of_rows 72 43 (rotating_rows 18 #[
    (0x7c82888588e5e0444d, 0x14c5002020a1c0090, 1),
    (0x2004a09f111348287, 0xd0891940002423978, 2),
    (0x8f4e0444d465010020, 0x70a0800902827c8858, 4),
    (0x11135c2820d0880531, 0x2423d3802005f20a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_43 : ∃ W, IsWeighingMatrix (n := 76) 43 W :=
  of_rows 76 43 (rotating_rows 19 #[
    (0x8a144540040b1ba62de, 0x10200002184c049d20, 1),
    (0x8001450a1316f30980, 0x40054081024e9001637, 2),
    (0x7634098b78102000008, 0xc87274828a1415001, 4),
    (0x4c5bc0190d001500810, 0x93a40ec6802000450a2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_43 : ∃ W, IsWeighingMatrix (n := 80) 43 W :=
  of_rows 80 43 (rotating_rows 20 #[
    (0x2d0a2c7e211223a24002, 0x80104200d20d0c108004, 1),
    (0x258022285a240020d0c1, 0xc23f190400080041223a, 2),
    (0x2e2242400290400200d2, 0x41858080042285ac7e21, 4),
    (0x2400241858c23f180104, 0x80042e224258022d0a2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_43 : ∃ W, IsWeighingMatrix (n := 84) 43 W :=
  of_rows 84 43 (rotating_rows 21 #[
    (0x2010d24c07d20c00a994b, 0x60004113000000350630, 1),
    (0x819101610095329600001, 0x7c0648000c2a0c6090600, 2),
    (0x304aa652c00061044c0, 0x400005418c0b08049301f, 4),
    (0x54ca5a00001f01920c000, 0xa8318001826064404021a, 8)]) (by decide) (by decide +kernel)

theorem weight43 (m : ℕ) (hw : 43 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 43 W := by
  apply of_interval 11 43 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W44_43
  · exact W48_43
  · exact W52_43
  · exact W56_43
  · exact W60_43
  · exact W64_43
  · exact W68_43
  · exact W72_43
  · exact W76_43
  · exact W80_43
  · exact W84_43

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W44_44 : ∃ W, IsWeighingMatrix (n := 44) 44 W :=
  of_rows 44 44 #[
    row 0xfffffffffff 0x0,
    row 0x6b10747dca6 0x94ef8b82359,
    row 0xd620e8fb94c 0x29df17046b3,
    row 0xac41d1f729a 0x53be2e08d65,
    row 0x5883a3ee536 0xa77c5c11ac9,
    row 0xb10747dca6c 0x4ef8b823593,
    row 0x620e8fb94da 0x9df17046b25,
    row 0xc41d1f729b4 0x3be2e08d64b,
    row 0x883a3ee536a 0x77c5c11ac95,
    row 0x10747dca6d6 0xef8b8235929,
    row 0x20e8fb94dac 0xdf17046b253,
    row 0x41d1f729b58 0xbe2e08d64a7,
    row 0x83a3ee536b0 0x7c5c11ac94f,
    row 0x747dca6d62 0xf8b8235929d,
    row 0xe8fb94dac4 0xf17046b253b,
    row 0x1d1f729b588 0xe2e08d64a77,
    row 0x3a3ee536b10 0xc5c11ac94ef,
    row 0x747dca6d620 0x8b8235929df,
    row 0xe8fb94dac40 0x17046b253bf,
    row 0xd1f729b5882 0x2e08d64a77d,
    row 0xa3ee536b106 0x5c11ac94ef9,
    row 0x47dca6d620e 0xb8235929df1,
    row 0x8fb94dac41c 0x7046b253be3,
    row 0x1f729b5883a 0xe08d64a77c5,
    row 0x3ee536b1074 0xc11ac94ef8b,
    row 0x7dca6d620e8 0x8235929df17,
    row 0xfb94dac41d0 0x46b253be2f,
    row 0xf729b5883a2 0x8d64a77c5d,
    row 0xee536b10746 0x11ac94ef8b9,
    row 0xdca6d620e8e 0x235929df171,
    row 0xb94dac41d1e 0x46b253be2e1,
    row 0x729b5883a3e 0x8d64a77c5c1,
    row 0xe536b10747c 0x1ac94ef8b83,
    row 0xca6d620e8fa 0x35929df1705,
    row 0x94dac41d1f6 0x6b253be2e09,
    row 0x29b5883a3ee 0xd64a77c5c11,
    row 0x536b10747dc 0xac94ef8b823,
    row 0xa6d620e8fb8 0x5929df17047,
    row 0x4dac41d1f72 0xb253be2e08d,
    row 0x9b5883a3ee4 0x64a77c5c11b,
    row 0x36b10747dca 0xc94ef8b8235,
    row 0x6d620e8fb94 0x929df17046b,
    row 0xdac41d1f728 0x253be2e08d7,
    row 0xb5883a3ee52 0x4a77c5c11ad] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_44 : ∃ W, IsWeighingMatrix (n := 48) 44 W :=
  of_rows 48 44 #[
    row 0xffeffeffeffe 0x0,
    row 0x474474474474 0xb89b89b89b89,
    row 0x8e88e88e88e8 0x713713713713,
    row 0x1d21d21d21d2 0xe25e25e25e25,
    row 0x3a43a43a43a4 0xc4bc4bc4bc4b,
    row 0x748748748748 0x897897897897,
    row 0xe90e90e90e90 0x12f12f12f12f,
    row 0xd22d22d22d22 0x25d25d25d25d,
    row 0xa46a46a46a46 0x4b94b94b94b9,
    row 0x48e48e48e48e 0x971971971971,
    row 0x91c91c91c91c 0x2e32e32e32e3,
    row 0x23a23a23a23a 0x5c55c55c55c5,
    row 0xffe000ffe 0xffe000ffe000,
    row 0xb89474b89474 0x474b89474b89,
    row 0x7138e87138e8 0x8e87138e8713,
    row 0xe251d2e251d2 0x1d2e251d2e25,
    row 0xc4b3a4c4b3a4 0x3a4c4b3a4c4b,
    row 0x897748897748 0x748897748897,
    row 0x12fe9012fe90 0xe9012fe9012f,
    row 0x25dd2225dd22 0xd2225dd2225d,
    row 0x4b9a464b9a46 0xa464b9a464b9,
    row 0x97148e97148e 0x48e97148e971,
    row 0x2e391c2e391c 0x91c2e391c2e3,
    row 0x5c523a5c523a 0x23a5c523a5c5,
    row 0xffeffe 0xffeffe000000,
    row 0xb89b89474474 0x474474b89b89,
    row 0x7137138e88e8 0x8e88e8713713,
    row 0xe25e251d21d2 0x1d21d2e25e25,
    row 0xc4bc4b3a43a4 0x3a43a4c4bc4b,
    row 0x897897748748 0x748748897897,
    row 0x12f12fe90e90 0xe90e9012f12f,
    row 0x25d25dd22d22 0xd22d2225d25d,
    row 0x4b94b9a46a46 0xa46a464b94b9,
    row 0x97197148e48e 0x48e48e971971,
    row 0x2e32e391c91c 0x91c91c2e32e3,
    row 0x5c55c523a23a 0x23a23a5c55c5,
    row 0xffe000000ffe 0xffeffe000,
    row 0x474b89b89474 0xb89474474b89,
    row 0x8e87137138e8 0x7138e88e8713,
    row 0x1d2e25e251d2 0xe251d21d2e25,
    row 0x3a4c4bc4b3a4 0xc4b3a43a4c4b,
    row 0x748897897748 0x897748748897,
    row 0xe9012f12fe90 0x12fe90e9012f,
    row 0xd2225d25dd22 0x25dd22d2225d,
    row 0xa464b94b9a46 0x4b9a46a464b9,
    row 0x48e97197148e 0x97148e48e971,
    row 0x91c2e32e391c 0x2e391c91c2e3,
    row 0x23a5c55c523a 0x5c523a23a5c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_44 : ∃ W, IsWeighingMatrix (n := 52) 44 W :=
  of_rows 52 44 (rotating_rows 13 #[
    (0x9ca9b28eb85f9, 0x6350041107a06, 1),
    (0x406a70bf2883, 0x29b158f40c75c, 2),
    (0x1d717e4ac6010, 0x608e81b5386ca, 4),
    (0x2fcb044a6cc6a, 0xd030eb8101395, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_44 : ∃ W, IsWeighingMatrix (n := 56) 44 W :=
  of_rows 56 44 #[
    row 0x9f293b49f293b4 0x40864414086441,
    row 0xce969e8ce969e8 0x21412032141203,
    row 0xe74b4d1e74b4d1 0x10a090610a0906,
    row 0xf2a7a23f2a7a23 0x85048c085048c,
    row 0xf951d46f951d46 0x42a218042a218,
    row 0x7ca8e8d7ca8e8d 0x2151300215130,
    row 0x3e5671a3e5671a 0x81088e081088e0,
    row 0x43f1a4843f1a48 0xa8060a7a8060a7,
    row 0xa0fb424a0fb424 0x55001d355001d3,
    row 0x507e892507e892 0x2a803692a80369,
    row 0x293d189293d189 0x94406749440674,
    row 0x159e344159e344 0x4a20c3a4a20c3a,
    row 0xbcc6a20bcc6a2 0xa41181da41181d,
    row 0x85e4d1185e4d11 0x520b04e520b04e,
    row 0x72d00a172d00a1 0x8907e4a8907e4a,
    row 0xb9a2050b9a2050 0x440df25440df25,
    row 0x5d450285d45028 0x2218fd22218fd2,
    row 0x2e8c8142e8c814 0x90327a990327a9,
    row 0x971840a971840a 0x48633d448633d4,
    row 0xca34205ca34205 0x24c39aa24c39aa,
    row 0xe468142e468142 0x1383c951383c95,
    row 0x6912a206912a20 0x82e50cf82e50cf,
    row 0xd089510d089510 0x7728670772867,
    row 0xa244a88a244a88 0xcb94730cb9473,
    row 0x47225044722504 0x185ca79185ca79,
    row 0x8c912828c91282 0x312c57c312c57c,
    row 0x1a4a9011a4a901 0x61942be61942be,
    row 0x34254c034254c0 0xc1ca11fc1ca11f,
    row 0x40864419f293b4 0x9f293b44086441,
    row 0x2141203ce969e8 0xce969e82141203,
    row 0x10a0906e74b4d1 0xe74b4d110a0906,
    row 0x85048cf2a7a23 0xf2a7a23085048c,
    row 0x42a218f951d46 0xf951d46042a218,
    row 0x2151307ca8e8d 0x7ca8e8d0215130,
    row 0x81088e03e5671a 0x3e5671a81088e0,
    row 0xa8060a743f1a48 0x43f1a48a8060a7,
    row 0x55001d3a0fb424 0xa0fb42455001d3,
    row 0x2a80369507e892 0x507e8922a80369,
    row 0x9440674293d189 0x293d1899440674,
    row 0x4a20c3a159e344 0x159e3444a20c3a,
    row 0xa41181d0bcc6a2 0xbcc6a2a41181d,
    row 0x520b04e85e4d11 0x85e4d11520b04e,
    row 0x8907e4a72d00a1 0x72d00a18907e4a,
    row 0x440df25b9a2050 0xb9a2050440df25,
    row 0x2218fd25d45028 0x5d450282218fd2,
    row 0x90327a92e8c814 0x2e8c81490327a9,
    row 0x48633d4971840a 0x971840a48633d4,
    row 0x24c39aaca34205 0xca3420524c39aa,
    row 0x1383c95e468142 0xe4681421383c95,
    row 0x82e50cf6912a20 0x6912a2082e50cf,
    row 0x772867d089510 0xd0895100772867,
    row 0xcb9473a244a88 0xa244a880cb9473,
    row 0x185ca794722504 0x4722504185ca79,
    row 0x312c57c8c91282 0x8c91282312c57c,
    row 0x61942be1a4a901 0x1a4a90161942be,
    row 0xc1ca11f34254c0 0x34254c0c1ca11f] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_44 : ∃ W, IsWeighingMatrix (n := 60) 44 W :=
  of_rows 60 44 (rotating_rows 15 #[
    (0x21b1c6cb5e7608a, 0xd0043910a188140, 1),
    (0x11381b0b0451431, 0xa6c740140a06bce, 2),
    (0xb9eb822a8028e44, 0x4614050036171b2, 4),
    (0xc1148c2a9b1e802, 0x28173d444e10d8, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_44 : ∃ W, IsWeighingMatrix (n := 64) 44 W :=
  of_rows 64 44 #[
    row 0x1c001c001c001c 0x8ea38ea38ea38ea3,
    row 0x89008900890089 0x4756475647564756,
    row 0x43004300430043 0x2bac2bac2bac2bac,
    row 0x26002600260026 0x1d591d591d591d59,
    row 0xb0cab0cab0cab0ca 0x831083108310831,
    row 0xd095d095d095d095 0x468046804680468,
    row 0xe03ae03ae03ae03a 0x2c402c402c402c4,
    row 0x7065706570657065 0x192019201920192,
    row 0x4c8e4c8e4c8e4c8e 0xa300a300a300a300,
    row 0x2947294729472947 0x5600560056005600,
    row 0x132b132b132b132b 0xac00ac00ac00ac00,
    row 0x861d861d861d861d 0x5900590059005900,
    row 0xca08ca08ca08ca08 0x34b034b034b034b0,
    row 0x9504950495049504 0x62d062d062d062d0,
    row 0x3a023a023a023a02 0xc1e0c1e0c1e0c1e0,
    row 0x6501650165016501 0x9870987098709870,
    row 0x8ea3001c8ea3001c 0x1c8ea3001c8ea3,
    row 0x4756008947560089 0x89475600894756,
    row 0x2bac00432bac0043 0x432bac00432bac,
    row 0x1d5900261d590026 0x261d5900261d59,
    row 0x831b0ca0831b0ca 0xb0ca0831b0ca0831,
    row 0x468d0950468d095 0xd0950468d0950468,
    row 0x2c4e03a02c4e03a 0xe03a02c4e03a02c4,
    row 0x192706501927065 0x7065019270650192,
    row 0xa3004c8ea3004c8e 0x4c8ea3004c8ea300,
    row 0x5600294756002947 0x2947560029475600,
    row 0xac00132bac00132b 0x132bac00132bac00,
    row 0x5900861d5900861d 0x861d5900861d5900,
    row 0x34b0ca0834b0ca08 0xca0834b0ca0834b0,
    row 0x62d0950462d09504 0x950462d0950462d0,
    row 0xc1e03a02c1e03a02 0x3a02c1e03a02c1e0,
    row 0x9870650198706501 0x6501987065019870,
    row 0x8ea38ea3001c001c 0x1c001c8ea38ea3,
    row 0x4756475600890089 0x89008947564756,
    row 0x2bac2bac00430043 0x4300432bac2bac,
    row 0x1d591d5900260026 0x2600261d591d59,
    row 0x8310831b0cab0ca 0xb0cab0ca08310831,
    row 0x4680468d095d095 0xd095d09504680468,
    row 0x2c402c4e03ae03a 0xe03ae03a02c402c4,
    row 0x192019270657065 0x7065706501920192,
    row 0xa300a3004c8e4c8e 0x4c8e4c8ea300a300,
    row 0x5600560029472947 0x2947294756005600,
    row 0xac00ac00132b132b 0x132b132bac00ac00,
    row 0x59005900861d861d 0x861d861d59005900,
    row 0x34b034b0ca08ca08 0xca08ca0834b034b0,
    row 0x62d062d095049504 0x9504950462d062d0,
    row 0xc1e0c1e03a023a02 0x3a023a02c1e0c1e0,
    row 0x9870987065016501 0x6501650198709870,
    row 0x1c8ea38ea3001c 0x8ea3001c001c8ea3,
    row 0x89475647560089 0x4756008900894756,
    row 0x432bac2bac0043 0x2bac004300432bac,
    row 0x261d591d590026 0x1d59002600261d59,
    row 0xb0ca08310831b0ca 0x831b0cab0ca0831,
    row 0xd09504680468d095 0x468d095d0950468,
    row 0xe03a02c402c4e03a 0x2c4e03ae03a02c4,
    row 0x7065019201927065 0x192706570650192,
    row 0x4c8ea300a3004c8e 0xa3004c8e4c8ea300,
    row 0x2947560056002947 0x5600294729475600,
    row 0x132bac00ac00132b 0xac00132b132bac00,
    row 0x861d59005900861d 0x5900861d861d5900,
    row 0xca0834b034b0ca08 0x34b0ca08ca0834b0,
    row 0x950462d062d09504 0x62d09504950462d0,
    row 0x3a02c1e0c1e03a02 0xc1e03a023a02c1e0,
    row 0x6501987098706501 0x9870650165019870] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_44 : ∃ W, IsWeighingMatrix (n := 68) 44 W :=
  of_rows 68 44 (rotating_rows 17 #[
    (0x41d235428d4da6103, 0x800cc0bc601040814, 1),
    (0xc7a009704c2070082, 0x2855e600010286a6d, 2),
    (0x5b2b1840f300102f1, 0xa080020504b82d50a, 4),
    (0x3081d0400a1570019, 0x40a2d95b1e8083a4, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_44 : ∃ W, IsWeighingMatrix (n := 72) 44 W :=
  of_rows 72 44 #[
    row 0xc15021a7bc15021a7b 0xa000a4840a000a484,
    row 0x60a830cf660a830cf6 0x50005308050005308,
    row 0xb014187ecb014187ec 0x28022811028022811,
    row 0x580a2c3d9580a2c3d9 0x810011422810011422,
    row 0x2c05361b32c05361b3 0x408008a44408008a44,
    row 0x16029b16716029b167 0xa00024488a00024488,
    row 0xb014d8cf0b014d8cf 0x500012310500012310,
    row 0x5c086d9e05c086d9e 0x280029021280029021,
    row 0x82a04373d82a04373d 0x140014842140014842,
    row 0x504f65200504f652 0x810a1090d810a1090d,
    row 0x681ec2900681ec29 0x408521186408521186,
    row 0x343d91400343d914 0xa002822c3a002822c3,
    row 0x1a3b28a001a3b28a 0x500144561500144561,
    row 0xd36645000d36645 0x2840889b02840889b0,
    row 0x6acf220006acf22 0x1420510d81420510d8,
    row 0x359e91000359e91 0xa502206c0a502206c,
    row 0x41b3d480041b3d48 0x52804236052804236,
    row 0x20e7aa40020e7aa4 0x2940841b02940841b,
    row 0xd81ec5000d81ec5000 0x252128340252128340,
    row 0x6c3d828006c3d82800 0x12c2340a012c2340a0,
    row 0x367b01400367b01400 0x89045a05089045a050,
    row 0x1b7640a001b7640a00 0x44888d02844888d028,
    row 0xdece04000dece0400 0xa21106814a21106814,
    row 0x86d9d020086d9d0200 0x51220340a51220340a,
    row 0xc333e8000c333e8000 0x28c401a0528c401a05,
    row 0x61e79400061e794000 0x940860d02940860d02,
    row 0xb0cf4a000b0cf4a000 0x4a10906814a1090681,
    row 0x3d92a04143d92a0414 0x426c00182426c00182,
    row 0x7b095020a7b095020a 0x8436000c18436000c1,
    row 0xf644a8005f644a8005 0x89b00160089b00160,
    row 0xeca254102eca254102 0x110d800b0110d800b0,
    row 0xd9d10a081d9d10a081 0x2206c00582206c0058,
    row 0xb3a885140b3a885140 0x44434002c44434002c,
    row 0x6794428a06794428a0 0x886180016886180016,
    row 0xcf4a01450cf4a01450 0x10b0c000b10b0c000b,
    row 0x9ea500a289ea500a28 0x215840105215840105,
    row 0xa000a484c15021a7b 0xc15021a7b0a000a484,
    row 0x5000530860a830cf6 0x60a830cf6050005308,
    row 0x28022811b014187ec 0xb014187ec028022811,
    row 0x810011422580a2c3d9 0x580a2c3d9810011422,
    row 0x408008a442c05361b3 0x2c05361b3408008a44,
    row 0xa0002448816029b167 0x16029b167a00024488,
    row 0x5000123100b014d8cf 0xb014d8cf500012310,
    row 0x28002902105c086d9e 0x5c086d9e280029021,
    row 0x14001484282a04373d 0x82a04373d140014842,
    row 0x810a1090d00504f652 0x504f652810a1090d,
    row 0x40852118600681ec29 0x681ec29408521186,
    row 0xa002822c300343d914 0x343d914a002822c3,
    row 0x500144561001a3b28a 0x1a3b28a500144561,
    row 0x2840889b0000d36645 0xd366452840889b0,
    row 0x1420510d80006acf22 0x6acf221420510d8,
    row 0xa502206c000359e91 0x359e910a502206c,
    row 0x528042360041b3d48 0x41b3d48052804236,
    row 0x2940841b0020e7aa4 0x20e7aa402940841b,
    row 0x252128340d81ec5000 0xd81ec5000252128340,
    row 0x12c2340a06c3d82800 0x6c3d8280012c2340a0,
    row 0x89045a050367b01400 0x367b0140089045a050,
    row 0x44888d0281b7640a00 0x1b7640a0044888d028,
    row 0xa211068140dece0400 0xdece0400a21106814,
    row 0x51220340a86d9d0200 0x86d9d020051220340a,
    row 0x28c401a05c333e8000 0xc333e800028c401a05,
    row 0x940860d0261e794000 0x61e794000940860d02,
    row 0x4a1090681b0cf4a000 0xb0cf4a0004a1090681,
    row 0x426c001823d92a0414 0x3d92a0414426c00182,
    row 0x8436000c17b095020a 0x7b095020a8436000c1,
    row 0x89b00160f644a8005 0xf644a8005089b00160,
    row 0x110d800b0eca254102 0xeca254102110d800b0,
    row 0x2206c0058d9d10a081 0xd9d10a0812206c0058,
    row 0x44434002cb3a885140 0xb3a88514044434002c,
    row 0x8861800166794428a0 0x6794428a0886180016,
    row 0x10b0c000bcf4a01450 0xcf4a0145010b0c000b,
    row 0x2158401059ea500a28 0x9ea500a28215840105] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_44 : ∃ W, IsWeighingMatrix (n := 76) 44 W :=
  of_rows 76 44 (rotating_rows 19 #[
    (0x1641082c725cc119198, 0x2010251281812e80400, 1),
    (0x2914104d0c8cc3025d, 0x1c6828100802004b982, 2),
    (0xa0ce8646610201144a0, 0x5d20601000209a20b1c, 4),
    (0x32330ba40c71a090081, 0x801419d00a450b208, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_44 : ∃ W, IsWeighingMatrix (n := 80) 44 W :=
  of_rows 80 44 #[
    row 0x10014100141001410014 0xc700bc700bc700bc700b,
    row 0x8009080090800908009 0x63816638166381663816,
    row 0x80012800128001280012 0x31c0d31c0d31c0d31c0d,
    row 0x40005400054000540005 0x1cc1a1cc1a1cc1a1cc1a,
    row 0x2000a2000a2000a2000a 0x8e4158e4158e4158e415,
    row 0x99280992809928099280 0x4560045600456004560,
    row 0xc8920c8920c8920c8920 0x62c0062c0062c0062c0,
    row 0xe0640e0640e0640e0640 0x31a0031a0031a0031a0,
    row 0x740a0740a0740a0740a0 0x1b4001b4001b4001b40,
    row 0x3a1403a1403a1403a140 0xea000ea000ea000ea0,
    row 0x523c0523c0523c0523c 0x2c8002c8002c8002c80,
    row 0x270e0270e0270e0270e 0x5840058400584005840,
    row 0x4987049870498704987 0x3420034200342003420,
    row 0x14d3014d3014d3014d3 0x6a0006a0006a0006a00,
    row 0x2879028790287902879 0x5500055000550005500,
    row 0xa0018a0018a0018a0018 0x58262582625826258262,
    row 0x4800c4800c4800c4800c 0xb0321b0321b0321b0321,
    row 0x90006900069000690006 0x68390683906839068390,
    row 0x28003280032800328003 0xd01c8d01c8d01c8d01c8,
    row 0x50011500115001150011 0xa80e4a80e4a80e4a80e4,
    row 0xc700b10014c700b10014 0x10014c700b10014c700b,
    row 0x63816080096381608009 0x8009638160800963816,
    row 0x31c0d8001231c0d80012 0x8001231c0d8001231c0d,
    row 0x1cc1a400051cc1a40005 0x400051cc1a400051cc1a,
    row 0x8e4152000a8e4152000a 0x2000a8e4152000a8e415,
    row 0x4560992800456099280 0x99280045609928004560,
    row 0x62c0c8920062c0c8920 0xc8920062c0c8920062c0,
    row 0x31a0e0640031a0e0640 0xe0640031a0e0640031a0,
    row 0x1b40740a001b40740a0 0x740a001b40740a001b40,
    row 0xea03a14000ea03a140 0x3a14000ea03a14000ea0,
    row 0x2c800523c02c800523c 0x523c02c800523c02c80,
    row 0x58400270e058400270e 0x270e058400270e05840,
    row 0x3420049870342004987 0x4987034200498703420,
    row 0x6a00014d306a00014d3 0x14d306a00014d306a00,
    row 0x5500028790550002879 0x2879055000287905500,
    row 0x58262a001858262a0018 0xa001858262a001858262,
    row 0xb03214800cb03214800c 0x4800cb03214800cb0321,
    row 0x68390900066839090006 0x90006683909000668390,
    row 0xd01c828003d01c828003 0x28003d01c828003d01c8,
    row 0xa80e450011a80e450011 0x50011a80e450011a80e4,
    row 0xc700bc700b1001410014 0x1001410014c700bc700b,
    row 0x63816638160800908009 0x8009080096381663816,
    row 0x31c0d31c0d8001280012 0x800128001231c0d31c0d,
    row 0x1cc1a1cc1a4000540005 0x40005400051cc1a1cc1a,
    row 0x8e4158e4152000a2000a 0x2000a2000a8e4158e415,
    row 0x4560045609928099280 0x99280992800456004560,
    row 0x62c0062c0c8920c8920 0xc8920c8920062c0062c0,
    row 0x31a0031a0e0640e0640 0xe0640e0640031a0031a0,
    row 0x1b4001b40740a0740a0 0x740a0740a001b4001b40,
    row 0xea000ea03a1403a140 0x3a1403a14000ea000ea0,
    row 0x2c8002c800523c0523c 0x523c0523c02c8002c80,
    row 0x5840058400270e0270e 0x270e0270e0584005840,
    row 0x3420034200498704987 0x4987049870342003420,
    row 0x6a0006a00014d3014d3 0x14d3014d306a0006a00,
    row 0x5500055000287902879 0x2879028790550005500,
    row 0x5826258262a0018a0018 0xa0018a00185826258262,
    row 0xb0321b03214800c4800c 0x4800c4800cb0321b0321,
    row 0x68390683909000690006 0x90006900066839068390,
    row 0xd01c8d01c82800328003 0x2800328003d01c8d01c8,
    row 0xa80e4a80e45001150011 0x5001150011a80e4a80e4,
    row 0x10014c700bc700b10014 0xc700b1001410014c700b,
    row 0x8009638166381608009 0x63816080090800963816,
    row 0x8001231c0d31c0d80012 0x31c0d800128001231c0d,
    row 0x400051cc1a1cc1a40005 0x1cc1a40005400051cc1a,
    row 0x2000a8e4158e4152000a 0x8e4152000a2000a8e415,
    row 0x99280045600456099280 0x4560992809928004560,
    row 0xc8920062c0062c0c8920 0x62c0c8920c8920062c0,
    row 0xe0640031a0031a0e0640 0x31a0e0640e0640031a0,
    row 0x740a001b4001b40740a0 0x1b40740a0740a001b40,
    row 0x3a14000ea000ea03a140 0xea03a1403a14000ea0,
    row 0x523c02c8002c800523c 0x2c800523c0523c02c80,
    row 0x270e05840058400270e 0x58400270e0270e05840,
    row 0x4987034200342004987 0x3420049870498703420,
    row 0x14d306a0006a00014d3 0x6a00014d3014d306a00,
    row 0x2879055000550002879 0x5500028790287905500,
    row 0xa00185826258262a0018 0x58262a0018a001858262,
    row 0x4800cb0321b03214800c 0xb03214800c4800cb0321,
    row 0x90006683906839090006 0x68390900069000668390,
    row 0x28003d01c8d01c828003 0xd01c82800328003d01c8,
    row 0x50011a80e4a80e450011 0xa80e45001150011a80e4] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_44 : ∃ W, IsWeighingMatrix (n := 84) 44 W :=
  of_rows 84 44 (rotating_rows 21 #[
    (0x49cfb816a8c3801800808, 0xb63041611000042000400, 1),
    (0x110d3be7240101000210, 0x62ad04418d8008001c00c, 2),
    (0x1801c00202220c6c58440, 0x4200001001df39205aa3, 4),
    (0x4040210018ab416c608, 0x2000c00e004434939f7, 8)]) (by decide) (by decide +kernel)

theorem weight44 (m : ℕ) (hw : 44 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 44 W := by
  apply of_interval 11 44 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W44_44
  · exact W48_44
  · exact W52_44
  · exact W56_44
  · exact W60_44
  · exact W64_44
  · exact W68_44
  · exact W72_44
  · exact W76_44
  · exact W80_44
  · exact W84_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_45 : ∃ W, IsWeighingMatrix (n := 48) 45 W :=
  of_rows 48 45 (rotating_rows 12 #[
    (0xfd4e968efac8, 0x23169710127, 1),
    (0x4b495fac8710, 0xb4b6201278ef, 2),
    (0xfb8ac8620169, 0x4712795fe96, 4),
    (0xac8047b4b023, 0x127fb84b4fd4, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_45 : ∃ W, IsWeighingMatrix (n := 52) 45 W :=
  of_rows 52 45 (rotating_rows 13 #[
    (0xc8491b3e99cfa, 0x26a2a0c166105, 1),
    (0x60ae4279f40b3, 0x1b10ac820bf4c, 2),
    (0x997f3e8564a83, 0x668041721246c, 4),
    (0xe7d33406c44d4, 0x82ccbd82b909, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_45 : ∃ W, IsWeighingMatrix (n := 56) 45 W :=
  of_rows 56 45 (rotating_rows 14 #[
    (0x50fa5a5f4cd8ac, 0xaa0480a0b30013, 1),
    (0x2808f8562b02cc, 0xd2d302a004fd33, 2),
    (0xe65d8acc0a880a, 0x19a00133e165a5, 4),
    (0x62b0668d2d2a81, 0x4f997280943e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_45 : ∃ W, IsWeighingMatrix (n := 60) 45 W :=
  of_rows 60 45 (rotating_rows 15 #[
    (0x1e24893dc4d17a3, 0xa10954c03b00804, 1),
    (0x865448f0bd18760, 0x79232108402389a, 2),
    (0x2c8e5e8e4215530, 0x370201091e224f, 4),
    (0x2f4606e1e48d084, 0x1008591e1950f12, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_45 : ∃ W, IsWeighingMatrix (n := 64) 45 W :=
  of_rows 64 45 (rotating_rows 16 #[
    (0x8459b3ae1fc900a, 0x922024c50a030e80, 1),
    (0x51925108900a0a03, 0xae6c82240e80e1fc, 2),
    (0x9fc3900a822424c5, 0x60280e8051089b3a, 4),
    (0x900a6028ae6c9220, 0xe809fc351920845, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_45 : ∃ W, IsWeighingMatrix (n := 68) 45 W :=
  of_rows 68 45 (rotating_rows 17 #[
    (0x102c9081fd4415eda, 0x4880060a0211c2125, 1),
    (0xa0c26812bdb4108e, 0x702100224424bea20, 2),
    (0x822bd7b6801121828, 0x38840849534084207, 4),
    (0xaf6d1c421c0849100, 0x1092c115c28302059, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_45 : ∃ W, IsWeighingMatrix (n := 72) 45 W :=
  of_rows 72 45 (rotating_rows 18 #[
    (0x80084cbc2d40aa567d, 0x10243800341a982, 1),
    (0xe1230800959f400d0, 0x21e9840006a60b502a, 2),
    (0xaa056567d100002438, 0x5801a982c2000cbc2, 4),
    (0x959f4160021e980004, 0x6a60aa8150e1220021, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_45 : ∃ W, IsWeighingMatrix (n := 76) 45 W :=
  of_rows 76 45 (rotating_rows 19 #[
    (0x9e20736adf4000a0220, 0x1d10c8520901401048, 1),
    (0x9427c08f1011012028, 0xf6ad811700082468001, 2),
    (0xc000a8088022e032148, 0xa02404123811e4dab7, 4),
    (0x404401404bdab600e88, 0x2091800142509cf103, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_45 : ∃ W, IsWeighingMatrix (n := 80) 45 W :=
  of_rows 80 45 #[
    row 0x80b0080b0080b000000 0xe7343e7343e734300000,
    row 0x80241802418024100000 0x739a6739a6739a600000,
    row 0x40122401224012200000 0x39ecc39ecc39ecc00000,
    row 0x20284202842028400000 0x9cd789cd789cd7800000,
    row 0x10148101481014800000 0xce6b1ce6b1ce6b100000,
    row 0x9a21a9a21a9a21a00000 0x4c6504c6504c6500000,
    row 0xc902dc902dc902d00000 0x64d2064d2064d200000,
    row 0xe0856e0856e085600000 0x7189071890718900000,
    row 0x7048b7048b7048b00000 0x3b1403b1403b1400000,
    row 0x3c1153c1153c11500000 0x1e2a01e2a01e2a00000,
    row 0x5427c5427c5427c00000 0xa8d00a8d00a8d0000000,
    row 0x2872e2872e2872e00000 0xd1880d1880d188000000,
    row 0x90b8790b8790b8700000 0x6b0406b0406b04000000,
    row 0x491d3491d3491d300000 0xb6020b6020b602000000,
    row 0xa20f9a20f9a20f900000 0x5c6005c6005c60000000,
    row 0x8541c8541c8541c00000 0x1aa611aa611aa6100000,
    row 0xe80e0e80e0e80e00000 0x31730317303173000000,
    row 0x13407134071340700000 0x64b8864b8864b8800000,
    row 0x25813258132581300000 0xc25c4c25c4c25c400000,
    row 0x42c1942c1942c1900000 0x8d0e28d0e28d0e200000,
    row 0xe7343080b000000e7343 0x80b0e734300000080b0,
    row 0x739a68024100000739a6 0x80241739a60000080241,
    row 0x39ecc401220000039ecc 0x4012239ecc0000040122,
    row 0x9cd7820284000009cd78 0x202849cd780000020284,
    row 0xce6b11014800000ce6b1 0x10148ce6b10000010148,
    row 0x4c659a21a0000004c65 0x9a21a04c65000009a21a,
    row 0x64d2c902d00000064d2 0xc902d064d200000c902d,
    row 0x7189e08560000007189 0xe08560718900000e0856,
    row 0x3b147048b0000003b14 0x7048b03b14000007048b,
    row 0x1e2a3c1150000001e2a 0x3c11501e2a000003c115,
    row 0xa8d005427c00000a8d00 0x5427ca8d00000005427c,
    row 0xd18802872e00000d1880 0x2872ed1880000002872e,
    row 0x6b04090b87000006b040 0x90b876b0400000090b87,
    row 0xb6020491d300000b6020 0x491d3b602000000491d3,
    row 0x5c600a20f9000005c600 0xa20f95c60000000a20f9,
    row 0x1aa618541c000001aa61 0x8541c1aa61000008541c,
    row 0x317300e80e0000031730 0xe80e31730000000e80e,
    row 0x64b88134070000064b88 0x1340764b880000013407,
    row 0xc25c42581300000c25c4 0x25813c25c40000025813,
    row 0x8d0e242c19000008d0e2 0x42c198d0e20000042c19,
    row 0x80b000000e7343e7343 0xe734300000080b0080b0,
    row 0x8024100000739a6739a6 0x739a6000008024180241,
    row 0x401220000039ecc39ecc 0x39ecc000004012240122,
    row 0x20284000009cd789cd78 0x9cd78000002028420284,
    row 0x1014800000ce6b1ce6b1 0xce6b1000001014810148,
    row 0x9a21a0000004c6504c65 0x4c65000009a21a9a21a,
    row 0xc902d00000064d2064d2 0x64d200000c902dc902d,
    row 0xe0856000000718907189 0x718900000e0856e0856,
    row 0x7048b0000003b1403b14 0x3b14000007048b7048b,
    row 0x3c1150000001e2a01e2a 0x1e2a000003c1153c115,
    row 0x5427c00000a8d00a8d00 0xa8d00000005427c5427c,
    row 0x2872e00000d1880d1880 0xd1880000002872e2872e,
    row 0x90b87000006b0406b040 0x6b0400000090b8790b87,
    row 0x491d300000b6020b6020 0xb602000000491d3491d3,
    row 0xa20f9000005c6005c600 0x5c60000000a20f9a20f9,
    row 0x8541c000001aa611aa61 0x1aa61000008541c8541c,
    row 0xe80e000003173031730 0x31730000000e80e0e80e,
    row 0x134070000064b8864b88 0x64b88000001340713407,
    row 0x2581300000c25c4c25c4 0xc25c4000002581325813,
    row 0x42c19000008d0e28d0e2 0x8d0e20000042c1942c19,
    row 0xe7343080b0e7343 0x80b0e7343080b0,
    row 0x739a680241739a6 0x80241739a680241,
    row 0x39ecc4012239ecc 0x4012239ecc40122,
    row 0x9cd78202849cd78 0x202849cd7820284,
    row 0xce6b110148ce6b1 0x10148ce6b110148,
    row 0x4c659a21a04c65 0x9a21a04c659a21a,
    row 0x64d2c902d064d2 0xc902d064d2c902d,
    row 0x7189e085607189 0xe085607189e0856,
    row 0x3b147048b03b14 0x7048b03b147048b,
    row 0x1e2a3c11501e2a 0x3c11501e2a3c115,
    row 0xa8d005427ca8d00 0x5427ca8d005427c,
    row 0xd18802872ed1880 0x2872ed18802872e,
    row 0x6b04090b876b040 0x90b876b04090b87,
    row 0xb6020491d3b6020 0x491d3b6020491d3,
    row 0x5c600a20f95c600 0xa20f95c600a20f9,
    row 0x1aa618541c1aa61 0x8541c1aa618541c,
    row 0x317300e80e31730 0xe80e317300e80e,
    row 0x64b881340764b88 0x1340764b8813407,
    row 0xc25c425813c25c4 0x25813c25c425813,
    row 0x8d0e242c198d0e2 0x42c198d0e242c19] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_45 : ∃ W, IsWeighingMatrix (n := 84) 45 W :=
  of_rows 84 45 (rotating_rows 21 #[
    (0x282d028e3ad704cc4402, 0x4804009100420e1300140, 1),
    (0x401121682818880410709, 0x38e28004026002816b826, 2),
    (0xb20eb3110080201224401, 0x48704400500b41400a38e, 4),
    (0x62201243820e38a090080, 0x800a0590759004480505a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_45 : ∃ W, IsWeighingMatrix (n := 88) 45 W :=
  of_rows 88 45 (rotating_rows 22 #[
    (0xbc321004186a011229a318, 0x40ac02c0053004100460, 1),
    (0x1a024261ea68c614c010, 0x30c101a810040118280448, 2),
    (0x89100a9a3186a040002c00, 0x401950046090987804186, 4),
    (0xa68c601006530c1000102b, 0x40118224402001a02f0c84, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_45 : ∃ W, IsWeighingMatrix (n := 92) 45 W :=
  of_rows 92 45 (rotating_rows 23 #[
    (0x6028a9180d941d94c01410, 0xa000086304b0003044220, 1),
    (0x418c20a280c200a08160006, 0x360312000a0022110283b29, 2),
    (0x4a6e0b005040001400218c1, 0x30003411088145018246036, 4),
    (0x802820600068d80c4805000, 0x8844094dc1506308030145, 8)]) (by decide) (by decide +kernel)

theorem weight45 (m : ℕ) (hw : 45 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 45 W := by
  apply of_interval 12 45 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W48_45
  · exact W52_45
  · exact W56_45
  · exact W60_45
  · exact W64_45
  · exact W68_45
  · exact W72_45
  · exact W76_45
  · exact W80_45
  · exact W84_45
  · exact W88_45
  · exact W92_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_46 : ∃ W, IsWeighingMatrix (n := 48) 46 W :=
  of_rows 48 46 #[
    row 0xfffffefffffe 0x0,
    row 0xa66bc0a66bc 0xf59941f59941,
    row 0x14cd7814cd78 0xeb3283eb3283,
    row 0x299af0299af0 0xd66507d66507,
    row 0x5335e05335e0 0xacca0facca0f,
    row 0xa66bc0a66bc0 0x59941f59941f,
    row 0x4cd7824cd782 0xb3283db3283d,
    row 0x99af0499af04 0x66507b66507b,
    row 0x335e0a335e0a 0xcca0f5cca0f5,
    row 0x66bc1466bc14 0x9941eb9941eb,
    row 0xcd7828cd7828 0x3283d73283d7,
    row 0x9af0529af052 0x6507ad6507ad,
    row 0x35e0a635e0a6 0xca0f59ca0f59,
    row 0x6bc14c6bc14c 0x941eb3941eb3,
    row 0xd78298d78298 0x283d67283d67,
    row 0xaf0532af0532 0x507acd507acd,
    row 0x5e0a665e0a66 0xa0f599a0f599,
    row 0xbc14ccbc14cc 0x41eb3341eb33,
    row 0x78299a78299a 0x83d66583d665,
    row 0xf05334f05334 0x7accb07accb,
    row 0xe0a66ae0a66a 0xf59950f5995,
    row 0xc14cd6c14cd6 0x1eb3291eb329,
    row 0x8299ae8299ae 0x3d66513d6651,
    row 0x5335e05335e 0x7acca17acca1,
    row 0xfffffe 0xfffffe000000,
    row 0xf599410a66bc 0xa66bcf59941,
    row 0xeb328314cd78 0x14cd78eb3283,
    row 0xd66507299af0 0x299af0d66507,
    row 0xacca0f5335e0 0x5335e0acca0f,
    row 0x59941fa66bc0 0xa66bc059941f,
    row 0xb3283d4cd782 0x4cd782b3283d,
    row 0x66507b99af04 0x99af0466507b,
    row 0xcca0f5335e0a 0x335e0acca0f5,
    row 0x9941eb66bc14 0x66bc149941eb,
    row 0x3283d7cd7828 0xcd78283283d7,
    row 0x6507ad9af052 0x9af0526507ad,
    row 0xca0f5935e0a6 0x35e0a6ca0f59,
    row 0x941eb36bc14c 0x6bc14c941eb3,
    row 0x283d67d78298 0xd78298283d67,
    row 0x507acdaf0532 0xaf0532507acd,
    row 0xa0f5995e0a66 0x5e0a66a0f599,
    row 0x41eb33bc14cc 0xbc14cc41eb33,
    row 0x83d66578299a 0x78299a83d665,
    row 0x7accbf05334 0xf0533407accb,
    row 0xf5995e0a66a 0xe0a66a0f5995,
    row 0x1eb329c14cd6 0xc14cd61eb329,
    row 0x3d66518299ae 0x8299ae3d6651,
    row 0x7acca105335e 0x5335e7acca1] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_46 : ∃ W, IsWeighingMatrix (n := 52) 46 W :=
  of_rows 52 46 (rotating_rows 13 #[
    (0x767e1bd6121d3, 0x8881e4282ca2c, 1),
    (0x4f3cdc3a7416, 0xfb0c221458b09, 2),
    (0x486874e110790, 0xb4128b1e6f86f, 4),
    (0xe9da0bec3110, 0x516243413cecf, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_46 : ∃ W, IsWeighingMatrix (n := 56) 46 W :=
  of_rows 56 46 #[
    row 0xd4b9d1dd4b9d1d 0x21060622106062,
    row 0x6a5ceba6a5ceba 0x11810451181045,
    row 0xb52e774b52e774 0x8c080b08c080b,
    row 0x5b953e95b953e9 0x4604160460416,
    row 0xadca9d3adca9d3 0x23022c023022c,
    row 0x56e74a756e74a7 0x80181588018158,
    row 0xab73a4eab73a4e 0x400c0b1400c0b1,
    row 0xc154ec0c154ec0 0x3a0b13a3a0b13a,
    row 0x61a9d2061a9d20 0x9c0629d9c0629d,
    row 0x30d7a1030d7a10 0x4f005ce4f005ce,
    row 0x196b488196b488 0xa680b27a680b27,
    row 0xcb69840cb6984 0xd241653d241653,
    row 0x7593820759382 0xe822c69e822c69,
    row 0x82ae70182ae701 0x74118f474118f4,
    row 0x2e741412e74141 0x818aaae818aaae,
    row 0x96e80e096e80e0 0x41175174117517,
    row 0xcbd2030cbd2030 0x202dacb202dacb,
    row 0xe5a5018e5a5018 0x105ad65105ad65,
    row 0x734c80c734c80c 0x8b16f208b16f2,
    row 0xb89c406b89c406 0x562b390562b39,
    row 0x5d382035d38203 0x2c55dc02c55dc,
    row 0x3b00e903b00e90 0xc45f06ac45f06a,
    row 0x74827087482708 0x8b2d8358b2d835,
    row 0xe841384e841384 0x1794c5a1794c5a,
    row 0xd222982d222982 0x2dc862d2dc862d,
    row 0xa613481a613481 0x58e435658e4356,
    row 0x4e0ba404e0ba40 0xb1701abb1701ab,
    row 0x9c05d209c05d20 0x62ba0d562ba0d5,
    row 0x2106062d4b9d1d 0xd4b9d1d2106062,
    row 0x11810456a5ceba 0x6a5ceba1181045,
    row 0x8c080bb52e774 0xb52e77408c080b,
    row 0x4604165b953e9 0x5b953e90460416,
    row 0x23022cadca9d3 0xadca9d3023022c,
    row 0x801815856e74a7 0x56e74a78018158,
    row 0x400c0b1ab73a4e 0xab73a4e400c0b1,
    row 0x3a0b13ac154ec0 0xc154ec03a0b13a,
    row 0x9c0629d61a9d20 0x61a9d209c0629d,
    row 0x4f005ce30d7a10 0x30d7a104f005ce,
    row 0xa680b27196b488 0x196b488a680b27,
    row 0xd2416530cb6984 0xcb6984d241653,
    row 0xe822c690759382 0x759382e822c69,
    row 0x74118f482ae701 0x82ae70174118f4,
    row 0x818aaae2e74141 0x2e74141818aaae,
    row 0x411751796e80e0 0x96e80e04117517,
    row 0x202dacbcbd2030 0xcbd2030202dacb,
    row 0x105ad65e5a5018 0xe5a5018105ad65,
    row 0x8b16f2734c80c 0x734c80c08b16f2,
    row 0x562b39b89c406 0xb89c4060562b39,
    row 0x2c55dc5d38203 0x5d3820302c55dc,
    row 0xc45f06a3b00e90 0x3b00e90c45f06a,
    row 0x8b2d8357482708 0x74827088b2d835,
    row 0x1794c5ae841384 0xe8413841794c5a,
    row 0x2dc862dd222982 0xd2229822dc862d,
    row 0x58e4356a613481 0xa61348158e4356,
    row 0xb1701ab4e0ba40 0x4e0ba40b1701ab,
    row 0x62ba0d59c05d20 0x9c05d2062ba0d5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_46 : ∃ W, IsWeighingMatrix (n := 60) 46 W :=
  of_rows 60 46 (rotating_rows 15 #[
    (0xa552acef027b124, 0x58ac4300e980600, 1),
    (0x18595498921d30, 0x6e6a6a34300604f, 2),
    (0xf902c490d4690c0, 0x65c18032a92b3b, 4),
    (0x62480cb9b9aac56, 0xc01f20406152a9, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_46 : ∃ W, IsWeighingMatrix (n := 64) 46 W :=
  of_rows 64 46 #[
    row 0x3847956e3847956e 0x4020689040206890,
    row 0x1ca3cadc1ca3cadc 0x2010342120103421,
    row 0xed165b90ed165b9 0x10081a4210081a42,
    row 0x7e8b27307e8b273 0x8040d8408040d84,
    row 0x837459e6837459e6 0x402860904028609,
    row 0xc13aaccdc13aaccd 0x201431202014312,
    row 0xe01d569be01d569b 0x180a1240180a124,
    row 0x708e2b37708e2b37 0x8040d0488040d048,
    row 0x20e6e68020e6e68 0x7101909571019095,
    row 0x107dc340107dc34 0xb88021cab88021ca,
    row 0x8083b91a8083b91a 0x5c4042655c404265,
    row 0x40c1730d40c1730d 0x2e2084b22e2084b2,
    row 0x20e0e68620e0e686 0x1710095917100959,
    row 0x1070cd431070cd43 0x8b0812ac8b0812ac,
    row 0x8389ba108389ba1 0xc5042456c5042456,
    row 0x41c37d0041c37d0 0xe202482be202482b,
    row 0xd46e0120d46e0120 0xb900e470b900e47,
    row 0x6adc80106adc8010 0x852107a3852107a3,
    row 0x35b9400835b94008 0xc24283d1c24283d1,
    row 0x9a7320049a732004 0x6184c1e86184c1e8,
    row 0x4de610024de61002 0xb009e074b009e074,
    row 0xa6cd0801a6cd0801 0x5812703a5812703a,
    row 0x539b0480539b0480 0x2c24381d2c24381d,
    row 0xa9370240a9370240 0x16481c8e16481c8e,
    row 0x6e0b71406e0b7140 0x90d4023890d40238,
    row 0xdc85b820dc85b820 0x216a011c216a011c,
    row 0xb9c25c10b9c25c10 0x4235800e4235800e,
    row 0x73612e0873612e08 0x849a4007849a4007,
    row 0xe6b01704e6b01704 0x94d2083094d2083,
    row 0xcd588b02cd588b02 0x12a610c112a610c1,
    row 0x9b2cc5019b2cc501 0x245308e0245308e0,
    row 0x3716e2803716e280 0x48a9047048a90470,
    row 0x402068903847956e 0x3847956e40206890,
    row 0x201034211ca3cadc 0x1ca3cadc20103421,
    row 0x10081a420ed165b9 0xed165b910081a42,
    row 0x8040d8407e8b273 0x7e8b27308040d84,
    row 0x4028609837459e6 0x837459e604028609,
    row 0x2014312c13aaccd 0xc13aaccd02014312,
    row 0x180a124e01d569b 0xe01d569b0180a124,
    row 0x8040d048708e2b37 0x708e2b378040d048,
    row 0x71019095020e6e68 0x20e6e6871019095,
    row 0xb88021ca0107dc34 0x107dc34b88021ca,
    row 0x5c4042658083b91a 0x8083b91a5c404265,
    row 0x2e2084b240c1730d 0x40c1730d2e2084b2,
    row 0x1710095920e0e686 0x20e0e68617100959,
    row 0x8b0812ac1070cd43 0x1070cd438b0812ac,
    row 0xc504245608389ba1 0x8389ba1c5042456,
    row 0xe202482b041c37d0 0x41c37d0e202482b,
    row 0xb900e47d46e0120 0xd46e01200b900e47,
    row 0x852107a36adc8010 0x6adc8010852107a3,
    row 0xc24283d135b94008 0x35b94008c24283d1,
    row 0x6184c1e89a732004 0x9a7320046184c1e8,
    row 0xb009e0744de61002 0x4de61002b009e074,
    row 0x5812703aa6cd0801 0xa6cd08015812703a,
    row 0x2c24381d539b0480 0x539b04802c24381d,
    row 0x16481c8ea9370240 0xa937024016481c8e,
    row 0x90d402386e0b7140 0x6e0b714090d40238,
    row 0x216a011cdc85b820 0xdc85b820216a011c,
    row 0x4235800eb9c25c10 0xb9c25c104235800e,
    row 0x849a400773612e08 0x73612e08849a4007,
    row 0x94d2083e6b01704 0xe6b01704094d2083,
    row 0x12a610c1cd588b02 0xcd588b0212a610c1,
    row 0x245308e09b2cc501 0x9b2cc501245308e0,
    row 0x48a904703716e280 0x3716e28048a90470] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_46 : ∃ W, IsWeighingMatrix (n := 68) 46 W :=
  of_rows 68 46 (rotating_rows 17 #[
    (0x8410173d498fd2c15, 0x30006882a44028268, 1),
    (0xa822c1042582b2201, 0x579d0001904d04c7e, 2),
    (0x3f194b054000da20a, 0xc022209a208205cf5, 4),
    (0x960ae01115e746000, 0x41341f8caa08b0820, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_46 : ∃ W, IsWeighingMatrix (n := 72) 46 W :=
  of_rows 72 46 #[
    row 0x9ec39282c9ec39282c 0x610060102610060102,
    row 0xcf21c9458cf21c9458 0x30c01000530c010005,
    row 0x67d0c4ab067d0c4ab0 0x98200800a98200800a,
    row 0xb3e862560b3e862560 0x4c10040144c1004014,
    row 0xd9f4112c1d9f4112c1 0x260802028260802028,
    row 0xecba28982ecba28982 0x130401050130401050,
    row 0xf61d14505f61d14505 0x982008a00982008a0,
    row 0x7b0e8a20b7b0e8a20b 0x848100540848100540,
    row 0x3d87650163d8765016 0xc20080281c20080281,
    row 0x406f05900406f05900 0xb810e0494b810e0494,
    row 0x20378b08020378b080 0x5c4840a4a5c4840a4a,
    row 0x101bd6040101bd6040 0x2e64014252e6401425,
    row 0x84dec020084dec020 0x173202912173202912,
    row 0x466d82100466d8210 0xb99050890b9905089,
    row 0x27370408027370408 0x858c8a144858c8a144,
    row 0x179a0a040179a0a04 0xc286540a2c286540a2,
    row 0xbcc160200bcc1602 0xe14328051e14328051,
    row 0x805e42c01805e42c01 0x70a19032870a190328,
    row 0x148b08601148b08601 0x8040b790e8040b790e,
    row 0x8a16243008a1624300 0x40015bc8740015bc87,
    row 0x452c32080452c32080 0x20028df4320028df43,
    row 0x22d81904022d819040 0x100526fa1100526fa1,
    row 0x91304c82091304c820 0x80a337d0080a337d0,
    row 0x48e08641048e086410 0x41439ae8041439ae8,
    row 0xa44143208a44143208 0x2283cc7402283cc74,
    row 0x5202e18045202e1804 0x1501e63a01501e63a,
    row 0x290590c02290590c02 0xa06f21d00a06f21d,
    row 0x16402e0c216402e0c2 0x810a5013d810a5013d,
    row 0x2c20170612c2017061 0x2c50819e02c50819e,
    row 0x58100b93058100b930 0x522840cf0522840cf,
    row 0xb00805c98b00805c98 0xa11421670a1142167,
    row 0x608402e4c608402e4c 0x1448811b31448811b3,
    row 0xc10221626c10221626 0x2824409d92824409d9,
    row 0x828130a13828130a13 0x5052005ec5052005ec,
    row 0x580b85090580b8509 0xa029002f6a029002f6,
    row 0xb005c3840b005c384 0x4094a007b4094a007b,
    row 0x6100601029ec39282c 0x9ec39282c610060102,
    row 0x30c010005cf21c9458 0xcf21c945830c010005,
    row 0x98200800a67d0c4ab0 0x67d0c4ab098200800a,
    row 0x4c1004014b3e862560 0xb3e8625604c1004014,
    row 0x260802028d9f4112c1 0xd9f4112c1260802028,
    row 0x130401050ecba28982 0xecba28982130401050,
    row 0x982008a0f61d14505 0xf61d145050982008a0,
    row 0x8481005407b0e8a20b 0x7b0e8a20b848100540,
    row 0xc200802813d8765016 0x3d8765016c20080281,
    row 0xb810e0494406f05900 0x406f05900b810e0494,
    row 0x5c4840a4a20378b080 0x20378b0805c4840a4a,
    row 0x2e6401425101bd6040 0x101bd60402e6401425,
    row 0x173202912084dec020 0x84dec020173202912,
    row 0xb99050890466d8210 0x466d82100b9905089,
    row 0x858c8a144027370408 0x27370408858c8a144,
    row 0xc286540a20179a0a04 0x179a0a04c286540a2,
    row 0xe1432805100bcc1602 0xbcc1602e14328051,
    row 0x70a190328805e42c01 0x805e42c0170a190328,
    row 0x8040b790e148b08601 0x148b086018040b790e,
    row 0x40015bc878a1624300 0x8a162430040015bc87,
    row 0x20028df43452c32080 0x452c3208020028df43,
    row 0x100526fa122d819040 0x22d819040100526fa1,
    row 0x80a337d091304c820 0x91304c820080a337d0,
    row 0x41439ae848e086410 0x48e086410041439ae8,
    row 0x2283cc74a44143208 0xa4414320802283cc74,
    row 0x1501e63a5202e1804 0x5202e180401501e63a,
    row 0xa06f21d290590c02 0x290590c0200a06f21d,
    row 0x810a5013d16402e0c2 0x16402e0c2810a5013d,
    row 0x2c50819e2c2017061 0x2c201706102c50819e,
    row 0x522840cf58100b930 0x58100b9300522840cf,
    row 0xa1142167b00805c98 0xb00805c980a1142167,
    row 0x1448811b3608402e4c 0x608402e4c1448811b3,
    row 0x2824409d9c10221626 0xc102216262824409d9,
    row 0x5052005ec828130a13 0x828130a135052005ec,
    row 0xa029002f60580b8509 0x580b8509a029002f6,
    row 0x4094a007b0b005c384 0xb005c3844094a007b] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_46 : ∃ W, IsWeighingMatrix (n := 76) 46 W :=
  of_rows 76 46 (rotating_rows 19 #[
    (0x22e00ce1b68d9819910, 0x5004521c401004a0281, 1),
    (0x8470800e88cc8802009, 0x5b0e6440150140d1b30, 2),
    (0x866c4664408802c8710, 0x4802080a0401d13386d, 4),
    (0x33220900416c39a8022, 0x405030cd8a11c211700, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_46 : ∃ W, IsWeighingMatrix (n := 80) 46 W :=
  of_rows 80 46 #[
    row 0x904ae5c08d904ae5c08d 0x210826020021082602,
    row 0xc80572e11ac80572e11a 0x108c100500108c1005,
    row 0x6422b172346422b17234 0x846080a000846080a,
    row 0x323150b869323150b869 0x42304140004230414,
    row 0x1938a05cd21938a05cd2 0x21980280002198028,
    row 0xc9c582da40c9c582da4 0x2104c050002104c050,
    row 0x66e2c1748066e2c1748 0x108260a000108260a0,
    row 0x83171e0a9183171e0a91 0x84131400008413140,
    row 0x41ab87052341ab870523 0x4209a800004209a80,
    row 0x20d5cb824620d5cb8246 0x2104d010002104d01,
    row 0x84304236098430423609 0x3a800809703a80080970,
    row 0x4218246b044218246b04 0x1d400014b81d400014b8,
    row 0x210c18d182210c18d182 0x8e8000285c8e8000285c,
    row 0x10a601a4c110a601a4c1 0x474000502e474000502e,
    row 0x853034a600853034a60 0xa38000a017a38000a017,
    row 0x84098691308409869130 0x51c001420b51c001420b,
    row 0x4204cd20984204cd2098 0xa8c0028305a8c0028305,
    row 0x21026a444c21026a444c 0xd440050382d440050382,
    row 0x1081348c261081348c26 0xea000a01c1ea000a01c1,
    row 0x8609918130860991813 0x75000406e075000406e0,
    row 0x748d002100748d00210 0xc8202c10aec8202c10ae,
    row 0x8391a001088391a00108 0x64005608576400560857,
    row 0x41e340008441e3400084 0x3200a3062b3200a3062b,
    row 0xa0c6900042a0c6900042 0x19014983151901498315,
    row 0xd04d200021d04d200021 0xc8284c38a0c8284c38a,
    row 0xe81a400210e81a400210 0x6450261c506450261c5,
    row 0x74348001087434800108 0x830a0132e2830a0132e2,
    row 0x3a291000843a29100084 0x41940099714194009971,
    row 0x1d123000421d12300042 0x20e8004eb820e8004eb8,
    row 0xea46000210ea4600021 0x905018255c905018255c,
    row 0x237203a800237203a800 0x8081d842418081d84241,
    row 0x469901d400469901d400 0x160e423200160e42320,
    row 0x8d0c88e8008d0c88e800 0x2907211900290721190,
    row 0x1a464474001a46447400 0x5283108c805283108c8,
    row 0x34832a380034832a3800 0xa341084640a34108464,
    row 0x6901951c006901951c00 0x143a084032143a084032,
    row 0xd220ca8c00d220ca8c00 0x281d042019281d042019,
    row 0xa4506d4400a4506d4400 0x500e82120c500e82120c,
    row 0x48c83ea00048c83ea000 0xa007410906a007410906,
    row 0x91a417500091a4175000 0x4043a084834043a08483,
    row 0x21082602904ae5c08d 0x904ae5c08d0021082602,
    row 0x108c1005c80572e11a 0xc80572e11a00108c1005,
    row 0x846080a6422b17234 0x6422b17234000846080a,
    row 0x4230414323150b869 0x323150b8690004230414,
    row 0x21980281938a05cd2 0x1938a05cd20002198028,
    row 0x2104c0500c9c582da4 0xc9c582da4002104c050,
    row 0x108260a0066e2c1748 0x66e2c174800108260a0,
    row 0x841314083171e0a91 0x83171e0a910008413140,
    row 0x4209a8041ab870523 0x41ab8705230004209a80,
    row 0x2104d0120d5cb8246 0x20d5cb82460002104d01,
    row 0x3a800809708430423609 0x84304236093a80080970,
    row 0x1d400014b84218246b04 0x4218246b041d400014b8,
    row 0x8e8000285c210c18d182 0x210c18d1828e8000285c,
    row 0x474000502e10a601a4c1 0x10a601a4c1474000502e,
    row 0xa38000a0170853034a60 0x853034a60a38000a017,
    row 0x51c001420b8409869130 0x840986913051c001420b,
    row 0xa8c00283054204cd2098 0x4204cd2098a8c0028305,
    row 0xd44005038221026a444c 0x21026a444cd440050382,
    row 0xea000a01c11081348c26 0x1081348c26ea000a01c1,
    row 0x75000406e00860991813 0x86099181375000406e0,
    row 0xc8202c10ae0748d00210 0x748d00210c8202c10ae,
    row 0x64005608578391a00108 0x8391a001086400560857,
    row 0x3200a3062b41e3400084 0x41e34000843200a3062b,
    row 0x1901498315a0c6900042 0xa0c69000421901498315,
    row 0xc8284c38ad04d200021 0xd04d2000210c8284c38a,
    row 0x6450261c5e81a400210 0xe81a40021006450261c5,
    row 0x830a0132e27434800108 0x7434800108830a0132e2,
    row 0x41940099713a29100084 0x3a291000844194009971,
    row 0x20e8004eb81d12300042 0x1d1230004220e8004eb8,
    row 0x905018255c0ea4600021 0xea4600021905018255c,
    row 0x8081d84241237203a800 0x237203a8008081d84241,
    row 0x160e42320469901d400 0x469901d4000160e42320,
    row 0x2907211908d0c88e800 0x8d0c88e8000290721190,
    row 0x5283108c81a46447400 0x1a4644740005283108c8,
    row 0xa3410846434832a3800 0x34832a38000a34108464,
    row 0x143a0840326901951c00 0x6901951c00143a084032,
    row 0x281d042019d220ca8c00 0xd220ca8c00281d042019,
    row 0x500e82120ca4506d4400 0xa4506d4400500e82120c,
    row 0xa00741090648c83ea000 0x48c83ea000a007410906,
    row 0x4043a0848391a4175000 0x91a41750004043a08483] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_46 : ∃ W, IsWeighingMatrix (n := 84) 46 W :=
  of_rows 84 46 (rotating_rows 21 #[
    (0xc31c0356e2004882e4035, 0xc0040a90d90004418200, 1),
    (0x3612a407185c806a80022, 0x8ed58400603040002441, 2),
    (0x411203900d4200302a436, 0x22000860802038c2d5b88, 4),
    (0x7201a91000423b5618008, 0xc100208900d84a986380, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_46 : ∃ W, IsWeighingMatrix (n := 88) 46 W :=
  of_rows 88 46 #[
    row 0x902635f5001902635f5001 0x58020a8000058020a800,
    row 0xc81318fa802c81318fa802 0x2c0305000002c0305000,
    row 0x64098e7d00464098e7d004 0x8006018280080060182800,
    row 0x3214c53e8083214c53e808 0x400302c1000400302c1000,
    row 0x191a629f010191a629f010 0x2001816080020018160800,
    row 0xc8d314f8200c8d314f820 0x1000c2b00001000c2b0000,
    row 0x6469aa784006469aa7840 0x800615800008006158000,
    row 0x3234f5388003234f53880 0x40030ac000040030ac000,
    row 0x8191a7a99008191a7a9900 0x200185600002001856000,
    row 0x40d8d3d4a0040d8d3d4a00 0x1000c2b00001000c2b000,
    row 0x206c6bea400206c6bea400 0x90041580000900415800,
    row 0x80381000c1580381000c15 0x58c400003ea58c400003ea,
    row 0xc00c080160ac00c080160a 0x2c6200001f52c6200001f5,
    row 0x6006040230560060402305 0x962100004fa962100004fa,
    row 0x3013000458230130004582 0xcb00800027dcb00800027d,
    row 0x180980082c1180980082c1 0x6580400053e6580400053e,
    row 0xc04c0105600c04c010560 0x32c0200029f32c0200029f,
    row 0x60260202b0060260202b0 0x1960100054f1960100054f,
    row 0x301304015803013040158 0x8ca008006a78ca008006a7,
    row 0x18098800ac018098800ac 0xc6400400753c6400400753,
    row 0xc04d0005600c04d00056 0x633000007a9633000007a9,
    row 0x70260002b0070260002b 0xb18800007d4b18800007d4,
    row 0x2be004806002be00480600 0xd400030218dd400030218d,
    row 0x95e0084030095e00840300 0x6a0001814c66a0001814c6,
    row 0xcae01020180cae01020180 0x350000c0a63350000c0a63,
    row 0xe56020100c0e56020100c0 0x1a8002605311a800260531,
    row 0xf2a04008060f2a04008060 0xd4001306980d400130698,
    row 0xf9408004030f9408004030 0x6a0009834c06a0009834c,
    row 0x7ca100020187ca10002018 0x8340004c1a68340004c1a6,
    row 0xbe42000100cbe42000100c 0x41a000260d341a000260d3,
    row 0x5f2400008065f240000806 0xa0c00013469a0c00013469,
    row 0xaf880200003af880200003 0x50600009e3450600009e34,
    row 0x57d0010040157d00100401 0xa8200204b1aa8200204b1a,
    row 0x3a8163002003a8163002 0x57e00c8100057e00c81,
    row 0x4d40b1801004d40b1801 0x12bf006400012bf00640,
    row 0x86a258c000086a258c00 0x195d8032000195d80320,
    row 0x103532c2000103532c200 0x1cacc0190001cacc0190,
    row 0x201a9961000201a996100 0x1e54600c8001e54600c8,
    row 0x400d4cb0800400d4cb080 0x1f2830064001f2830064,
    row 0x810686584008106865840 0xf9418032000f9418032,
    row 0x1008363282010083632820 0x17c80c0190017c80c019,
    row 0x20141b1901020141b19010 0xbe40640c000be40640c,
    row 0x400a0d8c808400a0d8c808 0x15f0032060015f003206,
    row 0x801506c6004801506c6004 0xaf801903000af801903,
    row 0x58020a800902635f5001 0x902635f50010058020a800,
    row 0x2c0305000c81318fa802 0xc81318fa802002c0305000,
    row 0x8006018280064098e7d004 0x64098e7d00480060182800,
    row 0x400302c10003214c53e808 0x3214c53e808400302c1000,
    row 0x20018160800191a629f010 0x191a629f01020018160800,
    row 0x1000c2b00000c8d314f820 0xc8d314f8201000c2b0000,
    row 0x800615800006469aa7840 0x6469aa784008006158000,
    row 0x40030ac00003234f53880 0x3234f53880040030ac000,
    row 0x20018560008191a7a9900 0x8191a7a990002001856000,
    row 0x1000c2b00040d8d3d4a00 0x40d8d3d4a0001000c2b000,
    row 0x900415800206c6bea400 0x206c6bea40000900415800,
    row 0x58c400003ea80381000c15 0x80381000c1558c400003ea,
    row 0x2c6200001f5c00c080160a 0xc00c080160a2c6200001f5,
    row 0x962100004fa60060402305 0x60060402305962100004fa,
    row 0xcb00800027d30130004582 0x30130004582cb00800027d,
    row 0x6580400053e180980082c1 0x180980082c16580400053e,
    row 0x32c0200029f0c04c010560 0xc04c01056032c0200029f,
    row 0x1960100054f060260202b0 0x60260202b01960100054f,
    row 0x8ca008006a703013040158 0x30130401588ca008006a7,
    row 0xc6400400753018098800ac 0x18098800acc6400400753,
    row 0x633000007a900c04d00056 0xc04d00056633000007a9,
    row 0xb18800007d40070260002b 0x70260002bb18800007d4,
    row 0xd400030218d2be00480600 0x2be00480600d400030218d,
    row 0x6a0001814c695e00840300 0x95e008403006a0001814c6,
    row 0x350000c0a63cae01020180 0xcae01020180350000c0a63,
    row 0x1a800260531e56020100c0 0xe56020100c01a800260531,
    row 0xd400130698f2a04008060 0xf2a040080600d400130698,
    row 0x6a0009834cf9408004030 0xf940800403006a0009834c,
    row 0x8340004c1a67ca10002018 0x7ca100020188340004c1a6,
    row 0x41a000260d3be42000100c 0xbe42000100c41a000260d3,
    row 0xa0c000134695f240000806 0x5f240000806a0c00013469,
    row 0x50600009e34af880200003 0xaf88020000350600009e34,
    row 0xa8200204b1a57d00100401 0x57d00100401a8200204b1a,
    row 0x57e00c81003a8163002 0x3a816300200057e00c81,
    row 0x12bf00640004d40b1801 0x4d40b18010012bf00640,
    row 0x195d803200086a258c00 0x86a258c0000195d80320,
    row 0x1cacc01900103532c200 0x103532c200001cacc0190,
    row 0x1e54600c80201a996100 0x201a996100001e54600c8,
    row 0x1f28300640400d4cb080 0x400d4cb080001f2830064,
    row 0xf941803208106865840 0x8106865840000f9418032,
    row 0x17c80c01910083632820 0x100836328200017c80c019,
    row 0xbe40640c20141b19010 0x20141b19010000be40640c,
    row 0x15f003206400a0d8c808 0x400a0d8c8080015f003206,
    row 0xaf801903801506c6004 0x801506c6004000af801903] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_46 : ∃ W, IsWeighingMatrix (n := 92) 46 W :=
  of_rows 92 46 (rotating_rows 23 #[
    (0x92286c8ea00518805b50802, 0x440180000448e01024840c0, 1),
    (0x2440016c2891a84011c0204, 0x400ae20300464206023100b, 2),
    (0x680462d4200806008800112, 0x10201d210302d851223a801, 4),
    (0x6a1004204039002b8a200c0, 0x908180d008c491000491436, 8)]) (by decide) (by decide +kernel)

theorem weight46 (m : ℕ) (hw : 46 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 46 W := by
  apply of_interval 12 46 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W48_46
  · exact W52_46
  · exact W56_46
  · exact W60_46
  · exact W64_46
  · exact W68_46
  · exact W72_46
  · exact W76_46
  · exact W80_46
  · exact W84_46
  · exact W88_46
  · exact W92_46

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_47 : ∃ W, IsWeighingMatrix (n := 48) 47 W :=
  of_rows 48 47 #[
    row 0xfffffffffffe 0x0,
    row 0x86a364ea7bc 0xf795c9b15841,
    row 0x10d46c9d4f78 0xef2b9362b083,
    row 0x21a8d93a9ef0 0xde5726c56107,
    row 0x4351b2753de0 0xbcae4d8ac20f,
    row 0x86a364ea7bc0 0x795c9b15841f,
    row 0xd46c9d4f782 0xf2b9362b083d,
    row 0x1a8d93a9ef04 0xe5726c56107b,
    row 0x351b2753de08 0xcae4d8ac20f7,
    row 0x6a364ea7bc10 0x95c9b15841ef,
    row 0xd46c9d4f7820 0x2b9362b083df,
    row 0xa8d93a9ef042 0x5726c56107bd,
    row 0x51b2753de086 0xae4d8ac20f79,
    row 0xa364ea7bc10c 0x5c9b15841ef3,
    row 0x46c9d4f7821a 0xb9362b083de5,
    row 0x8d93a9ef0434 0x726c56107bcb,
    row 0x1b2753de086a 0xe4d8ac20f795,
    row 0x364ea7bc10d4 0xc9b15841ef2b,
    row 0x6c9d4f7821a8 0x9362b083de57,
    row 0xd93a9ef04350 0x26c56107bcaf,
    row 0xb2753de086a2 0x4d8ac20f795d,
    row 0x64ea7bc10d46 0x9b15841ef2b9,
    row 0xc9d4f7821a8c 0x362b083de573,
    row 0x93a9ef04351a 0x6c56107bcae5,
    row 0x2753de086a36 0xd8ac20f795c9,
    row 0x4ea7bc10d46c 0xb15841ef2b93,
    row 0x9d4f7821a8d8 0x62b083de5727,
    row 0x3a9ef04351b2 0xc56107bcae4d,
    row 0x753de086a364 0x8ac20f795c9b,
    row 0xea7bc10d46c8 0x15841ef2b937,
    row 0xd4f7821a8d92 0x2b083de5726d,
    row 0xa9ef04351b26 0x56107bcae4d9,
    row 0x53de086a364e 0xac20f795c9b1,
    row 0xa7bc10d46c9c 0x5841ef2b9363,
    row 0x4f7821a8d93a 0xb083de5726c5,
    row 0x9ef04351b274 0x6107bcae4d8b,
    row 0x3de086a364ea 0xc20f795c9b15,
    row 0x7bc10d46c9d4 0x841ef2b9362b,
    row 0xf7821a8d93a8 0x83de5726c57,
    row 0xef04351b2752 0x107bcae4d8ad,
    row 0xde086a364ea6 0x20f795c9b159,
    row 0xbc10d46c9d4e 0x41ef2b9362b1,
    row 0x7821a8d93a9e 0x83de5726c561,
    row 0xf04351b2753c 0x7bcae4d8ac3,
    row 0xe086a364ea7a 0xf795c9b1585,
    row 0xc10d46c9d4f6 0x1ef2b9362b09,
    row 0x821a8d93a9ee 0x3de5726c5611,
    row 0x4351b2753de 0x7bcae4d8ac21] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_47 : ∃ W, IsWeighingMatrix (n := 52) 47 W :=
  of_rows 52 47 (rotating_rows 13 #[
    (0xb3bf4ad3c4837, 0xc40b50c394c8, 1),
    (0x15a7b9906e61c, 0xea584629909e2, 2),
    (0x23ca0dc2302d4, 0x1c35323dcdd2b, 4),
    (0x41b8e1ba96188, 0xa6411e4569677, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_47 : ∃ W, IsWeighingMatrix (n := 56) 47 W :=
  of_rows 56 47 (rotating_rows 14 #[
    (0xcacaa13e4b85ef, 0x14340c81a47810, 1),
    (0x9829a917bc691, 0xe429614e04392e, 2),
    (0xba4c5ef58500c8, 0x44b3810a6a6a13, 4),
    (0x17bd12ce42850d, 0xe042e9309832b2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_47 : ∃ W, IsWeighingMatrix (n := 60) 47 W :=
  of_rows 60 47 (rotating_rows 15 #[
    (0x77e240938cab69c, 0x801c22007354922, 1),
    (0x888fddb4e0e6a, 0x120570024917195, 2),
    (0xd4c6da72e000880, 0x2b3924891fb9024, 4),
    (0x6d385670481400e, 0x9245a98c0223bf1, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_47 : ∃ W, IsWeighingMatrix (n := 64) 47 W :=
  of_rows 64 47 (rotating_rows 16 #[
    (0x691c94f89beb3200, 0x2e06b0564144080, 1),
    (0x506b1c4b32006414, 0x8f9403a040809beb, 2),
    (0xebec320003a06b05, 0x141340801c4b94f8, 4),
    (0x320014138f9402e0, 0x4080ebec506b691c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_47 : ∃ W, IsWeighingMatrix (n := 68) 47 W :=
  of_rows 68 47 (rotating_rows 17 #[
    (0x25d5904498ea0b9e8, 0x90080019250034617, 1),
    (0x13003574973d12801, 0x2441420128c2ec750, 2),
    (0x571ae7a210080064, 0xc00a5185daba44112, 4),
    (0x5cf46005091052010, 0xa30b82b8c4c004bab, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_47 : ∃ W, IsWeighingMatrix (n := 72) 47 W :=
  of_rows 72 47 (rotating_rows 18 #[
    (0x29656018836298b3e8, 0xc49a00c10c00014807, 1),
    (0x4181534a2cfa30000, 0x88c022c915201cd8a6, 2),
    (0x328d8b3e88b2440c10, 0x80005480754d2a0188, 4),
    (0x2cfa2000188c031268, 0x5201cca3604180a595, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_47 : ∃ W, IsWeighingMatrix (n := 76) 47 W :=
  of_rows 76 47 (rotating_rows 19 #[
    (0x6f340f51ec00a881909, 0x90c190ae10810044000, 1),
    (0x90ea0059ec0c8490200, 0x6f15f30612200000151, 2),
    (0x454000642660c242b84, 0x205100000b3dbd47b, 4),
    (0x321200409bc57c860c, 0x880008a80243a8379a0, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_47 : ∃ W, IsWeighingMatrix (n := 80) 47 W :=
  of_rows 80 47 (rotating_rows 20 #[
    (0x1914e1fb490052866a0, 0x140881c0490028031109, 1),
    (0x4901c144c0866a000280, 0x96fc3088143110990052, 2),
    (0xa5004866a0088141c049, 0xa0031109144c0e1fb4, 4),
    (0x866a000a0096fc314088, 0x31109a50044901c01914, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_47 : ∃ W, IsWeighingMatrix (n := 84) 47 W :=
  of_rows 84 47 (rotating_rows 21 #[
    (0x86c44831804a5a88b3704, 0x6028820000a020110c05a, 1),
    (0x20000e446c166e0901008, 0x4031802280e180b452d44, 2),
    (0x115a52cdc101140680002, 0x8804043016b223600c601, 4),
    (0x59b8244020100c60c0510, 0x8602d08ad28800030d889, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_47 : ∃ W, IsWeighingMatrix (n := 88) 47 W :=
  of_rows 88 47 (rotating_rows 22 #[
    (0x943311400f01489018a47d, 0x2800e22040000260061a02, 1),
    (0x801022466146291f400980, 0x780143800a18680852240, 2),
    (0x122518a47d0e002a20400, 0xc80061a02919851400f0, 4),
    (0x6291f403200078014a0038, 0x1868080489480102250cc4, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_47 : ∃ W, IsWeighingMatrix (n := 92) 47 W :=
  of_rows 92 47 (rotating_rows 23 #[
    (0x264612b8f88800284441a1a, 0x300542037004000280124, 1),
    (0x9d808490c4ca20d0d008000, 0x223e3a40180140092000508, 2),
    (0x85001106868803005080dc, 0x80a00491218992e3e22, 4),
    (0x88343400010088f8e801802, 0x50024810a00276021132309, 8)]) (by decide) (by decide +kernel)

theorem weight47 (m : ℕ) (hw : 47 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 47 W := by
  apply of_interval 12 47 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W48_47
  · exact W52_47
  · exact W56_47
  · exact W60_47
  · exact W64_47
  · exact W68_47
  · exact W72_47
  · exact W76_47
  · exact W80_47
  · exact W84_47
  · exact W88_47
  · exact W92_47

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W48_48 : ∃ W, IsWeighingMatrix (n := 48) 48 W :=
  of_rows 48 48 #[
    row 0xffffffffffff 0x0,
    row 0x476476476476 0xb89b89b89b89,
    row 0x8ec8ec8ec8ec 0x713713713713,
    row 0x1da1da1da1da 0xe25e25e25e25,
    row 0x3b43b43b43b4 0xc4bc4bc4bc4b,
    row 0x768768768768 0x897897897897,
    row 0xed0ed0ed0ed0 0x12f12f12f12f,
    row 0xda2da2da2da2 0x25d25d25d25d,
    row 0xb46b46b46b46 0x4b94b94b94b9,
    row 0x68e68e68e68e 0x971971971971,
    row 0xd1cd1cd1cd1c 0x2e32e32e32e3,
    row 0xa3aa3aa3aa3a 0x5c55c55c55c5,
    row 0xfff000fff 0xfff000fff000,
    row 0xb89476b89476 0x476b89476b89,
    row 0x7138ec7138ec 0x8ec7138ec713,
    row 0xe251dae251da 0x1dae251dae25,
    row 0xc4b3b4c4b3b4 0x3b4c4b3b4c4b,
    row 0x897768897768 0x768897768897,
    row 0x12fed012fed0 0xed012fed012f,
    row 0x25dda225dda2 0xda225dda225d,
    row 0x4b9b464b9b46 0xb464b9b464b9,
    row 0x97168e97168e 0x68e97168e971,
    row 0x2e3d1c2e3d1c 0xd1c2e3d1c2e3,
    row 0x5c5a3a5c5a3a 0xa3a5c5a3a5c5,
    row 0xffffff 0xffffff000000,
    row 0xb89b89476476 0x476476b89b89,
    row 0x7137138ec8ec 0x8ec8ec713713,
    row 0xe25e251da1da 0x1da1dae25e25,
    row 0xc4bc4b3b43b4 0x3b43b4c4bc4b,
    row 0x897897768768 0x768768897897,
    row 0x12f12fed0ed0 0xed0ed012f12f,
    row 0x25d25dda2da2 0xda2da225d25d,
    row 0x4b94b9b46b46 0xb46b464b94b9,
    row 0x97197168e68e 0x68e68e971971,
    row 0x2e32e3d1cd1c 0xd1cd1c2e32e3,
    row 0x5c55c5a3aa3a 0xa3aa3a5c55c5,
    row 0xfff000000fff 0xffffff000,
    row 0x476b89b89476 0xb89476476b89,
    row 0x8ec7137138ec 0x7138ec8ec713,
    row 0x1dae25e251da 0xe251da1dae25,
    row 0x3b4c4bc4b3b4 0xc4b3b43b4c4b,
    row 0x768897897768 0x897768768897,
    row 0xed012f12fed0 0x12fed0ed012f,
    row 0xda225d25dda2 0x25dda2da225d,
    row 0xb464b94b9b46 0x4b9b46b464b9,
    row 0x68e97197168e 0x97168e68e971,
    row 0xd1c2e32e3d1c 0x2e3d1cd1c2e3,
    row 0xa3a5c55c5a3a 0x5c5a3aa3a5c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_48 : ∃ W, IsWeighingMatrix (n := 52) 48 W :=
  of_rows 52 48 (rotating_rows 13 #[
    (0x93719eb6167af, 0x648e2148e9050, 1),
    (0xd08dd90f5e474, 0x2f3224e0a1b0b, 2),
    (0xe869ebd127885, 0x1714142ec867a, 4),
    (0x3d78b88bccc91, 0x828743742326e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_48 : ∃ W, IsWeighingMatrix (n := 56) 48 W :=
  of_rows 56 48 #[
    row 0xaa7e9b2aa7e9b2 0x150060d150060d,
    row 0xd53f4e4d53f4e4 0xa8031a0a8031a,
    row 0x6b9fa496b9fa49 0x84401b484401b4,
    row 0xb5cdd13b5cdd13 0x42220e842220e8,
    row 0x5be4ea65be4ea6 0xa013051a013051,
    row 0xadf274cadf274c 0x50098235009823,
    row 0x56f939956f9399 0x2804c462804c46,
    row 0x81a990c81a990c 0x7c506d37c506d3,
    row 0x40d720640d7206 0x3e28d693e28d69,
    row 0x216a483216a483 0x9e15a749e15a74,
    row 0x10b49c110b49c1 0xcf0b43acf0b43a,
    row 0x9593600959360 0xe68689de68689d,
    row 0x4ae63004ae630 0xf3411cef3411ce,
    row 0x354c980354c98 0xf8a2327f8a2327,
    row 0xe4c8a40e4c8a40 0x183751f183751f,
    row 0x73905207390520 0xc69acf0c69acf,
    row 0xb924290b924290 0x6d2d6706d2d67,
    row 0x5c4e1085c4e108 0x83a16f383a16f3,
    row 0x2e990842e99084 0xc146b79c146b79,
    row 0x97328029732802 0x608d5fc608d5fc,
    row 0xca65401ca65401 0x311aabe311aabe,
    row 0x6431f0a6431f0a 0x1bca0551bca055,
    row 0xc818f85c818f85 0x34e506a34e506a,
    row 0x920e7c2920e7c2 0x69708356970835,
    row 0x27073a127073a1 0xd0b845ad0b845a,
    row 0x4d839d04d839d0 0xa25c22da25c22d,
    row 0x98c3ca898c3ca8 0x472c156472c156,
    row 0x3263e143263e14 0x8d940ab8d940ab,
    row 0x150060daa7e9b2 0xaa7e9b2150060d,
    row 0xa8031ad53f4e4 0xd53f4e40a8031a,
    row 0x84401b46b9fa49 0x6b9fa4984401b4,
    row 0x42220e8b5cdd13 0xb5cdd1342220e8,
    row 0xa0130515be4ea6 0x5be4ea6a013051,
    row 0x5009823adf274c 0xadf274c5009823,
    row 0x2804c4656f9399 0x56f93992804c46,
    row 0x7c506d381a990c 0x81a990c7c506d3,
    row 0x3e28d6940d7206 0x40d72063e28d69,
    row 0x9e15a74216a483 0x216a4839e15a74,
    row 0xcf0b43a10b49c1 0x10b49c1cf0b43a,
    row 0xe68689d0959360 0x959360e68689d,
    row 0xf3411ce04ae630 0x4ae630f3411ce,
    row 0xf8a23270354c98 0x354c98f8a2327,
    row 0x183751fe4c8a40 0xe4c8a40183751f,
    row 0xc69acf7390520 0x73905200c69acf,
    row 0x6d2d67b924290 0xb92429006d2d67,
    row 0x83a16f35c4e108 0x5c4e10883a16f3,
    row 0xc146b792e99084 0x2e99084c146b79,
    row 0x608d5fc9732802 0x9732802608d5fc,
    row 0x311aabeca65401 0xca65401311aabe,
    row 0x1bca0556431f0a 0x6431f0a1bca055,
    row 0x34e506ac818f85 0xc818f8534e506a,
    row 0x6970835920e7c2 0x920e7c26970835,
    row 0xd0b845a27073a1 0x27073a1d0b845a,
    row 0xa25c22d4d839d0 0x4d839d0a25c22d,
    row 0x472c15698c3ca8 0x98c3ca8472c156,
    row 0x8d940ab3263e14 0x3263e148d940ab] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_48 : ∃ W, IsWeighingMatrix (n := 60) 48 W :=
  of_rows 60 48 (rotating_rows 15 #[
    (0xc0314dbb5d813af, 0xc48b204023e850, 1),
    (0x409b18049d78047, 0xbb6424634286bb0, 2),
    (0x86ea4ebc48c2c81, 0x7101a142300d36e, 4),
    (0x275ee202ed90624, 0xd0a10dd5026e018, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_48 : ∃ W, IsWeighingMatrix (n := 64) 48 W :=
  of_rows 64 48 #[
    row 0xeeeeeeeeeeeeeeee 0x0,
    row 0x4444444444444444 0x9999999999999999,
    row 0x8888888888888888 0x3333333333333333,
    row 0x2222222222222222 0x5555555555555555,
    row 0xe0e0e0e0e0e0e0e 0xe0e0e0e0e0e0e0e0,
    row 0x9494949494949494 0x4949494949494949,
    row 0x3838383838383838 0x8383838383838383,
    row 0x5252525252525252 0x2525252525252525,
    row 0xee00ee00ee00ee 0xee00ee00ee00ee00,
    row 0x9944994499449944 0x4499449944994499,
    row 0x3388338833883388 0x8833883388338833,
    row 0x5522552255225522 0x2255225522552255,
    row 0xe00ee00ee00ee00e 0xee00ee00ee00ee0,
    row 0x4994499449944994 0x9449944994499449,
    row 0x8338833883388338 0x3883388338833883,
    row 0x2552255225522552 0x5225522552255225,
    row 0xeeee0000eeee 0xeeee0000eeee0000,
    row 0x9999444499994444 0x4444999944449999,
    row 0x3333888833338888 0x8888333388883333,
    row 0x5555222255552222 0x2222555522225555,
    row 0xe0e00e0ee0e00e0e 0xe0ee0e00e0ee0e0,
    row 0x4949949449499494 0x9494494994944949,
    row 0x8383383883833838 0x3838838338388383,
    row 0x2525525225255252 0x5252252552522525,
    row 0xee0000eeee0000ee 0xeeee0000eeee00,
    row 0x4499994444999944 0x9944449999444499,
    row 0x8833338888333388 0x3388883333888833,
    row 0x2255552222555522 0x5522225555222255,
    row 0xee0e00e0ee0e00e 0xe00e0ee0e00e0ee0,
    row 0x9449499494494994 0x4994944949949449,
    row 0x3883833838838338 0x8338388383383883,
    row 0x5225255252252552 0x2552522525525225,
    row 0xeeeeeeee 0xeeeeeeee00000000,
    row 0x9999999944444444 0x4444444499999999,
    row 0x3333333388888888 0x8888888833333333,
    row 0x5555555522222222 0x2222222255555555,
    row 0xe0e0e0e00e0e0e0e 0xe0e0e0ee0e0e0e0,
    row 0x4949494994949494 0x9494949449494949,
    row 0x8383838338383838 0x3838383883838383,
    row 0x2525252552525252 0x5252525225252525,
    row 0xee00ee0000ee00ee 0xee00eeee00ee00,
    row 0x4499449999449944 0x9944994444994499,
    row 0x8833883333883388 0x3388338888338833,
    row 0x2255225555225522 0x5522552222552255,
    row 0xee00ee0e00ee00e 0xe00ee00e0ee00ee0,
    row 0x9449944949944994 0x4994499494499449,
    row 0x3883388383388338 0x8338833838833883,
    row 0x5225522525522552 0x2552255252255225,
    row 0xeeee00000000eeee 0xeeeeeeee0000,
    row 0x4444999999994444 0x9999444444449999,
    row 0x8888333333338888 0x3333888888883333,
    row 0x2222555555552222 0x5555222222225555,
    row 0xe0ee0e0e0e00e0e 0xe0e00e0e0e0ee0e0,
    row 0x9494494949499494 0x4949949494944949,
    row 0x3838838383833838 0x8383383838388383,
    row 0x5252252525255252 0x2525525252522525,
    row 0xeeee00ee0000ee 0xee0000ee00eeee00,
    row 0x9944449944999944 0x4499994499444499,
    row 0x3388883388333388 0x8833338833888833,
    row 0x5522225522555522 0x2255552255222255,
    row 0xe00e0ee00ee0e00e 0xee0e00ee00e0ee0,
    row 0x4994944994494994 0x9449499449949449,
    row 0x8338388338838338 0x3883833883383883,
    row 0x2552522552252552 0x5225255225525225] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_48 : ∃ W, IsWeighingMatrix (n := 68) 48 W :=
  of_rows 68 48 (rotating_rows 17 #[
    (0x683c657b80866920f, 0x15421284700080c70, 1),
    (0x44290782d241f8004, 0xbbd48855018e00433, 2),
    (0x66102483c42a84a11, 0x9000831c03c1795ee, 4),
    (0x4907c8006ef522a84, 0x6383308110a4d078, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_48 : ∃ W, IsWeighingMatrix (n := 72) 48 W :=
  of_rows 72 48 #[
    row 0x513ca8d8a513ca8d8a 0xc31700000c317000,
    row 0x289e54715289e54715 0x80218b80080218b800,
    row 0x944f2a22b944f2a22b 0x4010c5c004010c5c00,
    row 0x4a27b50564a27b5056 0x204842e00204842e00,
    row 0x2513da8ac2513da8ac 0x106421600106421600,
    row 0x12c9cd55812c9cd558 0x83230a00083230a00,
    row 0x8964c6ab18964c6ab1 0x41938400041938400,
    row 0x44f26356244f263562 0x20c9c200020c9c200,
    row 0xa27911ac5a27911ac5 0x1066e00001066e000,
    row 0x9811714b89811714b8 0x27a00014627a000146,
    row 0x4c48a2a5c4c48a2a5c 0x9390000a39390000a3,
    row 0x26244562e26244562e 0xc98800151c98800151,
    row 0x13520ac1713520ac17 0xe484001a8e484001a8,
    row 0x9a91590b09a91590b 0xf202000d4f202000d4,
    row 0x8494ab1858494ab185 0x79010006a79010006a,
    row 0xc20a563c2c20a563c2 0x3c80800353c8080035,
    row 0x61452c4e161452c4e1 0x9e004011a9e004011a,
    row 0x30a298b7030a298b70 0x4f400008d4f400008d,
    row 0xb1629010cb1629010c 0xe8008af20e8008af2,
    row 0x58c54808658c548086 0x870024479870024479,
    row 0xac0ac4043ac0ac4043 0x43801233c43801233c,
    row 0x561582121561582121 0xa1802909ea1802909e,
    row 0x2b2b011902b2b01190 0xd0801484fd0801484f,
    row 0x15d6008c815d6008c8 0xe8000a527e8000a527,
    row 0x8aac404648aac40464 0x740005393740005393,
    row 0xc55880232c55880232 0x3a00229c93a00229c9,
    row 0x62b16001962b160019 0x1d00115e41d00115e4,
    row 0xc50749e01c50749e01 0x58a60a20058a60a2,
    row 0x8ac3a4f008ac3a4f00 0x2c53051002c53051,
    row 0x15a1f268015a1f2680 0x5609928005609928,
    row 0x2b50f92402b50f9240 0x2b04c94002b04c94,
    row 0x56687c82056687c820 0x158264a00158264a,
    row 0xac741e410ac741e410 0xae1225000ae1225,
    row 0x58ba0f20858ba0f208 0x4570912004570912,
    row 0xb11d27804b11d27804 0x6298489006298489,
    row 0x628e93c02628e93c02 0x314c34400314c344,
    row 0xc317000513ca8d8a 0x513ca8d8a00c317000,
    row 0x80218b800289e54715 0x289e5471580218b800,
    row 0x4010c5c00944f2a22b 0x944f2a22b4010c5c00,
    row 0x204842e004a27b5056 0x4a27b5056204842e00,
    row 0x1064216002513da8ac 0x2513da8ac106421600,
    row 0x83230a0012c9cd558 0x12c9cd558083230a00,
    row 0x419384008964c6ab1 0x8964c6ab1041938400,
    row 0x20c9c20044f263562 0x44f263562020c9c200,
    row 0x1066e000a27911ac5 0xa27911ac501066e000,
    row 0x27a0001469811714b8 0x9811714b827a000146,
    row 0x9390000a34c48a2a5c 0x4c48a2a5c9390000a3,
    row 0xc9880015126244562e 0x26244562ec98800151,
    row 0xe484001a813520ac17 0x13520ac17e484001a8,
    row 0xf202000d409a91590b 0x9a91590bf202000d4,
    row 0x79010006a8494ab185 0x8494ab18579010006a,
    row 0x3c8080035c20a563c2 0xc20a563c23c8080035,
    row 0x9e004011a61452c4e1 0x61452c4e19e004011a,
    row 0x4f400008d30a298b70 0x30a298b704f400008d,
    row 0xe8008af2b1629010c 0xb1629010c0e8008af2,
    row 0x87002447958c548086 0x58c548086870024479,
    row 0x43801233cac0ac4043 0xac0ac404343801233c,
    row 0xa1802909e561582121 0x561582121a1802909e,
    row 0xd0801484f2b2b01190 0x2b2b01190d0801484f,
    row 0xe8000a52715d6008c8 0x15d6008c8e8000a527,
    row 0x7400053938aac40464 0x8aac40464740005393,
    row 0x3a00229c9c55880232 0xc558802323a00229c9,
    row 0x1d00115e462b160019 0x62b1600191d00115e4,
    row 0x58a60a2c50749e01 0xc50749e010058a60a2,
    row 0x2c530518ac3a4f00 0x8ac3a4f00002c53051,
    row 0x560992815a1f2680 0x15a1f2680005609928,
    row 0x2b04c942b50f9240 0x2b50f9240002b04c94,
    row 0x158264a56687c820 0x56687c82000158264a,
    row 0xae1225ac741e410 0xac741e410000ae1225,
    row 0x457091258ba0f208 0x58ba0f208004570912,
    row 0x6298489b11d27804 0xb11d27804006298489,
    row 0x314c344628e93c02 0x628e93c0200314c344] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_48 : ∃ W, IsWeighingMatrix (n := 76) 48 W :=
  of_rows 76 48 (rotating_rows 19 #[
    (0xbe153cb11220081ed0c, 0x1a2c10884110420262, 1),
    (0x42211950f8f68602208, 0x911a668b01013144010, 2),
    (0x840107b430d16004221, 0x82208098b2a1f72c44, 4),
    (0x3da1810442446980d16, 0x404c50802108845f0a9, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_48 : ∃ W, IsWeighingMatrix (n := 80) 48 W :=
  of_rows 80 48 #[
    row 0x10014100141001410014 0xc720bc720bc720bc720b,
    row 0x8009080090800908009 0x63916639166391663916,
    row 0x80012800128001280012 0x31c8d31c8d31c8d31c8d,
    row 0x40005400054000540005 0x1cc5a1cc5a1cc5a1cc5a,
    row 0x2000a2000a2000a2000a 0x8e4358e4358e4358e435,
    row 0x99290992909929099290 0x4560045600456004560,
    row 0xc8928c8928c8928c8928 0x62c0062c0062c0062c0,
    row 0xe0644e0644e0644e0644 0x31a0031a0031a0031a0,
    row 0x740a2740a2740a2740a2 0x1b4001b4001b4001b40,
    row 0x3a1413a1413a1413a141 0xea000ea000ea000ea0,
    row 0x523c0523c0523c0523c 0x82c8082c8082c8082c80,
    row 0x270e0270e0270e0270e 0x45840458404584045840,
    row 0x4987049870498704987 0x23420234202342023420,
    row 0x14d3014d3014d3014d3 0x16a0016a0016a0016a00,
    row 0x2879028790287902879 0xd5000d5000d5000d500,
    row 0xa4018a4018a4018a4018 0x58262582625826258262,
    row 0x4a00c4a00c4a00c4a00c 0xb0321b0321b0321b0321,
    row 0x91006910069100691006 0x68390683906839068390,
    row 0x28803288032880328803 0xd01c8d01c8d01c8d01c8,
    row 0x50411504115041150411 0xa80e4a80e4a80e4a80e4,
    row 0xc720b10014c720b10014 0x10014c720b10014c720b,
    row 0x63916080096391608009 0x8009639160800963916,
    row 0x31c8d8001231c8d80012 0x8001231c8d8001231c8d,
    row 0x1cc5a400051cc5a40005 0x400051cc5a400051cc5a,
    row 0x8e4352000a8e4352000a 0x2000a8e4352000a8e435,
    row 0x4560992900456099290 0x99290045609929004560,
    row 0x62c0c8928062c0c8928 0xc8928062c0c8928062c0,
    row 0x31a0e0644031a0e0644 0xe0644031a0e0644031a0,
    row 0x1b40740a201b40740a2 0x740a201b40740a201b40,
    row 0xea03a14100ea03a141 0x3a14100ea03a14100ea0,
    row 0x82c800523c82c800523c 0x523c82c800523c82c80,
    row 0x458400270e458400270e 0x270e458400270e45840,
    row 0x23420049872342004987 0x4987234200498723420,
    row 0x16a00014d316a00014d3 0x14d316a00014d316a00,
    row 0xd500028790d50002879 0x28790d500028790d500,
    row 0x58262a401858262a4018 0xa401858262a401858262,
    row 0xb03214a00cb03214a00c 0x4a00cb03214a00cb0321,
    row 0x68390910066839091006 0x91006683909100668390,
    row 0xd01c828803d01c828803 0x28803d01c828803d01c8,
    row 0xa80e450411a80e450411 0x50411a80e450411a80e4,
    row 0xc720bc720b1001410014 0x1001410014c720bc720b,
    row 0x63916639160800908009 0x8009080096391663916,
    row 0x31c8d31c8d8001280012 0x800128001231c8d31c8d,
    row 0x1cc5a1cc5a4000540005 0x40005400051cc5a1cc5a,
    row 0x8e4358e4352000a2000a 0x2000a2000a8e4358e435,
    row 0x4560045609929099290 0x99290992900456004560,
    row 0x62c0062c0c8928c8928 0xc8928c8928062c0062c0,
    row 0x31a0031a0e0644e0644 0xe0644e0644031a0031a0,
    row 0x1b4001b40740a2740a2 0x740a2740a201b4001b40,
    row 0xea000ea03a1413a141 0x3a1413a14100ea000ea0,
    row 0x82c8082c800523c0523c 0x523c0523c82c8082c80,
    row 0x45840458400270e0270e 0x270e0270e4584045840,
    row 0x23420234200498704987 0x4987049872342023420,
    row 0x16a0016a00014d3014d3 0x14d3014d316a0016a00,
    row 0xd5000d5000287902879 0x2879028790d5000d500,
    row 0x5826258262a4018a4018 0xa4018a40185826258262,
    row 0xb0321b03214a00c4a00c 0x4a00c4a00cb0321b0321,
    row 0x68390683909100691006 0x91006910066839068390,
    row 0xd01c8d01c82880328803 0x2880328803d01c8d01c8,
    row 0xa80e4a80e45041150411 0x5041150411a80e4a80e4,
    row 0x10014c720bc720b10014 0xc720b1001410014c720b,
    row 0x8009639166391608009 0x63916080090800963916,
    row 0x8001231c8d31c8d80012 0x31c8d800128001231c8d,
    row 0x400051cc5a1cc5a40005 0x1cc5a40005400051cc5a,
    row 0x2000a8e4358e4352000a 0x8e4352000a2000a8e435,
    row 0x99290045600456099290 0x4560992909929004560,
    row 0xc8928062c0062c0c8928 0x62c0c8928c8928062c0,
    row 0xe0644031a0031a0e0644 0x31a0e0644e0644031a0,
    row 0x740a201b4001b40740a2 0x1b40740a2740a201b40,
    row 0x3a14100ea000ea03a141 0xea03a1413a14100ea0,
    row 0x523c82c8082c800523c 0x82c800523c0523c82c80,
    row 0x270e45840458400270e 0x458400270e0270e45840,
    row 0x4987234202342004987 0x23420049870498723420,
    row 0x14d316a0016a00014d3 0x16a00014d3014d316a00,
    row 0x28790d5000d50002879 0xd50002879028790d500,
    row 0xa40185826258262a4018 0x58262a4018a401858262,
    row 0x4a00cb0321b03214a00c 0xb03214a00c4a00cb0321,
    row 0x91006683906839091006 0x68390910069100668390,
    row 0x28803d01c8d01c828803 0xd01c82880328803d01c8,
    row 0x50411a80e4a80e450411 0xa80e45041150411a80e4] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_48 : ∃ W, IsWeighingMatrix (n := 84) 48 W :=
  of_rows 84 48 (rotating_rows 21 #[
    (0xcd1caed01008120841fc1, 0x32a351006100c00012002, 1),
    (0x10c016a716483f8206000, 0x81016958a982400440904, 2),
    (0x10481107f04ac54c40184, 0x3004800b538b3b4040, 4),
    (0x20fe08001820405a6546a, 0x9001082408430059a395, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_48 : ∃ W, IsWeighingMatrix (n := 88) 48 W :=
  of_rows 88 48 #[
    row 0xa1219be4480a1219be448 0x2401404180124014041801,
    row 0x5090cdf09105090cdf091 0x1200a2208021200a220802,
    row 0x294846f9220294846f922 0x900531000409005310004,
    row 0x15a4237a44015a4237a44 0x480298800804802988008,
    row 0xad231bc8800ad231bc88 0x24014c4010024014c4010,
    row 0x8046938d9118046938d911 0x130086202001300862020,
    row 0x40234bc6a2240234bc6a22 0x8088043104080880431040,
    row 0xa001a7e3444a001a7e3444 0x4054001888040540018880,
    row 0x5010d1f18895010d1f1889 0x202a020c100202a020c100,
    row 0x28086af891228086af8912 0x9005010620090050106200,
    row 0x1404377c2241404377c224 0x4802808340048028083400,
    row 0x500a2240830500a224083 0xb0804800b7cb0804800b7c,
    row 0x2805048c4102805048c41 0x584024011be584024011be,
    row 0x140289162001402891620 0x2c3010020df2c3010020df,
    row 0xa0152231000a01522310 0x9608080446f9608080446f,
    row 0x80500a4418880500a44188 0x4b0404086374b040408637,
    row 0x402804888c4402804888c4 0x2592001071b2592001071b,
    row 0xa0140111062a0140111062 0x12c9002078d12c9002078d,
    row 0x500a0222031500a0222031 0x96480407c6096480407c6,
    row 0x28050044c1828050044c18 0x84a240803e384a240803e3,
    row 0x1402808920c1402808920c 0xc24121005f1c24121005f1,
    row 0xa0141121060a014112106 0x612092006f8612092006f8,
    row 0x1f7120090501f712009050 0x6080041448660800414486,
    row 0x8fa244048288fa24404828 0x3040080a2433040080a243,
    row 0xc7c48a02014c7c48a02014 0x1820100552118201005521,
    row 0x63e9110100a63e9110100a 0x8c002002e908c002002e90,
    row 0xb1f22080805b1f22080805 0x4600420134846004201348,
    row 0xd8e44640402d8e44640402 0x230081009a4230081009a4,
    row 0xec688920201ec688920201 0x118102800d2118102800d2,
    row 0xf6311090500f6311090500 0x8c2014006908c20140069,
    row 0xfb022448280fb022448280 0x46400a0434046400a0434,
    row 0x7d8448241407d844824140 0x8228005021a8228005021a,
    row 0x3ec890120a03ec890120a0 0xc110002810dc110002810d,
    row 0x890c12c2120890c12c2120 0x23ec140500023ec14050,
    row 0x1226096109012260961090 0x51f40a0280051f40a028,
    row 0x244304b0848244304b0848 0x98f8050140098f805014,
    row 0x4891825802448918258024 0x10c7c0280a010c7c0280a,
    row 0x9108c12c0129108c12c012 0x2163e0100502163e01005,
    row 0x2224609600922246096009 0x41b1d00c02041b1d00c02,
    row 0x4442304b4044442304b404 0x81d8e80201081d8e80201,
    row 0x88811825a0288811825a02 0x101ec540500101ec540500,
    row 0x11208e1290111208e12901 0x201f60a0280201f60a0280,
    row 0x2250470948022504709480 0x400fb050140400fb050140,
    row 0x44982184a4044982184a40 0x8007d8280a08007d8280a0,
    row 0x240140418010a1219be448 0xa1219be44824014041801,
    row 0x1200a22080205090cdf091 0x5090cdf0911200a220802,
    row 0x90053100040294846f922 0x294846f92209005310004,
    row 0x4802988008015a4237a44 0x15a4237a4404802988008,
    row 0x24014c401000ad231bc88 0xad231bc88024014c4010,
    row 0x13008620208046938d911 0x8046938d91101300862020,
    row 0x8088043104040234bc6a22 0x40234bc6a2280880431040,
    row 0x40540018880a001a7e3444 0xa001a7e344440540018880,
    row 0x202a020c1005010d1f1889 0x5010d1f1889202a020c100,
    row 0x9005010620028086af8912 0x28086af891290050106200,
    row 0x480280834001404377c224 0x1404377c22448028083400,
    row 0xb0804800b7c0500a224083 0x500a224083b0804800b7c,
    row 0x584024011be02805048c41 0x2805048c41584024011be,
    row 0x2c3010020df01402891620 0x14028916202c3010020df,
    row 0x9608080446f00a01522310 0xa015223109608080446f,
    row 0x4b04040863780500a44188 0x80500a441884b040408637,
    row 0x2592001071b402804888c4 0x402804888c42592001071b,
    row 0x12c9002078da0140111062 0xa014011106212c9002078d,
    row 0x96480407c6500a0222031 0x500a0222031096480407c6,
    row 0x84a240803e328050044c18 0x28050044c1884a240803e3,
    row 0xc24121005f11402808920c 0x1402808920cc24121005f1,
    row 0x612092006f80a014112106 0xa014112106612092006f8,
    row 0x608004144861f712009050 0x1f71200905060800414486,
    row 0x3040080a2438fa24404828 0x8fa244048283040080a243,
    row 0x18201005521c7c48a02014 0xc7c48a0201418201005521,
    row 0x8c002002e9063e9110100a 0x63e9110100a8c002002e90,
    row 0x46004201348b1f22080805 0xb1f2208080546004201348,
    row 0x230081009a4d8e44640402 0xd8e44640402230081009a4,
    row 0x118102800d2ec688920201 0xec688920201118102800d2,
    row 0x8c20140069f6311090500 0xf631109050008c20140069,
    row 0x46400a0434fb022448280 0xfb022448280046400a0434,
    row 0x8228005021a7d844824140 0x7d8448241408228005021a,
    row 0xc110002810d3ec890120a0 0x3ec890120a0c110002810d,
    row 0x23ec14050890c12c2120 0x890c12c21200023ec14050,
    row 0x51f40a02812260961090 0x122609610900051f40a028,
    row 0x98f805014244304b0848 0x244304b08480098f805014,
    row 0x10c7c0280a48918258024 0x48918258024010c7c0280a,
    row 0x2163e010059108c12c012 0x9108c12c01202163e01005,
    row 0x41b1d00c0222246096009 0x22246096009041b1d00c02,
    row 0x81d8e802014442304b404 0x4442304b404081d8e80201,
    row 0x101ec54050088811825a02 0x88811825a02101ec540500,
    row 0x201f60a028011208e12901 0x11208e12901201f60a0280,
    row 0x400fb05014022504709480 0x22504709480400fb050140,
    row 0x8007d8280a044982184a40 0x44982184a408007d8280a0] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_48 : ∃ W, IsWeighingMatrix (n := 92) 48 W :=
  of_rows 92 48 (rotating_rows 23 #[
    (0xc6b00d1022a920b00634a6, 0x10806222248000506c80200, 1),
    (0x2488801ac6031a53000a0d, 0x2881168c021240100524160, 2),
    (0x83412418d29918042088920, 0x5828012008000358c34408a, 4),
    (0xc694cb05000a2045884031, 0x90040106824809222063580, 8)]) (by decide) (by decide +kernel)

theorem weight48 (m : ℕ) (hw : 48 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 48 W := by
  apply of_interval 12 48 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W48_48
  · exact W52_48
  · exact W56_48
  · exact W60_48
  · exact W64_48
  · exact W68_48
  · exact W72_48
  · exact W76_48
  · exact W80_48
  · exact W84_48
  · exact W88_48
  · exact W92_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_49 : ∃ W, IsWeighingMatrix (n := 52) 49 W :=
  of_rows 52 49 (rotating_rows 13 #[
    (0xdbd2e8f34789f, 0x2429170ca8660, 1),
    (0x1d157b713e654, 0x62ea848cc19a3, 2),
    (0xe2ce27d42445c, 0x1531982bdaba3, 4),
    (0xc4f8a998ba485, 0x3307164745b7a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_49 : ∃ W, IsWeighingMatrix (n := 56) 49 W :=
  of_rows 56 49 (rotating_rows 14 #[
    (0x581fc4eb7a679a, 0x87203814859045, 1),
    (0x40e1c0d9e69216, 0xb91e2704116de9, 2),
    (0xcbda79a89c0381, 0x34250457037c4e, 4),
    (0x9e68d09b91e1c8, 0x41172f640e1607, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_49 : ∃ W, IsWeighingMatrix (n := 60) 49 W :=
  of_rows 60 49 (rotating_rows 15 #[
    (0x6ebc67096fc1174, 0x91429062902c882, 1),
    (0xc127aec8ba5205, 0x21cd85124412df8, 2),
    (0xfda45d30a22418, 0xd0252208f5d99c2, 4),
    (0x22e9a04887348a1, 0x91041fb4304b75e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_49 : ∃ W, IsWeighingMatrix (n := 64) 49 W :=
  of_rows 64 49 #[
    row 0xfefefefefefefe00 0x0,
    row 0x2c2c2c2c2c2c2c00 0xd1d1d1d1d1d1d100,
    row 0x5858585858585800 0xa3a3a3a3a3a3a300,
    row 0xb0b0b0b0b0b0b000 0x4747474747474700,
    row 0x6262626262626200 0x8d8d8d8d8d8d8d00,
    row 0xc4c4c4c4c4c4c400 0x1b1b1b1b1b1b1b00,
    row 0x8a8a8a8a8a8a8a00 0x3535353535353500,
    row 0x1616161616161600 0x6969696969696900,
    row 0xfe00fefe0000 0xfefe00fe000000fe,
    row 0xd1d12cd12c2c00d1 0x2c2cd12cd1d1002c,
    row 0xa3a358a3585800a3 0x5858a358a3a30058,
    row 0x4747b047b0b00047 0xb0b047b0474700b0,
    row 0x8d8d628d6262008d 0x62628d628d8d0062,
    row 0x1b1bc41bc4c4001b 0xc4c41bc41b1b00c4,
    row 0x35358a358a8a0035 0x8a8a358a3535008a,
    row 0x6969166916160069 0x1616691669690016,
    row 0xfe00fefe000000 0xfe00fe000000fefe,
    row 0xd12cd12c2c00d1d1 0x2cd12cd1d1002c2c,
    row 0xa358a3585800a3a3 0x58a358a3a3005858,
    row 0x47b047b0b0004747 0xb047b0474700b0b0,
    row 0x8d628d6262008d8d 0x628d628d8d006262,
    row 0x1bc41bc4c4001b1b 0xc41bc41b1b00c4c4,
    row 0x358a358a8a003535 0x8a358a3535008a8a,
    row 0x6916691616006969 0x1669166969001616,
    row 0xfe00fefe00000000 0xfe000000fefefe,
    row 0x2cd12c2c00d1d1d1 0xd12cd1d1002c2c2c,
    row 0x58a3585800a3a3a3 0xa358a3a300585858,
    row 0xb047b0b000474747 0x47b0474700b0b0b0,
    row 0x628d6262008d8d8d 0x8d628d8d00626262,
    row 0xc41bc4c4001b1b1b 0x1bc41b1b00c4c4c4,
    row 0x8a358a8a00353535 0x358a3535008a8a8a,
    row 0x1669161600696969 0x6916696900161616,
    row 0xfefe000000fe00 0xfe000000fefe00fe,
    row 0xd12c2c00d1d12cd1 0x2cd1d1002c2cd12c,
    row 0xa3585800a3a358a3 0x58a3a3005858a358,
    row 0x47b0b0004747b047 0xb0474700b0b047b0,
    row 0x8d6262008d8d628d 0x628d8d0062628d62,
    row 0x1bc4c4001b1bc41b 0xc41b1b00c4c41bc4,
    row 0x358a8a0035358a35 0x8a3535008a8a358a,
    row 0x6916160069691669 0x1669690016166916,
    row 0xfefe000000fe0000 0xfefe00fefe,
    row 0x2c2c00d1d12cd1d1 0xd1d1002c2cd12c2c,
    row 0x585800a3a358a3a3 0xa3a3005858a35858,
    row 0xb0b0004747b04747 0x474700b0b047b0b0,
    row 0x6262008d8d628d8d 0x8d8d0062628d6262,
    row 0xc4c4001b1bc41b1b 0x1b1b00c4c41bc4c4,
    row 0x8a8a0035358a3535 0x3535008a8a358a8a,
    row 0x1616006969166969 0x6969001616691616,
    row 0xfe000000fe00fe00 0xfefe00fe00fe,
    row 0x2c00d1d12cd12cd1 0xd1002c2cd12cd12c,
    row 0x5800a3a358a358a3 0xa3005858a358a358,
    row 0xb0004747b047b047 0x4700b0b047b047b0,
    row 0x62008d8d628d628d 0x8d0062628d628d62,
    row 0xc4001b1bc41bc41b 0x1b00c4c41bc41bc4,
    row 0x8a0035358a358a35 0x35008a8a358a358a,
    row 0x1600696916691669 0x6900161669166916,
    row 0xfe00fefe00 0xfefe00fe0000fe,
    row 0xd1d12cd12c2cd1 0x2c2cd12cd1d12c,
    row 0xa3a358a35858a3 0x5858a358a3a358,
    row 0x4747b047b0b047 0xb0b047b04747b0,
    row 0x8d8d628d62628d 0x62628d628d8d62,
    row 0x1b1bc41bc4c41b 0xc4c41bc41b1bc4,
    row 0x35358a358a8a35 0x8a8a358a35358a,
    row 0x69691669161669 0x16166916696916] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_49 : ∃ W, IsWeighingMatrix (n := 68) 49 W :=
  of_rows 68 49 (rotating_rows 17 #[
    (0x47b66ec21b2b81462, 0xb849002520d020288, 1),
    (0x14800dbc428c50681, 0x886ed24380510d95c, 2),
    (0x1d4d8518a921c0094, 0xc0b000a206de3bb08, 4),
    (0xa316058221bb7092, 0x1440ea6c52008f6c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_49 : ∃ W, IsWeighingMatrix (n := 72) 49 W :=
  of_rows 72 49 (rotating_rows 18 #[
    (0xb628924905f8e088af, 0x48d320000a061a6100, 1),
    (0x800028a36222be8186, 0x49246589984017e38, 2),
    (0xe3f488af196260000, 0xb0c0a6100a28d92490, 4),
    (0x222bec30204925234c, 0x9840038fd80002d8a2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_49 : ∃ W, IsWeighingMatrix (n := 76) 49 W :=
  of_rows 76 49 (rotating_rows 19 #[
    (0xb0105309304f2d19a6, 0x102422842cfb0922000, 1),
    (0x68428101a28cd31f612, 0x12194848111000609e5, 2),
    (0xd3c834669909020a10b, 0x2437c88000203414c24, 4),
    (0xa334c486f8486508121, 0x44001a7905a10a05808, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_49 : ∃ W, IsWeighingMatrix (n := 80) 49 W :=
  of_rows 80 49 (rotating_rows 20 #[
    (0x40c075f32bd4d80c14, 0x8000c8208c42b266040, 1),
    (0x882091810080c14c42b2, 0x67d7000008660402bd4d, 2),
    (0x595ea80c1400008c8208, 0xa6a116604018100075f3, 4),
    (0x80c14a6a1167d7008000, 0x66040595ea882090040c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_49 : ∃ W, IsWeighingMatrix (n := 84) 49 W :=
  of_rows 84 49 (rotating_rows 21 #[
    (0x8008d811813c6cbb205b0, 0x500400042003914456841, 1),
    (0x84076200240b601c8a2, 0x10310004014ad083e365d, 2),
    (0xdd363c816c00200a01080, 0x2289c15a107b100004604, 4),
    (0x902d81144e040c40a0080, 0x2b420ee9b1c021010011b, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_49 : ∃ W, IsWeighingMatrix (n := 88) 49 W :=
  of_rows 88 49 (rotating_rows 22 #[
    (0x8200cd004107ea9da24030, 0x252500040848156040124c, 1),
    (0x108103980208900c205581, 0x4100405252004931faa76, 2),
    (0x372afe2403001494804084, 0xc0d5000124ce6008100410, 4),
    (0x8900c30354004100494940, 0x4930dcabf10810208033, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_49 : ∃ W, IsWeighingMatrix (n := 92) 49 W :=
  of_rows 92 49 (rotating_rows 23 #[
    (0x288152a00e6198259207027, 0x17100444000442900840a08, 1),
    (0x40004495022903813885201, 0xce00a4011d0205043304b2, 2),
    (0x26906681c09c8023a110001, 0x4025081028212a045280398, 4),
    (0x40e04e804a10338028b8802, 0x814104d20cd000111440a9, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_49 : ∃ W, IsWeighingMatrix (n := 96) 49 W :=
  of_rows 96 49 #[
    row 0x4004004004004004004000 0x9a39a39a39a39a39a39a3000,
    row 0x1001001001001001001000 0x4d64d64d64d64d64d64d6000,
    row 0x2002002002002002002000 0x34d34d34d34d34d34d34d000,
    row 0xa24a24a24a24a24a24a24000 0x118118118118118118118000,
    row 0xc0ac0ac0ac0ac0ac0ac0a000 0xb00b00b00b00b00b00b0000,
    row 0x611611611611611611611000 0x68068068068068068068000,
    row 0x126126126126126126126000 0x8c08c08c08c08c08c08c0000,
    row 0x53053053053053053053000 0x580580580580580580580000,
    row 0x8d08d08d08d08d08d08d000 0x340340340340340340340000,
    row 0x904904904904904904904000 0x628628628628628628628000,
    row 0x282282282282282282282000 0xc30c30c30c30c30c30c30000,
    row 0x441441441441441441441000 0xa18a18a18a18a18a18a18000,
    row 0x9a39a30049a30040040009a3 0x40049a30049a39a3000004,
    row 0x4d64d60014d60010010004d6 0x10014d60014d64d6000001,
    row 0x34d34d00234d00200200034d 0x200234d00234d34d000002,
    row 0x118118a24118a24a24000118 0xa24a24118a24118118000a24,
    row 0xb00b0c0a0b0c0ac0a0000b0 0xc0ac0a0b0c0a0b00b0000c0a,
    row 0x68068611068611611000068 0x611611068611068068000611,
    row 0x8c08c01268c01261260008c0 0x1261268c01268c08c0000126,
    row 0x580580053580053053000580 0x53053580053580580000053,
    row 0x34034008d34008d08d000340 0x8d08d34008d34034000008d,
    row 0x628628904628904904000628 0x904904628904628628000904,
    row 0xc30c30282c30282282000c30 0x282282c30282c30c30000282,
    row 0xa18a18441a18441441000a18 0x441441a18441a18a18000441,
    row 0x9a30049a30040040009a39a3 0x49a30049a39a3000004004,
    row 0x4d60014d60010010004d64d6 0x14d60014d64d6000001001,
    row 0x34d00234d00200200034d34d 0x234d00234d34d000002002,
    row 0x118a24118a24a24000118118 0xa24118a24118118000a24a24,
    row 0xb0c0a0b0c0ac0a0000b00b0 0xc0a0b0c0a0b00b0000c0ac0a,
    row 0x68611068611611000068068 0x611068611068068000611611,
    row 0x8c01268c01261260008c08c0 0x1268c01268c08c0000126126,
    row 0x580053580053053000580580 0x53580053580580000053053,
    row 0x34008d34008d08d000340340 0x8d34008d34034000008d08d,
    row 0x628904628904904000628628 0x904628904628628000904904,
    row 0xc30282c30282282000c30c30 0x282c30282c30c30000282282,
    row 0xa18441a18441441000a18a18 0x441a18441a18a18000441441,
    row 0x49a30040040009a39a39a3 0x9a30049a39a3000004004004,
    row 0x14d60010010004d64d64d6 0x4d60014d64d6000001001001,
    row 0x234d00200200034d34d34d 0x34d00234d34d000002002002,
    row 0xa24118a24a24000118118118 0x118a24118118000a24a24a24,
    row 0xc0a0b0c0ac0a0000b00b00b0 0xb0c0a0b00b0000c0ac0ac0a,
    row 0x611068611611000068068068 0x68611068068000611611611,
    row 0x1268c01261260008c08c08c0 0x8c01268c08c0000126126126,
    row 0x53580053053000580580580 0x580053580580000053053053,
    row 0x8d34008d08d000340340340 0x34008d34034000008d08d08d,
    row 0x904628904904000628628628 0x628904628628000904904904,
    row 0x282c30282282000c30c30c30 0xc30282c30c30000282282282,
    row 0x441a18441441000a18a18a18 0xa18441a18a18000441441441,
    row 0x9a30040040009a39a30049a3 0x49a39a30000040049a3004,
    row 0x4d60010010004d64d60014d6 0x14d64d60000010014d6001,
    row 0x34d00200200034d34d00234d 0x234d34d00000200234d002,
    row 0x118a24a24000118118a24118 0xa24118118000a24a24118a24,
    row 0xb0c0ac0a0000b00b0c0a0b0 0xc0a0b00b0000c0ac0a0b0c0a,
    row 0x68611611000068068611068 0x611068068000611611068611,
    row 0x8c01261260008c08c01268c0 0x1268c08c00001261268c0126,
    row 0x580053053000580580053580 0x53580580000053053580053,
    row 0x34008d08d00034034008d340 0x8d34034000008d08d34008d,
    row 0x628904904000628628904628 0x904628628000904904628904,
    row 0xc30282282000c30c30282c30 0x282c30c30000282282c30282,
    row 0xa18441441000a18a18441a18 0x441a18a18000441441a18441,
    row 0x40040009a39a30049a39a3 0x9a39a30000040049a3004004,
    row 0x10010004d64d60014d64d6 0x4d64d60000010014d6001001,
    row 0x200200034d34d00234d34d 0x34d34d00000200234d002002,
    row 0xa24a24000118118a24118118 0x118118000a24a24118a24a24,
    row 0xc0ac0a0000b00b0c0a0b00b0 0xb00b0000c0ac0a0b0c0ac0a,
    row 0x611611000068068611068068 0x68068000611611068611611,
    row 0x1261260008c08c01268c08c0 0x8c08c00001261268c0126126,
    row 0x53053000580580053580580 0x580580000053053580053053,
    row 0x8d08d00034034008d340340 0x34034000008d08d34008d08d,
    row 0x904904000628628904628628 0x628628000904904628904904,
    row 0x282282000c30c30282c30c30 0xc30c30000282282c30282282,
    row 0x441441000a18a18441a18a18 0xa18a18000441441a18441441,
    row 0x40009a39a30049a30049a3 0x9a30000040049a30049a3004,
    row 0x10004d64d60014d60014d6 0x4d60000010014d60014d6001,
    row 0x200034d34d00234d00234d 0x34d00000200234d00234d002,
    row 0xa24000118118a24118a24118 0x118000a24a24118a24118a24,
    row 0xc0a0000b00b0c0a0b0c0a0b0 0xb0000c0ac0a0b0c0a0b0c0a,
    row 0x611000068068611068611068 0x68000611611068611068611,
    row 0x1260008c08c01268c01268c0 0x8c00001261268c01268c0126,
    row 0x53000580580053580053580 0x580000053053580053580053,
    row 0x8d00034034008d34008d340 0x34000008d08d34008d34008d,
    row 0x904000628628904628904628 0x628000904904628904628904,
    row 0x282000c30c30282c30282c30 0xc30000282282c30282c30282,
    row 0x441000a18a18441a18441a18 0xa18000441441a18441a18441,
    row 0x9a39a30049a30040049a3 0x40049a30049a39a3004,
    row 0x4d64d60014d60010014d6 0x10014d60014d64d6001,
    row 0x34d34d00234d00200234d 0x200234d00234d34d002,
    row 0x118118a24118a24a24118 0xa24a24118a24118118a24,
    row 0xb00b0c0a0b0c0ac0a0b0 0xc0ac0a0b0c0a0b00b0c0a,
    row 0x68068611068611611068 0x611611068611068068611,
    row 0x8c08c01268c01261268c0 0x1261268c01268c08c0126,
    row 0x580580053580053053580 0x53053580053580580053,
    row 0x34034008d34008d08d340 0x8d08d34008d34034008d,
    row 0x628628904628904904628 0x904904628904628628904,
    row 0xc30c30282c30282282c30 0x282282c30282c30c30282,
    row 0xa18a18441a18441441a18 0x441441a18441a18a18441] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_49 : ∃ W, IsWeighingMatrix (n := 100) 49 W :=
  of_rows 100 49 (rotating_rows 25 #[
    (0x200400e200a84b4084961b754, 0x2120009c012020110144823, 1),
    (0x100720200400ac36ea9010088, 0xc2a00880908002890465a0424, 2),
    (0x12102d586dd50048400027004, 0x888040051208d0020058802a1, 4),
    (0xb0dbaa44402030a8022004240, 0xa24118908168401c80400801, 8)]) (by decide) (by decide +kernel)

theorem weight49 (m : ℕ) (hw : 49 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 49 W := by
  apply of_interval 13 49 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W52_49
  · exact W56_49
  · exact W60_49
  · exact W64_49
  · exact W68_49
  · exact W72_49
  · exact W76_49
  · exact W80_49
  · exact W84_49
  · exact W88_49
  · exact W92_49
  · exact W96_49
  · exact W100_49

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_50 : ∃ W, IsWeighingMatrix (n := 52) 50 W :=
  of_rows 52 50 (rotating_rows 13 #[
    (0xd346ecf57523f, 0x2c39130a0adc0, 1),
    (0x191459647e505, 0xe6eb869b81aba, 2),
    (0xaeac8fdc3444c, 0x50537022cbbb3, 4),
    (0x91fa82b9ba587, 0x6e05754645a68, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_50 : ∃ W, IsWeighingMatrix (n := 56) 50 W :=
  of_rows 56 50 #[
    row 0xfd17831fd17831 0x2a86cc02a86cc,
    row 0x7f89c627f89c62 0x80563198056319,
    row 0xbec4e45bec4e45 0x41291b241291b2,
    row 0xdf6070bdf6070b 0x20968e420968e4,
    row 0xeeb0396eeb0396 0x114b449114b449,
    row 0xf65a1acf65a1ac 0x8a5a1308a5a13,
    row 0xfa2f0d8fa2f0d8 0x550d260550d26,
    row 0x2b7d88d2b7d88d 0xd082670d082670,
    row 0x95bf14695bf146 0x6840cb86840cb8,
    row 0x4bde2a34bde2a3 0x342191c342191c,
    row 0xa5ec5d1a5ec5d1 0x1a1320e1a1320e,
    row 0x53f4b6853f4b68 0x8c0a4878c0a487,
    row 0xa9f9634a9f9634 0x46049c346049c3,
    row 0x54fec1a54fec1a 0xa301361a301361,
    row 0x86c502a86c502a 0x5932fc55932fc5,
    row 0xc388815c388815 0x2c677e22c677e2,
    row 0xe11444ae11444a 0x16cbbb116cbbb1,
    row 0x702c225702c225 0x8b93dd88b93dd8,
    row 0x38581523858152 0xc527eacc527eac,
    row 0x1cb00a91cb00a9 0x624ff16624ff16,
    row 0xf620540f62054 0xb099f8bb099f8b,
    row 0x62b340162b3401 0x990cafe990cafe,
    row 0xc459a40c459a40 0x338653f338653f,
    row 0x8a2cd208a2cd20 0x65c12df65c12df,
    row 0x17146901714690 0xc8e296fc8e296f,
    row 0x2d8a3082d8a308 0x92714f792714f7,
    row 0x58c518458c5184 0x263aa7b263aa7b,
    row 0xb162882b162882 0x4c1d57d4c1d57d,
    row 0x2a86ccfd17831 0xfd1783102a86cc,
    row 0x80563197f89c62 0x7f89c628056319,
    row 0x41291b2bec4e45 0xbec4e4541291b2,
    row 0x20968e4df6070b 0xdf6070b20968e4,
    row 0x114b449eeb0396 0xeeb0396114b449,
    row 0x8a5a13f65a1ac 0xf65a1ac08a5a13,
    row 0x550d26fa2f0d8 0xfa2f0d80550d26,
    row 0xd0826702b7d88d 0x2b7d88dd082670,
    row 0x6840cb895bf146 0x95bf1466840cb8,
    row 0x342191c4bde2a3 0x4bde2a3342191c,
    row 0x1a1320ea5ec5d1 0xa5ec5d11a1320e,
    row 0x8c0a48753f4b68 0x53f4b688c0a487,
    row 0x46049c3a9f9634 0xa9f963446049c3,
    row 0xa30136154fec1a 0x54fec1aa301361,
    row 0x5932fc586c502a 0x86c502a5932fc5,
    row 0x2c677e2c388815 0xc3888152c677e2,
    row 0x16cbbb1e11444a 0xe11444a16cbbb1,
    row 0x8b93dd8702c225 0x702c2258b93dd8,
    row 0xc527eac3858152 0x3858152c527eac,
    row 0x624ff161cb00a9 0x1cb00a9624ff16,
    row 0xb099f8b0f62054 0xf62054b099f8b,
    row 0x990cafe62b3401 0x62b3401990cafe,
    row 0x338653fc459a40 0xc459a40338653f,
    row 0x65c12df8a2cd20 0x8a2cd2065c12df,
    row 0xc8e296f1714690 0x1714690c8e296f,
    row 0x92714f72d8a308 0x2d8a30892714f7,
    row 0x263aa7b58c5184 0x58c5184263aa7b,
    row 0x4c1d57db162882 0xb1628824c1d57d] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_50 : ∃ W, IsWeighingMatrix (n := 60) 50 W :=
  of_rows 60 50 (rotating_rows 15 #[
    (0xde517bb6d002634, 0x21ae844802ac1c3, 1),
    (0x244314f531a0055, 0xdbbceb0a0e1da00, 2),
    (0x802c98d1d612112, 0x5501070e29edeed, 4),
    (0x4c68aa036ef10d7, 0x83870058910ef28, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_50 : ∃ W, IsWeighingMatrix (n := 64) 50 W :=
  of_rows 64 50 #[
    row 0xdac8e8acdac8e8ac 0x2407170024071700,
    row 0x6d6474596d647459 0x12838b0012838b00,
    row 0xb6323ab2b6323ab2 0x9c1c50009c1c500,
    row 0x5b191d655b191d65 0x84e0e20084e0e200,
    row 0xad8c8ecaad8c8eca 0x4270710042707100,
    row 0xd6464795d6464795 0x2138b8002138b800,
    row 0x6b23a32b6b23a32b 0x901c5c00901c5c00,
    row 0xb591d156b591d156 0x480e2e00480e2e00,
    row 0x70adac1770adac17 0x891200e8891200e8,
    row 0x38d6598b38d6598b 0xc4090074c4090074,
    row 0x1c6bb2c51c6bb2c5 0x6284003a6284003a,
    row 0xeb565e20eb565e2 0x3142001d3142001d,
    row 0x7daca7107daca71 0x9821008e9821008e,
    row 0x836d95b8836d95b8 0x4c9000474c900047,
    row 0xc1b62b5cc1b62b5c 0x264800a3264800a3,
    row 0xe05b562ee05b562e 0x132400d1132400d1,
    row 0x8bac12078bac1207 0x7400adc87400adc8,
    row 0xc5590983c5590983 0x3a00d6643a00d664,
    row 0xe2b284c1e2b284c1 0x1d006b321d006b32,
    row 0x716542e0716542e0 0x8e00b5198e00b519,
    row 0xb8ca2170b8ca2170 0x4700da8c4700da8c,
    row 0x5c9590385c959038 0xa3006d46a3006d46,
    row 0x2e2b481c2e2b481c 0xd100b623d100b623,
    row 0x1756240e1756240e 0xe8005b91e8005b91,
    row 0xac748924ac748924 0x8b70da008b70da,
    row 0x593ac412593ac412 0xc5386d00c5386d,
    row 0xb21d6209b21d6209 0xe21cb600e21cb6,
    row 0x658e3184658e3184 0x710e5b00710e5b,
    row 0xca479842ca479842 0xb807ad00b807ad,
    row 0x95a34c2195a34c21 0x5c83d6005c83d6,
    row 0x2bd126902bd12690 0x2ec16b002ec16b,
    row 0x56e8134856e81348 0x17e0b50017e0b5,
    row 0x24071700dac8e8ac 0xdac8e8ac24071700,
    row 0x12838b006d647459 0x6d64745912838b00,
    row 0x9c1c500b6323ab2 0xb6323ab209c1c500,
    row 0x84e0e2005b191d65 0x5b191d6584e0e200,
    row 0x42707100ad8c8eca 0xad8c8eca42707100,
    row 0x2138b800d6464795 0xd64647952138b800,
    row 0x901c5c006b23a32b 0x6b23a32b901c5c00,
    row 0x480e2e00b591d156 0xb591d156480e2e00,
    row 0x891200e870adac17 0x70adac17891200e8,
    row 0xc409007438d6598b 0x38d6598bc4090074,
    row 0x6284003a1c6bb2c5 0x1c6bb2c56284003a,
    row 0x3142001d0eb565e2 0xeb565e23142001d,
    row 0x9821008e07daca71 0x7daca719821008e,
    row 0x4c900047836d95b8 0x836d95b84c900047,
    row 0x264800a3c1b62b5c 0xc1b62b5c264800a3,
    row 0x132400d1e05b562e 0xe05b562e132400d1,
    row 0x7400adc88bac1207 0x8bac12077400adc8,
    row 0x3a00d664c5590983 0xc55909833a00d664,
    row 0x1d006b32e2b284c1 0xe2b284c11d006b32,
    row 0x8e00b519716542e0 0x716542e08e00b519,
    row 0x4700da8cb8ca2170 0xb8ca21704700da8c,
    row 0xa3006d465c959038 0x5c959038a3006d46,
    row 0xd100b6232e2b481c 0x2e2b481cd100b623,
    row 0xe8005b911756240e 0x1756240ee8005b91,
    row 0x8b70daac748924 0xac748924008b70da,
    row 0xc5386d593ac412 0x593ac41200c5386d,
    row 0xe21cb6b21d6209 0xb21d620900e21cb6,
    row 0x710e5b658e3184 0x658e318400710e5b,
    row 0xb807adca479842 0xca47984200b807ad,
    row 0x5c83d695a34c21 0x95a34c21005c83d6,
    row 0x2ec16b2bd12690 0x2bd12690002ec16b,
    row 0x17e0b556e81348 0x56e813480017e0b5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_50 : ∃ W, IsWeighingMatrix (n := 68) 50 W :=
  of_rows 68 50 (rotating_rows 17 #[
    (0x6182ddb1a7a241d59, 0x1400224e405c0e024, 1),
    (0x4e48a830c3ab202e0, 0xb1b700051c0493d12, 2),
    (0xa45e0756400288939, 0x3a038091418776c6, 4),
    (0xeac81d02c6dc2800, 0x7012522f13922c305, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_50 : ∃ W, IsWeighingMatrix (n := 72) 50 W :=
  of_rows 72 50 #[
    row 0xb98a11725b98a11725 0x42600e80242600e802,
    row 0xdc8528a4bdc8528a4b 0x213007404213007404,
    row 0xee02b4496ee02b4496 0x109803a08109803a08,
    row 0x77015a32c77015a32c 0x880c21c10880c21c10,
    row 0x3bc0ad0593bc0ad059 0x440610e20440610e20,
    row 0x9da0568b29da0568b2 0x220328640220328640,
    row 0xced00b564ced00b564 0x1101b42801101b4280,
    row 0xe72805ac9e72805ac9 0x880fa1000880fa100,
    row 0x739422d92739422d92 0x84405d00184405d001,
    row 0x80f3a4a7480f3a4a74 0xa084048b0a084048b,
    row 0xc039c963ac039c963a 0x54400945054400945,
    row 0x605cd2c1d605cd2c1d 0x2a2011a202a2011a2,
    row 0x306e6590e306e6590e 0x8111020d18111020d1,
    row 0x18770b28718770b287 0x408884168408884168,
    row 0xc3b965430c3b96543 0xa004480b4a004480b4,
    row 0x61dec9a1061dec9a1 0x50421005a50421005a,
    row 0x34ed93d0034ed93d0 0x28212002d28212002d,
    row 0x1e7724e801e7724e8 0x141080316141080316,
    row 0x68c94438068c944380 0x1700b9c281700b9c28,
    row 0xb412e20c0b412e20c0 0xb811ce140b811ce14,
    row 0x5a25910605a2591060 0x85822e60a85822e60a,
    row 0x2d4b088302d4b08830 0xc28437205c28437205,
    row 0x169644418169644418 0xe1083b902e1083b902,
    row 0x8b2c8220c8b2c8220c 0x70901dc8170901dc81,
    row 0x45d92100645d921006 0xb8200ef40b8200ef40,
    row 0xa2b250803a2b250803 0x5c40276a05c40276a0,
    row 0xd16488501d16488501 0x2e0073a502e0073a50,
    row 0x928b82884928b82884 0x13460373013460373,
    row 0x2585c14422585c1442 0x25a301b9025a301b9,
    row 0x4b42c0a214b42c0a21 0x42d181dc042d181dc,
    row 0x966160510966160510 0x8168c0ee08168c0ee,
    row 0x2cf0902882cf090288 0x100b46077100b46077,
    row 0x593868044593868044 0x20458313b20458313b,
    row 0xb25c14022b25c14022 0x4022c199d4022c199d,
    row 0x64ae0a01164ae0a011 0x805140dce805140dce,
    row 0xc91705108c91705108 0xe8806e700e8806e7,
    row 0x42600e802b98a11725 0xb98a1172542600e802,
    row 0x213007404dc8528a4b 0xdc8528a4b213007404,
    row 0x109803a08ee02b4496 0xee02b4496109803a08,
    row 0x880c21c1077015a32c 0x77015a32c880c21c10,
    row 0x440610e203bc0ad059 0x3bc0ad059440610e20,
    row 0x2203286409da0568b2 0x9da0568b2220328640,
    row 0x1101b4280ced00b564 0xced00b5641101b4280,
    row 0x880fa100e72805ac9 0xe72805ac90880fa100,
    row 0x84405d001739422d92 0x739422d9284405d001,
    row 0xa084048b80f3a4a74 0x80f3a4a740a084048b,
    row 0x54400945c039c963a 0xc039c963a054400945,
    row 0x2a2011a2605cd2c1d 0x605cd2c1d02a2011a2,
    row 0x8111020d1306e6590e 0x306e6590e8111020d1,
    row 0x40888416818770b287 0x18770b287408884168,
    row 0xa004480b40c3b96543 0xc3b96543a004480b4,
    row 0x50421005a061dec9a1 0x61dec9a150421005a,
    row 0x28212002d034ed93d0 0x34ed93d028212002d,
    row 0x14108031601e7724e8 0x1e7724e8141080316,
    row 0x1700b9c2868c944380 0x68c9443801700b9c28,
    row 0xb811ce14b412e20c0 0xb412e20c00b811ce14,
    row 0x85822e60a5a2591060 0x5a259106085822e60a,
    row 0xc284372052d4b08830 0x2d4b08830c28437205,
    row 0xe1083b902169644418 0x169644418e1083b902,
    row 0x70901dc818b2c8220c 0x8b2c8220c70901dc81,
    row 0xb8200ef4045d921006 0x45d921006b8200ef40,
    row 0x5c40276a0a2b250803 0xa2b2508035c40276a0,
    row 0x2e0073a50d16488501 0xd164885012e0073a50,
    row 0x13460373928b82884 0x928b82884013460373,
    row 0x25a301b92585c1442 0x2585c1442025a301b9,
    row 0x42d181dc4b42c0a21 0x4b42c0a21042d181dc,
    row 0x8168c0ee966160510 0x96616051008168c0ee,
    row 0x100b460772cf090288 0x2cf090288100b46077,
    row 0x20458313b593868044 0x59386804420458313b,
    row 0x4022c199db25c14022 0xb25c140224022c199d,
    row 0x805140dce64ae0a011 0x64ae0a011805140dce,
    row 0xe8806e7c91705108 0xc9170510800e8806e7] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_50 : ∃ W, IsWeighingMatrix (n := 76) 50 W :=
  of_rows 76 50 (rotating_rows 19 #[
    (0xa4e09f22d460190451f, 0x5812204c28884021a20, 1),
    (0x2864120e48228f91080, 0xd689e890350d100c032, 2),
    (0x260181147d12068130a, 0x8448688241c97c8b5, 4),
    (0x8a3e0108b5a27ac091, 0x434404c030a19052704, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_50 : ∃ W, IsWeighingMatrix (n := 80) 50 W :=
  of_rows 80 50 #[
    row 0xb1c802837cb1c802837c 0x4a040404834a04040483,
    row 0xd8c40142f9d8c40142f9 0x25020a010625020a0106,
    row 0xec4200a1f3ec4200a1f3 0x128105020c128105020c,
    row 0xf6010053e6f6010053e6 0x9408280190940828019,
    row 0x7b00802bcd7b00802bcd 0x84804140328480414032,
    row 0x3d8040179b3d8040179b 0x424020a064424020a064,
    row 0x1ec0280b371ec0280b37 0xa1001050c8a1001050c8,
    row 0x8f4014066f8f4014066f 0x50a000299050a0002990,
    row 0xc7a00a00dfc7a00a00df 0x28500017202850001720,
    row 0x63d00501be63d00501be 0x9408080a419408080a41,
    row 0x13c6df101013c6df101 0x82920ca00082920ca0,
    row 0x9e3be680009e3be680 0x614418500061441850,
    row 0x6f17cd40006f17cd40 0x8010a830288010a83028,
    row 0x80378f98a080378f98a0 0x40085064144008506414,
    row 0x401bcf3450401bcf3450 0x202420c80a202420c80a,
    row 0x200dee6c28200dee6c28 0x10121190051012119005,
    row 0x1006fcdc141006fcdc14 0x8290322020829032202,
    row 0x82379bc0a082379bc0a 0x4148641010414864101,
    row 0x431b37c050431b37c05 0x20a4c8280020a4c8280,
    row 0x238d6fa020238d6fa02 0x1052905400105290540,
    row 0x2b7c0a44002b7c0a440 0x40483f188040483f1880,
    row 0x16f985020016f985020 0xa010678c40a010678c40,
    row 0x809f342810809f342810 0x5020cbc4205020cbc420,
    row 0x407e621408407e621408 0x28019de01028019de010,
    row 0xa03cd90804a03cd90804 0x140326f008140326f008,
    row 0x5039b484025039b48402 0xa064378040a06437804,
    row 0x28337a400128337a4001 0x50c81bc02050c81bc02,
    row 0x1426f522001426f52200 0x29908dc01029908dc01,
    row 0xa0df291000a0df29100 0x1720c6e0001720c6e00,
    row 0x51be14880051be14880 0x80a41e350080a41e3500,
    row 0xdf10100928df10100928 0x20c0a012c720c0a012c7,
    row 0xbe68000494be68000494 0x4180500b634180500b63,
    row 0x7cd408004a7cd408004a 0x83202007b183202007b1,
    row 0xf98a040025f98a040025 0x6501803d806501803d8,
    row 0xf345020212f345020212 0xca80401ec0ca80401ec,
    row 0xe6c2810109e6c2810109 0x19140200f619140200f6,
    row 0xcdc1408284cdc1408284 0x320a01007b320a01007b,
    row 0x9bc0a041429bc0a04142 0x640500823d640500823d,
    row 0x37c05020a137c05020a1 0xc80280431ec80280431e,
    row 0x6fa02012506fa0201250 0x904140218f904140218f,
    row 0x4a04040483b1c802837c 0xb1c802837c4a04040483,
    row 0x25020a0106d8c40142f9 0xd8c40142f925020a0106,
    row 0x128105020cec4200a1f3 0xec4200a1f3128105020c,
    row 0x940828019f6010053e6 0xf6010053e60940828019,
    row 0x84804140327b00802bcd 0x7b00802bcd8480414032,
    row 0x424020a0643d8040179b 0x3d8040179b424020a064,
    row 0xa1001050c81ec0280b37 0x1ec0280b37a1001050c8,
    row 0x50a00029908f4014066f 0x8f4014066f50a0002990,
    row 0x2850001720c7a00a00df 0xc7a00a00df2850001720,
    row 0x9408080a4163d00501be 0x63d00501be9408080a41,
    row 0x82920ca0013c6df101 0x13c6df1010082920ca0,
    row 0x61441850009e3be680 0x9e3be6800061441850,
    row 0x8010a83028006f17cd40 0x6f17cd408010a83028,
    row 0x400850641480378f98a0 0x80378f98a04008506414,
    row 0x202420c80a401bcf3450 0x401bcf3450202420c80a,
    row 0x1012119005200dee6c28 0x200dee6c281012119005,
    row 0x8290322021006fcdc14 0x1006fcdc140829032202,
    row 0x414864101082379bc0a 0x82379bc0a0414864101,
    row 0x20a4c82800431b37c05 0x431b37c05020a4c8280,
    row 0x1052905400238d6fa02 0x238d6fa020105290540,
    row 0x40483f188002b7c0a440 0x2b7c0a44040483f1880,
    row 0xa010678c40016f985020 0x16f985020a010678c40,
    row 0x5020cbc420809f342810 0x809f3428105020cbc420,
    row 0x28019de010407e621408 0x407e62140828019de010,
    row 0x140326f008a03cd90804 0xa03cd90804140326f008,
    row 0xa064378045039b48402 0x5039b484020a06437804,
    row 0x50c81bc0228337a4001 0x28337a4001050c81bc02,
    row 0x29908dc011426f52200 0x1426f52200029908dc01,
    row 0x1720c6e000a0df29100 0xa0df2910001720c6e00,
    row 0x80a41e3500051be14880 0x51be1488080a41e3500,
    row 0x20c0a012c7df10100928 0xdf1010092820c0a012c7,
    row 0x4180500b63be68000494 0xbe680004944180500b63,
    row 0x83202007b17cd408004a 0x7cd408004a83202007b1,
    row 0x6501803d8f98a040025 0xf98a04002506501803d8,
    row 0xca80401ecf345020212 0xf3450202120ca80401ec,
    row 0x19140200f6e6c2810109 0xe6c281010919140200f6,
    row 0x320a01007bcdc1408284 0xcdc1408284320a01007b,
    row 0x640500823d9bc0a04142 0x9bc0a04142640500823d,
    row 0xc80280431e37c05020a1 0x37c05020a1c80280431e,
    row 0x904140218f6fa0201250 0x6fa0201250904140218f] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_50 : ∃ W, IsWeighingMatrix (n := 84) 50 W :=
  of_rows 84 50 (rotating_rows 21 #[
    (0x81420138088616ead685a, 0x200192058450c11000724, 1),
    (0x44340c08501ad0b486088, 0x2203913000800e4830b75, 2),
    (0x5768635a1689800481611, 0x8830801c92042804e022, 4),
    (0x6b42d044184880e440032, 0x3922bb43110d0302840, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_50 : ∃ W, IsWeighingMatrix (n := 88) 50 W :=
  of_rows 88 50 #[
    row 0x18806476c9518806476c95 0x102038902001020389020,
    row 0xc50323b12b0c50323b12b 0x8101c4840008101c4840,
    row 0x628191da560628191da56 0x4082e2080004082e2080,
    row 0x83040e8ecac83040e8ecac 0x20417110000204171100,
    row 0x4192074715941920747159 0x800020b8a00800020b8a00,
    row 0x20d901a3ab220d901a3ab2 0x4000125c4004000125c400,
    row 0x106c82d1d64106c82d1d64 0x2000092e0012000092e001,
    row 0x88264368ac988264368ac9 0x1000049700210000497002,
    row 0xc40323b4592c40323b4592 0x810004b8040810004b804,
    row 0x620191da325620191da325 0x408022580804080225808,
    row 0x3100c8ed64a3100c8ed64a 0x204031281002040312810,
    row 0x82324af120082324af12 0x4c0100100ed4c0100100ed,
    row 0x411895b8900411895b89 0x2600802047626008020476,
    row 0x208d2b5c400208d2b5c4 0x1300404023b1300404023b,
    row 0x801046562e2801046562e2 0x980208051d0980208051d,
    row 0x401820ac971401820ac971 0x4c0110068e04c0110068e,
    row 0x200c11594b8200c11594b8 0x2600a0034702600a00347,
    row 0x10060ab225c10060ab225c 0x81200400da381200400da3,
    row 0x803056492e0803056492e 0xc09000016d1c09000016d1,
    row 0x41182c9097041182c9097 0x6048000276860480002768,
    row 0x208c192c4b0208c192c4b 0x302400043b4302400043b4,
    row 0x104632562501046325625 0x980200081da980200081da,
    row 0x5b9254200805b925420080 0xa4608046019a4608046019,
    row 0x2dc4ac100402dc4ac10040 0xd221002340cd221002340c,
    row 0x16e9580802016e95808020 0xe9020011a06e9020011a06,
    row 0x8b72b0040108b72b004010 0x7484020890374840208903,
    row 0xc5a56402008c5a56402008 0x3a4803044813a480304481,
    row 0xe2cac801004e2cac801004 0x1d3001826401d300182640,
    row 0x7175900080271759000802 0x8e8004c13208e8004c1320,
    row 0xb8ab2600001b8ab2600001 0x4740086099047400860990,
    row 0xdc564900400dc564900400 0x23a012300c823a012300c8,
    row 0x6e2c94802006e2c9480200 0x91c0211806491c02118064,
    row 0xb7192840100b7192840100 0x48e0408c03248e0408c032,
    row 0x92b48d3000892b48d30008 0x40b70020c4040b70020c4,
    row 0x257a4498004257a4498004 0x805b8010620805b801062,
    row 0x4add204c0024add204c002 0x1002dc008311002dc00831,
    row 0x958e9026001958e9026001 0x20116e0041820116e00418,
    row 0x2b2748134002b274813400 0x4018b50020c4018b50020c,
    row 0x5643a409a005643a409a00 0x801c5880106801c5880106,
    row 0xac91d204900ac91d204900 0x2e2c40083002e2c40083,
    row 0x5928eb020805928eb02080 0x57142044100571420441,
    row 0xb2447581040b2447581040 0x9b8810620009b8810620,
    row 0x64b238c082064b238c0820 0x10dc408310010dc408310,
    row 0xc9491e60010c9491e60010 0x216e0041880216e004188,
    row 0x102038902018806476c95 0x18806476c9501020389020,
    row 0x8101c48400c50323b12b 0xc50323b12b008101c4840,
    row 0x4082e20800628191da56 0x628191da56004082e2080,
    row 0x20417110083040e8ecac 0x83040e8ecac00204171100,
    row 0x800020b8a0041920747159 0x41920747159800020b8a00,
    row 0x4000125c40020d901a3ab2 0x20d901a3ab24000125c400,
    row 0x2000092e001106c82d1d64 0x106c82d1d642000092e001,
    row 0x1000049700288264368ac9 0x88264368ac910000497002,
    row 0x810004b804c40323b4592 0xc40323b45920810004b804,
    row 0x4080225808620191da325 0x620191da32504080225808,
    row 0x20403128103100c8ed64a 0x3100c8ed64a02040312810,
    row 0x4c0100100ed0082324af12 0x82324af124c0100100ed,
    row 0x2600802047600411895b89 0x411895b8926008020476,
    row 0x1300404023b00208d2b5c4 0x208d2b5c41300404023b,
    row 0x980208051d801046562e2 0x801046562e20980208051d,
    row 0x4c0110068e401820ac971 0x401820ac97104c0110068e,
    row 0x2600a00347200c11594b8 0x200c11594b802600a00347,
    row 0x81200400da310060ab225c 0x10060ab225c81200400da3,
    row 0xc09000016d10803056492e 0x803056492ec09000016d1,
    row 0x60480002768041182c9097 0x41182c909760480002768,
    row 0x302400043b40208c192c4b 0x208c192c4b302400043b4,
    row 0x980200081da01046325625 0x1046325625980200081da,
    row 0xa46080460195b925420080 0x5b925420080a4608046019,
    row 0xd221002340c2dc4ac10040 0x2dc4ac10040d221002340c,
    row 0xe9020011a0616e95808020 0x16e95808020e9020011a06,
    row 0x748402089038b72b004010 0x8b72b00401074840208903,
    row 0x3a480304481c5a56402008 0xc5a564020083a480304481,
    row 0x1d300182640e2cac801004 0xe2cac8010041d300182640,
    row 0x8e8004c132071759000802 0x717590008028e8004c1320,
    row 0x47400860990b8ab2600001 0xb8ab260000147400860990,
    row 0x23a012300c8dc564900400 0xdc56490040023a012300c8,
    row 0x91c021180646e2c9480200 0x6e2c948020091c02118064,
    row 0x48e0408c032b7192840100 0xb719284010048e0408c032,
    row 0x40b70020c492b48d30008 0x92b48d30008040b70020c4,
    row 0x805b801062257a4498004 0x257a44980040805b801062,
    row 0x1002dc008314add204c002 0x4add204c0021002dc00831,
    row 0x20116e00418958e9026001 0x958e902600120116e00418,
    row 0x4018b50020c2b274813400 0x2b2748134004018b50020c,
    row 0x801c58801065643a409a00 0x5643a409a00801c5880106,
    row 0x2e2c40083ac91d204900 0xac91d204900002e2c40083,
    row 0x5714204415928eb02080 0x5928eb0208000571420441,
    row 0x9b8810620b2447581040 0xb2447581040009b8810620,
    row 0x10dc40831064b238c0820 0x64b238c0820010dc408310,
    row 0x216e004188c9491e60010 0xc9491e600100216e004188] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_50 : ∃ W, IsWeighingMatrix (n := 92) 50 W :=
  of_rows 92 50 (rotating_rows 23 #[
    (0x84a820088102f60a165479, 0xc5100824000590870808902, 1),
    (0x40004882a420b2a3cb210e1, 0x1022012011440448105ec14, 2),
    (0x141bd05951e640228890001, 0x43842602240905484002204, 4),
    (0x2ca8f287084c40880628804, 0x112042837a100012042541, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_50 : ∃ W, IsWeighingMatrix (n := 96) 50 W :=
  of_rows 96 50 #[
    row 0x200e14fa6020200e14fa6020 0x8001aa0190808001aa019080,
    row 0x10070a7d304010070a7d3040 0x4000d580c1004000d580c100,
    row 0x80385be9080080385be9080 0x20086a40620020086a406200,
    row 0x409c2df41000409c2df4100 0x100435203400100435203400,
    row 0x204e16fa2000204e16fa200 0x80a1a901800080a1a901800,
    row 0x10a7037d400010a7037d400 0x4050dc8000104050dc80001,
    row 0x85389be8000085389be800 0x20a86640002020a86640002,
    row 0x429c4df00100429c4df001 0x10543320004010543320004,
    row 0x214ea6f00200214ea6f002 0x8aa1190008008aa1190008,
    row 0x10a7d370040010a7d37004 0x4d500c8010004d500c8010,
    row 0x800853e9b008800853e9b008 0x26a80640200026a8064020,
    row 0x400c29f4d010400c29f4d010 0x1354032040001354032040,
    row 0x2ac0020200192ac002020019 0x943800080fa6943800080fa6,
    row 0x15600104080c15600104080c 0xca14001007d3ca14001007d3,
    row 0xab8000804060ab800080406 0xe50200200be9e50200200be9,
    row 0x855400100203855400100203 0x728100400df4728100400df4,
    row 0xc2a200200901c2a200200901 0x3940808006fa3940808006fa,
    row 0x615100400c80615100400c80 0x1ca04000137d1ca04000137d,
    row 0xb0a080800640b0a080800640 0xe50200029be0e50200029be,
    row 0x585040001320585040001320 0x8720100044df8720100044df,
    row 0xac2020002190ac2020002190 0x439008008a6f439008008a6f,
    row 0x5610100040c85610100040c8 0xa1c004010d37a1c004010d37,
    row 0xab0008008064ab0008008064 0x50e002020e9b50e002020e9b,
    row 0x558004010032558004010032 0x287001040f4d287001040f4d,
    row 0xb2f0208001aab2f0208001aa 0x4c0080002e144c0080002e14,
    row 0xd970404000d5d970404000d5 0x26010000170a26010000170a,
    row 0xecb08020086aecb08020086a 0x130200800385130200800385,
    row 0xf65100100435f65100100435 0x984004009c20984004009c2,
    row 0xfb2200080a1afb2200080a1a 0x4c8002004e104c8002004e1,
    row 0x7d940004050d7d940004050d 0x26001100a70026001100a70,
    row 0xbec800020a86bec800020a86 0x13002080538013002080538,
    row 0x5f60010105435f6001010543 0x80900404029c80900404029c,
    row 0x2fb002008aa12fb002008aa1 0xc0400802014ec0400802014e,
    row 0x97d004004d5097d004004d50 0x6020100100a76020100100a7,
    row 0xcbe0080026a8cbe0080026a8 0x301020008853301020008853,
    row 0x65f01000135465f010001354 0x980040004c29980040004c29,
    row 0x204c09438000204c0943800 0x80b2f2ac200080b2f2ac200,
    row 0x40260ca1400040260ca1400 0x100d97156100100d97156100,
    row 0x80130e50200080130e50200 0x200ecb0ab080200ecb0ab080,
    row 0x100098728100100098728100 0x400f65855040400f65855040,
    row 0x20004c39408020004c394080 0x800fb2c2a020800fb2c2a020,
    row 0x4000261ca0404000261ca040 0x17d96150100017d9615010,
    row 0x8000130e50208000130e5020 0x2becb0a008002becb0a008,
    row 0x1809872010001809872010 0x45f65850040045f6585004,
    row 0x2c04439008002c04439008 0x82fbac20020082fbac2002,
    row 0x4602a1c004004602a1c004 0x1097d56100101097d561001,
    row 0x830150e00200830150e002 0x20cbeab0800020cbeab0800,
    row 0x10980287001010980287001 0x4065f55840004065f558400,
    row 0x8001aa019080200e14fa6020 0x200e14fa60208001aa019080,
    row 0x4000d580c10010070a7d3040 0x10070a7d30404000d580c100,
    row 0x20086a406200080385be9080 0x80385be908020086a406200,
    row 0x1004352034000409c2df4100 0x409c2df4100100435203400,
    row 0x80a1a9018000204e16fa200 0x204e16fa200080a1a901800,
    row 0x4050dc80001010a7037d400 0x10a7037d40004050dc80001,
    row 0x20a866400020085389be800 0x85389be800020a86640002,
    row 0x1054332000400429c4df001 0x429c4df001010543320004,
    row 0x8aa119000800214ea6f002 0x214ea6f002008aa1190008,
    row 0x4d500c80100010a7d37004 0x10a7d37004004d500c8010,
    row 0x26a8064020800853e9b008 0x800853e9b0080026a8064020,
    row 0x1354032040400c29f4d010 0x400c29f4d010001354032040,
    row 0x943800080fa62ac002020019 0x2ac002020019943800080fa6,
    row 0xca14001007d315600104080c 0x15600104080cca14001007d3,
    row 0xe50200200be90ab800080406 0xab800080406e50200200be9,
    row 0x728100400df4855400100203 0x855400100203728100400df4,
    row 0x3940808006fac2a200200901 0xc2a2002009013940808006fa,
    row 0x1ca04000137d615100400c80 0x615100400c801ca04000137d,
    row 0xe50200029beb0a080800640 0xb0a0808006400e50200029be,
    row 0x8720100044df585040001320 0x5850400013208720100044df,
    row 0x439008008a6fac2020002190 0xac2020002190439008008a6f,
    row 0xa1c004010d375610100040c8 0x5610100040c8a1c004010d37,
    row 0x50e002020e9bab0008008064 0xab000800806450e002020e9b,
    row 0x287001040f4d558004010032 0x558004010032287001040f4d,
    row 0x4c0080002e14b2f0208001aa 0xb2f0208001aa4c0080002e14,
    row 0x26010000170ad970404000d5 0xd970404000d526010000170a,
    row 0x130200800385ecb08020086a 0xecb08020086a130200800385,
    row 0x984004009c2f65100100435 0xf651001004350984004009c2,
    row 0x4c8002004e1fb2200080a1a 0xfb2200080a1a04c8002004e1,
    row 0x26001100a707d940004050d 0x7d940004050d026001100a70,
    row 0x13002080538bec800020a86 0xbec800020a86013002080538,
    row 0x80900404029c5f6001010543 0x5f600101054380900404029c,
    row 0xc0400802014e2fb002008aa1 0x2fb002008aa1c0400802014e,
    row 0x6020100100a797d004004d50 0x97d004004d506020100100a7,
    row 0x301020008853cbe0080026a8 0xcbe0080026a8301020008853,
    row 0x980040004c2965f010001354 0x65f010001354980040004c29,
    row 0x80b2f2ac2000204c0943800 0x204c0943800080b2f2ac200,
    row 0x100d97156100040260ca1400 0x40260ca1400100d97156100,
    row 0x200ecb0ab080080130e50200 0x80130e50200200ecb0ab080,
    row 0x400f65855040100098728100 0x100098728100400f65855040,
    row 0x800fb2c2a02020004c394080 0x20004c394080800fb2c2a020,
    row 0x17d96150104000261ca040 0x4000261ca0400017d9615010,
    row 0x2becb0a0088000130e5020 0x8000130e5020002becb0a008,
    row 0x45f6585004001809872010 0x18098720100045f6585004,
    row 0x82fbac2002002c04439008 0x2c044390080082fbac2002,
    row 0x1097d561001004602a1c004 0x4602a1c00401097d561001,
    row 0x20cbeab080000830150e002 0x830150e002020cbeab0800,
    row 0x4065f558400010980287001 0x1098028700104065f558400] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_50 : ∃ W, IsWeighingMatrix (n := 100) 50 W :=
  of_rows 100 50 (rotating_rows 25 #[
    (0x9000551211df682284223880, 0x2408402c06020030500490310, 1),
    (0x80c069400120447100018280, 0xf710910042048920621b41142, 2),
    (0xa14416888e200021024b01808, 0xa0c01240c40a00091448477, 4),
    (0x111c400050603dc4244481080, 0x24818850a20b420301a12000a, 8)]) (by decide) (by decide +kernel)

theorem weight50 (m : ℕ) (hw : 50 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 50 W := by
  apply of_interval 13 50 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W52_50
  · exact W56_50
  · exact W60_50
  · exact W64_50
  · exact W68_50
  · exact W72_50
  · exact W76_50
  · exact W80_50
  · exact W84_50
  · exact W88_50
  · exact W92_50
  · exact W96_50
  · exact W100_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_51 : ∃ W, IsWeighingMatrix (n := 52) 51 W :=
  of_rows 52 51 (rotating_rows 13 #[
    (0xb23f5ee3d88e9, 0x4dc0a11c27714, 1),
    (0x10a78991d2e13, 0xef58766e291ec, 2),
    (0x9bc23a43b2284, 0x643dc53c4dd7b, 4),
    (0x474b21fbd69b8, 0xb8a4de0429647, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_51 : ∃ W, IsWeighingMatrix (n := 56) 51 W :=
  of_rows 56 51 (rotating_rows 14 #[
    (0xdbf191ac1af159, 0x24046a53e10ea2, 1),
    (0x52b27edc564f84, 0x2c4d0123a8b06b, 2),
    (0xeb0715940486a5, 0x10f8ea29fb591a, 4),
    (0xc56443e2c4c901, 0x3a8bac152b36fc, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_51 : ∃ W, IsWeighingMatrix (n := 60) 51 W :=
  of_rows 60 51 (rotating_rows 15 #[
    (0xba348ecb8e7892d, 0x14971247185282, 1),
    (0xc91d58b84968e30, 0x26e2250294171cf, 2),
    (0xf9c624b44a05c49, 0x6394a0ab1723b2, 4),
    (0x125a0c709b880a4, 0xa505f38f2475d1a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_51 : ∃ W, IsWeighingMatrix (n := 64) 51 W :=
  of_rows 64 51 (rotating_rows 16 #[
    (0x48f9504d9705cceb, 0xb3062d3000283214, 1),
    (0x65a4f89cceb0028, 0x5905b06632149705, 2),
    (0xd074ccebb0662d30, 0xa0032144f89504d, 4),
    (0xcceb0a005905b306, 0x3214d074065a48f9, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_51 : ∃ W, IsWeighingMatrix (n := 68) 51 W :=
  of_rows 68 51 (rotating_rows 17 #[
    (0x619decfae080500f4, 0x9e62130504028a809, 1),
    (0x14193730e01e82014, 0xebe6c8cf150130402, 2),
    (0xa010403d246784c14, 0x14022a025b987b3eb, 4),
    (0x807a0a013af9b3cc4, 0x5404d00805064c33b, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_51 : ∃ W, IsWeighingMatrix (n := 72) 51 W :=
  of_rows 72 51 (rotating_rows 18 #[
    (0xa1e2532c833223eb16, 0x16158c0020054010e9, 1),
    (0x2001b23c2fac580150, 0x9a64d434043a4cc88, 2),
    (0x899beb16350d0c002, 0x540010e9c8f0932c8, 4),
    (0xfac58150009a645856, 0x43a422662001a8789, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_51 : ∃ W, IsWeighingMatrix (n := 76) 51 W :=
  of_rows 76 51 (rotating_rows 19 #[
    (0xf6d8f0600b549c80070, 0x927010250ab6304400, 1),
    (0x14811e36dc0038156c6, 0xa00c01c92022006a939, 2),
    (0xce4aa001c0392404094, 0x31b5411003c6dbc1802, 4),
    (0xe0636aa803004938, 0x88019c95452047b6c7, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_51 : ∃ W, IsWeighingMatrix (n := 80) 51 W :=
  of_rows 80 51 #[
    row 0x180b4180b4180b400000 0xe7a43e7a43e7a4300000,
    row 0x88249882498824900000 0x73d2673d2673d2600000,
    row 0xc0132c0132c013200000 0x3de8c3de8c3de8c00000,
    row 0x60285602856028500000 0x9ed589ed589ed5800000,
    row 0x3014a3014a3014a00000 0xcf4b1cf4b1cf4b100000,
    row 0xbb292bb292bb29200000 0x4c6504c6504c6500000,
    row 0xd9929d9929d992900000 0x64d2064d2064d200000,
    row 0xe8e54e8e54e8e5400000 0x7189071890718900000,
    row 0xf44aaf44aaf44aa00000 0x3b1403b1403b1400000,
    row 0x7e1457e1457e14500000 0x1e2a01e2a01e2a00000,
    row 0x5527e5527e5527e00000 0xa0d80a0d80a0d8000000,
    row 0x2a72f2a72f2a72f00000 0x518c0518c0518c000000,
    row 0x94b9794b9794b9700000 0x2b0602b0602b06000000,
    row 0x495db495db495db00000 0x96220962209622000000,
    row 0xa28fda28fda28fd00000 0x4c7004c7004c70000000,
    row 0xa501ca501ca501c00000 0x1aae31aae31aae300000,
    row 0x4a80e4a80e4a80e00000 0x31771317713177100000,
    row 0x91407914079140700000 0x64bb864bb864bb800000,
    row 0x2c8132c8132c81300000 0xc27ccc27ccc27cc00000,
    row 0x52419524195241900000 0x8d1e68d1e68d1e600000,
    row 0xe7a43180b400000e7a43 0x180b4e7a4300000180b4,
    row 0x73d26882490000073d26 0x8824973d260000088249,
    row 0x3de8cc0132000003de8c 0xc01323de8c00000c0132,
    row 0x9ed5860285000009ed58 0x602859ed580000060285,
    row 0xcf4b13014a00000cf4b1 0x3014acf4b1000003014a,
    row 0x4c65bb2920000004c65 0xbb29204c6500000bb292,
    row 0x64d2d992900000064d2 0xd9929064d200000d9929,
    row 0x7189e8e540000007189 0xe8e540718900000e8e54,
    row 0x3b14f44aa0000003b14 0xf44aa03b1400000f44aa,
    row 0x1e2a7e1450000001e2a 0x7e14501e2a000007e145,
    row 0xa0d805527e00000a0d80 0x5527ea0d80000005527e,
    row 0x518c02a72f00000518c0 0x2a72f518c0000002a72f,
    row 0x2b06094b97000002b060 0x94b972b0600000094b97,
    row 0x96220495db0000096220 0x495db9622000000495db,
    row 0x4c700a28fd000004c700 0xa28fd4c70000000a28fd,
    row 0x1aae3a501c000001aae3 0xa501c1aae300000a501c,
    row 0x317714a80e0000031771 0x4a80e31771000004a80e,
    row 0x64bb8914070000064bb8 0x9140764bb80000091407,
    row 0xc27cc2c81300000c27cc 0x2c813c27cc000002c813,
    row 0x8d1e652419000008d1e6 0x524198d1e60000052419,
    row 0x180b400000e7a43e7a43 0xe7a4300000180b4180b4,
    row 0x882490000073d2673d26 0x73d26000008824988249,
    row 0xc0132000003de8c3de8c 0x3de8c00000c0132c0132,
    row 0x60285000009ed589ed58 0x9ed58000006028560285,
    row 0x3014a00000cf4b1cf4b1 0xcf4b1000003014a3014a,
    row 0xbb2920000004c6504c65 0x4c6500000bb292bb292,
    row 0xd992900000064d2064d2 0x64d200000d9929d9929,
    row 0xe8e54000000718907189 0x718900000e8e54e8e54,
    row 0xf44aa0000003b1403b14 0x3b1400000f44aaf44aa,
    row 0x7e1450000001e2a01e2a 0x1e2a000007e1457e145,
    row 0x5527e00000a0d80a0d80 0xa0d80000005527e5527e,
    row 0x2a72f00000518c0518c0 0x518c0000002a72f2a72f,
    row 0x94b97000002b0602b060 0x2b0600000094b9794b97,
    row 0x495db000009622096220 0x9622000000495db495db,
    row 0xa28fd000004c7004c700 0x4c70000000a28fda28fd,
    row 0xa501c000001aae31aae3 0x1aae300000a501ca501c,
    row 0x4a80e000003177131771 0x31771000004a80e4a80e,
    row 0x914070000064bb864bb8 0x64bb8000009140791407,
    row 0x2c81300000c27ccc27cc 0xc27cc000002c8132c813,
    row 0x52419000008d1e68d1e6 0x8d1e6000005241952419,
    row 0xe7a43180b4e7a43 0x180b4e7a43180b4,
    row 0x73d268824973d26 0x8824973d2688249,
    row 0x3de8cc01323de8c 0xc01323de8cc0132,
    row 0x9ed58602859ed58 0x602859ed5860285,
    row 0xcf4b13014acf4b1 0x3014acf4b13014a,
    row 0x4c65bb29204c65 0xbb29204c65bb292,
    row 0x64d2d9929064d2 0xd9929064d2d9929,
    row 0x7189e8e5407189 0xe8e5407189e8e54,
    row 0x3b14f44aa03b14 0xf44aa03b14f44aa,
    row 0x1e2a7e14501e2a 0x7e14501e2a7e145,
    row 0xa0d805527ea0d80 0x5527ea0d805527e,
    row 0x518c02a72f518c0 0x2a72f518c02a72f,
    row 0x2b06094b972b060 0x94b972b06094b97,
    row 0x96220495db96220 0x495db96220495db,
    row 0x4c700a28fd4c700 0xa28fd4c700a28fd,
    row 0x1aae3a501c1aae3 0xa501c1aae3a501c,
    row 0x317714a80e31771 0x4a80e317714a80e,
    row 0x64bb89140764bb8 0x9140764bb891407,
    row 0xc27cc2c813c27cc 0x2c813c27cc2c813,
    row 0x8d1e6524198d1e6 0x524198d1e652419] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_51 : ∃ W, IsWeighingMatrix (n := 84) 51 W :=
  of_rows 84 51 (rotating_rows 21 #[
    (0x220769651f68420943cc0, 0x118101ac091110008234, 1),
    (0x206b02dc08a8798088880, 0x5f14d1031001046942104, 2),
    (0x9042150f3008188006b02, 0x8888208d16e0445947d, 4),
    (0xa1e600044457c53402302, 0x411a48210881ac0440ed, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_51 : ∃ W, IsWeighingMatrix (n := 88) 51 W :=
  of_rows 88 51 (rotating_rows 22 #[
    (0x30584490546c0bc5818885, 0x4f800805a8828000486208, 1),
    (0x8ad0110d06062214a0001, 0x315048800f921882302f16, 2),
    (0xb47a04188852003e405a88, 0x4000288620844341890546, 4),
    (0x622150000a3150493e002, 0x218822d1e8108ad00c1611, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_51 : ∃ W, IsWeighingMatrix (n := 92) 51 W :=
  of_rows 92 51 (rotating_rows 23 #[
    (0x9304423fc1aa00200f38221, 0x4c209040325440401080510, 1),
    (0x5498058441939c110880802, 0x2b07f812086440288400401, 2),
    (0xc01001ce08842410c900c95, 0x200808201443088320ff06a, 4),
    (0xe70442401010ac1fe261048, 0x100a2180200152601498221, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_51 : ∃ W, IsWeighingMatrix (n := 96) 51 W :=
  of_rows 96 51 #[
    row 0xc02680c02680c0268000000 0xe3c911e3c911e3c911000000,
    row 0x840911840911840911000000 0x71e4a271e4a271e4a2000000,
    row 0xc004a2c004a2c004a2000000 0x38f24538f24538f245000000,
    row 0x600245600245600245000000 0x1e790a1e790a1e790a000000,
    row 0x30090a30090a30090a000000 0x8f34948f34948f3494000000,
    row 0x180494180494180494000000 0xc79268c79268c79268000000,
    row 0x9d8a249d8a249d8a24000000 0x23449023449023449000000,
    row 0xccc452ccc452ccc452000000 0x318a40318a40318a4000000,
    row 0xe46889e46889e46889000000 0x38152038152038152000000,
    row 0xf03164f03164f03164000000 0x1c28901c28901c289000000,
    row 0x7a12927a12927a1292000000 0xe52400e52400e524000000,
    row 0x3f05093f05093f0509000000 0x7a12007a12007a12000000,
    row 0x4a88fc4a88fc4a88fc000000 0x911600911600911600000000,
    row 0x251c5e251c5e251c5e000000 0x4a23004a23004a2300000000,
    row 0x922e0f922e0f922e0f000000 0x245180245180245180000000,
    row 0x485727485727485727000000 0x90a0c090a0c090a0c0000000,
    row 0x24a3b324a3b324a3b3000000 0x494840494840494840000000,
    row 0x9141f99141f99141f9000000 0x268c00268c00268c00000000,
    row 0xa24038a24038a24038000000 0x4529c34529c34529c3000000,
    row 0x45201c45201c45201c000000 0x889ce1889ce1889ce1000000,
    row 0x88900e88900e88900e000000 0x164e70164e70164e70000000,
    row 0x164007164007164007000000 0x292f18292f18292f18000000,
    row 0x292023292023292023000000 0x50978c50978c50978c000000,
    row 0x509031509031509031000000 0xa243c6a243c6a243c6000000,
    row 0xe3c9110c0268000000e3c911 0xc0268e3c9110000000c0268,
    row 0x71e4a284091100000071e4a2 0x84091171e4a2000000840911,
    row 0x38f245c004a200000038f245 0xc004a238f245000000c004a2,
    row 0x1e790a6002450000001e790a 0x6002451e790a000000600245,
    row 0x8f349430090a0000008f3494 0x30090a8f349400000030090a,
    row 0xc79268180494000000c79268 0x180494c79268000000180494,
    row 0x234499d8a24000000023449 0x9d8a240234490000009d8a24,
    row 0x318a4ccc4520000000318a4 0xccc4520318a4000000ccc452,
    row 0x38152e46889000000038152 0xe46889038152000000e46889,
    row 0x1c289f0316400000001c289 0xf0316401c289000000f03164,
    row 0xe5247a129200000000e524 0x7a129200e5240000007a1292,
    row 0x7a123f0509000000007a12 0x3f0509007a120000003f0509,
    row 0x9116004a88fc000000911600 0x4a88fc9116000000004a88fc,
    row 0x4a2300251c5e0000004a2300 0x251c5e4a2300000000251c5e,
    row 0x245180922e0f000000245180 0x922e0f245180000000922e0f,
    row 0x90a0c048572700000090a0c0 0x48572790a0c0000000485727,
    row 0x49484024a3b3000000494840 0x24a3b349484000000024a3b3,
    row 0x268c009141f9000000268c00 0x9141f9268c000000009141f9,
    row 0x4529c3a240380000004529c3 0xa240384529c3000000a24038,
    row 0x889ce145201c000000889ce1 0x45201c889ce100000045201c,
    row 0x164e7088900e000000164e70 0x88900e164e7000000088900e,
    row 0x292f18164007000000292f18 0x164007292f18000000164007,
    row 0x50978c29202300000050978c 0x29202350978c000000292023,
    row 0xa243c6509031000000a243c6 0x509031a243c6000000509031,
    row 0xc0268000000e3c911e3c911 0xe3c9110000000c02680c0268,
    row 0x84091100000071e4a271e4a2 0x71e4a2000000840911840911,
    row 0xc004a200000038f24538f245 0x38f245000000c004a2c004a2,
    row 0x6002450000001e790a1e790a 0x1e790a000000600245600245,
    row 0x30090a0000008f34948f3494 0x8f349400000030090a30090a,
    row 0x180494000000c79268c79268 0xc79268000000180494180494,
    row 0x9d8a24000000023449023449 0x234490000009d8a249d8a24,
    row 0xccc4520000000318a40318a4 0x318a4000000ccc452ccc452,
    row 0xe46889000000038152038152 0x38152000000e46889e46889,
    row 0xf0316400000001c28901c289 0x1c289000000f03164f03164,
    row 0x7a129200000000e52400e524 0xe5240000007a12927a1292,
    row 0x3f0509000000007a12007a12 0x7a120000003f05093f0509,
    row 0x4a88fc000000911600911600 0x9116000000004a88fc4a88fc,
    row 0x251c5e0000004a23004a2300 0x4a2300000000251c5e251c5e,
    row 0x922e0f000000245180245180 0x245180000000922e0f922e0f,
    row 0x48572700000090a0c090a0c0 0x90a0c0000000485727485727,
    row 0x24a3b3000000494840494840 0x49484000000024a3b324a3b3,
    row 0x9141f9000000268c00268c00 0x268c000000009141f99141f9,
    row 0xa240380000004529c34529c3 0x4529c3000000a24038a24038,
    row 0x45201c000000889ce1889ce1 0x889ce100000045201c45201c,
    row 0x88900e000000164e70164e70 0x164e7000000088900e88900e,
    row 0x164007000000292f18292f18 0x292f18000000164007164007,
    row 0x29202300000050978c50978c 0x50978c000000292023292023,
    row 0x509031000000a243c6a243c6 0xa243c6000000509031509031,
    row 0xe3c9110c0268e3c911 0xc0268e3c9110c0268,
    row 0x71e4a284091171e4a2 0x84091171e4a2840911,
    row 0x38f245c004a238f245 0xc004a238f245c004a2,
    row 0x1e790a6002451e790a 0x6002451e790a600245,
    row 0x8f349430090a8f3494 0x30090a8f349430090a,
    row 0xc79268180494c79268 0x180494c79268180494,
    row 0x234499d8a24023449 0x9d8a240234499d8a24,
    row 0x318a4ccc4520318a4 0xccc4520318a4ccc452,
    row 0x38152e46889038152 0xe46889038152e46889,
    row 0x1c289f0316401c289 0xf0316401c289f03164,
    row 0xe5247a129200e524 0x7a129200e5247a1292,
    row 0x7a123f0509007a12 0x3f0509007a123f0509,
    row 0x9116004a88fc911600 0x4a88fc9116004a88fc,
    row 0x4a2300251c5e4a2300 0x251c5e4a2300251c5e,
    row 0x245180922e0f245180 0x922e0f245180922e0f,
    row 0x90a0c048572790a0c0 0x48572790a0c0485727,
    row 0x49484024a3b3494840 0x24a3b349484024a3b3,
    row 0x268c009141f9268c00 0x9141f9268c009141f9,
    row 0x4529c3a240384529c3 0xa240384529c3a24038,
    row 0x889ce145201c889ce1 0x45201c889ce145201c,
    row 0x164e7088900e164e70 0x88900e164e7088900e,
    row 0x292f18164007292f18 0x164007292f18164007,
    row 0x50978c29202350978c 0x29202350978c292023,
    row 0xa243c6509031a243c6 0x509031a243c6509031] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_51 : ∃ W, IsWeighingMatrix (n := 100) 51 W :=
  of_rows 100 51 (rotating_rows 25 #[
    (0x8000047097ab872e248042028, 0x100c681048c05a6200d00, 1),
    (0x4102c644000000840504602d3, 0xbabd218100000401a00397124, 2),
    (0x12474e01080a008000031a041, 0x65a0310803402200001c25eae, 4),
    (0x2101432d018aeaf486000020, 0x1006800923a71040b19000008, 8)]) (by decide) (by decide +kernel)

theorem weight51 (m : ℕ) (hw : 51 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 51 W := by
  apply of_interval 13 51 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W52_51
  · exact W56_51
  · exact W60_51
  · exact W64_51
  · exact W68_51
  · exact W72_51
  · exact W76_51
  · exact W80_51
  · exact W84_51
  · exact W88_51
  · exact W92_51
  · exact W96_51
  · exact W100_51

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W52_52 : ∃ W, IsWeighingMatrix (n := 52) 52 W :=
  of_rows 52 52 #[
    row 0xffffffbffffff 0x4000000,
    row 0x51b14f546c53f 0xae4eb0ab93ac0,
    row 0xa3229ee8c8a7f 0x5cdd611737580,
    row 0x4e072dd381cbf 0xb1f8d22c7e340,
    row 0x944c5be51317f 0x6bb3a41aece80,
    row 0x28d8a7ca362bf 0xd7275835c9d40,
    row 0x3629e54d8a7d5 0xc9d61ab27582a,
    row 0x6453da5914fe9 0x9bac25a6eb016,
    row 0xc0e5b4f0397d3 0x3f1a4b0fc682c,
    row 0x898b796262fe5 0x7674869d9d01a,
    row 0x1b14f2c6c57cb 0xe4eb0d393a834,
    row 0xc53ca3714fa8d 0x3ac35c8eb0572,
    row 0x8a7b46629fd19 0x7584b99d602e6,
    row 0x1cb69c472fa71 0xe34963b8d058e,
    row 0x316f28cc5fca3 0xce90d733a035c,
    row 0x629e51d8af947 0x9d61ae27506b8,
    row 0xa7946c69f51b1 0x586b93960ae4e,
    row 0x4f68c8d3fa323 0xb097372c05cdc,
    row 0x96d381e5f4e07 0x692c7e1a0b1f8,
    row 0x2de5134bf944d 0xd21aecb406bb2,
    row 0x53ca3655f28d9 0xac35c9aa0d726,
    row 0xf28d8a7ea3629 0xd7275815c9d6,
    row 0xed1914ff46453 0x12e6eb00b9bac,
    row 0xda70397e9c0e5 0x258fc68163f1a,
    row 0xbca262ff2898b 0x435d9d00d7674,
    row 0x7946c57e51b15 0x86b93a81ae4ea,
    row 0x3fffffe 0xffffffc000001,
    row 0xae4eb0146c53d 0x51b14feb93ac2,
    row 0x5cdd6028c8a7b 0xa3229fd737584,
    row 0xb1f8d01381cb7 0x4e072fec7e348,
    row 0x6bb3a0251316f 0x944c5fdaece90,
    row 0xd727500a3629f 0x28d8aff5c9d60,
    row 0xc9d60a8d8a795 0x3629f5727586a,
    row 0x9bac059914f69 0x6453fa66eb096,
    row 0x3f1a0b30396d3 0xc0e5f4cfc692c,
    row 0x767406a262de5 0x898bf95d9d21a,
    row 0xe4ea0d06c53cb 0x1b15f2f93ac34,
    row 0x3ac15cb14f28d 0xc53ea34eb0d72,
    row 0x7580b9a29ed19 0x8a7f465d612e6,
    row 0xe34163872da71 0x1cbe9c78d258e,
    row 0xce80d70c5bca3 0x317f28f3a435c,
    row 0x9d41ae18a7947 0x62be51e7586b8,
    row 0x582b93a9e51b1 0xa7d46c561ae4e,
    row 0xb0173713da323 0x4fe8c8ec25cdc,
    row 0x682c7e25b4e07 0x97d381da4b1f8,
    row 0xd01aec8b7944d 0x2fe5137486bb2,
    row 0xa835c994f28d9 0x57ca366b0d726,
    row 0x57275bca3629 0xfa8d8a435c9d6,
    row 0x2e6eb3b46453 0xfd1914c4b9bac,
    row 0x58fc6b69c0e5 0xfa70394963f1a,
    row 0x35d9d2f2898b 0xfca262d0d7674,
    row 0x6b93a9e51b15 0xf946c561ae4ea] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_52 : ∃ W, IsWeighingMatrix (n := 56) 52 W :=
  of_rows 56 52 #[
    row 0x5dd761f5dd761f 0xa028960a028960,
    row 0x2fe9b3e2fe9b3e 0x50144c150144c1,
    row 0x96f4dfc96f4dfc 0x290a203290a203,
    row 0xcb7a6f9cb7a6f9 0x14851061485106,
    row 0xe4bf373e4bf373 0xb4088c0b4088c,
    row 0x735d9e7735d9e7 0x84a241884a2418,
    row 0xb9aeccfb9aeccf 0x42512304251230,
    row 0x2874f922874f92 0xd70b06cd70b06c,
    row 0x1539f091539f09 0xea860b6ea860b6,
    row 0xa9fe440a9fe44 0xf54019bf54019b,
    row 0x854fca2854fca2 0x7aa034d7aa034d,
    row 0x43a799143a7991 0xbc50666bc50666,
    row 0xa1d33c8a1d33c8 0x5e28c335e28c33,
    row 0x50ea7a450ea7a4 0xae15859ae15859,
    row 0x9a7e10a9a7e10a 0x2580ef52580ef5,
    row 0xccf9085ccf9085 0x130677a130677a,
    row 0x67f284267f2842 0x880d3bd880d3bd,
    row 0xb3e5421b3e5421 0x441a9de441a9de,
    row 0xd9cca50d9cca50 0x22334af22334af,
    row 0x6d9c5286d9c528 0x9063a579063a57,
    row 0x373c294373c294 0x48c1d6b48c1d6b,
    row 0x3e4b5d03e4b5d0 0xc134a2ec134a2e,
    row 0x7c27aa87c27aa8 0x83985178398517,
    row 0xf913d14f913d14 0x6cc2cb06cc2cb,
    row 0xf289e8af289e8a 0xd661650d66165,
    row 0xe646f05e646f05 0x19b10f219b10f2,
    row 0xcf217c2cf217c2 0x30da83930da839,
    row 0x9e92ba19e92ba1 0x606d45c606d45c,
    row 0xa0289605dd761f 0x5dd761fa028960,
    row 0x50144c12fe9b3e 0x2fe9b3e50144c1,
    row 0x290a20396f4dfc 0x96f4dfc290a203,
    row 0x1485106cb7a6f9 0xcb7a6f91485106,
    row 0xb4088ce4bf373 0xe4bf3730b4088c,
    row 0x84a2418735d9e7 0x735d9e784a2418,
    row 0x4251230b9aeccf 0xb9aeccf4251230,
    row 0xd70b06c2874f92 0x2874f92d70b06c,
    row 0xea860b61539f09 0x1539f09ea860b6,
    row 0xf54019b0a9fe44 0xa9fe44f54019b,
    row 0x7aa034d854fca2 0x854fca27aa034d,
    row 0xbc5066643a7991 0x43a7991bc50666,
    row 0x5e28c33a1d33c8 0xa1d33c85e28c33,
    row 0xae1585950ea7a4 0x50ea7a4ae15859,
    row 0x2580ef59a7e10a 0x9a7e10a2580ef5,
    row 0x130677accf9085 0xccf9085130677a,
    row 0x880d3bd67f2842 0x67f2842880d3bd,
    row 0x441a9deb3e5421 0xb3e5421441a9de,
    row 0x22334afd9cca50 0xd9cca5022334af,
    row 0x9063a576d9c528 0x6d9c5289063a57,
    row 0x48c1d6b373c294 0x373c29448c1d6b,
    row 0xc134a2e3e4b5d0 0x3e4b5d0c134a2e,
    row 0x83985177c27aa8 0x7c27aa88398517,
    row 0x6cc2cbf913d14 0xf913d1406cc2cb,
    row 0xd66165f289e8a 0xf289e8a0d66165,
    row 0x19b10f2e646f05 0xe646f0519b10f2,
    row 0x30da839cf217c2 0xcf217c230da839,
    row 0x606d45c9e92ba1 0x9e92ba1606d45c] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_52 : ∃ W, IsWeighingMatrix (n := 60) 52 W :=
  of_rows 60 52 (rotating_rows 15 #[
    (0xfbb9ec299208f4c, 0x44613d42c250b2, 1),
    (0x57913bbc7a60584, 0xa86ec4428593241, 2),
    (0x41263d3188804f5, 0x10d142ca777fb0a, 4),
    (0x1e9821a2a1b8223, 0xa164824d5e47ddc, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_52 : ∃ W, IsWeighingMatrix (n := 64) 52 W :=
  of_rows 64 52 #[
    row 0x118011801180118 0xaec7aec7aec7aec7,
    row 0x881088108810881 0x576e576e576e576e,
    row 0x442044204420442 0xab3dab3dab3dab3d,
    row 0x224022402240224 0x5d9b5d9b5d9b5d9b,
    row 0xb08cb08cb08cb08c 0x4a714a714a714a71,
    row 0xd016d016d016d016 0x25e825e825e825e8,
    row 0xe023e023e023e023 0x1ad41ad41ad41ad4,
    row 0x7049704970497049 0x85b285b285b285b2,
    row 0x48ae48ae48ae48ae 0x9701970197019701,
    row 0x2157215721572157 0xce08ce08ce08ce08,
    row 0x12ab12ab12ab12ab 0x6d046d046d046d04,
    row 0x845d845d845d845d 0x3b023b023b023b02,
    row 0x894a894a894a894a 0x74b074b074b074b0,
    row 0x1c251c251c251c25 0xe2d0e2d0e2d0e2d0,
    row 0x261a261a261a261a 0xd1e0d1e0d1e0d1e0,
    row 0x4385438543854385 0xb870b870b870b870,
    row 0xaec70118aec70118 0x118aec70118aec7,
    row 0x576e0881576e0881 0x881576e0881576e,
    row 0xab3d0442ab3d0442 0x442ab3d0442ab3d,
    row 0x5d9b02245d9b0224 0x2245d9b02245d9b,
    row 0x4a71b08c4a71b08c 0xb08c4a71b08c4a71,
    row 0x25e8d01625e8d016 0xd01625e8d01625e8,
    row 0x1ad4e0231ad4e023 0xe0231ad4e0231ad4,
    row 0x85b2704985b27049 0x704985b2704985b2,
    row 0x970148ae970148ae 0x48ae970148ae9701,
    row 0xce082157ce082157 0x2157ce082157ce08,
    row 0x6d0412ab6d0412ab 0x12ab6d0412ab6d04,
    row 0x3b02845d3b02845d 0x845d3b02845d3b02,
    row 0x74b0894a74b0894a 0x894a74b0894a74b0,
    row 0xe2d01c25e2d01c25 0x1c25e2d01c25e2d0,
    row 0xd1e0261ad1e0261a 0x261ad1e0261ad1e0,
    row 0xb8704385b8704385 0x4385b8704385b870,
    row 0xaec7aec701180118 0x1180118aec7aec7,
    row 0x576e576e08810881 0x8810881576e576e,
    row 0xab3dab3d04420442 0x4420442ab3dab3d,
    row 0x5d9b5d9b02240224 0x22402245d9b5d9b,
    row 0x4a714a71b08cb08c 0xb08cb08c4a714a71,
    row 0x25e825e8d016d016 0xd016d01625e825e8,
    row 0x1ad41ad4e023e023 0xe023e0231ad41ad4,
    row 0x85b285b270497049 0x7049704985b285b2,
    row 0x9701970148ae48ae 0x48ae48ae97019701,
    row 0xce08ce0821572157 0x21572157ce08ce08,
    row 0x6d046d0412ab12ab 0x12ab12ab6d046d04,
    row 0x3b023b02845d845d 0x845d845d3b023b02,
    row 0x74b074b0894a894a 0x894a894a74b074b0,
    row 0xe2d0e2d01c251c25 0x1c251c25e2d0e2d0,
    row 0xd1e0d1e0261a261a 0x261a261ad1e0d1e0,
    row 0xb870b87043854385 0x43854385b870b870,
    row 0x118aec7aec70118 0xaec701180118aec7,
    row 0x881576e576e0881 0x576e08810881576e,
    row 0x442ab3dab3d0442 0xab3d04420442ab3d,
    row 0x2245d9b5d9b0224 0x5d9b022402245d9b,
    row 0xb08c4a714a71b08c 0x4a71b08cb08c4a71,
    row 0xd01625e825e8d016 0x25e8d016d01625e8,
    row 0xe0231ad41ad4e023 0x1ad4e023e0231ad4,
    row 0x704985b285b27049 0x85b27049704985b2,
    row 0x48ae9701970148ae 0x970148ae48ae9701,
    row 0x2157ce08ce082157 0xce0821572157ce08,
    row 0x12ab6d046d0412ab 0x6d0412ab12ab6d04,
    row 0x845d3b023b02845d 0x3b02845d845d3b02,
    row 0x894a74b074b0894a 0x74b0894a894a74b0,
    row 0x1c25e2d0e2d01c25 0xe2d01c251c25e2d0,
    row 0x261ad1e0d1e0261a 0xd1e0261a261ad1e0,
    row 0x4385b870b8704385 0xb87043854385b870] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_52 : ∃ W, IsWeighingMatrix (n := 68) 52 W :=
  of_rows 68 52 (rotating_rows 17 #[
    (0xdd4a690033ee80e5c, 0x22b580a0441076181, 1),
    (0x40a04a5741cb82083, 0x8012b5a8ac3039f74, 2),
    (0x977c83971ad440281, 0x60825860652bba400, 4),
    (0x72e30412004a456b, 0xb0c0cbbe50281ba94, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_52 : ∃ W, IsWeighingMatrix (n := 72) 52 W :=
  of_rows 72 52 #[
    row 0x744ca31b3744ca31b3 0x8b001024c8b001024c,
    row 0x3a26519673a2651967 0x458028098458028098,
    row 0x1d5308ccf1d5308ccf 0xa28014130a28014130,
    row 0xea98479e0ea98479e 0xd1000a061d1000a061,
    row 0x8714e233d8714e233d 0x6880050c26880050c2,
    row 0x43ca7107b43ca7107b 0xb40002984b40002984,
    row 0xa1e5188f6a1e5188f6 0x5a00015095a0001509,
    row 0xd0b28c5ecd0b28c5ec 0x2d0000a132d0000a13,
    row 0xe819463d9e819463d9 0x168020426168020426,
    row 0x5f66810005f6681 0xa65a09918a65a09918,
    row 0x42ecf400042ecf40 0x532d1308c532d1308c,
    row 0x6159ea0006159ea0 0x2996a60462996a6046,
    row 0x70b3c500070b3c50 0x948b4c223948b4c223,
    row 0x3867a28003867a28 0xca4598511ca4598511,
    row 0x5c0f614005c0f614 0x6522f09886522f0988,
    row 0x2e1ec0a002e1ec0a 0x32d1612c432d1612c4,
    row 0x173d80500173d805 0x996882662996882662,
    row 0xbbb302000bbb302 0x4cb444c314cb444c31,
    row 0x8c6ced0008c6ced000 0x409302f32409302f32,
    row 0x4659d68004659d6800 0xa02621699a02621699,
    row 0x2333cb4002333cb400 0x504c30b4c504c30b4c,
    row 0x11e785a0011e785a00 0x2818784a62818784a6,
    row 0x88cf62c0088cf62c00 0x14309c25314309c253,
    row 0xc41ed1600c41ed1600 0xa612e1290a612e129,
    row 0x623da8a00623da8a00 0x54257194054257194,
    row 0x317b34400317b34400 0x284cb8ca0284cb8ca,
    row 0x18f65a20018f65a200 0x810985c65810985c65,
    row 0xd9a069916d9a069916 0x2646000e82646000e8,
    row 0xb3d014c8bb3d014c8b 0x4c23000744c2300074,
    row 0x67a80a74567a80a745 0x98118003a98118003a,
    row 0xcf14253a2cf14253a2 0x3088c001d3088c001d,
    row 0x9e8a328d19e8a328d1 0x61444010e61444010e,
    row 0x3d85195683d8519568 0xc26200087c26200087,
    row 0x7b028cab47b028cab4 0x84b10014384b100143,
    row 0xf6016645af6016645a 0x998801a10998801a1,
    row 0xecc09322decc09322d 0x130c401d0130c401d0,
    row 0x8b001024c744ca31b3 0x744ca31b38b001024c,
    row 0x4580280983a2651967 0x3a2651967458028098,
    row 0xa280141301d5308ccf 0x1d5308ccfa28014130,
    row 0xd1000a0610ea98479e 0xea98479ed1000a061,
    row 0x6880050c28714e233d 0x8714e233d6880050c2,
    row 0xb4000298443ca7107b 0x43ca7107bb40002984,
    row 0x5a0001509a1e5188f6 0xa1e5188f65a0001509,
    row 0x2d0000a13d0b28c5ec 0xd0b28c5ec2d0000a13,
    row 0x168020426e819463d9 0xe819463d9168020426,
    row 0xa65a099180005f6681 0x5f6681a65a09918,
    row 0x532d1308c0042ecf40 0x42ecf40532d1308c,
    row 0x2996a6046006159ea0 0x6159ea02996a6046,
    row 0x948b4c2230070b3c50 0x70b3c50948b4c223,
    row 0xca4598511003867a28 0x3867a28ca4598511,
    row 0x6522f0988005c0f614 0x5c0f6146522f0988,
    row 0x32d1612c4002e1ec0a 0x2e1ec0a32d1612c4,
    row 0x99688266200173d805 0x173d805996882662,
    row 0x4cb444c31000bbb302 0xbbb3024cb444c31,
    row 0x409302f328c6ced000 0x8c6ced000409302f32,
    row 0xa026216994659d6800 0x4659d6800a02621699,
    row 0x504c30b4c2333cb400 0x2333cb400504c30b4c,
    row 0x2818784a611e785a00 0x11e785a002818784a6,
    row 0x14309c25388cf62c00 0x88cf62c0014309c253,
    row 0xa612e129c41ed1600 0xc41ed16000a612e129,
    row 0x54257194623da8a00 0x623da8a00054257194,
    row 0x284cb8ca317b34400 0x317b344000284cb8ca,
    row 0x810985c6518f65a200 0x18f65a200810985c65,
    row 0x2646000e8d9a069916 0xd9a0699162646000e8,
    row 0x4c2300074b3d014c8b 0xb3d014c8b4c2300074,
    row 0x98118003a67a80a745 0x67a80a74598118003a,
    row 0x3088c001dcf14253a2 0xcf14253a23088c001d,
    row 0x61444010e9e8a328d1 0x9e8a328d161444010e,
    row 0xc262000873d8519568 0x3d8519568c26200087,
    row 0x84b1001437b028cab4 0x7b028cab484b100143,
    row 0x998801a1f6016645a 0xf6016645a0998801a1,
    row 0x130c401d0ecc09322d 0xecc09322d130c401d0] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_52 : ∃ W, IsWeighingMatrix (n := 76) 52 W :=
  of_rows 76 52 (rotating_rows 19 #[
    (0xc357c5045335b10ad06, 0x3ca8000020c84c60098, 1),
    (0x80017d584568319098, 0x1441402a7b004c66b62, 2),
    (0xa36b22b418054f00008, 0xc84d80262fab094114, 4),
    (0x15a0c1909851051e540, 0xc013146d64200061abe, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_52 : ∃ W, IsWeighingMatrix (n := 80) 52 W :=
  of_rows 80 52 #[
    row 0x80a8080a8080a8080a8 0xe7241e7241e7241e7241,
    row 0x80250802508025080250 0x73922739227392273922,
    row 0x40121401214012140121 0x39e8439e8439e8439e84,
    row 0x20282202822028220282 0x9cd489cd489cd489cd48,
    row 0x10144101441014410144 0xce4b0ce4b0ce4b0ce4b0,
    row 0x9a1129a1129a1129a112 0x4c2504c2504c2504c25,
    row 0xc9209c9209c9209c9209 0x6452064520645206452,
    row 0xe0834e0834e0834e0834 0x7089070890708907089,
    row 0x7044a7044a7044a7044a 0x3914039140391403914,
    row 0x3c0853c0853c0853c085 0x1e0a01e0a01e0a01e0a,
    row 0x5227c5227c5227c5227c 0xa0500a0500a0500a0500,
    row 0x2c32e2c32e2c32e2c32e 0x50880508805088050880,
    row 0x90787907879078790787 0x29040290402904029040,
    row 0x489d3489d3489d3489d3 0x92020920209202092020,
    row 0xa10f9a10f9a10f9a10f9 0x4c2004c2004c2004c200,
    row 0x4501c4501c4501c4501c 0xaa610aa610aa610aa61,
    row 0x8280e8280e8280e8280e 0x11730117301173011730,
    row 0x9407094070940709407 0x24b8824b8824b8824b88,
    row 0x14813148131481314813 0x425c4425c4425c4425c4,
    row 0x22419224192241922419 0x850e2850e2850e2850e2,
    row 0xe7241080a8e7241080a8 0x80a8e7241080a8e7241,
    row 0x73922802507392280250 0x80250739228025073922,
    row 0x39e844012139e8440121 0x4012139e844012139e84,
    row 0x9cd48202829cd4820282 0x202829cd48202829cd48,
    row 0xce4b010144ce4b010144 0x10144ce4b010144ce4b0,
    row 0x4c259a11204c259a112 0x9a11204c259a11204c25,
    row 0x6452c920906452c9209 0xc920906452c920906452,
    row 0x7089e083407089e0834 0xe083407089e083407089,
    row 0x39147044a039147044a 0x7044a039147044a03914,
    row 0x1e0a3c08501e0a3c085 0x3c08501e0a3c08501e0a,
    row 0xa05005227ca05005227c 0x5227ca05005227ca0500,
    row 0x508802c32e508802c32e 0x2c32e508802c32e50880,
    row 0x29040907872904090787 0x90787290409078729040,
    row 0x92020489d392020489d3 0x489d392020489d392020,
    row 0x4c200a10f94c200a10f9 0xa10f94c200a10f94c200,
    row 0xaa614501c0aa614501c 0x4501c0aa614501c0aa61,
    row 0x117308280e117308280e 0x8280e117308280e11730,
    row 0x24b880940724b8809407 0x940724b880940724b88,
    row 0x425c414813425c414813 0x14813425c414813425c4,
    row 0x850e222419850e222419 0x22419850e222419850e2,
    row 0xe7241e7241080a8080a8 0x80a8080a8e7241e7241,
    row 0x73922739228025080250 0x80250802507392273922,
    row 0x39e8439e844012140121 0x401214012139e8439e84,
    row 0x9cd489cd482028220282 0x20282202829cd489cd48,
    row 0xce4b0ce4b01014410144 0x1014410144ce4b0ce4b0,
    row 0x4c2504c259a1129a112 0x9a1129a11204c2504c25,
    row 0x645206452c9209c9209 0xc9209c92090645206452,
    row 0x708907089e0834e0834 0xe0834e08340708907089,
    row 0x3914039147044a7044a 0x7044a7044a0391403914,
    row 0x1e0a01e0a3c0853c085 0x3c0853c08501e0a01e0a,
    row 0xa0500a05005227c5227c 0x5227c5227ca0500a0500,
    row 0x50880508802c32e2c32e 0x2c32e2c32e5088050880,
    row 0x29040290409078790787 0x90787907872904029040,
    row 0x9202092020489d3489d3 0x489d3489d39202092020,
    row 0x4c2004c200a10f9a10f9 0xa10f9a10f94c2004c200,
    row 0xaa610aa614501c4501c 0x4501c4501c0aa610aa61,
    row 0x11730117308280e8280e 0x8280e8280e1173011730,
    row 0x24b8824b880940709407 0x94070940724b8824b88,
    row 0x425c4425c41481314813 0x1481314813425c4425c4,
    row 0x850e2850e22241922419 0x2241922419850e2850e2,
    row 0x80a8e7241e7241080a8 0xe7241080a8080a8e7241,
    row 0x80250739227392280250 0x73922802508025073922,
    row 0x4012139e8439e8440121 0x39e84401214012139e84,
    row 0x202829cd489cd4820282 0x9cd4820282202829cd48,
    row 0x10144ce4b0ce4b010144 0xce4b01014410144ce4b0,
    row 0x9a11204c2504c259a112 0x4c259a1129a11204c25,
    row 0xc92090645206452c9209 0x6452c9209c920906452,
    row 0xe08340708907089e0834 0x7089e0834e083407089,
    row 0x7044a03914039147044a 0x39147044a7044a03914,
    row 0x3c08501e0a01e0a3c085 0x1e0a3c0853c08501e0a,
    row 0x5227ca0500a05005227c 0xa05005227c5227ca0500,
    row 0x2c32e50880508802c32e 0x508802c32e2c32e50880,
    row 0x90787290402904090787 0x29040907879078729040,
    row 0x489d39202092020489d3 0x92020489d3489d392020,
    row 0xa10f94c2004c200a10f9 0x4c200a10f9a10f94c200,
    row 0x4501c0aa610aa614501c 0xaa614501c4501c0aa61,
    row 0x8280e11730117308280e 0x117308280e8280e11730,
    row 0x940724b8824b8809407 0x24b88094070940724b88,
    row 0x14813425c4425c414813 0x425c41481314813425c4,
    row 0x22419850e2850e222419 0x850e22241922419850e2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_52 : ∃ W, IsWeighingMatrix (n := 84) 52 W :=
  of_rows 84 52 (rotating_rows 21 #[
    (0x20002878d0891da6fa1d, 0x410840372621105e2, 1),
    (0x421000080df43bb9310, 0x163c284000220bc4448ed, 2),
    (0x5b8911be8742000042100, 0x8464ec4178800040a1e34, 4),
    (0x37d0ec2327458f0a00008, 0x882f12dc4880108404000, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_52 : ∃ W, IsWeighingMatrix (n := 88) 52 W :=
  of_rows 88 52 #[
    row 0x6752781c8086752781c808 0xa905a200000a905a2000,
    row 0x33a93e0e01033a93e0e010 0x805480d1000805480d1000,
    row 0x99d49d0702099d49d07020 0x402a4068800402a4068800,
    row 0x4cfa4c838404cfa4c83840 0xa0052234000a0052234000,
    row 0xa67d2641880a67d2641880 0x5002911a0005002911a000,
    row 0xd33e9320900d33e9320900 0x2801488d0002801488d000,
    row 0xe98f4b90200e98f4b90200 0x1400a4468001400a446800,
    row 0x74c7a5c840074c7a5c8400 0xa1052230000a105223000,
    row 0x3a73d0e40013a73d0e4001 0x508291180005082911800,
    row 0x9d29e8720029d29e872002 0x284168880002841688800,
    row 0xce84f439004ce84f439004 0x1520b4400001520b44000,
    row 0x4125cc043444125cc04344 0xbc8a0000039bc8a0000039,
    row 0xa092e4081a2a092e4081a2 0x5e45000041c5e45000041c,
    row 0x505970100d1505970100d1 0x2f22800020e2f22800020e,
    row 0x282cb820468282cb820468 0x9781400010797814000107,
    row 0x94065c4023494065c40234 0x4bc0a0004834bc0a000483,
    row 0x4a132c8011a4a132c8011a 0x25e0500064125e05000641,
    row 0x2519950008d2519950008d 0x92e0280072092e02800720,
    row 0x129cca00446129cca00446 0xc9601400390c9601400390,
    row 0x94e6400a23094e6400a23 0xe4b008001c8e4b008001c8,
    row 0x4b7300151104b73001511 0xf24804000e4f24804000e4,
    row 0x824b9802688824b9802688 0x7934000007279340000072,
    row 0x4e0021402414e002140241 0x116000b9c9e116000b9c9e,
    row 0x270040a0520270040a0520 0x88a0025ca4f88a0025ca4f,
    row 0x1380805029013808050290 0xc440032e527c440032e527,
    row 0x9c1002814809c10028148 0x6220019769362200197693,
    row 0x4e200140a404e200140a4 0xb10000cbf49b10000cbf49,
    row 0x8264000a0528264000a052 0x58800265fa458800265fa4,
    row 0xc1280005029c1280005029 0x2c400332bd22c400332bd2,
    row 0xe0900002c14e0900002c14 0x162003991e9162003991e9,
    row 0x7040060120a7040060120a 0x8b0001cccf48b0001cccf4,
    row 0x3820090090538200900905 0x458002e627a458002e627a,
    row 0x9c0012804829c001280482 0x22c0017313d22c0017313d,
    row 0x1022ef200501022ef2005 0x9c104b3a0009c104b3a,
    row 0x211157940202111579402 0x4e28219d0004e28219d,
    row 0x41888bca01041888bca01 0x271414ce000271414ce,
    row 0x80c465e500080c465e500 0x138a0a67000138a0a67,
    row 0x1016212f2801016212f280 0x9e5053300009e50533,
    row 0x200b1097940200b1097940 0x104d2869900104d28699,
    row 0x40058a4b8a040058a4b8a0 0x18249474c0018249474c,
    row 0x8002c7258508002c725850 0x1c104a3a6001c104a3a6,
    row 0x31639282800316392828 0xe08251d3000e08251d3,
    row 0x48b3c90140048b3c9014 0x70412ce900070412ce9,
    row 0x8459e480a008459e480a 0x13820967400138209674,
    row 0xa905a20006752781c808 0x6752781c80800a905a2000,
    row 0x805480d100033a93e0e010 0x33a93e0e010805480d1000,
    row 0x402a406880099d49d07020 0x99d49d07020402a4068800,
    row 0xa00522340004cfa4c83840 0x4cfa4c83840a0052234000,
    row 0x5002911a000a67d2641880 0xa67d26418805002911a000,
    row 0x2801488d000d33e9320900 0xd33e93209002801488d000,
    row 0x1400a446800e98f4b90200 0xe98f4b902001400a446800,
    row 0xa10522300074c7a5c8400 0x74c7a5c84000a105223000,
    row 0x50829118003a73d0e4001 0x3a73d0e400105082911800,
    row 0x28416888009d29e872002 0x9d29e87200202841688800,
    row 0x1520b44000ce84f439004 0xce84f43900401520b44000,
    row 0xbc8a00000394125cc04344 0x4125cc04344bc8a0000039,
    row 0x5e45000041ca092e4081a2 0xa092e4081a25e45000041c,
    row 0x2f22800020e505970100d1 0x505970100d12f22800020e,
    row 0x97814000107282cb820468 0x282cb82046897814000107,
    row 0x4bc0a00048394065c40234 0x94065c402344bc0a000483,
    row 0x25e050006414a132c8011a 0x4a132c8011a25e05000641,
    row 0x92e028007202519950008d 0x2519950008d92e02800720,
    row 0xc9601400390129cca00446 0x129cca00446c9601400390,
    row 0xe4b008001c8094e6400a23 0x94e6400a23e4b008001c8,
    row 0xf24804000e404b73001511 0x4b73001511f24804000e4,
    row 0x79340000072824b9802688 0x824b980268879340000072,
    row 0x116000b9c9e4e002140241 0x4e002140241116000b9c9e,
    row 0x88a0025ca4f270040a0520 0x270040a052088a0025ca4f,
    row 0xc440032e52713808050290 0x13808050290c440032e527,
    row 0x6220019769309c10028148 0x9c1002814862200197693,
    row 0xb10000cbf4904e200140a4 0x4e200140a4b10000cbf49,
    row 0x58800265fa48264000a052 0x8264000a05258800265fa4,
    row 0x2c400332bd2c1280005029 0xc12800050292c400332bd2,
    row 0x162003991e9e0900002c14 0xe0900002c14162003991e9,
    row 0x8b0001cccf47040060120a 0x7040060120a8b0001cccf4,
    row 0x458002e627a38200900905 0x38200900905458002e627a,
    row 0x22c0017313d9c001280482 0x9c00128048222c0017313d,
    row 0x9c104b3a01022ef2005 0x1022ef20050009c104b3a,
    row 0x4e28219d02111579402 0x21115794020004e28219d,
    row 0x271414ce041888bca01 0x41888bca01000271414ce,
    row 0x138a0a67080c465e500 0x80c465e500000138a0a67,
    row 0x9e505331016212f280 0x1016212f28000009e50533,
    row 0x104d28699200b1097940 0x200b109794000104d28699,
    row 0x18249474c40058a4b8a0 0x40058a4b8a00018249474c,
    row 0x1c104a3a68002c725850 0x8002c725850001c104a3a6,
    row 0xe08251d300316392828 0x316392828000e08251d3,
    row 0x70412ce90048b3c9014 0x48b3c901400070412ce9,
    row 0x138209674008459e480a 0x8459e480a00138209674] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_52 : ∃ W, IsWeighingMatrix (n := 92) 52 W :=
  of_rows 92 52 (rotating_rows 23 #[
    (0x68cf81345a7454820021082, 0x50044cba10201310000429, 1),
    (0x10ba603e62c10841402620, 0xdcb458440140002148a9040, 2),
    (0x104a80842088802832e840, 0x8232000010a407cc5cd169d, 4),
    (0x4210504640372d16028022, 0x852020950042e9b467c0, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_52 : ∃ W, IsWeighingMatrix (n := 96) 52 W :=
  of_rows 96 52 #[
    row 0x402a00402a00402a00402a0 0xe38901e38901e38901e38901,
    row 0x800141800141800141800141 0x71c48271c48271c48271c482,
    row 0x400882400882400882400882 0x38e24438e24438e24438e244,
    row 0x200444200444200444200444 0x1c79081c79081c79081c7908,
    row 0x100a08100a08100a08100a08 0x8e34908e34908e34908e3490,
    row 0x80510080510080510080510 0xc71260c71260c71260c71260,
    row 0x8d08248d08248d08248d0824 0x2304a02304a02304a02304a,
    row 0xc48052c48052c48052c48052 0x31085031085031085031085,
    row 0xe04089e04089e04089e04089 0x38122038122038122038122,
    row 0x702124702124702124702124 0x1c21101c21101c21101c211,
    row 0x381212381212381212381212 0xe42800e42800e42800e428,
    row 0x1e04091e04091e04091e0409 0x7814007814007814007814,
    row 0x2a08f82a08f82a08f82a08f8 0x901400901400901400901400,
    row 0x141c5c141c5c141c5c141c5c 0x482200482200482200482200,
    row 0x882e0e882e0e882e0e882e0e 0x244100244100244100244100,
    row 0x444707444707444707444707 0x908080908080908080908080,
    row 0xa083a3a083a3a083a3a083a3 0x490040490040490040490040,
    row 0x5101f15101f15101f15101f1 0x260800260800260800260800,
    row 0x824038824038824038824038 0x4a8c104a8c104a8c104a8c1,
    row 0x5201c05201c05201c05201c 0x85c60085c60085c60085c60,
    row 0x8900e08900e08900e08900e 0x122e10122e10122e10122e10,
    row 0x124007124007124007124007 0x211708211708211708211708,
    row 0x212023212023212023212023 0x428384428384428384428384,
    row 0x409031409031409031409031 0x8141c28141c28141c28141c2,
    row 0xe389010402a0e389010402a0 0x402a0e389010402a0e38901,
    row 0x71c48280014171c482800141 0x80014171c48280014171c482,
    row 0x38e24440088238e244400882 0x40088238e24440088238e244,
    row 0x1c79082004441c7908200444 0x2004441c79082004441c7908,
    row 0x8e3490100a088e3490100a08 0x100a088e3490100a088e3490,
    row 0xc71260080510c71260080510 0x80510c71260080510c71260,
    row 0x2304a8d082402304a8d0824 0x8d082402304a8d082402304a,
    row 0x31085c48052031085c48052 0xc48052031085c48052031085,
    row 0x38122e04089038122e04089 0xe04089038122e04089038122,
    row 0x1c21170212401c211702124 0x70212401c21170212401c211,
    row 0xe42838121200e428381212 0x38121200e42838121200e428,
    row 0x78141e04090078141e0409 0x1e04090078141e0409007814,
    row 0x9014002a08f89014002a08f8 0x2a08f89014002a08f8901400,
    row 0x482200141c5c482200141c5c 0x141c5c482200141c5c482200,
    row 0x244100882e0e244100882e0e 0x882e0e244100882e0e244100,
    row 0x908080444707908080444707 0x444707908080444707908080,
    row 0x490040a083a3490040a083a3 0xa083a3490040a083a3490040,
    row 0x2608005101f12608005101f1 0x5101f12608005101f1260800,
    row 0x4a8c182403804a8c1824038 0x82403804a8c182403804a8c1,
    row 0x85c6005201c085c6005201c 0x5201c085c6005201c085c60,
    row 0x122e1008900e122e1008900e 0x8900e122e1008900e122e10,
    row 0x211708124007211708124007 0x124007211708124007211708,
    row 0x428384212023428384212023 0x212023428384212023428384,
    row 0x8141c24090318141c2409031 0x4090318141c24090318141c2,
    row 0xe38901e389010402a00402a0 0x402a00402a0e38901e38901,
    row 0x71c48271c482800141800141 0x80014180014171c48271c482,
    row 0x38e24438e244400882400882 0x40088240088238e24438e244,
    row 0x1c79081c7908200444200444 0x2004442004441c79081c7908,
    row 0x8e34908e3490100a08100a08 0x100a08100a088e34908e3490,
    row 0xc71260c71260080510080510 0x80510080510c71260c71260,
    row 0x2304a02304a8d08248d0824 0x8d08248d082402304a02304a,
    row 0x31085031085c48052c48052 0xc48052c48052031085031085,
    row 0x38122038122e04089e04089 0xe04089e04089038122038122,
    row 0x1c21101c211702124702124 0x70212470212401c21101c211,
    row 0xe42800e428381212381212 0x38121238121200e42800e428,
    row 0x78140078141e04091e0409 0x1e04091e0409007814007814,
    row 0x9014009014002a08f82a08f8 0x2a08f82a08f8901400901400,
    row 0x482200482200141c5c141c5c 0x141c5c141c5c482200482200,
    row 0x244100244100882e0e882e0e 0x882e0e882e0e244100244100,
    row 0x908080908080444707444707 0x444707444707908080908080,
    row 0x490040490040a083a3a083a3 0xa083a3a083a3490040490040,
    row 0x2608002608005101f15101f1 0x5101f15101f1260800260800,
    row 0x4a8c104a8c1824038824038 0x82403882403804a8c104a8c1,
    row 0x85c60085c6005201c05201c 0x5201c05201c085c60085c60,
    row 0x122e10122e1008900e08900e 0x8900e08900e122e10122e10,
    row 0x211708211708124007124007 0x124007124007211708211708,
    row 0x428384428384212023212023 0x212023212023428384428384,
    row 0x8141c28141c2409031409031 0x4090314090318141c28141c2,
    row 0x402a0e38901e389010402a0 0xe389010402a00402a0e38901,
    row 0x80014171c48271c482800141 0x71c48280014180014171c482,
    row 0x40088238e24438e244400882 0x38e24440088240088238e244,
    row 0x2004441c79081c7908200444 0x1c79082004442004441c7908,
    row 0x100a088e34908e3490100a08 0x8e3490100a08100a088e3490,
    row 0x80510c71260c71260080510 0xc71260080510080510c71260,
    row 0x8d082402304a02304a8d0824 0x2304a8d08248d082402304a,
    row 0xc48052031085031085c48052 0x31085c48052c48052031085,
    row 0xe04089038122038122e04089 0x38122e04089e04089038122,
    row 0x70212401c21101c211702124 0x1c21170212470212401c211,
    row 0x38121200e42800e428381212 0xe42838121238121200e428,
    row 0x1e04090078140078141e0409 0x78141e04091e0409007814,
    row 0x2a08f89014009014002a08f8 0x9014002a08f82a08f8901400,
    row 0x141c5c482200482200141c5c 0x482200141c5c141c5c482200,
    row 0x882e0e244100244100882e0e 0x244100882e0e882e0e244100,
    row 0x444707908080908080444707 0x908080444707444707908080,
    row 0xa083a3490040490040a083a3 0x490040a083a3a083a3490040,
    row 0x5101f12608002608005101f1 0x2608005101f15101f1260800,
    row 0x82403804a8c104a8c1824038 0x4a8c182403882403804a8c1,
    row 0x5201c085c60085c6005201c 0x85c6005201c05201c085c60,
    row 0x8900e122e10122e1008900e 0x122e1008900e08900e122e10,
    row 0x124007211708211708124007 0x211708124007124007211708,
    row 0x212023428384428384212023 0x428384212023212023428384,
    row 0x4090318141c28141c2409031 0x8141c24090314090318141c2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_52 : ∃ W, IsWeighingMatrix (n := 100) 52 W :=
  of_rows 100 52 (rotating_rows 25 #[
    (0x341450401df4060009da9448, 0xc026082008200001020216993, 1),
    (0x82009450583b52890000810, 0x5f7004420c80442d326030004, 2),
    (0x10006076a5122106402802080, 0x40800085a64ca282c010077d, 4),
    (0xed4a2402040017dc011804c10, 0x10b4c9880030002080206828a, 8)]) (by decide) (by decide +kernel)

theorem weight52 (m : ℕ) (hw : 52 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 52 W := by
  apply of_interval 13 52 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W52_52
  · exact W56_52
  · exact W60_52
  · exact W64_52
  · exact W68_52
  · exact W72_52
  · exact W76_52
  · exact W80_52
  · exact W84_52
  · exact W88_52
  · exact W92_52
  · exact W96_52
  · exact W100_52

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_53 : ∃ W, IsWeighingMatrix (n := 56) 53 W :=
  of_rows 56 53 (rotating_rows 14 #[
    (0xf72e6b2f47bc48, 0x8d19450b84336, 1),
    (0x514fa77f1202e1, 0xa6b05880cdbd1e, 2),
    (0xbc5fc481621945, 0x43a0336e9de6b2, 4),
    (0xf1210e8a6b0234, 0xcdaf17514fdcb, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_53 : ∃ W, IsWeighingMatrix (n := 60) 53 W :=
  of_rows 60 53 (rotating_rows 15 #[
    (0x98a97e9c53eb350, 0x62548161ac10c0f, 1),
    (0xd032a319a83582, 0xf2fc548c6078a7d, 2),
    (0x5f28cd40a91a058, 0x20d6303e5465fa7, 4),
    (0x66a041afcbf312a, 0x181ebe50340cc54, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_53 : ∃ W, IsWeighingMatrix (n := 64) 53 W :=
  of_rows 64 53 (rotating_rows 16 #[
    (0x58f0932395beea1b, 0x230c68c062011564, 1),
    (0x18b078dea1b6201, 0xe2641862156495be, 2),
    (0xbed4ea1b186268c0, 0x40231564078d9323, 4),
    (0xea1b4023e264230c, 0x1564bed4018b58f0, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_53 : ∃ W, IsWeighingMatrix (n := 68) 53 W :=
  of_rows 68 53 (rotating_rows 17 #[
    (0xc440a0ace76de7a84, 0x202d1312189218159, 1),
    (0x91960444f508c490, 0x66a09680b02b33b6f, 2),
    (0xfb6e1ea10b4044c48, 0x491e0567022282b3, 4),
    (0x3d420248d9a82405a, 0xc0acfdb7024658881, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_53 : ∃ W, IsWeighingMatrix (n := 72) 53 W :=
  of_rows 72 53 (rotating_rows 18 #[
    (0x780a0025498d2e7f74, 0x51064408672d18083, 1),
    (0x88110280f9fdd19cb4, 0x1520104506020e634b, 2),
    (0xe96327f74411424408, 0x169cd80830a03c0254, 4),
    (0x9fdd05a73152001441, 0x6020fa58c88111e028, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_53 : ∃ W, IsWeighingMatrix (n := 76) 53 W :=
  of_rows 76 53 (rotating_rows 19 #[
    (0xaf647620835c4034bf0, 0x509b89020022038b008, 1),
    (0x813c4de9a5f804407, 0x8208c3b21458046b880, 2),
    (0x808ead2fc07642a4080, 0x701102c02389bd58820, 4),
    (0x697e0e02220823284dc, 0x16011011d40204d7b23, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_53 : ∃ W, IsWeighingMatrix (n := 80) 53 W :=
  of_rows 80 53 (rotating_rows 20 #[
    (0xd25e2895ae063080b8a8, 0x2401836201008b160314, 1),
    (0x40236a3d250b8a8008b1, 0xbad480c0126031406308, 2),
    (0x86300b8a80c01236201, 0x4688060314a3d25895ae, 4),
    (0xb8a846880bad4824018, 0x603140863040236d25e2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_53 : ∃ W, IsWeighingMatrix (n := 84) 53 W :=
  of_rows 84 53 (rotating_rows 21 #[
    (0x108243127496cfa148c1c, 0xa0008410068105ca23a2, 1),
    (0x40104048212918394082e, 0x25c91a000a144744b67d0, 2),
    (0x5f36d230710005010401, 0xba081288e8824108c49d2, 4),
    (0xa460e5d04089724614001, 0x511d102f9b50041021048, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_53 : ∃ W, IsWeighingMatrix (n := 88) 53 W :=
  of_rows 88 53 (rotating_rows 22 #[
    (0xaca48100411568fcc4c029, 0x131c51004097022208c2, 1),
    (0x1004520929a1300a425c08, 0x441005c64008823095a3f3, 2),
    (0x67e2d44c02971900051004, 0x81d22208c2824a6900411, 4),
    (0x1300a420748441004004c7, 0x8823099f8b5100452b2920, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_53 : ∃ W, IsWeighingMatrix (n := 92) 53 W :=
  of_rows 92 53 (rotating_rows 23 #[
    (0x55121058d97d46025004680, 0x2c007862082809d012000a, 1),
    (0x8208c2109154023405013a0, 0x7d3634c006809000528c04a, 2),
    (0x29018a011a01800d0618820, 0x82e4044800282122a96365f, 4),
    (0x8d0105c809f4d8d016003, 0x24001452031608230aa8908, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_53 : ∃ W, IsWeighingMatrix (n := 96) 53 W :=
  of_rows 96 53 (rotating_rows 24 #[
    (0x7e6e302050140b4852448083, 0x80114d9a008044a10c200400, 1),
    (0x80802c063b3f44808344a10c, 0x140502d944002004000b4852, 2),
    (0x250968448083d944009a0080, 0x184291200400063b3f205014, 4),
    (0x44808318429114050280114d, 0x20040025096880802c7e6e30, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_53 : ∃ W, IsWeighingMatrix (n := 100) 53 W :=
  of_rows 100 53 (rotating_rows 25 #[
    (0x600401002002153f3dc11826b, 0x12c0000088002ac0c222a2c10, 1),
    (0x220100400c2304d7560611, 0x800800000690545820a9f9ee, 2),
    (0x3bcfca84609ac000348022000, 0xc430350a8b040802006008008, 4),
    (0x8c135e2181a8200200258000, 0x1516081de7e54000880c00802, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W104_53 : ∃ W, IsWeighingMatrix (n := 104) 53 W :=
  of_rows 104 53 (rotating_rows 26 #[
    (0x9c501285665342003001d62094, 0x42074810982830000022011800, 1),
    (0x60a0c86a4051c7588250000008, 0x16533500970218046000800c00, 2),
    (0x18009d62094025c085098283, 0x800002011800a901470566534, 4),
    (0x75882502000001653351081d20, 0x804600000600260a0c8671404a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W108_53 : ∃ W, IsWeighingMatrix (n := 108) 53 W :=
  of_rows 108 53 (rotating_rows 27 #[
    (0x414854748fde40108a60000804, 0x410020b0b3021908a2010c00000, 1),
    (0xb0819a054250400004022114402, 0x4f7e25ca080104600000002114c, 2),
    (0x19442000002011410020c2cc086, 0x20114423000000a84a081d23f79, 4),
    (0x100840228853df8972080105, 0x18000003288402c20668020a42a, 8)]) (by decide) (by decide +kernel)

theorem weight53 (m : ℕ) (hw : 53 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 53 W := by
  apply of_interval 14 53 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W56_53
  · exact W60_53
  · exact W64_53
  · exact W68_53
  · exact W72_53
  · exact W76_53
  · exact W80_53
  · exact W84_53
  · exact W88_53
  · exact W92_53
  · exact W96_53
  · exact W100_53
  · exact W104_53
  · exact W108_53

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_54 : ∃ W, IsWeighingMatrix (n := 56) 54 W :=
  of_rows 56 54 #[
    row 0xffffffeffffffe 0x0,
    row 0x237c5a4237c5a4 0xdc83a59dc83a59,
    row 0x42fab4842fab48 0xbd054b3bd054b3,
    row 0x81f729281f7292 0x7e08d657e08d65,
    row 0x18e3d2618e3d26 0xe71c2c9e71c2c9,
    row 0x1555e4c1555e4c 0xeaaa193eaaa193,
    row 0xe39c9a0e39c9a 0xf1c6325f1c6325,
    row 0xc41f934c41f934 0x3be064b3be064b,
    row 0xa82f668a82f668 0x57d089757d0897,
    row 0x704ecd2704ecd2 0x8fb112d8fb112d,
    row 0xf8b488cf8b488c 0x74b373074b373,
    row 0xf56910af56910a 0xa966f50a966f5,
    row 0xee52606ee52606 0x11ac9f911ac9f9,
    row 0xc7a4c62c7a4c62 0x385939d385939d,
    row 0xabc9854abc9854 0x54327ab54327ab,
    row 0x73934387393438 0x8c64bc78c64bc7,
    row 0x3f26b103f26b10 0xc0c94efc0c94ef,
    row 0x5ecd2a05ecd2a0 0xa112d5fa112d5f,
    row 0x9d9a5c09d9a5c0 0x6225a3f6225a3f,
    row 0x6911be26911be2 0x966e41d966e41d,
    row 0xd2217d4d2217d4 0x2cde82b2cde82b,
    row 0xa4c0fb8a4c0fb8 0x593f047593f047,
    row 0x498c71e498c71e 0xb2738e1b2738e1,
    row 0x930aaae930aaae 0x64f555164f5551,
    row 0x26871ce26871ce 0xc978e31c978e31,
    row 0x4d620fc4d620fc 0x929df03929df03,
    row 0x9a5417a9a5417a 0x25abe8525abe85,
    row 0x34b827634b8276 0x4b47d894b47d89,
    row 0xffffffe 0xffffffe0000000,
    row 0xdc83a59237c5a4 0x237c5a4dc83a59,
    row 0xbd054b342fab48 0x42fab48bd054b3,
    row 0x7e08d6581f7292 0x81f72927e08d65,
    row 0xe71c2c918e3d26 0x18e3d26e71c2c9,
    row 0xeaaa1931555e4c 0x1555e4ceaaa193,
    row 0xf1c63250e39c9a 0xe39c9af1c6325,
    row 0x3be064bc41f934 0xc41f9343be064b,
    row 0x57d0897a82f668 0xa82f66857d0897,
    row 0x8fb112d704ecd2 0x704ecd28fb112d,
    row 0x74b373f8b488c 0xf8b488c074b373,
    row 0xa966f5f56910a 0xf56910a0a966f5,
    row 0x11ac9f9ee52606 0xee5260611ac9f9,
    row 0x385939dc7a4c62 0xc7a4c62385939d,
    row 0x54327ababc9854 0xabc985454327ab,
    row 0x8c64bc77393438 0x73934388c64bc7,
    row 0xc0c94ef3f26b10 0x3f26b10c0c94ef,
    row 0xa112d5f5ecd2a0 0x5ecd2a0a112d5f,
    row 0x6225a3f9d9a5c0 0x9d9a5c06225a3f,
    row 0x966e41d6911be2 0x6911be2966e41d,
    row 0x2cde82bd2217d4 0xd2217d42cde82b,
    row 0x593f047a4c0fb8 0xa4c0fb8593f047,
    row 0xb2738e1498c71e 0x498c71eb2738e1,
    row 0x64f5551930aaae 0x930aaae64f5551,
    row 0xc978e3126871ce 0x26871cec978e31,
    row 0x929df034d620fc 0x4d620fc929df03,
    row 0x25abe859a5417a 0x9a5417a25abe85,
    row 0x4b47d8934b8276 0x34b82764b47d89] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_54 : ∃ W, IsWeighingMatrix (n := 60) 54 W :=
  of_rows 60 54 (rotating_rows 15 #[
    (0x47b922edb6bf4a1, 0x8046dd104940b0e, 1),
    (0x11763bc7a508928, 0xee89c40058736d7, 2),
    (0x75b7d2878803744, 0xa482c38778c8bb, 4),
    (0xe9421493ba24023, 0x161ceb6c45da3dc, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_54 : ∃ W, IsWeighingMatrix (n := 64) 54 W :=
  of_rows 64 54 #[
    row 0x43bb531b43bb531b 0x1440ace01440ace0,
    row 0xa1dda936a1dda936 0xa2056c10a2056c1,
    row 0xd0eed46cd0eed46c 0x5102b8305102b83,
    row 0x68776ad868776ad8 0x8208950782089507,
    row 0x34bb35b134bb35b1 0x4104ca0e4104ca0e,
    row 0x1add9a631add9a63 0xa002651ca002651c,
    row 0xdee4dc60dee4dc6 0x5001b2385001b238,
    row 0x8677a68d8677a68d 0x2880597028805970,
    row 0x1611bac01611bac 0xee14e053ee14e053,
    row 0x80b0365680b03656 0x770ac1a9770ac1a9,
    row 0x40586c2b40586c2b 0xbb0583d4bb0583d4,
    row 0x202cd895202cd895 0xdd82076add82076a,
    row 0x1016b1ca1016b1ca 0xee410e35ee410e35,
    row 0x80b6365080b6365 0x77a01c9a77a01c9a,
    row 0x485c6b20485c6b2 0xbb50384dbb50384d,
    row 0x2c28d5902c28d59 0xdd2870a6dd2870a6,
    row 0x651b1440651b1440 0x9ae061bb9ae061bb,
    row 0xb2360a20b2360a20 0x4dc1b0dd4dc1b0dd,
    row 0x596c0510596c0510 0xa68358eea68358ee,
    row 0xacd88208acd88208 0x53072c7753072c77,
    row 0x56b1410456b14104 0xa90e16bba90e16bb,
    row 0x2b63a0022b63a002 0xd41c0bddd41c0bdd,
    row 0x95c6500195c65001 0x6a3885ee6a3885ee,
    row 0xca8d2880ca8d2880 0x3570c2773570c277,
    row 0x1b9aee141b9aee14 0xe0650143e0650143,
    row 0x364d770a364d770a 0xc1b280a1c1b280a1,
    row 0x6ca6bb056ca6bb05 0x835940d0835940d0,
    row 0xd853dd82d853dd82 0x7ac206807ac2068,
    row 0xb1a9ee41b1a9ee41 0xe5610340e561034,
    row 0x63d477a063d477a0 0x1c2b081a1c2b081a,
    row 0xc66abb50c66abb50 0x3895040d3895040d,
    row 0x8d35dd288d35dd28 0x70ca028670ca0286,
    row 0x1440ace043bb531b 0x43bb531b1440ace0,
    row 0xa2056c1a1dda936 0xa1dda9360a2056c1,
    row 0x5102b83d0eed46c 0xd0eed46c05102b83,
    row 0x8208950768776ad8 0x68776ad882089507,
    row 0x4104ca0e34bb35b1 0x34bb35b14104ca0e,
    row 0xa002651c1add9a63 0x1add9a63a002651c,
    row 0x5001b2380dee4dc6 0xdee4dc65001b238,
    row 0x288059708677a68d 0x8677a68d28805970,
    row 0xee14e05301611bac 0x1611bacee14e053,
    row 0x770ac1a980b03656 0x80b03656770ac1a9,
    row 0xbb0583d440586c2b 0x40586c2bbb0583d4,
    row 0xdd82076a202cd895 0x202cd895dd82076a,
    row 0xee410e351016b1ca 0x1016b1caee410e35,
    row 0x77a01c9a080b6365 0x80b636577a01c9a,
    row 0xbb50384d0485c6b2 0x485c6b2bb50384d,
    row 0xdd2870a602c28d59 0x2c28d59dd2870a6,
    row 0x9ae061bb651b1440 0x651b14409ae061bb,
    row 0x4dc1b0ddb2360a20 0xb2360a204dc1b0dd,
    row 0xa68358ee596c0510 0x596c0510a68358ee,
    row 0x53072c77acd88208 0xacd8820853072c77,
    row 0xa90e16bb56b14104 0x56b14104a90e16bb,
    row 0xd41c0bdd2b63a002 0x2b63a002d41c0bdd,
    row 0x6a3885ee95c65001 0x95c650016a3885ee,
    row 0x3570c277ca8d2880 0xca8d28803570c277,
    row 0xe06501431b9aee14 0x1b9aee14e0650143,
    row 0xc1b280a1364d770a 0x364d770ac1b280a1,
    row 0x835940d06ca6bb05 0x6ca6bb05835940d0,
    row 0x7ac2068d853dd82 0xd853dd8207ac2068,
    row 0xe561034b1a9ee41 0xb1a9ee410e561034,
    row 0x1c2b081a63d477a0 0x63d477a01c2b081a,
    row 0x3895040dc66abb50 0xc66abb503895040d,
    row 0x70ca02868d35dd28 0x8d35dd2870ca0286] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_54 : ∃ W, IsWeighingMatrix (n := 68) 54 W :=
  of_rows 68 54 (rotating_rows 17 #[
    (0xe9be233a4208a135f, 0x160158c489301e8a0, 1),
    (0xa4634fb2c26be4980, 0x4b98900d3d1401045, 2),
    (0x510404d7c80696312, 0xc97a2827d968ce9, 4),
    (0x9af806492e622c02, 0xf45028822918dd37c, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_54 : ∃ W, IsWeighingMatrix (n := 72) 54 W :=
  of_rows 72 54 #[
    row 0xf6af0c148f6af0c148 0x950d00310950d0031,
    row 0xfb1786091fb1786091 0x4e84806204e848062,
    row 0x7d8bc31227d8bc3122 0x8274040c48274040c4,
    row 0xbec5c1845bec5c1845 0x413a02188413a02188,
    row 0xdf62c0c8adf62c0c8a 0x209d01111209d01111,
    row 0x6ff1407146ff140714 0x900e80823900e80823,
    row 0xb7f8a0229b7f8a0229 0x480740446480740446,
    row 0xdbbc70052dbbc70052 0x24438028c24438028c,
    row 0xedde180a4edde180a4 0x1221e01181221e0118,
    row 0xe16de9080e16de9080 0x1e92062601e9206260,
    row 0x70f6d224070f6d2240 0x8f090c4308f090c430,
    row 0xb87b64420b87b64420 0x478498818478498818,
    row 0x5c7d88a105c7d88a10 0xa3827100ca3827100c,
    row 0x2e3ed14082e3ed1408 0xd1c122206d1c122206,
    row 0x175f62804175f62804 0xe8a084603e8a084603,
    row 0xbef852020bef85202 0xf41048d01f41048d01,
    row 0x85b7ca40185b7ca401 0x7a48119807a4811980,
    row 0xc2dbd4900c2dbd4900 0x3d24230c03d24230c0,
    row 0x35209143035209143 0x8c76ebc008c76ebc,
    row 0x1a4449a101a4449a1 0x8018bb65e8018bb65e,
    row 0x80c8825d080c8825d0 0x40313da2f40313da2f,
    row 0xc011412e8c011412e8 0x20623ed1720623ed17,
    row 0x6022a08746022a0874 0x10445f78b10445f78b,
    row 0x30451043a30451043a 0x808efbc50808efbc5,
    row 0x180a4821d180a4821d 0x411b7de20411b7de2,
    row 0xc14a410e0c14a410e 0x2231bef102231bef1,
    row 0x62912087062912087 0x1462df7801462df78,
    row 0xa40047a12a40047a12 0x1881b85ed1881b85ed,
    row 0x48c023c0948c023c09 0x3100dc3f63100dc3f6,
    row 0x912011f04912011f04 0x62406e0fb62406e0fb,
    row 0x229028e82229028e82 0xc4601717dc4601717d,
    row 0x450834641450834641 0x88b00b9be88b00b9be,
    row 0x8a043a3208a043a320 0x119805cdf119805cdf,
    row 0x14823d09014823d090 0x230c02f6f230c02f6f,
    row 0x29011e84829011e848 0x4606217b74606217b7,
    row 0x52008f42452008f424 0x8c0330bdb8c0330bdb,
    row 0x950d0031f6af0c148 0xf6af0c1480950d0031,
    row 0x4e848062fb1786091 0xfb178609104e848062,
    row 0x8274040c47d8bc3122 0x7d8bc31228274040c4,
    row 0x413a02188bec5c1845 0xbec5c1845413a02188,
    row 0x209d01111df62c0c8a 0xdf62c0c8a209d01111,
    row 0x900e808236ff140714 0x6ff140714900e80823,
    row 0x480740446b7f8a0229 0xb7f8a0229480740446,
    row 0x24438028cdbbc70052 0xdbbc7005224438028c,
    row 0x1221e0118edde180a4 0xedde180a41221e0118,
    row 0x1e9206260e16de9080 0xe16de90801e9206260,
    row 0x8f090c43070f6d2240 0x70f6d22408f090c430,
    row 0x478498818b87b64420 0xb87b64420478498818,
    row 0xa3827100c5c7d88a10 0x5c7d88a10a3827100c,
    row 0xd1c1222062e3ed1408 0x2e3ed1408d1c122206,
    row 0xe8a084603175f62804 0x175f62804e8a084603,
    row 0xf41048d010bef85202 0xbef85202f41048d01,
    row 0x7a481198085b7ca401 0x85b7ca4017a4811980,
    row 0x3d24230c0c2dbd4900 0xc2dbd49003d24230c0,
    row 0x8c76ebc035209143 0x35209143008c76ebc,
    row 0x8018bb65e01a4449a1 0x1a4449a18018bb65e,
    row 0x40313da2f80c8825d0 0x80c8825d040313da2f,
    row 0x20623ed17c011412e8 0xc011412e820623ed17,
    row 0x10445f78b6022a0874 0x6022a087410445f78b,
    row 0x808efbc530451043a 0x30451043a0808efbc5,
    row 0x411b7de2180a4821d 0x180a4821d0411b7de2,
    row 0x2231bef10c14a410e 0xc14a410e02231bef1,
    row 0x1462df78062912087 0x6291208701462df78,
    row 0x1881b85eda40047a12 0xa40047a121881b85ed,
    row 0x3100dc3f648c023c09 0x48c023c093100dc3f6,
    row 0x62406e0fb912011f04 0x912011f0462406e0fb,
    row 0xc4601717d229028e82 0x229028e82c4601717d,
    row 0x88b00b9be450834641 0x45083464188b00b9be,
    row 0x119805cdf8a043a320 0x8a043a320119805cdf,
    row 0x230c02f6f14823d090 0x14823d090230c02f6f,
    row 0x4606217b729011e848 0x29011e8484606217b7,
    row 0x8c0330bdb52008f424 0x52008f4248c0330bdb] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_54 : ∃ W, IsWeighingMatrix (n := 76) 54 W :=
  of_rows 76 54 (rotating_rows 19 #[
    (0x140d6c8f5fc37d4c000, 0x82109370a03c80a2008, 1),
    (0x8a1d8d6052600007901, 0x75e27210811004786fa, 2),
    (0xafb0f3000242104dc28, 0x404f088021ac0a323d7, 4),
    (0x98000809e1d789c1084, 0x440115f61e28760a06b, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_54 : ∃ W, IsWeighingMatrix (n := 80) 54 W :=
  of_rows 80 54 #[
    row 0x271fa89811271fa89811 0x90805620229080562022,
    row 0x138fd44c22138fd44c22 0x48602310444860231044,
    row 0x9e7ea244409e7ea2444 0xa410118888a410118888,
    row 0x84d3fd108884d3fd1088 0x522800c510522800c510,
    row 0xc269f68910c269f68910 0x29140862202914086220,
    row 0xe134f34620e134f34620 0x148a043041148a043041,
    row 0x70ba79a04170ba79a041 0xa450218820a45021882,
    row 0x387d34d082387d34d082 0x8502810d048502810d04,
    row 0x9c3e9269049c3e926904 0x42814886084281488608,
    row 0x4e3f4136084e3f413608 0x2140ac40112140ac4011,
    row 0x50072045885007204588 0x2fe8408a262fe8408a26,
    row 0x28039088c428039088c4 0x97d421111397d4211113,
    row 0x1421c110621421c11062 0xcbca122289cbca122289,
    row 0xa10e220310a10e22031 0xe5e5044344e5e5044344,
    row 0x5087442180508744218 0xf2d28881a2f2d28881a2,
    row 0x2a438810c02a438810c 0xf9494104d1f9494104d1,
    row 0x1721104860172110486 0xfc84a20a68fc84a20a68,
    row 0x80b902084380b9020843 0x7e425411347e42541134,
    row 0x405c841221405c841221 0xbf2128209abf2128209a,
    row 0xa00e482310a00e482310 0x5f9090444d5f9090444d,
    row 0xb2011a1005b2011a1005 0x8c221c9fa08c221c9fa,
    row 0x5902250a025902250a02 0x844440e4fd844440e4fd,
    row 0x2c844285012c84428501 0xc20888727ec20888727e,
    row 0x16488942801648894280 0x611104393f611104393f,
    row 0x8b1104a1408b1104a140 0x30a2021e9f30a2021e9f,
    row 0x45a20250a045a20250a0 0x1844190f4f1844190f4f,
    row 0x22c411285022c4112850 0x8c082c87a78c082c87a7,
    row 0x91482094289148209428 0x46104e43d346104e43d3,
    row 0xc890484814c890484814 0x23208723e923208723e9,
    row 0x646084240a646084240a 0x11811393f411811393f4,
    row 0x44232fe42044232fe42 0x8ac85009c08ac85009c,
    row 0x8a1197d2108a1197d21 0x111642804e111642804e,
    row 0x11308cbe9011308cbe90 0x220b214027220b214027,
    row 0x22184e5d4822184e5d48 0x440590a213440590a213,
    row 0x440c2f2ca4440c2f2ca4 0x8822c053098822c05309,
    row 0x88061f945288061f9452 0x1051602b841051602b84,
    row 0x10630fc82910630fc829 0x2088b015c22088b015c2,
    row 0x209187e614209187e614 0x41245808e141245808e1,
    row 0x4108cbf10a4108cbf10a 0x82322406708232240670,
    row 0x820465f885820465f885 0x4591a013804591a0138,
    row 0x9080562022271fa89811 0x271fa898119080562022,
    row 0x4860231044138fd44c22 0x138fd44c224860231044,
    row 0xa41011888809e7ea2444 0x9e7ea2444a410118888,
    row 0x522800c51084d3fd1088 0x84d3fd1088522800c510,
    row 0x2914086220c269f68910 0xc269f689102914086220,
    row 0x148a043041e134f34620 0xe134f34620148a043041,
    row 0xa4502188270ba79a041 0x70ba79a0410a45021882,
    row 0x8502810d04387d34d082 0x387d34d0828502810d04,
    row 0x42814886089c3e926904 0x9c3e9269044281488608,
    row 0x2140ac40114e3f413608 0x4e3f4136082140ac4011,
    row 0x2fe8408a265007204588 0x50072045882fe8408a26,
    row 0x97d421111328039088c4 0x28039088c497d4211113,
    row 0xcbca1222891421c11062 0x1421c11062cbca122289,
    row 0xe5e50443440a10e22031 0xa10e22031e5e5044344,
    row 0xf2d28881a20508744218 0x508744218f2d28881a2,
    row 0xf9494104d102a438810c 0x2a438810cf9494104d1,
    row 0xfc84a20a680172110486 0x172110486fc84a20a68,
    row 0x7e4254113480b9020843 0x80b90208437e42541134,
    row 0xbf2128209a405c841221 0x405c841221bf2128209a,
    row 0x5f9090444da00e482310 0xa00e4823105f9090444d,
    row 0x8c221c9fab2011a1005 0xb2011a100508c221c9fa,
    row 0x844440e4fd5902250a02 0x5902250a02844440e4fd,
    row 0xc20888727e2c84428501 0x2c84428501c20888727e,
    row 0x611104393f1648894280 0x1648894280611104393f,
    row 0x30a2021e9f8b1104a140 0x8b1104a14030a2021e9f,
    row 0x1844190f4f45a20250a0 0x45a20250a01844190f4f,
    row 0x8c082c87a722c4112850 0x22c41128508c082c87a7,
    row 0x46104e43d39148209428 0x914820942846104e43d3,
    row 0x23208723e9c890484814 0xc89048481423208723e9,
    row 0x11811393f4646084240a 0x646084240a11811393f4,
    row 0x8ac85009c044232fe42 0x44232fe4208ac85009c,
    row 0x111642804e08a1197d21 0x8a1197d21111642804e,
    row 0x220b21402711308cbe90 0x11308cbe90220b214027,
    row 0x440590a21322184e5d48 0x22184e5d48440590a213,
    row 0x8822c05309440c2f2ca4 0x440c2f2ca48822c05309,
    row 0x1051602b8488061f9452 0x88061f94521051602b84,
    row 0x2088b015c210630fc829 0x10630fc8292088b015c2,
    row 0x41245808e1209187e614 0x209187e61441245808e1,
    row 0x82322406704108cbf10a 0x4108cbf10a8232240670,
    row 0x4591a0138820465f885 0x820465f88504591a0138] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_54 : ∃ W, IsWeighingMatrix (n := 84) 54 W :=
  of_rows 84 54 (rotating_rows 21 #[
    (0x4a016b629d510b064bb0, 0x48000801c608044c1b447, 1),
    (0xc700100a40c976040226, 0xf28daa000243688ea8858, 2),
    (0xd08a992ec10001200718, 0x3220106d11c80521ad8a7, 4),
    (0x325d819100bca36a90001, 0xda2386845431c0009402, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_54 : ∃ W, IsWeighingMatrix (n := 88) 54 W :=
  of_rows 88 54 #[
    row 0xc23d4c40353c23d4c40353 0x1002b01040c1002b01040c,
    row 0xe11ea4206a6e11ea4206a6 0x801580801908015808019,
    row 0x709f501054d709f501054d 0x400ac040320400ac04032,
    row 0x384fa80829b384fa80829b 0x210540206402105402064,
    row 0x1c27d4045361c27d404536 0x11828010c8011828010c8,
    row 0x8e13e80226d8e13e80226d 0x8c1400990008c1400990,
    row 0x4709f4014da4709f4014da 0x560a0032000560a00320,
    row 0x2394f8009b52394f8009b5 0x2b0500640002b0500640,
    row 0x11ca7e0036a11ca7e0036a 0x8015808048180158080481,
    row 0x8f53d006d408f53d006d4 0x400ac040103400ac040103,
    row 0x847a9c805a9847a9c805a9 0x2005602020620056020206,
    row 0x1a9885a98201a9885a9820 0xe5601206080e5601206080,
    row 0xd5c43530100d5c4353010 0xf2a0080c840f2a0080c840,
    row 0x6ae22a680806ae22a6808 0xf9400419020f9400419020,
    row 0x8347114d8048347114d804 0x7cb000320107cb00032010,
    row 0x41a38a9b00241a38a9b002 0xbe480064008be480064008,
    row 0xa0c1c536801a0c1c536801 0x5f2400c80045f2400c8004,
    row 0x5070e26d4005070e26d400 0xaf820190002af820190002,
    row 0xa82870daa00a82870daa00 0x57c1032000157c10320001,
    row 0xd40439b5100d40439b5100 0x2be08240c002be08240c00,
    row 0x6a021f6a0806a021f6a080 0x95e04081a0095e04081a00,
    row 0x35110ed484035110ed4840 0xcae02103100cae02103100,
    row 0x8d4c020ac008d4c020ac 0x2103310f5302103310f53,
    row 0x5a9801056005a9801056 0x10067887a9010067887a9,
    row 0x35340082b0035340082b 0x80c9c47d40080c9c47d4,
    row 0x800a6e00415800a6e00415 0x4190e23ea004190e23ea,
    row 0x4014d90060a4014d90060a 0x2320711f5002320711f5,
    row 0x2009b4803052009b480305 0x80064038cfa80064038cfa,
    row 0x1013684058210136840582 0x400c821c27d400c821c27d,
    row 0x806d4202c10806d4202c1 0x2019010e53e2019010e53e,
    row 0x40da810560040da810560 0x1012048729f1012048729f,
    row 0x21b50082b0021b50082b0 0x8040c43d4f08040c43d4f,
    row 0x116a4041580116a404158 0x4081a21ea704081a21ea7,
    row 0x6a6043958806a604395880 0x8180106a6118180106a611,
    row 0xd4c023ca840d4c023ca840 0x320083570803200835708,
    row 0xa9a013e5020a9a013e5020 0x640041ab840640041ab84,
    row 0x536009f2810536009f2810 0xc90020d1c20c90020d1c2,
    row 0xa6c006f9008a6c006f9008 0x190801068e1190801068e1,
    row 0x4db0017c8044db0017c804 0x3204028347032040283470,
    row 0x9b4802be0029b4802be002 0x64020141a3864020141a38,
    row 0x36a4015f00136a4015f001 0xc80102a091cc80102a091c,
    row 0x6d4200afc006d4200afc00 0x9020835008e9020835008e,
    row 0xda810257a00da810257a00 0x206041a8047206041a8047,
    row 0xb520832b900b520832b900 0x40c020d442340c020d4423,
    row 0x1002b01040cc23d4c40353 0xc23d4c403531002b01040c,
    row 0x8015808019e11ea4206a6 0xe11ea4206a608015808019,
    row 0x400ac04032709f501054d 0x709f501054d0400ac04032,
    row 0x2105402064384fa80829b 0x384fa80829b02105402064,
    row 0x11828010c81c27d404536 0x1c27d404536011828010c8,
    row 0x8c14009908e13e80226d 0x8e13e80226d008c1400990,
    row 0x560a003204709f4014da 0x4709f4014da00560a00320,
    row 0x2b05006402394f8009b5 0x2394f8009b5002b0500640,
    row 0x8015808048111ca7e0036a 0x11ca7e0036a80158080481,
    row 0x400ac04010308f53d006d4 0x8f53d006d4400ac040103,
    row 0x20056020206847a9c805a9 0x847a9c805a920056020206,
    row 0xe56012060801a9885a9820 0x1a9885a9820e5601206080,
    row 0xf2a0080c8400d5c4353010 0xd5c4353010f2a0080c840,
    row 0xf940041902006ae22a6808 0x6ae22a6808f9400419020,
    row 0x7cb000320108347114d804 0x8347114d8047cb00032010,
    row 0xbe48006400841a38a9b002 0x41a38a9b002be480064008,
    row 0x5f2400c8004a0c1c536801 0xa0c1c5368015f2400c8004,
    row 0xaf8201900025070e26d400 0x5070e26d400af820190002,
    row 0x57c10320001a82870daa00 0xa82870daa0057c10320001,
    row 0x2be08240c00d40439b5100 0xd40439b51002be08240c00,
    row 0x95e04081a006a021f6a080 0x6a021f6a08095e04081a00,
    row 0xcae0210310035110ed4840 0x35110ed4840cae02103100,
    row 0x2103310f53008d4c020ac 0x8d4c020ac02103310f53,
    row 0x10067887a9005a9801056 0x5a9801056010067887a9,
    row 0x80c9c47d40035340082b 0x35340082b0080c9c47d4,
    row 0x4190e23ea800a6e00415 0x800a6e00415004190e23ea,
    row 0x2320711f54014d90060a 0x4014d90060a002320711f5,
    row 0x80064038cfa2009b480305 0x2009b48030580064038cfa,
    row 0x400c821c27d10136840582 0x10136840582400c821c27d,
    row 0x2019010e53e0806d4202c1 0x806d4202c12019010e53e,
    row 0x1012048729f040da810560 0x40da8105601012048729f,
    row 0x8040c43d4f021b50082b0 0x21b50082b008040c43d4f,
    row 0x4081a21ea70116a404158 0x116a40415804081a21ea7,
    row 0x8180106a6116a604395880 0x6a6043958808180106a611,
    row 0x3200835708d4c023ca840 0xd4c023ca84003200835708,
    row 0x640041ab84a9a013e5020 0xa9a013e50200640041ab84,
    row 0xc90020d1c2536009f2810 0x536009f28100c90020d1c2,
    row 0x190801068e1a6c006f9008 0xa6c006f9008190801068e1,
    row 0x320402834704db0017c804 0x4db0017c80432040283470,
    row 0x64020141a389b4802be002 0x9b4802be00264020141a38,
    row 0xc80102a091c36a4015f001 0x36a4015f001c80102a091c,
    row 0x9020835008e6d4200afc00 0x6d4200afc009020835008e,
    row 0x206041a8047da810257a00 0xda810257a00206041a8047,
    row 0x40c020d4423b520832b900 0xb520832b90040c020d4423] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_54 : ∃ W, IsWeighingMatrix (n := 92) 54 W :=
  of_rows 92 54 (rotating_rows 23 #[
    (0x40cba4400e035c1b980c621, 0xa1301a000088a3404510142, 1),
    (0x2200004ba60406310946808, 0xe005b0190a880a16b8373, 2),
    (0xe760ea03188760321000022, 0x80b15440508974c0900380, 4),
    (0x18c421016280380150980d, 0xa20285cec1d4880002065d2, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_54 : ∃ W, IsWeighingMatrix (n := 96) 54 W :=
  of_rows 96 54 #[
    row 0x20c20c20c00020c20c20c000 0x9e19e19e10009e19e19e1000,
    row 0x821821821000821821821000 0x5d25d25d20005d25d25d2000,
    row 0x412412412000412412412000 0x3cc3cc3cc0003cc3cc3cc000,
    row 0xea4ea4ea4000ea4ea4ea4000 0x109109109000109109109000,
    row 0xe4ae4ae4a000e4ae4ae4a000 0x94094094000094094094000,
    row 0xf11f11f11000f11f11f11000 0x62062062000062062062000,
    row 0x527527527000527527527000 0x850850850000850850850000,
    row 0x257257257000257257257000 0x488488488000488488488000,
    row 0x88f88f88f00088f88f88f000 0x320320320000320320320000,
    row 0x904904904000904904904000 0x2b92b92b90002b92b92b9000,
    row 0x282282282000282282282000 0x47c47c47c00047c47c47c000,
    row 0x441441441000441441441000 0x93a93a93a00093a93a93a000,
    row 0x9e120c0009e19e120c0009e1 0x20c9e100020c20c9e100020c,
    row 0x5d28210005d25d28210005d2 0x8215d20008218215d2000821,
    row 0x3cc4120003cc3cc4120003cc 0x4123cc0004124123cc000412,
    row 0x109ea4000109109ea4000109 0xea4109000ea4ea4109000ea4,
    row 0x94e4a000094094e4a000094 0xe4a094000e4ae4a094000e4a,
    row 0x62f11000062062f11000062 0xf11062000f11f11062000f11,
    row 0x850527000850850527000850 0x527850000527527850000527,
    row 0x488257000488488257000488 0x257488000257257488000257,
    row 0x32088f00032032088f000320 0x88f32000088f88f32000088f,
    row 0x2b99040002b92b99040002b9 0x9042b90009049042b9000904,
    row 0x47c28200047c47c28200047c 0x28247c00028228247c000282,
    row 0x93a44100093a93a44100093a 0x44193a00044144193a000441,
    row 0x20c0009e19e120c0009e19e1 0x9e100020c20c9e100020c20c,
    row 0x8210005d25d28210005d25d2 0x5d20008218215d2000821821,
    row 0x4120003cc3cc4120003cc3cc 0x3cc0004124123cc000412412,
    row 0xea4000109109ea4000109109 0x109000ea4ea4109000ea4ea4,
    row 0xe4a000094094e4a000094094 0x94000e4ae4a094000e4ae4a,
    row 0xf11000062062f11000062062 0x62000f11f11062000f11f11,
    row 0x527000850850527000850850 0x850000527527850000527527,
    row 0x257000488488257000488488 0x488000257257488000257257,
    row 0x88f00032032088f000320320 0x32000088f88f32000088f88f,
    row 0x9040002b92b99040002b92b9 0x2b90009049042b9000904904,
    row 0x28200047c47c28200047c47c 0x47c00028228247c000282282,
    row 0x44100093a93a44100093a93a 0x93a00044144193a000441441,
    row 0x9e120c9e10009e120c9e1 0x20c9e120c00020c9e120c,
    row 0x5d28215d20005d28215d2 0x8215d28210008215d2821,
    row 0x3cc4123cc0003cc4123cc 0x4123cc4120004123cc412,
    row 0x109ea4109000109ea4109 0xea4109ea4000ea4109ea4,
    row 0x94e4a094000094e4a094 0xe4a094e4a000e4a094e4a,
    row 0x62f11062000062f11062 0xf11062f11000f11062f11,
    row 0x850527850000850527850 0x527850527000527850527,
    row 0x488257488000488257488 0x257488257000257488257,
    row 0x32088f32000032088f320 0x88f32088f00088f32088f,
    row 0x2b99042b90002b99042b9 0x9042b99040009042b9904,
    row 0x47c28247c00047c28247c 0x28247c28200028247c282,
    row 0x93a44193a00093a44193a 0x44193a44100044193a441,
    row 0x9e19e19e100020c20c20c000 0x20c20c20c0009e19e19e1000,
    row 0x5d25d25d2000821821821000 0x8218218210005d25d25d2000,
    row 0x3cc3cc3cc000412412412000 0x4124124120003cc3cc3cc000,
    row 0x109109109000ea4ea4ea4000 0xea4ea4ea4000109109109000,
    row 0x94094094000e4ae4ae4a000 0xe4ae4ae4a000094094094000,
    row 0x62062062000f11f11f11000 0xf11f11f11000062062062000,
    row 0x850850850000527527527000 0x527527527000850850850000,
    row 0x488488488000257257257000 0x257257257000488488488000,
    row 0x32032032000088f88f88f000 0x88f88f88f000320320320000,
    row 0x2b92b92b9000904904904000 0x9049049040002b92b92b9000,
    row 0x47c47c47c000282282282000 0x28228228200047c47c47c000,
    row 0x93a93a93a000441441441000 0x44144144100093a93a93a000,
    row 0x20c9e100020c9e120c0009e1 0x9e120c0009e120c9e100020c,
    row 0x8215d20008215d28210005d2 0x5d28210005d28215d2000821,
    row 0x4123cc0004123cc4120003cc 0x3cc4120003cc4123cc000412,
    row 0xea4109000ea4109ea4000109 0x109ea4000109ea4109000ea4,
    row 0xe4a094000e4a094e4a000094 0x94e4a000094e4a094000e4a,
    row 0xf11062000f11062f11000062 0x62f11000062f11062000f11,
    row 0x527850000527850527000850 0x850527000850527850000527,
    row 0x257488000257488257000488 0x488257000488257488000257,
    row 0x88f32000088f32088f000320 0x32088f00032088f32000088f,
    row 0x9042b90009042b99040002b9 0x2b99040002b99042b9000904,
    row 0x28247c00028247c28200047c 0x47c28200047c28247c000282,
    row 0x44193a00044193a44100093a 0x93a44100093a44193a000441,
    row 0x9e100020c20c20c0009e19e1 0x20c0009e19e19e100020c20c,
    row 0x5d20008218218210005d25d2 0x8210005d25d25d2000821821,
    row 0x3cc0004124124120003cc3cc 0x4120003cc3cc3cc000412412,
    row 0x109000ea4ea4ea4000109109 0xea4000109109109000ea4ea4,
    row 0x94000e4ae4ae4a000094094 0xe4a000094094094000e4ae4a,
    row 0x62000f11f11f11000062062 0xf11000062062062000f11f11,
    row 0x850000527527527000850850 0x527000850850850000527527,
    row 0x488000257257257000488488 0x257000488488488000257257,
    row 0x32000088f88f88f000320320 0x88f00032032032000088f88f,
    row 0x2b90009049049040002b92b9 0x9040002b92b92b9000904904,
    row 0x47c00028228228200047c47c 0x28200047c47c47c000282282,
    row 0x93a00044144144100093a93a 0x44100093a93a93a000441441,
    row 0x20c9e120c0009e120c9e1 0x9e120c9e100020c9e120c,
    row 0x8215d28210005d28215d2 0x5d28215d20008215d2821,
    row 0x4123cc4120003cc4123cc 0x3cc4123cc0004123cc412,
    row 0xea4109ea4000109ea4109 0x109ea4109000ea4109ea4,
    row 0xe4a094e4a000094e4a094 0x94e4a094000e4a094e4a,
    row 0xf11062f11000062f11062 0x62f11062000f11062f11,
    row 0x527850527000850527850 0x850527850000527850527,
    row 0x257488257000488257488 0x488257488000257488257,
    row 0x88f32088f00032088f320 0x32088f32000088f32088f,
    row 0x9042b99040002b99042b9 0x2b99042b90009042b9904,
    row 0x28247c28200047c28247c 0x47c28247c00028247c282,
    row 0x44193a44100093a44193a 0x93a44193a00044193a441] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_54 : ∃ W, IsWeighingMatrix (n := 100) 54 W :=
  of_rows 100 54 (rotating_rows 25 #[
    (0x3de8ad8640a0020c048046a8c, 0xc217500112402020600508001, 1),
    (0x491036a2f7808d519010300, 0xa04c415d084a10002106024, 2),
    (0x120304011aa320ae842044900, 0x8060401420005b517bc190280, 4),
    (0x235464030200028131842ea0, 0x28400089018200124407bd15b, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W104_54 : ∃ W, IsWeighingMatrix (n := 104) 54 W :=
  of_rows 104 54 #[
    row 0x7000c945c25247000c945c2524 0x2500032208c002500032208c0,
    row 0x380464a2e0a48380464a2e0a48 0x1280019111800128001911180,
    row 0x1c023251714901c02325171490 0x8090000c883018090000c88301,
    row 0xe051908b89210e051908b8921 0x40480006446024048000644602,
    row 0x7028c845d24207028c845d242 0xa020000322c04a020000322c04,
    row 0x38146422e485038146422e485 0x50100021918085010002191808,
    row 0x1c4a3211690a01c4a3211690a 0x28080010c901128080010c9011,
    row 0xe251b08b21400e251b08b214 0x94000008640239400000864023,
    row 0x7128f844429007128f844429 0x4a000004320464a00000432046,
    row 0x3c945c22852003c945c22852 0x250000221808c250000221808c,
    row 0x801e4a2e110a4801e4a2e110a4 0x128000110c118128000110c118,
    row 0xc00b251708149c00b251708149 0x9400008862300940000886230,
    row 0xe001928b84292e001928b84292 0x4a000244246004a0002442460,
    row 0x1ca49910000001ca49910 0x52614811802e152614811802e1,
    row 0x400d490c88000400d490c88 0x2930a423011702930a42301170,
    row 0x60069206440006006920644 0x14985206028b814985206028b8,
    row 0x70012423220007001242322 0x8a48290c0445c8a48290c0445c,
    row 0x38024841910003802484191 0xc52014980822ec52014980822e,
    row 0x1c0090b0c80001c0090b0c8 0x62900a701011762900a7010117,
    row 0xe012148640000e01214864 0x314c05202308b314c05202308b,
    row 0x7024284320000702428432 0x98a202804784598a2028047845,
    row 0x3808522190000380852219 0x4c5101408dc224c5101408dc22,
    row 0x1c10a510c00001c10a510c 0x262c808118e11262c808118e11,
    row 0xe214888600000e2148886 0x93124042317089312404231708,
    row 0x702924430000070292443 0x498d200460b84498d200460b84,
    row 0x385252210000038525221 0xa4c29008c05c2a4c29008c05c2,
    row 0x43a1490a4000043a1490a40000 0x844a30000e325844a30000e325,
    row 0x21d292052000021d2920520000 0xc224602007192c224602007192,
    row 0x10ed24029000010ed240290000 0x6110c070028c96110c070028c9,
    row 0x88724841480008872484148000 0x308980b801464308980b801464,
    row 0x443c9080a4000443c9080a4000 0x9843011c00a329843011c00a32,
    row 0xa219214052000a219214052000 0x4c26020e005194c26020e00519,
    row 0xd10a42a028000d10a42a028000 0x261404470128c261404470128c,
    row 0xe884851014000e884851014000 0x130808c380946130808c380946,
    row 0x74410a480a00074410a480a000 0x89801181c04a389801181c04a3,
    row 0x3a2214a4040003a2214a404000 0x44c02300e125144c02300e1251,
    row 0x1d142912020001d14291202000 0x22604600719282260460071928,
    row 0xe885269000000e88526900000 0x11308c0038c9411308c0038c94,
    row 0x8740a494800008740a49480000 0x89918001c64a089918001c64a,
    row 0x292422549804a292422549804a 0x46021d0000e0046021d0000e00,
    row 0x5246110a4c0255246110a4c025 0x8c010e80007008c010e8000700,
    row 0xa483088527012a483088527012 0x18088740003801808874000380,
    row 0x49098462928094909846292809 0x30144380001c030144380001c0,
    row 0x9214c231494049214c23149404 0x602221c0000e0602221c0000e0,
    row 0x242a6118a4a02242a6118a4a02 0xc04510c000070c04510c000070,
    row 0x4851308c525014851308c52501 0x808e884000038808e884000038,
    row 0x90a098662928090a0986629280 0x11f44000001c011f44000001c,
    row 0x214c4c1314940214c4c1314940 0x233a2000000e0233a2000000e,
    row 0x429226098a4a0429226098a4a0 0x461d100000070461d10000007,
    row 0x85211324c425085211324c4250 0x8c0e8800100308c0e88001003,
    row 0xa488992621280a48899262128 0x11807440018011180744001801,
    row 0x149044e930094149044e930094 0x23043a0001c0023043a0001c00,
    row 0x2500032208c07000c945c2524 0x7000c945c252402500032208c0,
    row 0x128001911180380464a2e0a48 0x380464a2e0a480128001911180,
    row 0x8090000c883011c02325171490 0x1c023251714908090000c88301,
    row 0x40480006446020e051908b8921 0xe051908b89214048000644602,
    row 0xa020000322c0407028c845d242 0x7028c845d242a020000322c04,
    row 0x5010002191808038146422e485 0x38146422e4855010002191808,
    row 0x28080010c901101c4a3211690a 0x1c4a3211690a28080010c9011,
    row 0x940000086402300e251b08b214 0xe251b08b2149400000864023,
    row 0x4a00000432046007128f844429 0x7128f8444294a00000432046,
    row 0x250000221808c003c945c22852 0x3c945c22852250000221808c,
    row 0x128000110c118801e4a2e110a4 0x801e4a2e110a4128000110c118,
    row 0x940000886230c00b251708149 0xc00b2517081490940000886230,
    row 0x4a0002442460e001928b84292 0xe001928b8429204a0002442460,
    row 0x52614811802e1000001ca49910 0x1ca4991052614811802e1,
    row 0x2930a42301170000400d490c88 0x400d490c882930a42301170,
    row 0x14985206028b80006006920644 0x600692064414985206028b8,
    row 0x8a48290c0445c0007001242322 0x70012423228a48290c0445c,
    row 0xc52014980822e0003802484191 0x3802484191c52014980822e,
    row 0x62900a70101170001c0090b0c8 0x1c0090b0c862900a7010117,
    row 0x314c05202308b0000e01214864 0xe01214864314c05202308b,
    row 0x98a20280478450000702428432 0x70242843298a2028047845,
    row 0x4c5101408dc220000380852219 0x3808522194c5101408dc22,
    row 0x262c808118e1100001c10a510c 0x1c10a510c262c808118e11,
    row 0x931240423170800000e2148886 0xe21488869312404231708,
    row 0x498d200460b840000070292443 0x70292443498d200460b84,
    row 0xa4c29008c05c20000038525221 0x38525221a4c29008c05c2,
    row 0x844a30000e32543a1490a40000 0x43a1490a40000844a30000e325,
    row 0xc22460200719221d2920520000 0x21d2920520000c224602007192,
    row 0x6110c070028c910ed240290000 0x10ed2402900006110c070028c9,
    row 0x308980b8014648872484148000 0x8872484148000308980b801464,
    row 0x9843011c00a32443c9080a4000 0x443c9080a40009843011c00a32,
    row 0x4c26020e00519a219214052000 0xa2192140520004c26020e00519,
    row 0x261404470128cd10a42a028000 0xd10a42a028000261404470128c,
    row 0x130808c380946e884851014000 0xe884851014000130808c380946,
    row 0x89801181c04a374410a480a000 0x74410a480a00089801181c04a3,
    row 0x44c02300e12513a2214a404000 0x3a2214a40400044c02300e1251,
    row 0x22604600719281d14291202000 0x1d142912020002260460071928,
    row 0x11308c0038c940e88526900000 0xe8852690000011308c0038c94,
    row 0x89918001c64a8740a49480000 0x8740a49480000089918001c64a,
    row 0x46021d0000e00292422549804a 0x292422549804a46021d0000e00,
    row 0x8c010e80007005246110a4c025 0x5246110a4c0258c010e8000700,
    row 0x1808874000380a483088527012 0xa4830885270121808874000380,
    row 0x30144380001c04909846292809 0x490984629280930144380001c0,
    row 0x602221c0000e09214c23149404 0x9214c23149404602221c0000e0,
    row 0xc04510c000070242a6118a4a02 0x242a6118a4a02c04510c000070,
    row 0x808e8840000384851308c52501 0x4851308c52501808e884000038,
    row 0x11f44000001c90a0986629280 0x90a0986629280011f44000001c,
    row 0x233a2000000e214c4c1314940 0x214c4c13149400233a2000000e,
    row 0x461d10000007429226098a4a0 0x429226098a4a00461d10000007,
    row 0x8c0e8800100385211324c4250 0x85211324c425008c0e88001003,
    row 0x11807440018010a48899262128 0xa488992621281180744001801,
    row 0x23043a0001c00149044e930094 0x149044e93009423043a0001c00] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W108_54 : ∃ W, IsWeighingMatrix (n := 108) 54 W :=
  of_rows 108 54 (rotating_rows 27 #[
    (0x91240283602556802870e3206a, 0x2208000008090a02b8101100d04, 1),
    (0x212020080491207190354057020, 0x5480d8200020888806822d0050e, 2),
    (0x385005a38c81a80004110020242, 0x8207500440341100922420d8095, 4),
    (0x1c640d5040ea015203609104000, 0x2201a0870a00b48480800489201, 8)]) (by decide) (by decide +kernel)

theorem weight54 (m : ℕ) (hw : 54 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 54 W := by
  apply of_interval 14 54 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W56_54
  · exact W60_54
  · exact W64_54
  · exact W68_54
  · exact W72_54
  · exact W76_54
  · exact W80_54
  · exact W84_54
  · exact W88_54
  · exact W92_54
  · exact W96_54
  · exact W100_54
  · exact W104_54
  · exact W108_54

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_55 : ∃ W, IsWeighingMatrix (n := 56) 55 W :=
  of_rows 56 55 #[
    row 0xfffffffffffffe 0x0,
    row 0xf891acaf891ac8 0x76e535076e535,
    row 0xf521596f521592 0xadea690adea69,
    row 0xee40f2cee40f24 0x11bf0d311bf0d3,
    row 0xc78c65ac78c64a 0x38739a538739a5,
    row 0xab8a8b6ab8a896 0x54757495475749,
    row 0x738716c738712c 0x8c78e938c78e93,
    row 0x3f622d83f62258 0xc09dd27c09dd27,
    row 0x5ed41b25ed40b2 0xa12be4da12be4d,
    row 0x9db83649db8164 0x6247c9b6247c9b,
    row 0x23597e223593e2 0xdca681ddca681d,
    row 0x42b2fd442b27d4 0xbd4d02bbd4d02b,
    row 0x81e5bb881e4bb8 0x7e1a4477e1a447,
    row 0x18cb71e18c971e 0xe7348e1e7348e1,
    row 0x1516eae1512eae 0xeae9151eae9151,
    row 0xe2d9ce0e259ce 0xf1d2631f1d2631,
    row 0xc45b0fcc44b0fc 0x3ba4f033ba4f03,
    row 0xa83657aa81657a 0x57c9a8557c9a85,
    row 0x706ca76702ca76 0x8f935898f93589,
    row 0xb2fc48cb27c48c 0x4d03b734d03b73,
    row 0x65fa90a64fa90a 0x9a056f59a056f5,
    row 0xcb77206c977206 0x3488df93488df9,
    row 0x96e3c6292e3c62 0x691c39d691c39d,
    row 0x2dd5c5425d5c54 0xd22a3abd22a3ab,
    row 0x5b39c384b39c38 0xa4c63c7a4c63c7,
    row 0xb61fb10961fb10 0x49e04ef49e04ef,
    row 0x6caf6a02caf6a0 0x935095f935095f,
    row 0xd94edc0594edc0 0x26b123f26b123f,
    row 0xffffffe 0xffffffe0000001,
    row 0x76e535f891ac8 0xf891ac8076e537,
    row 0xadea69f521592 0xf5215920adea6d,
    row 0x11bf0d3ee40f24 0xee40f2411bf0db,
    row 0x38739a5c78c64a 0xc78c64a38739b5,
    row 0x5475749ab8a896 0xab8a8965475769,
    row 0x8c78e93738712c 0x738712c8c78ed3,
    row 0xc09dd273f62258 0x3f62258c09dda7,
    row 0xa12be4d5ed40b2 0x5ed40b2a12bf4d,
    row 0x6247c9b9db8164 0x9db81646247e9b,
    row 0xdca681d23593e2 0x23593e2dca6c1d,
    row 0xbd4d02b42b27d4 0x42b27d4bd4d82b,
    row 0x7e1a44781e4bb8 0x81e4bb87e1b447,
    row 0xe7348e118c971e 0x18c971ee7368e1,
    row 0xeae91511512eae 0x1512eaeeaed151,
    row 0xf1d26310e259ce 0xe259cef1da631,
    row 0x3ba4f03c44b0fc 0xc44b0fc3bb4f03,
    row 0x57c9a85a81657a 0xa81657a57e9a85,
    row 0x8f93589702ca76 0x702ca768fd3589,
    row 0x4d03b73b27c48c 0xb27c48c4d83b73,
    row 0x9a056f564fa90a 0x64fa90a9b056f5,
    row 0x3488df9c977206 0xc9772063688df9,
    row 0x691c39d92e3c62 0x92e3c626d1c39d,
    row 0xd22a3ab25d5c54 0x25d5c54da2a3ab,
    row 0xa4c63c74b39c38 0x4b39c38b4c63c7,
    row 0x49e04ef961fb10 0x961fb1069e04ef,
    row 0x935095f2caf6a0 0x2caf6a0d35095f,
    row 0x26b123f594edc0 0x594edc0a6b123f] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_55 : ∃ W, IsWeighingMatrix (n := 60) 55 W :=
  of_rows 60 55 (rotating_rows 15 #[
    (0x4d7acfdbcb0594e, 0xa281302414f06b1, 1),
    (0xc818bd66ca7029e, 0x37e70288358f960, 2),
    (0x834f653a0514c09, 0x3ca01ac57acb3f6, 4),
    (0xb29c7940df9d140, 0xd63069f20626bd, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_55 : ∃ W, IsWeighingMatrix (n := 64) 55 W :=
  of_rows 64 55 (rotating_rows 16 #[
    (0x5a64b4f2e883eebc, 0x81114b05036c1143, 1),
    (0x5069132deebc036c, 0xa796c4401143e883, 2),
    (0xe08beebcc4404b05, 0x1b601143132db4f2, 4),
    (0xeebc1b60a7968111, 0x1143e08b50695a64, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_55 : ∃ W, IsWeighingMatrix (n := 68) 55 W :=
  of_rows 68 55 (rotating_rows 17 #[
    (0xe2b54604679276fc5, 0x1d42b009006c0903a, 1),
    (0x1201d5a8edf8a0360, 0xc40c2857120753c93, 2),
    (0xe49e5bf1542b8c024, 0x360240eaad471811, 4),
    (0xb7e281b0310303a85, 0x481d724f04807c56a, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_55 : ∃ W, IsWeighingMatrix (n := 72) 55 W :=
  of_rows 72 55 (rotating_rows 18 #[
    (0x2f423ad13e6ce44a2a, 0x80b1850ec113090440, 1),
    (0x1b850217a128a844c2, 0xe45aec680411039b39, 2),
    (0xce6cc4a2ab1a0050ec, 0x219110440085ebad13, 4),
    (0x128a88644e45ae02c6, 0x4110339b31b850bd08, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_55 : ∃ W, IsWeighingMatrix (n := 76) 55 W :=
  of_rows 76 55 (rotating_rows 19 #[
    (0x8d3d1f5d9006115a27, 0x57202e02221000e24d0, 1),
    (0x880e79620ad13c2001, 0xb75f0809d71268200c2, 2),
    (0x218025689d013ab8088, 0xc002189340f2c447d76, 4),
    (0x2b44f80042dd7c2b901, 0xc49a04300422038469e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_55 : ∃ W, IsWeighingMatrix (n := 80) 55 W :=
  of_rows 80 55 (rotating_rows 20 #[
    (0x1d525f08f99666a00864, 0x422d2076042091400380, 1),
    (0x103705255c0086420914, 0xcf88725a21003809666a, 2),
    (0xab3340086425a2107604, 0x14482003805255cf08f9, 4),
    (0x86414482cf887422d2, 0x380ab334103701d525, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_55 : ∃ W, IsWeighingMatrix (n := 84) 55 W :=
  of_rows 84 55 (rotating_rows 21 #[
    (0x85f634ce63a0ca8234104, 0x7a00c9011456250001002, 1),
    (0x4510158df4068208b1280, 0xb8ce62600bc0200506541, 2),
    (0xc15300d04113005e40451, 0xa4680400ac6fa13398e, 4),
    (0x1a082005236e3398f4019, 0x80160a981144050bec6, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_55 : ∃ W, IsWeighingMatrix (n := 88) 55 W :=
  of_rows 88 55 (rotating_rows 22 #[
    (0x518851e80518ddb0f48084, 0x203a812c0c50242012422, 1),
    (0x181a40508c5d2021140908, 0x4500bcae02004908a376c3, 2),
    (0xe1b763480842b808012c0c, 0x8481412422142315e8051, 4),
    (0xd20210212054500bc080ea, 0x4908b86dd8181a4146214, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_55 : ∃ W, IsWeighingMatrix (n := 92) 55 W :=
  of_rows 92 55 (rotating_rows 23 #[
    (0x52b9c15402098c1be50340c, 0x24441e0088a642241000102, 1),
    (0x4a2200073a9681a06484482, 0xa08054f044480008131837c, 2),
    (0x1f60c740d031e0889002229, 0xa091080004080e752d50082, 4),
    (0xa068194122128201512220f, 0x2043ec18d28880295ce0, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_55 : ∃ W, IsWeighingMatrix (n := 96) 55 W :=
  of_rows 96 55 #[
    row 0xffe000 0xffe000ffeffe000000000ffe,
    row 0xb89000b89b89000000474b89 0x474000474474000000b89474,
    row 0x7130007137130000008e8713 0x8e80008e88e80000007138e8,
    row 0xe25000e25e250000001d2e25 0x1d20001d21d2000000e251d2,
    row 0xc4b000c4bc4b0000003a4c4b 0x3a40003a43a4000000c4b3a4,
    row 0x897000897897000000748897 0x748000748748000000897748,
    row 0x12f00012f12f000000e9012f 0xe90000e90e9000000012fe90,
    row 0x25d00025d25d000000d2225d 0xd22000d22d2200000025dd22,
    row 0x4b90004b94b9000000a464b9 0xa46000a46a460000004b9a46,
    row 0x97100097197100000048e971 0x48e00048e48e00000097148e,
    row 0x2e30002e32e300000091c2e3 0x91c00091c91c0000002e391c,
    row 0x5c50005c55c500000023a5c5 0x23a00023a23a0000005c523a,
    row 0xffe 0xffeffeffe000000ffe000,
    row 0xb89b89b89000000b89474 0x474474474000000474b89,
    row 0x7137137130000007138e8 0x8e88e88e80000008e8713,
    row 0xe25e25e25000000e251d2 0x1d21d21d20000001d2e25,
    row 0xc4bc4bc4b000000c4b3a4 0x3a43a43a40000003a4c4b,
    row 0x897897897000000897748 0x748748748000000748897,
    row 0x12f12f12f00000012fe90 0xe90e90e90000000e9012f,
    row 0x25d25d25d00000025dd22 0xd22d22d22000000d2225d,
    row 0x4b94b94b90000004b9a46 0xa46a46a46000000a464b9,
    row 0x97197197100000097148e 0x48e48e48e00000048e971,
    row 0x2e32e32e30000002e391c 0x91c91c91c00000091c2e3,
    row 0x5c55c55c50000005c523a 0x23a23a23a00000023a5c5,
    row 0xffeffe000000ffe000000000 0xffe000000ffe000000,
    row 0x474474b89000474b89000000 0xb89b89474000b89474000000,
    row 0x8e88e87130008e8713000000 0x7137138e80007138e8000000,
    row 0x1d21d2e250001d2e25000000 0xe25e251d2000e251d2000000,
    row 0x3a43a4c4b0003a4c4b000000 0xc4bc4b3a4000c4b3a4000000,
    row 0x748748897000748897000000 0x897897748000897748000000,
    row 0xe90e9012f000e9012f000000 0x12f12fe9000012fe90000000,
    row 0xd22d2225d000d2225d000000 0x25d25dd2200025dd22000000,
    row 0xa46a464b9000a464b9000000 0x4b94b9a460004b9a46000000,
    row 0x48e48e97100048e971000000 0x97197148e00097148e000000,
    row 0x91c91c2e300091c2e3000000 0x2e32e391c0002e391c000000,
    row 0x23a23a5c500023a5c5000000 0x5c55c523a0005c523a000000,
    row 0xffeffe000000000ffe000000 0xffeffe000000000,
    row 0x474474000b89b89474000000 0xb89b89000474474b89000000,
    row 0x8e88e80007137138e8000000 0x7137130008e88e8713000000,
    row 0x1d21d2000e25e251d2000000 0xe25e250001d21d2e25000000,
    row 0x3a43a4000c4bc4b3a4000000 0xc4bc4b0003a43a4c4b000000,
    row 0x748748000897897748000000 0x897897000748748897000000,
    row 0xe90e9000012f12fe90000000 0x12f12f000e90e9012f000000,
    row 0xd22d2200025d25dd22000000 0x25d25d000d22d2225d000000,
    row 0xa46a460004b94b9a46000000 0x4b94b9000a46a464b9000000,
    row 0x48e48e00097197148e000000 0x97197100048e48e971000000,
    row 0x91c91c0002e32e391c000000 0x2e32e300091c91c2e3000000,
    row 0x23a23a0005c55c523a000000 0x5c55c500023a23a5c5000000,
    row 0xffe000ffe000ffeffe 0xffe000000000000,
    row 0x474b89474000474474 0xb89474b89000b89b89,
    row 0x8e87138e80008e88e8 0x7138e8713000713713,
    row 0x1d2e251d20001d21d2 0xe251d2e25000e25e25,
    row 0x3a4c4b3a40003a43a4 0xc4b3a4c4b000c4bc4b,
    row 0x748897748000748748 0x897748897000897897,
    row 0xe9012fe90000e90e90 0x12fe9012f00012f12f,
    row 0xd2225dd22000d22d22 0x25dd2225d00025d25d,
    row 0xa464b9a46000a46a46 0x4b9a464b90004b94b9,
    row 0x48e97148e00048e48e 0x97148e971000971971,
    row 0x91c2e391c00091c91c 0x2e391c2e30002e32e3,
    row 0x23a5c523a00023a23a 0x5c523a5c50005c55c5,
    row 0xffe000ffeffeffe 0xffe000000000000000,
    row 0xb89474000474474474 0x474b89000b89b89b89,
    row 0x7138e80008e88e88e8 0x8e8713000713713713,
    row 0xe251d20001d21d21d2 0x1d2e25000e25e25e25,
    row 0xc4b3a40003a43a43a4 0x3a4c4b000c4bc4bc4b,
    row 0x897748000748748748 0x748897000897897897,
    row 0x12fe90000e90e90e90 0xe9012f00012f12f12f,
    row 0x25dd22000d22d22d22 0xd2225d00025d25d25d,
    row 0x4b9a46000a46a46a46 0xa464b90004b94b94b9,
    row 0x97148e00048e48e48e 0x48e971000971971971,
    row 0x2e391c00091c91c91c 0x91c2e30002e32e32e3,
    row 0x5c523a00023a23a23a 0x23a5c50005c55c55c5,
    row 0xffe000000000000000ffe000 0xffe000000ffeffe000000,
    row 0x474b89000000b89b89474000 0xb89474000000474474b89000,
    row 0x8e87130000007137138e8000 0x7138e80000008e88e8713000,
    row 0x1d2e25000000e25e251d2000 0xe251d20000001d21d2e25000,
    row 0x3a4c4b000000c4bc4b3a4000 0xc4b3a40000003a43a4c4b000,
    row 0x748897000000897897748000 0x897748000000748748897000,
    row 0xe9012f00000012f12fe90000 0x12fe90000000e90e9012f000,
    row 0xd2225d00000025d25dd22000 0x25dd22000000d22d2225d000,
    row 0xa464b90000004b94b9a46000 0x4b9a46000000a46a464b9000,
    row 0x48e97100000097197148e000 0x97148e00000048e48e971000,
    row 0x91c2e30000002e32e391c000 0x2e391c00000091c91c2e3000,
    row 0x23a5c50000005c55c523a000 0x5c523a00000023a23a5c5000,
    row 0xffe000000000000000ffe 0xffe000000000ffeffe000000,
    row 0xb89474000000b89b89000474 0x474b89000000474474000b89,
    row 0x7138e80000007137130008e8 0x8e87130000008e88e8000713,
    row 0xe251d2000000e25e250001d2 0x1d2e250000001d21d2000e25,
    row 0xc4b3a4000000c4bc4b0003a4 0x3a4c4b0000003a43a4000c4b,
    row 0x897748000000897897000748 0x748897000000748748000897,
    row 0x12fe9000000012f12f000e90 0xe9012f000000e90e9000012f,
    row 0x25dd2200000025d25d000d22 0xd2225d000000d22d2200025d,
    row 0x4b9a460000004b94b9000a46 0xa464b9000000a46a460004b9,
    row 0x97148e00000097197100048e 0x48e97100000048e48e000971,
    row 0x2e391c0000002e32e300091c 0x91c2e300000091c91c0002e3,
    row 0x5c523a0000005c55c500023a 0x23a5c500000023a23a0005c5] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_55 : ∃ W, IsWeighingMatrix (n := 100) 55 W :=
  of_rows 100 55 (rotating_rows 25 #[
    (0x97109f071ac8082080054891d, 0x680a6020411000000422272c0, 1),
    (0x11040df211d0a9123a000021, 0x26b1c00ca02c44e580410400, 2),
    (0x10411522474065016810440, 0x420000089cb02f908e81c6b20, 4),
    (0x2a448ea10000009ac70d014c0, 0x11396000082080441032e213e, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W104_55 : ∃ W, IsWeighingMatrix (n := 104) 55 W :=
  of_rows 104 55 (rotating_rows 26 #[
    (0x142b952000388f2d764500000e, 0xc21040040800209289ba101000, 1),
    (0x200081054ea14400003824a26e, 0x88e00020104218404003cb5d91, 2),
    (0xc4dd69d00000e8041084408002, 0x3b22922101000153a852000388, 4),
    (0x4000038ec8a4888e0003084100, 0x84040031375a7200081050ae54, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W108_55 : ∃ W, IsWeighingMatrix (n := 108) 55 W :=
  of_rows 108 55 (rotating_rows 27 #[
    (0x8018000208348c6cf42663e095, 0x80854400119200901c114a, 1),
    (0x4542003002331f04aa324012, 0x258208002000000e08a518d9e84, 2),
    (0x10bcd8d98f82540400002151000, 0x2401262070452800600400820d2, 4),
    (0xcc7c12a48024c49608200000040, 0x3822942179b180011508400c00, 8)]) (by decide) (by decide +kernel)

theorem weight55 (m : ℕ) (hw : 55 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 55 W := by
  apply of_interval 14 55 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W56_55
  · exact W60_55
  · exact W64_55
  · exact W68_55
  · exact W72_55
  · exact W76_55
  · exact W80_55
  · exact W84_55
  · exact W88_55
  · exact W92_55
  · exact W96_55
  · exact W100_55
  · exact W104_55
  · exact W108_55

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W56_56 : ∃ W, IsWeighingMatrix (n := 56) 56 W :=
  of_rows 56 56 #[
    row 0xffffffffffffff 0x0,
    row 0x237c5a6237c5a6 0xdc83a59dc83a59,
    row 0x42fab4c42fab4c 0xbd054b3bd054b3,
    row 0x81f729a81f729a 0x7e08d657e08d65,
    row 0x18e3d3618e3d36 0xe71c2c9e71c2c9,
    row 0x1555e6c1555e6c 0xeaaa193eaaa193,
    row 0xe39cda0e39cda 0xf1c6325f1c6325,
    row 0xc41f9b4c41f9b4 0x3be064b3be064b,
    row 0xa82f768a82f768 0x57d089757d0897,
    row 0x704eed2704eed2 0x8fb112d8fb112d,
    row 0xf8b4c8cf8b4c8c 0x74b373074b373,
    row 0xf56990af56990a 0xa966f50a966f5,
    row 0xee53606ee53606 0x11ac9f911ac9f9,
    row 0xc7a6c62c7a6c62 0x385939d385939d,
    row 0xabcd854abcd854 0x54327ab54327ab,
    row 0x739b438739b438 0x8c64bc78c64bc7,
    row 0x3f36b103f36b10 0xc0c94efc0c94ef,
    row 0x5eed2a05eed2a0 0xa112d5fa112d5f,
    row 0x9dda5c09dda5c0 0x6225a3f6225a3f,
    row 0x6991be26991be2 0x966e41d966e41d,
    row 0xd3217d4d3217d4 0x2cde82b2cde82b,
    row 0xa6c0fb8a6c0fb8 0x593f047593f047,
    row 0x4d8c71e4d8c71e 0xb2738e1b2738e1,
    row 0x9b0aaae9b0aaae 0x64f555164f5551,
    row 0x36871ce36871ce 0xc978e31c978e31,
    row 0x6d620fc6d620fc 0x929df03929df03,
    row 0xda5417ada5417a 0x25abe8525abe85,
    row 0xb4b8276b4b8276 0x4b47d894b47d89,
    row 0xfffffff 0xfffffff0000000,
    row 0xdc83a59237c5a6 0x237c5a6dc83a59,
    row 0xbd054b342fab4c 0x42fab4cbd054b3,
    row 0x7e08d6581f729a 0x81f729a7e08d65,
    row 0xe71c2c918e3d36 0x18e3d36e71c2c9,
    row 0xeaaa1931555e6c 0x1555e6ceaaa193,
    row 0xf1c63250e39cda 0xe39cdaf1c6325,
    row 0x3be064bc41f9b4 0xc41f9b43be064b,
    row 0x57d0897a82f768 0xa82f76857d0897,
    row 0x8fb112d704eed2 0x704eed28fb112d,
    row 0x74b373f8b4c8c 0xf8b4c8c074b373,
    row 0xa966f5f56990a 0xf56990a0a966f5,
    row 0x11ac9f9ee53606 0xee5360611ac9f9,
    row 0x385939dc7a6c62 0xc7a6c62385939d,
    row 0x54327ababcd854 0xabcd85454327ab,
    row 0x8c64bc7739b438 0x739b4388c64bc7,
    row 0xc0c94ef3f36b10 0x3f36b10c0c94ef,
    row 0xa112d5f5eed2a0 0x5eed2a0a112d5f,
    row 0x6225a3f9dda5c0 0x9dda5c06225a3f,
    row 0x966e41d6991be2 0x6991be2966e41d,
    row 0x2cde82bd3217d4 0xd3217d42cde82b,
    row 0x593f047a6c0fb8 0xa6c0fb8593f047,
    row 0xb2738e14d8c71e 0x4d8c71eb2738e1,
    row 0x64f55519b0aaae 0x9b0aaae64f5551,
    row 0xc978e3136871ce 0x36871cec978e31,
    row 0x929df036d620fc 0x6d620fc929df03,
    row 0x25abe85da5417a 0xda5417a25abe85,
    row 0x4b47d89b4b8276 0xb4b82764b47d89] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W60_56 : ∃ W, IsWeighingMatrix (n := 60) 56 W :=
  of_rows 60 56 (rotating_rows 15 #[
    (0xced7cf0ad06caee, 0x112830e42f93111, 1),
    (0x4e19d6e657705f2, 0xa1e62911888da0d, 2),
    (0xd82d2bb85220c39, 0x27d0c447adcf3c2, 4),
    (0x95dc4fa28798894, 0x6223b059386676b, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W64_56 : ∃ W, IsWeighingMatrix (n := 64) 56 W :=
  of_rows 64 56 #[
    row 0xfefefefefefefefe 0x0,
    row 0x2c2c2c2c2c2c2c2c 0xd1d1d1d1d1d1d1d1,
    row 0x5858585858585858 0xa3a3a3a3a3a3a3a3,
    row 0xb0b0b0b0b0b0b0b0 0x4747474747474747,
    row 0x6262626262626262 0x8d8d8d8d8d8d8d8d,
    row 0xc4c4c4c4c4c4c4c4 0x1b1b1b1b1b1b1b1b,
    row 0x8a8a8a8a8a8a8a8a 0x3535353535353535,
    row 0x1616161616161616 0x6969696969696969,
    row 0xfe00fe00fe00fe 0xfe00fe00fe00fe00,
    row 0xd12cd12cd12cd12c 0x2cd12cd12cd12cd1,
    row 0xa358a358a358a358 0x58a358a358a358a3,
    row 0x47b047b047b047b0 0xb047b047b047b047,
    row 0x8d628d628d628d62 0x628d628d628d628d,
    row 0x1bc41bc41bc41bc4 0xc41bc41bc41bc41b,
    row 0x358a358a358a358a 0x8a358a358a358a35,
    row 0x6916691669166916 0x1669166916691669,
    row 0xfefe0000fefe 0xfefe0000fefe0000,
    row 0xd1d12c2cd1d12c2c 0x2c2cd1d12c2cd1d1,
    row 0xa3a35858a3a35858 0x5858a3a35858a3a3,
    row 0x4747b0b04747b0b0 0xb0b04747b0b04747,
    row 0x8d8d62628d8d6262 0x62628d8d62628d8d,
    row 0x1b1bc4c41b1bc4c4 0xc4c41b1bc4c41b1b,
    row 0x35358a8a35358a8a 0x8a8a35358a8a3535,
    row 0x6969161669691616 0x1616696916166969,
    row 0xfe0000fefe0000fe 0xfefe0000fefe00,
    row 0x2cd1d12c2cd1d12c 0xd12c2cd1d12c2cd1,
    row 0x58a3a35858a3a358 0xa35858a3a35858a3,
    row 0xb04747b0b04747b0 0x47b0b04747b0b047,
    row 0x628d8d62628d8d62 0x8d62628d8d62628d,
    row 0xc41b1bc4c41b1bc4 0x1bc4c41b1bc4c41b,
    row 0x8a35358a8a35358a 0x358a8a35358a8a35,
    row 0x1669691616696916 0x6916166969161669,
    row 0xfefefefe 0xfefefefe00000000,
    row 0xd1d1d1d12c2c2c2c 0x2c2c2c2cd1d1d1d1,
    row 0xa3a3a3a358585858 0x58585858a3a3a3a3,
    row 0x47474747b0b0b0b0 0xb0b0b0b047474747,
    row 0x8d8d8d8d62626262 0x626262628d8d8d8d,
    row 0x1b1b1b1bc4c4c4c4 0xc4c4c4c41b1b1b1b,
    row 0x353535358a8a8a8a 0x8a8a8a8a35353535,
    row 0x6969696916161616 0x1616161669696969,
    row 0xfe00fe0000fe00fe 0xfe00fefe00fe00,
    row 0x2cd12cd1d12cd12c 0xd12cd12c2cd12cd1,
    row 0x58a358a3a358a358 0xa358a35858a358a3,
    row 0xb047b04747b047b0 0x47b047b0b047b047,
    row 0x628d628d8d628d62 0x8d628d62628d628d,
    row 0xc41bc41b1bc41bc4 0x1bc41bc4c41bc41b,
    row 0x8a358a35358a358a 0x358a358a8a358a35,
    row 0x1669166969166916 0x6916691616691669,
    row 0xfefe00000000fefe 0xfefefefe0000,
    row 0x2c2cd1d1d1d12c2c 0xd1d12c2c2c2cd1d1,
    row 0x5858a3a3a3a35858 0xa3a358585858a3a3,
    row 0xb0b047474747b0b0 0x4747b0b0b0b04747,
    row 0x62628d8d8d8d6262 0x8d8d626262628d8d,
    row 0xc4c41b1b1b1bc4c4 0x1b1bc4c4c4c41b1b,
    row 0x8a8a353535358a8a 0x35358a8a8a8a3535,
    row 0x1616696969691616 0x6969161616166969,
    row 0xfefe00fe0000fe 0xfe0000fe00fefe00,
    row 0xd12c2cd12cd1d12c 0x2cd1d12cd12c2cd1,
    row 0xa35858a358a3a358 0x58a3a358a35858a3,
    row 0x47b0b047b04747b0 0xb04747b047b0b047,
    row 0x8d62628d628d8d62 0x628d8d628d62628d,
    row 0x1bc4c41bc41b1bc4 0xc41b1bc41bc4c41b,
    row 0x358a8a358a35358a 0x8a35358a358a8a35,
    row 0x6916166916696916 0x1669691669161669] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W68_56 : ∃ W, IsWeighingMatrix (n := 68) 56 W :=
  of_rows 68 56 (rotating_rows 17 #[
    (0xd8911c94a1dd46adf, 0x40ec3631e0099420, 1),
    (0x98d851234d5bef004, 0x25272e04328410eea, 2),
    (0xabb81ab7d70210d8c, 0x1007e5082891a7252, 4),
    (0x356f8803c949c081d, 0xca1055dc26361b122, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W72_56 : ∃ W, IsWeighingMatrix (n := 72) 56 W :=
  of_rows 72 56 #[
    row 0xac866fd81ac866fd81 0x531810212531810212,
    row 0xd64317f03d64317f03 0x298c28024298c28024,
    row 0x6b21abe076b21abe07 0x948614048948614048,
    row 0x3590f5e0e3590f5e0e 0xca030a090ca030a090,
    row 0x9ac87ae1c9ac87ae1c 0x650185120650185120,
    row 0xcd643d638cd643d638 0x3280c28413280c2841,
    row 0x66b23ea7066b23ea70 0x994041482994041482,
    row 0xb3193f4e0b3193f4e0 0x4ce000b044ce000b04,
    row 0x598c9fbc0598c9fbc0 0xa63020409a63020409,
    row 0x366b02810366b0281 0x4c194257e4c194257e,
    row 0x1b36074001b360740 0x264c848bf264c848bf,
    row 0x80d980ea080d980ea0 0x13264915f13264915f,
    row 0xc02cc1c50c02cc1c50 0x9d3121af09d3121af,
    row 0x605643828605643828 0x84a9a41d784a9a41d7,
    row 0x306b07014306b07014 0xc214c83ebc214c83eb,
    row 0x18358e00a18358e00a 0x614a505f5614a505f5,
    row 0xc1adc0050c1adc005 0x30e5209fa30e5209fa,
    row 0x64d78102064d78102 0x9832812fd9832812fd,
    row 0xbf604ca60bf604ca60 0x4084b34194084b3419,
    row 0x5fc0e64305fc0e6430 0xa00919b0ca00919b0c,
    row 0xaf81d3218af81d3218 0x50122cc8650122cc86,
    row 0xd783a980cd783a980c 0x282416643282416643,
    row 0xeb8714c06eb8714c06 0x14482b32114482b321,
    row 0xf58e0a603f58e0a603 0xa10759900a1075990,
    row 0xfa9c25301fa9c25301 0x5209acc805209acc8,
    row 0xfd3832980fd3832980 0x2c10d66402c10d664,
    row 0x7ef0194c07ef0194c0 0x810266a32810266a32,
    row 0xc0a0530a6c0a0530a6 0x95f80d59095f80d59,
    row 0x81d00985381d009853 0x122fc07ac122fc07ac,
    row 0x3a804d2903a804d29 0x2457e02d62457e02d6,
    row 0x71402794071402794 0x486bf006b486bf006b,
    row 0xe0a212ca0e0a212ca 0x9075d81359075d8135,
    row 0x1c05308651c0530865 0x20facc19a20facc19a,
    row 0x380298532380298532 0x417d460cd417d460cd,
    row 0x70014c29970014c299 0x827e83166827e83166,
    row 0xe040a614ce040a614c 0x4bf418b304bf418b3,
    row 0x531810212ac866fd81 0xac866fd81531810212,
    row 0x298c28024d64317f03 0xd64317f03298c28024,
    row 0x9486140486b21abe07 0x6b21abe07948614048,
    row 0xca030a0903590f5e0e 0x3590f5e0eca030a090,
    row 0x6501851209ac87ae1c 0x9ac87ae1c650185120,
    row 0x3280c2841cd643d638 0xcd643d6383280c2841,
    row 0x99404148266b23ea70 0x66b23ea70994041482,
    row 0x4ce000b04b3193f4e0 0xb3193f4e04ce000b04,
    row 0xa63020409598c9fbc0 0x598c9fbc0a63020409,
    row 0x4c194257e0366b0281 0x366b02814c194257e,
    row 0x264c848bf01b360740 0x1b360740264c848bf,
    row 0x13264915f80d980ea0 0x80d980ea013264915f,
    row 0x9d3121afc02cc1c50 0xc02cc1c5009d3121af,
    row 0x84a9a41d7605643828 0x60564382884a9a41d7,
    row 0xc214c83eb306b07014 0x306b07014c214c83eb,
    row 0x614a505f518358e00a 0x18358e00a614a505f5,
    row 0x30e5209fa0c1adc005 0xc1adc00530e5209fa,
    row 0x9832812fd064d78102 0x64d781029832812fd,
    row 0x4084b3419bf604ca60 0xbf604ca604084b3419,
    row 0xa00919b0c5fc0e6430 0x5fc0e6430a00919b0c,
    row 0x50122cc86af81d3218 0xaf81d321850122cc86,
    row 0x282416643d783a980c 0xd783a980c282416643,
    row 0x14482b321eb8714c06 0xeb8714c0614482b321,
    row 0xa1075990f58e0a603 0xf58e0a6030a1075990,
    row 0x5209acc8fa9c25301 0xfa9c2530105209acc8,
    row 0x2c10d664fd3832980 0xfd383298002c10d664,
    row 0x810266a327ef0194c0 0x7ef0194c0810266a32,
    row 0x95f80d59c0a0530a6 0xc0a0530a6095f80d59,
    row 0x122fc07ac81d009853 0x81d009853122fc07ac,
    row 0x2457e02d603a804d29 0x3a804d292457e02d6,
    row 0x486bf006b071402794 0x71402794486bf006b,
    row 0x9075d81350e0a212ca 0xe0a212ca9075d8135,
    row 0x20facc19a1c0530865 0x1c053086520facc19a,
    row 0x417d460cd380298532 0x380298532417d460cd,
    row 0x827e8316670014c299 0x70014c299827e83166,
    row 0x4bf418b3e040a614c 0xe040a614c04bf418b3] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W76_56 : ∃ W, IsWeighingMatrix (n := 76) 56 W :=
  of_rows 76 56 (rotating_rows 19 #[
    (0xa8f9f5b67025dc60100, 0x570402498f422114008, 1),
    (0x63249f3e2b008068442, 0x9cdb4041d4a00404bb8, 2),
    (0xee9180400083a89263, 0xa110a50023e7c556d9c, 4),
    (0xc020142216736d2b820, 0x280101dd218c92547cf, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W80_56 : ∃ W, IsWeighingMatrix (n := 80) 56 W :=
  of_rows 80 56 #[
    row 0x80b0080b0080b0080b0 0xe7243e7243e7243e7243,
    row 0x80241802418024180241 0x73926739267392673926,
    row 0x40122401224012240122 0x39e8c39e8c39e8c39e8c,
    row 0x20284202842028420284 0x9cd589cd589cd589cd58,
    row 0x10148101481014810148 0xce4b1ce4b1ce4b1ce4b1,
    row 0x9a2129a2129a2129a212 0x4c6504c6504c6504c65,
    row 0xc9029c9029c9029c9029 0x64d2064d2064d2064d2,
    row 0xe0854e0854e0854e0854 0x7189071890718907189,
    row 0x7048a7048a7048a7048a 0x3b1403b1403b1403b14,
    row 0x3c1053c1053c1053c105 0x1e2a01e2a01e2a01e2a,
    row 0x5427c5427c5427c5427c 0xa0d00a0d00a0d00a0d00,
    row 0x2872e2872e2872e2872e 0x51880518805188051880,
    row 0x90b8790b8790b8790b87 0x2b0402b0402b0402b040,
    row 0x491d3491d3491d3491d3 0x96020960209602096020,
    row 0xa20f9a20f9a20f9a20f9 0x4c6004c6004c6004c600,
    row 0x8501c8501c8501c8501c 0x1aa611aa611aa611aa61,
    row 0xa80e0a80e0a80e0a80e 0x31730317303173031730,
    row 0x11407114071140711407 0x64b8864b8864b8864b88,
    row 0x24813248132481324813 0xc25c4c25c4c25c4c25c4,
    row 0x42419424194241942419 0x8d0e28d0e28d0e28d0e2,
    row 0xe7243080b0e7243080b0 0x80b0e7243080b0e7243,
    row 0x73926802417392680241 0x80241739268024173926,
    row 0x39e8c4012239e8c40122 0x4012239e8c4012239e8c,
    row 0x9cd58202849cd5820284 0x202849cd58202849cd58,
    row 0xce4b110148ce4b110148 0x10148ce4b110148ce4b1,
    row 0x4c659a21204c659a212 0x9a21204c659a21204c65,
    row 0x64d2c9029064d2c9029 0xc9029064d2c9029064d2,
    row 0x7189e085407189e0854 0xe085407189e085407189,
    row 0x3b147048a03b147048a 0x7048a03b147048a03b14,
    row 0x1e2a3c10501e2a3c105 0x3c10501e2a3c10501e2a,
    row 0xa0d005427ca0d005427c 0x5427ca0d005427ca0d00,
    row 0x518802872e518802872e 0x2872e518802872e51880,
    row 0x2b04090b872b04090b87 0x90b872b04090b872b040,
    row 0x96020491d396020491d3 0x491d396020491d396020,
    row 0x4c600a20f94c600a20f9 0xa20f94c600a20f94c600,
    row 0x1aa618501c1aa618501c 0x8501c1aa618501c1aa61,
    row 0x317300a80e317300a80e 0xa80e317300a80e31730,
    row 0x64b881140764b8811407 0x1140764b881140764b88,
    row 0xc25c424813c25c424813 0x24813c25c424813c25c4,
    row 0x8d0e2424198d0e242419 0x424198d0e2424198d0e2,
    row 0xe7243e7243080b0080b0 0x80b0080b0e7243e7243,
    row 0x73926739268024180241 0x80241802417392673926,
    row 0x39e8c39e8c4012240122 0x401224012239e8c39e8c,
    row 0x9cd589cd582028420284 0x20284202849cd589cd58,
    row 0xce4b1ce4b11014810148 0x1014810148ce4b1ce4b1,
    row 0x4c6504c659a2129a212 0x9a2129a21204c6504c65,
    row 0x64d2064d2c9029c9029 0xc9029c9029064d2064d2,
    row 0x718907189e0854e0854 0xe0854e08540718907189,
    row 0x3b1403b147048a7048a 0x7048a7048a03b1403b14,
    row 0x1e2a01e2a3c1053c105 0x3c1053c10501e2a01e2a,
    row 0xa0d00a0d005427c5427c 0x5427c5427ca0d00a0d00,
    row 0x51880518802872e2872e 0x2872e2872e5188051880,
    row 0x2b0402b04090b8790b87 0x90b8790b872b0402b040,
    row 0x9602096020491d3491d3 0x491d3491d39602096020,
    row 0x4c6004c600a20f9a20f9 0xa20f9a20f94c6004c600,
    row 0x1aa611aa618501c8501c 0x8501c8501c1aa611aa61,
    row 0x31730317300a80e0a80e 0xa80e0a80e3173031730,
    row 0x64b8864b881140711407 0x114071140764b8864b88,
    row 0xc25c4c25c42481324813 0x2481324813c25c4c25c4,
    row 0x8d0e28d0e24241942419 0x42419424198d0e28d0e2,
    row 0x80b0e7243e7243080b0 0xe7243080b0080b0e7243,
    row 0x80241739267392680241 0x73926802418024173926,
    row 0x4012239e8c39e8c40122 0x39e8c401224012239e8c,
    row 0x202849cd589cd5820284 0x9cd5820284202849cd58,
    row 0x10148ce4b1ce4b110148 0xce4b11014810148ce4b1,
    row 0x9a21204c6504c659a212 0x4c659a2129a21204c65,
    row 0xc9029064d2064d2c9029 0x64d2c9029c9029064d2,
    row 0xe08540718907189e0854 0x7189e0854e085407189,
    row 0x7048a03b1403b147048a 0x3b147048a7048a03b14,
    row 0x3c10501e2a01e2a3c105 0x1e2a3c1053c10501e2a,
    row 0x5427ca0d00a0d005427c 0xa0d005427c5427ca0d00,
    row 0x2872e51880518802872e 0x518802872e2872e51880,
    row 0x90b872b0402b04090b87 0x2b04090b8790b872b040,
    row 0x491d39602096020491d3 0x96020491d3491d396020,
    row 0xa20f94c6004c600a20f9 0x4c600a20f9a20f94c600,
    row 0x8501c1aa611aa618501c 0x1aa618501c8501c1aa61,
    row 0xa80e31730317300a80e 0x317300a80e0a80e31730,
    row 0x1140764b8864b8811407 0x64b88114071140764b88,
    row 0x24813c25c4c25c424813 0xc25c42481324813c25c4,
    row 0x424198d0e28d0e242419 0x8d0e242419424198d0e2] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W84_56 : ∃ W, IsWeighingMatrix (n := 84) 56 W :=
  of_rows 84 56 (rotating_rows 21 #[
    (0x5c220040c131387d5b6f2, 0xcc28022084782a090d, 1),
    (0x8802808876b6de4423c1, 0x106040660014121b89c3e, 2),
    (0xbe1c8d6dbc833000a0088, 0x41e212824340443a10304, 4),
    (0xadb7920f1084181000198, 0x50486df0e442200ab8440, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W88_56 : ∃ W, IsWeighingMatrix (n := 88) 56 W :=
  of_rows 88 56 #[
    row 0x382230eed25382230eed25 0x8014031101880140311018,
    row 0x9c011a7724b9c011a7724b 0x400a0188830400a0188830,
    row 0x4e008d3bc964e008d3bc96 0x200502c4060200502c4060,
    row 0x2710469d92d2710469d92d 0x100281620c0100281620c0,
    row 0x1398234ea5a1398234ea5a 0x80140b1180080140b1180,
    row 0x9cc13a74b409cc13a74b4 0x400a058b000400a058b00,
    row 0x4e609d396904e609d3969 0x200522c6000200522c600,
    row 0x826306e9ad2826306e9ad2 0x100291640101002916401,
    row 0xc1318374da4c1318374da4 0x80148b0030080148b003,
    row 0xe088c3ba349e088c3ba349 0x50084580600500845806,
    row 0x704461dd692704461dd692 0x28062280c0028062280c,
    row 0x80483a92e2280483a92e22 0x1890000c1dd1890000c1dd,
    row 0x40241d25b1140241d25b11 0xc4800184ee0c4800184ee,
    row 0xa0120e4b588a0120e4b588 0x624003027706240030277,
    row 0x50190496ac450190496ac4 0x8302006053b8302006053b,
    row 0x281c812d162281c812d162 0x418100c069d418100c069d,
    row 0x140e425a0b1140e425a0b1 0x20c0818074e20c0818074e,
    row 0xa0720b4c580a0720b4c58 0x106043003a7106043003a7,
    row 0x503916922c0503916922c 0x88202200dd388202200dd3,
    row 0x281cad21160281cad2116 0xc4001001ee9c4001001ee9,
    row 0x140e5a488b0140e5a488b 0x6200080377462000803774,
    row 0xb0734944500b07349445 0x310004063ba310004063ba,
    row 0x5dd496005005dd49600500 0xa220610708ca220610708c,
    row 0x2ee92d002802ee92d00280 0xd100c083846d100c083846,
    row 0x9772588014097725880140 0x6881824182368818241823,
    row 0xcba4b4400a0cba4b4400a0 0x34430320c1134430320c11,
    row 0xe5c96820050e5c96820050 0x1a2603906081a260390608,
    row 0x72f2d01002872f2d010028 0x8d0c01c83048d0c01c8304,
    row 0xb965a408014b965a408014 0x469800e4182469800e4182,
    row 0xdcab480400adcab480400a 0x235004720c1235004720c1,
    row 0xee569002005ee569002005 0x11a00c3946011a00c39460,
    row 0x772d2401402772d2401402 0x88c0181ca3088c0181ca30,
    row 0xbb9a4800a01bb9a4800a01 0x4460320e1184460320e118,
    row 0xa4b44462400a4b44462400 0x30bba011c1030bba011c1,
    row 0x497a2031200497a2031200 0x605dd00ce00605dd00ce0,
    row 0x92cd101890092cd1018900 0xc12ee802700c12ee80270,
    row 0x25a68a0c08025a68a0c080 0x1819754013818197540138,
    row 0x4b4345060404b434506040 0x301cb8a009c301cb8a009c,
    row 0x9691a0830209691a083020 0x600e5c5004e600e5c5004e,
    row 0x2d28d0418102d28d041810 0xc0172c28027c0172c28027,
    row 0x5a446a208085a446a20808 0x803b9414413803b9414413,
    row 0xb4823710004b4823710004 0x7dc80a609007dc80a609,
    row 0x6931198800269311988002 0xcee40570400cee405704,
    row 0xd2488cc4001d2488cc4001 0x1977002b8201977002b82,
    row 0x80140311018382230eed25 0x382230eed2580140311018,
    row 0x400a01888309c011a7724b 0x9c011a7724b400a0188830,
    row 0x200502c40604e008d3bc96 0x4e008d3bc96200502c4060,
    row 0x100281620c02710469d92d 0x2710469d92d100281620c0,
    row 0x80140b11801398234ea5a 0x1398234ea5a080140b1180,
    row 0x400a058b0009cc13a74b4 0x9cc13a74b40400a058b00,
    row 0x200522c60004e609d3969 0x4e609d39690200522c600,
    row 0x1002916401826306e9ad2 0x826306e9ad201002916401,
    row 0x80148b003c1318374da4 0xc1318374da40080148b003,
    row 0x500845806e088c3ba349 0xe088c3ba34900500845806,
    row 0x28062280c704461dd692 0x704461dd6920028062280c,
    row 0x1890000c1dd80483a92e22 0x80483a92e221890000c1dd,
    row 0xc4800184ee40241d25b11 0x40241d25b110c4800184ee,
    row 0x6240030277a0120e4b588 0xa0120e4b58806240030277,
    row 0x8302006053b50190496ac4 0x50190496ac48302006053b,
    row 0x418100c069d281c812d162 0x281c812d162418100c069d,
    row 0x20c0818074e140e425a0b1 0x140e425a0b120c0818074e,
    row 0x106043003a70a0720b4c58 0xa0720b4c58106043003a7,
    row 0x88202200dd30503916922c 0x503916922c88202200dd3,
    row 0xc4001001ee90281cad2116 0x281cad2116c4001001ee9,
    row 0x620008037740140e5a488b 0x140e5a488b62000803774,
    row 0x310004063ba00b07349445 0xb07349445310004063ba,
    row 0xa220610708c5dd49600500 0x5dd49600500a220610708c,
    row 0xd100c0838462ee92d00280 0x2ee92d00280d100c083846,
    row 0x6881824182397725880140 0x9772588014068818241823,
    row 0x34430320c11cba4b4400a0 0xcba4b4400a034430320c11,
    row 0x1a260390608e5c96820050 0xe5c968200501a260390608,
    row 0x8d0c01c830472f2d010028 0x72f2d0100288d0c01c8304,
    row 0x469800e4182b965a408014 0xb965a408014469800e4182,
    row 0x235004720c1dcab480400a 0xdcab480400a235004720c1,
    row 0x11a00c39460ee569002005 0xee56900200511a00c39460,
    row 0x88c0181ca30772d2401402 0x772d240140288c0181ca30,
    row 0x4460320e118bb9a4800a01 0xbb9a4800a014460320e118,
    row 0x30bba011c1a4b44462400 0xa4b44462400030bba011c1,
    row 0x605dd00ce0497a2031200 0x497a20312000605dd00ce0,
    row 0xc12ee8027092cd1018900 0x92cd10189000c12ee80270,
    row 0x1819754013825a68a0c080 0x25a68a0c08018197540138,
    row 0x301cb8a009c4b434506040 0x4b434506040301cb8a009c,
    row 0x600e5c5004e9691a083020 0x9691a083020600e5c5004e,
    row 0xc0172c280272d28d041810 0x2d28d041810c0172c28027,
    row 0x803b94144135a446a20808 0x5a446a20808803b9414413,
    row 0x7dc80a609b4823710004 0xb4823710004007dc80a609,
    row 0xcee40570469311988002 0x6931198800200cee405704,
    row 0x1977002b82d2488cc4001 0xd2488cc400101977002b82] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W92_56 : ∃ W, IsWeighingMatrix (n := 92) 56 W :=
  of_rows 92 56 (rotating_rows 23 #[
    (0xf1152e2a0600e3d2d844005, 0xcead04000030c092110240, 1),
    (0x5e9511c22002e18124, 0xc0a816ae60881201c7a5b, 2),
    (0x6d2f1c1100142d5cc100000, 0x9240c2440903d2a238a8180, 4),
    (0x8800b2481840302a067568, 0x220480da5e3800001788a97, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W96_56 : ∃ W, IsWeighingMatrix (n := 96) 56 W :=
  of_rows 96 56 #[
    row 0x4004004004004004004004 0x9a39a39a39a39a39a39a39a3,
    row 0x1001001001001001001001 0x4d64d64d64d64d64d64d64d6,
    row 0x2002002002002002002002 0x34d34d34d34d34d34d34d34d,
    row 0xa24a24a24a24a24a24a24a24 0x118118118118118118118118,
    row 0xc0ac0ac0ac0ac0ac0ac0ac0a 0xb00b00b00b00b00b00b00b0,
    row 0x611611611611611611611611 0x68068068068068068068068,
    row 0x126126126126126126126126 0x8c08c08c08c08c08c08c08c0,
    row 0x53053053053053053053053 0x580580580580580580580580,
    row 0x8d08d08d08d08d08d08d08d 0x340340340340340340340340,
    row 0x904904904904904904904904 0x628628628628628628628628,
    row 0x282282282282282282282282 0xc30c30c30c30c30c30c30c30,
    row 0x441441441441441441441441 0xa18a18a18a18a18a18a18a18,
    row 0x9a30049a30049a30049a3004 0x49a30049a30049a30049a3,
    row 0x4d60014d60014d60014d6001 0x14d60014d60014d60014d6,
    row 0x34d00234d00234d00234d002 0x234d00234d00234d00234d,
    row 0x118a24118a24118a24118a24 0xa24118a24118a24118a24118,
    row 0xb0c0a0b0c0a0b0c0a0b0c0a 0xc0a0b0c0a0b0c0a0b0c0a0b0,
    row 0x68611068611068611068611 0x611068611068611068611068,
    row 0x8c01268c01268c01268c0126 0x1268c01268c01268c01268c0,
    row 0x580053580053580053580053 0x53580053580053580053580,
    row 0x34008d34008d34008d34008d 0x8d34008d34008d34008d340,
    row 0x628904628904628904628904 0x904628904628904628904628,
    row 0xc30282c30282c30282c30282 0x282c30282c30282c30282c30,
    row 0xa18441a18441a18441a18441 0x441a18441a18441a18441a18,
    row 0x9a39a30040049a39a3004004 0x40049a39a30040049a39a3,
    row 0x4d64d60010014d64d6001001 0x10014d64d60010014d64d6,
    row 0x34d34d00200234d34d002002 0x200234d34d00200234d34d,
    row 0x118118a24a24118118a24a24 0xa24a24118118a24a24118118,
    row 0xb00b0c0ac0a0b00b0c0ac0a 0xc0ac0a0b00b0c0ac0a0b00b0,
    row 0x68068611611068068611611 0x611611068068611611068068,
    row 0x8c08c01261268c08c0126126 0x1261268c08c01261268c08c0,
    row 0x580580053053580580053053 0x53053580580053053580580,
    row 0x34034008d08d34034008d08d 0x8d08d34034008d08d340340,
    row 0x628628904904628628904904 0x904904628628904904628628,
    row 0xc30c30282282c30c30282282 0x282282c30c30282282c30c30,
    row 0xa18a18441441a18a18441441 0x441441a18a18441441a18a18,
    row 0x49a39a30040049a39a3004 0x9a30040049a39a30040049a3,
    row 0x14d64d60010014d64d6001 0x4d60010014d64d60010014d6,
    row 0x234d34d00200234d34d002 0x34d00200234d34d00200234d,
    row 0xa24118118a24a24118118a24 0x118a24a24118118a24a24118,
    row 0xc0a0b00b0c0ac0a0b00b0c0a 0xb0c0ac0a0b00b0c0ac0a0b0,
    row 0x611068068611611068068611 0x68611611068068611611068,
    row 0x1268c08c01261268c08c0126 0x8c01261268c08c01261268c0,
    row 0x53580580053053580580053 0x580053053580580053053580,
    row 0x8d34034008d08d34034008d 0x34008d08d34034008d08d340,
    row 0x904628628904904628628904 0x628904904628628904904628,
    row 0x282c30c30282282c30c30282 0xc30282282c30c30282282c30,
    row 0x441a18a18441441a18a18441 0xa18441441a18a18441441a18,
    row 0x9a39a39a39a3004004004004 0x40040040049a39a39a39a3,
    row 0x4d64d64d64d6001001001001 0x10010010014d64d64d64d6,
    row 0x34d34d34d34d002002002002 0x200200200234d34d34d34d,
    row 0x118118118118a24a24a24a24 0xa24a24a24a24118118118118,
    row 0xb00b00b00b0c0ac0ac0ac0a 0xc0ac0ac0ac0a0b00b00b00b0,
    row 0x68068068068611611611611 0x611611611611068068068068,
    row 0x8c08c08c08c0126126126126 0x1261261261268c08c08c08c0,
    row 0x580580580580053053053053 0x53053053053580580580580,
    row 0x34034034034008d08d08d08d 0x8d08d08d08d340340340340,
    row 0x628628628628904904904904 0x904904904904628628628628,
    row 0xc30c30c30c30282282282282 0x282282282282c30c30c30c30,
    row 0xa18a18a18a18441441441441 0x441441441441a18a18a18a18,
    row 0x49a30049a39a30049a3004 0x9a30049a30040049a30049a3,
    row 0x14d60014d64d60014d6001 0x4d60014d60010014d60014d6,
    row 0x234d00234d34d00234d002 0x34d00234d00200234d00234d,
    row 0xa24118a24118118a24118a24 0x118a24118a24a24118a24118,
    row 0xc0a0b0c0a0b00b0c0a0b0c0a 0xb0c0a0b0c0ac0a0b0c0a0b0,
    row 0x611068611068068611068611 0x68611068611611068611068,
    row 0x1268c01268c08c01268c0126 0x8c01268c01261268c01268c0,
    row 0x53580053580580053580053 0x580053580053053580053580,
    row 0x8d34008d34034008d34008d 0x34008d34008d08d34008d340,
    row 0x904628904628628904628904 0x628904628904904628904628,
    row 0x282c30282c30c30282c30282 0xc30282c30282282c30282c30,
    row 0x441a18441a18a18441a18441 0xa18441a18441441a18441a18,
    row 0x40049a39a39a39a3004004 0x9a39a30040040040049a39a3,
    row 0x10014d64d64d64d6001001 0x4d64d60010010010014d64d6,
    row 0x200234d34d34d34d002002 0x34d34d00200200200234d34d,
    row 0xa24a24118118118118a24a24 0x118118a24a24a24a24118118,
    row 0xc0ac0a0b00b00b00b0c0ac0a 0xb00b0c0ac0ac0ac0a0b00b0,
    row 0x611611068068068068611611 0x68068611611611611068068,
    row 0x1261268c08c08c08c0126126 0x8c08c01261261261268c08c0,
    row 0x53053580580580580053053 0x580580053053053053580580,
    row 0x8d08d34034034034008d08d 0x34034008d08d08d08d340340,
    row 0x904904628628628628904904 0x628628904904904904628628,
    row 0x282282c30c30c30c30282282 0xc30c30282282282282c30c30,
    row 0x441441a18a18a18a18441441 0xa18a18441441441441a18a18,
    row 0x9a30040049a30049a39a3004 0x49a39a30049a30040049a3,
    row 0x4d60010014d60014d64d6001 0x14d64d60014d60010014d6,
    row 0x34d00200234d00234d34d002 0x234d34d00234d00200234d,
    row 0x118a24a24118a24118118a24 0xa24118118a24118a24a24118,
    row 0xb0c0ac0a0b0c0a0b00b0c0a 0xc0a0b00b0c0a0b0c0ac0a0b0,
    row 0x68611611068611068068611 0x611068068611068611611068,
    row 0x8c01261268c01268c08c0126 0x1268c08c01268c01261268c0,
    row 0x580053053580053580580053 0x53580580053580053053580,
    row 0x34008d08d34008d34034008d 0x8d34034008d34008d08d340,
    row 0x628904904628904628628904 0x904628628904628904904628,
    row 0xc30282282c30282c30c30282 0x282c30c30282c30282282c30,
    row 0xa18441441a18441a18a18441 0x441a18a18441a18441441a18] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W100_56 : ∃ W, IsWeighingMatrix (n := 100) 56 W :=
  of_rows 100 56 (rotating_rows 25 #[
    (0xfa2c6504542d801200011e4e2, 0x1829a4029400004081260219, 1),
    (0x80528054c68bc23c9c4002040, 0x3685440b283024c0432009000, 2),
    (0x480047938859418100a500, 0x102004980866a6345e1150b6, 4),
    (0x8f2710081000da1510030534, 0x93010c8002402014a01f458ca, 8)]) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W104_56 : ∃ W, IsWeighingMatrix (n := 104) 56 W :=
  of_rows 104 56 #[
    row 0x132c43ab20290132c43ab2029 0x104420804ca00104420804ca00,
    row 0x99623d580520099623d58052 0x8221040274000822104027400,
    row 0x8048b11eac0a48048b11eac0a4 0x4150820128010415082012801,
    row 0xc020588f56148c020588f56148 0x20a843009002020a843009002,
    row 0x60102c67aa29060102c67aa290 0x81014218040058101421804005,
    row 0x300c1633d4520300c1633d4520 0x4080a10c0200a4080a10c0200a,
    row 0x98020b19eaa4098020b19eaa40 0x204050a600014204050a600014,
    row 0x4c0105acf54804c0105acf5480 0x10202853000281020285300028,
    row 0x260082d67a901260082d67a901 0x8141409800500814140980050,
    row 0x1304416b3d2021304416b3d202 0x40a0a04c00a0040a0a04c00a0,
    row 0x98620959e405098620959e405 0x82010502601408201050260140,
    row 0x4c3106ace80a04c3106ace80a 0x41008281302804100828130280,
    row 0x2658835670140265883567014 0x20804140985002080414098500,
    row 0xa081900052026a081900052026 0x468411401d590468411401d59,
    row 0x5040c800a40135040c800a4013 0x823020a801eac823020a801eac,
    row 0x28206401490092820640149009 0x4118105002f564118105002f56,
    row 0x14103202918041410320291804 0xa08c0820047aba08c0820047ab,
    row 0xa08190520c020a08190520c02 0xd04204000b3d5d04204000b3d5,
    row 0x85000c8a4060185000c8a40601 0x68210200159ea68210200159ea,
    row 0x42800654813004280065481300 0x3410810028cf53410810028cf5,
    row 0x21440329009802144032900980 0x1a0840805167a1a0840805167a,
    row 0x10a20192024c010a20192024c0 0x8d002040a0b3d8d002040a0b3d,
    row 0x85100e404260085100e404260 0x468410014159e468410014159e,
    row 0x42c80480a130042c80480a130 0x2342080280acf2342080280acf,
    row 0x82164010140988216401014098 0x11a104050156711a1040501567,
    row 0x410b20202804c410b20202804c 0x8d0820a01ab308d0820a01ab3,
    row 0xcd580a4209082cd580a4209082 0x3202800c80b103202800c80b10,
    row 0xe6a8148104841e6a8148104841 0x19050006405881905000640588,
    row 0xf350290083420f350290083420 0xc820043202c40c820043202c4,
    row 0x79a8522040a1079a8522040a10 0x6440081901620644008190162,
    row 0xbcd0a41020508bcd0a41020508 0x3200140c80b103200140c80b1,
    row 0x5e694808102845e69480810284 0x1900280650580190028065058,
    row 0xaf32900408142af32900408142 0xc805003282c00c805003282c,
    row 0x579d2002040a1579d2002040a1 0x80600a201841680600a2018416,
    row 0xabca404103050abca404103050 0x403014100c20b403014100c20b,
    row 0xd5e480a080828d5e480a080828 0x20182808071052018280807105,
    row 0x6af10150404146af1015040414 0x90085024038829008502403882,
    row 0x357a02882020a357a02882020a 0xc800a03200c41c800a03200c41,
    row 0x9abc0504101059abc050410105 0x64014019016206401401901620,
    row 0x14990011a208014990011a208 0x50066ae82002650066ae820026,
    row 0x290c8208c1040290c8208c104 0xa007355410013a007355410013,
    row 0x5206410460820520641046082 0x400f9a8a09009400f9a8a09009,
    row 0xa403228220410a40322822041 0x8013cd45058048013cd4505804,
    row 0x14801934110201480193411020 0x2de68282c02002de68282c02,
    row 0x29000c9a0881029000c9a08810 0x52f361406010052f36140601,
    row 0x5200064d044085200064d04408 0xa57990a130000a57990a1300,
    row 0xa404030682204a404030682204 0x142bcc8509800142bcc850980,
    row 0x480a01a340102480a01a340102 0x2855e44284c002855e44284c0,
    row 0x901100d1a0081901100d1a0081 0x506af02142600506af0214260,
    row 0x202c8048d1040202c8048d1040 0xa0357810a1300a0357810a130,
    row 0x40564004688204056400468820 0x1401abe0840981401abe084098,
    row 0x80a320023441080a3200234410 0x2804d5d04204c2804d5d04204c,
    row 0x104420804ca000132c43ab2029 0x132c43ab2029104420804ca00,
    row 0x8221040274000099623d58052 0x99623d580520822104027400,
    row 0x4150820128018048b11eac0a4 0x8048b11eac0a40415082012801,
    row 0x20a843009002c020588f56148 0xc020588f56148020a843009002,
    row 0x810142180400560102c67aa290 0x60102c67aa2908101421804005,
    row 0x4080a10c0200a300c1633d4520 0x300c1633d45204080a10c0200a,
    row 0x204050a60001498020b19eaa40 0x98020b19eaa40204050a600014,
    row 0x10202853000284c0105acf5480 0x4c0105acf54801020285300028,
    row 0x814140980050260082d67a901 0x260082d67a9010814140980050,
    row 0x40a0a04c00a01304416b3d202 0x1304416b3d202040a0a04c00a0,
    row 0x8201050260140098620959e405 0x98620959e4058201050260140,
    row 0x410082813028004c3106ace80a 0x4c3106ace80a4100828130280,
    row 0x20804140985000265883567014 0x2658835670142080414098500,
    row 0x468411401d59a081900052026 0xa0819000520260468411401d59,
    row 0x823020a801eac5040c800a4013 0x5040c800a4013823020a801eac,
    row 0x4118105002f562820640149009 0x28206401490094118105002f56,
    row 0xa08c0820047ab1410320291804 0x1410320291804a08c0820047ab,
    row 0xd04204000b3d50a08190520c02 0xa08190520c02d04204000b3d5,
    row 0x68210200159ea85000c8a40601 0x85000c8a4060168210200159ea,
    row 0x3410810028cf54280065481300 0x42800654813003410810028cf5,
    row 0x1a0840805167a2144032900980 0x21440329009801a0840805167a,
    row 0x8d002040a0b3d10a20192024c0 0x10a20192024c08d002040a0b3d,
    row 0x468410014159e085100e404260 0x85100e404260468410014159e,
    row 0x2342080280acf042c80480a130 0x42c80480a1302342080280acf,
    row 0x11a10405015678216401014098 0x821640101409811a1040501567,
    row 0x8d0820a01ab3410b20202804c 0x410b20202804c08d0820a01ab3,
    row 0x3202800c80b10cd580a4209082 0xcd580a42090823202800c80b10,
    row 0x1905000640588e6a8148104841 0xe6a81481048411905000640588,
    row 0xc820043202c4f350290083420 0xf3502900834200c820043202c4,
    row 0x64400819016279a8522040a10 0x79a8522040a100644008190162,
    row 0x3200140c80b1bcd0a41020508 0xbcd0a4102050803200140c80b1,
    row 0x1900280650585e69480810284 0x5e694808102840190028065058,
    row 0xc805003282caf32900408142 0xaf3290040814200c805003282c,
    row 0x80600a2018416579d2002040a1 0x579d2002040a180600a2018416,
    row 0x403014100c20babca404103050 0xabca404103050403014100c20b,
    row 0x2018280807105d5e480a080828 0xd5e480a0808282018280807105,
    row 0x90085024038826af1015040414 0x6af10150404149008502403882,
    row 0xc800a03200c41357a02882020a 0x357a02882020ac800a03200c41,
    row 0x64014019016209abc050410105 0x9abc0504101056401401901620,
    row 0x50066ae820026014990011a208 0x14990011a20850066ae820026,
    row 0xa0073554100130290c8208c104 0x290c8208c104a007355410013,
    row 0x400f9a8a090090520641046082 0x520641046082400f9a8a09009,
    row 0x8013cd45058040a40322822041 0xa403228220418013cd4505804,
    row 0x2de68282c021480193411020 0x1480193411020002de68282c02,
    row 0x52f3614060129000c9a08810 0x29000c9a088100052f36140601,
    row 0xa57990a13005200064d04408 0x5200064d0440800a57990a1300,
    row 0x142bcc850980a404030682204 0xa4040306822040142bcc850980,
    row 0x2855e44284c0480a01a340102 0x480a01a34010202855e44284c0,
    row 0x506af0214260901100d1a0081 0x901100d1a00810506af0214260,
    row 0xa0357810a130202c8048d1040 0x202c8048d10400a0357810a130,
    row 0x1401abe0840984056400468820 0x40564004688201401abe084098,
    row 0x2804d5d04204c80a3200234410 0x80a32002344102804d5d04204c] (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem W108_56 : ∃ W, IsWeighingMatrix (n := 108) 56 W :=
  of_rows 108 56 (rotating_rows 27 #[
    (0x80405033600b00036f169782094, 0x888c54418c00812861042, 1),
    (0x4546238140400bc104a3180102, 0x81a00d82000001430821006de2d, 2),
    (0x5a3db005e082504000002231510, 0x20400c6a18410b0280804d802c0, 4),
    (0x2f04128408018e0680360000004, 0x50c2084b47b600115188c020281, 8)]) (by decide) (by decide +kernel)

theorem weight56 (m : ℕ) (hw : 56 ≤ 4*m) :
    ∃ W, IsWeighingMatrix (n := 4*m) 56 W := by
  apply of_interval 14 56 (by decide) ?_ m (by omega)
  intro j hjlo hjhi
  interval_cases j
  · exact W56_56
  · exact W60_56
  · exact W64_56
  · exact W68_56
  · exact W72_56
  · exact W76_56
  · exact W80_56
  · exact W84_56
  · exact W88_56
  · exact W92_56
  · exact W96_56
  · exact W100_56
  · exact W104_56
  · exact W108_56

theorem weights_through_56 (m w : ℕ) (hw : w ≤ 4*m) (hk : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 4*m) w W := by
  interval_cases w
  · exact ⟨0, isWeighingMatrix_zero _⟩
  · exact weight1 m hw
  · exact weight2 m hw
  · exact weight3 m hw
  · exact weight4 m hw
  · exact weight5 m hw
  · exact weight6 m hw
  · exact weight7 m hw
  · exact weight8 m hw
  · exact weight9 m hw
  · exact weight10 m hw
  · exact weight11 m hw
  · exact weight12 m hw
  · exact weight13 m hw
  · exact weight14 m hw
  · exact weight15 m hw
  · exact weight16 m hw
  · exact weight17 m hw
  · exact weight18 m hw
  · exact weight19 m hw
  · exact weight20 m hw
  · exact weight21 m hw
  · exact weight22 m hw
  · exact weight23 m hw
  · exact weight24 m hw
  · exact weight25 m hw
  · exact weight26 m hw
  · exact weight27 m hw
  · exact weight28 m hw
  · exact weight29 m hw
  · exact weight30 m hw
  · exact weight31 m hw
  · exact weight32 m hw
  · exact weight33 m hw
  · exact weight34 m hw
  · exact weight35 m hw
  · exact weight36 m hw
  · exact weight37 m hw
  · exact weight38 m hw
  · exact weight39 m hw
  · exact weight40 m hw
  · exact weight41 m hw
  · exact weight42 m hw
  · exact weight43 m hw
  · exact weight44 m hw
  · exact weight45 m hw
  · exact weight46 m hw
  · exact weight47 m hw
  · exact weight48 m hw
  · exact weight49 m hw
  · exact weight50 m hw
  · exact weight51 m hw
  · exact weight52 m hw
  · exact weight53 m hw
  · exact weight54 m hw
  · exact weight55 m hw
  · exact weight56 m hw

end WeighingMatrix.Catalogue

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H1 := by
  intro m w _ hk _ hw
  exact WeighingMatrix.Catalogue.weights_through_56 m w hw hk
