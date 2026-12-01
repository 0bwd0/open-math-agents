import OMAStatements.S_mo_403809
import Mathlib

private lemma one_add_pow {S : Type*} [Semiring S] {s : S}
    (h11 : (1 : S) + 1 = 1) (h1s : 1 + s = 1) :
    ∀ k : ℕ, 1 + s ^ k = 1
  | 0 => by simpa using h11
  | k + 1 => by
    rw [pow_succ', ← h1s, add_assoc]
    have hmul : s + s * s ^ k = s * (1 + s ^ k) := by rw [mul_add, mul_one]
    rw [hmul, one_add_pow h11 h1s k, mul_one, h1s]

private lemma pow_add_pow {S : Type*} [Semiring S] {s : S}
    (h11 : (1 : S) + 1 = 1) (h1s : 1 + s = 1) (m n : ℕ) :
    s ^ m + s ^ n = s ^ (min m n) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    have hn : n = m + (n - m) := (Nat.add_sub_of_le h).symm
    conv_lhs => rw [hn, pow_add]
    calc
      s ^ m + s ^ m * s ^ (n - m) = s ^ m * (1 + s ^ (n - m)) := by rw [mul_add, mul_one]
      _ = s ^ m * 1 := by rw [one_add_pow h11 h1s]
      _ = s ^ m := mul_one _
  · rw [add_comm, min_eq_right h]
    have hm : m = n + (m - n) := (Nat.add_sub_of_le h).symm
    conv_lhs => rw [hm, pow_add]
    calc
      s ^ n + s ^ n * s ^ (m - n) = s ^ n * (1 + s ^ (m - n)) := by rw [mul_add, mul_one]
      _ = s ^ n * 1 := by rw [one_add_pow h11 h1s]
      _ = s ^ n := mul_one _

private lemma trop_some_eq_pow (n : ℕ) :
    Tropical.trop (WithTop.some n) = (Tropical.trop ((1 : ℕ) : WithTop ℕ)) ^ n := by
  induction n with
  | zero =>
    change Tropical.trop (0 : WithTop ℕ) = 1
    rfl
  | succ k ih =>
    have hadd : WithTop.some (k + 1) = WithTop.some k + ((1 : ℕ) : WithTop ℕ) := rfl
    rw [hadd, Tropical.trop_add, ih, pow_succ]

private def tropEval {S : Type*} [Semiring S] (s : S) (x : Tropical (WithTop ℕ)) : S :=
  match Tropical.untrop x with
  | ⊤ => 0
  | WithTop.some n => s ^ n

@[local simp] private lemma tropEval_zero {S : Type*} [Semiring S] (s : S) :
    tropEval s 0 = 0 := rfl

@[local simp] private lemma tropEval_one {S : Type*} [Semiring S] (s : S) :
    tropEval s 1 = 1 := pow_zero s

@[local simp] private lemma tropEval_some {S : Type*} [Semiring S] (s : S) (n : ℕ) :
    tropEval s (Tropical.trop (WithTop.some n)) = s ^ n := rfl

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro S _
  constructor
  · intro f
    constructor
    · calc
        (1 : S) + 1 = f 1 + f 1 := by rw [map_one]
        _ = f (1 + 1) := (map_add f 1 1).symm
        _ = f 1 := by rw [Tropical.add_self]
        _ = 1 := map_one f
    · have h1t : (1 : Tropical (WithTop ℕ)) + Tropical.trop ((1 : ℕ) : WithTop ℕ) = 1 := by
        change Tropical.trop ((0 : ℕ) : WithTop ℕ) + Tropical.trop ((1 : ℕ) : WithTop ℕ) =
          Tropical.trop ((0 : ℕ) : WithTop ℕ)
        rw [← Tropical.trop_min]
        simp
      calc
        (1 : S) + f (Tropical.trop ((1 : ℕ) : WithTop ℕ)) =
            f 1 + f (Tropical.trop ((1 : ℕ) : WithTop ℕ)) := by rw [map_one]
        _ = f (1 + Tropical.trop ((1 : ℕ) : WithTop ℕ)) := (map_add f _ _).symm
        _ = f 1 := by rw [h1t]
        _ = 1 := map_one f
  · intro s h11 h1s
    let φ : Tropical (WithTop ℕ) →+* S :=
      { toFun := tropEval s
        map_one' := tropEval_one s
        map_zero' := tropEval_zero s
        map_mul' := fun x y => by
          rw [← Tropical.trop_untrop x, ← Tropical.trop_untrop y]
          induction Tropical.untrop x using WithTop.recTopCoe with
          | top => simp
          | coe m =>
            induction Tropical.untrop y using WithTop.recTopCoe with
            | top => simp
            | coe n =>
              rw [← Tropical.trop_add]
              change tropEval s (Tropical.trop (WithTop.some (m + n))) =
                tropEval s (Tropical.trop (WithTop.some m)) *
                  tropEval s (Tropical.trop (WithTop.some n))
              rw [tropEval_some, tropEval_some, tropEval_some, pow_add]
        map_add' := fun x y => by
          rw [← Tropical.trop_untrop x, ← Tropical.trop_untrop y]
          induction Tropical.untrop x using WithTop.recTopCoe with
          | top =>
            induction Tropical.untrop y using WithTop.recTopCoe with
            | top => simp
            | coe n => simp
          | coe m =>
            induction Tropical.untrop y using WithTop.recTopCoe with
            | top => simp
            | coe n =>
              rw [← Tropical.trop_min]
              change tropEval s (Tropical.trop (WithTop.some (min m n))) =
                tropEval s (Tropical.trop (WithTop.some m)) +
                  tropEval s (Tropical.trop (WithTop.some n))
              rw [tropEval_some, tropEval_some, tropEval_some, pow_add_pow h11 h1s] }
    refine ⟨φ, ?_, ?_⟩
    · exact pow_one s
    · intro g hg
      ext x
      rw [← Tropical.trop_untrop x]
      induction Tropical.untrop x using WithTop.recTopCoe with
      | top =>
        rw [Tropical.trop_top, map_zero, map_zero]
      | coe n =>
        change g (Tropical.trop (WithTop.some n)) = tropEval s (Tropical.trop (WithTop.some n))
        rw [tropEval_some, trop_some_eq_pow n, map_pow, hg]
