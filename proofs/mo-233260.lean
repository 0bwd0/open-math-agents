import OMAStatements.S_mo_233260

open scoped BigOperators TensorProduct
open OMA.S_mo_233260

namespace OMA

namespace OrthogonalCounterexample

local instance (priority := 100) {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

private abbrev Edge := Fin 6 × Fin 6
private abbrev Word := List Edge × List Edge
private abbrev Signed (α : Type) := List (Bool × α)

private def value {α V : Type} [AddCommGroup V] (f : α → V) : Signed α → V
  | [] => 0
  | (s, a) :: l => (if s then f a else -f a) + value f l

private def scale {α : Type} (s : Bool) (l : Signed α) : Signed α :=
  l.map fun (t, a) => (s == t, a)

private def bind {α β : Type} (l : Signed α) (f : α → Signed β) : Signed β :=
  l.flatMap fun (s, a) => scale s (f a)

private theorem value_append {α V : Type} [AddCommGroup V] (f : α → V)
    (l m : Signed α) : value f (l ++ m) = value f l + value f m := by
  induction l with
  | nil => simp [value]
  | cons p l ih => rcases p with ⟨s, a⟩; simp [value, ih, add_assoc]

private theorem value_scale {α V : Type} [AddCommGroup V] (f : α → V)
    (s : Bool) (l : Signed α) : value f (scale s l) =
      if s then value f l else -value f l := by
  induction l with
  | nil => cases s <;> simp [scale, value]
  | cons p l ih =>
    rcases p with ⟨t, a⟩
    change (if s == t then f a else -f a) + value f (scale s l) = _
    rw [ih]
    cases s <;> cases t <;> simp [value, add_comm]

private theorem value_bind {α β V : Type} [AddCommGroup V] (g : β → V)
    (l : Signed α) (f : α → Signed β) :
    value g (bind l f) = value (fun a => value g (f a)) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨s, a⟩
    change value g (scale s (f a) ++ bind l f) = _
    rw [value_append, value_scale, ih, value]

private theorem map_value {α V W : Type} [AddCommGroup V] [AddCommGroup W]
    (F : V →+ W) (f : α → V) (l : Signed α) :
    F (value f l) = value (F ∘ f) l := by
  induction l with
  | nil => exact F.map_zero
  | cons p l ih =>
    rcases p with ⟨s, a⟩
    cases s <;> simp [value, ih]

private def positive {α : Type} (l : Signed α) : List α :=
  (l.filter fun p => p.1).map Prod.snd

private def negative {α : Type} (l : Signed α) : List α :=
  (l.filter fun p => !p.1).map Prod.snd

private theorem value_eq_sub {α V : Type} [AddCommGroup V] (f : α → V)
    (l : Signed α) :
    value f l = ((positive l).map f).sum - ((negative l).map f).sum := by
  induction l with
  | nil => simp [value, positive, negative]
  | cons p l ih =>
    rcases p with ⟨s, a⟩
    cases s <;> simp [value, ih, positive, negative]
    all_goals abel

-- Structural recursion lets the kernel evaluate the finite cancellation checks.
private def mergeWithFuel {α : Type} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if cmp x y then x :: mergeWithFuel cmp fuel xs (y :: ys)
    else y :: mergeWithFuel cmp fuel (x :: xs) ys

private theorem mergeWithFuel_perm {α : Type} (cmp : α → α → Bool) :
    ∀ (fuel : ℕ) (xs ys : List α), (mergeWithFuel cmp fuel xs ys).Perm (xs ++ ys)
  | 0, _, _ => .refl _
  | _ + 1, [], _ => .refl _
  | _ + 1, _ :: _, [] => by simp [mergeWithFuel]
  | fuel + 1, x :: xs, y :: ys => by
    simp only [mergeWithFuel]
    split
    · exact (mergeWithFuel_perm cmp fuel xs (y :: ys)).cons x
    · exact ((mergeWithFuel_perm cmp fuel (x :: xs) ys).cons y).trans List.perm_middle.symm

private def mergePairs {α : Type} (cmp : α → α → Bool) : List (List α) → List (List α)
  | xs :: ys :: runs => mergeWithFuel cmp (xs.length + ys.length) xs ys :: mergePairs cmp runs
  | runs => runs

private theorem mergePairs_perm {α : Type} (cmp : α → α → Bool) :
    ∀ runs : List (List α), (mergePairs cmp runs).flatten.Perm runs.flatten
  | [] => .refl _
  | [_] => .refl _
  | xs :: ys :: runs => by
    simpa only [mergePairs, List.flatten_cons, List.append_assoc] using
      (mergeWithFuel_perm cmp (xs.length + ys.length) xs ys).append (mergePairs_perm cmp runs)

private def mergeRuns {α : Type} (cmp : α → α → Bool) : ℕ → List (List α) → List α
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | fuel + 1, xs :: ys :: runs => mergeRuns cmp fuel (mergePairs cmp (xs :: ys :: runs))

private theorem mergeRuns_perm {α : Type} (cmp : α → α → Bool) :
    ∀ (fuel : ℕ) (runs : List (List α)), (mergeRuns cmp fuel runs).Perm runs.flatten
  | 0, _ => .refl _
  | _ + 1, [] => .refl _
  | _ + 1, [xs] => by simp [mergeRuns]
  | fuel + 1, xs :: ys :: runs =>
    (mergeRuns_perm cmp fuel _).trans (mergePairs_perm cmp (xs :: ys :: runs))

private def sort {α : Type} (cmp : α → α → Bool) (l : List α) : List α :=
  mergeRuns cmp l.length (l.map fun a => [a])

private theorem sort_perm {α : Type} (cmp : α → α → Bool) (l : List α) :
    (sort cmp l).Perm l := by
  have h : (l.map fun a => [a]).flatten = l := by
    induction l <;> simp [*]
  exact (mergeRuns_perm cmp _ _).trans (List.Perm.of_eq h)

private theorem value_zero_of_sort_eq {α V : Type} [AddCommGroup V] (f : α → V)
    (l : Signed α) (cmp : α → α → Bool)
    (h : sort cmp (positive l) = sort cmp (negative l)) : value f l = 0 := by
  rw [value_eq_sub, sub_eq_zero]
  have hp := (sort_perm cmp (positive l)).symm.trans (List.Perm.of_eq h)
  exact ((hp.trans (sort_perm cmp (negative l))).map f).sum_eq

private noncomputable def skewMatrix (p : Edge) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1

private noncomputable def basisElement (p : Edge) : Orthogonal 6 :=
  ⟨skewMatrix p, (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
    simp [skewMatrix, Matrix.transpose_sub, Matrix.transpose_single, neg_sub])⟩

private theorem basis_swap (p : Edge) : basisElement p.swap = -basisElement p := by
  apply Subtype.ext
  change skewMatrix p.swap = -skewMatrix p
  simp [skewMatrix, neg_sub]

private theorem basis_diag (i : Fin 6) : basisElement (i, i) = 0 := by
  apply Subtype.ext
  change skewMatrix (i, i) = 0
  simp [skewMatrix]

private def oriented (p : Edge) : Signed Edge :=
  if p.1 < p.2 then [(true, p)] else
    if p.2 < p.1 then [(false, p.swap)] else []

private theorem value_oriented (p : Edge) : value basisElement (oriented p) = basisElement p := by
  rcases p with ⟨i, j⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [oriented, h, value]
  · simp [oriented, value, basis_diag]
  · simpa [oriented, h, not_lt_of_gt h, value] using (basis_swap (j, i)).symm

private def brackets (p q : Edge) : Signed Edge :=
  (if p.2 = q.1 then oriented (p.1, q.2) else []) ++
    (if p.2 = q.2 then scale false (oriented (p.1, q.1)) else []) ++
    (if p.1 = q.1 then scale false (oriented (p.2, q.2)) else []) ++
    (if p.1 = q.2 then oriented (p.2, q.1) else [])

private theorem single_mul (i j k l : Fin 6) :
    (Matrix.single i j (1 : ℂ) * Matrix.single k l 1) =
      if j = k then Matrix.single i l 1 else 0 := by
  split_ifs with h
  · subst k
    simp
  · exact Matrix.single_mul_single_of_ne (1 : ℂ) i j k h 1

private theorem bracket_value (p q : Edge) :
    ⁅basisElement p, basisElement q⁆ = value basisElement (brackets p q) := by
  simp only [brackets, value_append]
  have hh (a b : Fin 6) (r : Edge) :
      value basisElement (if a = b then oriented r else []) =
        if a = b then basisElement r else 0 := by
    split_ifs <;> simp [value, value_oriented]
  have hn (a b : Fin 6) (r : Edge) :
      value basisElement (if a = b then scale false (oriented r) else []) =
        if a = b then -basisElement r else 0 := by
    split_ifs <;> simp [value, value_oriented, value_scale]
  simp only [hh, hn]
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  apply Subtype.ext
  let incl := (LieAlgebra.Orthogonal.so (Fin 6) ℂ).incl
  change _ = incl ((((if j = k then basisElement (i, l) else 0) +
    (if j = l then -basisElement (i, k) else 0)) +
    (if i = k then -basisElement (j, l) else 0)) +
    (if i = l then basisElement (j, k) else 0))
  simp only [map_add, apply_ite incl, map_neg, map_zero]
  change (skewMatrix (i, j) * skewMatrix (k, l) -
      skewMatrix (k, l) * skewMatrix (i, j)) =
      (((if j = k then skewMatrix (i, l) else 0) +
        (if j = l then -skewMatrix (i, k) else 0)) +
        (if i = k then -skewMatrix (j, l) else 0)) +
        (if i = l then skewMatrix (j, k) else 0)
  simp only [skewMatrix, mul_sub, sub_mul, single_mul]
  simp only [eq_comm (a := k) (b := j), eq_comm (a := l) (b := j),
    eq_comm (a := k) (b := i), eq_comm (a := l) (b := i)]
  split_ifs <;> abel

private noncomputable def J (p : Edge) : U 6 := generator 6 (basisElement p)

private noncomputable def product : List Edge → U 6
  | [] => 1
  | p :: l => J p * product l

private noncomputable def wordValue (w : Word) : T 6 := product w.1 ⊗ₜ[ℂ] product w.2

private def commutator {A : Type} [Ring A] (x y : A) := x * y - y * x

private theorem commutator_mul {A : Type} [Ring A] (x y z : A) :
    commutator x (y * z) = commutator x y * z + y * commutator x z := by
  simp only [commutator, mul_sub, sub_mul, mul_assoc]
  abel

private def commutatorAdd {A : Type} [Ring A] (x : A) : A →+ A where
  toFun := commutator x
  map_zero' := by simp [commutator]
  map_add' y z := by simp only [commutator, mul_add, add_mul]; abel

private theorem commutator_J (p q : Edge) :
    commutator (J p) (J q) = value J (brackets p q) := by
  change ⁅generator 6 (basisElement p), generator 6 (basisElement q)⁆ = _
  rw [← (generator 6).map_lie, bracket_value]
  exact map_value (generator 6).toLinearMap.toAddMonoidHom basisElement _

private def derivative (p : Edge) : List Edge → Signed (List Edge)
  | [] => []
  | q :: l =>
    bind (brackets p q) (fun r => [(true, r :: l)]) ++
      bind (derivative p l) (fun r => [(true, q :: r)])

private theorem derivative_value (p : Edge) (l : List Edge) :
    commutator (J p) (product l) = value product (derivative p l) := by
  induction l with
  | nil => simp [product, derivative, commutator, value]
  | cons q l ih =>
    rw [product, commutator_mul, commutator_J, ih, derivative, value_append,
      value_bind, value_bind]
    simp [value, product]
    let L : U 6 →+ U 6 :=
      { toFun := (· * product l), map_zero' := zero_mul _, map_add' := fun _ _ => add_mul _ _ _ }
    let R : U 6 →+ U 6 :=
      { toFun := (J q * ·), map_zero' := mul_zero _, map_add' := fun _ _ => mul_add _ _ _ }
    exact congrArg₂ (· + ·) (map_value L J _) (map_value R product _)

private def wordDerivative (p : Edge) (w : Word) : Signed Word :=
  bind (derivative p w.1) (fun l => [(true, (l, w.2))]) ++
    bind (derivative p w.2) (fun l => [(true, (w.1, l))])

private theorem word_derivative_value (p : Edge) (w : Word) :
    commutator (diagonalLie 6 (basisElement p)) (wordValue w) =
      value wordValue (wordDerivative p w) := by
  have hc : commutator (diagonalLie 6 (basisElement p)) (wordValue w) =
      (commutator (J p) (product w.1)) ⊗ₜ[ℂ] product w.2 +
        product w.1 ⊗ₜ[ℂ] (commutator (J p) (product w.2)) := by
    change commutator ((J p) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (J p)) (wordValue w) = _
    simp only [wordValue, commutator, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  rw [hc, derivative_value, derivative_value, wordDerivative, value_append,
    value_bind, value_bind]
  simp [value, wordValue]
  let L := ((TensorProduct.mk ℂ (U 6) (U 6)).flip (product w.2)).toAddMonoidHom
  let R := (TensorProduct.mk ℂ (U 6) (U 6) (product w.1)).toAddMonoidHom
  exact congrArg₂ (· + ·) (map_value L product _) (map_value R product _)

private theorem derivative_sum (p : Edge) (l : Signed Word) :
    commutator (diagonalLie 6 (basisElement p)) (value wordValue l) =
      value wordValue (bind l (wordDerivative p)) := by
  change commutatorAdd (diagonalLie 6 (basisElement p)) (value wordValue l) = _
  rw [map_value, value_bind]
  congr 1
  funext w
  exact word_derivative_value p w

/-- For each oriented edge, the six ordered matchings of its complement.
The signs are those of the permutations (a₁,a₂,b₁,b₂,c₁,c₂). -/
private def pfaffianTerms : List (Edge × Signed (List Edge)) := [
    ((0, 1), [(true, [(2, 3), (4, 5)]), (false, [(2, 4), (3, 5)]), (true, [(2, 5), (3, 4)]),
      (true, [(3, 4), (2, 5)]), (false, [(3, 5), (2, 4)]), (true, [(4, 5), (2, 3)])]),
    ((0, 2), [(false, [(1, 3), (4, 5)]), (true, [(1, 4), (3, 5)]), (false, [(1, 5), (3, 4)]),
      (false, [(3, 4), (1, 5)]), (true, [(3, 5), (1, 4)]), (false, [(4, 5), (1, 3)])]),
    ((0, 3), [(true, [(1, 2), (4, 5)]), (false, [(1, 4), (2, 5)]), (true, [(1, 5), (2, 4)]),
      (true, [(2, 4), (1, 5)]), (false, [(2, 5), (1, 4)]), (true, [(4, 5), (1, 2)])]),
    ((0, 4), [(false, [(1, 2), (3, 5)]), (true, [(1, 3), (2, 5)]), (false, [(1, 5), (2, 3)]),
      (false, [(2, 3), (1, 5)]), (true, [(2, 5), (1, 3)]), (false, [(3, 5), (1, 2)])]),
    ((0, 5), [(true, [(1, 2), (3, 4)]), (false, [(1, 3), (2, 4)]), (true, [(1, 4), (2, 3)]),
      (true, [(2, 3), (1, 4)]), (false, [(2, 4), (1, 3)]), (true, [(3, 4), (1, 2)])]),
    ((1, 2), [(true, [(0, 3), (4, 5)]), (false, [(0, 4), (3, 5)]), (true, [(0, 5), (3, 4)]),
      (true, [(3, 4), (0, 5)]), (false, [(3, 5), (0, 4)]), (true, [(4, 5), (0, 3)])]),
    ((1, 3), [(false, [(0, 2), (4, 5)]), (true, [(0, 4), (2, 5)]), (false, [(0, 5), (2, 4)]),
      (false, [(2, 4), (0, 5)]), (true, [(2, 5), (0, 4)]), (false, [(4, 5), (0, 2)])]),
    ((1, 4), [(true, [(0, 2), (3, 5)]), (false, [(0, 3), (2, 5)]), (true, [(0, 5), (2, 3)]),
      (true, [(2, 3), (0, 5)]), (false, [(2, 5), (0, 3)]), (true, [(3, 5), (0, 2)])]),
    ((1, 5), [(false, [(0, 2), (3, 4)]), (true, [(0, 3), (2, 4)]), (false, [(0, 4), (2, 3)]),
      (false, [(2, 3), (0, 4)]), (true, [(2, 4), (0, 3)]), (false, [(3, 4), (0, 2)])]),
    ((2, 3), [(true, [(0, 1), (4, 5)]), (false, [(0, 4), (1, 5)]), (true, [(0, 5), (1, 4)]),
      (true, [(1, 4), (0, 5)]), (false, [(1, 5), (0, 4)]), (true, [(4, 5), (0, 1)])]),
    ((2, 4), [(false, [(0, 1), (3, 5)]), (true, [(0, 3), (1, 5)]), (false, [(0, 5), (1, 3)]),
      (false, [(1, 3), (0, 5)]), (true, [(1, 5), (0, 3)]), (false, [(3, 5), (0, 1)])]),
    ((2, 5), [(true, [(0, 1), (3, 4)]), (false, [(0, 3), (1, 4)]), (true, [(0, 4), (1, 3)]),
      (true, [(1, 3), (0, 4)]), (false, [(1, 4), (0, 3)]), (true, [(3, 4), (0, 1)])]),
    ((3, 4), [(true, [(0, 1), (2, 5)]), (false, [(0, 2), (1, 5)]), (true, [(0, 5), (1, 2)]),
      (true, [(1, 2), (0, 5)]), (false, [(1, 5), (0, 2)]), (true, [(2, 5), (0, 1)])]),
    ((3, 5), [(false, [(0, 1), (2, 4)]), (true, [(0, 2), (1, 4)]), (false, [(0, 4), (1, 2)]),
      (false, [(1, 2), (0, 4)]), (true, [(1, 4), (0, 2)]), (false, [(2, 4), (0, 1)])]),
    ((4, 5), [(true, [(0, 1), (2, 3)]), (false, [(0, 2), (1, 3)]), (true, [(0, 3), (1, 2)]),
      (true, [(1, 2), (0, 3)]), (false, [(1, 3), (0, 2)]), (true, [(2, 3), (0, 1)])])]

private def cubic : Signed Word :=
  pfaffianTerms.flatMap fun (c, l) => l.map fun (s, w) => (s, (w, [c]))

private def quartic : Signed Word :=
  pfaffianTerms.flatMap fun (_, l) =>
    bind l fun u => l.map fun (s, v) => (s, (u, v))

private def wordCode (w : Word) : ℕ :=
  let encode (l : List Edge) := l.foldr (fun (i, j) k => 1 + 6 * i.val + j.val + 37 * k) 0
  1400 * encode w.1 + encode w.2

private def cancels (l : Signed Word) : Prop :=
  let cmp : Word → Word → Bool := fun u v => decide (wordCode u ≤ wordCode v)
  sort cmp (positive l) = sort cmp (negative l)

private theorem cubic_cancels :
    ∀ i j : Fin 6, i < j → cancels (bind cubic (wordDerivative (i, j))) := by
  unfold cancels
  decide +kernel

private theorem quartic_cancels :
    ∀ i j : Fin 6, i < j → cancels (bind quartic (wordDerivative (i, j))) := by
  unfold cancels
  decide +kernel

private theorem basis_span (x : Orthogonal 6) :
    x = ∑ i : Fin 6, ∑ j : Fin 6,
      (((x : Matrix (Fin 6) (Fin 6) ℂ) i j / 2) • basisElement (i, j)) := by
  let incl := (LieAlgebra.Orthogonal.so (Fin 6) ℂ).incl
  let coeff (i j : Fin 6) := (incl x) i j / 2
  have hterm (i j k l : Fin 6) :
      incl (coeff i j • basisElement (i, j)) k l =
        (if i = k ∧ j = l then coeff i j else 0) -
        (if i = l ∧ j = k then coeff i j else 0) := by
    change coeff i j * skewMatrix (i, j) k l = _
    simp only [skewMatrix, Matrix.sub_apply, Matrix.single_apply, mul_sub,
      mul_ite, mul_one, mul_zero, and_comm (a := j = k) (b := i = l)]
  have hsingle (k l : Fin 6) :
      (∑ i : Fin 6, ∑ j : Fin 6, if i = k ∧ j = l then coeff i j else 0) =
        coeff k l := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  apply Subtype.ext
  ext k l
  change incl x k l = incl (∑ i : Fin 6, ∑ j : Fin 6,
    coeff i j • basisElement (i, j)) k l
  simp only [map_sum, Matrix.sum_apply, hterm, Finset.sum_sub_distrib, hsingle]
  have hs := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A k l)
    ((LieAlgebra.Orthogonal.mem_so _ _ _).mp x.property)
  change incl x l k = -incl x k l at hs
  change incl x k l = incl x k l / 2 - incl x l k / 2
  rw [hs]
  ring

private theorem invariant_of_cancellation (l : Signed Word)
    (hc : ∀ i j : Fin 6, i < j → cancels (bind l (wordDerivative (i, j)))) :
    value wordValue l ∈ invariants 6 := by
  let z := value wordValue l
  let f : Orthogonal 6 →ₗ[ℂ] T 6 :=
    { toFun := fun x => commutator (diagonalLie 6 x) z
      map_add' := by
        intro x y
        simp only [map_add, commutator, add_mul, mul_add]
        abel
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, map_smul, commutator, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_sub] }
  have hf (i j : Fin 6) (h : i < j) : f (basisElement (i, j)) = 0 := by
    change commutator (diagonalLie 6 (basisElement (i, j))) (value wordValue l) = 0
    rw [derivative_sum]
    exact value_zero_of_sort_eq wordValue _ _ (hc i j h)
  have allEdges (i j : Fin 6) : f (basisElement (i, j)) = 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hf i j h
    · simp [basis_diag]
    · rw [show basisElement (i, j) = -basisElement (j, i) from basis_swap (j, i),
        map_neg, hf j i h, neg_zero]
  apply (Subalgebra.mem_centralizer_iff ℂ).2
  rintro _ ⟨x, rfl⟩
  apply sub_eq_zero.mp
  change f x = 0
  conv_lhs => rw [basis_span x]
  simp only [map_sum, map_smul, allEdges, smul_zero, Finset.sum_const_zero]

private abbrev G := Orthogonal 6
private abbrev V := G ⊗[ℂ] G

private noncomputable def adjoint : U 6 →ₐ[ℂ] Module.End ℂ G :=
  UniversalEnvelopingAlgebra.lift ℂ (LieAlgebra.ad ℂ G)

private noncomputable def representation : T 6 →ₐ[ℂ] Module.End ℂ V :=
  (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := G) (N := G)).comp
    (Algebra.TensorProduct.map adjoint adjoint)

private theorem adjoint_J (p q : Edge) :
    adjoint (J p) (basisElement q) = value basisElement (brackets p q) := by
  rw [J, adjoint, UniversalEnvelopingAlgebra.lift_ι_apply, LieAlgebra.ad_apply, bracket_value]

private def act : List Edge → Edge → Signed Edge
  | [], p => [(true, p)]
  | j :: w, p => bind (act w p) (brackets j)

private theorem act_value (w : List Edge) (p : Edge) :
    adjoint (product w) (basisElement p) = value basisElement (act w p) := by
  induction w with
  | nil => simp [product, act, value]
  | cons j w ih =>
    rw [product, map_mul, Module.End.mul_apply, ih, act, value_bind]
    change (adjoint (J j)).toAddMonoidHom (value basisElement (act w p)) = _
    rw [map_value]
    congr 1
    funext q
    exact adjoint_J j q

private noncomputable def edgeTensor (p : Edge × Edge) : V :=
  basisElement p.1 ⊗ₜ[ℂ] basisElement p.2

private def wordAct (w : Word) (p : Edge × Edge) : Signed (Edge × Edge) :=
  bind (act w.1 p.1) fun a => (act w.2 p.2).map fun (s, b) => (s, (a, b))

private theorem word_act_value (w : Word) (p : Edge × Edge) :
    representation (wordValue w) (edgeTensor p) = value edgeTensor (wordAct w p) := by
  unfold representation wordValue edgeTensor
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, act_value, act_value]
  change (_ ⊗ₜ[ℂ] _) = value edgeTensor (wordAct w p)
  unfold wordAct
  rw [value_bind]
  let F := ((TensorProduct.mk ℂ G G).flip (value basisElement (act w.2 p.2))).toAddMonoidHom
  change F (value basisElement (act w.1 p.1)) = _
  rw [map_value]
  congr 1
  funext a
  let H := (TensorProduct.mk ℂ G G (basisElement a)).toAddMonoidHom
  change H (value basisElement (act w.2 p.2)) = _
  rw [map_value]
  generalize act w.2 p.2 = l
  induction l with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨s, b⟩
    change (if s then edgeTensor (a, b) else -edgeTensor (a, b)) + _ =
      (if s then edgeTensor (a, b) else -edgeTensor (a, b)) + _
    rw [ih]

private def action (l : Signed Word) (p : Edge × Edge) : Signed (Edge × Edge) :=
  bind l fun w => wordAct w p

private theorem action_value (l : Signed Word) (p : Edge × Edge) :
    representation (value wordValue l) (edgeTensor p) = value edgeTensor (action l p) := by
  let F : T 6 →+ V :=
    { toFun := fun z => representation z (edgeTensor p)
      map_zero' := by simp
      map_add' := by intro a b; simp }
  change F (value wordValue l) = _
  rw [map_value, action, value_bind]
  congr 1
  funext w
  exact word_act_value w p

private theorem product_action (l m : Signed Word) (p : Edge × Edge) :
    representation (value wordValue l * value wordValue m) (edgeTensor p) =
      value edgeTensor (bind (action m p) (action l)) := by
  rw [map_mul, Module.End.mul_apply, action_value]
  change (representation (value wordValue l)).toAddMonoidHom (value edgeTensor (action m p)) = _
  rw [map_value, value_bind]
  congr 1
  funext a
  exact action_value l a

private noncomputable def entry (p : Edge) : G →ₗ[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ p.1 p.2).comp
    (LieAlgebra.Orthogonal.so (Fin 6) ℂ).incl.toLinearMap

private def coefficient (p q : Edge) : ℤ :=
  (if q.1 = p.1 ∧ q.2 = p.2 then 1 else 0) -
    (if q.2 = p.1 ∧ q.1 = p.2 then 1 else 0)

private theorem entry_basis (p q : Edge) : entry p (basisElement q) = (coefficient p q : ℂ) := by
  change skewMatrix q p.1 p.2 = _
  simp only [skewMatrix, coefficient, Matrix.sub_apply, Matrix.single_apply, Int.cast_sub]
  split_ifs <;> norm_num

private noncomputable def coordinate (p : Edge × Edge) : V →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map (entry p.1) (entry p.2))

private def intCoordinate (p q : Edge × Edge) : ℤ :=
  coefficient p.1 q.1 * coefficient p.2 q.2

private theorem coordinate_apply (p q : Edge × Edge) :
    coordinate p (edgeTensor q) = (intCoordinate p q : ℂ) := by
  simp [coordinate, edgeTensor, TensorProduct.map_tmul, TensorProduct.lid_tmul, entry_basis,
    intCoordinate, smul_eq_mul]

private theorem coordinate_value (p : Edge × Edge) (l : Signed (Edge × Edge)) :
    coordinate p (value edgeTensor l) = ((value (intCoordinate p) l : ℤ) : ℂ) := by
  change (coordinate p).toAddMonoidHom (value edgeTensor l) = _
  rw [map_value]
  symm
  change Int.castAddHom ℂ (value (intCoordinate p) l) = _
  rw [map_value]
  congr 1
  funext q
  exact (coordinate_apply p q).symm

private theorem cubic_quartic_noncommute :
    value wordValue cubic * value wordValue quartic ≠
      value wordValue quartic * value wordValue cubic := by
  intro h
  let input : Edge × Edge := ((0, 3), (4, 5))
  let output : Edge × Edge := ((0, 1), (0, 2))
  have hc := congrArg (fun z : T 6 => coordinate output (representation z (edgeTensor input))) h
  change coordinate output (representation (_ * _) (edgeTensor input)) =
    coordinate output (representation (_ * _) (edgeTensor input)) at hc
  rw [product_action, product_action, coordinate_value, coordinate_value] at hc
  have h₁ : value (intCoordinate output) (bind (action quartic input) (action cubic)) = -64 := by
    dsimp only [input, output]
    decide +kernel
  have h₂ : value (intCoordinate output) (bind (action cubic input) (action quartic)) = -128 := by
    dsimp only [input, output]
    decide +kernel
  rw [h₁, h₂] at hc
  norm_num at hc

private theorem left_center (z : U 6) (hz : z ∈ Subalgebra.center ℂ (U 6)) :
    ∀ y : T 6, left 6 z * y = y * left 6 z := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (z ⊗ₜ[ℂ] 1) * (a ⊗ₜ[ℂ] b) = (a ⊗ₜ[ℂ] b) * (z ⊗ₜ[ℂ] 1)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Subalgebra.mem_center_iff.1 hz a]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

private theorem right_center (z : U 6) (hz : z ∈ Subalgebra.center ℂ (U 6)) :
    ∀ y : T 6, right 6 z * y = y * right 6 z := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (1 ⊗ₜ[ℂ] z) * (a ⊗ₜ[ℂ] b) = (a ⊗ₜ[ℂ] b) * (1 ⊗ₜ[ℂ] z)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Subalgebra.mem_center_iff.1 hz b]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

private theorem diagonal_mem_centralizer (y : T 6) (hy : y ∈ invariants 6) (a : U 6) :
    diagonal 6 a ∈ Subalgebra.centralizer ℂ ({y} : Set (T 6)) := by
  let C := Subalgebra.centralizer ℂ ({y} : Set (T 6))
  let L : G →ₗ⁅ℂ⁆ C :=
    { toLinearMap := (diagonalLie 6).toLinearMap.codRestrict C.toSubmodule (by
        intro x
        apply (Subalgebra.mem_centralizer_iff ℂ).2
        rintro _ rfl
        exact ((Subalgebra.mem_centralizer_iff ℂ).1 hy _ ⟨x, rfl⟩).symm)
      map_lie' := by
        intro x₁ x₂
        apply Subtype.ext
        change diagonalLie 6 ⁅x₁, x₂⁆ = ⁅diagonalLie 6 x₁, diagonalLie 6 x₂⁆
        exact (diagonalLie 6).map_lie x₁ x₂ }
  let F := UniversalEnvelopingAlgebra.lift ℂ L
  have hh : C.val.comp F = diagonal 6 := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change C.val (F (generator 6 x)) = diagonal 6 (generator 6 x)
    rw [show F (generator 6 x) = L x from UniversalEnvelopingAlgebra.lift_ι_apply ℂ L x,
      diagonal, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [← hh]
  exact (F a).property

private theorem generators_commute_with (y : T 6) (hy : y ∈ invariants 6) :
    Algebra.adjoin ℂ (centers 6) ≤ Subalgebra.centralizer ℂ ({y} : Set (T 6)) := by
  apply Algebra.adjoin_le
  rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, _, rfl⟩)
  · apply (Subalgebra.mem_centralizer_iff ℂ).2
    intro y' hy'
    rw [Set.mem_singleton_iff.mp hy']
    exact (left_center z hz y).symm
  · apply (Subalgebra.mem_centralizer_iff ℂ).2
    intro y' hy'
    rw [Set.mem_singleton_iff.mp hy']
    exact (right_center z hz y).symm
  · exact diagonal_mem_centralizer y hy z

private theorem six_counterexample : invariants 6 ≠ Algebra.adjoin ℂ (centers 6) := by
  intro h
  have hp := invariant_of_cancellation cubic cubic_cancels
  have hq := invariant_of_cancellation quartic quartic_cancels
  have hp' := generators_commute_with _ hq (h ▸ hp)
  have hc := (Subalgebra.mem_centralizer_iff ℂ).1 hp' _ (Set.mem_singleton _)
  exact cubic_quartic_noncommute hc.symm

end OrthogonalCounterexample

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233260.main) := by
  intro h
  exact OMA.OrthogonalCounterexample.six_counterexample (h 6)
