import OMAStatements.S_mo_52886

namespace OMA.X_mo_52886

open OMA.S_mo_52886

abbrev G := DihedralGroup 4

theorem turn_one : ∀ d : Dir, turn 1 d = d := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem turn_mul : ∀ (g h : G) (d : Dir),
    turn (g * h) d = turn g (turn h d) := by decide

theorem turn_axial : ∀ (g : G) (d : Dir), axial (turn g d) = axial d := by decide

def transform (g : G) : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun p := p.1 • step (turn g 0) + p.2 • step (turn g 2)
  map_zero' := by simp
  map_add' := by intro a b; simp [add_smul]; abel

theorem transform_step : ∀ (g : G) (d : Dir),
    transform g (step d) = step (turn g d) := by decide

theorem transform_sum (g : G) (s : List Dir) :
    transform g (s.map step).sum = ((s.map (turn g)).map step).sum := by
  induction s with
  | nil => simp
  | cons d t ih => simp [transform_step, ih]

theorem cancel_turns (g : G) (s : List Dir) :
    (s.map (turn g)).map (turn g⁻¹) = s := by
  simp [List.map_map, Function.comp_def, ← turn_mul, turn_one]

theorem avoid_map (g : G) {w : List Dir} (hw : SelfAvoiding w) :
    SelfAvoiding (w.map (turn g)) := by
  intro a b c h hb hz
  have hi := congrArg (List.map (turn g⁻¹)) h
  simp only [cancel_turns, List.map_append] at hi
  apply hw _ _ _ hi (by simpa using hb)
  rw [← transform_sum, hz, map_zero]

def move {m n : ℕ} (g : G) (w : Walk m n) : Walk m n :=
  ⟨w.val.map (turn g), by simpa using w.property.1,
    by simpa [List.countP_map, Function.comp_def, turn_axial] using w.property.2.1,
    avoid_map g w.property.2.2⟩

instance walkAction (m n : ℕ) : MulAction G (Walk m n) where
  smul := move
  one_smul w := Subtype.ext (by change w.val.map (turn 1) = w.val; rw [show turn 1 = id from funext turn_one, List.map_id])
  mul_smul g h w := Subtype.ext (by
    change w.val.map (turn (g*h)) = (w.val.map (turn h)).map (turn g)
    simp [List.map_map, Function.comp_def, turn_mul])

instance finiteWalk (m n : ℕ) : Finite (Walk m n) :=
  Finite.of_injective (β := List.Vector Dir (m+n)) (fun w : Walk m n => (⟨w.val, w.property.1⟩ : List.Vector Dir (m+n)))
    (fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector Dir (m+n) => v.val) h))

def shapeEquiv (m n : ℕ) :
    Shapes m n ≃ Quotient (MulAction.orbitRel G (Walk m n)) :=
  Quot.congrRight fun u v => by
    change (∃ g : G, v.val.map (turn g) = u.val) ↔ ∃ g : G, g • v = u
    constructor
    · rintro ⟨g,h⟩
      exact ⟨g, Subtype.ext h⟩
    · rintro ⟨g,h⟩
      exact ⟨g, congrArg Subtype.val h⟩

theorem avoid_tail {a : Dir} {w : List Dir} (h : SelfAvoiding (a :: w)) :
    SelfAvoiding w := by
  intro u v t he
  exact h (a :: u) v t (by simp [he])

set_option maxHeartbeats 1000000 in
theorem fixed_pair : ∀ (g : G) (a b : Dir), g ≠ 1 →
    turn g a = a → turn g b = b → a = b ∨ step a + step b = 0 := by decide

theorem fixed_constant (g : G) (hg : g ≠ 1) (a : Dir) (t : List Dir)
    (hw : SelfAvoiding (a :: t)) (hf : (a :: t).map (turn g) = a :: t) :
    ∀ d ∈ a :: t, d = a := by
  induction t generalizing a with
  | nil => simp
  | cons b t ih =>
    obtain ⟨ha, ht⟩ := List.cons.inj hf
    have hb := (List.cons.inj ht).1
    have hab : a = b := (fixed_pair g a b hg ha hb).resolve_right (by
      intro hz
      exact hw [] [a,b] t rfl (by simp) (by simpa using hz))
    subst b
    simpa using ih a (avoid_tail hw) ht

theorem straight_avoids (k : ℕ) (d : Dir) : SelfAvoiding (List.replicate k d) := by
  intro a b c h hb hzero
  have he : b = List.replicate b.length d := List.eq_replicate_of_mem fun x hx =>
    List.eq_of_mem_replicate (h ▸ (by simp [hx] : x ∈ a ++ b ++ c))
  have hn : b.length ≠ 0 := by simpa using hb
  have hs : b.length • step d = 0 := by
    conv at hzero => lhs; rw [he]
    simpa using hzero
  exact (show step d ≠ 0 from (by decide : ∀ i : Dir, step i ≠ 0) d)
    ((smul_eq_zero.mp hs).resolve_left hn)

abbrev FixedDir (g : G) (allowAxial allowDiagonal : Bool) :=
  {d : Dir // turn g d = d ∧ (if axial d then allowAxial else allowDiagonal) = true}

def makeStraight {m n : ℕ} (g : G) (d : FixedDir g (n == 0) (m == 0)) :
    MulAction.fixedBy (Walk m n) g := by
  have hc := d.property.2
  let w : Walk m n := ⟨List.replicate (m+n) d.val, by simp, by
    rw [List.countP_replicate]
    cases h : axial d.val <;> simp_all, straight_avoids _ _⟩
  refine ⟨w, Subtype.ext ?_⟩
  change (List.replicate (m+n) d.val).map (turn g) = _
  simp [w, d.property.1]

theorem straight_bijective (m n : ℕ) (hk : m+n ≠ 0) (g : G) (hg : g ≠ 1) :
    Function.Bijective (makeStraight (m := m) (n := n) g) := by
  constructor
  · intro x y h
    have hl := congrArg (fun v : MulAction.fixedBy (Walk m n) g => v.val.val) h
    change List.replicate (m+n) x.val = List.replicate (m+n) y.val at hl
    exact Subtype.ext ((List.replicate_inj.mp hl).2.resolve_left hk)
  · rintro ⟨w, hw⟩
    have hf : w.val.map (turn g) = w.val := congrArg Subtype.val hw
    have hl := w.property.1
    have hc := w.property.2.1
    have ha := w.property.2.2
    cases he : w.val with
    | nil => exact (hk (he ▸ hl : ([] : List Dir).length = m+n).symm).elim
    | cons d t =>
      rw [he] at hf hl hc ha
      have hd := (List.cons.inj hf).1
      have hr := List.eq_replicate_iff.mpr ⟨hl, fixed_constant g hg d t ha hf⟩
      rw [hr, List.countP_replicate] at hc
      have hallowed : (if axial d then n == 0 else m == 0) = true := by
        cases h : axial d <;> simp_all
      refine ⟨⟨d, hd, hallowed⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact (he.trans hr).symm

def extra (allowAxial allowDiagonal : Bool) : ℕ :=
  ∑ g : G, if g = 1 then 0 else Fintype.card (FixedDir g allowAxial allowDiagonal)

set_option maxRecDepth 10000 in
theorem extra_count : ∀ a b : Bool,
    extra a b = (if a then 4 else 0) + (if b then 4 else 0) := by decide

theorem burnside (m n : ℕ) (hk : m+n ≠ 0) :
    Nat.card (Shapes m n) * 8 =
      Nat.card (Walk m n) + extra (n == 0) (m == 0) := by
  classical
  let : Fintype (Walk m n) := Fintype.ofFinite _
  let (g : G) : Fintype (MulAction.fixedBy (Walk m n) g) := Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel G (Walk m n))) := Fintype.ofFinite _
  have B := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Walk m n)
  rw [Nat.card_congr (shapeEquiv m n), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hG : Fintype.card G = 8 := by decide
  rw [← hG, ← B]
  have hfixed : ∀ g : G, Fintype.card (MulAction.fixedBy (Walk m n) g) =
      (if g = 1 then Fintype.card (Walk m n) else 0) +
      (if g = 1 then 0 else Fintype.card (FixedDir g (n == 0) (m == 0))) := by
    intro g
    by_cases hi : g = 1
    · subst g
      simp only [if_true, add_zero]
      exact Fintype.card_congr (Equiv.ofBijective Subtype.val
        ⟨Subtype.val_injective, fun w => ⟨⟨w, one_smul G w⟩, rfl⟩⟩)
    · simp only [if_neg hi, zero_add]
      exact (Fintype.card_congr (Equiv.ofBijective _ (straight_bijective m n hk g hi))).symm
  simp_rw [hfixed]
  rw [Finset.sum_add_distrib]
  simp [extra]

theorem empty_count : Nat.card (Shapes 0 0) = 1 := by
  let w : Walk 0 0 := ⟨[], rfl, rfl, by
    intro a b c h hb
    simp_all⟩
  have he (v : Walk 0 0) : v = w :=
    Subtype.ext (List.length_eq_zero_iff.mp v.property.1)
  let : Unique (Shapes 0 0) :=
    ⟨⟨Quot.mk _ w⟩, fun x => Quot.inductionOn x fun v => congrArg (Quot.mk _) (he v)⟩
  exact Nat.card_unique

end OMA.X_mo_52886

open OMA.S_mo_52886 OMA.X_mo_52886 in
theorem OMA.solution : type_of% @OMA.S_mo_52886.main := by
  intro m n
  by_cases hk : m+n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    simpa [hm, hn] using empty_count
  rw [if_neg hk]
  have h := burnside m n hk
  rw [extra_count] at h
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all <;> omega
