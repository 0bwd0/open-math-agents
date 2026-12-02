import OMAStatements.S_mo_53295
import Mathlib

namespace OMA.S_mo_53295

private lemma faceAdj_symm {s : ℕ} {a b : Cell s} (h : FaceAdj a b) : FaceAdj b a := by
  rcases h with ⟨h1 | h1, h2, h3⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩
  · exact Or.inl ⟨Or.inr h1, h2.symm, h3.symm⟩
  · exact Or.inl ⟨Or.inl h1, h2.symm, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, Or.inr h2, h3.symm⟩)
  · exact Or.inr (Or.inl ⟨h1.symm, Or.inl h2, h3.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inr h3⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inl h3⟩)

private def monoRel {s : ℕ} (col : Cell s → Bool) (a b : Cell s) : Prop :=
  Relation.ReflTransGen (fun u v => FaceAdj u v ∧ col u = col v) a b

private lemma monoRel_symm {s : ℕ} (col : Cell s → Bool) {a b : Cell s}
    (h : monoRel col a b) : monoRel col b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨faceAdj_symm hstep.1, hstep.2.symm⟩ ih

private def monoSetoid {s : ℕ} (col : Cell s → Bool) : Setoid (Cell s) where
  r := monoRel col
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
            fun h => monoRel_symm col h,
            fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩

private lemma monoRel_color {s : ℕ} (col : Cell s → Bool) {a b : Cell s}
    (h : monoRel col a b) : col a = col b := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.2

private def assemblyOfColor {s : ℕ} (col : Cell s → Bool) : Assembly s where
  piece := monoSetoid col
  color := col
  color_const := fun _ _ h => monoRel_color col h
  connected := fun a b h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ⟨hstep.1, Relation.ReflTransGen.single hstep⟩
  valid := fun a b hadj hnr hc => hnr (Relation.ReflTransGen.single ⟨hadj, hc⟩)

private def InPath {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k)) (r i : Fin k) (a : Cell (6 * k)) : Prop :=
  ((a.2.1 : ℕ) = 6 * r.1 ∧ (a.1 : ℕ) = 2 * i.1 ∧ (a.2.2 : ℕ) ≤ 2 * i.1 + 1) ∨
  ((a.2.1 : ℕ) = 6 * r.1 + 1 ∧ (a.1 : ℕ) = 2 * i.1 ∧ (a.2.2 : ℕ) = 2 * i.1 + 1) ∨
  ((a.2.1 : ℕ) = 6 * r.1 + 2 ∧ (a.2.2 : ℕ) = 2 * i.1 + 1 ∧
    min (2 * i.1) (2 * (σ r i).1) ≤ (a.1 : ℕ) ∧ (a.1 : ℕ) ≤ max (2 * i.1) (2 * (σ r i).1)) ∨
  ((a.2.1 : ℕ) = 6 * r.1 + 3 ∧ (a.1 : ℕ) = 2 * (σ r i).1 ∧ (a.2.2 : ℕ) = 2 * i.1 + 1) ∨
  ((a.2.1 : ℕ) = 6 * r.1 + 4 ∧ (a.1 : ℕ) = 2 * (σ r i).1 ∧ 2 * i.1 + 1 ≤ (a.2.2 : ℕ))

private lemma inPath_adj_eq {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k))
    {r₁ i₁ r₂ i₂ : Fin k} {a b : Cell (6 * k)}
    (ha : InPath σ r₁ i₁ a) (hb : InPath σ r₂ i₂ b) (hadj : FaceAdj a b) :
    r₁ = r₂ ∧ i₁ = i₂ := by
  have hy_bound : ∀ {r i : Fin k} {c : Cell (6 * k)}, InPath σ r i c →
      6 * r.1 ≤ (c.2.1 : ℕ) ∧ (c.2.1 : ℕ) ≤ 6 * r.1 + 4 := by
    intro r i c hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hr : r₁ = r₂ := by
    have h1 := hy_bound ha
    have h2 := hy_bound hb
    apply Fin.ext
    rcases hadj with ⟨_, hy, _⟩ | ⟨_, hy | hy, _⟩ | ⟨_, hy, _⟩
    · have : (a.2.1 : ℕ) = (b.2.1 : ℕ) := congrArg Fin.val hy
      omega
    · omega
    · omega
    · have : (a.2.1 : ℕ) = (b.2.1 : ℕ) := congrArg Fin.val hy
      omega
  subst hr
  refine ⟨rfl, ?_⟩
  have hsig : ∀ x y : Fin k, (σ r₁ x).1 = (σ r₁ y).1 → x = y := fun x y h =>
    (σ r₁).injective (Fin.ext h)
  rcases hadj with ⟨hx | hx, hy, hz⟩ | ⟨hx, hy | hy, hz⟩ | ⟨hx, hy, hz | hz⟩
  · have hy' : (a.2.1 : ℕ) = (b.2.1 : ℕ) := congrArg Fin.val hy
    have hz' : (a.2.2 : ℕ) = (b.2.2 : ℕ) := congrArg Fin.val hz
    rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    first | omega
  · have hy' : (a.2.1 : ℕ) = (b.2.1 : ℕ) := congrArg Fin.val hy
    have hz' : (a.2.2 : ℕ) = (b.2.2 : ℕ) := congrArg Fin.val hz
    rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    first | omega
  · have hx' : (a.1 : ℕ) = (b.1 : ℕ) := congrArg Fin.val hx
    have hz' : (a.2.2 : ℕ) = (b.2.2 : ℕ) := congrArg Fin.val hz
    rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    first | omega | exact Fin.ext (by omega) | exact hsig i₁ i₂ (by omega)
  · have hx' : (a.1 : ℕ) = (b.1 : ℕ) := congrArg Fin.val hx
    have hz' : (a.2.2 : ℕ) = (b.2.2 : ℕ) := congrArg Fin.val hz
    rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    first | omega | exact Fin.ext (by omega) | exact hsig i₁ i₂ (by omega)
  · have hx' : (a.1 : ℕ) = (b.1 : ℕ) := congrArg Fin.val hx
    have hy' : (a.2.1 : ℕ) = (b.2.1 : ℕ) := congrArg Fin.val hy
    rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    first | omega | exact Fin.ext (by omega) | exact hsig i₁ i₂ (by omega)
  · have hx' : (a.1 : ℕ) = (b.1 : ℕ) := congrArg Fin.val hx
    have hy' : (a.2.1 : ℕ) = (b.2.1 : ℕ) := congrArg Fin.val hy
    rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    first | omega | exact Fin.ext (by omega) | exact hsig i₁ i₂ (by omega)

private lemma inPath_eq {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k))
    {r₁ i₁ r₂ i₂ : Fin k} {a : Cell (6 * k)}
    (ha : InPath σ r₁ i₁ a) (hb : InPath σ r₂ i₂ a) :
    r₁ = r₂ ∧ i₁ = i₂ := by
  have hy_bound : ∀ {r i : Fin k}, InPath σ r i a →
      6 * r.1 ≤ (a.2.1 : ℕ) ∧ (a.2.1 : ℕ) ≤ 6 * r.1 + 4 := by
    intro r i hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hr : r₁ = r₂ := Fin.ext (by have := hy_bound ha; have := hy_bound hb; omega)
  subst hr
  refine ⟨rfl, ?_⟩
  have hsig : ∀ x y : Fin k, (σ r₁ x).1 = (σ r₁ y).1 → x = y := fun x y h =>
    (σ r₁).injective (Fin.ext h)
  rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
  rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
  first | omega | exact Fin.ext (by omega) | exact hsig i₁ i₂ (by omega)

private noncomputable def redCol {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k)) (a : Cell (6 * k)) : Bool :=
  @decide (∃ r i, InPath σ r i a) (Classical.propDecidable _)

private lemma redCol_eq_true {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k)) {a : Cell (6 * k)} :
    redCol σ a = true ↔ ∃ r i, InPath σ r i a := by
  simp [redCol]

private lemma monoRel_preserves_inPath {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k))
    {r i : Fin k} {a b : Cell (6 * k)}
    (ha : InPath σ r i a) (hrel : monoRel (redCol σ) a b) : InPath σ r i b := by
  induction hrel with
  | refl => exact ha
  | tail hprev hstep ih =>
    have hca : redCol σ _ = true := (redCol_eq_true σ).2 ⟨r, i, ih⟩
    have hcb : redCol σ _ = true := hstep.2.symm.trans hca
    obtain ⟨r', i', hb'⟩ := (redCol_eq_true σ).1 hcb
    obtain ⟨rfl, rfl⟩ := inPath_adj_eq σ ih hb' hstep.1
    exact hb'

private lemma monoRel_step_inPath {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k))
    {r i : Fin k} {a b : Cell (6 * k)}
    (ha : InPath σ r i a) (hb : InPath σ r i b) (hadj : FaceAdj a b) :
    monoRel (redCol σ) a b := by
  refine Relation.ReflTransGen.single ⟨hadj, ?_⟩
  rw [(redCol_eq_true σ).2 ⟨r, i, ha⟩, (redCol_eq_true σ).2 ⟨r, i, hb⟩]

private def mkCell {k : ℕ} (x y z : ℕ) (hx : x < 6 * k) (hy : y < 6 * k) (hz : z < 6 * k) :
    Cell (6 * k) :=
  (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩)

private lemma walk_z {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k)) (r i : Fin k)
    (x y : ℕ) (hx : x < 6 * k) (hy : y < 6 * k)
    {z₁ z₂ : ℕ} (hz₁ : z₁ ≤ z₂) (hz₂ : z₂ < 6 * k)
    (hpath : ∀ z, z₁ ≤ z → z ≤ z₂ → ∀ hz : z < 6 * k, InPath σ r i (mkCell x y z hx hy hz)) :
    monoRel (redCol σ) (mkCell x y z₁ hx hy (by omega)) (mkCell x y z₂ hx hy hz₂) := by
  induction z₂ with
  | zero =>
    have : z₁ = 0 := by omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    by_cases h : z₁ = m + 1
    · subst h; exact Relation.ReflTransGen.refl
    · have hm : z₁ ≤ m := by omega
      have h1 := ih hm (by omega) (fun z hza hzb hz => hpath z hza (by omega) hz)
      have h2 := monoRel_step_inPath σ (r := r) (i := i)
        (hpath m hm (by omega) (by omega))
        (hpath (m + 1) (by omega) le_rfl hz₂)
        (Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
      exact Relation.ReflTransGen.trans h1 h2

private lemma walk_x {k : ℕ} (σ : Fin k → Equiv.Perm (Fin k)) (r i : Fin k)
    (y z : ℕ) (hy : y < 6 * k) (hz : z < 6 * k)
    {x₁ x₂ : ℕ} (hx₁ : x₁ ≤ x₂) (hx₂ : x₂ < 6 * k)
    (hpath : ∀ x, x₁ ≤ x → x ≤ x₂ → ∀ hx : x < 6 * k, InPath σ r i (mkCell x y z hx hy hz)) :
    monoRel (redCol σ) (mkCell x₁ y z (by omega) hy hz) (mkCell x₂ y z hx₂ hy hz) := by
  induction x₂ with
  | zero =>
    have : x₁ = 0 := by omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    by_cases h : x₁ = m + 1
    · subst h; exact Relation.ReflTransGen.refl
    · have hm : x₁ ≤ m := by omega
      have h1 := ih hm (by omega) (fun x hxa hxb hx => hpath x hxa (by omega) hx)
      have h2 := monoRel_step_inPath σ (r := r) (i := i)
        (hpath m hm (by omega) (by omega))
        (hpath (m + 1) (by omega) le_rfl hx₂)
        (Or.inl ⟨Or.inl rfl, rfl, rfl⟩)
      exact Relation.ReflTransGen.trans h1 h2

private def botCell {k : ℕ} (hk : 0 < k) (r i : Fin k) : Boundary (6 * k) :=
  ⟨mkCell (2 * i.1) (6 * r.1) 0 (by omega) (by omega) (by omega),
   Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

private def topCell {k : ℕ} (hk : 0 < k) (r j : Fin k) : Boundary (6 * k) :=
  ⟨mkCell (2 * j.1) (6 * r.1 + 4) (6 * k - 1) (by omega) (by omega) (by omega),
   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [mkCell]; omega)))))⟩

private lemma bot_top_connected {k : ℕ} (hk : 0 < k) (σ : Fin k → Equiv.Perm (Fin k))
    (r i : Fin k) :
    monoRel (redCol σ) (botCell hk r i).1 (topCell hk r (σ r i)).1 := by
  set x1 := 2 * i.1
  set x2 := 2 * (σ r i).1
  set z0 := 2 * i.1 + 1
  set y0 := 6 * r.1
  have hx1 : x1 < 6 * k := by omega
  have hx2 : x2 < 6 * k := by omega
  have hz0 : z0 < 6 * k := by omega
  have hy0 : y0 < 6 * k := by omega
  have hy1 : y0 + 1 < 6 * k := by omega
  have hy2 : y0 + 2 < 6 * k := by omega
  have hy3 : y0 + 3 < 6 * k := by omega
  have hy4 : y0 + 4 < 6 * k := by omega
  have htop : 6 * k - 1 < 6 * k := by omega
  have p0 : InPath σ r i (mkCell x1 y0 z0 hx1 hy0 hz0) := Or.inl ⟨rfl, rfl, le_rfl⟩
  have p1 : InPath σ r i (mkCell x1 (y0 + 1) z0 hx1 hy1 hz0) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have p2a : InPath σ r i (mkCell x1 (y0 + 2) z0 hx1 hy2 hz0) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, min_le_left _ _, le_max_left _ _⟩))
  have p2b : InPath σ r i (mkCell x2 (y0 + 2) z0 hx2 hy2 hz0) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, min_le_right _ _, le_max_right _ _⟩))
  have p3 : InPath σ r i (mkCell x2 (y0 + 3) z0 hx2 hy3 hz0) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have p4 : InPath σ r i (mkCell x2 (y0 + 4) z0 hx2 hy4 hz0) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩)))
  have s1 : monoRel (redCol σ) (botCell hk r i).1 (mkCell x1 y0 z0 hx1 hy0 hz0) :=
    walk_z σ r i x1 y0 hx1 hy0 (Nat.zero_le z0) hz0 (fun z _ hzb _ => Or.inl ⟨rfl, rfl, hzb⟩)
  have s2 : monoRel (redCol σ) (mkCell x1 y0 z0 hx1 hy0 hz0) (mkCell x1 (y0 + 1) z0 hx1 hy1 hz0) :=
    monoRel_step_inPath σ p0 p1 (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩))
  have s3 : monoRel (redCol σ) (mkCell x1 (y0 + 1) z0 hx1 hy1 hz0) (mkCell x1 (y0 + 2) z0 hx1 hy2 hz0) :=
    monoRel_step_inPath σ p1 p2a (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩))
  have s4 : monoRel (redCol σ) (mkCell x1 (y0 + 2) z0 hx1 hy2 hz0) (mkCell x2 (y0 + 2) z0 hx2 hy2 hz0) := by
    by_cases hle : x1 ≤ x2
    · exact walk_x σ r i (y0 + 2) z0 hy2 hz0 hle hx2
        (fun x hxa hxb _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp only [mkCell]; omega, by simp only [mkCell]; omega⟩)))
    · exact monoRel_symm (redCol σ) (walk_x σ r i (y0 + 2) z0 hy2 hz0 (by omega) hx1
        (fun x hxa hxb _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp only [mkCell]; omega, by simp only [mkCell]; omega⟩))))
  have s5 : monoRel (redCol σ) (mkCell x2 (y0 + 2) z0 hx2 hy2 hz0) (mkCell x2 (y0 + 3) z0 hx2 hy3 hz0) :=
    monoRel_step_inPath σ p2b p3 (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩))
  have s6 : monoRel (redCol σ) (mkCell x2 (y0 + 3) z0 hx2 hy3 hz0) (mkCell x2 (y0 + 4) z0 hx2 hy4 hz0) :=
    monoRel_step_inPath σ p3 p4 (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩))
  have s7 : monoRel (redCol σ) (mkCell x2 (y0 + 4) z0 hx2 hy4 hz0) (topCell hk r (σ r i)).1 :=
    walk_z σ r i x2 (y0 + 4) hx2 hy4 (by omega) htop
      (fun z hza _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hza⟩))))
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

private lemma map_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun σ : Fin k → Equiv.Perm (Fin k) =>
      boundaryPartition (assemblyOfColor (redCol σ))) := by
  intro σ₁ σ₂ h
  dsimp only at h
  funext r
  ext i
  have hrel1 : (boundaryPartition (assemblyOfColor (redCol σ₁))).r
      (botCell hk r i) (topCell hk r (σ₁ r i)) := bot_top_connected hk σ₁ r i
  rw [h] at hrel1
  have hbot : InPath σ₂ r i (botCell hk r i).1 := Or.inl ⟨rfl, rfl, Nat.zero_le _⟩
  have htop_in : InPath σ₂ r i (topCell hk r (σ₁ r i)).1 :=
    monoRel_preserves_inPath σ₂ hbot hrel1
  have htop2 : InPath σ₂ r ((σ₂ r).symm (σ₁ r i)) (topCell hk r (σ₁ r i)).1 := by
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, by simp [topCell, mkCell]; omega⟩)))
    simp [topCell, mkCell]
  obtain ⟨_, hi⟩ := inPath_eq σ₂ htop_in htop2
  have := congrArg (σ₂ r) hi
  exact congrArg Fin.val (by simpa using this.symm)

private lemma c_lower_bound {k : ℕ} (hk : 0 < k) : (Nat.factorial k) ^ k ≤ c (6 * k) := by
  have hcard : Fintype.card (Fin k → Equiv.Perm (Fin k)) = (Nat.factorial k) ^ k := by
    simp [Fintype.card_perm]
  rw [← hcard, c]
  have hsub : Set.range (fun σ : Fin k → Equiv.Perm (Fin k) =>
      boundaryPartition (assemblyOfColor (redCol σ))) ⊆
      Set.range (boundaryPartition (s := 6 * k)) := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨assemblyOfColor (redCol σ), rfl⟩
  have hfin_setoid : Finite (Setoid (Boundary (6 * k))) :=
    Finite.of_injective (fun s : Setoid (Boundary (6 * k)) => s.r)
      (fun _ _ h => Setoid.ext (fun a b => iff_of_eq (congrFun (congrFun h a) b)))
  have hfin : (Set.range (boundaryPartition (s := 6 * k))).Finite := Set.toFinite _
  calc Fintype.card (Fin k → Equiv.Perm (Fin k))
      = Nat.card (Fin k → Equiv.Perm (Fin k)) := (Nat.card_eq_fintype_card).symm
    _ = Set.ncard (Set.range (fun σ : Fin k → Equiv.Perm (Fin k) =>
          boundaryPartition (assemblyOfColor (redCol σ)))) :=
        (Set.ncard_range_of_injective (map_injective hk)).symm
    _ ≤ Set.ncard (Set.range (boundaryPartition (s := 6 * k))) :=
        Set.ncard_le_ncard hsub hfin

private lemma pow_le_factorial_two_mul (n : ℕ) : n ^ n ≤ Nat.factorial (2 * n) := by
  have h1 : n ^ n = ∏ _i ∈ Finset.range n, n := by simp
  have h2 : ∏ i ∈ Finset.range n, (n + 1 + i) ≤ Nat.factorial (2 * n) := by
    have hmul : Nat.factorial n * ∏ i ∈ Finset.range n, (n + 1 + i) = Nat.factorial (2 * n) := by
      clear h1
      have : ∀ m : ℕ, Nat.factorial n * ∏ i ∈ Finset.range m, (n + 1 + i) = Nat.factorial (n + m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc,
              Nat.factorial_succ, mul_comm]
          ring_nf
      simpa [two_mul] using this n
    calc ∏ i ∈ Finset.range n, (n + 1 + i)
        ≤ Nat.factorial n * ∏ i ∈ Finset.range n, (n + 1 + i) :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
      _ = Nat.factorial (2 * n) := hmul
  calc n ^ n = ∏ _i ∈ Finset.range n, n := h1
    _ ≤ ∏ i ∈ Finset.range n, (n + 1 + i) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun i _ => by omega)
    _ ≤ Nat.factorial (2 * n) := h2

theorem w_disproof : ¬ (∃ M : ℕ, ∀ s : ℕ, c s ≤ M ^ (s ^ 2)) := by
  rintro ⟨M, hM⟩
  set n := M ^ 72 + 1
  have hn : 0 < n := Nat.succ_pos _
  have h1 : (Nat.factorial (2 * n)) ^ (2 * n) ≤ c (6 * (2 * n)) := c_lower_bound (by omega)
  have h2 : c (6 * (2 * n)) ≤ M ^ ((6 * (2 * n)) ^ 2) := hM (6 * (2 * n))
  have h3 : n ^ (2 * n ^ 2) ≤ (Nat.factorial (2 * n)) ^ (2 * n) := by
    calc n ^ (2 * n ^ 2)
        = (n ^ n) ^ (2 * n) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (Nat.factorial (2 * n)) ^ (2 * n) := Nat.pow_le_pow_left (pow_le_factorial_two_mul n) _
  have h4 : M ^ ((6 * (2 * n)) ^ 2) < n ^ (2 * n ^ 2) := by
    have hlt : M ^ 72 < n := Nat.lt_succ_self _
    have hpos : 0 < 2 * n ^ 2 := by positivity
    calc M ^ ((6 * (2 * n)) ^ 2)
        = (M ^ 72) ^ (2 * n ^ 2) := by rw [← pow_mul]; congr 1; ring
      _ < n ^ (2 * n ^ 2) := Nat.pow_lt_pow_left hlt hpos.ne'
  omega

end OMA.S_mo_53295

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53295.main) := OMA.S_mo_53295.w_disproof
