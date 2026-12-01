import OMAStatements.S_mo_228526
import Mathlib
open OMA.S_mo_228526

private abbrev L := Multiplicative (ℤ × ℤ)
private abbrev a : L := Multiplicative.ofAdd (1,0)
private abbrev b : L := Multiplicative.ofAdd (0,1)
private noncomputable def squareGauge (x : L) : Circle := if x = a then -1 else 1
private def word : List L := [a,b,a⁻¹,b⁻¹]
private theorem phase_formula {G : Type*} [Group G] (r : G → Circle) (x : G) (w : List G) :
    loopPhase (fun g h => r g * r h / r (g*h)) x w = r x * (w.map r).prod / r (x * w.prod) := by
  induction w generalizing x with
  | nil => simp [loopPhase]
  | cons g w ih =>
    simp only [loopPhase, List.map_cons, List.prod_cons]
    rw [ih]
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228526.main) := by
  intro claim
  let i : Circle →* L × Circle := (1 : Circle →* L).prod (MonoidHom.id Circle)
  let p := MonoidHom.fst L Circle
  obtain ⟨hol,H⟩ := claim L (L × Circle) i p (fun x y h => congrArg Prod.snd h)
    (fun x => ⟨(x,1),rfl⟩) (by
      ext x
      change (∃ y, (1,y) = x) ↔ x.1 = 1
      constructor
      · rintro ⟨y,rfl⟩; rfl
      · intro h; exact ⟨x.2, Prod.ext h.symm rfl⟩) (fun _ _ => Commute.all _ _)
  have closed : word.prod = 1 := by simp [word, mul_comm]
  have evalPhase (r : L → Circle) (hr : r 1 = 1) : hol word = (word.map r).prod := by
    have h := H (fun x => (x,r x)) (fun x y => r x * r y / r (x*y))
      (Prod.ext rfl hr) (fun _ => rfl) (by
        intro x y
        apply Prod.ext
        · change x*y = 1*(x*y); simp
        · change r x * r y = (r x * r y / r (x*y)) * r (x*y); simp) word closed
    simpa [phase_formula, closed, hr] using h
  have hn : (1 : L) ≠ a := by decide
  have hb : b ≠ a := by decide
  have ha' : a⁻¹ ≠ a := by decide
  have hb' : b⁻¹ ≠ a := by decide
  have h1 := evalPhase (fun _ => 1) rfl
  have h2 := evalPhase squareGauge (by simp [squareGauge, hn])
  have he : (1 : Circle) = -1 := by simpa [word, squareGauge, hb, ha', hb'] using h1.symm.trans h2
  have := congrArg (fun z : Circle => (z : ℂ)) he
  norm_num [Circle.coe_neg, Circle.coe_one] at this
