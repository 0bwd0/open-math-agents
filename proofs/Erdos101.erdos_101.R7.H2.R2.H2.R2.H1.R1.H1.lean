import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1
import Mathlib

/-! Four-colouring averaging: a fixed fraction of an indexed family of ordered quadruples survives. -/

namespace OMA.CW2

open scoped Classical

/-- Number of colourings `A → Fin 4` agreeing with a pattern. -/
theorem card_agree (A : Type) [Fintype A] [DecidableEq A] (R : Finset A) (σ : A → Fin 4) :
    (Finset.univ.filter (fun c : A → Fin 4 => ∀ x ∈ R, c x = σ x)).card
      = 4 ^ (Fintype.card A - R.card) := by
  classical
  rw [← Fintype.card_subtype (fun c : A → Fin 4 => ∀ x ∈ R, c x = σ x)]
  let e : {c : A → Fin 4 // ∀ x ∈ R, c x = σ x} ≃ ({x : A // x ∉ R} → Fin 4) :=
  { toFun := fun (c : {c : A → Fin 4 // ∀ x ∈ R, c x = σ x}) (y : {x : A // x ∉ R}) => c.1 y.1
    invFun := fun (f : {x : A // x ∉ R} → Fin 4) =>
      (⟨fun x => if h : x ∈ R then σ x else f ⟨x, h⟩, by
        intro x hx
        simp [hx]⟩ : {c : A → Fin 4 // ∀ x ∈ R, c x = σ x})
    left_inv := by
      intro c
      apply Subtype.ext
      funext x
      by_cases h : x ∈ R
      · simp only [h, ↓reduceDIte]
        exact (c.2 x h).symm
      · simp only [dif_neg h]
    right_inv := by
      intro f
      funext y
      simp only [y.2, ↓reduceDIte] }
  rw [Fintype.card_congr e, Fintype.card_fun]
  have hsub : Fintype.card {x : A // x ∉ R} = Fintype.card A - R.card := by
    rw [Fintype.card_subtype]
    have hflt : (Finset.univ.filter (fun x => x ∉ R)) = (Finset.univ : Finset A) \ R := by
      ext x
      simp [Finset.mem_sdiff]
    rw [hflt, Finset.card_sdiff, Finset.card_univ]
    have hint : R ∩ (Finset.univ : Finset A) = R := by
      ext x
      simp
    rw [hint]
  rw [hsub, Fintype.card_fin]

/-- **Averaging over four-colourings.**  For a finite family `F` of lines, each carrying four
distinct points `q L 0 … q L 3`, some colouring `c` of the plane satisfies `c (q L i) = i` for
all `i` on at least `|F| / 256` of the lines. -/
theorem colorful (F : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hInj : ∀ L ∈ F, Function.Injective (q L)) :
    ∃ (c : EuclideanSpace ℝ (Fin 2) → Fin 4)
      (G : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      G ⊆ F ∧ F.card ≤ 256 * G.card ∧ ∀ L ∈ G, ∀ i : Fin 4, c (q L i) = i := by
  classical
  rcases Finset.eq_empty_or_nonempty F with rfl | hF
  · exact ⟨fun _ => 0, ∅, Finset.empty_subset _, by simp⟩
  -- the finite point set used
  set V : Finset (EuclideanSpace ℝ (Fin 2)) :=
    F.biUnion (fun L => Finset.univ.image (q L)) with hVdef
  have hmem : ∀ L ∈ F, ∀ i : Fin 4, q L i ∈ V := by
    intro L hL i
    rw [hVdef]
    exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  -- the four selected points of a line, as elements of the finite type of used points
  set pt : {L // L ∈ F} → Fin 4 → {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} :=
    fun L i => ⟨q L.1 i, hmem L.1 L.2 i⟩ with hptdef
  have hptinj : ∀ L : {L // L ∈ F}, Function.Injective (pt L) := by
    intro L i j hij
    have hv : q L.1 i = q L.1 j := by
      have := congrArg (fun x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} => x.1) hij
      simpa [hptdef] using this
    exact hInj L.1 L.2 hv
  set R : {L // L ∈ F} → Finset {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} :=
    fun L => Finset.univ.image (pt L) with hRdef
  have hR4 : ∀ L, (R L).card = 4 := by
    intro L
    rw [hRdef, Finset.card_image_of_injective _ (hptinj L), Finset.card_univ, Fintype.card_fin]
  -- the pattern: point `pt L i` must get colour `i`
  set sig : {L // L ∈ F} → {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4 :=
    fun L x => if h : ∃ i : Fin 4, pt L i = x then Classical.choose h else 0 with hsigdef
  have hsig : ∀ (L : {L // L ∈ F}) (i : Fin 4), sig L (pt L i) = i := by
    intro L i
    have hex : ∃ j : Fin 4, pt L j = pt L i := ⟨i, rfl⟩
    show (if h : ∃ j : Fin 4, pt L j = pt L i then Classical.choose h else 0) = i
    rw [dif_pos hex]
    exact hptinj L (Classical.choose_spec hex)
  set Agree : {L // L ∈ F} → Finset ({x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4) :=
    fun L => Finset.univ.filter (fun c => ∀ x ∈ R L, c x = sig L x) with hAgreedef
  have hAgreecard : ∀ L : {L // L ∈ F},
      (Agree L).card = 4 ^ (Fintype.card {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} - 4) := by
    intro L
    rw [hAgreedef, card_agree, hR4 L]
  have hAgree_eq : ∀ L : {L // L ∈ F},
      Agree L = Finset.univ.filter (fun c => ∀ i : Fin 4, c (pt L i) = i) := by
    intro L
    ext c
    simp only [hAgreedef, Finset.mem_filter, Finset.mem_univ, true_and, hRdef]
    constructor
    · intro h i
      have h1 : c (pt L i) = sig L (pt L i) :=
        h (pt L i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rwa [hsig L i] at h1
    · intro h x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hsig L i]
      exact h i
  -- double counting over (colouring, line)
  set n : ℕ := Fintype.card {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} with hndef
  have hkey : (Finset.univ.sum (fun c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4 =>
      (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card))
      = F.card * 4 ^ (n - 4) := by
    have hstep : ∀ c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4,
        (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card
          = ∑ L ∈ F.attach, (if (∀ i : Fin 4, c (pt L i) = i) then 1 else 0) := by
      intro c
      rw [Finset.card_filter]
    simp only [hstep]
    rw [Finset.sum_comm]
    rw [show (∑ L ∈ F.attach, ∑ c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4,
          (if (∀ i : Fin 4, c (pt L i) = i) then 1 else 0))
        = ∑ L ∈ F.attach, (Agree L).card from
      Finset.sum_congr rfl (fun L _ => by
        rw [← Finset.card_filter, ← hAgree_eq L])]
    rw [show (∑ L ∈ F.attach, (Agree L).card)
        = ∑ L ∈ F.attach, 4 ^ (n - 4) from Finset.sum_congr rfl (fun L _ => hAgreecard L)]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_attach, hndef]
  -- arithmetic pigeonhole, over colourings of the finite point set
  have hn4 : 4 ≤ n := by
    obtain ⟨L0, hL0⟩ := hF
    have hsub : (R ⟨L0, hL0⟩) ⊆ (Finset.univ : Finset {x : EuclideanSpace ℝ (Fin 2) // x ∈ V}) :=
      Finset.subset_univ _
    have := Finset.card_le_card hsub
    rw [hR4 ⟨L0, hL0⟩] at this
    simpa [hndef, Finset.card_univ] using this
  have hp256 : 256 * 4 ^ (n - 4) = 4 ^ n := by
    have hn : n = 4 + (n - 4) := by omega
    conv_rhs => rw [hn]
    rw [pow_add]
    norm_num
  have hcolcards : Fintype.card ({x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4) = 4 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, hndef]
  have hnonempty : 0 < F.card := Finset.card_pos.mpr hF
  have hgood : ∃ c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4,
      F.card ≤ 256 * (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4,
        256 * (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card ≤ F.card - 1 := by
      intro c
      have hlt := hcon c
      omega
    have hsum1 : (Finset.univ.sum (fun c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4 =>
        256 * (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card))
        ≤ 4 ^ n * (F.card - 1) := by
      calc (Finset.univ.sum (fun c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4 =>
          256 * (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card))
          ≤ Finset.univ.sum (fun _ : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4 =>
              (F.card - 1)) := Finset.sum_le_sum (fun c _ => hle c)
        _ = 4 ^ n * (F.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hcolcards]
    have hsum2 : (Finset.univ.sum (fun c : {x : EuclideanSpace ℝ (Fin 2) // x ∈ V} → Fin 4 =>
        256 * (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).card))
        = F.card * 4 ^ n := by
      rw [← Finset.mul_sum, hkey]
      calc 256 * (F.card * 4 ^ (n - 4)) = F.card * (256 * 4 ^ (n - 4)) := by ring
        _ = F.card * 4 ^ n := by rw [hp256]
    rw [hsum2] at hsum1
    have h4n : 0 < 4 ^ n := pow_pos (by norm_num) n
    have hle2 : 4 ^ n * F.card ≤ 4 ^ n * (F.card - 1) := by
      calc 4 ^ n * F.card = F.card * 4 ^ n := by ring
        _ ≤ 4 ^ n * (F.card - 1) := hsum1
    have := Nat.le_of_mul_le_mul_left hle2 h4n
    omega
  obtain ⟨c, hc⟩ := hgood
  refine ⟨fun p => if h : p ∈ V then c ⟨p, h⟩ else 0,
    (F.attach.filter (fun L => ∀ i : Fin 4, c (pt L i) = i)).image Subtype.val, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨L', -, rfl⟩ := Finset.mem_image.mp hL
    exact L'.2
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hc
  · intro L hL i
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
    have hp : ∀ j : Fin 4, c (pt L' j) = j := (Finset.mem_filter.mp hL').2
    have : (pt L' i).1 ∈ V := (pt L' i).2
    show (if h : q L' i ∈ V then c ⟨q L' i, h⟩ else 0) = i
    rw [dif_pos (hmem L' L'.2 i)]
    exact hp i

end OMA.CW2

/-- **Step `Erdos101.erdos_101.R7.H2.R2.H2.R2.H1.R1.H1`, proved.**  Averaging over the
`4 ^ |V|` four-colourings of the finite set `V` of points used by the family: for each line the
`4 ^ (|V| - 4)` colourings that reproduce the prescribed pattern `q L i ↦ i` on its four points
form a `1 / 256` fraction of all colourings, so double counting gives a colouring that works on
at least `|F| / 256` of the lines. -/
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1.H1 :=
  fun F q hInj => OMA.CW2.colorful F q hInj
