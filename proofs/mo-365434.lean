import OMAStatements.S_mo_365434
import Mathlib
open OMA.S_mo_365434
universe u
private theorem evalFix {S A G : Type u} {ar : S → ℕ} [Group G] [MulAction G A] (a : Alg S ar A) (ha : ∀ g : G, Hom a a (g • ·)) (v : ℕ → Fix G A) (t : Term S ar) : (eval (fixedAlg a ha) v t).val = eval a (fun i => (v i).val) t := by
  induction t with
  | var => rfl
  | app s t ih => exact congrArg (a.op s) (funext ih)

theorem OMA.solution : type_of% @OMA.S_mo_365434.main := by
  classical
  intro S _ ar E A G _ _ _ _ a hE ha n _ x hx gen ⟨w, wx, wo⟩ _
  have eqv (g : G) : ∀ z : A, w (g • z) = (w z).map (g • ·) := by
    apply gen
    · intro i
      rw [← hx, wx, wx]; rfl
    · intro s v ih
      have h : g • a.op s v = a.op s (fun i => g • v i) := ha g s v
      rw [h, wo, wo, List.map_flatten, List.map_ofFn]
      exact congrArg List.flatten (congrArg List.ofFn (funext ih))
  have letters (z : Fix G A) (i : Fin n) (hi : i ∈ w z) (g : G) : g • i = i := by
    have h := eqv g z.val
    rw [z.property g] at h
    have hm : (w z.val).map (g • ·) = (w z.val).map id := by simpa using h.symm
    exact List.map_eq_map_iff.mp hm i hi
  have fg : Generates (fixedAlg a ha) (fixedGen x hx) := by
    intro P hb hc z
    have aux : ∀ b : A, (∀ i ∈ w b, ∀ g : G, g • i = i) → ∃ q : Fix G A, q.val = b ∧ P q := by
      apply gen
      · intro i hi
        have h : ∀ g : G, g • i = i := hi i (by simp [wx])
        exact ⟨fixedGen x hx ⟨i,h⟩, rfl, hb ⟨i,h⟩⟩
      · intro s v ih h
        have each (j : Fin (ar s)) := ih j (fun i hi => h i (by rw [wo]; exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩,hi⟩))
        choose q eq hq using each
        exact ⟨(fixedAlg a ha).op s q, congrArg (a.op s) (funext eq), hc s q hq⟩
    obtain ⟨q,h,p⟩ := aux z (letters z)
    exact (Subtype.ext h : q = z) ▸ p
  refine ⟨fg, fun fr => ⟨?_, fg, ?_⟩⟩
  · intro e he v
    apply Subtype.ext
    rw [evalFix, evalFix, hE e he]
  · intro B inst b hB y
    let y' : Fin n → B := fun i => if h : ∀ g : G, g • i = i then y ⟨i,h⟩ else Classical.choice inst
    obtain ⟨f,⟨hf,hy⟩,_⟩ := fr.2.2 B b hB y'
    let r : Fix G A → B := fun z => f z.val
    have hr : Hom (fixedAlg a ha) b r := fun s v => hf s (fun i => (v i).val)
    have hry (i : Fix G (Fin n)) : r (fixedGen x hx i) = y i := by
      change f (x i.val) = y i
      simpa [y',i.property] using hy i.val
    refine ⟨r, ⟨hr,hry⟩, ?_⟩
    intro k hk
    apply funext
    apply fg
    · intro i; rw [hk.2, hry]
    · intro s v ih
      rw [hk.1 s v, hr s v]
      exact congrArg (b.op s) (funext ih)
