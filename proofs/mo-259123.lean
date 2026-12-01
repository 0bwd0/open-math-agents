import OMAStatements.S_mo_259123

namespace OMA.X_mo_259123

open OMA.S_mo_259123

variable {X Y M : Type*} [AddCommGroup M]

private lemma dmap (f : X → Y) (c : List Y → M) (l : List X) :
    differential l (pull f c) = differential (l.map f) c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    change c (l.map f) - differential l (pull f (fun z => c (f x::z))) =
      c (l.map f) - differential (l.map f) (fun z => c (f x::z))
    rw [ih]

private lemma dsub (l : List X) (c d : List X → M) :
    differential l (fun z => c z - d z) = differential l c - differential l d := by
  induction l generalizing c d with
  | nil => simp [differential]
  | cons x l ih =>
    simp only [differential,ih]
    abel

private def prism (f g : X → Y) : List X → (List Y → M) → M
  | [], _ => 0
  | x::xs, c => c (f x::g x::xs.map g) - prism f g xs (fun l => c (f x::l))

private lemma psub (f g : X → Y) (l : List X) (c d : List Y → M) :
    prism f g l (fun z => c z - d z) = prism f g l c - prism f g l d := by
  induction l generalizing c d with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [prism,ih]
    abel

private lemma prism_identity (f g : X → Y) (l : List X) (c : List Y → M) :
    differential l (fun z => prism f g z c) + prism f g l (fun z => differential z c) =
      c (l.map g) - c (l.map f) := by
  induction l generalizing c with
  | nil => simp [differential,prism]
  | cons x l ih =>
    let cf (z : List Y) := c (f x::z)
    let cfg (z : List Y) := cf (g x::z)
    calc
      _ = c (g x::l.map g) - cf (l.map g) +
          (differential l (fun z => prism f g z cf) +
            prism f g l (fun z => differential z cf)) := by
        simp only [differential,prism]
        rw [dsub,psub]
        change _ - (differential l (pull g cfg) - _) +
          (_ - (_ - differential (l.map g) cfg) - (_ - _)) = _
        rw [dmap]
        abel
      _ = _ := by rw [ih]; simp only [cf,List.map_cons]; abel

private lemma pvanish (f g : X → Y) (l : List X) (c : List Y → M)
    (hc : ∀ z : List Y, z.length = l.length + 1 → c z = 0) : prism f g l c = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [prism,hc _ (by simp),ih (fun z => c (f x::z))]
    · simp
    · intro z hz
      exact hc _ (by simp [hz])

private lemma peq (f g : X → Y) (s : X → X) (t : Y → Y) (P : M →+ M)
    (hf : ∀ x, f (s x) = t (f x)) (hg : ∀ x, g (s x) = t (g x))
    (l : List X) (c d : List Y → M) (hc : ∀ z, d (z.map t) = P (c z)) :
    prism f g (l.map s) d = P (prism f g l c) := by
  induction l generalizing c d with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [List.map_cons,prism,map_sub]
    congr 1
    · simpa [List.map_map,Function.comp_def,hf,hg] using hc (f x::g x::l.map g)
    · apply ih
      intro z
      simpa [hf] using hc (f x::z)

private lemma retract {G : Type*} [Group G] (H : Subgroup G) :
    ∃ r : G → H, (∀ h : H, r h.val = h) ∧ ∀ (h : H) x, r (h.val*x) = h*r x := by
  classical
  let q (x : G) : G ⧸ H := (x⁻¹ : G)
  have hrep (x : G) : x * (q x).out ∈ H := by
    have h : ((x⁻¹ : G) : G ⧸ H) = ((q x).out : G) := (Quotient.out_eq (q x)).symm
    simpa using (QuotientGroup.eq.mp h)
  let u (x : G) : H := ⟨x * (q x).out,hrep x⟩
  have hq (h : H) (x : G) : q (h.val*x) = q x := by
    apply QuotientGroup.eq.mpr
    simp [mul_assoc]
  have hu (h : H) (x : G) : u (h.val*x) = h*u x := by
    apply Subtype.ext
    change h.val*x * (q (h.val*x)).out = h.val * (x * (q x).out)
    rw [hq,mul_assoc]
  refine ⟨fun x => u x * (u 1)⁻¹,?_,?_⟩
  · intro h
    simpa using congrArg (fun z : H => z * (u 1)⁻¹) (hu h 1)
  · intro h x
    change u (h.val*x) * (u 1)⁻¹ = _
    rw [hu,mul_assoc]

private lemma cycmap {H K J : Type*} [Group H] [Group K] [Group J] (A : Rep ℤ H)
    {i : H →* K} {j : H →* J} (f : J → K) (hf : ∀ h x, f (j h*x) = i h*f x)
    {n : ℕ} {c : List K → A} (hc : cocycle A i n c) : cocycle A j n (pull f c) := by
  obtain ⟨⟨h0,hs⟩,he,hd⟩ := hc
  refine ⟨⟨h0,fun l hl => hs _ (by simpa using hl)⟩,?_,fun l => (dmap f c l).trans (hd _)⟩
  intro h l
  simpa [pull,List.map_map,Function.comp_def,hf] using he h (l.map f)

end OMA.X_mo_259123

open OMA.S_mo_259123 OMA.X_mo_259123 in
theorem OMA.solution : type_of% @OMA.S_mo_259123.main := by
  intro G _ H A
  refine ⟨?_,?_,?_⟩
  · intro c hc l
    refine ⟨⟨coefficient c l,?_⟩,rfl⟩
    intro h x
    simpa [coefficient,List.map_map,Function.comp_def,mul_assoc] using
      hc h (l.map (fun y => x*y))
  · intro F h l x
    have hh := congrArg (fun z : Rep.coind H.subtype A => z.val 1) (h x l)
    change (F (l.map (fun t => x*t))).val 1 = (F l).val (1*x) at hh
    simpa only [coefficient,one_mul] using hh
  · obtain ⟨r,hr,he⟩ := retract H
    refine ⟨r,hr,he,fun c l => dmap _ c l,fun c l => dmap _ c l,?_⟩
    intro n
    constructor
    · intro c hc
      refine ⟨cycmap A r he hc,?_⟩
      funext l
      have hcomp : r ∘ H.subtype = id := funext hr
      change c ((l.map H.subtype).map r) = c l
      rw [List.map_map,hcomp,List.map_id]
    · intro c hc
      let f (x : G) := (r x).val
      let b (l : List G) := prism f id l c
      refine ⟨cycmap A H.subtype (fun _ _ => rfl) hc,b,⟨rfl,?_⟩,?_,?_⟩
      · intro l hl
        apply pvanish
        intro z hz
        apply hc.1.2
        omega
      · intro h l
        apply peq f id (fun x => h.val*x) (fun x => h.val*x) (A.ρ h).toAddMonoidHom
        · intro x
          change (r (h.val*x)).val = _
          rw [he]
          rfl
        · intro x
          rfl
        · exact hc.2.1 h
      · intro l
        have hz : prism f id l (fun z => differential z c) = 0 :=
          pvanish _ _ _ _ (fun z _ => hc.2.2 z)
        have hh := prism_identity f id l c
        rw [hz,add_zero] at hh
        simpa [b,f,pull,List.map_map,Function.comp_def] using hh.symm

