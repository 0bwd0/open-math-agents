import OMAStatements.S_mo_273748
import Mathlib

open OMA.S_mo_273748
namespace OMA.CountProof
variable {N A : Type} [CommGroup N] [CommGroup A]
private def model (_u : A → N → A → N) := N × A
private noncomputable def modelGroup (u : A → N → A → N) (h : good u) : Group (model u) := by
  classical
  exact { mul := table u, one := (1 : N × A), inv := fun x => (h.2.2.2 x).choose,
          mul_assoc := h.2.2.1, one_mul := fun x => by
            change table u (1,1) x = x
            apply Prod.ext
            · simp [table,h.1]
            · simp [table]
          mul_one := fun x => by
            change table u x (1,1) = x
            apply Prod.ext
            · simp [table,h.2.1]
            · simp [table]
          inv_mul_cancel := fun x => (h.2.2.2 x).choose_spec }
private theorem extModel (u : A → N → A → N) (h : good u) : letI := modelGroup u h; extension N A (model u) := by
  letI := modelGroup u h
  let i : N →* model u := { toFun := fun n => (n,1), map_one' := rfl, map_mul' := fun x y => by change (x*y,(1:A)) = table u (x,1) (y,1); simp [table,h.1] }
  let p : model u →* A := { toFun := Prod.snd, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨i,p,fun x y hxy => congrArg Prod.fst hxy,fun a => ⟨(1,a),rfl⟩,?_⟩
  ext x
  change (∃ n : N, (n, (1:A)) = x) ↔ x.2 = 1
  constructor
  · rintro ⟨x,hx⟩; exact (congrArg Prod.snd hx).symm
  · intro hx; exact ⟨x.1,Prod.ext rfl hx.symm⟩
private theorem coord {G : Type} [Group G] (he : extension N A G) :
    ∃ (u : A → N → A → N) (_ : good u) (e : N × A ≃ G), ∀ x y, e (table u x y) = e x * e y := by
  classical
  obtain ⟨i,p,hi,hp,hk⟩ := he
  let s (a : A) : G := if a = 1 then 1 else (hp a).choose
  have s1 : s 1 = 1 := by simp [s]
  have ps (a : A) : p (s a) = a := by by_cases h : a = 1 <;> simp [s,h,(hp a).choose_spec]
  let f (x : N × A) := i x.1 * s x.2
  have pi1 (n : N) : p (i n) = 1 := by change i n ∈ p.ker; rw [← hk]; exact ⟨n,rfl⟩
  have pf (x : N × A) : p (f x) = x.2 := by simp [f,pi1,ps]
  have sur : Function.Surjective f := by
    intro g
    have hh : g * (s (p g))⁻¹ ∈ p.ker := by simp [MonoidHom.mem_ker,ps]
    rw [← hk] at hh
    obtain ⟨n,hn⟩ := hh
    exact ⟨(n,p g),by simp [f,hn,mul_assoc]⟩
  let e := Equiv.ofBijective f ⟨by
    rintro ⟨n,a⟩ ⟨m,b⟩ h
    have hab : a = b := (pf _).symm.trans ((congrArg p h).trans (pf _))
    subst b
    exact Prod.ext (hi (mul_right_cancel h)) rfl,sur⟩
  have ef (x) : e x = i x.1 * s x.2 := rfl
  have sec (g) : (e.symm g).2 = p g := by rw [← pf]; change p (e (e.symm g)) = _; simp
  let u (a : A) (m : N) (b : A) := (e.symm (s a * (i m * s b))).1
  have mul (x y : N × A) : e (table u x y) = e x * e y := by
    have hh := e.apply_symm_apply (s x.2 * (i y.1 * s y.2))
    rw [ef,sec] at hh
    simp only [map_mul,ps,pi1,one_mul] at hh
    change i (x.1 * u x.2 y.1 y.2) * s (x.2*y.2) = _
    rw [map_mul,mul_assoc]; change i x.1 * (i (e.symm _).1 * _) = _
    rw [hh,ef,ef]; group
  have e1 : e 1 = 1 := by simp [ef,s1]
  refine ⟨u,⟨?_,?_,?_,?_⟩,e,mul⟩
  · intro m b; change (e.symm (s 1 * (i m * s b))).1 = m; rw [s1,one_mul,← ef (m,b),e.symm_apply_apply]
  · intro a; change (e.symm (s a * (i 1 * s 1))).1 = 1; have hh : e (1,a) = s a := by simp [ef];
    rw [s1,map_one,one_mul,mul_one,← hh,e.symm_apply_apply]
  · intro x y z; apply e.injective; simp only [mul,mul_assoc]
  · intro x; refine ⟨e.symm (e x)⁻¹,e.injective ?_⟩; simp [mul,e1]

private theorem code_eq {X : Type} [Fintype X] {t v : X → X → X} : code t = code v ↔ ∃ e : Equiv.Perm X, ∀ x y, e (t x y) = v (e x) (e y) := by
  classical
  constructor
  · intro h
    have hv : v ∈ code v := Finset.mem_image.mpr ⟨Equiv.refl _,Finset.mem_univ _,rfl⟩
    rw [← h] at hv
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp hv
    exact ⟨e,fun x y => by rw [← he]; simp [relabel]⟩
  · rintro ⟨e,he⟩
    ext w
    constructor
    · intro hw; obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hw
      apply Finset.mem_image.mpr; refine ⟨e.symm.trans d,Finset.mem_univ _,?_⟩
      funext x y; simp [relabel,← he]
    · intro hw; obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hw
      apply Finset.mem_image.mpr; refine ⟨e.trans d,Finset.mem_univ _,?_⟩
      funext x y; simp [relabel,he]
end OMA.CountProof
open OMA.CountProof

theorem OMA.solution : type_of% @OMA.S_mo_273748.main := by
  classical
  intro N A _ _ _ _
  let C := codes N A
  let k := C.equivFin.symm
  have reps (j : Fin C.card) : ∃ u : A → N → A → N, good u ∧ code (table u) = (k j).val := by
    obtain ⟨u,hu,hh⟩ := Finset.mem_image.mp (k j).property
    exact ⟨u,(Finset.mem_filter.mp hu).2,hh⟩
  choose u hu hk using reps
  letI gr (j : Fin C.card) := modelGroup (u j) (hu j)
  refine ⟨fun j => model (u j),gr,fun j => extModel _ _,?_⟩
  intro G _
  constructor
  · intro he
    obtain ⟨v,hv,e,hm⟩ := coord he
    have hvC : code (table v) ∈ C := Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    let j : Fin C.card := k.symm ⟨_,hvC⟩
    have hj : code (table v) = code (table (u j)) := by rw [hk]; simp [j]
    obtain ⟨d,hd⟩ := code_eq.mp hj
    refine ⟨j,⟨{ toEquiv := e.symm.trans d, map_mul' := ?_ }⟩,?_⟩
    · intro x y; change d (e.symm (x*y)) = table _ (d (e.symm x)) (d (e.symm y))
      rw [← hd]; apply congrArg d; apply e.injective; simp [hm]
    · rintro l ⟨a⟩
      have hcode : code (table v) = code (table (u l)) := code_eq.mpr ⟨e.trans a.toEquiv,fun x y => by change a (e (table v x y)) = a (e x) * a (e y); rw [hm,map_mul]⟩
      apply k.injective; apply Subtype.ext; exact (hk l).symm.trans (hcode.symm.trans (hj.trans (hk j)))
  · rintro ⟨j,⟨a⟩,_⟩
    obtain ⟨i,p,hi,hp,hh⟩ := extModel (u j) (hu j)
    refine ⟨a.symm.toMonoidHom.comp i,p.comp a.toMonoidHom,a.symm.injective.comp hi,hp.comp a.surjective,?_⟩
    ext x
    change (∃ n, a.symm (i n) = x) ↔ p (a x) = 1
    have hx : (∃ n, i n = a x) ↔ p (a x) = 1 := by change a x ∈ i.range ↔ a x ∈ p.ker; rw [hh]
    simpa only [a.symm_apply_eq] using hx
