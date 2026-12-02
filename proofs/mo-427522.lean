import OMAStatements.S_mo_427522

namespace OMA.P_mo_427522

open OMA.S_mo_427522

private def inversePerm (G : Type) [Group G] : Equiv.Perm G :=
  ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩

private lemma inverse_conj {G : Type} [Group G] {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨c,conj_inv.symm⟩

private noncomputable def dualRow {G : Type} [Group G] [Fintype G] (χ : Row G) : Row G := by
  refine ⟨(fun g => χ.val g⁻¹), ⟨?_, ?_⟩⟩
  · obtain ⟨V,hV⟩ := χ.property.1
    refine ⟨FDRep.of (Representation.dual V.ρ), ?_⟩
    funext g
    rw [FDRep.char_dual, hV]
  · simpa only [inv_inv, mul_comm] using χ.property.2

private lemma inverse_symmetry (G : Type) [Group G] [Fintype G] :
    TableSymmetry (inversePerm G) := by
  constructor
  · intro g h
    exact ⟨fun hc => by simpa [inversePerm] using inverse_conj hc, inverse_conj⟩
  · have hd (χ : Row G) : dualRow (dualRow χ) = χ := by
      apply Subtype.ext
      funext g
      change χ.val (g⁻¹)⁻¹ = χ.val g
      rw [inv_inv]
    refine ⟨⟨dualRow,dualRow,hd,hd⟩,?_⟩
    intro χ g
    change χ.val (g⁻¹)⁻¹ = χ.val g
    rw [inv_inv]

private lemma centralizers (G : Type) [Group G] (g : G) :
    Nonempty (Subgroup.centralizer ({g} : Set G) ≃* Subgroup.centralizer ({g⁻¹} : Set G)) := by
  apply Nonempty.intro
  apply MulEquiv.subgroupCongr
  ext k
  rw [Subgroup.mem_centralizer_singleton_iff,Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => (show Commute k g from h).inv_right, fun h => by
    simpa using (show Commute k g⁻¹ from h).inv_right.eq⟩

private abbrev K := ZMod 5

private def scale : Kˣ →* MulAut (Multiplicative K) where
  toFun u := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv K u)
  map_one' := by ext x; change (1:K)*x.toAdd = x.toAdd; simp
  map_mul' u v := by ext x; change (u.val*v.val)*x.toAdd = u.val*(v.val*x.toAdd); rw [mul_assoc]

private abbrev Aff := SemidirectProduct (Multiplicative K) Kˣ scale

private def two : Kˣ := ⟨2,3,by decide,by decide⟩
private def T : Aff := ⟨Multiplicative.ofAdd 1,1⟩
private def D : Aff := ⟨1,two⟩

private lemma no_lift (a : MulAut Aff) (h : ∀ g, IsConj (a g) g⁻¹) : False := by
  have hr (g : Aff) : (a g).right = g.right⁻¹ := by
    exact isConj_iff_eq.mp (SemidirectProduct.rightHom.map_isConj (h g))
  have hT : (a T).right = 1 := by simpa [T] using hr T
  have hD : (a D).right = two⁻¹ := hr D
  have rel : D*T = (T*T)*D := by decide
  have he := congrArg a rel
  simp only [map_mul] at he
  have hcoord := congrArg (fun z : Aff => z.left.toAdd) he
  change (a D).left.toAdd + ((a D).right : K) * (a T).left.toAdd =
    ((a T).left.toAdd + ((a T).right : K)*(a T).left.toAdd) +
    ((a T).right.val * (a T).right.val) * (a D).left.toAdd at hcoord
  rw [hT,hD] at hcoord
  change (a D).left.toAdd + 3 * (a T).left.toAdd =
    ((a T).left.toAdd + 1*(a T).left.toAdd) + (1*1)*(a D).left.toAdd at hcoord
  have hzero : (a T).left.toAdd = 0 := by linear_combination hcoord
  have hh : a T = 1 := SemidirectProduct.ext (show (a T).left.toAdd = 0 from hzero) hT
  exact (show T ≠ 1 by decide) (a.injective (hh.trans a.map_one.symm))

end OMA.P_mo_427522

open OMA.S_mo_427522 OMA.P_mo_427522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427522.main) := by
  intro h
  let _ : Fintype Aff := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  obtain ⟨a,ha⟩ := h Aff (inversePerm Aff) (inverse_symmetry Aff) (centralizers Aff)
  exact no_lift a ha

