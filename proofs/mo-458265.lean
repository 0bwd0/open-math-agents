import OMAStatements.S_mo_458265
import Mathlib
open CategoryTheory OMA.S_mo_458265
noncomputable section
private abbrev A := ProfiniteGrp.ProfiniteCompletion.adjunction
private def zmap {G : ProfiniteGrp} (g : G) : Zgrp ⟶ (forget₂ ProfiniteGrp GrpCat).obj G :=
  GrpCat.ofHom (zpowersHom G g)
private lemma uniqueOnFrob {G : ProfiniteGrp} (s t : Zhat ⟶ G) (h : s frob = t frob) : s = t := by
  apply (A.homEquiv Zgrp G).injective
  apply GrpCat.hom_ext
  apply MonoidHom.ext_mint
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q _ g hg
  let s : Zhat ⟶ G := (A.homEquiv Zgrp G).symm (zmap g)
  have he := (A.homEquiv Zgrp G).apply_symm_apply (zmap g)
  have hs : s frob = g := by
    have h := congrArg (fun f : Zgrp ⟶ (forget₂ ProfiniteGrp GrpCat).obj G => f (Multiplicative.ofAdd (1 : ℤ))) he
    change s frob = g ^ (1 : ℤ) at h
    simpa using h
  refine ⟨s, ⟨uniqueOnFrob _ _ ?_, hs⟩, ?_⟩
  · change q (s frob) = frob
    rw [hs, hg]
  · intro t ht
    exact uniqueOnFrob _ _ (ht.2.trans hs.symm)
end
