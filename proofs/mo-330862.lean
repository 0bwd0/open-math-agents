import OMAStatements.S_mo_330862
import Mathlib
open Polynomial OMA.S_mo_330862
namespace Game
variable {p : ℕ} [Fact p.Prime]
private noncomputable def winvec (n : ℕ) (Q : P p) : Vec p := fun j => if j.val ≤ n then Q.coeff (n-j.val) else 0
private noncomputable def fac (a : Option (ZMod p)) : P p := a.elim 1 (fun r => X-C r)
private lemma upd (n : ℕ) (Q : P p) (hQ : Q.natDegree ≤ n) (a : Option (ZMod p)) : step a (winvec n Q) = winvec (n+1) (Q*fac a) := by
  funext j
  have hz : Q.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases h : j.val = 0
  · cases a <;> simp [step,winvec,fac,h,hz,coeff_mul_X_sub_C]
  · have hj : 0 < j.val := by omega
    by_cases hk : j.val ≤ n
    · have h1 : j.val-1 ≤ n := by omega
      have h2 : j.val ≤ n+1 := by omega
      have h3 : n+1-j.val = (n-j.val)+1 := by omega
      have h4 : n-(j.val-1) = (n-j.val)+1 := by omega
      cases a <;> simp [step,winvec,fac,hj,hk,h1,h2,h3,h4,coeff_mul_X_sub_C,mul_comm]
    · by_cases he : j.val = n+1
      · cases a <;> simp [step,winvec,fac,he,mul_sub,mul_comm]
      · have h1 : ¬ j.val-1 ≤ n := by omega
        have h2 : ¬ j.val ≤ n+1 := by omega
        cases a <;> simp [step,winvec,hj,hk,h1,h2]
private lemma degfac (a : Option (ZMod p)) : (fac a).natDegree ≤ 1 := by cases a <;> simp [fac]
private lemma spec (n : ℕ) (v : Vec p) : v ∈ table p n ↔ ∃ Q : P p, Q.natDegree ≤ n ∧ Q.Splits ∧ winvec n Q = v := by
  classical
  induction n generalizing v with
  | zero =>
    simp only [table, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c,rfl⟩
      refine ⟨C c, by simp, Splits.C c, ?_⟩
      funext j
      simp [winvec]
    · rintro ⟨Q,hQ,_,rfl⟩
      refine ⟨Q.coeff 0, ?_⟩
      funext j
      simp [winvec]
  | succ n ih =>
    simp only [table, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w,hw,a,rfl⟩
      obtain ⟨Q,hQ,hs,rfl⟩ := (ih w).1 hw
      refine ⟨Q*fac a, (natDegree_mul_le.trans (Nat.add_le_add hQ (degfac a))), hs.mul ?_, (upd n Q hQ a).symm⟩
      cases a <;> simp [fac]
    · rintro ⟨Q,hQ,hs,rfl⟩
      by_cases h : Q.natDegree ≤ n
      · exact ⟨_, (ih _).2 ⟨Q,h,hs,rfl⟩, none, by simpa [fac] using upd n Q h none⟩
      · have hc := hs.natDegree_eq_card_roots
        obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero (s := Q.roots) (by intro he; simp [he] at hc; omega)
        let s := Q.roots.erase r
        have hr' : Q.roots = r ::ₘ s := (Multiset.cons_erase hr).symm
        let A := C Q.leadingCoeff * (s.map (fun x => X-C x)).prod
        have eq : A * fac (some r) = Q := calc
          _ = C Q.leadingCoeff * (Q.roots.map (fun x => X-C x)).prod := by rw [hr']; simp [A,fac,mul_comm,mul_left_comm]
          _ = Q := hs.eq_prod_roots.symm
        have hNz : Q ≠ 0 := by rintro rfl; simp at h
        have hfac : fac (some r) ≠ 0 := by intro he; apply hNz; rw [←eq,he,mul_zero]
        have hA : A ≠ 0 := by intro he; apply hNz; rw [←eq,he,zero_mul]
        have hd : A.natDegree ≤ n := by rw [←eq, natDegree_mul hA hfac] at hQ; simpa [fac] using hQ
        have ha : A.Splits := hs.of_dvd hNz (Dvd.intro _ eq)
        exact ⟨_,(ih _).2 ⟨A,hd,ha,rfl⟩,some r, by rw [upd n A hd,eq]⟩
private lemma classif (B : P p) (hb : B.natDegree ≤ p-1) : Wins p B ↔ headVec p B ∉ table p (p-1) := by
  classical
  have wh (Q : P p) : winvec (p-1) Q = headVec p Q := by funext j; simp [winvec,headVec,show j.val ≤ p-1 by have := j.isLt; unfold slots at this; omega]
  rw [spec]
  constructor
  · rintro hw ⟨Q,hQ,hs,hv⟩
    apply hw Q _ hs
    intro i hi
    by_cases h : i ≤ p-1
    · let j : Fin (slots p) := ⟨p-1-i, by unfold slots; omega⟩
      simpa [wh,headVec,j, Nat.sub_sub_self h] using congrFun hv j
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i), coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i)]
  · intro hn Q h hs
    apply hn
    refine ⟨Q, natDegree_le_iff_coeff_eq_zero.mpr ?_, hs, ?_⟩
    · intro i hi
      rw [h i (by omega), coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i)]
    · rw [wh]; funext j; apply h; have := j.isLt; unfold slots at this; omega
end Game
open Game
theorem OMA.solution : type_of% @OMA.S_mo_330862.main := by
  classical
  intro p inst hp
  refine ⟨fun B hb => classif B hb, ?_, ?_⟩
  · by_contra! hall
    let f (t : ZMod p × Sym (Option (ZMod p)) (p-1)) := winvec (p-1) (C t.1 * (t.2.toMultiset.map fac).prod)
    have sur : Function.Surjective f := by
      intro v
      obtain ⟨Q,hQ,hs,hv⟩ := (spec _ _).1 (hall v)
      let s := (Q.roots.map some) + Multiset.replicate (p-1-Q.roots.card) none
      refine ⟨⟨Q.leadingCoeff,⟨s,by simp [s]; have := hs.natDegree_eq_card_roots; omega⟩⟩, ?_⟩
      change winvec _ (C Q.leadingCoeff * (s.map fac).prod) = v
      rw [← hv]; congr 1
      calc
        _ = C Q.leadingCoeff * (Q.roots.map (fun x => X-C x)).prod := by simp [s,fac,Multiset.map_map,Function.comp_def]
        _ = Q := hs.eq_prod_roots.symm
    have hh := Fintype.card_le_of_surjective f sur
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_option] at hh
    have hu := Nat.choose_le_two_pow (p+1+(p-1)-1) (p-1)
    have hslot : 2*p < 60*(slots p - 1) := by unfold slots; omega
    have hpow : 2^(p+1+(p-1)-1) < p^(slots p - 1) := calc
      _ < 2^(60*(slots p-1)) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = (2^60)^(slots p-1) := pow_mul ..
      _ ≤ _ := Nat.pow_le_pow_left hp _
    have hf := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hu hpow) (by omega : 0<p)
    rw [← pow_succ', show slots p - 1 + 1 = slots p by omega] at hf
    exact (not_lt_of_ge hh) hf
  · intro v hv
    have hd : (start p v).natDegree ≤ p-1 := by apply natDegree_sum_le_of_forall_le; intro i _; exact (natDegree_monomial_le ..).trans (by omega)
    refine ⟨hd,(classif _ hd).2 ?_⟩
    have he : headVec p (start p v) = v := by
      funext j
      simp only [headVec,start,finsetSum_coeff,coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        apply if_neg
        intro h
        apply hij; apply Fin.ext; have := i.isLt; have := j.isLt; unfold slots at *; omega
      · simp
    rwa [he]
