import OMAStatements.S_mo_507547
import Mathlib

open OMA.S_mo_507547

private lemma gap {a b c : ℤ} (hab : a < b) {p q : ℤ}
    (hp : a+c=p^2) (hq : b+c=q^2) : GapRoot (b-a) |p| := by
  have h1 : |p|^2 = p^2 := sq_abs p
  have h2 : |q|^2 = q^2 := sq_abs q
  have hlt : |p| < |q| := by
    by_contra! hh
    have := mul_self_le_mul_self (abs_nonneg q) hh
    nlinarith
  refine ⟨|q|-|p|, |q|+|p|, by omega, by linarith [abs_nonneg p], ?_, by ring⟩
  nlinarith

private lemma recover {d u : ℤ} (H : GapRoot d u) : ∃ n : ℤ, u^2+d = n^2 := by
  obtain ⟨s,t,_,_,hp,ht⟩ := H
  refine ⟨u+s, ?_⟩
  linear_combination -hp + s*ht

private lemma splitPairs {a b c e f : ℤ} (hab : a<b) (hbc : b<c) (hce : c<e) (hef : e<f)
    (ab : ∃ n : ℤ, a+b=n^2) (ac : ∃ n : ℤ, a+c=n^2) (ae : ∃ n : ℤ, a+e=n^2) (af : ∃ n : ℤ, a+f=n^2)
    (bc : ∃ n : ℤ, b+c=n^2) (be : ∃ n : ℤ, b+e=n^2) (bf : ∃ n : ℤ, b+f=n^2)
    (ce : ∃ n : ℤ, c+e=n^2) (cf : ∃ n : ℤ, c+f=n^2) (ef : ∃ n : ℤ, e+f=n^2) : SquareSummed {a,b,c,e,f} := by
  intro x hx y hy h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;> first | assumption | omega

theorem OMA.solution : type_of% @OMA.S_mo_507547.main := by
  constructor
  · apply splitPairs <;> try norm_num
    · exact ⟨190, by norm_num⟩
    · exact ⟨395, by norm_num⟩
    · exact ⟨430, by norm_num⟩
    · exact ⟨878, by norm_num⟩
    · exact ⟨421, by norm_num⟩
    · exact ⟨454, by norm_num⟩
    · exact ⟨890, by norm_num⟩
    · exact ⟨571, by norm_num⟩
    · exact ⟨955, by norm_num⟩
    · exact ⟨970, by norm_num⟩
  · intro a b c e f hab hbc hce hef
    constructor
    · intro H
      obtain ⟨z,hz⟩ := H a (by simp) b (by simp) hab
      obtain ⟨p,hp⟩ := H a (by simp) c (by simp) (by omega)
      obtain ⟨q,hq⟩ := H a (by simp) e (by simp) (by omega)
      obtain ⟨r,hr⟩ := H a (by simp) f (by simp) (by omega)
      obtain ⟨P,hP⟩ := H b (by simp) c (by simp) hbc
      obtain ⟨Q,hQ⟩ := H b (by simp) e (by simp) (by omega)
      obtain ⟨R,hR⟩ := H b (by simp) f (by simp) (by omega)
      obtain ⟨i,hi⟩ := H c (by simp) e (by simp) hce
      obtain ⟨j,hj⟩ := H c (by simp) f (by simp) (by omega)
      obtain ⟨k,hk⟩ := H e (by simp) f (by simp) hef
      refine ⟨b-a, |p|, |q|, |r|, z, by omega, gap hab hp hP, gap hab hq hQ, gap hab hr hR, ⟨i, ?_⟩, ⟨j, ?_⟩, ⟨k, ?_⟩, ⟨a, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [sq_abs]) <;> omega
    · rintro ⟨d,u,v,w,z,hd,hu,hv,hw,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨m,hm⟩,ha,hb,hc,he,hf⟩
      obtain ⟨p,hp⟩ := recover hu
      obtain ⟨q,hq⟩ := recover hv
      obtain ⟨r,hr⟩ := recover hw
      apply splitPairs hab hbc hce hef
      · exact ⟨z, by omega⟩
      · exact ⟨u, by omega⟩
      · exact ⟨v, by omega⟩
      · exact ⟨w, by omega⟩
      · exact ⟨p, by omega⟩
      · exact ⟨q, by omega⟩
      · exact ⟨r, by omega⟩
      · exact ⟨i, by omega⟩
      · exact ⟨j, by omega⟩
      · exact ⟨k, by omega⟩
