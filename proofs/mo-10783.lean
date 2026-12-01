import OMAStatements.S_mo_10783
import Mathlib
open OMA.S_mo_10783 Polynomial
namespace SchurProof
private theorem inj : Function.Injective inc := IsFractionRing.injective R K
private theorem nz {q : R} (h : q ≠ 0) : inc q ≠ 0 := fun e => h (inj (e.trans (map_zero inc).symm))
private theorem n0 : NN 0 := by simp [NN]
private theorem n1 : NN 1 := by intro i; simp [coeff_one]; split <;> norm_num
private theorem nm {a b : R} (h : NN a) (k : NN b) : NN (a*b) := by
  intro i; rw [coeff_mul]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h _) (k _)
private theorem na {a b : R} (h : NN a) (k : NN b) : NN (a+b) := fun i => by simpa using add_nonneg (h i) (k i)
private theorem pp0 : P 0 := ⟨0,1,n0,n1,one_ne_zero,by simp⟩
private theorem pp1 : P 1 := ⟨1,1,n1,n1,one_ne_zero,by simp⟩
private theorem pa {x y : K} (h : P x) (k : P y) : P (x+y) := by
  obtain ⟨a,b,ha,hb,b0,rfl⟩ := h
  obtain ⟨c,d,hc,hd,d0,rfl⟩ := k
  exact ⟨a*d+c*b,b*d,na (nm ha hd) (nm hc hb),nm hb hd,mul_ne_zero b0 d0,by simp only [map_add,map_mul]; field_simp [nz b0,nz d0]⟩
private theorem pd {x y : K} (h : P x) (k : P y) (hy : y ≠ 0) : P (x/y) := by
  obtain ⟨a,b,ha,hb,b0,rfl⟩ := h
  obtain ⟨c,d,hc,hd,d0,rfl⟩ := k
  have c0 : c ≠ 0 := by rintro rfl; simp at hy
  exact ⟨a*d,b*c,nm ha hd,nm hb hc,mul_ne_zero b0 c0,by simp only [map_mul]; field_simp [nz b0,nz c0,nz d0]⟩
private theorem evpos {p : R} (h : NN p) (hp : p ≠ 0) : 0 < p.eval 1 := by
  rw [eval_eq_sum,sum_def]
  obtain ⟨i,hi⟩ := support_nonempty.mpr hp
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h j) (by positivity)) ⟨i,hi,mul_pos (lt_of_le_of_ne (h _) (Ne.symm (mem_support_iff.mp hi))) (by positivity)⟩
private theorem notpos {f : R} (hf : f ≠ 0) (he : f.eval 1 ≤ 0) : ¬ P (inc f) := by
  rintro ⟨a,b,ha,hb,b0,e⟩
  have eq : f*b = a := inj (by rw [map_mul]; exact (eq_div_iff (nz b0)).mp e)
  subst a
  have hn := evpos ha (mul_ne_zero hf b0)
  rw [eval_mul] at hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg he (evpos hb b0).le)) hn
private theorem neg1 : ¬ P (-1) := by simpa using (notpos (f := -1) (by simp) (by simp))
private theorem zeros {a b : K} (ha : P a) (hb : P b) (e : a+b=0) : a=0 ∧ b=0 := by
  by_contra! hn
  have h : b ≠ 0 := by rintro rfl; simp_all
  apply neg1
  convert pd ha hb h using 1
  field_simp; linear_combination -e
end SchurProof
open SchurProof
theorem OMA.solution : type_of% @OMA.S_mo_10783.main := by
  let f : R := X-1
  have f0 : f ≠ 0 := by intro h; have := congrArg (fun p : R => p.eval 0) h; simp [f] at this
  let t := inc f
  have t0 : t ≠ 0 := nz f0
  have ht : ¬ P t := notpos f0 (by simp [f])
  have hnt : ¬ P (-t) := by simpa [t] using (notpos (f := -f) (neg_ne_zero.mpr f0) (by simp [f]))
  have kill : ∀ r s : K, P r → P s → r+s*t=0 → r=0 ∧ s=0 := by
    intro r s hr hs e
    by_cases h : s=0
    · simp_all
    · exfalso; apply hnt; convert pd hr hs h using 1; field_simp; linear_combination -e
  refine ⟨t,t0,?_,?_⟩
  · rintro x ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,g⟩
    obtain ⟨u,v⟩ := kill (a+c) (b+d) (pa ha hc) (pa hb hd) (by linear_combination -e-g)
    rw [e,(zeros ha hc u).1,(zeros hb hd v).1]; ring
  · rintro ⟨A,H⟩
    have h1 : cone t 1 := ⟨1,0,pp1,pp0,by ring⟩
    have h2 : cone t t := ⟨0,1,pp0,pp1,by ring⟩
    have hz : ∀ a ∈ A, a=0 := by
      intro a ha; by_contra h
      have p : P a := by simpa using (H 1).mp h1 a ha
      apply ht; simpa [h] using pd ((H t).mp h2 a ha) p h
    obtain ⟨a,b,ha,hb,e⟩ := (H (-1)).mpr (fun k hk => by rw [hz k hk,zero_mul]; exact pp0)
    have q := kill (1+a) b (pa pp1 ha) hb (by linear_combination -e)
    exact one_ne_zero (zeros pp1 ha q.1).1
