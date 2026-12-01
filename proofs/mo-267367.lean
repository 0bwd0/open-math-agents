import OMAStatements.S_mo_267367
import Mathlib

namespace MO267367
noncomputable section
open OMA.S_mo_267367
abbrev F := ZMod 2
abbrev V := ℕ →₀ F
abbrev E := Module.End F V

def tail (f : E) (b : F) (n : ℕ) := ∀ (v : V) (i : ℕ), n ≤ i → f v i = b * v i

def A : Subring E where
  carrier := {f | ∃ b n, tail f b n}
  zero_mem' := ⟨0,0,by intro v i h; simp⟩
  one_mem' := ⟨1,0,by intro v i h; simp⟩
  add_mem' := by
    rintro f g ⟨b,n,h⟩ ⟨c,m,k⟩; refine ⟨b+c,max n m,?_⟩; intro v i hi
    change f v i + g v i = _; rw [h v i (by omega), k v i (by omega), add_mul]
  neg_mem' := by
    rintro f ⟨b,n,h⟩; refine ⟨-b,n,?_⟩; intro v i hi; change -(f v i) = _; rw [h v i hi, neg_mul]
  mul_mem' := by
    rintro f g ⟨b,n,h⟩ ⟨c,m,k⟩; refine ⟨b*c,max n m,?_⟩; intro v i hi
    change f (g v) i = _; rw [h _ i (by omega), k v i (by omega), mul_assoc]

abbrev act (f : A) (v : V) := f.val v
@[simp] lemma act_zero (v : V) (i : ℕ) : act 0 v i = 0 := rfl
lemma extA {f g : A} (h : ∀ v i, act f v i = act g v i) : f = g := Subtype.ext (LinearMap.ext (fun v => Finsupp.ext (h v)))
lemma witness {f : A} (h : f ≠ 0) : ∃ v i, act f v i ≠ 0 := by by_contra! hn; exact h (extA fun v i => hn v i)
lemma bound (v : V) : ∃ n : ℕ, ∀ i ≥ n, v i = 0 := by
  refine ⟨v.support.sup id + 1, ?_⟩; intro i hi; by_contra hn
  have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn); change i ≤ v.support.sup id at this; omega

def rank (j : ℕ) (v : V) : A := ⟨(Finsupp.lapply j).smulRight v, by
  obtain ⟨n,h⟩ := bound v; refine ⟨0,n,?_⟩; intro w i hi; change w j * v i = _; simp [h i hi]⟩
lemma one_of {x : F} (hx : x ≠ 0) : x = 1 := (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) x hx

lemma scalar (f : A) (t : F) (v : V) (i : ℕ) : act f (t • v) i = t * act f v i := congrArg (fun w : V => w i) (f.val.map_smul t v)

def small : AddSubgroup A where
  carrier := {f | ∃ n, tail f.val 0 n}
  zero_mem' := ⟨0, by intro v i hi; simp⟩
  add_mem' := by rintro f g ⟨n,h⟩ ⟨m,k⟩; refine ⟨max n m,?_⟩; intro v i hi; change f.val v i + g.val v i = _; simp [h v i (by omega), k v i (by omega)]
  neg_mem' := by rintro f ⟨n,h⟩; refine ⟨n,?_⟩; intro v i hi; change -(f.val v i) = _; simp [h v i hi]
lemma smallRight : Right small := by rintro f ⟨n,h⟩ g; refine ⟨n,?_⟩; intro v i hi; change f.val (act g v) i = _; simp [h _ i hi]

def row (j : ℕ) : AddSubgroup A where
  carrier := {f | ∀ v i, i ≠ j → act f v i = 0}
  zero_mem' := by intro v i hi; rfl
  add_mem' := by intro f g h k v i hi; change act f v i + act g v i = 0; rw [h v i hi,k v i hi,add_zero]
  neg_mem' := by intro f h v i hi; change -(act f v i) = 0; rw [h v i hi,neg_zero]
abbrev basis (j : ℕ) : V := Finsupp.single j 1
abbrev proj (j : ℕ) := rank j (basis j)
lemma singlecoord (w : V) (j i : ℕ) : act (proj j) w i = if j = i then w j else 0 := by
  change w j * (Finsupp.single j (1:F) i) = _; by_cases h : j = i <;> simp [Finsupp.single_apply,h]
lemma rowRight (j) : Right (row j) := by intro f hf g v i hi; exact hf (act g v) i hi
lemma nzw {I : AddSubgroup A} (h : I ≠ ⊥) : ∃ f ∈ I, f ≠ 0 := by by_contra! hn; exact h (le_bot_iff.mp fun x hx => AddSubgroup.mem_bot.mpr (hn x hx))
lemma rowMin (j) : Minimal (row j) := by
  have hp : proj j ∈ row j := by intro v i hi; simp [singlecoord,Ne.symm hi]
  refine ⟨rowRight j, ?_, ?_⟩
  · intro hh; rw [hh,AddSubgroup.mem_bot] at hp; have := congrArg (fun f => act f (basis j) j) hp; simpa [singlecoord,basis] using this
  · intro J hJ hle hne; obtain ⟨f,hf,hn⟩ := nzw hne; obtain ⟨v,i,hi⟩ := witness hn
    have he : i = j := by by_contra h; exact hi (hle hf v i h)
    subst i; have hv := one_of hi
    apply le_antisymm hle; intro g hg
    have eqn : f * (rank j v * g) = g := by
      apply extA; intro w i; change act f ((act g w j) • v) i = act g w i
      rw [scalar]; by_cases hh : i = j
      · subst i; simp [hv]
      · rw [hle hf v i hh,hg w i hh,mul_zero]
    rw [← eqn]; exact hJ f hf _

lemma socsmall : soc A ≤ small := by
  apply iSup_le; rintro ⟨I,hR,hn,hmin⟩; obtain ⟨f,hf,hne⟩ := nzw hn; obtain ⟨v,i,hi⟩ := witness hne
  have hh := hR f hf (rank 0 v)
  have hs : f * rank 0 v ∈ small := by
    obtain ⟨n,k⟩ := bound (act f v); refine ⟨n,?_⟩; intro w j hj
    change act f (w 0 • v) j = _; rw [scalar]; simp [k j hj]
  have hz : f * rank 0 v ≠ 0 := by intro h; apply hi; have := congrArg (fun g => act g (basis 0) i) h; change act f (basis 0 0 • v) i = 0 at this; simpa [basis] using this
  have hle := hmin (I ⊓ small) (fun x hx r => ⟨hR x hx.1 r,smallRight x hx.2 r⟩) inf_le_left (by intro h; have hm : f * rank 0 v ∈ I ⊓ small := ⟨hh,hs⟩; rw [h,AddSubgroup.mem_bot] at hm; contradiction)
  calc I = I ⊓ small := hle.symm
       _ ≤ small := inf_le_right

lemma rowsoc (j) : row j ≤ soc A := le_iSup (fun I : {I : AddSubgroup A // Minimal I} => I.val) ⟨_,rowMin j⟩
lemma finiteSoc (n : ℕ) : ∀ f : A, tail f.val 0 n → f ∈ soc A := by
  induction n with
  | zero => intro f hf; have he : f = 0 := extA (by intro v i; simpa [act] using hf v i (Nat.zero_le i)); rw [he]; exact (soc A).zero_mem
  | succ n ih =>
    intro f hf; let p := proj n * f
    have hp : p ∈ row n := by intro v i hi; change act (proj n) (act f v) i = 0; simp [singlecoord,Ne.symm hi]
    have ht : tail (f-p).val 0 n := by
      intro v i hi
      change f.val v i - act (proj n) (act f v) i = _
      by_cases h : n = i
      · subst i; simp [singlecoord,act]
      · rw [singlecoord,if_neg h,hf v i (by omega)]; simp
    simpa using (soc A).add_mem (ih (f-p) ht) (rowsoc n hp)

end
end MO267367
open MO267367 OMA.S_mo_267367 in
theorem OMA.solution : type_of% @OMA.S_mo_267367.main := by
  refine ⟨A, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; obtain ⟨v,i,hi⟩ := witness ha; obtain ⟨w,j,hj⟩ := witness hb
    refine ⟨rank j v,?_⟩; intro h; apply hi; have := congrArg (fun f => act f w i) h; change act a (act b w j • v) i = 0 at this; simpa [one_of hj] using this
  · intro h; apply (rowMin 0).2.1; apply le_bot_iff.mp; rw [← h]; exact rowsoc 0
  · intro h; have hm : (1:A) ∈ soc A := h ▸ AddSubgroup.mem_top _; obtain ⟨n,k⟩ := socsmall hm; have := k (basis n) n le_rfl; simpa [basis] using this
  · intro f; obtain ⟨b,n,k⟩ := f.property; apply finiteSoc n; intro v i hi; change f.val (f.val v) i - f.val v i = _; rw [k _ i hi,k v i hi]; by_cases h : b = 0
    · simp [h]
    · simp [one_of h]
