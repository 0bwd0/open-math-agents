import OMAStatements.S_mo_231625
import Mathlib
noncomputable section
open OMA.S_mo_231625
namespace Example231625
abbrev A := Fin 3
abbrev Seq := ℕ → A
abbrev B := Option (List A)
instance : TopologicalSpace B := ⊥
instance : DiscreteTopology B := ⟨rfl⟩
abbrev Obs := ℕ → B
local instance : MetricSpace Obs := PiNat.metricSpace

def hist (s : Seq) : ℕ → List A
| 0 => []
| n+1 => s 0 :: hist (fun k => s (k+1)) n

def code (s : Seq) (n : ℕ) : B := if s n = 2 then some (hist s n) else none
lemma ch (n : ℕ) : Continuous (fun s : Seq => hist s n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun s : Seq => fun k : ℕ => s (k+1)) := continuous_pi (fun k => continuous_apply (k+1))
    exact (continuous_of_discreteTopology (f := fun p : A × List A => p.1 :: p.2)).comp ((continuous_apply 0).prodMk (ih.comp h))
lemma cc : Continuous code := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := fun p : A × List A => if p.1 = 2 then some p.2 else none)).comp ((continuous_apply n).prodMk (ch n))
abbrev K := Set.range code
instance : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range cc)
def piMap (s : Seq) : K := ⟨code s, s, rfl⟩
def op (i : A) (o : Obs) : Obs := prepend (if i = 2 then some [] else none) (fun n => (o n).map (List.cons i))
lemma eqop (i : A) (s : Seq) : code (prepend i s) = op i (code s) := by
  funext n
  cases n with
  | zero => by_cases h : i = 2 <;> simp [code, prepend, op, hist,h]
  | succ n => simp [code, prepend, op, hist]; split <;> simp_all

def F (i : A) (x : K) : K := ⟨op i x.val, by obtain ⟨s,hs⟩ := x.property; exact ⟨prepend i s, (eqop i s).trans (congrArg (op i) hs)⟩⟩
lemma cf (i : A) : Continuous (F i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact (continuous_of_discreteTopology (f := fun b : B => b.map (List.cons i))).comp ((continuous_apply n).comp continuous_subtype_val)
lemma inj (i : A) : Function.Injective (F i) := by
  intro x y h
  apply Subtype.ext
  funext n
  have e := congrArg (fun z : K => z.val (n+1)) h
  change (x.val n).map (List.cons i) = (y.val n).map (List.cons i) at e
  cases a : x.val n <;> cases b : y.val n <;> simp_all
lemma fixed (i : A) : ∃! x, F i x = x := by
  let p := piMap (fun _ => i)
  have hp : F i p = p := by
    apply Subtype.ext
    rw [show (F i p).val = op i (code (fun _ => i)) from rfl, ← eqop]
    congr 1
    funext n; cases n <;> rfl
  refine ⟨p,hp,?_⟩
  intro x hx
  apply Subtype.ext
  funext n
  induction n with
  | zero => rw [← hx, ← hp]; rfl
  | succ n ih =>
    rw [← hx, ← hp]
    exact congrArg (fun b : B => b.map (List.cons i)) ih

def joinS (w : List A) (s : Seq) : Seq := w.foldr prepend s
lemma folded (w : List A) (s : Seq) : w.foldr F (piMap s) = piMap (joinS w s) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.foldr_cons, ih]; exact Subtype.ext (eqop i _).symm
lemma hw (w : List A) (s : Seq) : hist (joinS w s) w.length = w := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (List.cons i) ih
lemma tailw (w : List A) (s : Seq) : joinS w s w.length = s 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => exact ih
end Example231625
open Example231625
local instance : MetricSpace Obs := PiNat.metricSpace
theorem OMA.solution : type_of% @OMA.S_mo_231625.main := by
  have nt : Nontrivial K := ⟨piMap (fun _ => 0), piMap (fun _ => 2), by intro h; have := congrArg (fun z : K => z.val 0) h; simpa [piMap,code] using this⟩
  refine ⟨K,inferInstance,inferInstance,nt,3,by decide,F,piMap,cc.subtype_mk _,?_,fun i => ⟨cf i,inj i,fixed i⟩,fun i s => Subtype.ext (eqop i s),?_,?_⟩
  · rintro ⟨x,s,rfl⟩; exact ⟨s,rfl⟩
  · intro w
    refine ⟨_,⟨piMap (fun _ => 2),rfl⟩,?_⟩
    rintro v hv ⟨⟨_,s,rfl⟩,he⟩
    change v.foldr F (piMap s) = w.foldr F (piMap (fun _ => 2)) at he
    rw [folded,folded] at he
    have e := congrArg (fun z : K => z.val w.length) he
    change code (joinS v s) w.length = code (joinS w (fun _ => 2)) w.length at e
    simp only [code,tailw, hw,if_true] at e
    rw [← hv,hw] at e
    split at e <;> simp_all
  · let p := piMap (fun _ => 0)
    have h (i : A) (hi : i ≠ 2) : F i p = p := by
      apply Subtype.ext
      funext n
      cases n <;> simp [F,op,prepend,p,piMap,code,hi]
    exact ⟨0,1,by decide,p,h 0 (by decide),p,h 1 (by decide)⟩
