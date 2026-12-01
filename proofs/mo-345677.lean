import OMAStatements.S_mo_345677
import Mathlib
open OMA.S_mo_345677
namespace Counter
abbrev P := ℚ × ℚ
abbrev B := P × P
def delta : P →ₗ[ℚ] P := (LinearMap.snd ℚ ℚ ℚ).prod 0
def s : P →ₗ[ℚ] P := (0 : P →ₗ[ℚ] ℚ).prod (-LinearMap.fst ℚ ℚ ℚ)
abbrev E (_ _ : Bool) := Bool
abbrev Obj := Dgm ℚ Bool E
def A : Obj where
 V := fun _ _ => ModuleCat.of ℚ P
 d := fun _ _ => delta
 sq := by intros; rfl
 a := fun {_ _} _ _ => 0
 comm := by intros; rfl
def X : Obj where
 V := fun _ _ => ModuleCat.of ℚ B
 d := fun _ _ => delta.prodMap delta
 sq := by intros; rfl
 a := fun {_ _} _ _ => (delta.comp (LinearMap.snd ℚ P P)).prod (0 : B →ₗ[ℚ] P)
 comm := by intros; rfl
def z (C : Obj) : Map C C where
 f := fun _ _ => 0
 dcomm := by intros; simp
 nat := by intros; simp
def contract : HInvSide (z A) (z A) where
 h := fun _ _ => s
 nat := by intros; change s 0 = 0; exact map_zero s
 eqn := by intro i n x; obtain ⟨a,b⟩ := x; change (0-a,0-b) = (-a+0,0+ -b); simp
lemma good : HE (z A) := ⟨z A, ⟨contract⟩, ⟨contract⟩⟩
def inc : Map A X where
 f := fun _ _ => (LinearMap.id : P →ₗ[ℚ] P).prod (0 : P →ₗ[ℚ] P)
 dcomm := by intros; rfl
 nat := by intros; rfl
def proj : Map X A where
 f := fun _ _ => LinearMap.snd ℚ P P
 dcomm := by intros; rfl
 nat := by intros; rfl
def L : Layer A X A where
 inc := inc
 proj := proj
 inj := by intro i n x y h; exact congrArg (fun v : B => v.1) h
 exactness := by
   intro i n
   apply SetLike.ext
   intro v
   change (∃ a : P, (a,(0:P)) = v) ↔ v.2 = 0
   constructor
   · rintro ⟨a,rfl⟩; rfl
   · intro hv; exact ⟨v.1, Prod.ext rfl hv.symm⟩
 surj := by intro i n x; exact ⟨(0,x),rfl⟩
lemma filt : Filtered (z X) := Filtered.step (z X) (z A) L L (.base _ good) good (by intros; rfl) (by intros; rfl)
lemma bad : ¬ HE (z X) := by
 rintro ⟨g, ⟨H⟩, _⟩
 let x : B := ((1,0),0)
 let y : B := (0,(0,1))
 have hn := H.nat (i := false) (j := false) true 1 y
 have h0 : ((H.h false 1 x).1).2 = 0 := congrArg (fun v : B => v.1.2) hn
 have he := H.eqn false 0 x
 have he' := congrArg (fun v : B => v.1.1) he
 change ((g.f false 1 0).1.1 - 1) = (H.h false 1 x).1.2 + (H.h false 0 0).1.1 at he'
 rw [map_zero, map_zero,h0] at he'
 norm_num at he'
end Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345677.main) := by
 intro h
 exact Counter.bad (h _ _ _ _ _ _ Counter.filt)
