import OMAStatements.S_mo_43201
import Mathlib
open OMA.S_mo_43201
namespace SkProof
variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]
private theorem isub (x : G) (l : List G) (f g : C G A) : ins x (f-g) l = ins x f l - ins x g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih => change (f _ - g _) - ins x (front a f - front a g) l = (_ - _) - (_ - _); rw [ih]; abel
private theorem iadd (x : G) (l : List G) (f g : C G A) : ins x (f+g) l = ins x f l + ins x g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih => change (f _ + g _) - ins x (front a f + front a g) l = (_ - _) + (_ - _); rw [ih]; abel
private theorem dsub (l : List G) (f g : C G A) : d (f-g) l = d f l - d g l := by
  induction l generalizing f g with
  | nil => simp [d]
  | cons a l ih => change (f l - g l) - d (front a f - front a g) l + corr a (f-g) l = (_ - _ + _) - (_ - _ + _); rw [ih]; cases l <;> simp only [corr, Pi.sub_apply] <;> abel
private theorem ci (a x : G) (f : C G A) (l : List G) : ins x (corr a f) l = f (a::l) - f ((a+x)::l) + corr a (ins x f) l - corr a (front x f) l := by
  cases l with
  | nil => simp [ins,corr,front]
  | cons b l => change (f _ - f _) - ins x (front a f - front (a+b) f) l = _; rw [isub]; simp only [corr,ins,front]; abel
private theorem di (x : G) (l : List G) (f : C G A) : d (ins x f) l + ins x (d f) l = 0 := by
  induction l generalizing f with
  | nil => simp [ins,d,corr]
  | cons a l ih =>
    change ins x f l - d (front a (front x f) - ins x (front a f)) l + corr a (ins x f) l + (d f (x::a::l) - ins x ((f - d (front a f)) + corr a f) l) = 0
    rw [dsub,iadd,isub,ci]; simp only [d,corr,front]
    rw [add_comm x a]
    calc _ = d (ins x (front a f)) l + ins x (d (front a f)) l := by abel
         _ = 0 := ih _
private theorem izero (x : G) (l : List G) (f : C G A) (h : ∀ t : List G, t.length = l.length+1 → f t = 0) : ins x f l = 0 := by
  induction l generalizing f with
  | nil => exact h [x] rfl
  | cons a l ih => rw [ins,h _ rfl,ih]; simp; intro t ht; apply h; simp [ht]
private theorem swap (x y : G) (l : List G) (f : C G A) : ins x (ins y f) l = -ins y (ins x f) l := by
  induction l generalizing f with
  | nil => simp [ins,front]
  | cons a l ih => change (_ - ins y (front x f) (a::l)) - ins x (front a (front y f) - ins y (front a f)) l = -((_ - ins x (front y f) (a::l)) - ins y (front a (front x f) - ins x (front a f)) l); rw [isub,isub,ih (front a f)]; simp only [ins,front]; abel
private theorem sksub (l : List G) (f g : C G A) : skew (f-g) l = skew f l - skew g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih => simp only [skew]; rw [show ins a (f-g) = ins a f - ins a g from funext (fun t => isub a t f g), ih]
private theorem skneg (l : List G) (f : C G A) : skew (-f) l = -skew f l := by
  have hz := sksub l (0:C G A) 0
  simp at hz
  simpa [hz] using sksub l (0:C G A) f
private theorem sw (a b : G) (l : List G) (f : C G A) : skew f (a::b::l) = -skew f (b::a::l) := by
  simp only [skew]; rw [show ins b (ins a f) = -ins a (ins b f) from funext (fun t => swap b a t f),skneg]
private theorem closedI (a : G) (f : C G A) (n : ℕ) (h : ∀ t : List G, t.length = n+2 → d f t = 0) (l : List G) (hl : l.length = n+1) : d (ins a f) l = 0 := by
  have H := di a l f
  rw [izero a l (d f) (by intro t ht; apply h; omega),add_zero] at H
  exact H
private theorem first (q : List G) (x y : G) (f : C G A) (h : ∀ t : List G, t.length = q.length+2 → d f t = 0) : skew f ((x+y)::q) = skew f (x::q) + skew f (y::q) := by
  induction q generalizing f with
  | nil => have H := h [x,y] rfl; simp [d,corr,front] at H; simp [skew,ins]; grind
  | cons a l ih => rw [sw,sw x,sw y]; change -skew (ins a f) ((x+y)::l) = -skew (ins a f) (x::l) + -skew (ins a f) (y::l); rw [ih]; abel; exact closedI a f (l.length+1) h
end SkProof
theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ n f h p q x y hn
  induction p generalizing n f with
  | nil => apply SkProof.first; intro t ht; apply h; simp at hn; omega
  | cons a p ih => simp only [List.cons_append,skew]; apply ih (n := p.length+1+q.length); apply SkProof.closedI; intro t ht; apply h; simp at hn; omega; rfl
