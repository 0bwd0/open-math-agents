import OMAStatements.S_mo_433260
import Mathlib

namespace OMA.W247

open OMA.S_mo_433260

theorem planeOf {n : ℕ} (inc : Inc n) (mkL mkP : Fin n → Fin n → Fin n)
    (h1 : ∀ l, ∃ p, inc l p = false) (h2 : ∀ p, ∃ l, inc l p = false)
    (h3 : ∀ p1 p2, p1 ≠ p2 → inc (mkL p1 p2) p1 = true ∧ inc (mkL p1 p2) p2 = true)
    (h4 : ∀ l1 l2, l1 ≠ l2 → inc l1 (mkP l1 l2) = true ∧ inc l2 (mkP l1 l2) = true)
    (h5 : ∀ p1 p2 l, p1 ≠ p2 → inc l p1 = true → inc l p2 = true → l = mkL p1 p2)
    (h6 : ∃ p1 p2 p3 l1 l2 l3, inc l2 p1 = false ∧ inc l3 p1 = false ∧ inc l1 p2 = false ∧
      inc l2 p2 = true ∧ inc l3 p2 = true ∧ inc l1 p3 = false ∧ inc l2 p3 = true ∧
      inc l3 p3 = false) : isPlane inc := by
  unfold isPlane
  let _ : Membership (Fin n) (Fin n) := ⟨fun l p => inc l p = true⟩
  have nf : ∀ {l p}, inc l p = false → ¬ (p ∈ l) := fun {l p} h h' => by
    change inc l p = true at h'; rw [h] at h'; cases h'
  obtain ⟨p1, p2, p3, l1, l2, l3, c1, c2, c3, c4, c5, c6, c7, c8⟩ := h6
  exact ⟨{
    exists_point := fun l => let ⟨p, hp⟩ := h1 l; ⟨p, nf hp⟩
    exists_line := fun p => let ⟨l, hl⟩ := h2 p; ⟨l, nf hl⟩
    eq_or_eq := fun {q1 q2 k1 k2} a1 a2 a3 a4 => by
      by_cases h : q1 = q2
      · exact Or.inl h
      · exact Or.inr ((h5 q1 q2 k1 h a1 a2).trans (h5 q1 q2 k2 h a3 a4).symm)
    mkPoint := fun {l1 l2} _ => mkP l1 l2
    mkPoint_ax := fun {l1 l2} h => h4 l1 l2 h
    mkLine := fun {p1 p2} _ => mkL p1 p2
    mkLine_ax := fun {p1 p2} h => h3 p1 p2 h
    exists_config := ⟨p1, p2, p3, l1, l2, l3, nf c1, nf c2, nf c3, c4, c5, nf c6, c7, nf c8⟩ }⟩

theorem h5_of_pts {n k : ℕ} (inc : Inc n) (mkL : Fin n → Fin n → Fin n)
    (pts : Fin n → Fin k → Fin n)
    (hc : ∀ l p, inc l p = true → ∃ i, pts l i = p)
    (hu : ∀ l i j, pts l i ≠ pts l j → mkL (pts l i) (pts l j) = l) :
    ∀ p1 p2 l, p1 ≠ p2 → inc l p1 = true → inc l p2 = true → l = mkL p1 p2 := by
  intro p1 p2 l hne a1 a2
  obtain ⟨i, rfl⟩ := hc l p1 a1
  obtain ⟨j, rfl⟩ := hc l p2 a2
  exact (hu l i j hne).symm

def TA : ℕ := 96051920073429517465643282160833405478053728016721738867077621179668491191620
def TM : ℕ := 59704503021958433430360999902246639128195307314553071902444828447177350571744
def TN : ℕ := 198166356
def P1 : ℕ := 189605052
def P2 : ℕ := 155639484

def dg (T k : ℕ) : ℕ := T / 9 ^ k % 9
def ad (x y : ℕ) : ℕ := dg TA (9 * x + y)
def nmul (x m : ℕ) : ℕ := dg TM (9 * x + m)
def ng (x : ℕ) : ℕ := dg TN x

def incN (l p : ℕ) : Bool :=
  if l < 81 then (if p < 81 then p % 9 == ad (nmul (p / 9) (l / 9)) (l % 9) else p == 81 + l / 9)
  else if l < 90 then (if p < 81 then p / 9 == l - 81 else p == 90)
  else 81 ≤ p

def thru (p j : ℕ) : ℕ :=
  if p < 81 then (if j < 9 then 9 * j + ad (p % 9) (ng (nmul (p / 9) j)) else 81 + p / 9)
  else if p < 90 then (if j < 9 then 9 * (p - 81) + j else 90)
  else (if j < 9 then 81 + j else 90)

def ptsN (l i : ℕ) : ℕ :=
  if l < 81 then (if i < 9 then 9 * i + ad (nmul i (l / 9)) (l % 9) else 81 + l / 9)
  else if l < 90 then (if i < 9 then 9 * (l - 81) + i else 90)
  else 81 + i

def srch (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if f k then k else srch f k

def mkLN (p1 p2 : ℕ) : ℕ := thru p1 (srch (fun j => incN (thru p1 j) p2) 10)
def mkPN (l1 l2 : ℕ) : ℕ := ptsN l1 (srch (fun i => incN l2 (ptsN l1 i)) 10)

abbrev N : ℕ := size (3 ^ 2)

def fn (x : ℕ) : Fin N := ⟨x % N, Nat.mod_lt _ (by decide)⟩

def big : Inc N := fun l p => incN l p
def mkL (p1 p2 : Fin N) : Fin N := fn (mkLN p1 p2)
def mkP (l1 l2 : Fin N) : Fin N := fn (mkPN l1 l2)
def pts (l : Fin N) (i : Fin 10) : Fin N := fn (ptsN l i)

theorem big_h3 : ∀ p1 p2 : Fin N, p1 ≠ p2 → big (mkL p1 p2) p1 = true ∧ big (mkL p1 p2) p2 = true := by
  decide +kernel

theorem big_h4 : ∀ l1 l2 : Fin N, l1 ≠ l2 → big l1 (mkP l1 l2) = true ∧ big l2 (mkP l1 l2) = true := by
  decide +kernel

theorem big_hc : ∀ l p : Fin N, big l p = true → ∃ i, pts l i = p := by
  decide +kernel

theorem big_hu : ∀ (l : Fin N) (i j : Fin 10), pts l i ≠ pts l j → mkL (pts l i) (pts l j) = l := by
  decide +kernel

theorem big_plane : isPlane big :=
  planeOf big mkL mkP (by decide +kernel) (by decide +kernel) big_h3 big_h4
    (h5_of_pts big mkL pts big_hc big_hu) ⟨fn 1, fn 0, fn 9, fn 1, fn 0, fn 9, by decide +kernel⟩

def emb (i : Fin (size 3)) : Fin N :=
  fn (if i.val < 9 then 9 * (i.val / 3) + i.val % 3 else if i.val < 12 then 81 + (i.val - 9) else 90)

def small : Inc (size 3) := fun l p => big (emb l) (emb p)

def fs (x : ℕ) : Fin (size 3) := ⟨x % size 3, Nat.mod_lt _ (by decide)⟩

def mkLs (p1 p2 : Fin (size 3)) : Fin (size 3) := fs (srch (fun l => small (fs l) p1 && small (fs l) p2) 13)
def mkPs (l1 l2 : Fin (size 3)) : Fin (size 3) := fs (srch (fun p => small l1 (fs p) && small l2 (fs p)) 13)

theorem small_plane : isPlane small :=
  planeOf small mkLs mkPs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨fs 1, fs 0, fs 3, fs 1, fs 0, fs 3, by decide +kernel⟩

def sigN (P p : ℕ) : ℕ :=
  if p < 81 then 9 * dg P (p / 9) + dg P (p % 9) else if p < 90 then 81 + dg P (p - 81) else 90

def sg (P : ℕ) (p : Fin N) : Fin N := fn (sigN P p)

theorem inv1 : Function.Involutive (sg P1) := by
  intro p; revert p; decide +kernel
theorem inv2 : Function.Involutive (sg P2) := by
  intro p; revert p; decide +kernel

theorem col1 : ∀ l p, big (sg P1 l) (sg P1 p) = big l p := by decide +kernel
theorem col2 : ∀ l p, big (sg P2 l) (sg P2 p) = big l p := by decide +kernel
theorem fix1 : ∀ p, sg P1 p = p ↔ ∃ i, emb i = p := by decide +kernel
theorem fix2 : ∀ p, sg P2 p = p ↔ ∃ i, emb i = p := by decide +kernel
theorem emb_inj : Function.Injective emb := by
  intro a b h; revert a b; decide +kernel

theorem fixes_of {P : ℕ} (hi : Function.Involutive (sg P))
    (hc : ∀ l p, big (sg P l) (sg P p) = big l p) (hf : ∀ p, sg P p = p ↔ ∃ i, emb i = p) :
    fixes big emb (hi.toPerm _) :=
  ⟨hi, ⟨hi.toPerm _, hc⟩, fun p => (hf p).trans Set.mem_range.symm⟩

end OMA.W247

theorem OMA.solution : type_of% @OMA.S_mo_433260.main := by
  refine ⟨3, by norm_num, OMA.W247.big, OMA.W247.small, OMA.W247.emb, OMA.W247.emb,
    OMA.W247.inv1.toPerm _, OMA.W247.inv2.toPerm _, OMA.W247.big_plane, OMA.W247.small_plane,
    OMA.W247.emb_inj, OMA.W247.emb_inj, fun _ _ => rfl, ?_,
    OMA.W247.fixes_of OMA.W247.inv1 OMA.W247.col1 OMA.W247.fix1,
    OMA.W247.fixes_of OMA.W247.inv2 OMA.W247.col2 OMA.W247.fix2⟩
  intro h
  have := congrArg (fun e : Equiv.Perm (Fin OMA.W247.N) => e (OMA.W247.fn 3)) h
  revert this
  decide +kernel
