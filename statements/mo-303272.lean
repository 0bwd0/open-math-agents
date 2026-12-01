import Mathlib

/-! # On the laplacian of connected, undirected, multigraphs without loops
https://mathoverflow.net/questions/303272

Use degree-preserving graph maps which cover every neighbor exactly once locally.
Composition and identities are those of vertex functions. -/
namespace OMA.S_mo_303272

structure Graph where
  n : ℕ
  mult : Fin n → Fin n → ℕ
  symm : ∀ i j, mult i j = mult j i
  loopless : ∀ i, mult i i = 0
  connected : 0 < n ∧ ∀ i j, Relation.ReflTransGen (fun u v => 0 < mult u v) i j

abbrev V (G : Graph) := Fin G.n

def degree (G : Graph) (i : V G) : ℤ := ∑ j, (G.mult i j : ℤ)
def adj (G : Graph) (i j : V G) : ℤ := if G.mult i j = 0 then 0 else 1
def lap (G : Graph) (i j : V G) : ℤ := (if i = j then degree G i else 0) - adj G i j
def lattice (G : Graph) : AddSubgroup (V G → ℤ) :=
  AddSubgroup.closure (Set.range (fun j i => lap G i j))

def Mor (G H : Graph) (f : V G → V H) : Prop :=
  (∀ i j, 0 < G.mult i j → 0 < H.mult (f i) (f j)) ∧
  (∀ i, degree G i = degree H (f i)) ∧
  ∀ i b, (∑ j, if f j = b then adj G i j else 0) = adj H (f i) b

theorem main : (∀ G, Mor G G id) ∧
    (∀ {G H K} {f : V G → V H} {g : V H → V K}, Mor G H f → Mor H K g → Mor G K (g ∘ f)) ∧
    ∃ F : ∀ {G H} (f : V G → V H), Mor G H f → lattice H →+ lattice G,
      (∀ {G H} (f : V G → V H) (h : Mor G H f) (x : lattice H) (i : V G),
        (F f h x).val i = x.val (f i)) ∧
      (∀ G (h : Mor G G id), F id h = AddMonoidHom.id _) ∧
      (∀ {G H K} {f : V G → V H} {g : V H → V K} (hf : Mor G H f) (hg : Mor H K g)
        (hgf : Mor G K (g ∘ f)), F (g ∘ f) hgf = (F f hf).comp (F g hg)) := by sorry

end OMA.S_mo_303272
