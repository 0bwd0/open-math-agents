import OMAStatements.S_mo_370310
import Mathlib

open OMA.S_mo_370310

namespace OMA.P_mo_370310

private def isVarSide {n m : ℕ} : Vert n m → Prop
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => True
  | _ => False

private def isClsSide {n m : ℕ} : Vert n m → Prop
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => True
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => True
  | _ => False

private lemma not_both_sides {n m : ℕ} {v : Vert n m} :
    isVarSide v → isClsSide v → False := by
  rcases v with ⟨⟩ | ⟨⟩ | i | ⟨i, b⟩ | j | ⟨j, k⟩ <;> simp [isVarSide, isClsSide]

private lemma adj_src_varHub0 {n m : ℕ} :
    (redGraph n m).Adj vSrc (varHub 0) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [vSrc, varHub], Or.inl rfl⟩

private lemma adj_varHub_last_dst {n m : ℕ} :
    (redGraph n m).Adj (varHub (Fin.last n)) vDst := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [varHub, vDst], Or.inl rfl⟩

private lemma adj_varHub_varLit {n m : ℕ} (i : Fin n) (b : Bool) :
    (redGraph n m).Adj (varHub i.castSucc) (varLit i b) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [varHub, varLit], Or.inl rfl⟩

private lemma adj_varLit_varHub {n m : ℕ} (i : Fin n) (b : Bool) :
    (redGraph n m).Adj (varLit i b) (varHub i.succ) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [varLit, varHub], Or.inl rfl⟩

private lemma adj_src_clsHub0 {n m : ℕ} :
    (redGraph n m).Adj vSrc (clsHub 0) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [vSrc, clsHub], Or.inl rfl⟩

private lemma adj_clsHub_last_dst {n m : ℕ} :
    (redGraph n m).Adj (clsHub (Fin.last m)) vDst := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [clsHub, vDst], Or.inl rfl⟩

private lemma adj_clsHub_clsLit {n m : ℕ} (j : Fin m) (k : Fin 3) :
    (redGraph n m).Adj (clsHub j.castSucc) (clsLit j k) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [clsHub, clsLit], Or.inl rfl⟩

private lemma adj_clsLit_clsHub {n m : ℕ} (j : Fin m) (k : Fin 3) :
    (redGraph n m).Adj (clsLit j k) (clsHub j.succ) := by
  rw [redGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [clsLit, clsHub], Or.inl rfl⟩

private lemma adj_vSrc_iff {n m : ℕ} {v : Vert n m} :
    (redGraph n m).Adj vSrc v ↔ v = varHub 0 ∨ v = clsHub 0 := by
  constructor
  · intro h
    rw [redGraph, SimpleGraph.fromRel_adj] at h
    rcases v with ⟨⟩ | ⟨⟩ | i | ⟨i, b⟩ | j | ⟨j, k⟩
    · exact absurd rfl h.1
    · simp [vSrc, dirEdge] at h
    · simp only [vSrc, dirEdge, or_false] at h
      exact Or.inl (congrArg varHub h.2)
    · simp [vSrc, dirEdge] at h
    · simp only [vSrc, dirEdge, or_false] at h
      exact Or.inr (congrArg clsHub h.2)
    · simp [vSrc, dirEdge] at h
  · rintro (rfl | rfl)
    · exact adj_src_varHub0
    · exact adj_src_clsHub0

private lemma adj_varSide_next {n m : ℕ} {u v : Vert n m}
    (hu : isVarSide u) (h : (redGraph n m).Adj u v) :
    v = vSrc ∨ v = vDst ∨ isVarSide v := by
  rw [redGraph, SimpleGraph.fromRel_adj] at h
  rcases u with ⟨⟩ | ⟨⟩ | i | ⟨i, b⟩ | j | ⟨j, k⟩ <;>
    rcases v with ⟨⟩ | ⟨⟩ | i' | ⟨i', b'⟩ | j' | ⟨j', k'⟩ <;>
    simp [isVarSide, dirEdge, vSrc, vDst] at hu h ⊢

private lemma adj_clsSide_next {n m : ℕ} {u v : Vert n m}
    (hu : isClsSide u) (h : (redGraph n m).Adj u v) :
    v = vSrc ∨ v = vDst ∨ isClsSide v := by
  rw [redGraph, SimpleGraph.fromRel_adj] at h
  rcases u with ⟨⟩ | ⟨⟩ | i | ⟨i, b⟩ | j | ⟨j, k⟩ <;>
    rcases v with ⟨⟩ | ⟨⟩ | i' | ⟨i', b'⟩ | j' | ⟨j', k'⟩ <;>
    simp [isClsSide, dirEdge, vSrc, vDst] at hu h ⊢

private lemma no_single_good {n m : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) :
    NoSingleGoodPath (redGraph n m) vSrc vDst (redOp φ) := by
  rintro ⟨p, _, hgood⟩
  cases p with
  | @cons _ v _ hadj p' =>
    rcases adj_vSrc_iff.mp hadj with rfl | rfl
    · have h0 := hgood (Sum.inl ()) s(vSrc, varHub 0) (by simp)
      exact h0 rfl
    · have h1 := hgood (Sum.inr (Sum.inl ())) s(vSrc, clsHub 0) (by simp)
      exact h1 rfl

/-! ### Forward direction: `IsSat φ → HasGoodPair` -/

private def varWalk {n m : ℕ} (α : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (redGraph n m).Walk (varHub ⟨n - k, by omega⟩) vDst
  | 0, _ =>
      SimpleGraph.Walk.cons
        (by
          have h : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
          rw [h]; exact adj_varHub_last_dst)
        SimpleGraph.Walk.nil
  | k + 1, hk =>
      let i : Fin n := ⟨n - (k + 1), by omega⟩
      have h1 : (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) = i.castSucc := by ext; simp [i]
      have h2 : i.succ = (⟨n - k, by omega⟩ : Fin (n + 1)) := by ext; simp [i]; omega
      SimpleGraph.Walk.cons
        (by rw [h1]; exact adj_varHub_varLit i (α i))
        (SimpleGraph.Walk.cons
          (by rw [← h2]; exact adj_varLit_varHub i (α i))
          (varWalk α k (by omega)))

private lemma varWalk_support {n m : ℕ} (α : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : Vert n m),
      v ∈ (varWalk (m := m) α k hk).support →
        v = vDst ∨
        (∃ r : Fin (n + 1), v = varHub r ∧ n - k ≤ r.val) ∨
        (∃ i : Fin n, v = varLit i (α i) ∧ n - k ≤ i.val)
  | 0, hk, v, hv => by
      simp only [varWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨⟨n - 0, by omega⟩, rfl, le_rfl⟩)
      · exact Or.inl rfl
  | k + 1, hk, v, hv => by
      simp only [varWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'
      · exact Or.inr (Or.inl ⟨⟨n - (k + 1), by omega⟩, rfl, le_rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨n - (k + 1), by omega⟩, rfl, le_rfl⟩)
      · rcases varWalk_support α k (by omega) v hv' with rfl | ⟨r, rfl, hr⟩ | ⟨i, rfl, hi⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl, by omega⟩)
        · exact Or.inr (Or.inr ⟨i, rfl, by omega⟩)

private lemma varWalk_isPath {n m : ℕ} (α : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n), (varWalk (m := m) α k hk).IsPath
  | 0, hk => by
      rw [SimpleGraph.Walk.isPath_def]
      simp [varWalk, varHub, vDst]
  | k + 1, hk => by
      have ih := varWalk_isPath (m := m) α k (by omega)
      rw [SimpleGraph.Walk.isPath_def] at ih ⊢
      simp only [varWalk, SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by simp [varHub, varLit], ?_⟩, ?_, ih⟩
      · intro hmem
        rcases varWalk_support α k (by omega) _ hmem with h | ⟨r, hr, hle⟩ | ⟨i, hi, _⟩
        · simp [varHub, vDst] at h
        · have heq : (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) = r := by
            simpa [varHub] using hr
          have := congrArg Fin.val heq
          simp at this
          omega
        · simp [varHub, varLit] at hi
      · intro hmem
        rcases varWalk_support α k (by omega) _ hmem with h | ⟨r, hr, _⟩ | ⟨i, hi, hle⟩
        · simp [varLit, vDst] at h
        · simp [varLit, varHub] at hr
        · have heq : (⟨n - (k + 1), by omega⟩ : Fin n) = i :=
            (by simpa [varLit] using hi : _ ∧ _).1
          have := congrArg Fin.val heq
          simp at this
          omega

private lemma varWalk_edges {n m : ℕ} (α : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (e : Sym2 (Vert n m)),
      e ∈ (varWalk (m := m) α k hk).edges →
        e = s(varHub (Fin.last n), vDst) ∨
        (∃ i : Fin n, e = s(varHub i.castSucc, varLit i (α i)) ∨
                      e = s(varLit i (α i), varHub i.succ))
  | 0, hk, e, he => by
      simp only [varWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he
      left
      exact he
  | k + 1, hk, e, he => by
      simp only [varWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · right
        refine ⟨⟨n - (k + 1), by omega⟩, Or.inl ?_⟩
        rfl
      · right
        refine ⟨⟨n - (k + 1), by omega⟩, Or.inr ?_⟩
        have h2 : (⟨n - (k + 1), by omega⟩ : Fin n).succ = (⟨n - k, by omega⟩ : Fin (n + 1)) := by
          ext; simp; omega
        rw [h2]
      · exact varWalk_edges α k (by omega) e he'

private def varPath {n m : ℕ} (α : Fin n → Bool) :
    (redGraph n m).Walk vSrc vDst :=
  SimpleGraph.Walk.cons
    (by
      have h : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
      rw [h]; exact adj_src_varHub0)
    (varWalk α n le_rfl)

private lemma varPath_isPath {n m : ℕ} (α : Fin n → Bool) :
    (varPath (m := m) α).IsPath := by
  have hp := varWalk_isPath (m := m) α n le_rfl
  rw [SimpleGraph.Walk.isPath_def] at hp ⊢
  simp only [varPath, SimpleGraph.Walk.support_cons, List.nodup_cons]
  refine ⟨?_, hp⟩
  intro hmem
  rcases varWalk_support α n le_rfl vSrc hmem with h | ⟨r, hr, _⟩ | ⟨i, hi, _⟩
  · simp [vSrc, vDst] at h
  · simp [vSrc, varHub] at hr
  · simp [vSrc, varLit] at hi

private lemma varPath_support {n m : ℕ} (α : Fin n → Bool) {v : Vert n m}
    (hv : v ∈ (varPath (m := m) α).support) :
    v = vSrc ∨ v = vDst ∨ isVarSide v := by
  simp only [varPath, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hv'
  · exact Or.inl rfl
  · rcases varWalk_support α n le_rfl v hv' with rfl | ⟨r, rfl, _⟩ | ⟨i, rfl, _⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr trivial)
    · exact Or.inr (Or.inr trivial)

private lemma varPath_edges {n m : ℕ} (α : Fin n → Bool) {e : Sym2 (Vert n m)}
    (he : e ∈ (varPath (m := m) α).edges) :
    e = s(vSrc, varHub 0) ∨
    e = s(varHub (Fin.last n), vDst) ∨
    (∃ i : Fin n, e = s(varHub i.castSucc, varLit i (α i)) ∨
                  e = s(varLit i (α i), varHub i.succ)) := by
  simp only [varPath, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | he'
  · left
    have h : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
    rw [h]
  · exact Or.inr (varWalk_edges α n le_rfl e he')

private def clsWalk {n m : ℕ} (ch : Fin m → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (redGraph n m).Walk (clsHub ⟨m - k, by omega⟩) vDst
  | 0, _ =>
      SimpleGraph.Walk.cons
        (by
          have h : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
          rw [h]; exact adj_clsHub_last_dst)
        SimpleGraph.Walk.nil
  | k + 1, hk =>
      let j : Fin m := ⟨m - (k + 1), by omega⟩
      have h1 : (⟨m - (k + 1), by omega⟩ : Fin (m + 1)) = j.castSucc := by ext; simp [j]
      have h2 : j.succ = (⟨m - k, by omega⟩ : Fin (m + 1)) := by ext; simp [j]; omega
      SimpleGraph.Walk.cons
        (by rw [h1]; exact adj_clsHub_clsLit j (ch j))
        (SimpleGraph.Walk.cons
          (by rw [← h2]; exact adj_clsLit_clsHub j (ch j))
          (clsWalk ch k (by omega)))

private lemma clsWalk_support {n m : ℕ} (ch : Fin m → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ m) (v : Vert n m),
      v ∈ (clsWalk (n := n) ch k hk).support →
        v = vDst ∨
        (∃ r : Fin (m + 1), v = clsHub r ∧ m - k ≤ r.val) ∨
        (∃ j : Fin m, v = clsLit j (ch j) ∧ m - k ≤ j.val)
  | 0, hk, v, hv => by
      simp only [clsWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨⟨m - 0, by omega⟩, rfl, le_rfl⟩)
      · exact Or.inl rfl
  | k + 1, hk, v, hv => by
      simp only [clsWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'
      · exact Or.inr (Or.inl ⟨⟨m - (k + 1), by omega⟩, rfl, le_rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨m - (k + 1), by omega⟩, rfl, le_rfl⟩)
      · rcases clsWalk_support ch k (by omega) v hv' with rfl | ⟨r, rfl, hr⟩ | ⟨j, rfl, hj⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl, by omega⟩)
        · exact Or.inr (Or.inr ⟨j, rfl, by omega⟩)

private lemma clsWalk_isPath {n m : ℕ} (ch : Fin m → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ m), (clsWalk (n := n) ch k hk).IsPath
  | 0, hk => by
      rw [SimpleGraph.Walk.isPath_def]
      simp [clsWalk, clsHub, vDst]
  | k + 1, hk => by
      have ih := clsWalk_isPath (n := n) ch k (by omega)
      rw [SimpleGraph.Walk.isPath_def] at ih ⊢
      simp only [clsWalk, SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by simp [clsHub, clsLit], ?_⟩, ?_, ih⟩
      · intro hmem
        rcases clsWalk_support ch k (by omega) _ hmem with h | ⟨r, hr, hle⟩ | ⟨j, hj, _⟩
        · simp [clsHub, vDst] at h
        · have heq : (⟨m - (k + 1), by omega⟩ : Fin (m + 1)) = r := by
            simpa [clsHub] using hr
          have := congrArg Fin.val heq
          simp at this
          omega
        · simp [clsHub, clsLit] at hj
      · intro hmem
        rcases clsWalk_support ch k (by omega) _ hmem with h | ⟨r, hr, _⟩ | ⟨j, hj, hle⟩
        · simp [clsLit, vDst] at h
        · simp [clsLit, clsHub] at hr
        · have heq : (⟨m - (k + 1), by omega⟩ : Fin m) = j :=
            (by simpa [clsLit] using hj : _ ∧ _).1
          have := congrArg Fin.val heq
          simp at this
          omega

private lemma clsWalk_edges {n m : ℕ} (ch : Fin m → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ m) (e : Sym2 (Vert n m)),
      e ∈ (clsWalk (n := n) ch k hk).edges →
        e = s(clsHub (Fin.last m), vDst) ∨
        (∃ j : Fin m, e = s(clsHub j.castSucc, clsLit j (ch j)) ∨
                      e = s(clsLit j (ch j), clsHub j.succ))
  | 0, hk, e, he => by
      simp only [clsWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he
      left
      exact he
  | k + 1, hk, e, he => by
      simp only [clsWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · right
        refine ⟨⟨m - (k + 1), by omega⟩, Or.inl ?_⟩
        rfl
      · right
        refine ⟨⟨m - (k + 1), by omega⟩, Or.inr ?_⟩
        have h2 : (⟨m - (k + 1), by omega⟩ : Fin m).succ = (⟨m - k, by omega⟩ : Fin (m + 1)) := by
          ext; simp; omega
        rw [h2]
      · exact clsWalk_edges ch k (by omega) e he'

private def clsPath {n m : ℕ} (ch : Fin m → Fin 3) :
    (redGraph n m).Walk vSrc vDst :=
  SimpleGraph.Walk.cons
    (by
      have h : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
      rw [h]; exact adj_src_clsHub0)
    (clsWalk ch m le_rfl)

private lemma clsPath_isPath {n m : ℕ} (ch : Fin m → Fin 3) :
    (clsPath (n := n) ch).IsPath := by
  have hp := clsWalk_isPath (n := n) ch m le_rfl
  rw [SimpleGraph.Walk.isPath_def] at hp ⊢
  simp only [clsPath, SimpleGraph.Walk.support_cons, List.nodup_cons]
  refine ⟨?_, hp⟩
  intro hmem
  rcases clsWalk_support ch m le_rfl vSrc hmem with h | ⟨r, hr, _⟩ | ⟨j, hj, _⟩
  · simp [vSrc, vDst] at h
  · simp [vSrc, clsHub] at hr
  · simp [vSrc, clsLit] at hj

private lemma clsPath_support {n m : ℕ} (ch : Fin m → Fin 3) {v : Vert n m}
    (hv : v ∈ (clsPath (n := n) ch).support) :
    v = vSrc ∨ v = vDst ∨ isClsSide v := by
  simp only [clsPath, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hv'
  · exact Or.inl rfl
  · rcases clsWalk_support ch m le_rfl v hv' with rfl | ⟨r, rfl, _⟩ | ⟨j, rfl, _⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr trivial)
    · exact Or.inr (Or.inr trivial)

private lemma clsPath_edges {n m : ℕ} (ch : Fin m → Fin 3) {e : Sym2 (Vert n m)}
    (he : e ∈ (clsPath (n := n) ch).edges) :
    e = s(vSrc, clsHub 0) ∨
    e = s(clsHub (Fin.last m), vDst) ∨
    (∃ j : Fin m, e = s(clsHub j.castSucc, clsLit j (ch j)) ∨
                  e = s(clsLit j (ch j), clsHub j.succ)) := by
  simp only [clsPath, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | he'
  · left
    have h : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
    rw [h]
  · exact Or.inr (clsWalk_edges ch m le_rfl e he')

private lemma sat_to_goodPair {n m : ℕ} {φ : Fin m → Fin 3 → Fin n × Bool}
    (hsat : IsSat φ) :
    HasGoodPair (redGraph n m) vSrc vDst (redOp φ) := by
  rcases hsat with ⟨α, hα⟩
  choose ch hch using hα
  refine ⟨varPath α, clsPath ch, varPath_isPath α, clsPath_isPath ch, ?_, ?_⟩
  · intro v hv1 hv2
    rcases varPath_support α hv1 with rfl | rfl | hvs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases clsPath_support ch hv2 with rfl | rfl | hcs
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (not_both_sides hvs hcs).elim
  · intro τ
    rcases τ with ⟨⟩ | ⟨⟩ | ⟨j, k⟩
    · right
      intro e he
      rcases clsPath_edges ch he with rfl | rfl | ⟨j', rfl | rfl⟩ <;>
        simp [redOp, vSrc, vDst, varHub, clsHub, clsLit]
    · left
      intro e he
      rcases varPath_edges α he with rfl | rfl | ⟨i', rfl | rfl⟩ <;>
        simp [redOp, vSrc, vDst, varHub, varLit, clsHub]
    · by_cases hk : k = ch j
      · left
        intro e he
        have hval : α (φ j k).1 = (φ j k).2 := by rw [hk]; exact hch j
        dsimp only [redOp]
        rcases varPath_edges α he with rfl | rfl | ⟨i', rfl | rfl⟩
        · simp [vSrc, varHub, varLit, clsHub, clsLit]
        · simp [vDst, varHub, varLit, clsHub, clsLit]
        · refine ⟨?_, by simp [varHub, varLit, clsHub, clsLit]⟩
          intro heq
          simp only [Sym2.eq_iff, varHub, varLit, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, reduceCtorEq, false_and, or_false] at heq
          obtain ⟨_, rfl, hb⟩ := heq
          rw [hval] at hb
          cases (φ j k).2 <;> simp at hb
        · refine ⟨?_, by simp [varHub, varLit, clsHub, clsLit]⟩
          intro heq
          simp only [Sym2.eq_iff, varHub, varLit, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, reduceCtorEq, false_and, false_or] at heq
          obtain ⟨⟨rfl, hb⟩, _⟩ := heq
          rw [hval] at hb
          cases (φ j k).2 <;> simp at hb
      · right
        intro e he
        dsimp only [redOp]
        rcases clsPath_edges ch he with rfl | rfl | ⟨j', rfl | rfl⟩
        · simp [vSrc, varHub, varLit, clsHub, clsLit]
        · simp [vDst, varHub, varLit, clsHub, clsLit]
        · refine ⟨by simp [varHub, varLit, clsHub, clsLit], ?_⟩
          intro heq
          simp only [Sym2.eq_iff, clsHub, clsLit, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, reduceCtorEq, false_and, or_false] at heq
          obtain ⟨_, rfl, hkj⟩ := heq
          exact hk hkj.symm
        · refine ⟨by simp [varHub, varLit, clsHub, clsLit], ?_⟩
          intro heq
          simp only [Sym2.eq_iff, clsHub, clsLit, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, reduceCtorEq, false_and, false_or] at heq
          obtain ⟨⟨rfl, hkj⟩, _⟩ := heq
          exact hk hkj.symm

/-! ### Backward direction: `HasGoodPair → IsSat φ` -/

private lemma exists_cut_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : V → Prop) (p : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b, G.Adj a b ∧ s(a, b) ∈ p.edges ∧ a ∈ p.support ∧ b ∈ p.support ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a w _ hadj p' ih =>
    by_cases hw : P w
    · obtain ⟨x, y, hxy, he, hx, hy, hPx, hPy⟩ := ih hw hv
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ he, List.mem_cons_of_mem _ hx,
        List.mem_cons_of_mem _ hy, hPx, hPy⟩
    · exact ⟨a, w, hadj, List.mem_cons_self, List.mem_cons_self,
        List.mem_cons_of_mem _ p'.start_mem_support, hu, hw⟩

private lemma path_to_self_nil {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsPath) : p = SimpleGraph.Walk.nil := by
  cases p with
  | nil => rfl
  | @cons _ w _ _ p' =>
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
    exact (hp.1 p'.end_mem_support).elim

private lemma varSide_walk_support {n m : ℕ} {u w : Vert n m}
    (q : (redGraph n m).Walk u w) (hw : w = vDst) (hq : q.IsPath)
    (hu : isVarSide u) (hsrc : vSrc ∉ q.support) :
    ∀ v ∈ q.support, v = vDst ∨ isVarSide v := by
  induction q with
  | nil =>
    intro v hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl (hv.trans hw)
  | @cons a b _ hadj q' ih =>
    have hq' : q'.IsPath := hq.of_cons
    have hsrc' : vSrc ∉ q'.support := fun h => hsrc (List.mem_cons_of_mem _ h)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inr hu
    · rcases adj_varSide_next hu hadj with rfl | rfl | hb
      · exact (hsrc' q'.start_mem_support).elim
      · subst hw
        have hnil := path_to_self_nil hq'
        subst hnil
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv'
        exact Or.inl hv'
      · exact ih hw hq' hb hsrc' v hv'

private lemma clsSide_walk_support {n m : ℕ} {u w : Vert n m}
    (q : (redGraph n m).Walk u w) (hw : w = vDst) (hq : q.IsPath)
    (hu : isClsSide u) (hsrc : vSrc ∉ q.support) :
    ∀ v ∈ q.support, v = vDst ∨ isClsSide v := by
  induction q with
  | nil =>
    intro v hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl (hv.trans hw)
  | @cons a b _ hadj q' ih =>
    have hq' : q'.IsPath := hq.of_cons
    have hsrc' : vSrc ∉ q'.support := fun h => hsrc (List.mem_cons_of_mem _ h)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inr hu
    · rcases adj_clsSide_next hu hadj with rfl | rfl | hb
      · exact (hsrc' q'.start_mem_support).elim
      · subst hw
        have hnil := path_to_self_nil hq'
        subst hnil
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv'
        exact Or.inl hv'
      · exact ih hw hq' hb hsrc' v hv'

private def beforeVar {n m : ℕ} (i : Fin n) : Vert n m → Prop
  | Sum.inl () => True
  | Sum.inr (Sum.inr (Sum.inl r)) => r.val ≤ i.val
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, _)))) => r.val < i.val
  | _ => False

private def beforeCls {n m : ℕ} (j : Fin m) : Vert n m → Prop
  | Sum.inl () => True
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))) => r.val ≤ j.val
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, _))))) => r.val < j.val
  | _ => False

private lemma varSide_crosses_var {n m : ℕ} (p : (redGraph n m).Walk vSrc vDst)
    (hsupp : ∀ v ∈ p.support, v = vSrc ∨ v = vDst ∨ isVarSide v) (i : Fin n) :
    ∃ b : Bool, s(varHub i.castSucc, varLit i b) ∈ p.edges := by
  obtain ⟨a, b, hadj, he, ha_mem, hb_mem, hPa, hPb⟩ :=
    exists_cut_edge (beforeVar i) p trivial (by simp [beforeVar])
  rw [redGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hsupp a ha_mem with rfl | rfl | haV
  · rcases hsupp b hb_mem with rfl | rfl | hbV
    · exact (hadj.1 rfl).elim
    · simp [vSrc, vDst, dirEdge] at hadj
    · rcases b with ⟨⟩ | ⟨⟩ | r | ⟨r, bv⟩ | j | ⟨j, k⟩
      all_goals simp [isVarSide, vSrc, dirEdge] at hbV hadj
      subst hadj
      exact (hPb (Nat.zero_le _)).elim
  · simp [beforeVar] at hPa
  · rcases a with ⟨⟩ | ⟨⟩ | r | ⟨r, ba⟩ | j | ⟨j, k⟩
    all_goals simp [isVarSide] at haV
    · rcases hsupp b hb_mem with rfl | rfl | hbV
      · exact (hPb trivial).elim
      · simp [vDst, dirEdge] at hadj
        have hlast : r = Fin.last n := hadj
        simp [beforeVar] at hPa
        subst hlast
        simp [Fin.last] at hPa
        omega
      · rcases b with ⟨⟩ | ⟨⟩ | r' | ⟨r', bb⟩ | j' | ⟨j', k'⟩
        all_goals simp [isVarSide, dirEdge] at hbV hadj
        simp only [beforeVar] at hPa hPb
        rcases hadj with rfl | rfl
        · have heq : r' = i := Fin.ext (by simp at hPa; omega)
          subst heq
          exact ⟨bb, he⟩
        · simp at hPa
          exact (hPb (by omega)).elim
    · rcases hsupp b hb_mem with rfl | rfl | hbV
      · exact (hPb trivial).elim
      · simp [dirEdge, vDst] at hadj
      · rcases b with ⟨⟩ | ⟨⟩ | r' | ⟨r', bb⟩ | j' | ⟨j', k'⟩
        all_goals simp [isVarSide, dirEdge] at hbV hadj
        simp only [beforeVar] at hPa hPb
        rcases hadj with rfl | rfl
        · exact (hPb (by simp; omega)).elim
        · exact (hPb (by simp; omega)).elim

private lemma clsSide_crosses_cls {n m : ℕ} (p : (redGraph n m).Walk vSrc vDst)
    (hsupp : ∀ v ∈ p.support, v = vSrc ∨ v = vDst ∨ isClsSide v) (j : Fin m) :
    ∃ k : Fin 3, s(clsHub j.castSucc, clsLit j k) ∈ p.edges := by
  obtain ⟨a, b, hadj, he, ha_mem, hb_mem, hPa, hPb⟩ :=
    exists_cut_edge (beforeCls j) p trivial (by simp [beforeCls])
  rw [redGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hsupp a ha_mem with rfl | rfl | haC
  · rcases hsupp b hb_mem with rfl | rfl | hbC
    · exact (hadj.1 rfl).elim
    · simp [vSrc, vDst, dirEdge] at hadj
    · rcases b with ⟨⟩ | ⟨⟩ | i | ⟨i, bv⟩ | r | ⟨r, k⟩
      all_goals simp [isClsSide, vSrc, dirEdge] at hbC hadj
      subst hadj
      exact (hPb (Nat.zero_le _)).elim
  · simp [beforeCls] at hPa
  · rcases a with ⟨⟩ | ⟨⟩ | i | ⟨i, ba⟩ | r | ⟨r, ka⟩
    all_goals simp [isClsSide] at haC
    · rcases hsupp b hb_mem with rfl | rfl | hbC
      · exact (hPb trivial).elim
      · simp [vDst, dirEdge] at hadj
        have hlast : r = Fin.last m := hadj
        simp [beforeCls] at hPa
        subst hlast
        simp [Fin.last] at hPa
        omega
      · rcases b with ⟨⟩ | ⟨⟩ | i' | ⟨i', bb⟩ | r' | ⟨r', kb⟩
        all_goals simp [isClsSide, dirEdge] at hbC hadj
        simp only [beforeCls] at hPa hPb
        rcases hadj with rfl | rfl
        · have heq : r' = j := Fin.ext (by simp at hPa; omega)
          subst heq
          exact ⟨kb, he⟩
        · simp at hPa
          exact (hPb (by omega)).elim
    · rcases hsupp b hb_mem with rfl | rfl | hbC
      · exact (hPb trivial).elim
      · simp [dirEdge, vDst] at hadj
      · rcases b with ⟨⟩ | ⟨⟩ | i' | ⟨i', bb⟩ | r' | ⟨r', kb⟩
        all_goals simp [isClsSide, dirEdge] at hbC hadj
        simp only [beforeCls] at hPa hPb
        rcases hadj with rfl | rfl
        · exact (hPb (by simp; omega)).elim
        · exact (hPb (by simp; omega)).elim

private lemma classify_path {n m : ℕ} (p : (redGraph n m).Walk vSrc vDst) (hp : p.IsPath) :
    (varHub 0 ∈ p.support ∧ ∀ v ∈ p.support, v = vSrc ∨ v = vDst ∨ isVarSide v) ∨
    (clsHub 0 ∈ p.support ∧ ∀ v ∈ p.support, v = vSrc ∨ v = vDst ∨ isClsSide v) := by
  cases p with
  | @cons _ w _ hadj q =>
    have hq : q.IsPath := hp.of_cons
    have hsrc : vSrc ∉ q.support := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
      exact hp.1
    rcases adj_vSrc_iff.mp hadj with rfl | rfl
    · left
      refine ⟨List.mem_cons_of_mem _ q.start_mem_support, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (varSide_walk_support q rfl hq trivial hsrc v hv')
    · right
      refine ⟨List.mem_cons_of_mem _ q.start_mem_support, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (clsSide_walk_support q rfl hq trivial hsrc v hv')

private lemma sat_of_sides {n m : ℕ} {φ : Fin m → Fin 3 → Fin n × Bool}
    (pV pC : (redGraph n m).Walk vSrc vDst)
    (hV : ∀ v ∈ pV.support, v = vSrc ∨ v = vDst ∨ isVarSide v)
    (hC : ∀ v ∈ pC.support, v = vSrc ∨ v = vDst ∨ isClsSide v)
    (hcov : ∀ τ : Period m, GoodAt (redOp φ) τ pV ∨ GoodAt (redOp φ) τ pC) :
    IsSat φ := by
  choose α hα using varSide_crosses_var pV hV
  refine ⟨α, fun j => ?_⟩
  obtain ⟨k, hk⟩ := clsSide_crosses_cls pC hC j
  refine ⟨k, ?_⟩
  rcases hcov (Sum.inr (Sum.inr (j, k))) with hgoodV | hgoodC
  · have hne := (hgoodV _ (hα (φ j k).1)).1
    have hb : α (φ j k).1 ≠ !(φ j k).2 := by
      intro heq
      apply hne
      rw [heq]
    cases h1 : α (φ j k).1 <;> cases h2 : (φ j k).2 <;> simp_all
  · exact ((hgoodC _ hk).2 rfl).elim

private lemma goodPair_to_sat {n m : ℕ} {φ : Fin m → Fin 3 → Fin n × Bool}
    (hpair : HasGoodPair (redGraph n m) vSrc vDst (redOp φ)) :
    IsSat φ := by
  rcases hpair with ⟨p₁, p₂, hp₁, hp₂, hdisj, hcov⟩
  rcases classify_path p₁ hp₁ with ⟨h1v, h1s⟩ | ⟨h1c, h1s⟩
  · rcases classify_path p₂ hp₂ with ⟨h2v, _⟩ | ⟨_, h2s⟩
    · have := hdisj (varHub 0) h1v h2v
      simp [varHub, vSrc, vDst] at this
    · exact sat_of_sides p₁ p₂ h1s h2s hcov
  · rcases classify_path p₂ hp₂ with ⟨_, h2s⟩ | ⟨h2c, _⟩
    · exact sat_of_sides p₂ p₁ h2s h1s (fun τ => (hcov τ).symm)
    · have := hdisj (clsHub 0) h1c h2c
      simp [clsHub, vSrc, vDst] at this

end OMA.P_mo_370310

theorem OMA.solution : type_of% @OMA.S_mo_370310.main := by
  intro n m φ
  refine ⟨?_, ?_, OMA.P_mo_370310.no_single_good φ,
    ⟨OMA.P_mo_370310.sat_to_goodPair, OMA.P_mo_370310.goodPair_to_sat⟩⟩
  · simp [Vert]; omega
  · simp [Period]; omega
