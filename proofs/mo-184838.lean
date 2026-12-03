import OMAStatements.S_mo_184838

open OMA.S_mo_184838

private lemma choices_succ_succ (k : ℕ) : (choices (k + 2)).length = (k + 2) / 2 := by
  simp [choices]

private lemma seqs_length_succ (n : ℕ) :
    (seqs (n + 1)).length = (seqs n).length * (choices (n + 1)).length := by
  simp only [seqs, List.length_flatMap, List.length_map]
  induction (seqs n) with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private lemma seqs_card (n : ℕ) :
    (seqs (2 * n + 1)).length = (n.factorial) ^ 2 ∧
      (seqs (2 * n + 2)).length = n.factorial * (n + 1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : (seqs (2 * (n + 1) + 1)).length = ((n + 1).factorial) ^ 2 := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, seqs_length_succ, ih.2]
      rw [show 2 * n + 2 + 1 = (2 * n + 1) + 2 by omega, choices_succ_succ]
      rw [show (2 * n + 1 + 2) / 2 = n + 1 by omega]
      rw [Nat.factorial_succ]
      ring
    have h2 : (seqs (2 * (n + 1) + 2)).length = (n + 1).factorial * (n + 2).factorial := by
      rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, seqs_length_succ, h1]
      rw [show 2 * (n + 1) + 1 + 1 = (2 * n + 2) + 2 by omega, choices_succ_succ]
      rw [show (2 * n + 2 + 2) / 2 = n + 2 by omega]
      rw [Nat.factorial_succ (n + 1)]
      ring
    exact ⟨h1, h2⟩

private lemma mem_seqs_length {n : ℕ} {d : List ℕ} (hd : d ∈ seqs n) : d.length = n := by
  induction n generalizing d with
  | zero =>
    simp [seqs] at hd
    simp [hd]
  | succ n ih =>
    simp only [seqs, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨d', hd', x, _, rfl⟩ := hd
    simp [ih hd']

private def absDiff (a b : ℕ) : ℕ := (b - a) + (a - b)

private def stepDiag : List ℕ → ℕ → List ℕ
  | [], x => [x]
  | a :: t, x => x :: stepDiag t (absDiff a x)

private def diagRec : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, l => match l.getLast? with
    | none => []
    | some a => a :: diagRec n (diffs l)

private lemma diffs_length (l : List ℕ) : (diffs l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    simp only [diffs, List.length_cons]
    have := diffs_length (b :: t)
    simp only [List.length_cons] at this
    omega

private lemma diffs_append_singleton (l : List ℕ) (hl : l ≠ []) (x : ℕ) :
    diffs (l ++ [x]) = diffs l ++ [absDiff (l.getLast hl) x] := by
  match l with
  | [] => exact absurd rfl hl
  | [a] => rfl
  | a :: b :: t =>
    simp only [List.cons_append, diffs]
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    change (b - a + (a - b)) :: diffs ((b :: t) ++ [x]) =
      (b - a + (a - b)) :: (diffs (b :: t) ++ [absDiff ((a :: b :: t).getLast hl) x])
    rw [diffs_append_singleton (b :: t) hbt x]
    simp [List.getLast_cons hbt]

private lemma diagRec_length {n : ℕ} {l : List ℕ} (hl : l.length = n) :
    (diagRec n l).length = n := by
  induction n generalizing l with
  | zero => simp [diagRec]
  | succ n ih =>
    have hne : l ≠ [] := by intro h; simp [h] at hl
    rw [diagRec, List.getLast?_eq_some_getLast hne]
    simp only [List.length_cons]
    rw [ih]
    rw [diffs_length, hl]
    omega

private lemma diagRec_append_singleton :
    ∀ (n : ℕ) (l : List ℕ) (_hl : l.length = n) (x : ℕ),
      diagRec (n + 1) (l ++ [x]) = stepDiag (diagRec n l) x
  | 0, [], _, x => rfl
  | n + 1, l, hl, x => by
    have hne : l ≠ [] := by intro h; simp [h] at hl
    have hxne : l ++ [x] ≠ [] := by simp
    have hl_diff : (diffs l).length = n := by rw [diffs_length, hl]; omega
    rw [diagRec, List.getLast?_eq_some_getLast hxne, List.getLast_append_singleton]
    rw [diffs_append_singleton l hne x]
    rw [diagRec_append_singleton n (diffs l) hl_diff (absDiff (l.getLast hne) x)]
    conv_rhs => rw [diagRec, List.getLast?_eq_some_getLast hne]
    rfl

private lemma diffs_iter_append_prefix :
    ∀ (r : ℕ) (l : List ℕ) (x : ℕ),
      r < l.length → ∃ y, diffs^[r] (l ++ [x]) = diffs^[r] l ++ [y]
  | 0, _, x, _ => ⟨x, rfl⟩
  | r + 1, l, x, hr => by
    have hne : l ≠ [] := by intro h; simp [h] at hr
    obtain ⟨y, hy⟩ := diffs_iter_append_prefix r (diffs l) (absDiff (l.getLast hne) x)
      (by rw [diffs_length]; omega)
    refine ⟨y, ?_⟩
    simp only [Function.iterate_succ_apply]
    rw [diffs_append_singleton l hne x]
    exact hy

private lemma diffs_iter_length :
    ∀ (r : ℕ) (l : List ℕ), (diffs^[r] l).length = l.length - r
  | 0, _ => rfl
  | r + 1, l => by
    simp only [Function.iterate_succ_apply]
    rw [diffs_iter_length r (diffs l), diffs_length]
    omega

private lemma diffs_iter_getLast? :
    ∀ (n r : ℕ) (l : List ℕ), l.length = n → r < n →
      (diffs^[r] l).getLast? = (diagRec n l)[r]?
  | 0, _, _, _, hr => by omega
  | n + 1, 0, l, hl, _ => by
    have hne : l ≠ [] := by intro h; simp [h] at hl
    simp [diagRec, List.getLast?_eq_some_getLast hne]
  | n + 1, r + 1, l, hl, hr => by
    have hne : l ≠ [] := by intro h; simp [h] at hl
    simp only [Function.iterate_succ_apply, diagRec, List.getLast?_eq_some_getLast hne,
      List.getElem?_cons_succ]
    exact diffs_iter_getLast? n r (diffs l) (by rw [diffs_length, hl]; omega) (by omega)

private lemma isGilbreath_append_singleton {n : ℕ} {l : List ℕ} (hl : l.length = n) (x : ℕ) :
    IsGilbreath (l ++ [x]) ↔ IsGilbreath l ∧ (stepDiag (diagRec n l) x).getLast? = some 1 := by
  have hlen : (l ++ [x]).length = n + 1 := by simp [hl]
  have hstep_len : (stepDiag (diagRec n l) x).length = n + 1 := by
    rw [← diagRec_append_singleton n l hl x]
    exact diagRec_length hlen
  have hlast_step : (stepDiag (diagRec n l) x).getLast? = (diffs^[n] (l ++ [x])).head? := by
    have hdn_len : (diffs^[n] (l ++ [x])).length = 1 := by
      rw [diffs_iter_length, hlen]
      omega
    cases hdn : diffs^[n] (l ++ [x]) with
    | nil => simp [hdn] at hdn_len
    | cons a t =>
      have ht : t = [] := by simpa [hdn] using hdn_len
      subst ht
      have hget := diffs_iter_getLast? (n + 1) n (l ++ [x]) hlen (Nat.lt_succ_self n)
      rw [diagRec_append_singleton n l hl x] at hget
      have hget2 : (stepDiag (diagRec n l) x).getLast? = (stepDiag (diagRec n l) x)[n]? := by
        have hne : stepDiag (diagRec n l) x ≠ [] := by
          intro h; simp [h] at hstep_len
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        simp [hstep_len]
      rw [hget2, ← hget, hdn]
      rfl
  constructor
  · intro hg
    refine ⟨fun r hr => ?_, ?_⟩
    · have hg_r := hg r (by rw [hlen]; rw [hl] at hr; omega)
      obtain ⟨y, hy⟩ := diffs_iter_append_prefix r l x hr
      rw [hy] at hg_r
      have hd_len : 0 < (diffs^[r] l).length := by rw [diffs_iter_length, hl]; omega
      cases hdl : diffs^[r] l with
      | nil => simp [hdl] at hd_len
      | cons a t => simpa [hdl] using hg_r
    · rw [hlast_step]
      exact hg n (by rw [hlen]; exact Nat.lt_succ_self n)
  · rintro ⟨hg, hlast⟩ r hr
    rw [hlen] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrn | rfl
    · obtain ⟨y, hy⟩ := diffs_iter_append_prefix r l x (by rw [hl]; exact hrn)
      rw [hy]
      have hd_len : 0 < (diffs^[r] l).length := by rw [diffs_iter_length, hl]; omega
      have hg_r := hg r (by rw [hl]; exact hrn)
      cases hdl : diffs^[r] l with
      | nil => simp [hdl] at hd_len
      | cons a t => simpa [hdl] using hg_r
    · rw [← hlast_step]
      exact hlast

private inductive BTree (α : Type*) where
  | nil : BTree α
  | single : α → BTree α
  | append : BTree α → BTree α → BTree α

private def BTree.toList {α : Type*} : BTree α → List α
  | .nil => []
  | .single a => [a]
  | .append l r => l.toList ++ r.toList

private def BTree.size {α : Type*} : BTree α → ℕ
  | .nil => 0
  | .single _ => 1
  | .append l r => l.size + r.size

private lemma BTree.size_eq {α : Type*} (t : BTree α) : t.size = t.toList.length := by
  induction t with
  | nil => rfl
  | single => rfl
  | append l r ihl ihr => simp [BTree.size, BTree.toList, ihl, ihr]

private def BTree.ofList {α : Type*} : List α → BTree α
  | [] => .nil
  | a :: t => .append (.single a) (BTree.ofList t)

private lemma BTree.ofList_toList {α : Type*} (l : List α) : (BTree.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [BTree.ofList, BTree.toList, ih]

private def BTree.bind {α β : Type*} : BTree α → (α → BTree β) → BTree β
  | .nil, _ => .nil
  | .single a, f => f a
  | .append l r, f => .append (l.bind f) (r.bind f)

private lemma BTree.bind_toList {α β : Type*} (t : BTree α) (f : α → BTree β) :
    (t.bind f).toList = t.toList.flatMap (fun a => (f a).toList) := by
  induction t with
  | nil => rfl
  | single a => simp [BTree.bind, BTree.toList]
  | append l r ihl ihr => simp [BTree.bind, BTree.toList, ihl, ihr]

private def gilDiags : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (gilDiags n).flatMap fun diag =>
      (choices (n + 1)).filterMap fun x =>
        let nd := stepDiag diag x
        if nd.getLast? = some 1 then some nd else none

private def gilTree : ℕ → BTree (List ℕ)
  | 0 => .single []
  | n + 1 => (gilTree n).bind fun diag =>
      BTree.ofList ((choices (n + 1)).filterMap fun x =>
        let nd := stepDiag diag x
        if nd.getLast? = some 1 then some nd else none)

private lemma gilTree_toList (n : ℕ) : (gilTree n).toList = gilDiags n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gilTree, gilDiags, BTree.bind_toList, ih]
    simp_rw [BTree.ofList_toList]

private lemma filter_seqs_map_diagRec (n : ℕ) :
    ((seqs n).filter (fun d => decide (IsGilbreath d))).map (diagRec n) = gilDiags n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [seqs, List.filter_flatMap, List.map_flatMap, gilDiags, ← ih, List.flatMap_map]
    have hsub : ∀ d ∈ seqs n,
        (((choices (n + 1)).map (fun x => d ++ [x])).filter (fun d' => decide (IsGilbreath d'))).map
          (diagRec (n + 1)) =
        if IsGilbreath d then
          (choices (n + 1)).filterMap fun x =>
            let nd := stepDiag (diagRec n d) x
            if nd.getLast? = some 1 then some nd else none
        else [] := by
      intro d hd
      have hlen := mem_seqs_length hd
      by_cases hg : IsGilbreath d
      · simp only [if_pos hg]
        rw [List.filter_map, List.map_map]
        induction (choices (n + 1)) with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.filter_cons, Function.comp_apply, List.filterMap_cons]
          have hiff := isGilbreath_append_singleton hlen x
          by_cases hx : (stepDiag (diagRec n d) x).getLast? = some 1
          · have hgx : IsGilbreath (d ++ [x]) := hiff.mpr ⟨hg, hx⟩
            simp [hgx, hx, diagRec_append_singleton n d hlen x, ihx]
          · have hngx : ¬ IsGilbreath (d ++ [x]) := fun h => hx (hiff.mp h).2
            simp [hngx, hx, ihx]
      · simp only [if_neg hg]
        have hempty : ((choices (n + 1)).map (fun x => d ++ [x])).filter
            (fun d' => decide (IsGilbreath d')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d' hd'
          rw [List.mem_map] at hd'
          obtain ⟨x, _, rfl⟩ := hd'
          rw [decide_eq_true_eq]
          intro hgx
          exact hg ((isGilbreath_append_singleton hlen x).mp hgx).1
        rw [hempty]
        rfl
    have hmap_filter : ∀ l : List (List ℕ), (∀ d ∈ l, d ∈ seqs n) →
        (l.flatMap fun d => (((choices (n + 1)).map (fun x => d ++ [x])).filter
          (fun d' => decide (IsGilbreath d'))).map (diagRec (n + 1))) =
        ((l.filter (fun d => decide (IsGilbreath d))).flatMap fun d =>
          (choices (n + 1)).filterMap fun x =>
            let nd := stepDiag (diagRec n d) x
            if nd.getLast? = some 1 then some nd else none) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ihl =>
        simp only [List.flatMap_cons, List.filter_cons]
        have ha := hsub a (hl a (by simp))
        have iht := ihl (fun d hd => hl d (by simp [hd]))
        by_cases hga : IsGilbreath a
        · simp [hga, ha, iht]
        · simp [hga, ha, iht]
    exact hmap_filter (seqs n) (fun _ h => h)

private lemma gil_count_eq (n : ℕ) :
    ((seqs n).filter (fun d => decide (IsGilbreath d))).length = (gilTree n).size := by
  rw [BTree.size_eq, gilTree_toList, ← filter_seqs_map_diagRec n, List.length_map]

theorem OMA.solution : type_of% @OMA.S_mo_184838.main := by
  refine ⟨seqs_card, ?_⟩
  simp_rw [gil_count_eq]
  rfl
