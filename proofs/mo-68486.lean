import OMAStatements.S_mo_68486

open Finset OMA.S_mo_68486

theorem OMA.solution : type_of% @OMA.S_mo_68486.main := by
  classical
  intro b base k ps
  induction ps using List.reverseRecOn generalizing k with
  | nil =>
    cases k with
    | zero => by_cases h : base.Pairwise compatible <;> simp [search, rows, h]
    | succ k =>
      simp [search, mem_biUnion, mem_image, mem_filter]
  | append_singleton ps p ih =>
    cases k with
    | zero => by_cases h : base.Pairwise compatible <;> simp [search, h]
    | succ k =>
      have hrows : rows base (ps ++ [p]) = rows base ps ++ block base p := by
        simp [rows, List.flatMap_append, List.append_assoc]
      rw [hrows, List.pairwise_append]
      simp only [search, mem_biUnion, mem_image, mem_filter, mem_univ, true_and,
        List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨qs, hqs, q, hq, hEq⟩
        have hlen : qs.length = ps.length := by simpa using congrArg List.length hEq
        obtain ⟨rfl, he⟩ := List.append_inj hEq hlen
        have heq : q = p := by simpa using he
        subst q
        exact ⟨(ih k).mp hqs |>.1, (ih k).mp hqs |>.2, hq.1, hq.2⟩
      · rintro ⟨hlen, hps, hp, hcross⟩
        exact ⟨ps, (ih k).mpr ⟨hlen, hps⟩, p, ⟨hp, hcross⟩, rfl⟩
