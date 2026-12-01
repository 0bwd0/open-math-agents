import OMAStatements.S_mo_142344

private def adjBase0 (c4 c5 c6 c7 cr : Fin 8 → Bool) : Option (Fin 8) → Option (Fin 8) → Bool
  | some u, some v =>
    (u != v && decide (u.val < 4 ∧ v.val < 4)) ||
    (decide (u.val = 4) && c4 v) ||
    (decide (u.val = 5) && c5 v) ||
    (decide (u.val = 6) && c6 v) ||
    (decide (u.val = 7) && c7 v)
  | none, some v => cr v
  | some _, none => false
  | none, none => false

private def makeGraph9 (c4 c5 c6 c7 cr : Fin 8 → Bool) : SimpleGraph (Option (Fin 8)) where
  Adj u v := (u ≠ v) ∧ (adjBase0 c4 c5 c6 c7 cr u v = true ∨ adjBase0 c4 c5 c6 c7 cr v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (c4 c5 c6 c7 cr : Fin 8 → Bool) : DecidableRel (makeGraph9 c4 c5 c6 c7 cr).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private abbrev G0 : SimpleGraph (Option (Fin 8)) :=
  makeGraph9
    (fun v => decide (v.val = 0 ∨ v.val = 1))
    (fun v => decide (v.val = 1 ∨ v.val = 2))
    (fun v => decide (v.val = 0 ∨ v.val = 1))
    (fun v => decide (v.val = 0 ∨ v.val = 2))
    (fun v => decide (v.val = 0 ∨ v.val = 1))

private abbrev H0 : SimpleGraph (Option (Fin 8)) :=
  makeGraph9
    (fun v => decide (v.val = 2 ∨ v.val = 3))
    (fun v => decide (v.val = 0 ∨ v.val = 3))
    (fun v => decide (v.val = 2 ∨ v.val = 3))
    (fun v => decide (v.val = 1 ∨ v.val = 3))
    (fun v => decide (v.val = 2 ∨ v.val = 3))

private def glued (R : SimpleGraph (Option (Fin 8))) (k : ℕ) :
    SimpleGraph (Option (Fin (k + 1) × Fin 8)) where
  Adj x y := match x, y with
    | none, none => false
    | none, some (_, v) => R.Adj none (some v)
    | some (_, u), none => R.Adj (some u) none
    | some (a, u), some (b, v) => a = b ∧ R.Adj (some u) (some v)
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact R.adj_symm h
    · exact R.adj_symm h
    · exact ⟨h.1.symm, R.adj_symm h.2⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact False.elim (Bool.false_ne_true h)
    | some p => exact R.loopless.irrefl (some p.2) h.2⟩

private instance (R : SimpleGraph (Option (Fin 8))) [DecidableRel R.Adj] (k : ℕ) :
    DecidableRel (glued R k).Adj := by
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact isFalse (by simp [glued])
    | some py => exact inferInstanceAs (Decidable (R.Adj none (some py.2)))
  | some px =>
    cases y with
    | none => exact inferInstanceAs (Decidable (R.Adj (some px.2) none))
    | some py => exact inferInstanceAs (Decidable (px.1 = py.1 ∧ R.Adj (some px.2) (some py.2)))

private def liftHom (R : SimpleGraph (Option (Fin 8))) (k : ℕ) (a : Fin (k + 1)) :
    R →g glued R k where
  toFun
    | none => none
    | some u => some (a, u)
  map_rel' {x y} h := by
    cases x <;> cases y
    · exact False.elim (R.loopless.irrefl none h)
    · exact h
    · exact h
    · exact ⟨rfl, h⟩

private def dR (R : SimpleGraph (Option (Fin 8))) [DecidableRel R.Adj] (u v : Option (Fin 8)) : ℕ :=
  if u = v then 0 else if R.Adj u v then 1 else 2

private def gluedDist (R : SimpleGraph (Option (Fin 8))) [DecidableRel R.Adj] (k : ℕ) :
    Option (Fin (k + 1) × Fin 8) → Option (Fin (k + 1) × Fin 8) → ℕ
  | none, none => 0
  | none, some (_, v) => dR R none (some v)
  | some (_, u), none => dR R (some u) none
  | some (a, u), some (b, v) =>
    if a = b then dR R (some u) (some v) else dR R (some u) none + dR R none (some v)

private lemma glued_connected (R : SimpleGraph (Option (Fin 8))) [DecidableRel R.Adj]
    (hdiam : ∀ u v : Option (Fin 8), u ≠ v → ¬ R.Adj u v → ∃ m, R.Adj u m ∧ R.Adj m v)
    (k : ℕ) : (glued R k).Connected := by
  have hreach : ∀ x : Option (Fin (k + 1) × Fin 8), (glued R k).Reachable none x := by
    intro x
    cases x with
    | none => exact SimpleGraph.Reachable.refl none
    | some p =>
      rcases p with ⟨a, v⟩
      by_cases hadj : R.Adj none (some v)
      · exact SimpleGraph.Adj.reachable ((liftHom R k a).map_adj hadj)
      · obtain ⟨m, hm1, hm2⟩ := hdiam none (some v) (by simp) hadj
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable ((liftHom R k a).map_adj hm1))
          (SimpleGraph.Adj.reachable ((liftHom R k a).map_adj hm2))
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

private lemma glued_dist_eq (R : SimpleGraph (Option (Fin 8))) [DecidableRel R.Adj]
    (hdiam : ∀ u v : Option (Fin 8), u ≠ v → ¬ R.Adj u v → ∃ m, R.Adj u m ∧ R.Adj m v)
    (htri : ∀ x z y : Option (Fin 8), R.Adj x z → dR R x y ≤ 1 + dR R z y)
    (hadj1 : ∀ u v : Option (Fin 8), R.Adj u v → dR R u v = 1)
    (k : ℕ) (x y : Option (Fin (k + 1) × Fin 8)) :
    (glued R k).dist x y = gluedDist R k x y := by
  have hconn := glued_connected R hdiam k
  have hwalk_le : ∀ {u v : Option (Fin (k + 1) × Fin 8)} (p : (glued R k).Walk u v),
      gluedDist R k u v ≤ p.length := by
    intro u v p
    induction p with
    | @nil w =>
      cases w with
      | none => rfl
      | some pw => simp [gluedDist, dR]
    | @cons x z y hxz p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hstep : gluedDist R k x y ≤ 1 + gluedDist R k z y := by
        cases x with
        | none =>
          cases z with
          | none =>
            simp [glued] at hxz
          | some pz =>
            cases y with
            | none => simp [gluedDist]
            | some py =>
              dsimp only [gluedDist]
              split_ifs with heq
              · exact htri none (some pz.2) (some py.2) hxz
              · omega
        | some px =>
          cases z with
          | none =>
            cases y with
            | none =>
              simp only [gluedDist, hadj1 (some px.2) none hxz]
              omega
            | some py =>
              dsimp only [gluedDist]
              split_ifs with heq
              · exact htri (some px.2) none (some py.2) hxz
              · simp only [hadj1 (some px.2) none hxz]
                omega
          | some pz =>
            rcases hxz with ⟨ha, hadj⟩
            cases y with
            | none =>
              dsimp only [gluedDist]
              exact htri (some px.2) (some pz.2) none hadj
            | some py =>
              dsimp only [gluedDist]
              by_cases hxy : px.1 = py.1 <;> by_cases hzy : pz.1 = py.1 <;> simp [hxy, hzy]
              · exact htri (some px.2) (some pz.2) (some py.2) hadj
              · exact False.elim (hzy (ha.symm.trans hxy))
              · exact False.elim (hxy (ha.trans hzy))
              · have ht := htri (some px.2) (some pz.2) none hadj
                omega
      omega
  have hlower : gluedDist R k x y ≤ (glued R k).dist x y := by
    obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
    rw [← hp]
    exact hwalk_le p
  have hwalk_R : ∀ (a : Fin (k + 1)) (u v : Option (Fin 8)),
      ∃ p : (glued R k).Walk (liftHom R k a u) (liftHom R k a v), p.length = dR R u v := by
    intro a u v
    by_cases heq : u = v
    · subst heq
      exact ⟨.nil, by simp [dR]⟩
    · by_cases hadj : R.Adj u v
      · exact ⟨.cons ((liftHom R k a).map_adj hadj) .nil, by simp [dR, heq, hadj]⟩
      · obtain ⟨m, hm1, hm2⟩ := hdiam u v heq hadj
        exact ⟨.cons ((liftHom R k a).map_adj hm1) (.cons ((liftHom R k a).map_adj hm2) .nil),
          by simp [dR, heq, hadj]⟩
  have hupper : (glued R k).dist x y ≤ gluedDist R k x y := by
    cases x with
    | none =>
      cases y with
      | none => simp [gluedDist]
      | some py =>
        obtain ⟨p, hp⟩ := hwalk_R py.1 none (some py.2)
        have hle := SimpleGraph.dist_le (p.copy rfl rfl)
        rw [SimpleGraph.Walk.length_copy, hp] at hle
        exact hle
    | some px =>
      cases y with
      | none =>
        obtain ⟨p, hp⟩ := hwalk_R px.1 (some px.2) none
        have hle := SimpleGraph.dist_le (p.copy rfl rfl)
        rw [SimpleGraph.Walk.length_copy, hp] at hle
        exact hle
      | some py =>
        by_cases heq : px.1 = py.1
        · obtain ⟨p, hp⟩ := hwalk_R px.1 (some px.2) (some py.2)
          have hpx : liftHom R k px.1 (some px.2) = some px := by simp [liftHom]
          have hpy : liftHom R k px.1 (some py.2) = some py := by simp [liftHom, heq]
          have hle := SimpleGraph.dist_le (p.copy hpx hpy)
          rw [SimpleGraph.Walk.length_copy, hp] at hle
          simpa [gluedDist, heq] using hle
        · obtain ⟨p1, hp1⟩ := hwalk_R px.1 (some px.2) none
          obtain ⟨p2, hp2⟩ := hwalk_R py.1 none (some py.2)
          have hpx : liftHom R k px.1 (some px.2) = some px := by simp [liftHom]
          have hpy : liftHom R k py.1 (some py.2) = some py := by simp [liftHom]
          have hn1 : liftHom R k px.1 none = none := rfl
          have hn2 : liftHom R k py.1 none = none := rfl
          have hle := SimpleGraph.dist_le ((p1.copy hpx hn1).append (p2.copy hn2 hpy))
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
            SimpleGraph.Walk.length_copy, hp1, hp2] at hle
          simpa [gluedDist, heq] using hle
  exact le_antisymm hupper hlower

private lemma G0_diam : ∀ u v : Option (Fin 8), u ≠ v → ¬ G0.Adj u v → ∃ m, G0.Adj u m ∧ G0.Adj m v := by
  decide

private lemma G0_tri : ∀ x z y : Option (Fin 8), G0.Adj x z → dR G0 x y ≤ 1 + dR G0 z y := by
  decide

private lemma G0_adj1 : ∀ u v : Option (Fin 8), G0.Adj u v → dR G0 u v = 1 := by
  decide

private lemma H0_diam : ∀ u v : Option (Fin 8), u ≠ v → ¬ H0.Adj u v → ∃ m, H0.Adj u m ∧ H0.Adj m v := by
  decide

private lemma H0_tri : ∀ x z y : Option (Fin 8), H0.Adj x z → dR H0 x y ≤ 1 + dR H0 z y := by
  decide

private lemma H0_sym : ∀ u v : Option (Fin 8), dR H0 u v = dR H0 v u := by
  decide

private lemma H0_adj1 : ∀ u v : Option (Fin 8), H0.Adj u v → dR H0 u v = 1 := by
  decide

private lemma G0_no_3_res :
    ∀ a b c : Fin 8,
      ∃ x y : Fin 8, x ≠ y ∧ dR G0 (some x) none = dR G0 (some y) none ∧
        dR G0 (some x) (some a) = dR G0 (some y) (some a) ∧
        dR G0 (some x) (some b) = dR G0 (some y) (some b) ∧
        dR G0 (some x) (some c) = dR G0 (some y) (some c) := by
  decide

private lemma G0_min_res :
    ∀ T0 : Finset (Fin 8),
      (∀ x y : Fin 8, x ≠ y → dR G0 (some x) none = dR G0 (some y) none →
        ∃ v ∈ T0, dR G0 (some x) (some v) ≠ dR G0 (some y) (some v)) →
      4 ≤ T0.card := by
  intro T0 hT0
  by_contra hlt
  have hle : T0.card ≤ 3 := by omega
  rcases Nat.le_iff_lt_or_eq.1 hle with hlt3 | heq3
  · have hsub : ∃ a b c : Fin 8, T0 ⊆ {a, b, c} := by
      rcases Finset.eq_empty_or_nonempty T0 with rfl | ⟨a, ha⟩
      · exact ⟨0, 0, 0, Finset.empty_subset _⟩
      · have hle2 : (T0.erase a).card ≤ 1 := by
          rw [Finset.card_erase_of_mem ha]
          omega
        rcases Finset.eq_empty_or_nonempty (T0.erase a) with he | ⟨b, hb⟩
        · refine ⟨a, a, a, fun z hz => ?_⟩
          have : z = a := by
            by_contra hza
            have : z ∈ T0.erase a := Finset.mem_erase.2 ⟨hza, hz⟩
            rw [he] at this
            exact Finset.notMem_empty _ this
          subst this; simp
        · have hle1 : ((T0.erase a).erase b).card = 0 := by
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
            omega
          have he2 : (T0.erase a).erase b = ∅ := Finset.card_eq_zero.1 hle1
          refine ⟨a, b, b, fun z hz => ?_⟩
          by_cases hza : z = a
          · subst hza; simp
          · by_cases hzb : z = b
            · subst hzb; simp
            · have : z ∈ (T0.erase a).erase b := Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, hz⟩⟩
              rw [he2] at this
              exact (Finset.notMem_empty _ this).elim
    obtain ⟨a, b, c, hsub⟩ := hsub
    obtain ⟨x, y, hxy, hd, ha, hb, hc⟩ := G0_no_3_res a b c
    obtain ⟨v, hv, hne⟩ := hT0 x y hxy hd
    have hv' := hsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl <;> contradiction
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.1 heq3
    obtain ⟨x, y, hxy, hd, ha, hb, hc⟩ := G0_no_3_res a b c
    obtain ⟨v, hv, hne⟩ := hT0 x y hxy hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> contradiction

private lemma H0_resolves_local :
    ∀ x y : Fin 8, x ≠ y →
      ∃ v ∈ ({0, 2, 4} : Finset (Fin 8)), dR H0 (some x) (some v) ≠ dR H0 (some y) (some v) := by
  decide

private lemma H0_cross_escape :
    ∀ x : Fin 8,
      ∃ v ∈ ({0, 2, 4} : Finset (Fin 8)),
        dR H0 (some x) (some v) < dR H0 (some x) none + dR H0 none (some v) := by
  decide

private lemma H0_root_ne :
    ∀ x : Fin 8, dR H0 none (some x) ≠ 0 := by
  decide

private def Q8Z (u v : Fin 8) : ℤ :=
  if u.val < 4 ∧ v.val < 4 then 1 - (if u = v then 2 else 0)
  else if u = v then 2 else 0

private def Q9Z (x y : Option (Fin 8)) : ℤ :=
  match x, y with
  | none, none => 2
  | none, some _ => 0
  | some _, none => 0
  | some u, some v => Q8Z u v

private def Q8 (u v : Fin 8) : ℚ := (1 / 2 : ℚ) * (Q8Z u v : ℚ)

private def Q9 (x y : Option (Fin 8)) : ℚ := (1 / 2 : ℚ) * (Q9Z x y : ℚ)

private def Q (k : ℕ) :
    Matrix (Option (Fin (k + 1) × Fin 8)) (Option (Fin (k + 1) × Fin 8)) ℚ :=
  fun x y => match x, y with
    | none, none => 1
    | none, some _ => 0
    | some _, none => 0
    | some (a, u), some (b, v) => if a = b then Q8 u v else 0

private def adj9Z (R : SimpleGraph (Option (Fin 8))) [DecidableRel R.Adj] (x y : Option (Fin 8)) : ℤ :=
  if R.Adj x y then 1 else 0

private lemma Q9Z_sq :
    ∀ x y : Option (Fin 8),
      Q9Z x none * Q9Z none y + ∑ i : Fin 8, Q9Z x (some i) * Q9Z (some i) y =
        if x = y then 4 else 0 := by
  decide

private lemma Q9Z_conj_G0 :
    ∀ x y : Option (Fin 8),
      (Q9Z x none * adj9Z G0 none none + ∑ i : Fin 8, Q9Z x (some i) * adj9Z G0 (some i) none) * Q9Z none y +
        ∑ j : Fin 8,
          (Q9Z x none * adj9Z G0 none (some j) + ∑ i : Fin 8, Q9Z x (some i) * adj9Z G0 (some i) (some j)) *
            Q9Z (some j) y =
        4 * adj9Z H0 x y := by
  decide

private lemma Q9_sq : ∀ x y : Option (Fin 8),
    Q9 x none * Q9 none y + ∑ i : Fin 8, Q9 x (some i) * Q9 (some i) y = if x = y then 1 else 0 := by
  intro x y
  have hz := congr_arg (fun z : ℤ => (1 / 4 : ℚ) * (z : ℚ)) (Q9Z_sq x y)
  push_cast at hz
  simp only [Q9]
  have h1 : (1 / 2 : ℚ) * (Q9Z x none : ℚ) * ((1 / 2 : ℚ) * (Q9Z none y : ℚ)) =
      (1 / 4 : ℚ) * ((Q9Z x none : ℚ) * (Q9Z none y : ℚ)) := by ring
  have h2 : (∑ i : Fin 8, (1 / 2 : ℚ) * (Q9Z x (some i) : ℚ) * ((1 / 2 : ℚ) * (Q9Z (some i) y : ℚ))) =
      (1 / 4 : ℚ) * ∑ i : Fin 8, (Q9Z x (some i) : ℚ) * (Q9Z (some i) y : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, ← mul_add]
  calc
    (1 / 4 : ℚ) * ((Q9Z x none : ℚ) * (Q9Z none y : ℚ) +
        ∑ i : Fin 8, (Q9Z x (some i) : ℚ) * (Q9Z (some i) y : ℚ))
      = (1 / 4 : ℚ) * (if x = y then (4 : ℚ) else 0) := by
        simpa [apply_ite] using hz
    _ = if x = y then 1 else 0 := by
        split_ifs <;> norm_num

private lemma Q9_conj_G0 : ∀ x y : Option (Fin 8),
    (Q9 x none * (G0.adjMatrix ℚ none none) +
        ∑ i : Fin 8, Q9 x (some i) * (G0.adjMatrix ℚ (some i) none)) * Q9 none y +
      ∑ j : Fin 8,
        (Q9 x none * (G0.adjMatrix ℚ none (some j)) +
          ∑ i : Fin 8, Q9 x (some i) * (G0.adjMatrix ℚ (some i) (some j))) * Q9 (some j) y =
      H0.adjMatrix ℚ x y := by
  intro x y
  have hz := congr_arg (fun z : ℤ => (1 / 4 : ℚ) * (z : ℚ)) (Q9Z_conj_G0 x y)
  have hadjG : ∀ a b : Option (Fin 8), G0.adjMatrix ℚ a b = (adj9Z G0 a b : ℚ) := fun a b => by
    simp [SimpleGraph.adjMatrix_apply, adj9Z]
  have hadjH : ∀ a b : Option (Fin 8), H0.adjMatrix ℚ a b = (adj9Z H0 a b : ℚ) := fun a b => by
    simp [SimpleGraph.adjMatrix_apply, adj9Z]
  simp only [hadjG, hadjH, Q9]
  push_cast at hz
  have hf : ∀ v : Option (Fin 8),
      (1 / 2 : ℚ) * (Q9Z x none : ℚ) * (adj9Z G0 none v : ℚ) +
          ∑ i : Fin 8, (1 / 2 : ℚ) * (Q9Z x (some i) : ℚ) * (adj9Z G0 (some i) v : ℚ) =
        (1 / 2 : ℚ) * ((Q9Z x none : ℚ) * (adj9Z G0 none v : ℚ) +
          ∑ i : Fin 8, (Q9Z x (some i) : ℚ) * (adj9Z G0 (some i) v : ℚ)) := by
    intro v
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  rw [hf none]
  have hterm1 : (1 / 2 : ℚ) * ((Q9Z x none : ℚ) * (adj9Z G0 none none : ℚ) +
        ∑ i : Fin 8, (Q9Z x (some i) : ℚ) * (adj9Z G0 (some i) none : ℚ)) *
      ((1 / 2 : ℚ) * (Q9Z none y : ℚ)) =
      (1 / 4 : ℚ) * (((Q9Z x none : ℚ) * (adj9Z G0 none none : ℚ) +
        ∑ i : Fin 8, (Q9Z x (some i) : ℚ) * (adj9Z G0 (some i) none : ℚ)) * (Q9Z none y : ℚ)) := by ring
  have hterm2 : (∑ j : Fin 8,
      ((1 / 2 : ℚ) * (Q9Z x none : ℚ) * (adj9Z G0 none (some j) : ℚ) +
          ∑ i : Fin 8, (1 / 2 : ℚ) * (Q9Z x (some i) : ℚ) * (adj9Z G0 (some i) (some j) : ℚ)) *
        ((1 / 2 : ℚ) * (Q9Z (some j) y : ℚ))) =
      (1 / 4 : ℚ) * ∑ j : Fin 8,
        ((Q9Z x none : ℚ) * (adj9Z G0 none (some j) : ℚ) +
          ∑ i : Fin 8, (Q9Z x (some i) : ℚ) * (adj9Z G0 (some i) (some j) : ℚ)) *
          (Q9Z (some j) y : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf (some j)]
    ring
  rw [hterm1, hterm2, ← mul_add, hz]
  ring

private lemma Q_sq (k : ℕ) : Q k * Q k = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases x with
  | none =>
    cases y with
    | none => simp [Q]
    | some py => simp [Q]
  | some px =>
    cases y with
    | none => simp [Q]
    | some py =>
      have hsum : (∑ p : Fin (k + 1) × Fin 8, Q k (some px) (some p) * Q k (some p) (some py)) =
          if px.1 = py.1 then ∑ u : Fin 8, Q8 px.2 u * Q8 u py.2 else 0 := by
        rw [Fintype.sum_prod_type]
        by_cases heq : px.1 = py.1
        · rw [if_pos heq, Finset.sum_eq_single px.1]
          · refine Finset.sum_congr rfl fun u _ => ?_
            simp [Q, heq]
          · intro b _ hba
            simp [Q, hba.symm]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        · rw [if_neg heq]
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun u _ => ?_
          by_cases h1 : px.1 = b
          · have h2 : b ≠ py.1 := fun h => heq (h1.trans h)
            simp [Q, h1, h2]
          · simp [Q, h1]
      rw [Matrix.one_apply]
      have hzero : Q k (some px) none * Q k none (some py) = 0 := by simp [Q]
      rw [hzero, zero_add, hsum]
      by_cases heq : px.1 = py.1
      · rw [if_pos heq]
        have hq := Q9_sq (some px.2) (some py.2)
        have hq0 : Q9 (some px.2) none * Q9 none (some py.2) = 0 := by simp [Q9, Q9Z]
        rw [hq0, zero_add] at hq
        have hq' : (∑ i : Fin 8, Q8 px.2 i * Q8 i py.2) = if px.2 = py.2 then 1 else 0 := by
          simpa [Q9, Q9Z, Q8, Q8Z] using hq
        rw [hq']
        simp only [Option.some.injEq, Prod.ext_iff, heq, true_and]
      · rw [if_neg heq]
        simp only [Option.some.injEq, Prod.ext_iff, heq, false_and, ↓reduceIte]

private lemma Q_conj_G (k : ℕ) :
    Q k * (glued G0 k).adjMatrix ℚ * Q k = (glued H0 k).adjMatrix ℚ := by
  ext x y
  rw [Matrix.mul_apply]
  have hQAG_none_none : (∑ z, Q k none z * (glued G0 k).adjMatrix ℚ z none) = 0 := by
    rw [Fintype.sum_option]
    simp only [SimpleGraph.adjMatrix_apply]
    simp [Q, glued]
  have hQAG_none_some : ∀ b v, (∑ z, Q k none z * (glued G0 k).adjMatrix ℚ z (some (b, v))) =
      Q9 none none * G0.adjMatrix ℚ none (some v) +
        ∑ i : Fin 8, Q9 none (some i) * G0.adjMatrix ℚ (some i) (some v) := by
    intro b v
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [SimpleGraph.adjMatrix_apply]
    simp [Q, Q9, Q9Z, glued]
  have hQAG_some_none : ∀ a u, (∑ z, Q k (some (a, u)) z * (glued G0 k).adjMatrix ℚ z none) =
      Q9 (some u) none * G0.adjMatrix ℚ none none +
        ∑ i : Fin 8, Q9 (some u) (some i) * G0.adjMatrix ℚ (some i) none := by
    intro a u
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have h0 : Q k (some (a, u)) none * (glued G0 k).adjMatrix ℚ none none = 0 := by simp [Q]
    have h0' : Q9 (some u) none * G0.adjMatrix ℚ none none = 0 := by simp [Q9, Q9Z]
    rw [h0, h0', zero_add, zero_add, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      simp [Q, Q9, Q9Z, Q8, glued]
    · intro c _ hca
      simp [Q, hca.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hQAG_some_some : ∀ a u b v,
      (∑ z, Q k (some (a, u)) z * (glued G0 k).adjMatrix ℚ z (some (b, v))) =
      if a = b then
        Q9 (some u) none * G0.adjMatrix ℚ none (some v) +
          ∑ i : Fin 8, Q9 (some u) (some i) * G0.adjMatrix ℚ (some i) (some v)
      else 0 := by
    intro a u b v
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have h0 : Q k (some (a, u)) none * (glued G0 k).adjMatrix ℚ none (some (b, v)) = 0 := by simp [Q]
    rw [h0, zero_add]
    by_cases hab : a = b
    · subst hab
      have h0' : Q9 (some u) none * G0.adjMatrix ℚ none (some v) = 0 := by simp [Q9, Q9Z]
      rw [if_pos rfl, h0', zero_add, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun w _ => ?_
        simp only [SimpleGraph.adjMatrix_apply]
        simp [Q, Q9, Q9Z, Q8, glued]
      · intro c _ hca
        simp [Q, hca.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases hac : a = c
      · have hcb : c ≠ b := fun h => hab (hac.trans h)
        rw [SimpleGraph.adjMatrix_apply]
        simp [Q, glued, hac, hcb]
      · simp [Q, hac]
  have hmul_row : ∀ r c, (Q k * (glued G0 k).adjMatrix ℚ) r c =
      ∑ z, Q k r z * (glued G0 k).adjMatrix ℚ z c := fun r c => Matrix.mul_apply
  cases x with
  | none =>
    cases y with
    | none =>
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hsum0 : (∑ c : Fin (k + 1), ∑ w : Fin 8,
          (Q k * (glued G0 k).adjMatrix ℚ) none (some (c, w)) * Q k (some (c, w)) none) = 0 := by
        simp [Q]
      rw [hsum0, add_zero, hmul_row, hQAG_none_none, SimpleGraph.adjMatrix_apply]
      simp [glued]
    | some py =>
      rcases py with ⟨b, v⟩
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hrhs : (Q k * (glued G0 k).adjMatrix ℚ) none none * Q k none (some (b, v)) = 0 := by
        simp [Q]
      rw [hrhs, zero_add, Finset.sum_eq_single b]
      · have hterm : (∑ w : Fin 8, (Q k * (glued G0 k).adjMatrix ℚ) none (some (b, w)) *
            Q k (some (b, w)) (some (b, v))) =
            ∑ w : Fin 8, (Q9 none none * G0.adjMatrix ℚ none (some w) +
              ∑ i : Fin 8, Q9 none (some i) * G0.adjMatrix ℚ (some i) (some w)) * Q9 (some w) (some v) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hmul_row, hQAG_none_some]
          simp [Q, Q9, Q9Z, Q8]
        rw [hterm]
        have hq := Q9_conj_G0 none (some v)
        have h0 : (Q9 none none * G0.adjMatrix ℚ none none +
            ∑ i : Fin 8, Q9 none (some i) * G0.adjMatrix ℚ (some i) none) * Q9 none (some v) = 0 := by
          simp [Q9, Q9Z]
        rw [h0, zero_add] at hq
        simp only [SimpleGraph.adjMatrix_apply] at hq ⊢
        simpa [glued] using hq
      · intro c _ hcb
        refine Finset.sum_eq_zero fun w _ => ?_
        simp [Q, hcb]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
  | some px =>
    rcases px with ⟨a, u⟩
    cases y with
    | none =>
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hsum0 : (∑ c : Fin (k + 1), ∑ w : Fin 8,
          (Q k * (glued G0 k).adjMatrix ℚ) (some (a, u)) (some (c, w)) *
            Q k (some (c, w)) none) = 0 := by
        simp [Q]
      rw [hsum0, add_zero, hmul_row, hQAG_some_none]
      have hq := Q9_conj_G0 (some u) none
      have h0 : (∑ j : Fin 8, (Q9 (some u) none * G0.adjMatrix ℚ none (some j) +
          ∑ i : Fin 8, Q9 (some u) (some i) * G0.adjMatrix ℚ (some i) (some j)) *
            Q9 (some j) none) = 0 := by
        simp [Q9, Q9Z]
      rw [h0, add_zero] at hq
      simp only [SimpleGraph.adjMatrix_apply] at hq ⊢
      simpa [Q, Q9, Q9Z, glued] using hq
    | some py =>
      rcases py with ⟨b, v⟩
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hrhs : (Q k * (glued G0 k).adjMatrix ℚ) (some (a, u)) none *
          Q k none (some (b, v)) = 0 := by simp [Q]
      rw [hrhs, zero_add]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · have hterm : (∑ w : Fin 8, (Q k * (glued G0 k).adjMatrix ℚ) (some (a, u)) (some (a, w)) *
              Q k (some (a, w)) (some (a, v))) =
              ∑ w : Fin 8, (Q9 (some u) none * G0.adjMatrix ℚ none (some w) +
                ∑ i : Fin 8, Q9 (some u) (some i) * G0.adjMatrix ℚ (some i) (some w)) *
                  Q9 (some w) (some v) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hmul_row, hQAG_some_some, if_pos rfl]
            simp [Q, Q9, Q9Z, Q8]
          rw [hterm]
          have hq := Q9_conj_G0 (some u) (some v)
          have h0 : (Q9 (some u) none * G0.adjMatrix ℚ none none +
              ∑ i : Fin 8, Q9 (some u) (some i) * G0.adjMatrix ℚ (some i) none) *
                Q9 none (some v) = 0 := by
            simp [Q9, Q9Z]
          rw [h0, zero_add] at hq
          simp only [SimpleGraph.adjMatrix_apply] at hq ⊢
          simpa [glued] using hq
        · intro c _ hca
          refine Finset.sum_eq_zero fun w _ => ?_
          simp [Q, hca]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · have hzero : (∑ c : Fin (k + 1), ∑ w : Fin 8,
            (Q k * (glued G0 k).adjMatrix ℚ) (some (a, u)) (some (c, w)) *
              Q k (some (c, w)) (some (b, v))) = 0 := by
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
          rw [hmul_row, hQAG_some_some]
          by_cases hac : a = c
          · have hcb : c ≠ b := fun h => hab (hac.trans h)
            simp [Q, hac, hcb]
          · simp [Q, hac]
        rw [hzero, SimpleGraph.adjMatrix_apply]
        simp [glued, hab]

theorem OMA.solution : type_of% @OMA.S_mo_142344.main := by
  intro k
  refine ⟨glued G0 k, glued H0 k, inferInstance, inferInstance,
    glued_connected G0 G0_diam k, glued_connected H0 H0_diam k, ?_, ?_, ?_⟩
  · have hcos : ((glued H0 k).adjMatrix ℚ).charpoly = ((glued G0 k).adjMatrix ℚ).charpoly := by
      rw [← Q_conj_G k, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Q_sq k,
        Matrix.mul_one]
    exact hcos.symm
  · intro S hS
    let Sa : Fin (k + 1) → Finset (Fin 8) := fun a =>
      Finset.univ.filter (fun v : Fin 8 => some (a, v) ∈ S)
    have hSa_ge : ∀ a : Fin (k + 1), 4 ≤ (Sa a).card := by
      intro a
      apply G0_min_res (Sa a)
      intro x y hxy hdx
      have hne : (some (a, x) : Option (Fin (k + 1) × Fin 8)) ≠ some (a, y) := by
        intro heq
        apply hxy
        exact (Prod.ext_iff.1 (Option.some.inj heq)).2
      obtain ⟨s, hs, hdist⟩ := hS (some (a, x)) (some (a, y)) hne
      rw [glued_dist_eq G0 G0_diam G0_tri G0_adj1,
          glued_dist_eq G0 G0_diam G0_tri G0_adj1] at hdist
      cases s with
      | none =>
        exact (hdist hdx).elim
      | some p =>
        rcases p with ⟨b, v⟩
        by_cases hab : a = b
        · subst hab
          refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hs⟩, ?_⟩
          simpa [gluedDist] using hdist
        · exfalso
          apply hdist
          simp [gluedDist, hab, hdx]
    have hdisj : (Finset.univ : Finset (Fin (k + 1))).biUnion (fun a => (Sa a).map
        ⟨fun v => some (a, v), fun u v h => (Prod.ext_iff.1 (Option.some.inj h)).2⟩) ⊆ S := by
      intro s hs
      rw [Finset.mem_biUnion] at hs
      obtain ⟨a, _, hsa⟩ := hs
      rw [Finset.mem_map] at hsa
      obtain ⟨v, hv, rfl⟩ := hsa
      exact (Finset.mem_filter.1 hv).2
    have hcard_le : (Finset.univ.biUnion (fun a : Fin (k + 1) => (Sa a).map
        ⟨fun v => some (a, v), fun u v h => (Prod.ext_iff.1 (Option.some.inj h)).2⟩)).card ≤ S.card :=
      Finset.card_le_card hdisj
    have hcard_eq : (Finset.univ.biUnion (fun a : Fin (k + 1) => (Sa a).map
        ⟨fun v => some (a, v), fun u v h => (Prod.ext_iff.1 (Option.some.inj h)).2⟩)).card =
        ∑ a : Fin (k + 1), (Sa a).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_map] at hs1 hs2
        obtain ⟨u, _, rfl⟩ := hs1
        obtain ⟨v, _, heq⟩ := hs2
        exact hab (Prod.ext_iff.1 (Option.some.inj heq)).1.symm
    have hsum : 4 * (k + 1) ≤ ∑ a : Fin (k + 1), (Sa a).card := by
      calc
        4 * (k + 1) = ∑ _a : Fin (k + 1), 4 := by simp [mul_comm]
        _ ≤ ∑ a : Fin (k + 1), (Sa a).card := Finset.sum_le_sum fun a _ => hSa_ge a
    exact le_trans hsum (hcard_eq ▸ hcard_le)
  · let T0 : Finset (Fin 8) := {0, 2, 4}
    let Tcopies : Finset (Option (Fin (k + 1) × Fin 8)) :=
      Finset.univ.biUnion (fun a : Fin (k + 1) => T0.map
        ⟨fun v => some (a, v), fun u v h => (Prod.ext_iff.1 (Option.some.inj h)).2⟩)
    let T : Finset (Option (Fin (k + 1) × Fin 8)) := insert none Tcopies
    refine ⟨T, ?_, ?_⟩
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some py =>
          refine ⟨none, Finset.mem_insert_self none Tcopies, ?_⟩
          rw [glued_dist_eq H0 H0_diam H0_tri H0_adj1,
              glued_dist_eq H0 H0_diam H0_tri H0_adj1]
          simpa [gluedDist, H0_sym] using (H0_root_ne py.2).symm
      | some px =>
        cases y with
        | none =>
          refine ⟨none, Finset.mem_insert_self none Tcopies, ?_⟩
          rw [glued_dist_eq H0 H0_diam H0_tri H0_adj1,
              glued_dist_eq H0 H0_diam H0_tri H0_adj1]
          simpa [gluedDist, H0_sym] using H0_root_ne px.2
        | some py =>
          rcases px with ⟨a, u⟩
          rcases py with ⟨b, v⟩
          by_cases hab : a = b
          · subst hab
            have huv : u ≠ v := fun h => hxy (by subst h; rfl)
            obtain ⟨s, hs, hne⟩ := H0_resolves_local u v huv
            refine ⟨some (a, s), Finset.mem_insert_of_mem ?_, ?_⟩
            · rw [Finset.mem_biUnion]
              exact ⟨a, Finset.mem_univ a, Finset.mem_map.2 ⟨s, hs, rfl⟩⟩
            · rw [glued_dist_eq H0 H0_diam H0_tri H0_adj1,
                  glued_dist_eq H0 H0_diam H0_tri H0_adj1]
              simpa [gluedDist] using hne
          · by_cases hroot : dR H0 (some u) none = dR H0 (some v) none
            · obtain ⟨s, hs, hlt⟩ := H0_cross_escape u
              refine ⟨some (a, s), Finset.mem_insert_of_mem ?_, ?_⟩
              · rw [Finset.mem_biUnion]
                exact ⟨a, Finset.mem_univ a, Finset.mem_map.2 ⟨s, hs, rfl⟩⟩
              · rw [glued_dist_eq H0 H0_diam H0_tri H0_adj1,
                    glued_dist_eq H0 H0_diam H0_tri H0_adj1]
                dsimp only [gluedDist]
                rw [if_pos rfl, if_neg (Ne.symm hab), ← hroot]
                exact ne_of_lt hlt
            · refine ⟨none, Finset.mem_insert_self none Tcopies, ?_⟩
              rw [glued_dist_eq H0 H0_diam H0_tri H0_adj1,
                  glued_dist_eq H0 H0_diam H0_tri H0_adj1]
              simpa [gluedDist, H0_sym] using hroot
    · have hnone : none ∉ Tcopies := by
        intro hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨a, _, ha⟩ := hmem
        rw [Finset.mem_map] at ha
        obtain ⟨v, _, hv⟩ := ha
        cases hv
      rw [Finset.card_insert_of_notMem hnone, Finset.card_biUnion]
      · have hT0 : T0.card = 3 := by decide
        simp [Finset.card_map, hT0, mul_comm, add_comm]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_map] at hs1 hs2
        obtain ⟨u, _, rfl⟩ := hs1
        obtain ⟨v, _, heq⟩ := hs2
        exact hab (Prod.ext_iff.1 (Option.some.inj heq)).1.symm
