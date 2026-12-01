import OMAStatements.S_oeis_a285766

namespace A285766Proof

open OMA.S_oeis_a285766 Finset PowerSeries

lemma mem_square' {lo hi a b : ℤ} :
    (a, b) ∈ square lo hi ↔ lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi := by
  simp only [square, mem_product, mem_Icc, and_assoc]

lemma mem_board' {n : ℕ} {a b : ℤ} :
    (a, b) ∈ board n ↔ 0 ≤ a ∧ a ≤ n ∧ 0 ≤ b ∧ b ≤ n := mem_square'

lemma mem_banks {n : ℕ} {W : Finset Cell} {p : Cell} :
    p ∈ banks n W ↔ p ∈ board n ∧ p ∉ W ∧ ∃ w ∈ W, Rook w p := by
  unfold banks
  simp only [mem_filter, mem_sdiff, and_assoc]

noncomputable def LW (n : ℕ) (x y : ℤ) : Finset Cell :=
  Icc 1 ((n:ℤ)-1) ×ˢ {y} ∪ {x} ×ˢ Icc 1 ((n:ℤ)-1)

lemma mem_LW' {n : ℕ} {x y a b : ℤ} : (a, b) ∈ LW n x y ↔
    (1 ≤ a ∧ a ≤ (n:ℤ)-1 ∧ b = y) ∨ (a = x ∧ 1 ≤ b ∧ b ≤ (n:ℤ)-1) := by
  simp only [LW, mem_union, mem_product, mem_Icc, mem_singleton]
  tauto

lemma rook_iff (a b c d : ℤ) : Rook (a, b) (c, d) ↔
    (a = c ∧ (b + 1 = d ∨ d + 1 = b)) ∨ (b = d ∧ (a + 1 = c ∨ c + 1 = a)) := Iff.rfl

lemma onebend_iff {n : ℕ} {W : Finset Cell} (h : OneBend n W) :
    2 ≤ n ∧ ∃ x y : ℤ, (x = 1 ∨ x = (n:ℤ)-1) ∧ (y = 1 ∨ y = (n:ℤ)-1) ∧ W = LW n x y := by
  obtain ⟨x, x', y, y', h1, h2, h3, h4, rfl⟩ := h
  refine ⟨?_, x, y, ?_, ?_, ?_⟩
  · have := min_le_max (a := x) (b := x')
    rw [h1, h2] at this
    omega
  · rcases le_total x x' with hx | hx
    · rw [min_eq_left hx] at h1; omega
    · rw [max_eq_left hx] at h2; omega
  · rcases le_total y y' with hy | hy
    · rw [min_eq_left hy] at h3; omega
    · rw [max_eq_left hy] at h4; omega
  · rw [h1, h2, h3, h4]; rfl

def L (n : ℕ) : ℕ := 2 * (n - 1) + (n - 2) + (n - 3) + 2

def g (n : ℕ) (x y ox ax ix oy ay iy fx fy : ℤ) (k : ℕ) : Cell :=
  if k < n - 1 then (1 + (k:ℤ), oy)
  else if k < 2 * (n - 1) then (ox, 1 + ((k - (n - 1) : ℕ) : ℤ))
  else if k < 2 * (n - 1) + (n - 2) then (ax + ((k - 2 * (n - 1) : ℕ) : ℤ), iy)
  else if k < 2 * (n - 1) + (n - 2) + (n - 3) then
    (ix, ay + ((k - (2 * (n - 1) + (n - 2)) : ℕ) : ℤ))
  else if k = 2 * (n - 1) + (n - 2) + (n - 3) then (fx, y)
  else (x, fy)

def PX (n : ℕ) (x ox ax ix fx : ℤ) : Prop :=
  (x = 1 ∧ ox = 0 ∧ ax = 2 ∧ ix = 2 ∧ fx = n) ∨
  (x = (n:ℤ) - 1 ∧ ox = n ∧ ax = 1 ∧ ix = (n:ℤ) - 2 ∧ fx = 0)

def PY (n : ℕ) (y oy ay iy fy : ℤ) : Prop :=
  (y = 1 ∧ oy = 0 ∧ ay = 3 ∧ iy = 2 ∧ fy = n) ∨
  (y = (n:ℤ) - 1 ∧ oy = n ∧ ay = 1 ∧ iy = (n:ℤ) - 2 ∧ fy = 0)

lemma g_mem {n : ℕ} (hn : 2 ≤ n) {x y ox ax ix oy ay iy fx fy : ℤ}
    (hx : PX n x ox ax ix fx) (hy : PY n y oy ay iy fy) {k : ℕ} (hk : k < L n) :
    g n x y ox ax ix oy ay iy fx fy k ∈ banks n (LW n x y) := by
  unfold PX at hx; unfold PY at hy; unfold L at hk
  unfold g
  split_ifs with h1 h2 h3 h4 h5 <;> rw [mem_banks, mem_board', mem_LW']
  · exact ⟨by omega, by omega, (1 + (k:ℤ), y), mem_LW'.2 (by omega),
      (rook_iff _ _ _ _).2 (by omega)⟩
  · exact ⟨by omega, by omega, (x, 1 + ((k - (n - 1) : ℕ) : ℤ)), mem_LW'.2 (by omega),
      (rook_iff _ _ _ _).2 (by omega)⟩
  · exact ⟨by omega, by omega, (ax + ((k - 2 * (n - 1) : ℕ) : ℤ), y), mem_LW'.2 (by omega),
      (rook_iff _ _ _ _).2 (by omega)⟩
  · exact ⟨by omega, by omega, (x, ay + ((k - (2 * (n - 1) + (n - 2)) : ℕ) : ℤ)),
      mem_LW'.2 (by omega), (rook_iff _ _ _ _).2 (by omega)⟩
  · exact ⟨by omega, by omega, ((n:ℤ) - x, y), mem_LW'.2 (by omega),
      (rook_iff _ _ _ _).2 (by omega)⟩
  · exact ⟨by omega, by omega, (x, (n:ℤ) - y), mem_LW'.2 (by omega),
      (rook_iff _ _ _ _).2 (by omega)⟩

lemma g_inj {n : ℕ} (hn : 2 ≤ n) {x y ox ax ix oy ay iy fx fy : ℤ}
    (hx : PX n x ox ax ix fx) (hy : PY n y oy ay iy fy) {k1 k2 : ℕ} (hk1 : k1 < L n)
    (hk2 : k2 < L n)
    (h : g n x y ox ax ix oy ay iy fx fy k1 = g n x y ox ax ix oy ay iy fx fy k2) :
    k1 = k2 := by
  unfold PX at hx; unfold PY at hy; unfold L at hk1 hk2
  unfold g at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma cover {n : ℕ} (hn : 2 ≤ n) {p : Cell} (hp : p ∈ banks n (LW n 1 1)) :
    ∃ k ∈ range (L n), g n 1 1 0 2 2 0 3 2 n n k = p := by
  obtain ⟨a, b⟩ := p
  rw [mem_banks, mem_board', mem_LW'] at hp
  obtain ⟨hb, hW, ⟨c, d⟩, hw, hr⟩ := hp
  rw [mem_LW'] at hw
  rw [rook_iff] at hr
  have key : (b = 0 ∧ 1 ≤ a ∧ a ≤ (n:ℤ)-1) ∨ (a = 0 ∧ 1 ≤ b ∧ b ≤ (n:ℤ)-1) ∨
      (b = 2 ∧ 2 ≤ a ∧ a ≤ (n:ℤ)-1) ∨ (a = 2 ∧ 3 ≤ b ∧ b ≤ (n:ℤ)-1) ∨
      (a = n ∧ b = 1) ∨ (a = 1 ∧ b = n) := by omega
  simp only [mem_range]
  unfold L
  rcases key with h | h | h | h | h | h
  · refine ⟨(a - 1).toNat, by omega, ?_⟩
    unfold g; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨n - 1 + (b - 1).toNat, by omega, ?_⟩
    unfold g; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨2 * (n - 1) + (a - 2).toNat, by omega, ?_⟩
    unfold g; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨2 * (n - 1) + (n - 2) + (b - 3).toNat, by omega, ?_⟩
    unfold g; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨2 * (n - 1) + (n - 2) + (n - 3), by omega, ?_⟩
    unfold g; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨2 * (n - 1) + (n - 2) + (n - 3) + 1, by omega, ?_⟩
    unfold g; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

lemma card_bound {n : ℕ} {h : Cell → ℕ} (ht : Terrain n h) {T : Finset Cell}
    (hT : T ⊆ board n) {H : ℕ} (hH : ∀ p ∈ T, H ≤ h p) (hH2 : H ≤ (n+1)^2 + 1) :
    H + T.card ≤ (n+1)^2 + 1 := by
  have := Finset.card_le_card_of_injOn h (t := Icc H ((n+1)^2))
    (fun p hp => mem_Icc.2 ⟨hH p hp, (ht.range p (hT hp)).2⟩)
    (Set.InjOn.mono (Finset.coe_subset.2 hT) ht.inj)
  rw [Nat.card_Icc] at this
  generalize (n+1)^2 = M at *
  omega

lemma upper {n : ℕ} {v : ℕ} (hv : v ∈ spillLevels n) (hn : 2 ≤ n) :
    v + L n ≤ (n+1)^2 + 1 := by
  rcases hv with rfl | ⟨h, W, ht, hW, hl⟩
  · have h1 : L n ≤ 4 * n := by unfold L; omega
    have h2 : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h3 : (n+1)^2 = n * n + 2 * n + 1 := by ring
    omega
  · obtain ⟨-, x, y, hx, hy, rfl⟩ := onebend_iff hW
    obtain ⟨ox, ax, ix, fx, hPX⟩ : ∃ ox ax ix fx, PX n x ox ax ix fx := by
      rcases hx with rfl | rfl
      · exact ⟨0, 2, 2, n, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨n, 1, (n:ℤ)-2, 0, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨oy, ay, iy, fy, hPY⟩ : ∃ oy ay iy fy, PY n y oy ay iy fy := by
      rcases hy with rfl | rfl
      · exact ⟨0, 3, 2, n, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨n, 1, (n:ℤ)-2, 0, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨-, -, -, -, hbank, s, hs, hsH, -⟩ := hl
    have hsub : (range (L n)).image (g n x y ox ax ix oy ay iy fx fy) ⊆
        banks n (LW n x y) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hp
      exact g_mem hn hPX hPY (mem_range.1 hk)
    have hcard : ((range (L n)).image (g n x y ox ax ix oy ay iy fx fy)).card = L n := by
      rw [card_image_of_injOn, card_range]
      intro k1 hk1 k2 hk2 he
      exact g_inj hn hPX hPY (mem_range.1 hk1) (mem_range.1 hk2) he
    have hbd : banks n (LW n x y) ⊆ board n := fun p hp => (mem_banks.1 hp).1
    have hs2 : h s ≤ (n+1)^2 := (ht.range s (hbd hs)).2
    have := card_bound ht (hsub.trans hbd) (fun p hp => hbank p (hsub hp)) (by omega)
    omega

lemma exists_enum (S : Finset Cell) :
    ∃ e : Cell → ℕ, Set.InjOn e S ∧ ∀ p ∈ S, e p < S.card := by
  classical
  refine ⟨fun p => if hp : p ∈ S then (S.equivFin ⟨p, hp⟩ : ℕ) else 0, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_coe] at hp hq
    simp only [hp, hq, dif_pos] at hpq
    have := S.equivFin.injective (Fin.ext hpq)
    exact congrArg Subtype.val this
  · intro p hp
    simp only [hp, dif_pos]
    exact (S.equivFin ⟨p, hp⟩).isLt

lemma construct {n : ℕ} {W : Finset Cell} (hW : OneBend n W) (hne : W.Nonempty)
    (hin : W ⊆ inside n) (hlk : Linked Rook W) {s : Cell} (hs : s ∈ banks n W)
    (hsb : s ∉ inside n) :
    (n+1)^2 + 1 - (banks n W).card ∈ spillLevels n := by
  classical
  have hTB : banks n W ⊆ board n := fun p hp => (mem_banks.1 hp).1
  have hBcard : (board n).card = (n+1)^2 := by
    simp only [board, square, card_product, Int.card_Icc]
    have : ((n:ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [this, sq]
  have hTc : (banks n W).card ≤ (board n).card := card_le_card hTB
  have hT1 : 1 ≤ (banks n W).card := card_pos.2 ⟨s, hs⟩
  obtain ⟨e1, he1, he1b⟩ := exists_enum ((banks n W).erase s)
  obtain ⟨e2, he2, he2b⟩ := exists_enum (board n \ banks n W)
  have hc1 : ((banks n W).erase s).card = (banks n W).card - 1 := card_erase_of_mem hs
  have hc2 : (board n \ banks n W).card = (board n).card - (banks n W).card :=
    card_sdiff_of_subset hTB
  generalize hT : banks n W = T at *
  generalize hB : board n = B at *
  generalize hM : (n+1)^2 = M at *
  let h : Cell → ℕ := fun p =>
    if p = s then M + 1 - T.card else if p ∈ T then M + 1 - T.card + 1 + e1 p else 1 + e2 p
  refine Or.inr ⟨h, W, ⟨?_, ?_⟩, hW, ?_⟩
  · intro p hp
    rw [hB] at hp
    simp only [h]
    split_ifs with h1 h2
    · omega
    · have := he1b p (mem_erase.2 ⟨h1, h2⟩); omega
    · have := he2b p (mem_sdiff.2 ⟨hp, h2⟩); omega
  · have cls : ∀ p ∈ B, (p = s ∧ h p = M + 1 - T.card) ∨
        (p ∈ T.erase s ∧ h p = M + 1 - T.card + 1 + e1 p ∧ e1 p < T.card - 1) ∨
        (p ∈ B \ T ∧ h p = 1 + e2 p ∧ e2 p < M - T.card) := by
      intro p hp
      simp only [h]
      split_ifs with h1 h2
      · exact Or.inl ⟨h1, rfl⟩
      · have := he1b p (mem_erase.2 ⟨h1, h2⟩)
        exact Or.inr (Or.inl ⟨mem_erase.2 ⟨h1, h2⟩, rfl, by omega⟩)
      · have := he2b p (mem_sdiff.2 ⟨hp, h2⟩)
        exact Or.inr (Or.inr ⟨mem_sdiff.2 ⟨hp, h2⟩, rfl, by omega⟩)
    intro p hp q hq hpq
    rw [Finset.mem_coe, hB] at hp hq
    rcases cls p hp with ⟨rfl, ep⟩ | ⟨mp, ep, bp⟩ | ⟨mp, ep, bp⟩ <;>
    rcases cls q hq with ⟨rfl, eq⟩ | ⟨mq, eq, bq⟩ | ⟨mq, eq, bq⟩
    · rfl
    all_goals first
      | (exfalso; omega)
      | exact he1 (Finset.mem_coe.2 mp) (Finset.mem_coe.2 mq) (by omega)
      | exact he2 (Finset.mem_coe.2 mp) (Finset.mem_coe.2 mq) (by omega)
  · have hsT : s ∈ T := hs
    refine ⟨hne, hin, hlk, ?_, ?_, s, by rw [hT]; exact hs, by simp [h], s, ?_,
      Relation.ReflTransGen.refl⟩
    · intro w hw
      have hwT : w ∉ T := fun hw' => (mem_banks.1 (hT ▸ hw')).2.1 hw
      have hws : w ≠ s := fun e => hwT (e ▸ hsT)
      have hwB : w ∈ B := by
        rw [← hB]
        obtain ⟨a, b⟩ := w
        have := hin hw
        rw [mem_square'] at this
        rw [mem_board']
        omega
      have := he2b w (mem_sdiff.2 ⟨hwB, hwT⟩)
      simp only [h, hws, hwT, if_false]
      omega
    · intro p hp
      rw [hT] at hp
      simp only [h]
      split_ifs <;> omega
    · exact mem_sdiff.2 ⟨by rw [hB]; exact hTB hsT, hsb⟩

lemma linked_L {n : ℕ} : Linked Rook (LW n 1 1) := by
  intro f hf
  have row : ∀ m : ℕ, (1 + (m:ℤ)) ≤ n - 1 → f (1 + m, 1) = f (1, 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      symm
      apply hf
      · exact mem_LW'.2 (by omega)
      · exact mem_LW'.2 (by omega)
      · rw [rook_iff]; omega
  have col : ∀ m : ℕ, (1 + (m:ℤ)) ≤ n - 1 → f (1, 1 + m) = f (1, 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      symm
      apply hf
      · exact mem_LW'.2 (by omega)
      · exact mem_LW'.2 (by omega)
      · rw [rook_iff]; omega
  have all : ∀ p ∈ LW n 1 1, f p = f (1, 1) := by
    rintro ⟨a, b⟩ hp
    rw [mem_LW'] at hp
    rcases hp with ⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩
    · have := row (a - 1).toNat (by omega)
      rwa [show (1:ℤ) + ((a - 1).toNat : ℤ) = a by omega] at this
    · have := col (b - 1).toNat (by omega)
      rwa [show (1:ℤ) + ((b - 1).toNat : ℤ) = b by omega] at this
  intro p hp q hq
  rw [all p hp, all q hq]

lemma hs_ge2 {n : ℕ} (hn : 2 ≤ n) : highestSpill n + L n = (n+1)^2 + 1 := by
  have h1 : min (1:ℤ) ((n:ℤ)-1) = 1 := min_eq_left (by omega)
  have h2 : max (1:ℤ) ((n:ℤ)-1) = (n:ℤ)-1 := max_eq_right (by omega)
  have hW : OneBend n (LW n 1 1) :=
    ⟨1, (n:ℤ)-1, 1, (n:ℤ)-1, h1, h2, h1, h2, by rw [h1, h2]; rfl⟩
  have hs : ((1:ℤ), (0:ℤ)) ∈ banks n (LW n 1 1) := by
    rw [mem_banks, mem_board', mem_LW']
    exact ⟨by omega, by omega, (1, 1), mem_LW'.2 (by omega), (rook_iff _ _ _ _).2 (by omega)⟩
  have hsb : ((1:ℤ), (0:ℤ)) ∉ inside n := by
    rw [mem_square']; omega
  have hin : LW n 1 1 ⊆ inside n := by
    rintro ⟨a, b⟩ hp
    rw [mem_LW'] at hp
    rw [mem_square']
    omega
  have hmem := construct hW ⟨(1, 1), mem_LW'.2 (by omega)⟩ hin linked_L hs hsb
  have hcov : (banks n (LW n 1 1)).card ≤ L n := by
    calc (banks n (LW n 1 1)).card
        ≤ ((range (L n)).image (g n 1 1 0 2 2 0 3 2 n n)).card := by
          apply card_le_card
          intro p hp
          obtain ⟨k, hk, he⟩ := cover hn hp
          exact mem_image.2 ⟨k, hk, he⟩
      _ ≤ (range (L n)).card := card_image_le
      _ = L n := card_range _
  have h3 := upper hmem hn
  have hgreat : IsGreatest (spillLevels n) ((n+1)^2 + 1 - (banks n (LW n 1 1)).card) :=
    ⟨hmem, fun v hv => by have := upper hv hn; omega⟩
  rw [highestSpill, hgreat.csSup_eq]
  omega

lemma hs_le1 {n : ℕ} (hn : n ≤ 1) : highestSpill n = 0 := by
  have : IsGreatest (spillLevels n) 0 := ⟨Or.inl rfl, fun v hv => by
    rcases hv with rfl | ⟨h, W, -, hW, -⟩
    · exact le_rfl
    · have := (onebend_iff hW).1; omega⟩
  rw [highestSpill, this.csSup_eq]

lemma part1 (n : ℕ) (hn : 2 < n) : (highestSpill n : ℤ) = (n:ℤ)^2 - 2*n + 7 := by
  have e1 := hs_ge2 (n := n) (by omega)
  have e2 : L n + 5 = 4 * n := by unfold L; omega
  have e1' : (highestSpill n : ℤ) + (L n : ℤ) = ((n:ℤ)+1)^2 + 1 := by exact_mod_cast e1
  have e2' : (L n : ℤ) + 5 = 4 * (n:ℤ) := by exact_mod_cast e2
  linear_combination e1' - e2'

lemma val0 : highestSpill 0 = 0 := hs_le1 (by norm_num)
lemma val1 : highestSpill 1 = 0 := hs_le1 le_rfl
lemma val2 : highestSpill 2 = 6 := by
  have := hs_ge2 (n := 2) le_rfl
  simp only [L] at this
  omega
lemma val3 : highestSpill 3 = 10 := by
  have := part1 3 (by norm_num); norm_num at this; exact_mod_cast this
lemma val4 : highestSpill 4 = 15 := by
  have := part1 4 (by norm_num); norm_num at this; exact_mod_cast this
lemma val5 : highestSpill 5 = 22 := by
  have := part1 5 (by norm_num); norm_num at this; exact_mod_cast this

lemma series_eq : series highestSpill * (1 - X)^3 =
    (X^2 * (6 - 8*X + 3*X^2 + X^3) : Series) := by
  set p := series highestSpill with hp
  rw [show p * (1 - X)^3 = p - 3 • (p * X^1) + 3 • (p * X^2) - p * X^3 by
        simp only [nsmul_eq_mul]; push_cast; ring,
    show (X^2 * (6 - 8*X + 3*X^2 + X^3) : Series) = 6 • X^2 - 8 • X^3 + 3 • X^4 + X^5 by
        simp only [nsmul_eq_mul]; push_cast; ring]
  ext k
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, hp, series, coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hk : k < 6
  · interval_cases k <;> simp [val0, val1, val2, val3, val4, val5]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
    simp only [show 6 + j - 1 = j + 5 by omega, show 6 + j - 2 = j + 4 by omega,
      show 6 + j - 3 = j + 3 by omega, show 1 ≤ 6 + j by omega, show 2 ≤ 6 + j by omega,
      show 3 ≤ 6 + j by omega, show 6 + j ≠ 2 by omega, show 6 + j ≠ 3 by omega,
      show 6 + j ≠ 4 by omega, show 6 + j ≠ 5 by omega, if_true, if_false]
    rw [show 6 + j = j + 6 by omega, part1 (j + 6) (by omega), part1 (j + 5) (by omega),
      part1 (j + 4) (by omega), part1 (j + 3) (by omega)]
    push_cast
    ring

theorem main' : type_of% @OMA.S_oeis_a285766.main := by
  refine ⟨part1, ?_, series_eq⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, part1 _ (by omega), part1 (m + 5) (by omega),
    part1 (m + 4) (by omega), part1 (m + 3) (by omega)]
  push_cast
  ring

end A285766Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285766.main := A285766Proof.main'
