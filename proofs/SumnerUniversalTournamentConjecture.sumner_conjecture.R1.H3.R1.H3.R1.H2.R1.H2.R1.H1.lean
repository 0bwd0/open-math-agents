import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- R24133–R24135; the Hall-deficit criterion and core/leaf gluing originate in PR #156193 (asternberg).

open SimpleGraph Digraph SumnerUniversalTournamentConjecture Finset
open private embeds_of_master_hall_criterion leaf_partition_sum disjoint_omission_out disjoint_omission_in
  from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1

namespace Sumner.HallExtension

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]

abbrev leaves := univ.filter fun w : W => (univ.filter fun z : W => D.Adj w z ∨ D.Adj z w).card = 1
abbrev core := univ.filter fun w : W => (univ.filter fun z : W => D.Adj w z ∨ D.Adj z w).card ≠ 1
abbrev pos (p : W) := ((leaves D).filter (fun l => D.Adj p l)).card
abbrev neg (p : W) := ((leaves D).filter (fun l => D.Adj l p)).card
abbrev semi (b : ℕ) := ∀ v : V, b ≤ (univ.filter (G.Adj v)).card ∧
    b ≤ (univ.filter (fun u => G.Adj u v)).card

variable {D G} {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

include hn hW hD hV hG hc in
theorem embeds_of_omissions {a : ℕ} (ha : 1 ≤ a) (hak : a ≤ (leaves D).card)
    (hs : semi G (n-1-a)) (r : W) (hr : r ∈ core D)
    (hM : a ≤ max (pos D r) (neg D r) + ∑ p ∈ (core D).erase r, min (pos D p) (neg D p)) :
    Embeds D G := by
  classical
  have partition := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at partition
  by_cases he : neg D r ≤ pos D r
  · refine embeds_of_master_hall_criterion hn ha D hW hD G hV hG hs hak hc r
      (mem_filter.mp hr).2 true ?_
    dsimp only
    intro d hd _ A B hA hB hdis hnot _ _ _ _ _
    change (∑ p ∈ A, pos D p) + (∑ p ∈ B, neg D p) < (leaves D).card-d
    have h := disjoint_omission_out (core D) A B (pos D) (neg D) hA hB hdis hr (hnot rfl)
    omega
  · refine embeds_of_master_hall_criterion hn ha D hW hD G hV hG hs hak hc r
      (mem_filter.mp hr).2 false ?_
    dsimp only
    intro d hd _ A B hA hB hdis _ hnot _ _ _ _
    change (∑ p ∈ A, pos D p) + (∑ p ∈ B, neg D p) < (leaves D).card-d
    have h := disjoint_omission_in (core D) A B (pos D) (neg D) hA hB hdis hr (hnot rfl)
    omega

theorem parent_bound (m b e : ℕ) (h : m*(m-1)+2*e ≤ 2*m*b) : m ≤ 2*b+1 := by
  by_cases hh : m ≤ 2*b+1
  · exact hh
  have hm : 0 < m := by omega
  have lt : 2*b < m-1 := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left lt hm
  rw [show m*(2*b) = 2*m*b by ac_rfl] at hmul
  omega

private theorem minority_bound (x y u v d : ℕ) (hk : 11 ≤ x+y) (hd : 0 < d) (ha : d < 4)
    (hminor : x ≤ y ∨ y = 0) (hu : u < x) (hv : v ≤ y)
    (hp : u ≤ 2*(4-d-1)+1) (hm : v ≤ 2*(4-d-1)+1) : u+v < x+y-d := by omega

omit [Fintype W] [DecidableEq W] in
theorem supported {f : W → ℕ} {C : Finset W} (hp : 0 < ∑ p ∈ C, f p) :
    ∃ r ∈ C, 0 < f r := by
  by_contra! h
  have z : ∑ p ∈ C, f p = 0 := sum_eq_zero fun p hp => by have := h p hp; omega
  omega

include hn hW hD hV hG hc in
theorem embeds_singletons_eleven (hk : 11 ≤ (leaves D).card) (hs : semi G (n-1-4))
    (hunit : ∀ p ∈ core D, pos D p + neg D p ≤ 1) : Embeds D G := by
  classical
  let C := core D
  let P := pos D
  let Q := neg D
  let X := ∑ p ∈ C, P p
  let Y := ∑ p ∈ C, Q p
  have partition := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ C, (P p + Q p) at partition
  rw [sum_add_distrib] at partition
  change (leaves D).card = X + Y at partition
  have hcount (A : Finset W) (f : W → ℕ) (hf : ∀ p ∈ A, f p ≤ 1) :
      ∑ p ∈ A, f p ≤ A.card := by
    calc
      _ ≤ ∑ _p ∈ A, 1 := sum_le_sum hf
      _ = _ := by simp
  have hpin (f : W → ℕ) (r : W) (hr : r ∈ C) (hp : 0 < f r)
      (A : Finset W) (hA : A ⊆ C) (hnr : r ∉ A) : (∑ p ∈ A, f p) < ∑ p ∈ C, f p := by
    have sub : A ⊆ C.erase r := fun p h => mem_erase.mpr ⟨fun eq => hnr (eq ▸ h), hA h⟩
    have le := sum_le_sum_of_subset (f := f) sub
    have eq := add_sum_erase C f hr
    omega
  by_cases ho : 0 < X ∧ (X ≤ Y ∨ Y = 0)
  · obtain ⟨r,hr,hrp⟩ := supported (f := P) (C := C) ho.1
    refine embeds_of_master_hall_criterion hn (by decide : 1 ≤ 4) D hW hD G hV hG hs
      (show 4 ≤ (leaves D).card by omega) hc r (mem_filter.mp hr).2 true ?_
    dsimp only
    intro d hd _ A B hA hB _ hnot _ _ _ capA capB
    change (∑ p ∈ A, P p) + (∑ p ∈ B, Q p) < (leaves D).card-d
    have pa := hpin P r hr hrp A hA (hnot rfl)
    have qb := sum_le_sum_of_subset (f := Q) hB
    change (∑ p ∈ B, Q p) ≤ Y at qb
    change (∑ p ∈ A, P p) < X at pa
    have ap := hcount A P fun p hp => by have := hunit p (hA hp); change pos D p ≤ 1; omega
    have bq := hcount B Q fun p hp => by have := hunit p (hB hp); change neg D p ≤ 1; omega
    by_cases dz : d = 0
    · omega
    rw [partition]
    exact minority_bound X Y _ _ d (by omega) (by omega) hd ho.2 pa qb
      (ap.trans (parent_bound _ _ _ capA)) (bq.trans (parent_bound _ _ _ capB))
  · have hy : 0 < Y := by omega
    obtain ⟨r,hr,hrq⟩ := supported (f := Q) (C := C) hy
    refine embeds_of_master_hall_criterion hn (by decide : 1 ≤ 4) D hW hD G hV hG hs
      (show 4 ≤ (leaves D).card by omega) hc r (mem_filter.mp hr).2 false ?_
    dsimp only
    intro d hd _ A B hA hB _ _ hnot _ _ capA capB
    change (∑ p ∈ A, P p) + (∑ p ∈ B, Q p) < (leaves D).card-d
    have qb := hpin Q r hr hrq B hB (hnot rfl)
    have pa := sum_le_sum_of_subset (f := P) hA
    change (∑ p ∈ A, P p) ≤ X at pa
    change (∑ p ∈ B, Q p) < Y at qb
    have ap := hcount A P fun p hp => by have := hunit p (hA hp); change pos D p ≤ 1; omega
    have bq := hcount B Q fun p hp => by have := hunit p (hB hp); change neg D p ≤ 1; omega
    by_cases dz : d = 0
    · omega
    have h := minority_bound Y X _ _ d (by omega) (by omega) hd (by omega) qb pa
      (bq.trans (parent_bound _ _ _ capB)) (ap.trans (parent_bound _ _ _ capA))
    omega

/-- Outside vertices see all vertices of a module in the same two directions. -/
def homogeneous (S : Set V) := ∀ z ∉ S, ∀ p ∈ S, ∀ q ∈ S,
    (G.Adj z p ↔ G.Adj z q) ∧ (G.Adj p z ↔ G.Adj q z)

/-- A strong subtournament has edges in both directions across every proper cut. -/
def crossesCuts (S : Set V) := ∀ T : Set V, (S ∩ T).Nonempty → (S \ T).Nonempty →
    (∃ u ∈ S ∩ T, ∃ v ∈ S \ T, G.Adj u v) ∧
    (∃ u ∈ S ∩ T, ∃ v ∈ S \ T, G.Adj v u)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include hG in
theorem modules_nested {A B : Set V} (hA : homogeneous (G := G) A)
    (hB : homogeneous (G := G) B) (strong : crossesCuts (G := G) B)
    (hi : (B ∩ A).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  classical
  by_cases sub : A ⊆ B
  · exact Or.inl sub
  obtain ⟨a,ha,haB⟩ : ∃ a ∈ A, a ∉ B := by simpa [Set.subset_def] using sub
  right
  intro b hb
  by_contra hba
  obtain ⟨⟨u,hu,v,hv,huv⟩,⟨w,hw,z,hz,hzw⟩⟩ := strong A hi ⟨b,hb,hba⟩
  have hav := ((hA v hv.2 u hu.2 a ha).2).mp huv
  have hza := ((hA z hz.2 w hw.2 a ha).1).mp hzw
  have haz := ((hB a haB v hv.1 z hz.1).1).mp hav
  have hne : a ≠ z := fun eq => haB (eq ▸ hz.1)
  exact ((hG.2 a z hne).mp haz) hza

end Sumner.HallExtension

open SimpleGraph Digraph SumnerUniversalTournamentConjecture Finset
open private adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Ten
theorem rootedAvoidPair :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m + 5 ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V) (link : W → W → Prop), (∀ x, ¬link x x) →
          (∀ x y, link x y → link y x) → (∀ x y z, link x y → link x z → y=z) →
          ∀ (block : V → Finset V), (∀ x, (block x).card ≤ 5) →
          (∀ x y, x ∈ block y → y ∈ block x) →
          ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧ ∀ x y, link x y → f x ∉ block (f y) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0 link irr sym uniq block size flip
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl, ?_⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
      · intro x y h; rw [hall_r x,hall_r y] at h; exact (irr r h).elim
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r, hf'_avoid⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
        (fun x y => link x.val y.val) (fun x => irr x.val) (fun x y => sym x.val y.val)
        (fun x y z h1 h2 => Subtype.ext (uniq x.val y.val z.val h1 h2)) block size flip
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      let partner := Finset.univ.filter (fun y : S => link l y.val)
      let ban : Finset V := if h : partner.Nonempty then block (f' h.choose) else ∅
      have small : ban.card ≤ 5 := by dsimp only [ban]; split_ifs with h <;> first | exact size _ | simp
      have avoid (z : V) (hz : z ∉ ban) (y : S) (hy : link l y.val) : z ∉ block (f' y) := by
        have hym : y ∈ partner := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
        have ne : partner.Nonempty := ⟨y,hym⟩
        have eq : ne.choose = y := Subtype.ext (uniq l _ _ (Finset.mem_filter.mp ne.choose_spec).2 hy)
        simpa [ban,ne,eq] using hz
      have pick (N : Finset V) (hN : d ≤ N.card) (hnp : f' ⟨p,hpS⟩ ∉ N) :
          ∃ z ∈ N, z ∉ img ∧ z ∉ ban := by
        let forbid := img.erase (f' ⟨p,hpS⟩) ∪ ban
        have h1 := Finset.card_union_le (img.erase (f' ⟨p,hpS⟩)) ban
        rw [Finset.card_erase_of_mem hfp_mem,himg_card] at h1
        have h2 := Finset.le_card_sdiff forbid N
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (N \ forbid).card by dsimp [forbid] at h2 ⊢; omega)
        obtain ⟨hzN,hzF⟩ := Finset.mem_sdiff.mp hz
        have hne : z ≠ f' ⟨p,hpS⟩ := fun eq => hnp (eq ▸ hzN)
        exact ⟨z,hzN,fun h => hzF (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,h⟩)),
          fun h => hzF (Finset.mem_union_right _ h)⟩
      have hex_z : ∃ z : V, z ∉ img ∧ z ∉ ban ∧
          (D.Adj p l → G.Adj (f' ⟨p,hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p,hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hab | hba
        · obtain ⟨z,hz,hi,hb⟩ := pick _ (hdeg (f' ⟨p,hpS⟩)).1
            (fun h => hirr _ (Finset.mem_filter.mp h).2)
          exact ⟨z,hi,hb,fun _ => (Finset.mem_filter.mp hz).2, fun rev => absurd rev ((hO.2 _ _ hTlp.symm).mp hab)⟩
        · obtain ⟨z,hz,hi,hb⟩ := pick _ (hdeg (f' ⟨p,hpS⟩)).2
            (fun h => hirr _ (Finset.mem_filter.mp h).2)
          exact ⟨z,hi,hb,fun rev => absurd rev ((hO.2 _ _ hTlp).mp hba),fun _ => (Finset.mem_filter.mp hz).2⟩
      obtain ⟨z,hz_not,hz_ban,hz_out,hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

      · intro x y h
        change f x ∉ block (f y)
        by_cases hx : x = l <;> by_cases hy : y = l
        · rw [hx,hy] at h; exact (irr l h).elim
        · subst x; simpa [f,hy] using avoid z hz_ban ⟨y,hy⟩ h
        · subst y; simpa [f,hx] using (fun hz => avoid z hz_ban ⟨x,hx⟩ (sym _ _ h) (flip _ _ hz))
        · simpa [f,hx,hy] using hf'_avoid ⟨x,hx⟩ ⟨y,hy⟩ h

end Sumner.Ten

open Finset Digraph Sumner.HallExtension
open private two_mul_sum_outDeg_finset degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Ten
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
def five (G : Digraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  T.card = 5 ∧ homogeneous (G := G) (T : Set V) ∧ crossesCuts (G := G) (T : Set V) ∧
    ∀ v ∈ T, (T.filter (G.Adj v)).card = 2

theorem balancedCuts (T : Finset V) (hG : G.IsTournament) (hc : T.card = 5)
    (outB : ∀ v ∈ T, (T.filter (G.Adj v)).card = 2) : crossesCuts (G := G) (T : Set V) := by
  classical
  intro A h1 h2
  obtain ⟨x,hxT,hxA⟩ := h1
  obtain ⟨y,hyT,hyA⟩ := h2
  let P := T.filter (fun z => z ∈ A)
  let Q := T.filter (fun z => z ∉ A)
  have split : P.card + Q.card = 5 := by
    dsimp [P,Q]; rw [Finset.card_filter_add_card_filter_not, hc]
  have inB (v) (hv : v ∈ T) : (T.filter (fun z => G.Adj z v)).card = 2 := by
    have h := degree_sum_finset hG T v hv
    rw [hc,outB v hv] at h; omega
  have force (R : V → V → Prop) [DecidableRel R]
      (ht : ∀ p ∈ P, ∀ q ∈ Q, ¬ R p q → R q p)
      (boundO : ∀ v ∈ T, (T.filter (R v)).card = 2)
      (boundI : ∀ v ∈ T, (T.filter (fun z => R z v)).card = 2) :
      ∃ u ∈ (T : Set V) ∩ A, ∃ v ∈ (T : Set V) \ A, R u v := by
    by_contra! bad
    have rev (u) (hu : u ∈ P) (v) (hv : v ∈ Q) : R v u :=
      ht u hu v hv (bad u (Finset.mem_filter.mp hu) v (Finset.mem_filter.mp hv))
    have subP : P ⊆ T.filter (R y) := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,rev _ hu _ (Finset.mem_filter.mpr ⟨hyT,hyA⟩)⟩
    have subQ : Q ⊆ T.filter (fun z => R z x) := fun v hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,rev _ (Finset.mem_filter.mpr ⟨hxT,hxA⟩) _ hv⟩
    have hp := Finset.card_le_card subP
    have hq := Finset.card_le_card subQ
    rw [boundO _ hyT] at hp
    rw [boundI _ hxT] at hq
    omega
  have ne (p) (hp : p ∈ P) (q) (hq : q ∈ Q) : p ≠ q :=
    fun eq => (Finset.mem_filter.mp hq).2 (eq ▸ (Finset.mem_filter.mp hp).2)
  exact ⟨force G.Adj (fun p hp q hq h => not_not.mp ((hG.2 _ _ (ne p hp q hq)).not.mp h))
    outB inB, force (fun x y => G.Adj y x) (fun p hp q hq h => (hG.2 _ _ (ne p hp q hq)).mpr h) inB outB⟩

theorem hallEqualityFive (K T U : Finset V) (hG : G.IsTournament) (hc : T.card = 5)
    (sub : T ⊆ K) (hu : U.card ≤ 8)
    (cut : ∀ v ∈ T, (K.filter (G.Adj v)).card ≤ 2)
    (supply : ∀ v ∈ T, K.card + 5 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (choices : ∀ v ∈ T, ((Finset.univ \ K).filter (fun u => G.Adj u v)) ⊆ U) :
    five G T := by
  classical
  let b (v : V) := (T.filter (G.Adj v)).card
  have le (v) (hv : v ∈ T) : b v ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (cut _ hv)
  have total := two_mul_sum_outDeg_finset hG T
  change 2*(∑ v ∈ T, b v) = T.card*(T.card-1) at total
  rw [hc] at total
  have reg (v) (hv : v ∈ T) : b v = 2 := by
    have e := Finset.add_sum_erase T b hv
    have l : ∑ u ∈ T.erase v, b u ≤ ∑ _u ∈ T.erase v, 2 := Finset.sum_le_sum fun u h => le _ (Finset.mem_erase.mp h).2
    simp [Finset.card_erase_of_mem hv,hc] at l
    have := le v hv
    omega
  have eqInside (v) (hv : v ∈ T) : T.filter (G.Adj v) = K.filter (G.Adj v) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ sub) (by have := cut v hv; have := reg v hv; change (T.filter (G.Adj v)).card = 2 at this; omega)
  have eqOutside (v) (hv : v ∈ T) : (Finset.univ \ K).filter (fun u => G.Adj u v) = U := by
    refine Finset.eq_of_subset_of_card_le (choices _ hv) ?_
    have eq := degree_sum_finset hG K v (sub hv)
    rw [←eqInside v hv] at eq
    have hr := reg v hv
    change (T.filter (G.Adj v)).card = 2 at hr
    have part := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun u => G.Adj u v)) (p := fun z => z ∈ K)
    have e1 : (Finset.univ.filter (fun u => G.Adj u v)).filter (fun z => z ∈ K) = K.filter (fun u => G.Adj u v) := by ext; simp [and_comm]
    have e2 : (Finset.univ.filter (fun u => G.Adj u v)).filter (fun z => z ∉ K) = (Finset.univ \ K).filter (fun u => G.Adj u v) := by ext; simp [and_comm]
    rw [e1,e2] at part
    have := supply v hv
    omega
  refine ⟨hc,?_,balancedCuts T hG hc reg,reg⟩
  intro z hz p hp q hq
  have nz (v) (hv : v ∈ T) : v ≠ z := fun eq => hz (eq ▸ hv)
  have same : G.Adj z p ↔ G.Adj z q := by
    by_cases hK : z ∈ K
    · have forced (v) (hv : v ∈ T) : G.Adj z v := by
        apply (hG.2 _ _ (nz v hv).symm).mpr
        intro bad
        have mem : z ∈ K.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hK,bad⟩
        rw [←eqInside v hv] at mem
        exact hz (Finset.mem_filter.mp mem).1
      exact iff_of_true (forced _ hp) (forced _ hq)
    · have iffU (v) (hv : v ∈ T) : G.Adj z v ↔ z ∈ U := by
        rw [←eqOutside v hv]; simp [hK]
      exact (iffU _ hp).trans (iffU _ hq).symm
  exact ⟨same,(hG.2 _ _ (nz p hp)).trans (same.not.trans (hG.2 _ _ (nz q hq)).symm)⟩

noncomputable def blockOf (G : Digraph V) [DecidableRel G.Adj] (x : V) : Finset V := by
  classical
  exact if h : ∃ T, five G T ∧ x ∈ T then h.choose else ∅

theorem block_eq (hG : G.IsTournament) {T : Finset V} (ht : five G T) {x : V} (hx : x ∈ T) :
    blockOf G x = T := by
  classical
  have h : ∃ S, five G S ∧ x ∈ S := ⟨T,ht,hx⟩
  simp only [blockOf,dif_pos h]
  obtain ⟨hs,hxs⟩ := h.choose_spec
  have alt := modules_nested hG hs.2.1 ht.2.1 ht.2.2.1 (show ((T : Set V) ∩ (h.choose : Set V)).Nonempty from ⟨x,hx,hxs⟩)
  rcases alt with sub | sub
  · exact Finset.eq_of_subset_of_card_le sub (by rw [hs.1,ht.1])
  · exact (Finset.eq_of_subset_of_card_le sub (by rw [hs.1,ht.1])).symm

theorem block_small (x : V) : (blockOf G x).card ≤ 5 := by
  classical
  unfold blockOf; split_ifs with h
  · exact h.choose_spec.1.1.le
  · simp

theorem block_flip (hG : G.IsTournament) (x y : V) (hx : x ∈ blockOf G y) : y ∈ blockOf G x := by
  classical
  by_cases h : ∃ T, five G T ∧ y ∈ T
  · have hy := h.choose_spec
    rw [block_eq hG hy.1 hy.2] at hx
    rw [block_eq hG hy.1 hx]; exact hy.2
  · simp [blockOf,h] at hx
end Sumner.Ten

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.HallExtension
open private adj_or_rev_orient degree_sum_finset core_isTree leaf_parent_exists
  exists_outDeg_ge_n_sub_one exists_inDeg_ge_n_sub_one no_adjacent_leaves unique_neighbor
  adj_or_rev_tourn not_adj_rev_tourn ne_of_adj_tourn two_mul_sum_inDeg_finset two_mul_sum_outDeg_finset
  embeds_of_master_hall_criterion leaf_partition_sum from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Ten
private theorem minorityTen (x y u v d : ℕ) (hk : 10 = x+y) (hne : x ≠ y) (hd : 0 < d) (ha : d < 4)
    (hminor : x ≤ y ∨ y = 0) (hu : u < x) (hv : v ≤ y)
    (hp : u ≤ 2*(4-d-1)+1) (hm : v ≤ 2*(4-d-1)+1) : u+v < x+y-d := by omega

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]

variable {D G} {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

include hn hW hD hV hG hc in
theorem embeds_ten_unbalanced (hk : (leaves D).card = 10)
    (hun : (∑ p ∈ core D, pos D p) ≠ ∑ p ∈ core D, neg D p) (hs : semi G (n-1-4))
    (hunit : ∀ p ∈ core D, pos D p + neg D p ≤ 1) : Embeds D G := by
  classical
  let C := core D
  let P := pos D
  let Q := neg D
  let X := ∑ p ∈ C, P p
  let Y := ∑ p ∈ C, Q p
  change X ≠ Y at hun
  have partition := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ C, (P p + Q p) at partition
  rw [sum_add_distrib] at partition
  change (leaves D).card = X + Y at partition
  have hcount (A : Finset W) (f : W → ℕ) (hf : ∀ p ∈ A, f p ≤ 1) :
      ∑ p ∈ A, f p ≤ A.card := by
    calc
      _ ≤ ∑ _p ∈ A, 1 := sum_le_sum hf
      _ = _ := by simp
  have hpin (f : W → ℕ) (r : W) (hr : r ∈ C) (hp : 0 < f r)
      (A : Finset W) (hA : A ⊆ C) (hnr : r ∉ A) : (∑ p ∈ A, f p) < ∑ p ∈ C, f p := by
    have sub : A ⊆ C.erase r := fun p h => mem_erase.mpr ⟨fun eq => hnr (eq ▸ h), hA h⟩
    have le := sum_le_sum_of_subset (f := f) sub
    have eq := add_sum_erase C f hr
    omega
  by_cases ho : 0 < X ∧ (X ≤ Y ∨ Y = 0)
  · obtain ⟨r,hr,hrp⟩ := supported (f := P) (C := C) ho.1
    refine embeds_of_master_hall_criterion hn (by decide : 1 ≤ 4) D hW hD G hV hG hs
      (show 4 ≤ (leaves D).card by omega) hc r (mem_filter.mp hr).2 true ?_
    dsimp only
    intro d hd _ A B hA hB _ hnot _ _ _ capA capB
    change (∑ p ∈ A, P p) + (∑ p ∈ B, Q p) < (leaves D).card-d
    have pa := hpin P r hr hrp A hA (hnot rfl)
    have qb := sum_le_sum_of_subset (f := Q) hB
    change (∑ p ∈ B, Q p) ≤ Y at qb
    change (∑ p ∈ A, P p) < X at pa
    have ap := hcount A P fun p hp => by have := hunit p (hA hp); change pos D p ≤ 1; omega
    have bq := hcount B Q fun p hp => by have := hunit p (hB hp); change neg D p ≤ 1; omega
    by_cases dz : d = 0
    · omega
    rw [partition]
    exact minorityTen X Y _ _ d (by omega) (by omega) (by omega) hd ho.2 pa qb
      (ap.trans (parent_bound _ _ _ capA)) (bq.trans (parent_bound _ _ _ capB))
  · have hy : 0 < Y := by omega
    obtain ⟨r,hr,hrq⟩ := supported (f := Q) (C := C) hy
    refine embeds_of_master_hall_criterion hn (by decide : 1 ≤ 4) D hW hD G hV hG hs
      (show 4 ≤ (leaves D).card by omega) hc r (mem_filter.mp hr).2 false ?_
    dsimp only
    intro d hd _ A B hA hB _ _ hnot _ _ capA capB
    change (∑ p ∈ A, P p) + (∑ p ∈ B, Q p) < (leaves D).card-d
    have qb := hpin Q r hr hrq B hB (hnot rfl)
    have pa := sum_le_sum_of_subset (f := P) hA
    change (∑ p ∈ A, P p) ≤ X at pa
    change (∑ p ∈ B, Q p) < Y at qb
    have ap := hcount A P fun p hp => by have := hunit p (hA hp); change pos D p ≤ 1; omega
    have bq := hcount B Q fun p hp => by have := hunit p (hB hp); change neg D p ≤ 1; omega
    by_cases dz : d = 0
    · omega
    have h := minorityTen Y X _ _ d (by omega) (by omega) (by omega) hd (by omega) qb pa
      (bq.trans (parent_bound _ _ _ capB)) (ap.trans (parent_bound _ _ _ capA))
    omega


private theorem dropOne {α : Type} [DecidableEq α] (f : α → ℕ) {C A : Finset α}
    (sub : A ⊆ C) {r : α} (hr : r ∈ C) (pos : 0 < f r) (away : r ∉ A) :
    (∑ p ∈ A, f p) < ∑ p ∈ C, f p := by
  have small : A ⊆ C.erase r := fun p hp => mem_erase.mpr ⟨fun eq => away (eq ▸ hp),sub hp⟩
  have le := sum_le_sum_of_subset (f := f) small
  have eq := add_sum_erase C f hr
  omega

set_option maxHeartbeats 2400000 in
include hn hW hD hV hG hc in
theorem embeds_ten_balanced (hk10 : (leaves D).card = 10)
    (hs : semi G (n-5)) (hunit : ∀ v ∈ core D, pos D v + neg D v ≤ 1)
    (hp5 : (∑ v ∈ core D, pos D v) = 5) (hm5 : (∑ v ∈ core D, neg D v) = 5) : Embeds D G := by
  classical
  let a : ℕ := 4
  let signOut := true
  have hSemi : semi G (n-1-a) := by simpa [a,Nat.sub_sub] using hs
  have hcore2 := hc
  obtain ⟨r0,hr0C,hr0pos⟩ := supported (f := pos D) (C := core D) (by omega)
  have hr0_core := (Finset.mem_filter.mp hr0C).2
  obtain ⟨i,hi,hip⟩ := supported (f := neg D) (C := core D) (by omega)
  have hsum := add_sum_erase (core D) (neg D) hi
  have one := hunit i hi
  obtain ⟨j,hj,hjp⟩ := supported (f := neg D) (C := (core D).erase i) (by omega)
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have hjC := (mem_erase.mp hj).2
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := by
    intro w; simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := by
    intro w; simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  have hk10' : k = 10 := hk10
  have hk_ge_a : a ≤ k := by dsimp [a]; omega
  have hr0_deg : T.degree r0 ≠ 1 := by rw [hdeg_eq]; exact hr0_core
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), hTc,
     fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  -- Choose anchor vertex v0 in V with degree >= n - 1 in direction signOut
  have hex_v0 : ∃ v0 : V,
      (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj v0)).card) ∧
      (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v0)).card) := by
    by_cases hso : signOut = true
    · obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun _ => hv0, fun hf => by rw [hso] at hf; cases hf⟩
    · obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun ht => absurd ht hso, fun _ => hv0⟩
  obtain ⟨v0, hv0_out, hv0_in⟩ := hex_v0
  let r0_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨r0, hr0_deg⟩
  let ic : ({w : W | T.degree w ≠ 1} : Set W) := ⟨i,(hC_iff i).mp hi⟩
  let jc : ({w : W | T.degree w ≠ 1} : Set W) := ⟨j,(hC_iff j).mp hjC⟩
  have ine : ic ≠ jc := fun eq => hij (congrArg Subtype.val eq)
  let link := fun x y => (x = ic ∧ y = jc) ∨ (x = jc ∧ y = ic)
  obtain ⟨f,hf_inj,hf_r0,hf_avoid⟩ := rootedAvoidPair m (by omega) Dc hcard_core hDc
    r0_sub G hG.1 (n-1-a) (by dsimp [a]; omega) hSemi v0 link
    (by intro x h; rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩; exact ine (h1.symm.trans h2); exact ine (h2.symm.trans h1))
    (by intro x y; dsimp [link]; tauto)
    (by intro x y z h1 h2; rcases h1 with ⟨h1,h1'⟩ | ⟨h1,h1'⟩ <;> rcases h2 with ⟨h2,h2'⟩ | ⟨h2,h2'⟩ <;> grind)
    (blockOf G) block_small (block_flip hG)
  let fc : ({w : W | T.degree w ≠ 1} : Set W) → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  -- Leaf type and candidate choices in F
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  -- Helper: split neighbors of any fc p into F and used.erase (fc p)
  have hsplit_out : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on Lsub!
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    -- 1. Every leaf l ∈ S has choices(l).card ≥ k - a, so d < a!
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - a ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_a : d < a := by
      have := hchoices_lb l0
      omega
    -- 2. Define Aplus and Aminus in Cset
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Csub := ({w : W | T.degree w ≠ 1} : Set W)
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have hAm_sub : Aminus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    -- 4. Pinned r0 exclusion
    have hr0_not_Ap : signOut = true → r0 ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_out hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    -- 5. Key bound: for every p ∈ Aplus_sub, |N^-_G(fc p) ∩ used| ≤ a - d - 1,
    --    and for every q ∈ Aminus_sub, |N^+_G(fc q) ∩ used| ≤ a - d - 1!
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ a - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ a - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    -- A cap on each parent's internal degree bounds the size of each sign class.
    have cap (B : Finset Csub) (R : V → V → Prop) [DecidableRel R]
        (tally : ∀ H : Finset V, 2*(∑ x ∈ H, (H.filter (R x)).card) = H.card*(H.card-1))
        (bound : ∀ q ∈ B, (used.filter (R (fc q))).card ≤ a-d-1) :
        B.card ≤ 2*(a-d-1)+1 := by
      let H := B.image fc
      have hs : H ⊆ used := Finset.image_subset_image (Finset.subset_univ _)
      have hcard : H.card = B.card := Finset.card_image_of_injective _ hfc_inj
      have le : (∑ x ∈ H, (H.filter (R x)).card) ≤ ∑ _x ∈ H, (a-d-1) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (bound q hq)
      simp only [Finset.sum_const,smul_eq_mul] at le
      have count := tally H
      rw [hcard] at le count
      apply parent_bound B.card (a-d-1) 0
      have assoc : 2*B.card*(a-d-1) = 2*(B.card*(a-d-1)) := Nat.mul_assoc _ _ _
      omega
    have capP : Aplus.card ≤ 2*(a-d-1)+1 := by
      rw [Finset.card_map]; exact cap Aplus_sub (fun x y => G.Adj y x) (two_mul_sum_inDeg_finset hG) hin_used_le
    have capM : Aminus.card ≤ 2*(a-d-1)+1 := by
      rw [Finset.card_map]; exact cap Aminus_sub G.Adj (two_mul_sum_outDeg_finset hG) hout_used_le
    -- 9. Bound Splus.card and Sminus.card by leaf counts of Aplus and Aminus!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    change Splus.card ≤ ∑ p ∈ Aplus, pos D p at hSp_le
    change Sminus.card ≤ ∑ p ∈ Aminus, neg D p at hSm_le
    have pDrop := dropOne (pos D) hAp_sub hr0C hr0pos (hr0_not_Ap rfl)
    have mTot := Finset.sum_le_sum_of_subset (f := neg D) hAm_sub
    change (∑ p ∈ Cset, pos D p) = 5 at hp5
    change (∑ p ∈ Cset, neg D p) = 5 at hm5
    have sizeP : Splus.card ≤ Aplus.card := hSp_le.trans (by
      calc _ ≤ ∑ _p ∈ Aplus, 1 := sum_le_sum fun p hp => by have := hunit p (hAp_sub hp); omega
           _ = _ := by simp)
    have sizeM : Sminus.card ≤ Aminus.card := hSm_le.trans (by
      calc _ ≤ ∑ _p ∈ Aminus, 1 := sum_le_sum fun p hp => by have := hunit p (hAm_sub hp); omega
           _ = _ := by simp)
    dsimp only [a] at capP capM hd_lt_a
    have residual : d=1 ∧ Aminus.card=5 ∧ (∑ p ∈ Aminus, neg D p)=5 := by omega
    let H := Aminus_sub.image fc
    have cardH : H.card = 5 := by
      rw [show H.card = Aminus_sub.card from Finset.card_image_of_injective _ hfc_inj]
      simpa [Aminus] using residual.2.1
    have cover (p : Csub) (hp : 0 < neg D p.val) : p ∈ Aminus_sub := by
      by_contra hnmem
      have pn : p.val ∉ Aminus := by
        rintro hh; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hh
        exact hnmem ((Subtype.ext he : q = p) ▸ hq)
      have h := dropOne (neg D) hAm_sub ((hC_iff _).mpr p.property) hp pn
      omega
    have hModule : five G H := by
      apply hallEqualityFive used H U_S hG cardH
      · exact Finset.image_subset_image (Finset.subset_univ _)
      · omega
      · intro v hv
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
        have h := hout_used_le q hq
        simpa [a,residual.1] using h
      · intro v _
        have h := (hs v).2
        rw [hused_card]; omega
      · intro v hv
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
        have hOut := (Finset.mem_filter.mp hl).2
        have hIn := (Finset.mem_filter.mp hl).1
        rw [hUS_eq]
        have sub := Finset.subset_biUnion_of_mem choices hIn
        simpa [choices,hOut,F] using sub
    have hiH : fc ic ∈ H := Finset.mem_image_of_mem _ (cover ic hip)
    have hjH : fc jc ∈ H := Finset.mem_image_of_mem _ (cover jc hjp)
    have nonmem := hf_avoid ic jc (Or.inl ⟨rfl,rfl⟩)
    change fc ic ∉ blockOf G (fc jc) at nonmem
    rw [block_eq hG hModule hjH] at nonmem
    exact nonmem hiH
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  -- Glue core embedding fc and leaf matching gL!
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)



include hn hW hD hV hG hc in
theorem embeds_singletons_ten (hk : (leaves D).card = 10) (hs : semi G (n-5))
    (hunit : ∀ p ∈ core D, pos D p + neg D p ≤ 1) : Embeds D G := by
  classical
  by_cases eq : (∑ p ∈ core D, pos D p) = ∑ p ∈ core D, neg D p
  · have partition := leaf_partition_sum D hW hD hc
    change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at partition
    rw [sum_add_distrib] at partition
    exact embeds_ten_balanced hn hW hD hV hG hc hk hs hunit (by omega) (by omega)
  · exact embeds_ten_unbalanced hn hW hD hV hG hc hk eq (by simpa [Nat.sub_sub] using hs) hunit

end Sumner.Ten

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn W _ _ D _ hw ht L hc V _ _ G _ hv hg hyp
  obtain ⟨hk,hu,hs⟩ := hyp
  by_cases h : L.card = 10
  · exact Sumner.Ten.embeds_singletons_ten hn hw ht hv hg hc h hs hu
  · exact Sumner.HallExtension.embeds_singletons_eleven hn hw ht hv hg hc (show 11 ≤ L.card by omega)
      (by simpa only [Nat.sub_sub] using (show Sumner.HallExtension.semi G (n-5) from hs)) hu
