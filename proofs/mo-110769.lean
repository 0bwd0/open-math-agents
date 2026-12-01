import OMAStatements.S_mo_110769
import Mathlib

/-!
For a row, record each transition from the remaining bucket set S to S.erase a.
Adding these counts over rows gives a nonnegative integer flow. Its totals
over supersets are the live-set loads, so Boolean-lattice inversion recovers
the unique traffic array from a prescribed profile. Falmagne's random-choice
representation theorem (1978) and Fiorini's flow proof (2004) give the
corresponding probabilistic characterization. Here a deterministic unit-path
decomposition returns the requested number of individual permutation rows.
https://doi.org/10.1016/0022-2496(78)90048-2
https://doi.org/10.1016/j.jmp.2003.11.003

The exact-balance criterion is the optimal min-wise family size of Takei,
Itoh and Shinozaki (2000). The proof below scales the all-permutations flow.
Integrality follows by descending inversion, because every live-set size
divides the item count. https://doi.org/10.1587/e83-a_4_747

For n² rows, take every ordered unequal pair as the first two positions and
add one copy of (a,p(a)) for a fixed cyclic permutation p. For each pair D of
failed buckets, distribute the remaining third-position votes to distinct
survivors outside the recipients of extra second-position votes. This leaves
each live bucket with n+|D| or n+|D|+1 votes. The existing discrepancy proof
by @strickvl in project PR #131954 supplies the complementary obstruction at
three failures for 32 buckets. Its proof is available on the contributor's fork.
https://github.com/lefttosolve2/open-math-agents/pull/131954
-/

namespace OMA.S_mo_110769
open Finset

private theorem outgoing_add {n : ℕ} (f g : Traffic n) (s) :
    outgoing (f+g) s = outgoing f s + outgoing g s := by simp [outgoing,sum_add_distrib]

private theorem incoming_add {n : ℕ} (f g : Traffic n) (s) :
    incoming (f+g) s = incoming f s + incoming g s := by
  simp [incoming,←sum_add_distrib,apply_ite₂ (·+·)]

private theorem outgoing_neg {n : ℕ} (f : Traffic n) (s) : outgoing (-f) s = -(outgoing f s) := by
  simp [outgoing]

private theorem incoming_neg {n : ℕ} (f : Traffic n) (s) : incoming (-f) s = -(incoming f s) := by
  simp [incoming,←sum_neg_distrib,apply_ite Neg.neg]

private theorem load_add {n : ℕ} (f g : Traffic n) (s a) : load (f+g) s a = load f s a + load g s a := by
  simp [load,←sum_add_distrib,apply_ite₂ (·+·)]

private theorem unit_out {n : ℕ} (v s : Finset (Bucket n)) (a : Bucket n) :
    outgoing (unitEdge v a) s = if v=s then 1 else 0 := by
  by_cases h : v=s <;> simp [outgoing,unitEdge,h]

private theorem unit_in {n : ℕ} (v s : Finset (Bucket n)) (a : Bucket n) (ha : a ∈ v) :
    incoming (unitEdge v a) s = if v.erase a=s then 1 else 0 := by
  have term (b : Bucket n) : (if b ∈ s then 0 else unitEdge v a (insert b s) b) =
      (if b=a then (if v.erase a=s then (1:ℤ) else 0) else 0) := by
    by_cases he : b=a
    · subst b
      by_cases hv : v.erase a = s
      · subst s
        simp [unitEdge,ha,insert_erase ha]
      · by_cases hs : a∈s
        · simp [hs,hv]
        · have h' : v ≠ insert a s := by rintro rfl; exact hv (erase_insert hs)
          simp [hs,hv,unitEdge,h']
    · simp [unitEdge,he,Ne.symm he]
  unfold incoming
  simp_rw [term]
  simp

private theorem unit_load {n : ℕ} (v s : Finset (Bucket n)) (a b : Bucket n) :
    load (unitEdge v a) s b = if s⊆v ∧ a=b then 1 else 0 := by
  unfold load
  have term (t : Finset (Bucket n)) : (if s⊆t then unitEdge v a t b else 0) =
      if t=v then (if s⊆v ∧ a=b then 1 else 0) else 0 := by
    by_cases he : t=v
    · subst t; by_cases h : s⊆v <;> simp [h,unitEdge]
    · simp [unitEdge,he,Ne.symm he]
  simp_rw [term]
  simp

private theorem row_div {n : ℕ} (w : Row n) (hw : w.Nodup) (s) :
    outgoing (rowEdges w) s - incoming (rowEdges w) s =
      (if w.toFinset=s then 1 else 0) - (if s=∅ then 1 else 0) := by
  induction w with
  | nil => simp [rowEdges,outgoing,incoming,eq_comm]
  | cons a w ih =>
    rw [List.nodup_cons] at hw
    have ha : a ∉ w.toFinset := by simpa using hw.1
    have hi := ih hw.2
    rw [rowEdges,outgoing_add,incoming_add,unit_out,unit_in _ _ _ (mem_insert_self ..),erase_insert ha]
    simp only [List.toFinset_cons]
    omega

private theorem row_pos {n : ℕ} (w : Row n) (s a) : 0 ≤ rowEdges w s a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change 0 ≤ unitEdge (insert b w.toFinset) b s a + rowEdges w s a
    exact add_nonneg (by unfold unitEdge; split <;> norm_num) ih

private theorem row_valid {n : ℕ} (w : Row n) (s a) (ha : a ∉ s) : rowEdges w s a = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : ¬ (insert b w.toFinset = s ∧ b = a) := by rintro ⟨rfl,rfl⟩; simp at ha
    simp [rowEdges,unitEdge,h,ih]

private theorem row_supported {n : ℕ} (w : Row n) (s a) (hs : ¬ s ⊆ w.toFinset) :
    rowEdges w s a = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hne : insert b w.toFinset ≠ s := by intro he; exact hs (by simp [he])
    have hsub : ¬ s ⊆ w.toFinset := fun h => hs (h.trans (by simp))
    simp [rowEdges,unitEdge,hne,ih hsub]

private theorem load_unsupported {n : ℕ} (w : Row n) (s a) (hs : ¬ s ⊆ w.toFinset) :
    load (rowEdges w) s a = 0 := by
  apply sum_eq_zero
  intro t _
  by_cases ht : s⊆t
  · simp [ht,row_supported w t a (fun h => hs (ht.trans h))]
  · simp [ht]

private theorem row_load {n : ℕ} (w : Row n) (hw : w.Nodup) (s : Finset (Bucket n)) (a : Bucket n)
    (ha : a∈s) (hs : s ⊆ w.toFinset) :
    load (rowEdges w) s a = if First s w = some a then 1 else 0 := by
  induction w with
  | nil => simpa using hs ha
  | cons b w ih =>
    have hbw := List.nodup_cons.mp hw
    have hs' : s ⊆ insert b w.toFinset := by simpa using hs
    rw [rowEdges,load_add,unit_load]
    by_cases hb : b∈s
    · have hno : ¬s⊆w.toFinset := fun h => hbw.1 (by simpa using h hb)
      simp [hs',load_unsupported w s a hno,First,hb]
    · have hsub : s⊆w.toFinset := by
        intro x hx
        exact (mem_insert.mp (hs' hx)).resolve_left (fun he => hb (he ▸ hx))
      have hne : b ≠ a := fun he => hb (he ▸ ha)
      rw [show First s (b::w) = First s w by simp [First,hb], if_neg (by simp [hne]), zero_add]
      exact ih hbw.2 hsub

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

private def allEdges {n : ℕ} : List (Row n) → Traffic n
  | [] => 0
  | w::ws => rowEdges w + allEdges ws

private theorem list_flow {n : ℕ} (ws : List (Row n)) (h : ∀ w∈ws, w.Nodup ∧ w.toFinset=univ) :
    Flow ws.length (allEdges ws) := by
  induction ws with
  | nil => simp [allEdges,Flow,outgoing,incoming]
  | cons w ws ih =>
    obtain ⟨hw,huniv⟩ := h w (by simp)
    obtain ⟨hp,hvalid,hdiv⟩ := ih (fun z hz => h z (by simp [hz]))
    refine ⟨fun s a => add_nonneg (row_pos w s a) (hp s a), ?_, ?_⟩
    · intro s a ha
      simp [allEdges,row_valid w s a ha,hvalid s a ha]
    · intro s
      rw [allEdges,outgoing_add,incoming_add]
      have h₁ := hdiv s
      have h₂ := row_div w hw s
      rw [huniv] at h₂
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      simp only [show ((univ : Finset (Bucket n)) = s) ↔ s=univ from eq_comm] at h₂
      split_ifs at h₁ h₂ ⊢ <;> push_cast at * <;> omega

private theorem list_load {n : ℕ} (ws : List (Row n)) (h : ∀ w∈ws, w.Nodup ∧ w.toFinset=univ)
    (s : Finset (Bucket n)) (a : Bucket n) (ha : a∈s) : load (allEdges ws) s a = votes ws s a := by
  induction ws with
  | nil => simp [allEdges,load,votes]
  | cons w ws ih =>
    obtain ⟨hw,hu⟩ := h w (by simp)
    rw [allEdges,load_add,row_load w hw s a ha (by simp [hu]),ih (fun z hz => h z (by simp [hz]))]
    by_cases he : First s w = some a <;> simp [votes,he,add_comm]

private theorem incoming_nonneg {n : ℕ} {f : Traffic n} (hf : ∀ s a, 0 ≤ f s a) (s) :
    0 ≤ incoming f s := sum_nonneg (fun a _ => by split <;> simp [hf])

private theorem follow_spec {n m : ℕ} {f : Traffic n} (hf : Flow m f) (v : Finset (Bucket n))
    (hp : 0 < outgoing f v) :
    (follow f v v.card).Nodup ∧ (follow f v v.card).toFinset=v ∧ ∀ s a, rowEdges (follow f v v.card) s a ≤ f s a := by
  induction v using Finset.strongInduction with
  | H v ih =>
    obtain ⟨b,_,hb⟩ := (sum_pos_iff_of_nonneg (fun a _ => hf.1 v a)).mp hp
    have hsome : ∃ a, (List.finRange n).find? (fun z => decide (0 < f v z)) = some a := by
      cases he : (List.finRange n).find? (fun z => decide (0 < f v z)) with
      | none => have hx := List.find?_eq_none.mp he b (by simp); simp [hb] at hx
      | some a => exact ⟨a,rfl⟩
    obtain ⟨a,hfind⟩ := hsome
    have ha : 0<f v a := by simpa using List.find?_some hfind
    have hav : a∈v := by by_contra h; rw [hf.2.1 v a h] at ha; omega
    let t := v.erase a
    have hat : a ∉ t := by simp [t]
    have ht : insert a t = v := insert_erase hav
    have small : t ⊂ v := erase_ssubset hav
    let w := follow f t t.card
    have tail : w.Nodup ∧ w.toFinset=t ∧ ∀ s b, rowEdges w s b ≤ f s b := by
      by_cases he : t = ∅
      · simpa [w,he,follow,rowEdges] using hf.1
      · have hin : f v a ≤ incoming f t := by
          have hs := single_le_sum (s := (univ : Finset (Bucket n)))
            (f := fun b => if b∈t then 0 else f (insert b t) b)
            (fun b _ => by split <;> simp [hf.1]) (mem_univ a)
          simpa [incoming,hat,ht] using hs
        have hd := hf.2.2 t
        have : 0 < outgoing f t := by rw [if_neg he] at hd; split at hd <;> omega
        exact ih t small this
    obtain ⟨hw,hwt,hle⟩ := tail
    have hsub : ¬v⊆w.toFinset := by rw [hwt]; exact not_subset.mpr ⟨a,hav,hat⟩
    have hc : v.card=t.card+1 := by rw [←ht,card_insert_of_notMem hat]
    rw [hc,follow,hfind]
    change (a::w).Nodup ∧ (a::w).toFinset=v ∧ ∀ s b, rowEdges (a::w) s b≤f s b
    refine ⟨List.nodup_cons.mpr ⟨by simpa [←List.mem_toFinset,hwt] using hat,hw⟩,by simp [hwt,ht],?_⟩
    intro s b
    by_cases hit : v=s ∧ a=b
    · obtain ⟨rfl,rfl⟩ := hit
      simp [rowEdges,unitEdge,hwt,ht,row_supported w v a hsub]
      omega
    · simpa [rowEdges,unitEdge,hwt,ht,hit] using hle s b

private theorem zero_traffic {n : ℕ} {f : Traffic n} (hf : Flow 0 f) : f = 0 := by
  funext s a
  generalize he : n-s.card = k
  induction k using Nat.strong_induction_on generalizing s a with
  | h k ih =>
    have hin : incoming f s=0 := by
      apply sum_eq_zero
      intro b _
      by_cases hb : b∈s
      · simp [hb]
      · have hcard : (insert b s).card = s.card+1 := card_insert_of_notMem hb
        have hub : (insert b s).card ≤ n := by simpa using (card_le_univ (insert b s))
        simp [hb,ih (n-(insert b s).card) (by omega) (insert b s) b rfl]
    have hdiv := hf.2.2 s
    simp [hin] at hdiv
    have hle := single_le_sum (s := (univ : Finset (Bucket n))) (fun b _ => hf.1 s b) (mem_univ a)
    change f s a ≤ outgoing f s at hle
    have hp := hf.1 s a
    change f s a = 0
    omega

private theorem realize_spec {n m : ℕ} (hn : 0<n) (f : Traffic n) (hf : Flow m f) :
    Table m (realize m f) ∧ allEdges (realize m f)=f := by
  induction m generalizing f with
  | zero => exact ⟨by simp [realize,Table],(zero_traffic hf).symm⟩
  | succ m ih =>
    have hne : (univ : Finset (Bucket n)) ≠ ∅ := by
      intro h; have := congrArg Finset.card h; simpa using this.trans_lt (by omega : 0<n)
    have hd := hf.2.2 univ
    have hin := incoming_nonneg hf.1 univ
    have ho : 0 < outgoing f univ := by simp [hne] at hd; omega
    let w := follow f univ n
    have hrow := follow_spec hf univ ho
    simp only [card_univ,Fintype.card_fin] at hrow
    obtain ⟨hw,hu,hle⟩ := hrow
    let g := f + (-rowEdges w)
    have hg : Flow m g := by
      refine ⟨fun s a => by change 0 ≤ f s a + -(rowEdges w s a); have hx : rowEdges w s a ≤ f s a := hle s a; omega, ?_, ?_⟩
      · intro s a ha
        simp [g,hf.2.1 s a ha,row_valid w s a ha]
      · intro s
        rw [show g = _ from rfl,outgoing_add,incoming_add,outgoing_neg,incoming_neg]
        have h₁ := hf.2.2 s
        have h₂ := row_div w hw s
        rw [hu] at h₂
        simp only [show ((univ : Finset (Bucket n)) = s) ↔ s=univ from eq_comm] at h₂
        split_ifs at h₁ h₂ ⊢ <;> push_cast at * <;> omega
    obtain ⟨⟨hnum,hws⟩,hflow⟩ := ih g hg
    change Table (m+1) (w :: realize m g) ∧ allEdges (w :: realize m g) = f
    refine ⟨⟨by simp [hnum],?_⟩,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hw,hu⟩
      · exact hws z hz
    · rw [allEdges,hflow]; dsimp [g]; abel

private theorem decompose {n m : ℕ} (hn : 0<n) (f : Traffic n) (hf : Flow m f) :
    ∃ ws : List (Row n), Table m ws ∧ allEdges ws = f := ⟨_,realize_spec hn f hf⟩

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

private def reference {n : ℕ} (s : Finset (Bucket n)) (a : Bucket n) : ℤ :=
  if a ∈ s then (s.card-1).factorial * (n-s.card).factorial else 0

private theorem reference_flow {n : ℕ} (hn : 0<n) : Flow n.factorial (@reference n) := by
  refine ⟨fun s a => by unfold reference; split <;> positivity, fun s a ha => by simp [reference,ha],?_⟩
  intro s
  have hb : s.card ≤ n := by simpa using card_le_univ s
  have hout : outgoing reference s = (s.card : ℤ)*(s.card-1).factorial*(n-s.card).factorial := by
    simp [outgoing,reference,mul_assoc]
  have hin : incoming reference s = ((n-s.card : ℕ):ℤ)*s.card.factorial*(n-s.card-1).factorial := by
    unfold incoming
    have term (a : Bucket n) : (if a∈s then 0 else reference (insert a s) a) =
        if a∉s then (s.card.factorial:ℤ)*(n-s.card-1).factorial else 0 := by
      by_cases h : a∈s <;> simp [h,reference,card_insert_of_notMem, Nat.sub_sub]
    simp_rw [term]
    rw [← sum_filter]
    simp [filter_not,card_sdiff_of_subset (subset_univ s),mul_assoc]
  rw [hout,hin]
  have hbottom : s=∅ ↔ s.card=0 := Finset.card_eq_zero.symm
  have htop : s=univ ↔ s.card=n := by simpa using (Finset.card_eq_iff_eq_univ (s := s)).symm
  simp only [htop,hbottom]
  by_cases he : s.card=0
  · simp [he,Ne.symm hn.ne']
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [Nat.factorial_succ]
  · have hsf : s.card * (s.card-1).factorial = s.card.factorial := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he
      simp [hk,Nat.factorial_succ]
    have hsf' : (s.card:ℤ)*(s.card-1).factorial=(s.card.factorial:ℤ) := by exact_mod_cast hsf
    rw [hsf']
    by_cases ht : s.card = n
    · simp [ht,hn.ne']
    · have hd : n-s.card ≠ 0 := by omega
      have hf : (n-s.card) * (n-s.card-1).factorial = (n-s.card).factorial := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
        rw [hk,Nat.factorial_succ, Nat.succ_sub_one]
      simp only [if_neg ht,if_neg he,Nat.cast_zero,sub_zero]
      rw [sub_eq_zero]
      have hcast : ((n-s.card : ℕ):ℤ)*(n-s.card-1).factorial = (n-s.card).factorial := by exact_mod_cast hf
      rw [←hcast]
      ring

private theorem reference_equal {n : ℕ} (s : Finset (Bucket n)) {a b : Bucket n} (ha : a∈s) (hb : b∈s) :
    load reference s a = load reference s b := by
  apply sum_congr rfl
  intro t _
  by_cases ht : s⊆t
  · simp [ht,reference,ht ha,ht hb]
  · simp [ht]

private theorem first_some {n : ℕ} (w : Row n) (hu : w.toFinset=univ) (s : Finset (Bucket n))
    (hs : s.Nonempty) : ∃ a∈s, First s w = some a := by
  cases he : First s w with
  | none =>
    have hnone := List.find?_eq_none.mp he
    obtain ⟨b,hb⟩ := hs
    have hw : b ∈ w := by rw [←List.mem_toFinset,hu]; simp
    simpa [hb] using hnone b hw
  | some a => exact ⟨a, by simpa using List.find?_some he, rfl⟩

private theorem vote_total {n : ℕ} (ws : List (Row n)) (h : ∀ w∈ws, w.toFinset=univ)
    (s : Finset (Bucket n)) (hs : s.Nonempty) : ∑ a∈s, votes ws s a = ws.length := by
  induction ws with
  | nil => simp [votes]
  | cons w ws ih =>
    obtain ⟨a,ha,hfirst⟩ := first_some w (h w (by simp)) s hs
    have step (b : Bucket n) : votes (w::ws) s b = (if b=a then 1 else 0) + votes ws s b := by
      by_cases hb : b=a
      · simp [votes,hfirst,hb,add_comm]
      · simp [votes,hfirst,hb,Ne.symm hb]
    simp_rw [step]
    rw [sum_add_distrib,ih (fun z hz => h z (by simp [hz]))]
    simp [ha,add_comm]

private theorem reference_total {n : ℕ} (hn : 0<n) (s : Finset (Bucket n)) (a : Bucket n) (ha : a∈s) :
    (s.card : ℤ)*load reference s a = n.factorial := by
  obtain ⟨ws,⟨hnum,hws⟩,hflow⟩ := decompose hn _ (reference_flow hn)
  have hvote (b) (hb : b∈s) : votes ws s b = load reference s a := by
    rw [←list_load ws hws s b hb,hflow,reference_equal s hb ha]
  have ht := vote_total ws (fun w hw => (hws w hw).2) s ⟨a,ha⟩
  rw [sum_congr rfl hvote] at ht
  simpa [hnum] using ht

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

/-- Conservation on the Boolean lattice determines exactly which prescribed loads
can simultaneously arise over every nonempty live set. -/
theorem table_iff_flow {n m : ℕ} (hn : 0<n) (z : Traffic n) :
    (∃ ws : List (Row n), Table m ws ∧ ∀ s a, a∈s → votes ws s a = z s a) ↔
    ∃ f, Flow m f ∧ ∀ s a, a∈s → load f s a = z s a := by
  constructor
  · rintro ⟨ws,⟨hnum,hrows⟩,hv⟩
    exact ⟨allEdges ws,hnum ▸ list_flow ws hrows,fun s a ha => (list_load ws hrows s a ha).trans (hv s a ha)⟩
  · rintro ⟨f,hf,hload⟩
    obtain ⟨ws,ht,hflow⟩ := decompose hn f hf
    refine ⟨ws,ht,?_⟩
    intro s a ha
    rw [←list_load ws ht.2 s a ha,hflow,hload s a ha]

private theorem scale_traffic {n : ℕ} (f g : Traffic n) (A B : ℤ) (h : ∀ s a, A*f s a=B*g s a) (s) :
    A*outgoing f s = B*outgoing g s ∧ A*incoming f s=B*incoming g s ∧
    ∀ a, A*load f s a = B*load g s a := by
  refine ⟨?_,?_,?_⟩
  · simp [outgoing,mul_sum,h]
  · unfold incoming
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases he : a∈s <;> simp [he,h]
  · intro a
    unfold load
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases ht : s⊆t <;> simp [ht,h]

private theorem scaled_integral {n m : ℕ} (hn : 0<n) (hm : ∀ k, 1≤k → k≤n → k ∣ m)
    (s : Finset (Bucket n)) (a : Bucket n) : (n.factorial:ℤ) ∣ m*reference s a := by
  generalize he : n - s.card = j
  induction j using Nat.strong_induction_on generalizing s a with
  | h j ih =>
    by_cases ha : a∈s
    · have hsb : s.card≤n := by simpa using card_le_univ s
      obtain ⟨c,hc⟩ := hm s.card (card_pos.mpr ⟨a,ha⟩) hsb
      have ht := reference_total hn s a ha
      have hwhole : (n.factorial:ℤ) ∣ m*load reference s a := by
        refine ⟨c,?_⟩
        rw [hc,Nat.cast_mul,←ht]
        ring
      unfold load at hwhole
      rw [← sum_erase_add _ _ (mem_univ s),if_pos (by rfl : s⊆s),mul_add] at hwhole
      apply (dvd_add_right ?_).mp hwhole
      rw [mul_sum]
      apply dvd_sum
      intro t ht
      by_cases hst : s⊆t
      · rw [if_pos hst]
        have hne := (mem_erase.mp ht).1
        have hlt := card_lt_card (ssubset_of_subset_of_ne hst (Ne.symm hne))
        have hu : t.card≤n := by simpa using card_le_univ t
        exact ih (n-t.card) (by omega) t a rfl
      · simp [hst]
    · simp [reference,ha]

private theorem exact_construct {n m : ℕ} (hn : 0<n) (hm : ∀ k, 1≤k → k≤n → k ∣ m) :
    ∃ ws : List (Row n), Table m ws ∧ ∀ s a b, a∈s → b∈s → votes ws s a = votes ws s b := by
  let f : Traffic n := fun s a => (m*reference s a)/(n.factorial:ℤ)
  have hpos : (0:ℤ)<n.factorial := by positivity
  have hscaled (s a) : (n.factorial:ℤ)*f s a = m*reference s a := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (scaled_integral hn hm s a)
  have href := reference_flow hn
  have hf : Flow m f := by
    refine ⟨fun s a => Int.ediv_nonneg (mul_nonneg (by positivity) (href.1 s a)) hpos.le,?_,?_⟩
    · intro s a ha
      simp [f,reference,ha]
    · intro s
      obtain ⟨hh₁,hh₂,_⟩ := scale_traffic f reference _ _ hscaled s
      have hd := href.2.2 s
      apply (mul_right_inj' hpos.ne').mp
      rw [mul_sub,hh₁,hh₂,←mul_sub,hd]
      split_ifs <;> push_cast <;> ring
  obtain ⟨ws,ht,hflow⟩ := decompose hn f hf
  refine ⟨ws,ht,?_⟩
  intro s a b ha hb
  rw [←list_load ws ht.2 s a ha,←list_load ws ht.2 s b hb,hflow]
  apply (mul_right_inj' hpos.ne').mp
  have hl := (scale_traffic f reference _ _ hscaled s).2.2
  rw [hl a,hl b,reference_equal s ha hb]

/-- Exact balance is possible at precisely the multiples of lcm(1,...,n). -/
theorem exact_balance_iff {n m : ℕ} (hn : 0<n) :
    (∃ ws : List (Row n), Table m ws ∧ ∀ s a b, a∈s → b∈s → votes ws s a = votes ws s b) ↔
      (range n).lcm (fun j => j+1) ∣ m := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · rintro ⟨ws,ht,hv⟩ j hj
    obtain ⟨s,_,hcard⟩ := exists_subset_card_eq (s := (univ : Finset (Bucket n)))
      (n := j+1) (by simpa using mem_range.mp hj)
    have hs : s.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := hs
    have he := vote_total ws (fun w hw => (ht.2 w hw).2) s ⟨a,ha⟩
    rw [sum_congr rfl (fun b hb => hv s b a hb ha)] at he
    simp [hcard,ht.1,votes] at he
    exact ⟨_,by exact_mod_cast he.symm⟩
  · intro h
    apply exact_construct hn
    intro k hk hkn
    have hd := h (k-1) (mem_range.mpr (by omega))
    rwa [show k-1+1=k by omega] at hd

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

private theorem load_split {n : ℕ} (f : Traffic n) (s : Finset (Bucket n)) (a : Bucket n) :
    load f s a = f s a + ∑ t : {t : Finset (Bucket n) // s ⊂ t}, f t.val a := by
  classical
  unfold load
  rw [←sum_filter]
  have hs : (univ.filter (s ⊆ ·)) = insert s (univ.filter (s ⊂ ·)) := by
    ext t
    by_cases he : s=t
    · simp [he]
    · simp [he,Ne.symm he,ssubset_iff_subset_ne]
  rw [hs,sum_insert (by simp),Finset.sum_subtype]
  simp

private theorem load_recover {n : ℕ} (z : Traffic n) (s : Finset (Bucket n)) (a : Bucket n) (ha : a∈s) :
    load (recover z) s a = z s a := by
  rw [load_split,recover,if_pos ha]
  abel

private theorem recover_unique {n : ℕ} {f z : Traffic n} (hsupp : ∀ s a, a∉s → f s a=0)
    (hz : ∀ s a, a∈s → load f s a = z s a) (s : Finset (Bucket n)) (a : Bucket n) :
    recover z s a = f s a := by
  generalize he : n-s.card=j
  induction j using Nat.strong_induction_on generalizing s with
  | h j ih =>
    rw [recover]
    split_ifs with ha
    · rw [←hz s a ha,load_split]
      have hb (t : {t : Finset (Bucket n) // s ⊂ t}) : recover z t.val a = f t.val a := by
        apply ih (n-t.val.card) _ t.val rfl
        have := card_lt_card t.property
        have hu : t.val.card≤n := by simpa using card_le_univ t.val
        omega
      simp_rw [hb]
      abel
    · exact (hsupp s a ha).symm

/-- An integer allocation profile is realizable exactly when its single recovered
traffic array is a nonnegative conserving flow. -/
theorem table_iff_recover {n m : ℕ} (hn : 0<n) (z : Traffic n) :
    (∃ ws : List (Row n), Table m ws ∧ ∀ s a, a∈s → votes ws s a = z s a) ↔ Flow m (recover z) := by
  rw [table_iff_flow hn]
  constructor
  · rintro ⟨f,hf,hz⟩
    have he : recover z = f := funext fun s => funext fun a => recover_unique hf.2.1 hz s a
    rwa [he]
  · exact fun hf => ⟨_,hf,load_recover z⟩

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

/-- The reconstructed rows realize every prescribed live-set load. -/
theorem realize_correct {n m : ℕ} (hn : 0<n) (z : Traffic n) (hz : Flow m (recover z)) :
    let ws := realize m (recover z)
    Table m ws ∧ ∀ s a, a∈s → votes ws s a=z s a := by
  have hr := realize_spec hn _ hz
  refine ⟨hr.1,?_⟩
  intro s a ha
  rw [←list_load _ hr.1.2 s a ha,hr.2,load_recover z s a ha]

theorem feasible_iff {n m g : ℕ} (hn : 0<n) : feasible n m g = true ↔
    ∃ ws : List (Row n), Table m ws ∧ gapAtMost (votes ws) g := by
  simp only [feasible,decide_eq_true_eq]
  constructor
  · rintro ⟨z,hf,hg⟩
    obtain ⟨ht,hv⟩ := realize_correct hn _ hf
    refine ⟨_,ht,?_⟩
    intro s a b ha hb
    rw [hv s a ha,hv s b hb]
    exact hg s a b ha hb
  · rintro ⟨ws,ht,hg⟩
    let z : Profile n m := fun s a => ⟨ws.countP fun w => decide (First s w = some a), by
      have := ws.countP_le_length (p := fun w => decide (First s w=some a))
      have := ht.1
      omega⟩
    have he : profileLoad z=votes ws := rfl
    refine ⟨z,?_⟩
    unfold acceptable
    rw [he]
    exact ⟨(table_iff_recover hn _).mp ⟨ws,ht,fun _ _ _ => rfl⟩,hg⟩

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

private theorem mem_slots (n : ℕ) (k : Slot n) : k ∈ slots n := by
  obtain ⟨s,a⟩ := k
  have h : ((List.finRange n).filter fun b => decide (b∈s)).toFinset=s := by ext b; simp
  exact List.mem_product.mpr ⟨List.mem_map.mpr ⟨_,List.mem_sublists.mpr (List.filter_sublist ..),h⟩,by simp⟩

private theorem assignments_complete {K : Type*} [DecidableEq K] (m : ℕ) (ks : List K) (f : K → Fin (m+1)) :
    ∃ z ∈ assignments m ks, ∀ k∈ks, z k=f k := by
  induction ks with
  | nil => exact ⟨fun _ => 0,by simp [assignments],by simp⟩
  | cons k ks ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨Function.update v k (f k), List.mem_flatMap.mpr ⟨f k,by simp,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,?_⟩
    intro j hj
    by_cases h : j=k
    · simp [h]
    · exact (Function.update_of_ne h ..).trans (he j ((List.mem_cons.mp hj).resolve_left h))

private theorem mem_profileList (n m : ℕ) (z : Profile n m) : z ∈ profileList n m := by
  obtain ⟨q,hq,he⟩ := assignments_complete m (slots n) (fun k => z k.1 k.2)
  exact List.mem_map.mpr ⟨q,hq,funext fun s => funext fun a => he (s,a) (mem_slots n _)⟩

/-- The search returns a permutation table if and only if the requested gap is achievable. -/
theorem build_correct {n m g : ℕ} (hn : 0<n) :
    ((build n m g).isSome ↔ ∃ ws : List (Row n), Table m ws ∧ gapAtMost (votes ws) g) ∧
    ∀ ws, build n m g=some ws → Table m ws ∧ gapAtMost (votes ws) g := by
  constructor
  · rw [←feasible_iff hn]
    simp only [build,Option.isSome_map,List.isSome_find?,List.any_eq_true,feasible,decide_eq_true_eq]
    exact ⟨fun ⟨z,_,hz⟩ => ⟨z,hz⟩, fun ⟨z,hz⟩ => ⟨z,mem_profileList n m z,hz⟩⟩
  · intro ws hw
    unfold build at hw
    cases hf : (profileList n m).find? (fun z => decide (acceptable g z)) with
    | none => simp [hf] at hw
    | some z =>
      simp [hf] at hw
      subst ws
      have hz : acceptable g z := by simpa using List.find?_some hf
      obtain ⟨ht,hv⟩ := realize_correct hn _ hz.1
      refine ⟨ht,?_⟩
      intro s a b ha hb
      rw [hv s a ha,hv s b hb]
      exact hz.2 s a b ha hb

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

private abbrev Key (n : ℕ) := Bucket n × Bucket n

private def nextBucket {n : ℕ} (p : Equiv.Perm (Bucket n)) (r : Key n) :=
  if r.2=r.1 then p r.1 else r.2

private def pending {n : ℕ} (p : Equiv.Perm (Bucket n)) (D : Finset (Bucket n)) : Finset (Key n) :=
  (D ×ˢ D).filter fun r => r.2≠r.1 ∨ p r.1 ∈ D

private def reserve {n : ℕ} (p : Equiv.Perm (Bucket n)) (D : Finset (Bucket n)) :=
  (D.filter fun a => p a ∉ D).image p

private def available {n : ℕ} (p : Equiv.Perm (Bucket n)) (D : Finset (Bucket n)) :=
  (D ∪ reserve p D)ᶜ

private theorem mem_pending {n : ℕ} (p : Equiv.Perm (Bucket n)) (D) (r : Key n) :
    r∈pending p D ↔ r.1∈D ∧ nextBucket p r∈D := by
  by_cases hd : r.2=r.1 <;> simp [pending,nextBucket,hd]

private theorem room_for_thirds {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (D : Finset (Bucket n))
    (hD : D.card=2) : (pending p D).card ≤ (available p D).card := by
  let xs := D.filter fun a => p a∉D
  have hcomp : ((D ×ˢ D).filter (fun r => ¬(r.2≠r.1 ∨ p r.1 ∈ D))) = xs.image (fun a => (a,a)) := by
    ext r
    obtain ⟨a,b⟩ := r
    by_cases h : b=a <;> simp [xs,h,eq_comm]
    grind
  have hcount := card_filter_add_card_filter_not (s := D×ˢ D) (p := fun r => r.2≠r.1 ∨ p r.1∈D)
  rw [hcomp,card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),card_product,hD] at hcount
  have hres : (reserve p D).card=xs.card := card_image_of_injective _ p.injective
  have hj : Disjoint D (reserve p D) := by
    apply disjoint_left.mpr
    intro b hb hbr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hbr
    exact (mem_filter.mp ha).2 hb
  rw [available,card_compl,card_union_of_disjoint hj,hD,hres]
  change (pending p D).card+xs.card=2*2 at hcount
  simp only [Fintype.card_fin]
  omega

private noncomputable def thirdAssignment {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n))
    (D : Finset (Bucket n)) (hD : D.card=2) : ↥(pending p D) ↪ ↥(available p D) :=
  Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr (by simpa using room_for_thirds hn p D hD))

private def firstPair {n : ℕ} (p : Equiv.Perm (Bucket n)) (r : Key n) : Finset (Bucket n) :=
  {r.1,nextBucket p r}

private theorem next_ne {n : ℕ} {p : Equiv.Perm (Bucket n)} (hp : ∀ a, p a≠a) (r : Key n) :
    nextBucket p r ≠ r.1 := by by_cases h : r.2=r.1 <;> simp [nextBucket,h,hp]

private theorem pair_card {n : ℕ} {p : Equiv.Perm (Bucket n)} (hp : ∀ a, p a≠a) (r : Key n) :
    (firstPair p r).card=2 := by simp [firstPair,Ne.symm (next_ne hp r)]

private theorem pending_pair {n : ℕ} (p : Equiv.Perm (Bucket n)) (r : Key n) : r∈pending p (firstPair p r) := by
  rw [mem_pending]
  simp [firstPair]

private noncomputable def thirdBucket {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n))
    (hp : ∀ a, p a≠a) (r : Key n) : Bucket n :=
  (thirdAssignment hn p (firstPair p r) (pair_card hp r) ⟨r,pending_pair p r⟩).val

private theorem pending_pair_eq {n : ℕ} (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    {D : Finset (Bucket n)} (hD : D.card≤2) {r : Key n} (hr : r∈pending p D) : firstPair p r=D := by
  obtain ⟨ha,hb⟩ := (mem_pending p D r).mp hr
  exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩) ((pair_card hp r) ▸ hD)

private theorem third_free {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    (r : Key n) : thirdBucket hn p hp r ∈ available p (firstPair p r) := Subtype.prop _

private theorem third_inj {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    {D : Finset (Bucket n)} (hD : D.card≤2) (r q : Key n) (hr : r∈pending p D) (hq : q∈pending p D)
    (he : thirdBucket hn p hp r = thirdBucket hn p hp q) : r=q := by
  have hrD := pending_pair_eq p hp hD hr
  have hqD := pending_pair_eq p hp hD hq
  have h2 : D.card=2 := hrD ▸ pair_card hp r
  have ht (z : Key n) (hz : z∈pending p D) (h : firstPair p z = D) :
      thirdBucket hn p hp z = (thirdAssignment hn p D h2 ⟨z,hz⟩).val := by cases h; rfl
  rw [ht r hr hrD,ht q hq hqD] at he
  exact congrArg Subtype.val ((thirdAssignment hn p D h2).injective (Subtype.ext he))

private noncomputable def twoRow {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a) (r : Key n) : Row n :=
  let c := thirdBucket hn p hp r
  r.1 :: nextBucket p r :: c :: ((insert c (firstPair p r))ᶜ.toList)

private theorem third_not_pair {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a) (r : Key n) :
    thirdBucket hn p hp r ∉ firstPair p r := by
  have h := third_free hn p hp r
  simp [available] at h
  exact h.1

private theorem row_perm {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a) (r : Key n) :
    (twoRow hn p hp r).Nodup ∧ (twoRow hn p hp r).toFinset=univ := by
  have h := third_not_pair hn p hp r
  simp only [firstPair,mem_insert,mem_singleton,not_or] at h
  constructor
  · simp [twoRow,firstPair,h.1,h.2,Ne.symm h.1,Ne.symm h.2,Ne.symm (next_ne hp r),Finset.nodup_toList]
  · ext b
    simp [twoRow,firstPair]
    tauto

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

private def extra {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    (D : Finset (Bucket n)) (a : Bucket n) (r : Key n) : Prop :=
  (r.1∈D ∧ r.2=r.1 ∧ p r.1=a) ∨ (r∈pending p D ∧ thirdBucket hn p hp r=a)

private theorem extra_unique {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    (D : Finset (Bucket n)) (hD : D.card≤2) (a : Bucket n) (ha : a∉D) (r q : Key n)
    (hr : extra hn p hp D a r) (hq : extra hn p hp D a q) : r=q := by
  have hdiff (r q : Key n) (hr : r.1∈D) (he : p r.1=a) (hq : q∈pending p D)
      (hh : thirdBucket hn p hp q=a) : False := by
    have hz := third_free hn p hp q
    rw [pending_pair_eq p hp hD hq,hh] at hz
    have hb : a∈reserve p D := mem_image.mpr ⟨r.1,mem_filter.mpr ⟨hr,he ▸ ha⟩,he⟩
    exact (mem_compl.mp hz) (mem_union_right _ hb)
  rcases hr with ⟨hr,hrd,hra⟩ | ⟨hr,hra⟩ <;> rcases hq with ⟨hq,hqd,hqa⟩ | ⟨hq,hqa⟩
  · have h := p.injective (hra.trans hqa.symm)
    exact Prod.ext h (hrd.trans (h.trans hqd.symm))
  · exact (hdiff r q hr hra hq hqa).elim
  · exact (hdiff q r hq hqa hr hra).elim
  · exact third_inj hn p hp hD r q hr hq (hra.trans hqa.symm)

private theorem first_outcome {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    (D : Finset (Bucket n)) (hD : D.card≤2) (a : Bucket n) (ha : a∉D) (r : Key n) :
    (First Dᶜ (twoRow hn p hp r) = some a) ↔
      r.1=a ∨ (r.1∈D ∧ r.2=a) ∨ extra hn p hp D a r := by
  by_cases h₁ : r.1∈D
  · have h₁' : r.1≠a := fun h => ha (h ▸ h₁)
    by_cases h₂ : nextBucket p r∈D
    · have hmem : r∈pending p D := (mem_pending ..).mpr ⟨h₁,h₂⟩
      have hf := third_free hn p hp r
      rw [pending_pair_eq p hp hD hmem] at hf
      have h₃ : thirdBucket hn p hp r∉D := fun h => mem_compl.mp hf (mem_union_left _ h)
      have h₂a : r.2≠a := by
        by_cases hd : r.2=r.1
        · exact fun he => h₁' (hd.symm.trans he)
        · intro he; apply ha; rw [nextBucket,if_neg hd,he] at h₂; exact h₂
      have he : ¬ (r.2=r.1 ∧ p r.1=a) := by
        rintro ⟨hd,he⟩
        exact ha (by simpa [nextBucket,hd,he] using h₂)
      simp [First,twoRow,h₁,h₂,h₃,h₁',h₂a,extra,he,hmem]
    · have hnmem : r∉pending p D := by simp [mem_pending,h₂]
      by_cases hd : r.2=r.1
      · simp [First,twoRow,h₁,h₁',hd,nextBucket,extra,hnmem] at *
        tauto
      · simp [First,twoRow,h₁,h₁',nextBucket,hd,extra,hnmem] at *
        tauto
  · have hnmem : r∉pending p D := by simp [mem_pending,h₁]
    simp [First,twoRow,h₁,extra,hnmem]

private noncomputable def twoTable {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a) :=
  (univ : Finset (Key n)).toList.map (twoRow hn p hp)

private theorem twoTable_valid {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a) :
    Table (n*n) (twoTable hn p hp) := by
  constructor
  · simp [twoTable,Key,Bucket]
  · intro w hw
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hw
    exact row_perm hn p hp r

private theorem votes_three {n : ℕ} (hn : 6≤n) (p : Equiv.Perm (Bucket n)) (hp : ∀ a, p a≠a)
    (D : Finset (Bucket n)) (hD : D.card≤2) (a : Bucket n) (ha : a∉D) :
    ∃ e : ℕ, e≤1 ∧ votes (twoTable hn p hp) Dᶜ a = n + D.card + e := by
  classical
  let S₁ : Finset (Key n) := {a} ×ˢ univ
  let S₂ : Finset (Key n) := D ×ˢ {a}
  let E : Finset (Key n) := univ.filter (extra hn p hp D a)
  have dis₁ : Disjoint S₁ S₂ := by
    apply disjoint_left.mpr
    intro r hr hs
    simp only [S₁,mem_product,mem_singleton,mem_univ,and_true] at hr
    simp only [S₂,mem_product,mem_singleton] at hs
    exact ha (hr ▸ hs.1)
  have dis₂ : Disjoint (S₁∪S₂) E := by
    apply disjoint_left.mpr
    intro r hr he
    have hex : extra hn p hp D a r := (mem_filter.mp he).2
    rcases mem_union.mp hr with hr|hr
    · have h : r.1=a := by simpa only [S₁,mem_product,mem_singleton,mem_univ,and_true] using hr
      rcases hex with ⟨h₁,_,_⟩ | ⟨h₁,_⟩
      · exact ha (h ▸ h₁)
      · exact ha (h ▸ ((mem_pending ..).mp h₁).1)
    · have h : r.1∈D ∧ r.2=a := by simpa only [S₂,mem_product,mem_singleton] using hr
      have hne : r.2≠r.1 := by rintro heq; exact ha (h.2 ▸ (heq ▸ h.1))
      rcases hex with ⟨_,hrd,_⟩ | ⟨hr,_⟩
      · exact hne hrd
      · have hc := ((mem_pending ..).mp hr).2
        rw [nextBucket,if_neg hne,h.2] at hc
        exact ha hc
  have hE : E.card≤1 := card_le_one.mpr (fun r hr q hq =>
    extra_unique hn p hp D hD a ha r q (mem_filter.mp hr).2 (mem_filter.mp hq).2)
  refine ⟨E.card,hE,?_⟩
  let P (r : Key n) : Prop := First Dᶜ (twoRow hn p hp r) = some a
  have hc : (univ.filter P) = (S₁∪S₂)∪E := by
    ext r
    simp only [P,S₁,S₂,E,mem_filter,mem_univ,true_and,mem_union,mem_product,mem_singleton,and_true,first_outcome hn p hp D hD a ha r,or_assoc]
  have hh := (univ : Finset (Key n)).nodup_toList.card_eq_countP (P := P)
  simp only [toList_toFinset] at hh
  have hcount : votes (twoTable hn p hp) Dᶜ a = ((univ.filter P).card:ℤ) := by
    unfold votes twoTable
    rw [List.countP_map]
    exact_mod_cast hh.symm
  rw [hcount,hc,card_union_of_disjoint dis₂,card_union_of_disjoint dis₁]
  simp [S₁,S₂,Bucket]

/-- One row per ordered pair of labels gives perfect load balance up to the
unavoidable rounding error after any two failures. -/
theorem two_failure_balance (n : ℕ) (hn : 6≤n) :
    ∃ ws : List (Row n), Table (n*n) ws ∧ ∀ D : Finset (Bucket n), D.card≤2 →
      ∀ a b, a∉D → b∉D → |votes ws Dᶜ a - votes ws Dᶜ b| ≤ 1 := by
  let p := finRotate n
  have hp (a : Bucket n) : p a ≠ a := by
    apply Equiv.Perm.mem_support.mp
    change a ∈ (finRotate n).support
    rw [support_finRotate_of_le (by omega : 2≤n)]
    exact mem_univ _
  refine ⟨twoTable hn p hp,twoTable_valid hn p hp,?_⟩
  intro D hD a b ha hb
  obtain ⟨e,he,hea⟩ := votes_three hn p hp D hD a ha
  obtain ⟨f,hf,hfb⟩ := votes_three hn p hp D hD b hb
  rw [hea,hfb,abs_le]
  omega

end OMA.S_mo_110769

open OMA.S_mo_110769 in
theorem OMA.solution : type_of% @OMA.S_mo_110769.main := by
  refine ⟨fun n m hn z => ⟨table_iff_recover hn z, realize_correct hn z⟩, ?_, ?_, two_failure_balance⟩
  · exact fun _ _ _ hn => build_correct hn
  · exact fun _ _ hn => exact_balance_iff hn
