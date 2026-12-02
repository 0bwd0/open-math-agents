import OMAStatements.S_mo_255507
namespace OMA.S_mo_255507
open List
private theorem taxinn (p q : Point) : 0≤taxi p q := add_nonneg (abs_nonneg _) (abs_nonneg _)
private theorem taxipos {p q : Point} (h : p≠q) : 1≤taxi p q := by
  by_contra! hn
  have z : taxi p q=0 := by have := taxinn p q; omega
  unfold taxi at z
  have h1 : |p.1-q.1|=0 := by have := abs_nonneg (p.2-q.2); have := abs_nonneg (p.1-q.1); omega
  have h2 : |p.2-q.2|=0 := by omega
  exact h (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1)) (sub_eq_zero.mp (abs_eq_zero.mp h2)))
private theorem triangle (p q r : Point) : taxi p r ≤ taxi p q+taxi q r := by
  unfold taxi
  linarith only [abs_sub_le (p.1) (q.1) (r.1),abs_sub_le (p.2) (q.2) (r.2)]

private theorem drop (a : Point) (l : List Point) : walk l ≤ walk (a::l) := by
  cases l with
  | nil => simp [walk]
  | cons b l => simpa only [walk,le_add_iff_nonneg_left] using taxinn a b
private theorem skip (p q : Point) (l : List Point) : walk (p::l) ≤ walk (p::q::l) := by
  cases l with
  | nil => simpa [walk] using taxinn p q
  | cons r l => simp only [walk]; linarith only [triangle p q r]
private theorem shorter {l L : List Point} (h : l.Sublist L) : walk l ≤ walk L := by
  suffices hs : walk l ≤ walk L ∧ ∀ p, walk (p::l) ≤ walk (p::L) from hs.1
  induction h with
  | slnil => simp
  | cons a h ih => exact ⟨ih.1.trans (drop a _),fun p => (ih.2 p).trans (skip p a _)⟩
  | cons_cons a h ih =>
    refine ⟨ih.2 a,fun p => ?_⟩
    simpa only [walk,add_le_add_iff_left] using ih.2 a

private theorem scale_taxi (n : ℕ) (p q : Point) :
    taxi (scaled n p) (scaled n q) = (4*n)*taxi p q := by
  simp [taxi,scaled,← mul_sub,abs_mul, mul_add]
private theorem scale_walk (n : ℕ) (l : List Point) :
    walk (l.map (scaled n))=4*n*walk l := by
  induction l using List.twoStepInduction with
  | nil => simp [walk]
  | singleton p => simp [walk]
  | cons_cons p q l ih₁ ih₂ =>
    have ht := ih₂ q
    simp only [List.map_cons] at ht
    simpa [walk,scale_taxi,mul_add] using congrArg (fun x => (4*n)*taxi p q+x) ht

private theorem complete_len {n} (l : List (Fin n)) (hN : l.Nodup) (ha : ∀ i,i∈l) :
    l.length=n := by
  have h : l.toFinset=Finset.univ := Finset.ext (by simp [ha])
  simpa [List.toFinset_card_of_nodup hN] using congrArg Finset.card h

private theorem base_floor {n} (P : Fin n → Point) (hP : Function.Injective P)
    (l : List (Fin n)) (hN : l.Nodup) (hne : l≠[]) :
    ((l.length : ℤ)-1 ≤ walk (l.map P)) ∧
    (walk (l.map P)=(l.length:ℤ)-1 → l.IsChain (fun i j => taxi (P i) (P j)=1)) := by
  induction l using List.twoStepInduction with
  | nil => simp at hne
  | singleton p => simp [walk]
  | cons_cons p q l ih₁ ih₂ =>
    have tail := ih₂ q hN.tail (by simp)
    have pq : p≠q := by intro h; subst q; simp at hN
    have hpq := taxipos (fun h => pq (hP h))
    simp only [List.map_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    change _ ≤ taxi (P p) (P q)+walk (P q::l.map P) ∧ _
    constructor
    · linarith only [tail.1,hpq]
    · intro hw
      change taxi (P p) (P q)+walk (P q::l.map P)=_ at hw
      exact List.isChain_cons_cons.mpr ⟨by linarith only [hw,tail.1,hpq],
        tail.2 (by linarith only [hw,tail.1,hpq])⟩

private theorem visit {n} (loc : Fin n → Stage) (ms : List (Move n)) (hv : valid loc ms)
    (i : Fin n) (hi : loc i≠1) : (i,loc i)∈trace ms ∧ i∈ms.map Move.item := by
  induction ms generalizing loc with
  | nil => exact False.elim (hi (hv i))
  | cons m ms ih =>
    have ⟨hs,ht⟩ := hv
    by_cases h : i=m.item
    · subst i; simp [trace,hs]
    · have e := ih (Function.update loc m.item m.dst) ht (by simpa [Function.update_of_ne h] using hi)
      simpa [trace,h,Function.update_of_ne h] using
        And.intro (List.mem_cons_of_mem (m.item,m.src) (List.mem_cons_of_mem (m.item,m.dst) e.1))
          (List.mem_cons_of_mem m.item e.2)

private theorem lift_zero {n} (l : List (Shelf n)) :
    (((l.filter (fun s => s.2=0)).map Prod.fst).map (fun i => (i,(0:Stage)))) =
      l.filter (fun s => s.2=0) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨i,s⟩
    by_cases h : s=0 <;> simp [h,ih]

private theorem pick_order {n} (ms : List (Move n)) (hv : valid (fun _ => 0) ms)
    (P : Fin n → Point) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ i,i∈l) ∧ n ≤ ms.length ∧
      (l.map (fun i => scaled n (P i))).Sublist ((trace ms).map (shelf P)) := by
  let xs := ((trace ms).filter (fun s => s.2=0)).map Prod.fst
  have va (i : Fin n) := visit (fun _ => 0) ms hv i (by decide)
  have all (i : Fin n) : i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨(i,0),List.mem_filter.mpr ⟨(va i).1,by simp⟩,rfl⟩
  have card : (ms.map Move.item).toFinset = Finset.univ := Finset.ext (by simp [fun i => (va i).2])
  have sz := (ms.map Move.item).toFinset_card_le
  simp only [card, Finset.card_univ, Fintype.card_fin, List.length_map] at sz
  refine ⟨xs.dedup,List.nodup_dedup _,by simpa,sz,?_⟩
  have sub := (List.dedup_sublist xs).map (fun i => (i,(0:Stage)))
  rw [show xs.map (fun i => (i,(0:Stage))) = _ from lift_zero (trace ms)] at sub
  have h := (sub.trans List.filter_sublist).map (shelf P)
  simpa [List.map_map,Function.comp_def,shelf] using h

private def direct {n} (l : List (Fin n)) : List (Move n) := l.map fun i => ⟨i,0,1⟩
private theorem direct_valid {n} (l : List (Fin n)) (h : l.Nodup) :
    valid (fun i => if i∈l then 0 else 1) (direct l) := by
  induction l with
  | nil => simp [direct, valid]
  | cons i l ih =>
    constructor
    · simp
    · have e : Function.update (fun j : Fin n => if j∈i::l then (0:Stage) else 1) i 1 =
          (fun j => if j∈l then 0 else 1) := by
        funext j
        by_cases hj : j=i
        · subst j; simp [h.notMem]
        · simp [hj]
      rw [e]
      exact ih h.tail

private theorem unit_load {n} (P : Fin n → Point) (i : Fin n) :
    taxi (shelf P (i,0)) (shelf P (i,1))=1 := by simp [taxi,shelf]
private theorem step {n} (P : Fin n → Point) (i j : Fin n) :
    taxi (shelf P (i,1)) (shelf P (j,0)) ≤ 1+(4*n)*taxi (P i) (P j) := by
  have h := triangle (shelf P (i,1)) (shelf P (i,0)) (shelf P (j,0))
  have d : taxi (shelf P (i,1)) (shelf P (i,0))=1 := by simp [taxi,shelf]
  rw [d] at h
  simpa [shelf,scale_taxi] using h

private theorem direct_cost {n} (P : Fin n → Point) (l : List (Fin n)) (hne : l≠[])
    (hunit : l.IsChain (fun i j => taxi (P i) (P j)=1)) :
    walk ((trace (direct l)).map (shelf P)) ≤ (4*n+2)*((l.length:ℤ)-1)+1 := by
  induction l using List.twoStepInduction with
  | nil => simp at hne
  | singleton p => simp [direct,trace,walk,unit_load]
  | cons_cons p q l ih₁ ih₂ =>
    have ht := ih₂ q (by simp) (List.isChain_cons_cons.mp hunit).2
    have he := step P p q
    rw [(List.isChain_cons_cons.mp hunit).1] at he
    simp only [direct,List.map_cons,trace] at *
    simp only [walk, unit_load]
    simp only [walk,unit_load] at ht
    simp only [List.length_cons] at ht ⊢
    push_cast at *
    linarith only [ht,he]

end OMA.S_mo_255507
open OMA.S_mo_255507 in
theorem OMA.solution : type_of% @OMA.S_mo_255507.main := by
  intro n hn P hP
  constructor
  · rintro ⟨l,hN,ha,hu⟩
    have len := complete_len l hN ha
    have hne : l≠[] := by intro e; simp [e] at len; omega
    refine ⟨direct l,?_,?_⟩
    · simpa [ha] using direct_valid l hN
    · have hw := direct_cost P l hne hu
      unfold cost
      simp only [direct,List.length_map,len] at *
      nlinarith only [hw,show (0:ℤ)<n by exact_mod_cast hn]
  · rintro ⟨ms,hv,hc⟩
    obtain ⟨l,hN,ha,hm,hs⟩ := pick_order ms hv P
    have len := complete_len l hN ha
    have hne : l≠[] := by intro e; simp [e] at len; omega
    have hw := shorter hs
    rw [show l.map (fun i => scaled n (P i))=(l.map P).map (scaled n) by simp,
      scale_walk] at hw
    obtain ⟨floor,eq⟩ := base_floor P hP l hN hne
    refine ⟨l,hN,ha,eq ?_⟩
    rw [len] at floor ⊢
    unfold cost at hc
    have hm' : (n:ℤ) ≤ ms.length := by exact_mod_cast hm
    by_contra! h
    have bad : (n:ℤ) ≤ walk (l.map P) := by omega
    nlinarith only [hc,hm',hw,mul_nonneg (show (0:ℤ)≤4*n by positivity) (sub_nonneg.mpr bad)]
