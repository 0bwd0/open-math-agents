import OMAStatements.S_oeis_a399308

/-!
The proof replaces Lucas digit operations on multiples of five by an exact
integer map and verifies all scaled inputs from 1 to 128. Every run of eight
successive doublings encounters the image of the shift. The two remaining
questions concern boundedness and cycles of the accelerated integer map.
-/
namespace OMA.R_oeis_a399308_R1
open OMA.S_oeis_a399308 Finset Real
open scoped goldenRatio

private theorem binet (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas,goldenRatio_add_goldenConj]
  | more k hk hs =>
    rw [lucas,Nat.cast_add,hs,hk,pow_succ' _ (k+1),pow_succ' _ (k+1)]
    have a := congrArg (fun z : ℝ => z*φ^k) goldenRatio_sq
    have b := congrArg (fun z : ℝ => z*ψ^k) goldenConj_sq
    simp only [pow_succ] at *
    linarith only [a,b]

private theorem shift_error (S : Finset ℕ) :
    (∑ i ∈ S,(lucas (i+1) : ℝ)) = φ*(∑ i ∈ S,(lucas i : ℝ))-
      √5*(∑ i ∈ S,ψ^i) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [binet,binet,pow_succ,pow_succ,←goldenRatio_sub_goldenConj]
  ring

private theorem digit_range (m : ℕ) (s : ℕ → Bool) :
    -1 < (∑ i ∈ Finset.range m,if s i then ψ^i else 0) ∧
    (∑ i ∈ Finset.range m,if s i then ψ^i else 0) < φ := by
  induction m generalizing s with
  | zero => simp only [Finset.range_zero,Finset.sum_empty];exact ⟨by norm_num,goldenRatio_pos⟩
  | succ m ih =>
    let z := ∑ i ∈ Finset.range m,if s (i+1) then ψ^i else 0
    obtain ⟨lo,hi⟩ := ih (fun i => s (i+1))
    change -1<z at lo
    change z<φ at hi
    have eq : (∑ i ∈ Finset.range m,if s (i+1) then ψ^(i+1) else 0) = ψ*z := by
      dsimp [z];rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all [pow_succ',mul_zero]
    rw [Finset.sum_range_succ',eq]
    have l := mul_lt_mul_of_neg_left hi goldenConj_neg
    have u := mul_lt_mul_of_neg_left lo goldenConj_neg
    rw [goldenConj_mul_goldenRatio] at l
    split <;> simp <;> constructor <;> linarith [goldenRatio_add_goldenConj]

private theorem digit_bounds (S : Finset ℕ) : -1 < (∑ i ∈ S,ψ^i) ∧
    (∑ i ∈ S,ψ^i) < φ := by
  let m := S.sup id+1
  have incl : S ⊆ Finset.range m := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have filter : (Finset.range m).filter (fun i => i∈S) = S := by ext i;simp;exact fun h => Finset.mem_range.mp (incl h)
  have h := digit_range m (fun i => decide (i∈S))
  simpa only [decide_eq_true_eq,←Finset.sum_filter,filter] using h

private theorem sharp_bounds {S : Finset ℕ} (ban : ¬ (0∈S ∧ 2∈S)) :
    -1 < (∑ i ∈ S,ψ^i) ∧ (∑ i ∈ S,ψ^i) < √5-1 := by
  refine ⟨(digit_bounds S).1,?_⟩
  by_cases z : 0∈S
  · have two : 2∉S := fun h => ban ⟨z,h⟩
    have hi := (digit_bounds (insert 2 S)).2
    rw [Finset.sum_insert two,goldenConj_sq] at hi
    linarith [goldenRatio_sub_goldenConj]
  · have hi := (digit_bounds (insert 0 S)).2
    rw [Finset.sum_insert z,pow_zero] at hi
    linarith [goldenRatio_sub_goldenConj,goldenConj_neg]

private theorem lucas_mod (n : ℕ) : lucas (n+1)%5 = (3*lucas n)%5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (lucas (n+1)+lucas n)%5=(3*lucas (n+1))%5
    omega

private theorem shift_dvd {S : Finset ℕ} {k : ℕ} (sum : ∑ i ∈ S,lucas i=5*k) :
    5 ∣ ∑ i ∈ S,lucas (i+1) := by
  have rel : (∑ i ∈ S,lucas (i+1)) ≡ (∑ i ∈ S,3*lucas i) [MOD 5] :=
    Nat.ModEq.sum fun i _ => lucas_mod i
  rw [←Finset.mul_sum,sum] at rel
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq,Nat.mul_mod] using rel)

private theorem lucas_pos (n : ℕ) : 0<lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k a b => rw [lucas];omega

private theorem lucas_grows (k : ℕ) : k+1 ≤ lucas (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+2 ≤ lucas (k+2) + lucas (k+1)
    have := lucas_pos (k+1)
    omega

private theorem rep_cover (k : ℕ) : ∀ n < lucas (k+3), ∃ S : Finset ℕ,
    IsMinimalLucasRep S n ∧ ∀ i ∈ S,i<k+3 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro n hn
    change n<4 at hn
    interval_cases n
    · exact ⟨∅,by simp [IsMinimalLucasRep],by simp⟩
    · exact ⟨{1},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{0},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{2},by unfold IsMinimalLucasRep;decide,by decide⟩
  | one =>
    intro n hn
    change n<7 at hn
    interval_cases n
    · exact ⟨∅,by simp [IsMinimalLucasRep],by simp⟩
    · exact ⟨{1},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{0},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{2},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{3},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{3,1},by unfold IsMinimalLucasRep;decide,by decide⟩
    · exact ⟨{3,0},by unfold IsMinimalLucasRep;decide,by decide⟩
  | more k h₀ h₁ =>
    intro n hn
    change n < lucas (k+4)+lucas (k+3) at hn
    by_cases small : n<lucas (k+4)
    · obtain ⟨S,rep,bd⟩ := h₁ n small
      exact ⟨S,rep,fun i hi => by have := bd i hi;omega⟩
    obtain ⟨S,rep,bd⟩ := h₀ (n-lucas (k+4)) (by omega)
    let t := k+4
    have fresh : t∉S := fun h => by have := bd t h;dsimp [t] at *;omega
    refine ⟨insert t S,⟨?_,?_,?_⟩,?_⟩
    · intro i hi hnxt
      rcases Finset.mem_insert.mp hi with rfl|old
      · rcases Finset.mem_insert.mp hnxt with eq|sm
        · omega
        · have := bd (t+1) sm;dsimp [t] at *;omega
      · rcases Finset.mem_insert.mp hnxt with eq|sm
        · have := bd i old;dsimp [t] at *;omega
        · exact rep.1 i old sm
    · intro ⟨zero,two⟩
      apply rep.2.1
      have h0 : 0≠t := by dsimp [t];omega
      have h2 : 2≠t := by dsimp [t];omega
      exact ⟨(Finset.mem_insert.mp zero).resolve_left h0,(Finset.mem_insert.mp two).resolve_left h2⟩
    · rw [Finset.sum_insert fresh,rep.2.2]
      dsimp [t];omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · dsimp [t];omega
      · have := bd i h;omega

theorem representation (n : ℕ) : ∃ S, IsMinimalLucasRep S n := by
  obtain ⟨S,rep,_⟩ := rep_cover n n (by have h : n+2 ≤ lucas (n+3) := lucas_grows (n+1);omega)
  exact ⟨S,rep⟩

/-- All accelerated orbits starting above the checked range are bounded. -/
def H1 : Prop :=
  let expand := fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10
  let pivot := fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2
  let jump := fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k
  let accelerated := Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ previous k => if jump k=2*k then previous (2*k) else jump k) 8
  ∀ k : ℕ, 128<k → ∃ B : ℕ, ∀ t : ℕ, accelerated^[t] k ≤ B

/-- Every positive accelerated cycle visits the checked range. -/
def H2 : Prop :=
  let expand := fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10
  let pivot := fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2
  let jump := fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k
  let accelerated := Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ previous k => if jump k=2*k then previous (2*k) else jump k) 8
  ∀ a p : ℕ, 128<a → 0<p → accelerated^[p] a=a → ∃ t : ℕ, accelerated^[t] a ≤ 128

/-- No eight successive doublings are all outside the image of the Lucas shift. -/
theorem shift_encounter (k : ℕ) : ∃ i < 8, ∃ j : ℕ, ⌊φ*(j:ℝ)+1/√5⌋₊=2^i*k := by
  let up := fun j : ℕ => ⌊φ*(j:ℝ)+1/√5⌋₊
  let pivot := fun j : ℕ => ⌊(j:ℝ)/φ⌋₊
  have pivot_eq (j : ℕ) : ⌊(j:ℝ)/φ⌋₊=pivot j := rfl
  let phase := (fun k : ℕ => (k:ℝ)/φ-(pivot k:ℝ))

  have phase_range (k : ℕ) : 0≤phase k ∧ phase k<1 := by
    have hr := (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).mp (pivot_eq k)
    dsimp only [phase]
    constructor <;> linarith

  have phase_double (k : ℕ) :
      phase (2*k)=2*phase k ∨ phase (2*k)=2*phase k-1 := by
    have h := phase_range k
    have g := phase_range (2*k)
    have rel : phase (2*k)=2*phase k + (2*(pivot k:ℝ) - (pivot (2*k):ℝ)) := by
      dsimp only [phase];push_cast;ring
    have lo : (2*pivot k:ℕ) ≤ pivot (2*k) := by
      by_contra! lt
      have cast : (pivot (2*k):ℝ)+1 ≤ 2*(pivot k:ℝ) := by exact_mod_cast lt
      linarith
    have hi : pivot (2*k) ≤ 2*pivot k+1 := by
      by_contra! lt
      have cast : 2*(pivot k:ℝ)+2 ≤ pivot (2*k) := by exact_mod_cast lt
      linarith
    rcases (show pivot (2*k)=2*pivot k ∨ pivot (2*k)=2*pivot k+1 by omega) with e|e
    · left;rw [e] at rel;push_cast at rel;linarith
    · right;rw [e] at rel;push_cast at rel;linarith

  have outside_window {k : ℕ} (no : ¬∃ j,up j=k) :
      27/100 < phase k ∧ phase k < 33/50 := by
    have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
    have sp := Real.sqrt_nonneg (5:ℝ)
    have f1 : φ < 1.619 := by unfold Real.goldenRatio;nlinarith
    have f0 := goldenRatio_pos
    have cL : 0.447 < 1/(√5:ℝ) := by
      apply (lt_div_iff₀ (by positivity)).mpr;nlinarith
    have cU : 1/(√5:ℝ) < 0.448 := by
      apply (div_lt_iff₀ (by positivity)).mpr;nlinarith
    have h := phase_range k
    have eq : φ*(pivot k:ℝ)=(k:ℝ)-φ*phase k := by
      dsimp only [phase];field_simp [goldenRatio_ne_zero];ring
    have nn (j : ℕ) : 0≤φ*(j:ℝ)+1/√5 := by unfold Real.goldenRatio;positivity
    constructor
    · by_contra! low
      apply no
      refine ⟨pivot k,(Nat.floor_eq_iff (nn _)).mpr ⟨?_,?_⟩⟩
      · have a := mul_le_mul_of_nonneg_left low f0.le
        nlinarith
      · nlinarith [mul_nonneg f0.le h.1]
    · by_contra! high
      apply no
      refine ⟨pivot k+1,(Nat.floor_eq_iff (nn _)).mpr ⟨?_,?_⟩⟩ <;> push_cast
      · nlinarith [mul_nonneg f0.le (sub_nonneg.mpr h.2.le)]
      · have a := mul_le_mul_of_nonneg_left (show 1-phase k ≤ 17/50 by linarith) f0.le
        nlinarith


  by_contra! none
  let u (i : ℕ) := phase (2^i*k)
  have b (i : ℕ) (h : i<8) : 27/100 < u i ∧ u i < 33/50 :=
    outside_window (by rintro ⟨j,hj⟩;exact none i h j hj)
  have step (i : ℕ) : u (i+1)=2*u i ∨ u (i+1)=2*u i-1 := by
    simpa only [u,pow_succ',mul_assoc] using phase_double (2^i*k)
  have paired (i : ℕ) (hi : i+2<8) (high : 1/2 ≤ u i) :
      u (i+2)=4*u i-2 ∧ 1/2 ≤ u (i+2) := by
    have a := b i (by omega)
    have b₁ := b (i+1) (by omega)
    have b₂ := b (i+2) hi
    have t₁ : u (i+1)=2*u i-1 := (step i).resolve_left (by intro e;linarith)
    have t₂ : u (i+2)=2*u (i+1) := (step (i+1)).resolve_right (by intro e;linarith)
    constructor <;> linarith
  have bad (i : ℕ) (hi : i+6<8) (high : 1/2 ≤ u i) : False := by
    obtain ⟨e₁,h₁⟩ := paired i (by omega) high
    obtain ⟨e₂,h₂⟩ := paired (i+2) (by omega) h₁
    obtain ⟨e₃,h₃⟩ := paired (i+4) (by omega) h₂
    have := b i (by omega)
    linarith
  by_cases hi : 1/2 ≤ u 0
  · exact bad 0 (by decide) hi
  · apply bad 1 (by decide)
    have a := b 0 (by decide)
    have b₁ := b 1 (by decide)
    rcases step 0 with e|e <;> change u 1 = _ at e <;> linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem checked_inputs (expand pivot jump : ℕ → ℕ) (settles : ℕ → ℕ → Bool)
    (e0 : expand = (fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10))
    (e1 : pivot = (fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2))
    (e2 : jump = (fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k))
    (e4 : settles = (Nat.rec (motive := fun _ => ℕ → Bool) (fun k => k==1 || k==14)
    (fun _ previous k => k==1 || k==14 || previous (jump k))))
    : ∀ k : Fin 129, k.val=0 ∨ settles 168 k.val=true := by
  subst expand; subst pivot; subst jump; subst settles
  decide +kernel

private theorem checked_good (settles : ℕ → ℕ → Bool) (Good : ℕ → Prop)
    (sound : ∀ {f k : ℕ}, settles f k = true → Good k)
    (checked : ∀ k : Fin 129, k.val = 0 ∨ settles 168 k.val = true)
    (k : ℕ) (pos : 0 < k) (small : k ≤ 128) : Good k :=
  sound (f := 168) (k := k) ((checked ⟨k,Nat.lt_succ_of_le small⟩).resolve_left pos.ne')

private theorem finite_orbits (accelerated : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (acc_iter : ∀ k n, Relation.ReflTransGen R k (accelerated^[n] k))
    (acc_pos : ∀ {k}, 0 < k → ∀ n, 0 < accelerated^[n] k)
    (small_good : ∀ k, 0 < k → k ≤ 128 → ∃ m, Relation.ReflTransGen R k m ∧
      (Relation.ReflTransGen R 14 m ∨ m=1 ∨ m=2))
    (bounded : ∀ k : ℕ, 128<k → ∃ B : ℕ, ∀ t : ℕ, accelerated^[t] k ≤ B)
    (cycles : ∀ a p : ℕ, 128<a → 0<p → accelerated^[p] a=a →
      ∃ t : ℕ, accelerated^[t] a ≤ 128) :
    ∀ k : ℕ, 0<k → ∃ m, Relation.ReflTransGen R k m ∧
      (Relation.ReflTransGen R 14 m ∨ m=1 ∨ m=2) := by
  intro k pos
  by_cases small : k≤128
  · exact small_good _ pos small
  obtain ⟨B,bd⟩ := bounded k (by omega)
  let u := fun n : ℕ => accelerated^[n] k
  let s := fun n : ℕ => (⟨u n, Nat.lt_succ_of_le (bd n)⟩ : Fin (B+1))
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite s
  have v : u i=u j := congrArg Fin.val same
  have repeated : ∃ i j, i<j ∧ u i=u j := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,v⟩
    · exact ⟨j,i,l,v.symm⟩
  obtain ⟨i,j,ij,eq⟩ := repeated
  have per : accelerated^[j-i] (u i)=u i := by
    change accelerated^[j-i] (accelerated^[i] k)=_
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel ij.le]
    exact eq.symm
  obtain ⟨t,hit⟩ : ∃ t, accelerated^[t] (u i) ≤128 := by
    by_cases h : u i ≤128
    · exact ⟨0,h⟩
    · exact cycles _ _ (by omega) (by omega) per
  obtain ⟨m,path,dest⟩ := small_good _ (acc_pos (acc_pos pos i) t) hit
  exact ⟨m,((acc_iter k i).trans (acc_iter (u i) t)).trans path,dest⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399308.main := by
  let up := (fun k : ℕ => ⌊φ*(k:ℝ)+1/√5⌋₊)

  have shifted_value {S : Finset ℕ} {k : ℕ} (rep : IsMinimalLucasRep S (5*k)) :
      (∑ i ∈ S,lucas (i+1)) = 5*up k := by
    obtain ⟨j,hj⟩ := shift_dvd rep.2.2
    have err := shift_error S
    have scale : (∑ i ∈ S,(lucas i:ℝ))=5*(k:ℝ) := by exact_mod_cast rep.2.2
    have endval : (∑ i ∈ S,(lucas (i+1):ℝ))=5*(j:ℝ) := by exact_mod_cast hj
    rw [scale,endval] at err
    obtain ⟨lo,hi⟩ := sharp_bounds rep.2.1
    have sq : (√5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
    have pos : 0<(√5:ℝ) := by positivity
    have off : 1/(√5:ℝ)=√5/5 := by apply (div_eq_iff (ne_of_gt pos)).mpr;nlinarith
    have a := mul_lt_mul_of_pos_left lo pos
    have b := mul_lt_mul_of_pos_left hi pos
    have v : up k=j := by
      apply Nat.floor_eq_iff (by unfold goldenRatio;positivity : 0 ≤ φ*(k:ℝ)+1/√5) |>.mpr
      rw [off]
      constructor <;> nlinarith only [a,b,sq,err]
    rw [v,hj]

  let raise := (fun S : Finset ℕ => S.map (⟨Nat.succ,Nat.succ_injective⟩ : ℕ ↪ ℕ))
  have mem_raise (S : Finset ℕ) (i : ℕ) : i+1 ∈ raise S ↔ i∈S := by simp [raise]
  have zero_raise (S : Finset ℕ) : 0 ∉ raise S := by simp [raise]
  have raise_sum (S : Finset ℕ) : ∑ i ∈ raise S,lucas i = ∑ i ∈ S,lucas (i+1) := by simp [raise]
  have lower_sum (S : Finset ℕ) : ∑ i ∈ raise S,lucas (i-1) = ∑ i ∈ S,lucas i := by simp [raise]
  have remove_raise (S : Finset ℕ) : EndsInRemovableZero (raise S) ↔ ¬(0∈S ∧ 2∈S) := by
    change (0∉raise S ∧ ¬(0+1∈raise S ∧ 2+1∈raise S)) ↔ _
    rw [mem_raise,mem_raise]
    simp [zero_raise]
  have adj_raise (S : Finset ℕ) :
      (∀ i ∈ raise S, i+1∉raise S) ↔ ∀ i ∈ S,i+1∉S := by
    constructor
    · intro adj i hi next
      exact adj (i+1) ((mem_raise _ _).mpr hi) ((mem_raise _ _).mpr next)
    · intro adj i hi
      cases i with
      | zero => exact False.elim (zero_raise _ hi)
      | succ i => simpa only [mem_raise] using adj i ((mem_raise _ _).mp hi)

  have step_shift (k : ℕ) : Step (5*up k) (5*k) := by
    obtain ⟨S,rep⟩ := representation (5*k)
    refine ⟨raise S,⟨(adj_raise S).mpr rep.1,fun bad => zero_raise _ bad.1,?_⟩,
      Or.inl ⟨(remove_raise S).mpr rep.2.1,?_⟩⟩
    · rw [raise_sum,shifted_value rep]
    · rw [lower_sum,rep.2.2]

  have exists_raise {S : Finset ℕ} (zero : 0∉S) : ∃ T, raise T=S := by
    refine ⟨S.image (fun i => i-1),?_⟩
    ext i
    cases i with
    | zero => simp [zero,zero_raise]
    | succ i =>
      rw [mem_raise,Finset.mem_image]
      constructor
      · rintro ⟨n,hn,eq⟩
        have nz : n≠0 := fun h => zero (h ▸ hn)
        have same : i+1=n := by omega
        exact same ▸ hn
      · intro hi; exact ⟨i+1,hi,by omega⟩

  have preimage_of_removable {S : Finset ℕ} {k : ℕ}
      (rep : IsMinimalLucasRep S (5*k)) (rem : EndsInRemovableZero S) : ∃ j,up j=k := by
    obtain ⟨T,eq⟩ := exists_raise rem.1
    subst S
    let n := ∑ i ∈ T,lucas i
    have shifted : (∑ i ∈ T,lucas (i+1))=5*k := (raise_sum T).symm.trans rep.2.2
    have rel : (∑ i ∈ T,lucas (i+1)) ≡ (∑ i ∈ T,3*lucas i) [MOD 5] :=
      Nat.ModEq.sum fun i _ => lucas_mod i
    rw [shifted,←Finset.mul_sum] at rel
    change (5*k)%5=(3*n)%5 at rel
    have dv : 5∣n := by omega
    obtain ⟨j,hj⟩ := dv
    have repT : IsMinimalLucasRep T (5*j) := ⟨(adj_raise T).mp rep.1,(remove_raise T).mp rem,hj⟩
    have another := shifted_value repT
    exact ⟨j,by omega⟩

  have step_double {k : ℕ} (no : ¬ ∃ j, up j=k) : Step (5*k) (5*(2*k)) := by
    obtain ⟨S,rep⟩ := representation (5*k)
    exact ⟨S,rep,Or.inr ⟨fun rem => no (preimage_of_removable rep rem),by ring⟩⟩

  let BeattyStep := (fun k j : ℕ => up j=k ∨ (j=2*k ∧ ¬∃ l,up l=k))

  have simulate {a b : ℕ} (path : Relation.ReflTransGen BeattyStep a b) :
      Relation.ReflTransGen Step (5*a) (5*b) := by
    induction path with
    | refl => exact .refl
    | @tail i j _ edge ih =>
      apply ih.tail
      rcases edge with eq|⟨rfl,no⟩
      · simpa only [eq] using step_shift j
      · exact step_double no

  have sufficient (orbit : ∀ k : ℕ, 0<k → ∃ m, Relation.ReflTransGen BeattyStep k m ∧
      (Relation.ReflTransGen BeattyStep 14 m ∨ m=1 ∨ m=2)) : type_of% @OMA.S_oeis_a399308.main := by
    rintro _ pos ⟨k,rfl⟩
    obtain ⟨m,p,q⟩ := orbit k (by omega)
    refine ⟨5*m,simulate p,?_⟩
    rcases q with path|rfl|rfl
    · exact Or.inl (simulate path)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

  let expand := (fun k : ℕ => (Nat.sqrt (5*(5*k+2)^2)+5*k)/10)
  let pivot := (fun k : ℕ => (Nat.sqrt (5*k^2)-k)/2)
  let jump := (fun k : ℕ =>
    let j := pivot k
    if expand j=k then j else if expand (j+1)=k then j+1 else 2*k)

  have radical (k : ℕ) : √((5*k^2 : ℕ):ℝ)=√5*(k:ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (Nat.cast_nonneg _)]

  have expand_eq (k : ℕ) : up k=expand k := by
    have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
    have inv : 1/(√5:ℝ)=√5/5 := by apply (div_eq_iff (by positivity)).mpr;nlinarith
    have e : φ*(k:ℝ)+1/√5 = (√((5*(5*k+2)^2 : ℕ):ℝ)+((5*k:ℕ):ℝ))/(10:ℕ) := by
      rw [radical,inv,Real.goldenRatio];push_cast;ring
    change ⌊φ*(k:ℝ)+1/√5⌋₊ = _
    rw [e,Nat.floor_div_natCast,Nat.floor_add_natCast (by positivity),Real.nat_floor_real_sqrt_eq_nat_sqrt]

  have pivot_eq (k : ℕ) : ⌊(k:ℝ)/φ⌋₊=pivot k := by
    have e : (k:ℝ)/φ = (√((5*k^2:ℕ):ℝ)-(k:ℝ))/(2:ℕ) := by
      rw [radical,div_eq_mul_inv,inv_goldenRatio,Real.goldenConj];push_cast;ring
    rw [e,Nat.floor_div_natCast,Nat.floor_sub_natCast,Real.nat_floor_real_sqrt_eq_nat_sqrt]

  have candidate {k j : ℕ} (eq : up j=k) : j=pivot k ∨ j=pivot k+1 := by
    have uj : 0 ≤ φ*(j:ℝ)+1/√5 := by unfold Real.goldenRatio;positivity
    have bounds := (Nat.floor_eq_iff uj).mp eq
    let m := pivot k
    have non : 0≤(k:ℝ)/φ := div_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le
    have hb := (Nat.floor_eq_iff non).mp (pivot_eq k)
    have lo := (le_div_iff₀ goldenRatio_pos).mp hb.1
    have hi := (div_lt_iff₀ goldenRatio_pos).mp hb.2
    have offset : (1:ℝ)/√5 < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num),Real.sqrt_nonneg 5]
    have po : 0<(1:ℝ)/√5 := by positivity
    have jl : pivot k ≤ j := by
      by_contra! less
      have cast : (j:ℝ)+1 ≤ pivot k := by exact_mod_cast less
      have ineq := mul_le_mul_of_nonneg_right cast goldenRatio_pos.le
      nlinarith [one_lt_goldenRatio]
    have ju : j ≤ pivot k+1 := by
      by_contra! less
      have cast : (pivot k:ℝ)+2 ≤ j := by exact_mod_cast less
      have ineq := mul_le_mul_of_nonneg_right cast goldenRatio_pos.le
      nlinarith [one_lt_goldenRatio]
    omega

  have jump_step (k : ℕ) : BeattyStep k (jump k) := by
    change BeattyStep k (if expand (pivot k)=k then pivot k else if expand (pivot k+1)=k then pivot k+1 else 2*k)
    split
    next h => exact Or.inl ((expand_eq _).trans h)
    split
    next h => exact Or.inl ((expand_eq _).trans h)
    next h =>
      refine Or.inr ⟨rfl,?_⟩
      rintro ⟨j,hj⟩
      rw [expand_eq] at hj
      rcases candidate ((expand_eq _).trans hj) with e|e <;> subst j <;> contradiction

  -- Run at most eight elementary steps, stopping at the first contraction.
  let run := (Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ previous k => if jump k=2*k then previous (2*k) else jump k))
  let accelerated := (run 8)

  have run_succ (f k : ℕ) : run (f+1) k =
      if jump k=2*k then run f (2*k) else jump k := rfl

  have run_path (f k : ℕ) : Relation.ReflTransGen BeattyStep k (run f k) := by
    induction f generalizing k with
    | zero => exact .refl
    | succ f ih =>
      rw [run_succ]
      split
      next eq =>
        exact (Relation.ReflTransGen.single (eq ▸ jump_step k)).trans (ih _)
      next => exact .single (jump_step _)

  have up_zero : up 0=0 := by rw [expand_eq];dsimp [expand];decide +kernel

  have jump_pos {k : ℕ} (h : 0<k) : 0<jump k := by
    have edge := jump_step k
    rcases edge with e|⟨e,_⟩
    · by_contra! zero
      have eq : jump k=0 := by omega
      rw [eq,up_zero] at e
      omega
    · omega

  have run_pos {k : ℕ} (h : 0<k) (f : ℕ) : 0<run f k := by
    induction f generalizing k with
    | zero => exact h
    | succ f ih => rw [run_succ];split
                   next => exact ih (by omega)
                   next => exact jump_pos h

  have acc_iter (k n : ℕ) : Relation.ReflTransGen BeattyStep k (accelerated^[n] k) := by
    induction n with
    | zero => exact .refl
    | succ n ih => rw [Function.iterate_succ_apply'];exact ih.trans (run_path 8 _)

  have acc_pos {k : ℕ} (h : 0<k) (n : ℕ) : 0<accelerated^[n] k := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply'];exact run_pos ih 8

  let settles := (Nat.rec (motive := fun _ => ℕ → Bool) (fun k => k==1 || k==14)
    (fun _ previous k => k==1 || k==14 || previous (jump k)))
  have settles_zero (k : ℕ) : settles 0 k=(k==1 || k==14) := rfl
  have settles_succ (f k : ℕ) : settles (f+1) k=(k==1 || k==14 || settles f (jump k)) := rfl

  let Good := (fun k : ℕ => ∃ m, Relation.ReflTransGen BeattyStep k m ∧
      (Relation.ReflTransGen BeattyStep 14 m ∨ m=1 ∨ m=2))

  have settles_sound {f k : ℕ} (h : settles f k=true) : Good k := by
    by_cases one : k=1
    · exact ⟨k,.refl,Or.inr (Or.inl one)⟩
    by_cases target : k=14
    · exact ⟨k,.refl,Or.inl (target ▸ .refl)⟩
    induction f generalizing k with
    | zero => simp [settles_zero,one,target] at h
    | succ f ih =>
      have next : settles f (jump k)=true := by simpa [settles_succ,one,target] using h
      have g : Good (jump k) := by
        by_cases a : jump k=1
        · exact ⟨_,.refl,Or.inr (Or.inl a)⟩
        by_cases b : jump k=14
        · exact ⟨_,.refl,Or.inl (b ▸ .refl)⟩
        exact ih next a b
      obtain ⟨m,path,dest⟩ := g
      exact ⟨m,(Relation.ReflTransGen.single (jump_step k)).trans path,dest⟩

  have finite_check : ∀ k : Fin 129, k.val=0 ∨ settles 168 k.val=true :=
    checked_inputs expand pivot jump settles rfl rfl rfl rfl

  have small_good := checked_good settles Good @settles_sound finite_check

  intro bounded cycles
  exact sufficient (finite_orbits accelerated BeattyStep acc_iter @acc_pos small_good bounded cycles)

end OMA.R_oeis_a399308_R1
