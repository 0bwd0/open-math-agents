import OMAStatements.S_mo_368509

namespace OMA.S_mo_368509
open Finset

private theorem slope_mono (b : ℕ → Bool) (j : ℕ) : slope b j ≤ slope b (j+1) := by
  unfold slope height
  push_cast
  cases b j <;> cases b (j+1) <;> cases b (j+1+1) <;> norm_num <;> nlinarith

private theorem adjacent (b : ℕ → Bool) (j : ℕ) (x : ℝ) :
    line b (j+1) x-line b j x =
      ((slope b (j+1):ℝ)-slope b j)*(x-(j+1)) := by
  unfold line slope
  push_cast
  ring

private theorem rise (b : ℕ → Bool) {x : ℝ} {i t : ℕ} (h : i ≤ t) (hx : (t:ℝ) ≤ x) :
    line b i x ≤ line b t x := by
  induction t with
  | zero =>
    have h0 : i=0 := by omega
    subst i
    rfl
  | succ t ih =>
    by_cases ei : i=t+1
    · rw [ei]
    · apply (ih (by omega) (by exact_mod_cast (show (t:ℝ) ≤ x by push_cast at hx; linarith))).trans
      apply sub_nonneg.mp
      rw [adjacent]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast slope_mono b t))
        (sub_nonneg.mpr (by exact_mod_cast hx))

private theorem fall (b : ℕ → Bool) {x : ℝ} {t j : ℕ} (h : t ≤ j) (hx : x ≤ (t:ℝ)+1) :
    line b j x ≤ line b t x := by
  induction j with
  | zero =>
    have h0 : t=0 := by omega
    subst t
    rfl
  | succ j ih =>
    by_cases eq : t=j+1
    · rw [eq]
    · have htj : t ≤ j := by omega
      apply le_trans ?_ (ih htj)
      apply sub_nonpos.mp
      rw [adjacent]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast slope_mono b j))
        (sub_nonpos.mpr (hx.trans (by exact_mod_cast Nat.add_le_add_right htj 1)))

private theorem local_cell (N : ℕ) (b : ℕ → Bool) (q : ℝ × ℝ) (i : ℕ)
    (hi : i < N) (lo : (i:ℝ) ≤ q.1) (up : q.1 ≤ (i:ℝ)+1) :
    q ∈ body N b ↔ 0 ≤ q.2 ∧ q.2 ≤ (N:ℝ)^2+1 ∧ line b i q.1 ≤ q.2 := by
  constructor
  · intro h
    exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2 i hi⟩
  · rintro ⟨hy,hy',hline⟩
    have h0 : (0:ℝ) ≤ i := by positivity
    refine ⟨h0.trans lo,up.trans (by exact_mod_cast hi),hy,hy',?_⟩
    intro j _
    rcases le_total j i with hji|hij
    · exact (rise b hji lo).trans hline
    · exact (fall b hij up).trans hline

private theorem convex_body (N : ℕ) (b : ℕ → Bool) : Convex ℝ (body N b) := by
  rintro u ⟨ux,ux',uy,uy',ul⟩ v ⟨vx,vx',vy,vy',vl⟩ a c ha hc hac
  have upper (x y z : ℝ) (hx : x ≤ z) (hy : y ≤ z) : a*x+c*y ≤ z := by
    calc
      _ ≤ a*z+c*z := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
      _ = z := by rw [← add_mul,hac,one_mul]
  refine ⟨add_nonneg (mul_nonneg ha ux) (mul_nonneg hc vx),upper _ _ _ ux' vx',
    add_nonneg (mul_nonneg ha uy) (mul_nonneg hc vy),upper _ _ _ uy' vy',?_⟩
  intro j hj
  change line b j (a*u.1+c*v.1) ≤ a*u.2+c*v.2
  calc
    _ = a*line b j u.1+c*line b j v.1 := by
      unfold line
      linear_combination ((slope b j:ℝ)*j-(height b j:ℝ))*hac
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ul j hj) ha) (mul_le_mul_of_nonneg_left (vl j hj) hc)

private theorem int_points (N : ℕ) (b : ℕ → Bool) (p : ℤ × ℤ) :
    ((p.1:ℝ),(p.2:ℝ)) ∈ body N b ↔ ∃ a ∈ points N b, (a.1:ℤ)=p.1 ∧ (a.2:ℤ)=p.2 := by
  classical
  constructor
  · intro h
    have ⟨hx,hx',hy,hy',_⟩ := h
    dsimp at hx hx' hy hy'
    have x : 0 ≤ p.1 := by exact_mod_cast hx
    have y : 0 ≤ p.2 := by exact_mod_cast hy
    have x' : p.1 ≤ N := by exact_mod_cast hx'
    have y' : p.2 ≤ (N:ℤ)^2+1 := by exact_mod_cast hy'
    refine ⟨(p.1.toNat,p.2.toNat),Finset.mem_filter.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg x,Int.toNat_of_nonneg y⟩
    · simp only [mem_product,mem_range]
      exact ⟨by omega,by exact_mod_cast (show (p.2.toNat:ℤ) < (N:ℤ)^2+2 by rw [Int.toNat_of_nonneg y]; omega)⟩
    · have ex : (p.1.toNat:ℝ)=(p.1:ℝ) := by exact_mod_cast Int.toNat_of_nonneg x
      have ey : (p.2.toNat:ℝ)=(p.2:ℝ) := by exact_mod_cast Int.toNat_of_nonneg y
      simpa only [ex,ey] using h
  · rintro ⟨a,ha,hx,hy⟩
    have h := (mem_filter.mp ha).2
    simpa only [← hx,← hy,Int.cast_natCast] using h

private theorem at_integer (b : ℕ → Bool) (N t y : ℕ) (hN : 0 < N) :
    (t,y) ∈ points N b ↔ t ≤ N ∧ y ≤ N^2+1 ∧ height b t ≤ (y:ℤ) := by
  classical
  by_cases ht : t ≤ N
  · let i := min t (N-1)
    have hi : i < N := by dsimp [i]; omega
    have hti : i ≤ t := min_le_left _ _
    have hit : t ≤ i+1 := by dsimp [i]; omega
    have value (s j : ℕ) (h : s=j ∨ s=j+1) : line b j (s:ℝ) = height b s := by
      rcases h with rfl | rfl <;> simp [line,slope]
    have line_value := value t i (by omega)
    have hloc := local_cell N b ((t:ℝ),(y:ℝ)) i hi (by dsimp; exact_mod_cast hti) (by dsimp; exact_mod_cast hit)
    simp only [points,mem_filter,mem_product,mem_range,hloc,line_value]
    constructor
    · rintro ⟨⟨_,hY⟩,_,_,hH⟩
      exact ⟨ht,by omega,by exact_mod_cast hH⟩
    · rintro ⟨_,hY,hH⟩
      exact ⟨⟨by omega,by omega⟩,by positivity,by exact_mod_cast hY,by exact_mod_cast hH⟩
  · simp [points,mem_filter,ht,show ¬t < N+1 by omega]

private theorem baseline (N : ℕ) (hN : 0 < N) :
    6*(points N (fun _ => false)).card + N*(N+1)*(2*N+1) = 6*(N+1)*(N^2+2) := by
  classical
  let P := points N (fun _ => false)
  have fiber (i : ℕ) (hi : i ∈ range (N+1)) :
      (P.filter fun q => q.1=i).card + i^2 = N^2+2 := by
    have hle : i ≤ N := by simpa using hi
    have hpow : i^2 ≤ N^2 := Nat.pow_le_pow_left hle _
    have eq : (P.filter fun q => q.1=i) = (Icc (i^2) (N^2+1)).image (fun y => (i,y)) := by
      ext ⟨t,y⟩
      simp only [P,mem_filter,at_integer _ _ _ _ hN,mem_image,mem_Icc,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hy,hl⟩,rfl⟩
        simp [height] at hl
        exact ⟨y,⟨by exact_mod_cast hl,hy⟩,rfl,rfl⟩
      · rintro ⟨j,⟨hl,hy⟩,rfl,rfl⟩
        exact ⟨⟨hle,hy,by simp [height]; exact_mod_cast hl⟩,rfl⟩
    rw [eq,card_image_of_injective _ (fun a b h => congrArg Prod.snd h),Nat.card_Icc]
    omega
  have fig : P.card = ∑ i ∈ range (N+1), (P.filter fun q => q.1=i).card := by
    apply card_eq_sum_card_fiberwise
    intro q hq
    have ht := ((at_integer _ _ _ _ hN).mp hq).1
    simpa using ht
  have grouped : P.card + ∑ i ∈ range (N+1), i^2 = (N+1)*(N^2+2) := by
    rw [fig,← sum_add_distrib,sum_congr rfl fiber]
    simp
  have squares (n : ℕ) : 6 * (∑ i ∈ range (n+1), i^2) = n*(n+1)*(2*n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, Nat.mul_add,ih]; ring
  change 6*P.card + _ = _
  rw [← squares N, ← Nat.mul_add, grouped]
  ring

private theorem removed_count (N : ℕ) (hN : 0 < N) (b : ℕ → Bool) :
    (points N b).card + ((range (N+1)).filter (fun i => b i)).card =
      (points N (fun _ => false)).card := by
  classical
  let P := points N b
  let B := points N (fun _ => false)
  let T := (range (N+1)).filter (fun i => b i)
  have sub : P⊆B := by
    rintro ⟨i,y⟩ hp
    obtain ⟨hi,hy,hv⟩ := (at_integer b N i y hN).mp hp
    apply (at_integer _ N i y hN).mpr
    refine ⟨hi,hy,?_⟩
    cases h : b i <;> simp [height,h] at hv ⊢ <;> omega
  have diff : B \ P = T.image (fun i => (i,i^2)) := by
    ext ⟨i,y⟩
    simp only [B,P,T,mem_sdiff,at_integer _ _ _ _ hN,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨hi,hy,hl⟩,bad⟩
      have hn : ¬height b i ≤ (y:ℤ) := fun e => bad ⟨hi,hy,e⟩
      cases hb : b i
      · simp [height,hb] at hn hl
        omega
      · refine ⟨i,⟨by omega,hb⟩,?_⟩
        simp [height,hb] at hl hn
        congr 1
        exact_mod_cast (show (i:ℤ)^2=(y:ℤ) by omega)
    · rintro ⟨j,⟨hj,hb⟩,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have hy : j^2 ≤ N^2+1 := by nlinarith [Nat.pow_le_pow_left (show j ≤ N by omega) 2]
      simp [height,hb,hy,show j ≤ N by omega]
  have cards := card_sdiff_add_card_eq_card sub
  rw [diff,card_image_of_injective _ (fun i j h => congrArg Prod.fst h)] at cards
  exact Nat.add_comm _ _ |>.trans cards

private theorem bits_bijective (k : ℕ) :
    Function.Bijective (fun t : Fin (2^k) => bits k t.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro i j eq
  have he : (⟨i⟩ : BitVec k) = ⟨j⟩ := by
    exact BitVec.eq_of_getLsbD_eq (fun l hl => congrFun eq ⟨l,hl⟩)
  exact congrArg BitVec.toFin he

private theorem tags_count {k : ℕ} (f : Formula k) :
    ((range (2^k+1)).filter (fun i => tag f i)).card = satCount f := by
  classical
  have hbound (i : ℕ) (hi : tag f i=true) : i < 2^k := by
    by_contra h
    simp [tag,h] at hi
  let source := (range (2^k+1)).filter (fun i => tag f i)
  let idx (i : ℕ) (hi : i∈source) : Fin (2^k) := ⟨i,hbound i (mem_filter.mp hi).2⟩
  apply card_bij (fun i hi => bits k (idx i hi).val)
  · intro i hi
    have htag := (mem_filter.mp hi).2
    simpa [satCount,idx,tag,hbound i htag] using htag
  · intro i hi j hj h
    exact congrArg Fin.val ((bits_bijective k).1 (show bits k (idx i hi).val=bits k (idx j hj).val from h))
  · intro z hz
    obtain ⟨i,hi⟩ := (bits_bijective k).2 z
    have hs : i.val∈ source := by
      simp [source,tag,i.isLt,show i.val < 2^k+1 by omega,hi,(mem_filter.mp hz).2]
    exact ⟨i.val,hs,hi⟩

end OMA.S_mo_368509

open OMA.S_mo_368509 in
theorem OMA.solution : type_of% @OMA.S_mo_368509.main := by
  refine ⟨convex_body,local_cell,int_points,baseline,fun {k} f => ?_⟩
  simpa only [tags_count] using removed_count (2^k) (by positivity) (tag f)
