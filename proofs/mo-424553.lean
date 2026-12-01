import OMAStatements.S_mo_424553
import Mathlib
open Finset Filter Real OMA.S_mo_424553
private lemma countBound {k n t : ℕ} (H : Finset (Fin n)) : ((univ : Finset (Fin k → Fin n)).filter (fun f => t ≤ (univ.filter (fun i => f i ∈ H)).card)).card ≤ k^t * (H.card^t * n^(k-t)) := by
 classical
 let U := (univ : Finset (Fin k)).powersetCard t
 let B (s : Finset (Fin k)) := Fintype.piFinset (fun i => if i ∈ s then H else univ)
 calc
  _ ≤ (U.biUnion B).card := card_le_card (by
    intro f hf
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩, Fintype.mem_piFinset.mpr (by intro i; by_cases hi : i ∈ s <;> simp [hi, show i ∈ s → f i ∈ H from fun h => (mem_filter.mp (hs h)).2])⟩)
  _ ≤ _ := card_biUnion_le
  _ = U.card * (H.card^t * n^(k-t)) := by
    apply sum_const_nat; intro s hs
    have hc := (mem_powersetCard.mp hs).2
    simp only [B,Fintype.card_piFinset,apply_ite card,card_univ,Fintype.card_fin,prod_ite,prod_const]
    simp [hc, ← compl_eq_univ_sdiff, Finset.filter_not,card_compl]
  _ ≤ _ := by gcongr; simpa [U] using Nat.choose_le_pow k t
private noncomputable def emp {k n : ℕ} (hk : 0 < k) (f : Fin k → Fin n) : Dist n := by
 classical
 refine ⟨fun j => ((univ.filter (fun i => f i = j)).card : ℝ) / k, fun _ => by positivity, ?_⟩
 rw [← sum_div]; have h := sum_fiberwise univ f (fun _ => (1 : ℝ)); simp at h; rw [h]; field_simp
private noncomputable def heavy {n : ℕ} (k : ℕ) (q : Dist n) : Finset (Fin n) := univ.filter (fun j => 1 ≤ q.val j * k^2)
private lemma hcard {k n : ℕ} (q : Dist n) : (heavy k q).card ≤ k^2 := by
 classical
 let H := heavy k q
 have hh : ∀ j ∈ H, 1 ≤ q.val j * k^2 := fun j hj => (mem_filter.mp hj).2
 have h : (H.card : ℝ) ≤ ∑ j ∈ H, q.val j * k^2 := by simpa using sum_le_sum hh
 rw [← sum_mul] at h
 have h' : ∑ j ∈ H, q.val j ≤ 1 := by
  calc
   _ ≤ ∑ j, q.val j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => q.prop.1 j)
   _ = 1 := q.prop.2
 exact_mod_cast h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg (k:ℝ))] : _ ≤ (k:ℝ)^2)
private lemma hits {k n t : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 < L) (hkt : ((t:ℝ)+1)*L ≤ k) (f : Fin k → Fin n) (q : Dist n) (hv : tv (emp hk f) q ≤ 1-1/L) : t ≤ (univ.filter (fun i => f i ∈ heavy k q)).card := by
 classical
 let p := emp hk f
 let H := heavy k q
 let S := univ.image f
 let A := fun j => min (p.val j) (q.val j)
 have hn : ∑ j, A j ≥ 1/L := by
  have h : ∑ j, |p.val j-q.val j| = ∑ j, (p.val j+q.val j-2*A j) := by
   apply sum_congr rfl; intro j _; dsimp [A]; rw [abs_sub_comm]; rcases le_total (p.val j) (q.val j) with h|h <;> simp [h,abs_of_nonneg,abs_of_nonpos,sub_nonneg.mpr,sub_nonpos.mpr] <;> ring
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,p.prop.2,q.prop.2] at h
  change (∑ j, |p.val j-q.val j|)/2 ≤ _ at hv; linarith
 have hb : ∑ j ∈ H, A j ≤ ((univ.filter (fun i => f i ∈ H)).card : ℝ)/k := by
  calc
   _ ≤ ∑ j ∈ H, p.val j := sum_le_sum (fun _ _ => min_le_left ..)
   _ = _ := by change (∑ j ∈ H, _ / _) = _; rw [← sum_div]; congr 1; simpa using sum_fiberwise_eq_sum_filter univ H f (fun _ => (1:ℝ))
 have hlight : ∑ j ∈ Hᶜ, A j ≤ S.card * (1/(k:ℝ)^2) := by
  calc
   _ ≤ ∑ j ∈ Hᶜ, if j ∈ S then 1/(k:ℝ)^2 else 0 := by
    apply sum_le_sum; intro j hj
    have hnH : ¬1 ≤ q.val j * k^2 := by simpa [H,heavy] using hj
    split_ifs with hs
    · exact (min_le_right ..).trans ((le_div_iff₀ (by positivity)).mpr (le_of_lt (lt_of_not_ge hnH)))
    · have he : univ.filter (fun i => f i = j) = ∅ := by ext i; simp_all [S]
      exact (min_le_left ..).trans (by simp [p,emp,he])
   _ ≤ ∑ j, if j ∈ S then 1/(k:ℝ)^2 else 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
   _ = _ := by rw [← sum_filter]; simp
 have hs : (S.card : ℝ) ≤ k := by exact_mod_cast (card_image_le.trans_eq (by simp) : S.card ≤ k)
 have hsum := sum_add_sum_compl H A
 have hpos : (0:ℝ) < k := by exact_mod_cast hk
 have h1 : (S.card : ℝ)*(1/(k:ℝ)^2) ≤ 1/k := by rw [mul_one_div,div_le_div_iff₀ (by positivity) hpos]; nlinarith [mul_le_mul_of_nonneg_right hs hpos.le]
 have h2 : 1/L ≤ (((univ.filter (fun i => f i ∈ H)).card : ℝ)+1)/k := by rw [add_div]; linarith
 have h3 := (div_le_div_iff₀ hL hpos).mp h2
 exact_mod_cast (by nlinarith : (t:ℝ) ≤ (univ.filter (fun i => f i ∈ H)).card)
private lemma params (a : ℝ) (ha : 0 < a) (t : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ t ≤ k ∧ 0 < log n ^ a ∧ ((t:ℝ)+1)*log n ^ a ≤ k ∧ k^6 ≤ n := by
 have hlim := ((isLittleO_log_rpow_rpow_atTop a (by norm_num : (0:ℝ) < 1/6)).const_mul_left ((t:ℝ)+2)).eventuallyLE
 have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlim
 have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (1:ℝ))
 filter_upwards [hn,hl] with n hn hl
 change 1 ≤ log n at hl
 let L := log n ^ a
 have hL : 1 ≤ L := one_le_rpow hl ha.le
 let k := ⌈((t:ℝ)+1)*L⌉₊
 have hk : ((t:ℝ)+1)*L ≤ k := Nat.le_ceil _
 have ht : (t:ℝ)+1 ≤ k := le_trans (by nlinarith [mul_nonneg (show (0:ℝ) ≤ t+1 by positivity) (sub_nonneg.mpr hL)]) hk
 have hk' : (k:ℝ) ≤ ((t:ℝ)+2)*L := by have h := Nat.ceil_lt_add_one (show 0 ≤ ((t:ℝ)+1)*L by positivity); change (k:ℝ) < _ at h; linarith
 change ‖((t:ℝ)+2)*L‖ ≤ ‖(n:ℝ)^(1/6:ℝ)‖ at hn
 rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at hn
 have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k) (hk'.trans hn) 6
 rw [← rpow_natCast ((n:ℝ)^(1/6:ℝ)), ← rpow_mul (by positivity)] at hp
 norm_num at hp
 refine ⟨k, ?_, ?_, lt_of_lt_of_le zero_lt_one hL, hk, ?_⟩
 · exact_mod_cast (by linarith : (0:ℝ) < k)
 · exact_mod_cast (by linarith : (t:ℝ) ≤ k)
 · exact_mod_cast hp
private lemma numeric {k n d t : ℕ} (ht : t=2*(d+1)) (htk : t≤k) (hn : 1<n) (hp : k^6≤n) : n^d * (k^t * ((k^2)^t * n^(k-t))) < n^k := by
 have he : k^t * (k^2)^t = (k^6)^(d+1) := by rw [← mul_pow, ← pow_mul]; rw [show k*k^2 = k^3 by ring, ← pow_mul]; congr 1; omega
 calc
  _ = n^d * (k^t * (k^2)^t) * n^(k-t) := by ring
  _ ≤ n^d * n^(d+1) * n^(k-t) := by rw [he]; gcongr
  _ = n^(d+(d+1)+(k-t)) := by simp only [pow_add]
  _ < _ := Nat.pow_lt_pow_right hn (by omega)
theorem OMA.solution : type_of% @OMA.S_mo_424553.main := by
 classical
 intro a ha d
 let t := 2*(d+1)
 filter_upwards [params a ha t,eventually_ge_atTop 2] with n h hn
 obtain ⟨k,hk,htk,hL,hkt,hp⟩ := h
 intro C hC
 let B (q : Dist n) := (univ : Finset (Fin k → Fin n)).filter (fun f => t ≤ (univ.filter (fun i => f i ∈ heavy k q)).card)
 have hsub : univ ⊆ C.biUnion B := by
  intro f _; obtain ⟨q,hq,hv⟩ := hC (emp hk f); exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_univ _,hits hk hL hkt f q hv⟩⟩
 have hc : n^k ≤ C.card * (k^t * ((k^2)^t * n^(k-t))) := calc
  _ = (univ : Finset (Fin k → Fin n)).card := by simp
  _ ≤ _ := card_le_card hsub
  _ ≤ _ := card_biUnion_le
  _ ≤ _ := by
   rw [← sum_const_nat (s := C) (f := fun _ => k^t * ((k^2)^t * n^(k-t))) (fun _ _ => rfl)]
   apply sum_le_sum; intro q _; apply (countBound (heavy k q)).trans; gcongr; exact hcard q
 by_contra! h
 exact (not_lt_of_ge (hc.trans (Nat.mul_le_mul_right _ h))) (numeric rfl htk (by omega) hp)
