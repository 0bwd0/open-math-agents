import OMAStatements.S_mo_361215
import Mathlib

namespace OMA.W261P

def E (n : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) n).getD ∅

theorem E_surj (A : Finset ℕ) : ∃ n, E n = A :=
  ⟨Encodable.encode A, by simp [E, Encodable.encodek]⟩

def S (b k : ℕ) : ℕ := (E k).sum id + b + 1

def M (b n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), S b k

def fresh (a b n : ℕ) : Finset ℕ := (Finset.range (b - a)).image (fun j => M b n + j)

def blk (a b n : ℕ) : Finset ℕ := E n ∪ fresh a b n

def ch (a b : ℕ) : ℕ → Prop
  | n => (E n).card = a ∧ ∀ k : Fin n, ch a b k.val → ¬ (E n ⊆ blk a b k.val)
termination_by n => n
decreasing_by exact k.2

theorem ch_iff (a b n : ℕ) : ch a b n ↔
    ((E n).card = a ∧ ∀ k : Fin n, ch a b k.val → ¬ (E n ⊆ blk a b k.val)) := by
  rw [ch]

theorem M_mono (b : ℕ) {k n : ℕ} (h : k ≤ n) : M b k ≤ M b n := by
  unfold M
  apply Finset.sum_le_sum_of_subset
  intro x; simp; omega

theorem E_lt_S (b k x : ℕ) (hx : x ∈ E k) : x < S b k := by
  have : x ≤ (E k).sum id := Finset.single_le_sum (f := id) (by intros; simp) hx
  unfold S; omega

theorem S_le_M (b k n : ℕ) (h : k ≤ n) : S b k ≤ M b n := by
  unfold M
  exact Finset.single_le_sum (f := S b) (by intros; simp) (by simp; omega)

theorem E_lt_M (b k n x : ℕ) (h : k ≤ n) (hx : x ∈ E k) : x < M b n :=
  lt_of_lt_of_le (E_lt_S b k x hx) (S_le_M b k n h)

theorem M_succ (b n : ℕ) : M b (n + 1) = M b n + S b (n + 1) := by
  unfold M; rw [Finset.sum_range_succ]

theorem blk_lt_M (a b k m x : ℕ) (h : k < m) (hx : x ∈ blk a b k) : x < M b m := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact E_lt_M b k m x h.le hx
  · simp only [fresh, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have h1 := M_succ b k
    have h2 := M_mono b (show k + 1 ≤ m by omega)
    have h3 : b < S b (k + 1) := by unfold S; omega
    omega

theorem mem_E_of (a b m x : ℕ) (hx : x ∈ blk a b m) (hlt : x < M b m) : x ∈ E m := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hx
  · simp only [fresh, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    omega

theorem key (a b k m : ℕ) (A : Finset ℕ) (hm : ch a b m) (hk : ch a b k) (hkm : k < m)
    (hA : A.card = a) (h1 : A ⊆ blk a b k) (h2 : A ⊆ blk a b m) : False := by
  have hsub : A ⊆ E m := fun x hx => mem_E_of a b m x (h2 hx) (blk_lt_M a b k m x hkm (h1 hx))
  rw [ch_iff] at hm
  have heq : A = E m := Finset.eq_of_subset_of_card_le hsub (by rw [hm.1, hA])
  exact hm.2 ⟨k, hkm⟩ hk (heq ▸ h1)

theorem card_blk (a b n : ℕ) (hab : a < b) (h : ch a b n) : (blk a b n).card = b := by
  rw [ch_iff] at h
  unfold blk
  rw [Finset.card_union_of_disjoint]
  · rw [h.1, fresh, Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have := E_lt_M b n n x le_rfl hx
    simp only [fresh, Finset.mem_image, Finset.mem_range] at hx'
    obtain ⟨j, hj, rfl⟩ := hx'
    omega

end OMA.W261P

open OMA.W261P in
theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b _ hab
  refine ⟨{Y | ∃ n, ch a b n ∧ Y = blk a b n}, ?_, ?_⟩
  · rintro Y ⟨n, hn, rfl⟩
    exact card_blk a b n hab hn
  · intro A hA
    obtain ⟨n, rfl⟩ := E_surj A
    have hex : ∃ n', ch a b n' ∧ E n ⊆ blk a b n' := by
      by_cases hn : ch a b n
      · exact ⟨n, hn, Finset.subset_union_left⟩
      · have hn' := hn
        rw [ch_iff] at hn'
        push Not at hn'
        obtain ⟨k, hk, hsub⟩ := hn' hA
        exact ⟨k.val, hk, hsub⟩
    obtain ⟨n', hn', hsub⟩ := hex
    refine ⟨blk a b n', ⟨⟨n', hn', rfl⟩, hsub⟩, ?_⟩
    rintro Y ⟨⟨m, hm, rfl⟩, hsub'⟩
    rcases lt_trichotomy m n' with h | h | h
    · exact (key a b m n' (E n) hn' hm h hA hsub' hsub).elim
    · rw [h]
    · exact (key a b n' m (E n) hm hn' h hA hsub hsub').elim
