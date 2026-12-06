import OMAReductions.R_oeis_a256555_R1
import Mathlib

open OMA.S_oeis_a256555

def isP (p : ℕ) : Bool := decide (2 ≤ p) && (List.range 56).all (fun d => d < 2 || p ≤ d || p % d != 0)

lemma isP_prime {p : ℕ} (hp : p < 3136) (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hmp hd => ?_⟩
  have hm56 : m < 56 := by
    by_contra hc
    have : 56 * 56 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have := Nat.sqrt_le' p
    nlinarith
  have hsl := Nat.sqrt_lt_self (show 1 < p by omega)
  have := h m hm56
  rcases this with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hd)

def Sfin (m : ℕ) : List ℕ := (((List.range (m * 101)).filter isP).map (· / m))

def chk : Bool := (List.range' 3 28).all fun m => let S := Sfin m
  (List.range' 1 100).all fun n => (List.range (n + 1)).any fun u =>
    (u != n - u) && S.contains u && S.contains (n - u)

lemma chk_true : chk = true := by decide +kernel

lemma mem_S {m u : ℕ} (hm : m ≤ 30) (h : u ∈ Sfin m) : u ∈ S m := by
  simp only [Sfin, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := h
  exact ⟨p, isP_prime (by nlinarith) hp2, rfl⟩

theorem OMA.solution : OMA.R_oeis_a256555_R1.H1 := by
  intro m hm2 hm30 n hn hn100
  have h := chk_true
  unfold chk at h
  rw [List.all_eq_true] at h
  have h1 := h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [List.any_eq_true] at h2
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.contains_iff_mem, decide_eq_true_eq] at h2
  obtain ⟨u, hu, ⟨hne, hu1⟩, hu2⟩ := h2
  exact ⟨u, n - u, mem_S hm30 hu1, mem_S hm30 hu2, hne, by omega⟩
