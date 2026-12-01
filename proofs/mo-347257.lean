import OMAStatements.S_mo_347257
import Mathlib

open OMA.S_mo_347257

private theorem count_words {r : ℕ} (m k n : ℕ) (c : State r) :
    (∑ w : Fin n → Fin r, if qualified m (fun j => c j + hits w j) < k then 1 else 0) = ways k m n c := by
  induction n generalizing c with
  | zero => simp [hits, ways]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin r)
    let f := fun w : Fin (n+1) → Fin r => if qualified m (fun j => c j + hits w j) < k then 1 else 0
    change (∑ w, f w) = _
    rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
    change (∑ i, ∑ w, f (e (i,w))) = ∑ i, ways k m n (step m c i)
    apply Finset.sum_congr rfl
    intro i _
    rw [← ih]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [f]
    have H : qualified m (fun j => c j + hits (e (i,w)) j) = qualified m (fun j => step m c i j + hits w j) := by
      unfold qualified
      congr 1
      apply Finset.filter_congr
      intro j _
      have hj : hits (e (i,w)) j = (if i = j then 1 else 0) + hits w j := by
        unfold hits
        rw [Fin.sum_univ_succ]
        simp [e, Fin.consEquiv]
      change m ≤ c j + hits (e (i,w)) j ↔ m ≤ step m c i j + hits w j
      rw [hj]
      unfold step
      omega
    rw [H]

theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m _ _ _ _ n
  rw [Finset.card_filter]
  have h := count_words (r := r) m k n (fun _ => 0)
  simp only [Nat.zero_add] at h
  rw [h]
