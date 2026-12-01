import OMAStatements.S_mo_447093
import Mathlib

open OMA.S_mo_447093

private def lab {n : ℕ} (p : V n → V n) (hp : ∀ v, v ≠ 0 → p v < v)
    (b : V n → Bool) (v : V n) : V n :=
  if h : v = 0 then v else if b (p v) then lab p hp b (p v) else v
termination_by v.val
decreasing_by exact hp v h

private theorem lab_le {n : ℕ} (p : V n → V n) (hp : ∀ v, v ≠ 0 → p v < v)
    (b : V n → Bool) (v : V n) : lab p hp b v ≤ v := by
  rw [lab]
  split
  · rfl
  · rename_i h
    split
    · exact (lab_le p hp b (p v)).trans (hp v h).le
    · rfl
termination_by v.val
decreasing_by exact hp v (by assumption)

private theorem same {n : ℕ} (p : V n → V n) (hp : ∀ v, v ≠ 0 → p v < v)
    (b : V n → Bool) (v : V n) (h : v ≠ 0) :
    lab p hp b v = lab p hp b (p v) ↔ b (p v) = true := by
  have hh := (lab_le p hp b (p v)).trans_lt (hp v h)
  conv_lhs => lhs; rw [lab]
  cases hb : b (p v) <;> simp [h, hb, hh.ne']

private theorem cmem {n : ℕ} {p : V n → V n} {u v} : v ∈ children p u ↔ v ≠ 0 ∧ p v = u := by simp [children]

private def part {n : ℕ} (p : V n → V n) (hp : ∀ v, v ≠ 0 → p v < v) (b : V n → Bool) : OMA.S_mo_447093.Partition p where
  label := lab p hp b
  above := lab_le p hp b
  connected v := by
    conv => lhs; lhs; rw [lab]
    by_cases h : v = 0
    · simp [h]
    · cases hb : b (p v) <;> simp [h, hb, same p hp b v h]
  full u v hv w hw := by
    obtain ⟨hv, ev⟩ := cmem.mp hv
    obtain ⟨hw, ew⟩ := cmem.mp hw
    have a := same p hp b v hv
    have c := same p hp b w hw
    rw [ev] at a
    rw [ew] at c
    exact a.trans c.symm

private theorem fmem {n : ℕ} {p : V n → V n} {u} : u ∈ forks p ↔ (children p u).Nonempty := by simp [forks]

private noncomputable def bits {n : ℕ} {p : V n → V n} (d : OMA.S_mo_447093.Partition p) (u : forks p) : Bool :=
  decide (d.label (fmem.mp u.property).choose = d.label u.val)

private theorem bits_spec {n : ℕ} {p : V n → V n} (d : OMA.S_mo_447093.Partition p) {v u} (hv : v ∈ children p u) :
    bits d ⟨u, fmem.mpr ⟨v,hv⟩⟩ = true ↔ d.label v = d.label u := by
  simp only [bits, decide_eq_true_eq]
  exact d.full _ _ (Exists.choose_spec _) _ hv

private def extBits {n : ℕ} {p : V n → V n} (b : forks p → Bool) (u : V n) :=
  if h : u ∈ forks p then b ⟨u,h⟩ else false

private theorem recover {n : ℕ} {p : V n → V n} (hp : ∀ v, v ≠ 0 → p v < v) (d : OMA.S_mo_447093.Partition p) (v : V n) : lab p hp (extBits (bits d)) v = d.label v := by
  rw [lab]
  split
  · rename_i h
    subst v
    exact le_antisymm (Fin.zero_le _) (d.above _)
  · rename_i h
    have hv : v ∈ children p (p v) := cmem.mpr ⟨h, rfl⟩
    have hf := fmem.mpr ⟨v,hv⟩
    simp only [extBits, dif_pos hf]
    split
    · rename_i hb
      rw [recover hp d (p v)]
      exact ((bits_spec d hv).mp hb).symm
    · rename_i hb
      exact ((d.connected v).resolve_right (fun e => hb ((bits_spec d hv).mpr e))).symm
termination_by v.val
decreasing_by exact hp v (by assumption)

private theorem eqpart {n} {p : V n → V n} (a b : OMA.S_mo_447093.Partition p) (h : a.label = b.label) : a = b := by
  cases a
  cases b
  congr

theorem OMA.solution : type_of% @OMA.S_mo_447093.main := by
  intro n p _ hp _
  classical
  let e : OMA.S_mo_447093.Partition p ≃ (forks p → Bool) :=
    { toFun := bits
      invFun := fun b => part p hp (extBits b)
      left_inv := fun d => eqpart _ _ (funext (recover hp d))
      right_inv := by
        intro b
        funext u
        obtain ⟨v,hv⟩ := fmem.mp u.property
        apply Bool.eq_iff_iff.mpr
        rw [bits_spec (part p hp (extBits b)) hv]
        obtain ⟨h,ev⟩ := cmem.mp hv
        simpa [part, ev, extBits, u.property] using same p hp (extBits b) v h }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp
