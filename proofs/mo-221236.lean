import OMAStatements.S_mo_221236
import Mathlib
open Cardinal Set
theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  classical
  intro A hi hc htests
  let I := Sigma A
  have hinf : ℵ₀ ≤ #I := hi.le
  have hub : #(I → ℕ) ≤ 2 ^ #I := by
    rw [mk_arrow]; simp only [lift_id, mk_nat]
    calc ℵ₀ ^ #I ≤ (2 ^ ℵ₀) ^ #I := power_le_power_right (le_of_lt (cantor _))
         _ = 2 ^ #I := by rw [← power_mul, aleph0_mul_eq hinf]
  apply le_antisymm ((Order.cof_le_cardinalMk _).trans hub)
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (I → ℕ)
  rw [← hcard, ← mk_set]
  let e : (Σ n, (Set (A n) → ℕ)) ↪ I := Classical.choice htests
  let ev (X : Set I) (n : ℕ) : Set (A n) := Sigma.mk n ⁻¹' X
  let test (X : Set I) := Function.extend e (fun q => q.2 (ev X q.1)) (fun _ => 0)
  choose g hg hle using fun X => hs (test X)
  let b (X : Set I) : s := ⟨g X, hg X⟩
  let R (v : s) (n : ℕ) := (fun X => ev X n) '' {X | b X = v}
  have hf (v : s) (n : ℕ) : (R v n).Finite := by
    by_contra hn
    let j : ℕ ↪ R v n := Set.Infinite.natEmbedding _ hn
    let k : ℕ ↪ Set (A n) := j.trans (Function.Embedding.subtype _)
    let t := Function.extend k id (fun _ => 0)
    let m := v.val (e ⟨n,t⟩) + 1
    obtain ⟨X,hX,hEv⟩ := (j m).property
    change ev X n = k m at hEv
    have hv : g X = v.val := congrArg Subtype.val (show b X = v from hX)
    have h := hle X (e ⟨n,t⟩)
    change Function.extend e _ _ (e ⟨n,t⟩) ≤ g X _ at h
    rw [e.injective.extend_apply, hv] at h
    change t (ev X n) ≤ _ at h
    rw [hEv] at h
    change Function.extend k id _ (k m) ≤ _ at h
    rw [k.injective.extend_apply] at h
    exact (Nat.not_succ_le_self _) h
  let code (v : s) (n : ℕ) (u : Set (A n)) : ℕ := if h : u ∈ R v n then @Encodable.encode _ (hf v n).countable.toEncodable ⟨u,h⟩ else 0
  have hcInj (v : s) (n : ℕ) : InjOn (code v n) (R v n) := by
    intro u hu w hw hh
    simp only [code, dif_pos hu, dif_pos hw] at hh
    let := (hf v n).countable.toEncodable
    exact congrArg Subtype.val (Encodable.encode_injective hh)
  let F (X : Set I) : s × (ℕ → ℕ) := (b X, fun n => code (b X) n (ev X n))
  have hF : Function.Injective F := by
    intro X Y h
    have hb : b X = b Y := congrArg Prod.fst h
    have he (n : ℕ) : ev X n = ev Y n := by
      have hh : code (b X) n (ev X n) = code (b Y) n (ev Y n) := congrFun (congrArg Prod.snd h) n
      rw [hb] at hh
      exact hcInj _ n ⟨X,hb,rfl⟩ ⟨Y,rfl,rfl⟩ hh
    ext ⟨n,a⟩; exact Set.ext_iff.mp (he n) a
  have hsInf : #I < #s := by
    by_contra! hh
    let l : s ↪ I := Classical.choice hh
    let d := Function.extend l (fun v : s => v.val (l v) + 1) (fun _ => 0)
    obtain ⟨v,hv,hd⟩ := hs d
    have hh' := hd (l ⟨v,hv⟩)
    change Function.extend l _ _ (l ⟨v,hv⟩) ≤ _ at hh'
    rw [l.injective.extend_apply] at hh'
    exact Nat.not_succ_le_self _ hh'
  calc #(Set I) ≤ #(s × (ℕ → ℕ)) := mk_le_of_injective hF
       _ = #s := by simp only [mk_prod, lift_id]; exact mul_eq_left (hinf.trans hsInf.le) (hc.trans hsInf.le) (mk_ne_zero_iff.mpr inferInstance)
