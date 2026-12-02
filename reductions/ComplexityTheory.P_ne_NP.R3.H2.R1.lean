import OMAReductions.R_ComplexityTheory_P_ne_NP_R3

-- Credit: @NotoriousPyro

/-!
# Gap-MCSP solver from anti-checkers and succinct consistency

Oliveira, Pich and Santhanam, Theory of Computing 17 (11), 2021,
Lemma 4.1 and Sections 4.1–4.2. The proof uses the same fixed B₂ model
and exact reciprocal parameters as the parent reduction.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1

open ComplexityTheory

/-- Small shared multi-output circuits produce anti-checker addresses. -/
private theorem sq_le_pow_two (m : ℕ) (h : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have ih' := ih hm
      have hStep : (m+1)*(m+1) ≤ 2*(m*m) := by
        have hMono : m * 4 ≤ m * m := Nat.mul_le_mul_left m hm
        nlinarith
      rw [pow_succ]
      omega
    · have : m = 3 := by omega
      subst m
      decide

private theorem sample_bound (q m : ℕ) (hm : max (q+2) 4 ≤ m) :
    let n := q*m
    let s := 2^m / (10*n)
    let t := 2^(10*m)
    n+s+t+3+t*(n+1)+1 ≤ 2^(12*m) := by
  dsimp only
  let n := q*m
  let s := 2^m / (10*n)
  let t := 2^(10*m)
  change n+s+t+3+t*(n+1)+1 ≤ _
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hq : q+2 ≤ m := le_trans (le_max_left _ _) hm
  have hn : n+2 ≤ 2^m := by
    have hmul : (q+2)*m ≤ m*m := Nat.mul_le_mul_right m hq
    dsimp [n]
    calc
      q*m+2 ≤ (q+2)*m := by rw [Nat.add_mul]; omega
      _ ≤ m*m := hmul
      _ ≤ 2^m := sq_le_pow_two m hm4
  have hs : s ≤ 2^m := Nat.div_le_self _ _
  have h4 : 4 ≤ (2 : ℕ)^m := by
    exact (by decide : 4 ≤ (2 : ℕ)^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum : n+s+4 ≤ 2^(11*m) := by
    calc
      n+s+4 ≤ 4*2^m := by omega
      _ = 2^(m+2) := by rw [pow_add]; norm_num; omega
      _ ≤ 2^(11*m) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : t*(n+2) ≤ 2^(11*m) := by
    calc
      t*(n+2) ≤ t*2^m := Nat.mul_le_mul_left t hn
      _ = 2^(11*m) := by dsimp [t]; rw [← pow_add]; congr 1; omega
  calc
    n+s+t+3+t*(n+1)+1 = n+s+4+t*(n+2) := by ring
    _ ≤ 2^(11*m+1) := by rw [pow_succ]; omega
    _ ≤ 2^(12*m) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem gate_bound (q m A d k g v l : ℕ)
    (hm : max (q+2) 4 ≤ m) (hA : A ≤ m)
    (hq : 10*(max k (max 12 (12*d+1))+2) ≤ q)
    (hg : g ≤ 2^(q*m+k*m))
    (hv : v ≤ A*(q*m + 2^m/(10*(q*m)) + 2^(10*m)+3+2^(10*m)*(q*m+1)+1)^d)
    (hl : l ≤ g+v+3*2^(10*m)*(2^(q*m)-1)) : l^10 ≤ 2^(11*(q*m)) := by
  let n := q*m
  let K := max k (max 12 (12*d+1))
  have m1 : 1 ≤ m := by omega
  have kK : k ≤ K := le_max_left _ _
  have twelveK : 12 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have dK : 12*d+1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpow (a b : ℕ) (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
    Nat.pow_le_pow_right (by decide) h
  have hG : g ≤ 2^(n+K*m) :=
    hg.trans (hpow _ _ (Nat.add_le_add_left (Nat.mul_le_mul_right m kK) n))
  have hV : v ≤ 2^(n+K*m) := by
    have hSize := sample_bound q m hm
    change q*m + 2^m/(10*(q*m)) + 2^(10*m)+3+2^(10*m)*(q*m+1)+1 ≤ 2^(12*m) at hSize
    have hp := Nat.pow_le_pow_left hSize d
    have hmSq : m ≤ m*m := by simpa using Nat.mul_le_mul_left m m1
    have ha : A ≤ 2^m := hA.trans (hmSq.trans (sq_le_pow_two m (by omega)))
    refine hv.trans ((Nat.mul_le_mul ha hp).trans ?_)
    rw [← pow_mul, ← pow_add]
    apply hpow
    have := Nat.mul_le_mul_right m dK
    nlinarith
  have hLookup : 3*2^(10*m)*(2^n-1) ≤ 2^(n+K*m) := by
    have h3 : 3 ≤ (2 : ℕ)^(2*m) := (by decide : 3 ≤ (2 : ℕ)^2).trans (hpow _ _ (by omega))
    calc
      3*2^(10*m)*(2^n-1) ≤ 2^(2*m)*2^(10*m)*2^n :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) (Nat.sub_le _ _)
      _ = 2^(n+12*m) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2^(n+K*m) := hpow _ _ (Nat.add_le_add_left (Nat.mul_le_mul_right m twelveK) n)
  have hTotal : l ≤ 2^(n+(K+2)*m) := by
    calc
      l ≤ 3*2^(n+K*m) := by change l ≤ g+v+3*2^(10*m)*(2^n-1) at hl; omega
      _ ≤ 2^(2*m)*2^(n+K*m) :=
        Nat.mul_le_mul_right _ ((by decide : 3 ≤ (2 : ℕ)^2).trans (hpow _ _ (by omega)))
      _ = 2^(n+(K+2)*m) := by rw [← pow_add]; congr 1; ring
  refine (Nat.pow_le_pow_left hTotal 10).trans ?_
  rw [← pow_mul]
  apply hpow
  have hMul := Nat.mul_le_mul_right m hq
  change 10*(K+2)*m ≤ q*m at hMul
  change (q*m+(K+2)*m)*10 ≤ 11*(q*m)
  nlinarith

set_option maxHeartbeats 800000 in
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  let NPPoly := ∀ L : DecisionProblem, L ∈ NP →
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n → run c x = L x
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MultiCircuit) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let addresses := fun (n t : ℕ) (g : MultiCircuit) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    let output := g.2.map (fun j => wires[j]?.getD false)
    (List.range t).map (fun i => List.ofFn (fun a : Fin n => output[i*n+a.val]?.getD false))
  NPPoly → ∃ k q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q ≥ q₀,
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      let n := q*m
      let s := 2^m / (10*n)
      let t := 2^(10*m)
      ∃ g : MultiCircuit, validMulti (2^n) g ∧ g.2.length = t*n ∧
        g.1.length ≤ 2^(n+k*m) ∧
        ∀ table : List Bool, table.length = 2^n → ¬ small n (2^m) table →
          ∀ c : Circuit, valid n c → c.1.length ≤ s →
            ∃ a ∈ addresses n t g table,
              run c a ≠ (table[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false

/-- Pinned NP circuit containment gives succinct sample consistency circuits. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let NPPoly := ∀ L : DecisionProblem, L ∈ NP →
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n → run c x = L x
  NPPoly → ∃ A d : ℕ, ∀ n s t : ℕ, 0 < n → 0 < t →
    ∃ v : Circuit, valid (t*(n+1)) v ∧
      v.1.length ≤ A*(n+s+t+3+t*(n+1)+1)^d ∧
      ∀ samples : List (List Bool × Bool), samples.length = t →
        (∀ sample ∈ samples, sample.1.length = n) →
        (run v (samples.flatMap (fun sample => sample.1 ++ [sample.2])) = true ↔
          ∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧
            ∀ sample ∈ samples, run c sample.1 = sample.2)

/-- Circuit wiring and direct table lookup compose the two circuit interfaces. -/
def H3 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : C) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let MC := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MC) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let addresses := fun (n t : ℕ) (g : MC) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    let output := g.2.map (fun j => wires[j]?.getD false)
    (List.range t).map (fun i => List.ofFn (fun a : Fin n => output[i*n+a.val]?.getD false))
  ∀ n t : ℕ, 0 < n → 0 < t → ∀ (g : MC) (v : C),
    validMulti (2^n) g → g.2.length = t*n → valid (t*(n+1)) v →
    ∃ c : C, valid (2^n) c ∧ c.1.length ≤ g.1.length + v.1.length + 3*t*(2^n-1) ∧
      ∀ table : List Bool, table.length = 2^n →
        run c table = run v ((addresses n t g table).flatMap (fun a =>
          a ++ [(table[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false]))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R3.H2 := by
  intro anti consistency wire np
  obtain ⟨k,q₀,hq₀,antiAt⟩ := anti np
  obtain ⟨A,d,consistencyAt⟩ := consistency np
  let Q := max q₀ (10*(max k (max 12 (12*d+1))+2))
  refine ⟨Q, hq₀.trans (le_max_left _ _), ?_⟩
  intro q hq
  obtain ⟨m₀, hm₀, antiAtM⟩ := antiAt q (le_trans (le_max_left _ _) hq)
  refine ⟨max m₀ (max (max (q+2) 4) A), hm₀.trans (le_max_left _ _), ?_⟩
  intro m hm
  have hAntiM := le_trans (le_max_left _ _) hm
  have hSizeM := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hAM := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hArithmeticQ := le_trans (le_max_right _ _) hq
  let n := q*m
  let s := 2^m / (10*n)
  let t := 2^(10*m)
  have hn : 0 < n := by
    have hqpos : 0 < q := by omega
    have hmpos : 0 < m := by omega
    exact Nat.mul_pos hqpos hmpos
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨g,hgValid,hgOutputs,hgSize,hgAnti⟩ := antiAtM m hAntiM
  obtain ⟨v,hvValid,hvSize,hvCorrect⟩ := consistencyAt n s t hn ht
  obtain ⟨c,hcValid,hcSize,hcCorrect⟩ := wire n t hn ht g v hgValid hgOutputs hvValid
  refine ⟨c,hcValid,gate_bound q m A d k g.1.length v.1.length c.1.length
    hSizeM hAM hArithmeticQ hgSize hvSize hcSize, ?_⟩
  intro table hTable
  let addresses := let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    let output := g.2.map (fun j => wires[j]?.getD false)
    (List.range t).map (fun i => List.ofFn (fun a : Fin n => output[i*n+a.val]?.getD false))
  let label := fun a : List Bool => (table[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false
  let samples := addresses.map (fun a => (a,label a))
  have lengthAddr : addresses.length = t := by simp [addresses]
  have widthAddr (a : List Bool) (ha : a ∈ addresses) : a.length = n := by
    dsimp [addresses] at ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    simp
  have lengthSamples : samples.length = t := by simp [samples, lengthAddr]
  have widthSamples : ∀ sample ∈ samples, (sample : List Bool × Bool).1.length = n := by
    intro sample h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact widthAddr a ha
  have verifier := hvCorrect samples lengthSamples widthSamples
  have correct := hcCorrect table hTable
  rw [List.flatMap_map] at verifier
  constructor
  · rintro ⟨smallCircuit, hsValid, hsSize, hsCorrect⟩
    rw [correct]
    apply verifier.mpr
    refine ⟨smallCircuit, hsValid, hsSize, ?_⟩
    intro sample hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact hsCorrect a (widthAddr a ha)
  · intro hLarge
    rw [correct]
    by_contra hNotFalse
    have truth (b : Bool) (notFalse : b ≠ false) : b = true := by
      cases b with
      | false => exact (notFalse rfl).elim
      | true => rfl
    have hTrue := truth _ hNotFalse
    obtain ⟨candidate, hValid, hSize, hMatches⟩ := verifier.mp hTrue
    obtain ⟨a, ha, hDisagrees⟩ := hgAnti table hTable hLarge candidate hValid hSize
    exact hDisagrees (hMatches (a,label a) (List.mem_map.mpr ⟨a, ha, rfl⟩))

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1
