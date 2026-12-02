import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @NotoriousPyro

/- From GapLookupReduction. -/

/-
# Shared circuit wiring from lookup and insertion

A lookup circuit reads a truth table followed by an address. An insertion
wires a single-output circuit into the inputs and outputs of a multi-output
circuit, keeping all previous outputs. Repeated insertion computes all
sample labels and then evaluates the succinct consistency circuit.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1

/-- The selector tree needs at most three binary gates per internal vertex. -/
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
  ∀ n : ℕ, 0 < n → ∃ c : Circuit, valid (2^n+n) c ∧ c.1.length ≤ 3*(2^n-1) ∧
    ∀ table addr : List Bool, table.length = 2^n → addr.length = n →
      run c (table ++ addr) = (table[addr.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false

/-- Insert a circuit with a static port list and retain all earlier outputs.
A left port selects an external input. A right port selects an earlier output. -/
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
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MultiCircuit) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let runMulti := fun (g : MultiCircuit) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    g.2.map (fun j => wires[j]?.getD false)
  ∀ n : ℕ, ∀ g : MultiCircuit, validMulti n g →
    ∀ (ports : List (ℕ ⊕ ℕ)) (v : Circuit), valid ports.length v →
      (∀ i, Sum.inl i ∈ ports → i < n) →
      (∀ i, Sum.inr i ∈ ports → i < g.2.length) →
      ∃ joined : MultiCircuit, validMulti n joined ∧
        joined.1.length ≤ g.1.length + v.1.length ∧ joined.2.length = g.2.length + 1 ∧
        ∀ table : List Bool, table.length = n →
          runMulti joined table = runMulti g table ++ [run v (ports.map (fun port =>
            match port with
            | .inl i => table[i]?.getD false
            | .inr i => (runMulti g table)[i]?.getD false))]

private theorem nat_map_get (xs : List Bool) :
    (List.range xs.length).map (fun i => xs[i]?.getD false) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

private theorem nat_ofFn (n : ℕ) (f : ℕ → Bool) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H3 := by
  intro lookup insert n t hn ht g v hg hgLen hv
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MultiCircuit) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let runMulti := fun (g : MultiCircuit) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    g.2.map (fun j => wires[j]?.getD false)
  let N := 2^n
  let addr := fun (g : MultiCircuit) (table : List Bool) (i : ℕ) =>
    List.ofFn (fun a : Fin n => (runMulti g table)[i*n+a.val]?.getD false)
  let label := fun (table : List Bool) (a : List Bool) =>
    (table[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false
  let labels := fun (table : List Bool) (j : ℕ) =>
    (List.range j).map (fun i => label table (addr g table i))
  let addrPorts := fun i : ℕ => (List.range n).map (fun p => (Sum.inr (i*n+p) : ℕ ⊕ ℕ))
  let portValues := fun (x out : List Bool) (ports : List (ℕ ⊕ ℕ)) =>
    ports.map (fun port => match port with
      | .inl i => x[i]?.getD false
      | .inr i => out[i]?.getD false)
  obtain ⟨mux, hMuxValid, hMuxSize, hMux⟩ := lookup n hn
  have readAddr (out extra x : List Bool) (i : ℕ) (hi : i < t) (hLen : out.length = t*n) :
      portValues x (out ++ extra) (addrPorts i) =
        List.ofFn (fun a : Fin n => out[i*n+a.val]?.getD false) := by
    have hIndex (p : ℕ) (hp : p < n) : i*n+p < out.length := by
      have := Nat.mul_le_mul_right n (show i+1 ≤ t by omega)
      rw [Nat.add_mul] at this
      omega
    apply List.ext_getElem
    · simp [portValues, addrPorts]
    · intro p hp hright
      have hp' : p < n := by simpa [portValues, addrPorts] using hp
      simp [portValues, addrPorts, List.getElem?_append_left (hIndex p hp')]
  have hBuild (j : ℕ) (hj : j ≤ t) :
      ∃ acc : MultiCircuit, validMulti N acc ∧
        acc.1.length ≤ g.1.length + j*(3*(N-1)) ∧
        acc.2.length = t*n+j ∧
        ∀ table : List Bool, table.length = N →
          runMulti acc table = runMulti g table ++ labels table j := by
    induction j with
    | zero =>
      exact ⟨g, hg, by simp, by simpa using hgLen, fun table _ => by simp [labels]⟩
    | succ j ih =>
      have hjt : j < t := by omega
      obtain ⟨acc, hAcc, hSize, hOutputs, hRun⟩ := ih (by omega)
      let ports := (List.range N).map (Sum.inl : ℕ → ℕ ⊕ ℕ) ++ addrPorts j
      have hPortLen : ports.length = N+n := by simp [ports, addrPorts]
      have hLeft (i : ℕ) (h : Sum.inl i ∈ ports) : i < N := by
        simp only [ports, addrPorts, List.mem_append, List.mem_map] at h
        rcases h with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
        · cases he
          exact List.mem_range.mp hk
        · contradiction
      have hRight (i : ℕ) (h : Sum.inr i ∈ ports) : i < acc.2.length := by
        simp only [ports, addrPorts, List.mem_append, List.mem_map] at h
        rcases h with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
        · contradiction
        · cases he
          have hk' := List.mem_range.mp hk
          have := Nat.mul_le_mul_right n (show j+1 ≤ t by omega)
          rw [Nat.add_mul] at this
          omega
      obtain ⟨next,hNext,hNextSize,hNextOutputs,hNextRun⟩ :=
        insert N acc hAcc ports mux (hPortLen.symm ▸ hMuxValid) hLeft hRight
      refine ⟨next,hNext,?_,by omega,?_⟩
      · have hx : (j+1)*(3*(N-1)) = j*(3*(N-1)) + 3*(N-1) := by simp [Nat.add_mul]
        rw [hx]
        have hCost := hNextSize.trans (Nat.add_le_add hSize hMuxSize)
        change next.1.length ≤ g.1.length + j*(3*(N-1)) + 3*(N-1) at hCost
        omega
      · intro table hTable
        have outLen : (runMulti g table).length = t*n := by simpa [runMulti] using hgLen
        have route : portValues table (runMulti acc table) ports = table ++ addr g table j := by
          rw [hRun table hTable]
          have addrRoute := readAddr (runMulti g table) (labels table j) table j hjt outLen
          have inputRoute : portValues table (runMulti g table ++ labels table j)
              ((List.range N).map (Sum.inl : ℕ → ℕ ⊕ ℕ)) = table := by
            simp only [portValues, List.map_map]
            rw [← hTable]
            exact nat_map_get table
          unfold ports
          change _ = _
          simp only [portValues, List.map_append] at inputRoute ⊢
          rw [inputRoute]
          exact congrArg (table ++ ·) addrRoute
        have outNext := hNextRun table hTable
        change runMulti next table = runMulti acc table ++ [run mux (portValues table (runMulti acc table) ports)] at outNext
        have hMuxOutput : run mux (table ++ addr g table j) = label table (addr g table j) :=
          hMux table (addr g table j) hTable (by simp [addr])
        rw [outNext, route, hRun table hTable, hMuxOutput]
        simp [labels, List.range_succ, List.append_assoc, label]
  obtain ⟨acc, hAcc, hCost, hAccLen, hAccRun⟩ := hBuild t (le_refl _)
  let finalPorts := (List.range t).flatMap (fun i =>
    addrPorts i ++ [Sum.inr (t*n+i)])
  have finalLen : finalPorts.length = t*(n+1) := by
    have h (is : List ℕ) :
        (is.flatMap (fun i => addrPorts i ++ [Sum.inr (t*n+i)])).length = is.length*(n+1) := by
      induction is with
      | nil => simp
      | cons i is ih => simp [addrPorts, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
    simpa [finalPorts] using h (List.range t)
  have finalLeft (i : ℕ) (h : Sum.inl i ∈ finalPorts) : i < N := by
    simp only [finalPorts, List.mem_flatMap, List.mem_append, List.mem_singleton,
      addrPorts, List.mem_map] at h
    rcases h with ⟨j, _, ⟨p, _, hp⟩ | hp⟩ <;> contradiction
  have finalRight (i : ℕ) (h : Sum.inr i ∈ finalPorts) : i < acc.2.length := by
    simp only [finalPorts, List.mem_flatMap, List.mem_append, List.mem_singleton,
      addrPorts, List.mem_map] at h
    rcases h with ⟨j, hj, ⟨p, hp, he⟩ | he⟩
    · cases he
      have hj' := List.mem_range.mp hj
      have hp' := List.mem_range.mp hp
      have := Nat.mul_le_mul_right n (show j+1 ≤ t by omega)
      rw [Nat.add_mul] at this
      omega
    · cases he
      have hj' := List.mem_range.mp hj
      omega
  obtain ⟨done,hDone,hDoneCost,hDoneLen,hDoneRun⟩ :=
    insert N acc hAcc finalPorts v (finalLen.symm ▸ hv) finalLeft finalRight
  have lastIn : acc.2.length < done.2.length := by omega
  let c : Circuit := (done.1, done.2[acc.2.length])
  refine ⟨c, ⟨hDone.1 _ (List.getElem_mem _), hDone.2⟩, ?_, ?_⟩
  · change done.1.length ≤ g.1.length + v.1.length + 3*t*(N-1)
    have h := hDoneCost.trans (Nat.add_le_add_right hCost v.1.length)
    calc
      _ ≤ g.1.length + t*(3*(N-1)) + v.1.length := h
      _ = _ := by ring
  · intro table hTable
    have outLen : (runMulti g table).length = t*n := by simpa [runMulti] using hgLen
    have accOutLen : (runMulti acc table).length = acc.2.length := by simp [runMulti]
    have composed (i : ℕ) (hi : i < t) :
        portValues table (runMulti acc table) (addrPorts i ++ [Sum.inr (t*n+i)]) =
          addr g table i ++ [label table (addr g table i)] := by
      rw [hAccRun table hTable]
      have ra := readAddr (runMulti g table) (labels table t) table i hi outLen
      have hLabel : (runMulti g table ++ labels table t)[t*n+i]?.getD false =
          label table (addr g table i) := by
        rw [List.getElem?_append_right (by omega : (runMulti g table).length ≤ t*n+i)]
        have hSub : t*n+i-(runMulti g table).length = i := by omega
        simp [hSub, labels, hi]
      have hAppend : portValues table (runMulti g table ++ labels table t)
          (addrPorts i ++ [Sum.inr (t*n+i)]) =
        portValues table (runMulti g table ++ labels table t) (addrPorts i) ++
          [(runMulti g table ++ labels table t)[t*n+i]?.getD false] := by
        simp [portValues]
      rw [hAppend, hLabel]
      exact congrArg (· ++ [label table (addr g table i)]) ra
    have payload : portValues table (runMulti acc table) finalPorts =
        ((List.range t).map (addr g table)).flatMap (fun a => a ++ [label table a]) := by
      dsimp only [portValues, finalPorts]
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr
      intro i hi
      exact composed i (List.mem_range.mp hi)
    have hRun := hDoneRun table hTable
    change runMulti done table = runMulti acc table ++
      [run v (portValues table (runMulti acc table) finalPorts)] at hRun
    have hSelect : (runMulti done table)[acc.2.length]? = some (run c table) := by
      simp [runMulti, run, c, lastIn]
    rw [hRun, List.getElem?_append_right (by omega : (runMulti acc table).length ≤ acc.2.length)] at hSelect
    simp only [accOutLen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hSelect
    change run c table = run v (((List.range t).map (addr g table)).flatMap (fun a => a ++ [label table a]))
    exact hSelect.symm.trans (congrArg (run v) payload)

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1

/- From GapLocalCompiler. -/

/- Compile bounded-arity Boolean functions by wiring constants into a lookup circuit. -/

namespace OMA.GapLocalCompiler

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circuit := List Gate × ℕ
abbrev MultiCircuit := List Gate × List ℕ
abbrev Port := ℕ ⊕ ℕ

def gatesValid (n : ℕ) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length),
    let g := gates[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n + c.1.length ∧ gatesValid n c.1

def validMulti (n : ℕ) (g : MultiCircuit) : Prop :=
  (∀ output ∈ g.2, output < n + g.1.length) ∧ gatesValid n g.1

def runGates (gates : List Gate) (x : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

def run (c : Circuit) (x : List Bool) : Bool :=
  (runGates c.1 x)[c.2]?.getD false

def runMulti (g : MultiCircuit) (x : List Bool) : List Bool :=
  g.2.map (fun i => (runGates g.1 x)[i]?.getD false)

def readPort (x y : List Bool) : Port → Bool
  | .inl i => x[i]?.getD false
  | .inr i => y[i]?.getD false

def validPorts (n outputs : ℕ) (ports : List Port) : Prop :=
  (∀ i, Sum.inl i ∈ ports → i < n) ∧ (∀ i, Sum.inr i ∈ ports → i < outputs)

def rank (bits : List Bool) : ℕ := bits.foldl (fun j bit => 2*j + cond bit 1 0) 0

private theorem rank_snoc (bits : List Bool) (bit : Bool) :
    rank (bits ++ [bit]) = 2 * rank bits + cond bit 1 0 := by
  simp [rank, List.foldl_append]

theorem rank_lt (bits : List Bool) : rank bits < 2^bits.length := by
  induction bits using List.reverseRecOn with
  | nil => decide
  | append_singleton bits bit ih =>
    rw [rank_snoc, List.length_append, List.length_singleton, pow_succ]
    cases bit <;> simp <;> omega

theorem rank_inj {a b : List Bool} (hlen : a.length = b.length)
    (hrank : rank a = rank b) : a = b := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton a bit ih =>
    induction b using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton b bit' _ =>
      have hlen' : a.length = b.length := by simpa using hlen
      rw [rank_snoc, rank_snoc] at hrank
      have h : rank a = rank b ∧ bit = bit' := by
        cases bit <;> cases bit' <;> simp at hrank ⊢ <;> omega
      rw [ih hlen' h.1, h.2]

theorem truthTable (k : ℕ) (f : List Bool → Bool) :
    ∃ table : List Bool, table.length = 2^k ∧
      ∀ bits, bits.length = k → table[rank bits]?.getD false = f bits := by
  classical
  let lookup (i : Fin (2^k)) : Bool :=
    if h : ∃ bits : List Bool, bits.length = k ∧ rank bits = i.val then
      f (Classical.choose h)
    else false
  refine ⟨List.ofFn lookup, by simp, ?_⟩
  intro bits hlen
  have hlt : rank bits < 2^k := hlen ▸ rank_lt bits
  have h : ∃ xs : List Bool, xs.length = k ∧ rank xs = rank bits := ⟨bits, hlen, rfl⟩
  have ht : rank bits < (List.ofFn lookup).length := by simpa using hlt
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_ofFn]
  change (if h : ∃ xs : List Bool, xs.length = k ∧ rank xs = rank bits then
    f (Classical.choose h) else false) = f bits
  rw [dif_pos h]
  exact congrArg f (rank_inj ((Classical.choose_spec h).1.trans hlen.symm)
    (Classical.choose_spec h).2)

open OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1 (H1 H2)

theorem appendCircuit (insert : H2) {n : ℕ} {g : MultiCircuit} (hg : validMulti n g)
    {ports : List Port} (hp : validPorts n g.2.length ports)
    {v : Circuit} (hv : valid ports.length v) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + v.1.length ∧ joined.2.length = g.2.length + 1 ∧
      ∀ x : List Bool, x.length = n →
        runMulti joined x = runMulti g x ++ [run v (ports.map (readPort x (runMulti g x)))] := by
  exact insert n g hg ports v hv hp.1 hp.2

theorem appendBooleanFunction (lookup : H1) (insert : H2)
    {n : ℕ} {g : MultiCircuit} (hg : validMulti n g) (hslots : 2 ≤ g.2.length)
    (hconstants : ∀ x, x.length = n → (runMulti g x)[0]?.getD false = false ∧
      (runMulti g x)[1]?.getD false = true)
    {args : List Port} (hargs : validPorts n g.2.length args) (f : List Bool → Bool) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + 3*(2^(args.length+1)-1) ∧
      joined.2.length = g.2.length + 1 ∧
      ∀ x : List Bool, x.length = n →
        runMulti joined x = runMulti g x ++ [f (args.map (readPort x (runMulti g x)))] := by
  have hlookup : ∀ k : ℕ, 0 < k → ∃ v : Circuit, valid (2^k+k) v ∧
      v.1.length ≤ 3*(2^k-1) ∧
      ∀ table addr : List Bool, table.length = 2^k → addr.length = k →
        run v (table ++ addr) = table[rank addr]?.getD false := lookup
  let k := args.length + 1
  obtain ⟨v, hv, hvsize, hvresult⟩ := hlookup k (by dsimp [k]; omega)
  obtain ⟨table, tableLength, tableResult⟩ := truthTable k (fun bits => f bits.tail)
  let constPort : Bool → Port := fun b => .inr (cond b 1 0)
  let ports := table.map constPort ++ Sum.inr 0 :: args
  have pLen : ports.length = 2^k+k := by simp [ports, tableLength, k]
  have vp : validPorts n g.2.length ports := by
    constructor
    · intro i hi
      simp only [ports, List.mem_append, List.mem_map, List.mem_cons] at hi
      rcases hi with ⟨b, _, hb⟩ | hb | h
      · simp [constPort] at hb
      · cases hb
      · exact hargs.1 i h
    · intro i hi
      simp only [ports, List.mem_append, List.mem_map, List.mem_cons] at hi
      rcases hi with ⟨b, _, hb⟩ | hb | h
      · cases b <;> simp [constPort] at hb <;> omega
      · cases hb; omega
      · exact hargs.2 i h
  obtain ⟨joined, hj, hjSize, hjSlots, hjResult⟩ :=
    appendCircuit insert hg vp (pLen.symm ▸ hv)
  refine ⟨joined, hj, hjSize.trans (Nat.add_le_add_left hvsize _), hjSlots, ?_⟩
  intro x hx
  have hc := hconstants x hx
  have data : (table.map constPort).map (readPort x (runMulti g x)) = table := by
    calc
      _ = table.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro b _
        cases b <;> simp [constPort, readPort, hc.1, hc.2]
      _ = table := List.map_id table
  let addr := false :: args.map (readPort x (runMulti g x))
  have haddr : addr.length = k := by simp [addr, k]
  have hports : ports.map (readPort x (runMulti g x)) = table ++ addr := by
    simp [ports, data, addr, readPort, hc.1]
  rw [hjResult x hx, hports, hvresult table addr tableLength haddr, tableResult addr haddr]
  rfl

theorem length_runMulti (g : MultiCircuit) (x : List Bool) :
    (runMulti g x).length = g.2.length := by simp [runMulti]

private theorem readPort_append {n o : ℕ} {ports : List Port} (hp : validPorts n o ports)
    {x old extra : List Bool} (hold : old.length = o) :
    ports.map (readPort x (old ++ extra)) = ports.map (readPort x old) := by
  apply List.map_congr_left
  intro p hp'
  cases p with
  | inl _ => rfl
  | inr j =>
    change (old ++ extra)[j]?.getD false = old[j]?.getD false
    rw [List.getElem?_append_left (by rw [hold]; exact hp.2 j hp')]

abbrev Spec := List Port × (List Bool → Bool)

theorem appendBatch (lookup : H1) (insert : H2) (n k : ℕ) (specs : List Spec)
    (g : MultiCircuit) (hg : validMulti n g) (hslots : 2 ≤ g.2.length)
    (hconstants : ∀ x, x.length = n → (runMulti g x)[0]?.getD false = false ∧
      (runMulti g x)[1]?.getD false = true)
    (hspecs : ∀ spec ∈ specs, spec.1.length ≤ k ∧ validPorts n g.2.length spec.1) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + specs.length * (3*(2^(k+1)-1)) ∧
      joined.2.length = g.2.length + specs.length ∧
      ∀ x : List Bool, x.length = n → runMulti joined x = runMulti g x ++
        specs.map (fun spec => spec.2 (spec.1.map (readPort x (runMulti g x)))) := by
  induction specs generalizing g with
  | nil => exact ⟨g, hg, by simp, by simp, by simp⟩
  | cons spec specs ih =>
    obtain ⟨headArity, headPorts⟩ := hspecs spec (by simp)
    obtain ⟨mid, hv, hsize, hout, heval⟩ :=
      appendBooleanFunction lookup insert hg hslots hconstants headPorts spec.2
    have hmidSlots : 2 ≤ mid.2.length := by omega
    have hmidConstants : ∀ x, x.length = n → (runMulti mid x)[0]?.getD false = false ∧
        (runMulti mid x)[1]?.getD false = true := by
      intro x hx
      have hlen := length_runMulti g x
      rw [heval x hx, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hconstants x hx
    have tailSpecs : ∀ s ∈ specs, s.1.length ≤ k ∧ validPorts n mid.2.length s.1 := by
      intro s hs
      obtain ⟨hcost, hin, hout'⟩ := hspecs s (List.mem_cons_of_mem _ hs)
      exact ⟨hcost, hin, fun i hi => by have := hout' i hi; omega⟩
    obtain ⟨out, hvalid, hgate, houtput, hrun⟩ := ih mid hv hmidSlots hmidConstants tailSpecs
    refine ⟨out, hvalid, ?_, by simp; omega, ?_⟩
    · have hcost : 3*(2^(spec.1.length+1)-1) ≤ 3*(2^(k+1)-1) := by
        have hpow : 2^(spec.1.length+1) ≤ 2^(k+1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · intro x hx
      rw [hrun x hx, heval x hx]
      have hmap : specs.map (fun s => s.2 (s.1.map (readPort x
          (runMulti g x ++ [spec.2 (spec.1.map (readPort x (runMulti g x)))])))) =
          specs.map (fun s => s.2 (s.1.map (readPort x (runMulti g x)))) := by
        apply List.map_congr_left
        intro s hs
        rw [readPort_append (hspecs s (List.mem_cons_of_mem _ hs)).2 (length_runMulti g x)]
      rw [hmap, List.map_cons, List.append_assoc, List.singleton_append]

end OMA.GapLocalCompiler

/- From GapInsertionProof. -/

/- Local circuit-insertion lemmas. -/

namespace GapInsertion

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

def evalGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

def rename (f : ℕ → ℕ) (g : Gate) : Gate :=
  (g.1, f g.2.1, f g.2.2)

theorem evalGate_length (w : List Bool) (g : Gate) :
    (evalGate w g).length = w.length + 1 := by simp [evalGate]

theorem evalGate_preserves (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (evalGate w g)[i]?.getD false = w[i]?.getD false := by
  simp [evalGate, List.getElem?_append_left hi]

theorem evalGate_last (w : List Bool) (g : Gate) :
    (evalGate w g)[w.length]?.getD false =
      g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false) := by
  simp [evalGate]

theorem evalFold_length (gates : List Gate) (w : List Bool) :
    (gates.foldl evalGate w).length = w.length + gates.length := by
  induction gates generalizing w with
  | nil => simp
  | cons gate rest ih => simp only [List.foldl_cons, ih, evalGate_length, List.length_cons]; omega

/-- A relabeled gate preserves all existing wires and computes the same new bit,
provided its two input ports were already related. -/
theorem evalGate_rename (a b : List Bool) (g : Gate) (f : ℕ → ℕ)
    (h : ∀ i < b.length, f i < a.length ∧ a[f i]?.getD false = b[i]?.getD false)
    (hleft : g.2.1 < b.length) (hright : g.2.2 < b.length)
    (hnext : f b.length = a.length) :
    ∀ i < (evalGate b g).length,
      f i < (evalGate a (rename f g)).length ∧
        (evalGate a (rename f g))[f i]?.getD false = (evalGate b g)[i]?.getD false := by
  intro i hi
  rw [evalGate_length] at hi
  by_cases old : i < b.length
  · obtain ⟨bound, eq⟩ := h i old
    refine ⟨by rw [evalGate_length]; omega, ?_⟩
    rw [evalGate_preserves _ _ _ bound, evalGate_preserves _ _ _ old, eq]
  · have last : i = b.length := by omega
    subst i
    rw [hnext, evalGate_length, evalGate_last, evalGate_last]
    refine ⟨by omega, ?_⟩
    simp only [rename]
    rw [(h _ hleft).2, (h _ hright).2]

/-- The invariant is propagated through every gate in a topological list. -/
theorem evalFold_rename (gates : List Gate) (a b : List Bool) (f : ℕ → ℕ)
    (m base : ℕ) (hbase : b.length ≥ m) (hwidth : a.length = base + (b.length-m))
    (haf : ∀ i, m ≤ i → f i = base + (i-m))
    (hrel : ∀ i < b.length, f i < a.length ∧ a[f i]?.getD false = b[i]?.getD false)
    (hgate : ∀ j (hj : j < gates.length),
      let g := gates[j]; g.2.1 < b.length+j ∧ g.2.2 < b.length+j) :
    ∀ i < (gates.foldl evalGate b).length,
      f i < ((gates.map (rename f)).foldl evalGate a).length ∧
      ((gates.map (rename f)).foldl evalGate a)[f i]?.getD false =
        (gates.foldl evalGate b)[i]?.getD false := by
  induction gates generalizing a b with
  | nil => simpa using hrel
  | cons gate rest ih =>
    have first := hgate 0 (by simp)
    have hl : gate.2.1 < b.length := by simpa using first.1
    have hr : gate.2.2 < b.length := by simpa using first.2
    have next : f b.length = a.length := (haf b.length hbase).trans hwidth.symm
    have newrel := evalGate_rename a b gate f hrel hl hr next
    have newbase : m ≤ (evalGate b gate).length := by rw [evalGate_length]; omega
    have newwidth : (evalGate a (rename f gate)).length =
        base + ((evalGate b gate).length-m) := by
      simp only [evalGate_length]; omega
    have restgate : ∀ j (hj : j < rest.length),
        let g := rest[j]; g.2.1 < (evalGate b gate).length+j ∧
          g.2.2 < (evalGate b gate).length+j := by
      intro j hj
      have hg := hgate (j+1) (by simp; omega)
      simpa [evalGate_length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg
    simpa only [List.map_cons, List.foldl_cons] using
      ih (evalGate a (rename f gate)) (evalGate b gate) newbase newwidth newrel restgate

theorem rename_index_bound (m base s i : ℕ) (f : ℕ → ℕ)
    (ports : ∀ i < m, f i < base)
    (internal : ∀ i, m ≤ i → f i = base + (i-m))
    (hi : i < m+s) : f i < base+s := by
  by_cases h : i < m
  · have := ports i h; omega
  · rw [internal i (by omega)]; omega

theorem rename_gates_valid (gates : List Gate) (m base : ℕ) (f : ℕ → ℕ)
    (ports : ∀ i < m, f i < base)
    (internal : ∀ i, m ≤ i → f i = base + (i-m))
    (valid : ∀ i (hi : i < gates.length),
      let g := gates[i]; g.2.1 < m+i ∧ g.2.2 < m+i) :
    ∀ i (hi : i < (gates.map (rename f)).length),
      let g := (gates.map (rename f))[i]
      g.2.1 < base+i ∧ g.2.2 < base+i := by
  intro i hi
  have hg := valid i (by simpa using hi)
  simp only [List.getElem_map, rename]
  exact ⟨rename_index_bound m base i _ f ports internal hg.1,
    rename_index_bound m base i _ f ports internal hg.2⟩

theorem fold_preserves (gates : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gates.foldl evalGate w)[i]?.getD false = w[i]?.getD false := by
  induction gates generalizing w with
  | nil => rfl
  | cons gate rest ih =>
    rw [List.foldl_cons, ih (evalGate w gate) (by simp [evalGate_length]; omega),
      evalGate_preserves _ _ _ hi]

theorem solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H2
  dsimp only
  intro n g hg ports v hv left right
  let m := ports.length
  let base := n + g.1.length
  let f : ℕ → ℕ := fun i => if i < m then
    match ports[i]? with
    | some (.inl j) => j
    | some (.inr j) => (g.2[j]?).getD 0
    | none => 0
    else base + (i-m)
  have internal : ∀ i, m ≤ i → f i = base+(i-m) := by
    intro i hi; simp [f, Nat.not_lt.mpr hi]
  have portbound : ∀ i < m, f i < base := by
    intro i hi
    have hp : i < ports.length := hi
    have hm : ports[i] ∈ ports := List.getElem_mem _
    cases hpv : ports[i] with
    | inl j =>
      have h := left j (hpv ▸ hm)
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv, Option.getD_some]
      dsimp [base]; omega
    | inr j =>
      have h := right j (hpv ▸ hm)
      have hm' : g.2[j] ∈ g.2 := List.getElem_mem _
      have ho := hg.1 _ hm'
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv, Option.getD_some,
        List.getElem?_eq_getElem h]
      exact ho
  let gates := v.1.map (rename f)
  let joined := (g.1 ++ gates, g.2 ++ [f v.2])
  have vgate := hv.2
  have vren := rename_gates_valid v.1 m base f portbound internal vgate
  have outBound : f v.2 < base+v.1.length :=
    rename_index_bound m base v.1.length v.2 f portbound internal hv.1
  refine ⟨joined, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i hi
      simp only [joined, List.mem_append, List.mem_singleton] at hi
      rcases hi with old | rfl
      · have := hg.1 i old
        simp only [joined, List.length_append, gates, List.length_map]
        omega
      · simp only [joined, List.length_append, gates, List.length_map]
        dsimp [base] at outBound
        omega
    · intro i hi
      simp only [joined, List.length_append] at hi
      by_cases h : i < g.1.length
      · have hold := hg.2 i h
        simp only [joined, List.getElem_append_left h]
        exact hold
      · have index : i-g.1.length < gates.length := by omega
        have hv' := vren (i-g.1.length) (by simpa [gates] using index)
        simp only [joined, List.getElem_append_right (Nat.le_of_not_gt h)]
        dsimp [gates] at *
        dsimp [base] at hv'
        have heq : g.1.length + (i-g.1.length) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h)
        omega
  · simp [joined, gates]
  · simp [joined]
  · intro table htable
    let old := g.1.foldl evalGate table
    let values := ports.map (fun port => match port with
      | .inl i => table[i]?.getD false
      | .inr i => (g.2.map fun j => old[j]?.getD false)[i]?.getD false)
    have oldlen : old.length = base := by simp [old, evalFold_length, htable, base]
    have valuelen : values.length = m := by simp [values, m]
    have portrel : ∀ i < values.length,
        f i < old.length ∧ old[f i]?.getD false = values[i]?.getD false := by
      intro i hi
      have hp : i < ports.length := by simpa [valuelen, m] using hi
      have hm : ports[i] ∈ ports := List.getElem_mem _
      refine ⟨by rw [oldlen]; exact portbound i hp, ?_⟩
      cases hpv : ports[i] with
      | inl j =>
        have hj := left j (hpv ▸ hm)
        have hold : old[j]?.getD false = table[j]?.getD false :=
          fold_preserves g.1 table j (by omega)
        simp [f, m, hp, hpv, values, old, hold]
      | inr j =>
        have hj := right j (hpv ▸ hm)
        simp [f, m, hp, hpv, values, hj]
    have rel := evalFold_rename v.1 old values f m base (by simp [valuelen])
      (by simp [oldlen, valuelen]) internal portrel (by simpa [valuelen] using vgate)
    have outputRel := (rel v.2 (by rw [evalFold_length, valuelen]; exact hv.1)).2
    have old_preserve (i : ℕ) (hi : i ∈ g.2) :
        (gates.foldl evalGate old)[i]?.getD false = old[i]?.getD false :=
      fold_preserves gates old i (by rw [oldlen]; exact hg.1 i hi)
    simp only [joined, List.foldl_append, List.map_append, List.map_singleton]
    change g.2.map (fun j => (gates.foldl evalGate old)[j]?.getD false) ++
      [(gates.foldl evalGate old)[f v.2]?.getD false] = _
    have eqOld : g.2.map (fun j => (gates.foldl evalGate old)[j]?.getD false) =
        g.2.map (fun j => old[j]?.getD false) := by
      apply List.map_congr_left
      intro i hi
      exact old_preserve i hi
    rw [eqOld]
    congr 1
    exact congrArg (fun x : Bool => [x]) outputRel

end GapInsertion

/- From GapSequentialCircuits. -/

/- Assemble a sequence of shared circuit computations with explicit wiring. -/

namespace OMA.GapSequentialCircuits

open GapLocalCompiler

abbrev Stage := List Port × Circuit

def evaluate (input : List Bool) (out : List Bool) (stage : Stage) : List Bool :=
  out ++ [run stage.2 (stage.1.map (readPort input out))]

def stageValid (n outputs : ℕ) (stage : Stage) : Prop :=
  validPorts n outputs stage.1 ∧ valid stage.1.length stage.2

def cost (stages : List Stage) : ℕ := (stages.map (fun stage => stage.2.1.length)).sum

theorem append (n : ℕ) (g : MultiCircuit) (hg : validMulti n g) (stages : List Stage)
    (hs : ∀ i (hi : i < stages.length), stageValid n (g.2.length+i) stages[i]) :
    ∃ out : MultiCircuit, validMulti n out ∧ out.2.length = g.2.length+stages.length ∧
      out.1.length ≤ g.1.length+cost stages ∧ ∀ x : List Bool, x.length = n →
        runMulti out x = stages.foldl (evaluate x) (runMulti g x) := by
  induction stages generalizing g with
  | nil => exact ⟨g,hg,by simp,by simp [cost],by simp⟩
  | cons first tail ih =>
    have hfirst : stageValid n g.2.length first := hs 0 (by simp)
    obtain ⟨next,hnext,stepCost,stepSize,stepRun⟩ :=
      appendCircuit GapInsertion.solution hg hfirst.1 hfirst.2
    have tailGood : ∀ j (hj : j < tail.length), stageValid n (next.2.length+j) tail[j] := by
      intro j hj
      rw [stepSize, show g.2.length+1+j = g.2.length+(j+1) by omega]
      have ordered := hs (j+1) (by simpa using Nat.succ_lt_succ hj)
      change stageValid n (g.2.length+(j+1)) tail[j] at ordered
      exact ordered
    obtain ⟨out,hout,hsize,hcost,hrun⟩ := ih next hnext tailGood
    refine ⟨out,hout,?_,?_,?_⟩
    · simp only [hsize,stepSize,List.length_cons]
      omega
    · simp only [cost,List.map_cons,List.sum_cons] at *
      omega
    · intro x hx
      rw [hrun x hx, stepRun x hx]
      rfl

private theorem stages_independent (x initial extra : List Bool) (stages : List Stage)
    (ports : ∀ s ∈ stages, validPorts x.length initial.length s.1) :
    stages.foldl (evaluate x) (initial++extra) =
      initial ++ extra ++ stages.map (fun s => run s.2 (s.1.map (readPort x initial))) := by
  induction stages generalizing extra with
  | nil => simp
  | cons first tail ih =>
    have firstPorts := ports first (by simp)
    have same : first.1.map (readPort x (initial++extra)) = first.1.map (readPort x initial) := by
      apply List.map_congr_left
      intro p hp
      cases p with
      | inl _ => rfl
      | inr i => simp only [readPort, List.getElem?_append_left (firstPorts.2 i hp)]
    rw [List.foldl_cons,evaluate,same,List.append_assoc]
    rw [ih _ (fun s hs => ports s (List.mem_cons_of_mem _ hs))]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]

theorem appendIndependent (n : ℕ) (g : MultiCircuit) (hg : validMulti n g)
    (stages : List Stage) (hs : ∀ s ∈ stages, stageValid n g.2.length s) :
    ∃ out : MultiCircuit, validMulti n out ∧ out.2.length = g.2.length+stages.length ∧
      out.1.length ≤ g.1.length+cost stages ∧ ∀ x : List Bool, x.length = n →
        runMulti out x = runMulti g x ++
          stages.map (fun s => run s.2 (s.1.map (readPort x (runMulti g x)))) := by
  have all i (hi : i < stages.length) : stageValid n (g.2.length+i) stages[i] := by
    have h := hs stages[i] (List.getElem_mem hi)
    exact ⟨⟨h.1.1,fun j hj => (h.1.2 j hj).trans_le (Nat.le_add_right _ _)⟩,h.2⟩
  obtain ⟨out,valid,size,gates,run⟩ := append n g hg stages all
  refine ⟨out,valid,size,gates,fun x hx => ?_⟩
  have hp : ∀ s ∈ stages, validPorts x.length (runMulti g x).length s.1 := by
    intro s h
    rw [hx,length_runMulti]
    exact (hs s h).1
  simpa using (run x hx).trans (by simpa using stages_independent x (runMulti g x) [] stages hp)

def mux : Circuit :=
  ([(Bool.and,0,1), (fun s r => !s && r,0,2), (Bool.or,3,4)],5)

theorem mux_valid : valid 3 mux := by
  constructor
  · decide
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> norm_num [mux]

theorem mux_run (select a b : Bool) : run mux [select,a,b] = if select then a else b := by
  cases select <;> cases a <;> cases b <;> decide

def project (g : MultiCircuit) (select : List (Fin g.2.length)) : MultiCircuit :=
  (g.1,select.map (fun i => g.2[i.val]))

theorem project_valid (n : ℕ) (g : MultiCircuit) (select : List (Fin g.2.length))
    (valid : validMulti n g) : validMulti n (project g select) := by
  refine ⟨?_,valid.2⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact valid.1 _ (List.getElem_mem _)

theorem project_run (g : MultiCircuit) (select : List (Fin g.2.length)) (x : List Bool) :
    runMulti (project g select) x = select.map (fun i => (runMulti g x)[i.val]?.getD false) := by
  unfold project runMulti
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have h : i.val < (g.2.map (fun k => (runGates g.1 x)[k]?.getD false)).length := by
    simpa using i.isLt
  simp only [Function.comp_apply,List.getElem?_eq_getElem h,List.getElem_map,Option.getD_some]

def constants (n : ℕ) : MultiCircuit :=
  ([(fun _ _ => false,0,0),(fun _ _ => true,0,0)],[n,n+1])

theorem constants_valid (n : ℕ) (hn : 0 < n) : validMulti n (constants n) := by
  constructor
  · intro i hi
    change i ∈ [n,n+1] at hi
    change i < n+2
    simp at hi
    omega
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> simp [constants,hn] <;> omega

theorem constants_run (n : ℕ) (x : List Bool) (hx : x.length = n) :
    runMulti (constants n) x = [false,true] := by
  simp [constants,runMulti,runGates,List.append_assoc,← hx]

def portWire (g : MultiCircuit) : Port → ℕ
  | .inl i => i
  | .inr i => g.2[i]?.getD 0

def projectPorts (g : MultiCircuit) (ports : List Port) : MultiCircuit :=
  (g.1,ports.map (portWire g))

theorem projectPorts_valid (n : ℕ) (g : MultiCircuit) (ports : List Port)
    (h : validMulti n g) (hp : validPorts n g.2.length ports) :
    validMulti n (projectPorts g ports) := by
  refine ⟨?_,h.2⟩
  intro wire hw
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hw
  cases p with
  | inl i => exact (hp.1 i mem).trans_le (Nat.le_add_right ..)
  | inr i =>
    have hi := hp.2 i mem
    simpa [portWire,projectPorts,List.getElem?_eq_getElem hi] using h.1 g.2[i] (List.getElem_mem hi)

private theorem runGates_prefix (gates : List Gate) (input : List Bool) :
    ∃ extra : List Bool, runGates gates input = input++extra := by
  induction gates generalizing input with
  | nil => exact ⟨[],by simp [runGates]⟩
  | cons g gs ih =>
    let b := g.1 (input[g.2.1]?.getD false) (input[g.2.2]?.getD false)
    obtain ⟨extra,h⟩ := ih (input++[b])
    exact ⟨b::extra,by simpa [runGates,List.append_assoc,b] using h⟩

theorem projectPorts_run (n : ℕ) (g : MultiCircuit) (ports : List Port)
    (hp : validPorts n g.2.length ports) (x : List Bool) (hx : x.length = n) :
    runMulti (projectPorts g ports) x = ports.map (readPort x (runMulti g x)) := by
  unfold projectPorts
  change (ports.map (portWire g)).map (fun i => (runGates g.1 x)[i]?.getD false) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro p mem
  cases p with
  | inl i =>
    obtain ⟨extra,wires⟩ := runGates_prefix g.1 x
    simp [portWire,readPort,wires,List.getElem?_append_left (hx ▸ hp.1 i mem)]
  | inr i =>
    have hi := hp.2 i mem
    have h' : i < (g.2.map (fun j => (runGates g.1 x)[j]?.getD false)).length := by simpa
    simp [portWire,readPort,runMulti,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem h']

end OMA.GapSequentialCircuits

/- From GapConsistencyLanguage. -/

/- The framed sample-consistency language has an unambiguous meaning. -/

namespace OMA.GapConsistencyLanguage

open ComplexityTheory OMA.GapLocalCompiler

abbrev Sample := List Bool × Bool

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

def header (n s t : ℕ) : List Bool := unary n ++ unary s ++ unary t

def payload (samples : List Sample) : List Bool :=
  samples.flatMap (fun p => p.1 ++ [p.2])

def frame (n s t : ℕ) (samples : List Sample) : List Bool := header n s t ++ payload samples

def shape (n t : ℕ) (samples : List Sample) : Prop :=
  samples.length = t ∧ ∀ x ∈ samples, x.1.length = n

def consistent (n s : ℕ) (samples : List Sample) : Prop :=
  ∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ samples, run c p.1 = p.2

theorem header_length (n s t : ℕ) : (header n s t).length = n+s+t+3 := by
  simp [header, unary]
  omega

theorem payload_length (n t : ℕ) (samples : List Sample) (h : shape n t samples) :
    (payload samples).length = t*(n+1) := by
  rw [← h.1]
  have hs := h.2
  clear h t
  induction samples with
  | nil => simp [payload]
  | cons p ps ih =>
    have hp := hs p (by simp)
    have ht (q : Sample) (hq : q ∈ ps) : q.1.length = n := hs q (List.mem_cons_of_mem _ hq)
    change ((p.1 ++ [p.2]) ++ payload ps).length = (ps.length+1)*(n+1)
    rw [List.length_append, List.length_append, List.length_singleton, hp, ih ht,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem frame_length (n s t : ℕ) (samples : List Sample) (h : shape n t samples) :
    (frame n s t samples).length = n+s+t+3+t*(n+1) := by
  simp [frame, header_length, payload_length n t samples h]

private theorem unary_append_injective {n m : ℕ} {xs ys : List Bool}
    (e : unary n ++ xs = unary m ++ ys) : n = m ∧ xs = ys := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, by simpa [unary] using e⟩
    | succ m => simp [unary, List.replicate_succ] at e
  | succ n ih =>
    cases m with
    | zero => simp [unary, List.replicate_succ] at e
    | succ m =>
      have es : unary n ++ xs = unary m ++ ys := by
        simpa [unary, List.replicate_succ] using e
      obtain ⟨h1, h2⟩ := ih es
      exact ⟨congrArg Nat.succ h1, h2⟩

private theorem payload_injective {n : ℕ} {xs ys : List Sample}
    (hx : ∀ x ∈ xs, x.1.length = n) (hy : ∀ y ∈ ys, y.1.length = n)
    (h : payload xs = payload ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q qs =>
      have hd := congrArg List.length h
      simp [payload] at hd
  | cons p ps ih =>
    cases ys with
    | nil =>
      have hd := congrArg List.length h
      simp [payload] at hd
    | cons q qs =>
      have hlen := (hx p (by simp)).trans (hy q (by simp)).symm
      change (p.1 ++ [p.2]) ++ payload ps = (q.1 ++ [q.2]) ++ payload qs at h
      obtain ⟨hhead, htail⟩ := List.append_inj h (by simp [hlen])
      obtain ⟨hbits, hlabel⟩ := List.append_inj hhead hlen
      have hpq : p = q := Prod.ext hbits (by simpa using hlabel)
      have hs := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha)) htail
      rw [hpq, hs]

theorem frame_injective {n s t n' s' t' : ℕ} {xs ys : List Sample}
    (hx : shape n t xs) (hy : shape n' t' ys)
    (h : frame n s t xs = frame n' s' t' ys) : n = n' ∧ s = s' ∧ t = t' ∧ xs = ys := by
  simp only [frame, header, List.append_assoc] at h
  obtain ⟨hn, restN⟩ := unary_append_injective h
  obtain ⟨hs, restS⟩ := unary_append_injective restN
  obtain ⟨ht, restT⟩ := unary_append_injective restS
  subst n'
  subst s'
  subst t'
  exact ⟨rfl, rfl, rfl, payload_injective hx.2 hy.2 restT⟩

noncomputable def language : DecisionProblem := by
  classical
  exact fun x => decide (∃ n s t : ℕ, 0 < n ∧ 0 < t ∧ ∃ samples : List Sample,
    shape n t samples ∧ frame n s t samples = x ∧ consistent n s samples)

theorem language_exact (n s t : ℕ) (hn : 0 < n) (ht : 0 < t) (samples : List Sample)
    (h : shape n t samples) : language (frame n s t samples) = true ↔ consistent n s samples := by
  simp only [language, decide_eq_true_eq]
  constructor
  · rintro ⟨n', s', t', _, _, samples', hs', he, hc⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_injective hs' h he
    exact hc
  · exact fun hc => ⟨n, s, t, hn, ht, samples, h, rfl, hc⟩

end OMA.GapConsistencyLanguage

/- From GapGreedyFrame. -/

/- The static ports for a candidate's frame in a greedy round. -/

namespace OMA.GapGreedyFrame

open GapLocalCompiler GapConsistencyLanguage

def constPort (b : Bool) : Port := Sum.inr (if b then 1 else 0)

def ports (n s i : ℕ) (a : List Bool) : List Port :=
  (header n s (i+1)).map constPort ++
  (List.range (i*(n+1))).map (fun j => Sum.inr (2+j)) ++
  a.map constPort ++ [Sum.inl (rank a)]

theorem ports_length (n s i : ℕ) (a : List Bool) (ha : a.length = n) :
    (ports n s i a).length = n+s+(i+1)+3+(i+1)*(n+1) := by
  simp [ports,header_length,ha,Nat.add_mul]

theorem ports_valid (n s i : ℕ) (a : List Bool) (ha : a.length = n) :
    validPorts (2^n) (2+i*(n+1)) (ports n s i a) := by
  have r := rank_lt a
  rw [ha] at r
  constructor
  · intro j h
    simp only [ports,List.mem_append,List.mem_singleton,List.mem_map] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨b,_,h⟩ := h
      cases b <;> simp [constPort] at h
    · obtain ⟨b,_,h⟩ := h
      contradiction
    · obtain ⟨b,_,h⟩ := h
      cases b <;> simp [constPort] at h
    · simp only [Sum.inl.injEq] at h
      rwa [h]
  · intro j h
    simp only [ports,List.mem_append,List.mem_singleton,List.mem_map] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨b,_,hs⟩ := h
      cases b <;> simp [constPort] at hs <;> omega
    · obtain ⟨b,hb,hs⟩ := h
      simp only [List.mem_range,Sum.inr.injEq] at hb hs
      omega
    · obtain ⟨b,_,hs⟩ := h
      cases b <;> simp [constPort] at hs <;> omega
    · contradiction

theorem constant_read (table previous : List Bool) (b : Bool) :
    readPort table ([false,true]++previous) (constPort b) = b := by
  cases b <;> rfl

private theorem prior_read (table previous : List Bool) :
    (List.range previous.length).map
      (fun j => readPort table ([false,true]++previous) (Sum.inr (2+j))) = previous := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,readPort]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil,show 2+i-2 = i by omega]
    simp [List.getElem?_eq_getElem hj]

theorem ports_run (n s i : ℕ) (samples : List Sample) (h : shape n i samples)
    (a table : List Bool) :
    (ports n s i a).map (readPort table ([false,true] ++ payload samples)) =
      frame n s (i+1) (samples++[(a,table[rank a]?.getD false)]) := by
  simp only [ports,frame,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rw [← payload_length n i samples h]
  have fixed : readPort table ([false,true]++payload samples) ∘ constPort = id :=
    funext (constant_read table (payload samples))
  have pre : (List.range (payload samples).length).map
      (readPort table ([false,true]++payload samples) ∘ fun j => Sum.inr (2+j)) =
      payload samples := prior_read table (payload samples)
  rw [fixed,pre]
  simp [payload,List.flatMap_append,List.append_assoc,readPort]

def addressRank (n : ℕ) (v : Fin n → Bool) : Fin (2^n) :=
  ⟨rank (List.ofFn v),by simpa using rank_lt (List.ofFn v)⟩

theorem addressRank_bijective (n : ℕ) : Function.Bijective (addressRank n) := by
  have inj : Function.Injective (addressRank n) := by
    intro v w h
    have e := rank_inj (by simp : (List.ofFn v).length = (List.ofFn w).length) (congrArg Fin.val h)
    exact List.ofFn_injective e
  have card : Fintype.card (Fin n → Bool) = Fintype.card (Fin (2^n)) := by simp
  exact ⟨inj,(Fintype.bijective_iff_injective_and_card _).2 ⟨inj,card⟩ |>.2⟩

end OMA.GapGreedyFrame

/- From GapStagePanel. -/

/- Evaluate a fixed list of scoring circuits on every candidate's framed sample. -/

namespace OMA.GapStagePanel

open OMA.GapLocalCompiler OMA.GapConsistencyLanguage
open OMA.GapSequentialCircuits (Stage stageValid cost appendIndependent)

def frameSize (n s i : ℕ) : ℕ := n+s+(i+1)+3+(i+1)*(n+1)

def candidateFrame (n s i : ℕ) (samples : List Sample) (table address : List Bool) : List Bool :=
  frame n s (i+1) (samples++[(address,table[rank address]?.getD false)])

def panel (n s i : ℕ) (samples : List Sample) (table : List Bool)
    (addresses : List (List Bool)) (scoring : List Circuit) : List (List Bool) :=
  addresses.map (fun a => scoring.map (fun c => run c (candidateFrame n s i samples table a)))

private def stages (n s i : ℕ) (addresses : List (List Bool)) (scoring : List Circuit) : List Stage :=
  addresses.flatMap (fun a => scoring.map (fun c => (GapGreedyFrame.ports n s i a,c)))

private theorem stages_length (n s i : ℕ) (addresses : List (List Bool)) (scoring : List Circuit) :
    (stages n s i addresses scoring).length = addresses.length*scoring.length := by
  induction addresses with
  | nil => simp [stages]
  | cons a as ih =>
    change (scoring.map (fun c => (GapGreedyFrame.ports n s i a,c)) ++
      stages n s i as scoring).length = (a::as).length*scoring.length
    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem stages_cost (n s i : ℕ) (addresses : List (List Bool)) (scoring : List Circuit) :
    cost (stages n s i addresses scoring) = addresses.length*(scoring.map (·.1.length)).sum := by
  induction addresses with
  | nil => simp [stages, cost]
  | cons a as ih =>
    change cost (scoring.map (fun c => (GapGreedyFrame.ports n s i a,c)) ++
      stages n s i as scoring) = (a::as).length*(scoring.map (·.1.length)).sum
    have add (xs ys : List Stage) : cost (xs++ys) = cost xs + cost ys := by
      simp [cost, List.sum_append]
    rw [add, ih]
    simp [cost, List.map_map, Function.comp_def, Nat.succ_mul, Nat.add_comm]

private theorem scoring_cost (scoring : List Circuit) (U : ℕ)
    (budget : ∀ c ∈ scoring, c.1.length ≤ U) : (scoring.map (·.1.length)).sum ≤ scoring.length*U := by
  induction scoring with
  | nil => simp
  | cons c cs ih =>
    have rest := ih (fun d hd => budget d (List.mem_cons_of_mem _ hd))
    have head := budget c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem stages_run (n s i : ℕ) (samples : List Sample) (hs : shape n i samples)
    (table : List Bool) (addresses : List (List Bool)) (scoring : List Circuit) :
    (stages n s i addresses scoring).map (fun st =>
      run st.2 (st.1.map (readPort table ([false,true]++payload samples)))) =
        (panel n s i samples table addresses scoring).flatten := by
  induction addresses with
  | nil => rfl
  | cons a as ih =>
    change (scoring.map (fun c => (GapGreedyFrame.ports n s i a,c)) ++
      stages n s i as scoring).map _ = _ ++ (panel n s i samples table as scoring).flatten
    rw [List.map_append, ih, List.map_map]
    apply congrArg (fun row => row ++ (panel n s i samples table as scoring).flatten)
    apply List.map_congr_left
    intro c _
    exact congrArg (run c) (GapGreedyFrame.ports_run n s i samples hs a table)

theorem panel_shape (n s i : ℕ) (samples : List Sample) (table : List Bool)
    (addresses : List (List Bool)) (scoring : List Circuit) :
    (panel n s i samples table addresses scoring).length = addresses.length ∧
      ∀ row ∈ panel n s i samples table addresses scoring, row.length = scoring.length := by
  refine ⟨by simp [panel],?_⟩
  intro row mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  simp

/-- Append a rectangular address-major panel of scores. Every stage reads
only the original truth table and prefix, so no extra gates are needed for wiring. -/
theorem appendPanel (n s i U : ℕ) (g : MultiCircuit) (hg : validMulti (2^n) g)
    (gLength : g.2.length = 2+i*(n+1))
    (addresses : List (List Bool)) (addressWidth : ∀ a ∈ addresses, a.length = n)
    (scoring : List Circuit) (validAll : ∀ c ∈ scoring, valid (frameSize n s i) c)
    (sizeAll : ∀ c ∈ scoring, c.1.length ≤ U) :
    ∃ out : MultiCircuit, validMulti (2^n) out ∧
      out.2.length = g.2.length+addresses.length*scoring.length ∧
      out.1.length ≤ g.1.length+addresses.length*scoring.length*U ∧
      ∀ table : List Bool, table.length = 2^n → ∀ samples : List Sample, shape n i samples →
        runMulti g table = [false,true]++payload samples →
        runMulti out table = runMulti g table ++ (panel n s i samples table addresses scoring).flatten := by
  have validStages : ∀ st ∈ stages n s i addresses scoring, stageValid (2^n) g.2.length st := by
    intro st mem
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    have width := addressWidth a ha
    refine ⟨gLength.symm ▸ GapGreedyFrame.ports_valid n s i a width, ?_⟩
    have arity : (GapGreedyFrame.ports n s i a).length = frameSize n s i :=
      GapGreedyFrame.ports_length n s i a width
    exact arity.symm ▸ validAll c hc
  obtain ⟨out,hout,hlength,hcost,hrun⟩ :=
    appendIndependent (2^n) g hg (stages n s i addresses scoring) validStages
  refine ⟨out,hout,?_,?_,?_⟩
  · rwa [stages_length] at hlength
  · rw [stages_cost] at hcost
    have h := Nat.mul_le_mul_left addresses.length (scoring_cost scoring U sizeAll)
    exact hcost.trans (Nat.add_le_add_left (by simpa [Nat.mul_assoc] using h) _)
  · intro table ht samples hs hprefix
    have exactRun := hrun table ht
    rw [hprefix, stages_run n s i samples hs table addresses scoring] at exactRun
    rwa [hprefix]

end OMA.GapStagePanel

/- From GapConsumerSample. -/

namespace OMA.GapConsumerSurvivors
open GapLocalCompiler GapConsistencyLanguage

def label (table address : List Bool) : Bool := table[rank address]?.getD false

def sample (table : List Bool) {n : ℕ} (address : Fin n → Bool) : Sample :=
  (List.ofFn address, label table (List.ofFn address))

end OMA.GapConsumerSurvivors

/- From GapConsumerStageCandidates. -/

/- Static candidate ports for the rectangular score panel and source table. -/

namespace OMA.GapConsumerStageCandidates

open GapLocalCompiler GapGreedyFrame GapConsumerSurvivors

abbrev Address (n : ℕ) := Fin n → Bool

noncomputable def indexed (n : ℕ) : Fin (2^n) ≃ Address n :=
  (Equiv.ofBijective (addressRank n) (addressRank_bijective n)).symm

noncomputable def addresses (n : ℕ) : List (List Bool) :=
  List.ofFn (fun j : Fin (2^n) => List.ofFn (indexed n j))

theorem addresses_length (n : ℕ) : (addresses n).length = 2^n := by simp [addresses]

theorem addresses_width (n : ℕ) (a : List Bool) (mem : a ∈ addresses n) : a.length = n := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  simp

theorem indexed_rank (n : ℕ) (j : Fin (2^n)) :
    rank (List.ofFn (indexed n j)) = j.val :=
  congrArg Fin.val ((indexed n).symm_apply_apply j)

theorem flat_get {α : Type} (rows : List (List α)) (width j k : ℕ)
    (rowWidths : ∀ row ∈ rows, row.length = width)
    (jlt : j < rows.length) (klt : k < width) :
    rows.flatten[j*width+k]? = rows[j][k]? := by
  induction rows generalizing j with
  | nil => simp at jlt
  | cons row tail ih =>
    have hw := rowWidths row (by simp)
    cases j with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.flatten_cons]
      exact List.getElem?_append_left (hw ▸ klt)
    | succ j =>
      rw [List.flatten_cons,show (j+1)*width+k = row.length+(j*width+k) by rw [hw,Nat.add_mul]; omega]
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      have tailIndex : j < tail.length := by simpa using jlt
      exact ih j (fun row mem => rowWidths row (List.mem_cons_of_mem _ mem)) tailIndex

def candidate (n i B : ℕ) (j : Fin (2^n)) (a : List Bool) : List Port × List Port :=
  ((List.range B).map (fun k => Sum.inr (2+i*(n+1)+j.val*B+k)),
    a.map constPort++[Sum.inl (rank a)])

theorem candidate_widths (n i B : ℕ) (j : Fin (2^n)) (a : List Bool) (ha : a.length = n) :
    (candidate n i B j a).1.length = B ∧ (candidate n i B j a).2.length = n+1 := by
  simp [candidate,ha]

theorem candidate_valid (n i B : ℕ) (j : Fin (2^n)) (a : List Bool) (ha : a.length = n) :
    validPorts (2^n) (2+i*(n+1)+2^n*B) (candidate n i B j a).1 ∧
      validPorts (2^n) (2+i*(n+1)+2^n*B) (candidate n i B j a).2 := by
  constructor
  · constructor
    · intro k h
      obtain ⟨_,_,h⟩ := List.mem_map.mp h
      contradiction
    · intro k h
      obtain ⟨r,hr,he⟩ := List.mem_map.mp h
      simp only [List.mem_range] at hr
      simp only [Sum.inr.injEq] at he
      have up := Nat.mul_le_mul_right B (show j.val+1 ≤ 2^n from j.isLt)
      rw [Nat.add_mul,Nat.one_mul] at up
      omega
  · constructor
    · intro l h
      simp only [candidate,List.mem_append,List.mem_singleton,List.mem_map] at h
      rcases h with ⟨b,_,q⟩ | q
      · cases b <;> simp [constPort] at q
      · simp only [Sum.inl.injEq] at q
        rw [q,← ha]
        exact rank_lt a
    · intro l h
      simp only [candidate,List.mem_append,List.mem_singleton,List.mem_map] at h
      rcases h with ⟨b,_,q⟩ | q
      · cases b <;> simp [constPort] at q <;> omega
      · contradiction

theorem candidate_run (n i B : ℕ) (j : Fin (2^n)) (a table old : List Bool)
    (hlen : old.length = i*(n+1)) (rows : List (List Bool))
    (shape : rows.length = 2^n) (widths : ∀ row ∈ rows, row.length = B) :
    let p := candidate n i B j a
    let read := readPort table ([false,true]++old++rows.flatten)
    p.1.map read = rows[j.val]'(by rw [shape]; exact j.isLt) ∧
      p.2.map read = a++[label table a] := by
  dsimp only
  have hi : j.val < rows.length := by rw [shape]; exact j.isLt
  constructor
  · apply List.ext_getElem
    · have h := widths rows[j.val] (List.getElem_mem hi)
      simpa [candidate] using h.symm
    · intro k hk ht
      simp only [candidate,List.map_map,List.getElem_map,List.getElem_range,Function.comp_apply,readPort]
      have split : ([false,true]++old).length = 2+i*(n+1) := by
        simp only [List.length_append,List.length_cons,List.length_nil,hlen]
      rw [List.getElem?_append_right (by omega),show 2+i*(n+1)+j.val*B+k-([false,true]++old).length =
        j.val*B+k by omega,flat_get rows B j.val k widths hi]
      · simp [List.getElem?_eq_getElem ht]
      · simpa [widths _ (List.getElem_mem hi)] using ht
  · simp only [candidate,List.map_append,List.map_map,List.map_cons,List.map_nil]
    have h : readPort table ([false,true]++old++rows.flatten) ∘ constPort = id := by
      rw [List.append_assoc]
      exact funext (constant_read table (old++rows.flatten))
    rw [h]
    simp [label,readPort]

end OMA.GapConsumerStageCandidates

/- From GapConsumerAddressProjection. -/

/- Project a finished working circuit onto the addresses of its sample slots. -/

namespace OMA.GapConsumerAddressProjection

open OMA.GapLocalCompiler OMA.GapConsistencyLanguage
open OMA.GapSequentialCircuits (project project_valid project_run)
open OMA.GapConsumerStageCandidates (flat_get)

/-- The address reshaping used by the anti-checker target. -/
def addresses (n t : ℕ) (g : MultiCircuit) (table : List Bool) : List (List Bool) :=
  let output := runMulti g table
  (List.range t).map (fun i => List.ofFn (fun j : Fin n => output[i*n+j.val]?.getD false))

private def layout (n t : ℕ) (g : MultiCircuit) (gLength : g.2.length = 2+t*(n+1)) :
    List (List (Fin g.2.length)) :=
  List.ofFn (fun i : Fin t => List.ofFn (fun j : Fin n =>
    ⟨2+i.val*(n+1)+j.val,by
      have h := Nat.mul_le_mul_right (n+1) (show i.val+1 ≤ t by omega)
      rw [Nat.add_mul,Nat.one_mul] at h
      rw [gLength]
      omega⟩))

/-- Keep all address bits, dropping the two constants and each sample label. -/
def projectAddresses (n t : ℕ) (g : MultiCircuit) (gLength : g.2.length = 2+t*(n+1)) : MultiCircuit :=
  project g (layout n t g gLength).flatten

theorem projectAddresses_valid (n t input : ℕ) (g : MultiCircuit)
    (gLength : g.2.length = 2+t*(n+1)) (hg : validMulti input g) :
    validMulti input (projectAddresses n t g gLength) :=
  project_valid input g _ hg

theorem projectAddresses_gates (n t : ℕ) (g : MultiCircuit)
    (gLength : g.2.length = 2+t*(n+1)) :
    (projectAddresses n t g gLength).1 = g.1 := rfl

private theorem layout_width (n t : ℕ) (g : MultiCircuit) (gLength : g.2.length = 2+t*(n+1)) :
    ∀ row ∈ layout n t g gLength, row.length = n := by
  intro row mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  simp

private theorem flatten_length {α : Type} (rows : List (List α)) (width : ℕ)
    (widths : ∀ row ∈ rows, row.length = width) :
    rows.flatten.length = rows.length*width := by
  induction rows with
  | nil => simp
  | cons row tail ih =>
    have head := widths row List.mem_cons_self
    have rest := ih (fun r hr => widths r (List.mem_cons_of_mem _ hr))
    simp only [List.flatten_cons,List.length_append,List.length_cons,head,rest,Nat.succ_mul]
    omega

theorem projectAddresses_length (n t : ℕ) (g : MultiCircuit)
    (gLength : g.2.length = 2+t*(n+1)) :
    (projectAddresses n t g gLength).2.length = t*n := by
  simp only [projectAddresses, project, List.length_map]
  rw [flatten_length _ n (layout_width n t g gLength)]
  simp [layout]

private theorem layout_bit (n t i j : ℕ) (g : MultiCircuit) (gLength : g.2.length = 2+t*(n+1))
    (hi : i < t) (hj : j < n) :
    ∃ q : Fin g.2.length, (layout n t g gLength).flatten[i*n+j]? = some q ∧
      q.val = 2+i*(n+1)+j := by
  have hrow : i < (layout n t g gLength).length := by simpa [layout] using hi
  rw [flat_get _ n i j (layout_width n t g gLength) hrow hj]
  have jrow : j < (layout n t g gLength)[i].length := by simpa [layout] using hj
  rw [List.getElem?_eq_getElem jrow]
  simp [layout]

private theorem payload_flatten (samples : List Sample) :
    payload samples = (samples.map (fun sample => sample.1++[sample.2])).flatten := by
  induction samples with
  | nil => rfl
  | cons sample rest ih =>
    change (sample.1++[sample.2]) ++ payload rest =
      (sample.1++[sample.2]) ++ (rest.map (fun sample => sample.1++[sample.2])).flatten
    rw [ih]

private theorem payload_bit (n t i j : ℕ) (samples : List Sample) (hs : shape n t samples)
    (hi : i < samples.length) (hj : j < n) :
    (payload samples)[i*(n+1)+j]? = samples[i].1[j]? := by
  let rows := samples.map (fun sample => sample.1++[sample.2])
  have rowWidths : ∀ row ∈ rows, row.length = n+1 := by
    intro row mem
    obtain ⟨sample,hm,rfl⟩ := List.mem_map.mp mem
    simp [hs.2 sample hm]
  have rowIndex : i < rows.length := by simpa [rows] using hi
  have index : j < samples[i].1.length := by
    rwa [hs.2 samples[i] (List.getElem_mem hi)]
  have e : payload samples = rows.flatten := payload_flatten samples
  rw [e, flat_get rows (n+1) i j rowWidths rowIndex (by omega)]
  simp only [rows,List.getElem_map]
  rw [List.getElem?_append_left index]

/-- Reshaping the projected output recovers the input samples' addresses in order. -/
theorem projectAddresses_run (n t : ℕ) (g : MultiCircuit)
    (gLength : g.2.length = 2+t*(n+1)) (table : List Bool)
    (samples : List Sample) (hs : shape n t samples)
    (prefixEq : runMulti g table = [false,true]++payload samples) :
    addresses n t (projectAddresses n t g gLength) table = samples.map Prod.fst := by
  apply List.ext_getElem
  · simp [addresses, hs.1]
  · intro i hi ht
    have it : i < t := by simpa [addresses] using hi
    have sampleIndex : i < samples.length := by simpa using ht
    have nbits : samples[i].1.length = n := hs.2 samples[i] (List.getElem_mem sampleIndex)
    simp only [addresses,List.getElem_map,List.getElem_range]
    apply List.ext_getElem
    · simpa using nbits.symm
    · intro j hj hb
      have jn : j < n := by simpa using hj
      simp only [List.getElem_ofFn]
      obtain ⟨q,hq,pos⟩ := layout_bit n t i j g gLength it jn
      rw [projectAddresses, project_run, List.getElem?_map, hq, Option.map_some, Option.getD_some,
        prefixEq, pos]
      rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
      simp only [List.length_cons,List.length_nil, show 2+i*(n+1)+j-2 = i*(n+1)+j by omega]
      rw [payload_bit n t i j samples hs sampleIndex jn]
      simp [List.getElem?_eq_getElem hb]

/-- The output vector itself is the concatenation of the sample addresses. -/
theorem projectAddresses_output (n t : ℕ) (g : MultiCircuit)
    (gLength : g.2.length = 2+t*(n+1)) (table : List Bool)
    (samples : List Sample) (hs : shape n t samples)
    (prefixEq : runMulti g table = [false,true]++payload samples) :
    runMulti (projectAddresses n t g gLength) table = (samples.map Prod.fst).flatten := by
  have widths : ∀ row ∈ samples.map Prod.fst, row.length = n := by
    intro row h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact hs.2 p hp
  have lengthOut : (runMulti (projectAddresses n t g gLength) table).length = t*n := by
    rw [length_runMulti, projectAddresses_length]
  have lengthFlat : (samples.map Prod.fst).flatten.length = t*n := by
    rw [flatten_length _ n widths]
    simp [hs.1]
  apply List.ext_getElem
  · omega
  · intro k hk hl
    by_cases hn : n = 0
    · have h0 : (runMulti (projectAddresses n t g gLength) table).length = 0 := by
        simpa [hn] using lengthOut
      omega
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn
      have kt : k < t*n := by omega
      have it : k/n < t := (Nat.div_lt_iff_lt_mul hn').2 (by simpa [Nat.mul_comm] using kt)
      have jn : k%n < n := Nat.mod_lt _ hn'
      have kval : k/n*n+k%n = k := by simpa [Nat.mul_comm] using Nat.div_add_mod k n
      have row : k/n < (samples.map Prod.fst).length := by simpa [hs.1] using it
      have member : k/n < samples.length := by simpa [hs.1] using it
      have flat := flat_get (samples.map Prod.fst) n (k/n) (k%n) widths row jn
      rw [kval] at flat
      have out := layout_bit n t (k/n) (k%n) g gLength it jn
      obtain ⟨q,hq,pos⟩ := out
      rw [kval] at hq
      have left : (runMulti (projectAddresses n t g gLength) table)[k]? =
          samples[k/n].1[k%n]? := by
        rw [projectAddresses, project_run, List.getElem?_map, hq, Option.map_some,
          prefixEq, pos]
        rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
        simp only [List.length_cons,List.length_nil,
          show 2+(k/n)*(n+1)+k%n-2 = (k/n)*(n+1)+k%n by omega]
        rw [payload_bit n t (k/n) (k%n) samples hs member jn]
        have hindex : k%n < samples[k/n].1.length := by
          rw [hs.2 samples[k/n] (List.getElem_mem member)]
          exact jn
        simp [List.getElem?_eq_getElem hindex]
      have right : ((samples.map Prod.fst).flatten)[k]? = samples[k/n].1[k%n]? := by
        simpa only [List.getElem_map] using flat
      rw [List.getElem?_eq_getElem hk] at left
      rw [List.getElem?_eq_getElem hl] at right
      exact Option.some.inj (left.trans right.symm)

end OMA.GapConsumerAddressProjection

/- From GapConsumerIteration. -/

/- Iteration of arbitrary sample-extending circuit stages. -/
namespace OMA.GapConsumerIteration
open GapLocalCompiler GapConsistencyLanguage GapSequentialCircuits GapConsumerAddressProjection

def Stage (n t cost : ℕ) (step : List Bool → List Sample → Sample → Prop) : Prop :=
  ∀ i < t, ∀ g : MultiCircuit, validMulti (2^n) g → g.2.length = 2+i*(n+1) →
    ∃ out : MultiCircuit, validMulti (2^n) out ∧ out.2.length = 2+(i+1)*(n+1) ∧
      out.1.length ≤ g.1.length+cost ∧
      ∀ x : List Bool, x.length = 2^n → ∀ ps : List Sample, shape n i ps →
        runMulti g x = [false,true]++payload ps →
        ∃ p : Sample, p.1.length = n ∧ step x ps p ∧
          runMulti out x = [false,true]++payload (ps++[p])

theorem compile_prefix (n t cost : ℕ) (step : List Bool → List Sample → Sample → Prop)
    (stage : Stage n t cost step) (i : ℕ) (hi : i ≤ t) :
    ∃ g : MultiCircuit, validMulti (2^n) g ∧ g.2.length = 2+i*(n+1) ∧
      g.1.length ≤ 2+i*cost ∧
      ∀ x : List Bool, x.length = 2^n →
        ∃ ps : List Sample, shape n i ps ∧ runMulti g x = [false,true]++payload ps ∧
          ∀ j (h : j < ps.length), step x (ps.take j) ps[j] := by
  induction i with
  | zero =>
    refine ⟨constants (2^n), constants_valid _ (by positivity), by simp [constants],
      by simp [constants], ?_⟩
    intro x hx
    exact ⟨[],by simp [shape],by simp [constants_run _ x hx,payload],by simp⟩
  | succ i ih =>
    obtain ⟨g,hg,hwidth,hcost,hrun⟩ := ih (by omega)
    obtain ⟨out,hout,ow,oc,stepOut⟩ := stage i (by omega) g hg hwidth
    refine ⟨out,hout,ow,?_,?_⟩
    · have bound := oc.trans (Nat.add_le_add_right hcost cost)
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using bound
    · intro x hx
      obtain ⟨ps,shapePs,runPs,trace⟩ := hrun x hx
      obtain ⟨p,hp,hstep,runOut⟩ := stepOut x hx ps shapePs runPs
      refine ⟨ps++[p],?_,runOut,?_⟩
      · constructor
        · simp [shapePs.1]
        · intro q hq
          rcases (show q ∈ ps ∨ q = p by simpa using hq) with hq | rfl
          · exact shapePs.2 q hq
          · exact hp
      · intro j hj
        by_cases h : j < ps.length
        · simpa [List.take_append_of_le_length (Nat.le_of_lt h),
            List.getElem_append_left h] using trace j h
        · have eq : j = ps.length := by simp at hj; omega
          subst j
          simpa using hstep

theorem finish (n t cost : ℕ) (step : List Bool → List Sample → Sample → Prop)
    (stage : Stage n t cost step) :
    ∃ g : MultiCircuit, validMulti (2^n) g ∧ g.2.length = t*n ∧
      g.1.length ≤ 2+t*cost ∧
      ∀ x : List Bool, x.length = 2^n →
        ∃ ps : List Sample, shape n t ps ∧ runMulti g x = (ps.map Prod.fst).flatten ∧
          ∀ j (h : j < ps.length), step x (ps.take j) ps[j] := by
  obtain ⟨g,hg,hw,hcost,hrun⟩ := compile_prefix n t cost step stage t le_rfl
  refine ⟨projectAddresses n t g hw, projectAddresses_valid _ _ _ _ _ hg,
    projectAddresses_length _ _ _ _, ?_, ?_⟩
  · simpa [projectAddresses_gates] using hcost
  · intro x hx
    obtain ⟨ps,shapePs,runPs,trace⟩ := hrun x hx
    exact ⟨ps,shapePs,projectAddresses_output n t g hw x ps shapePs runPs,trace⟩

end OMA.GapConsumerIteration

/- From GapConsumerIterationExact. -/

namespace OMA.GapConsumerIterationExact

theorem exact_H3 : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1.H3 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1.H3
  dsimp only
  intro n t cost step stage
  exact GapConsumerIteration.finish n t cost step stage

end OMA.GapConsumerIterationExact

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1.H3 :=
  OMA.GapConsumerIterationExact.exact_H3
