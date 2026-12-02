import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H2_R1

-- Credit: @NotoriousPyro

/-!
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

/- A full binary selector tree with three B₂ gates per internal node. -/

namespace GapMuxProof

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev Circuit := List Gate × ℕ

private def bit (w : List Bool) (i : ℕ) : Bool := w[i]?.getD false

private def advance (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (bit w g.2.1) (bit w g.2.2)]

private def eval (w : List Bool) (gs : List Gate) : List Bool := gs.foldl advance w

private def validGates (length : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < length+i ∧ gs[i].2.2 < length+i

private def node (select left right first : ℕ) : List Gate :=
  [(fun s b => !s && b, select, left), (Bool.and, select, right), (Bool.or, first, first+1)]

private def tree : ℕ → ℕ → ℕ → ℕ → Circuit
  | 0, offset, _, _ => ([], offset)
  | n+1, offset, select, first =>
    let left := tree n offset (select+1) first
    let right := tree n (offset+2^n) (select+1) (first+left.1.length)
    let next := first+left.1.length+right.1.length
    (left.1 ++ right.1 ++ node select left.2 right.2 next, next+2)

private theorem bit_old (w extra : List Bool) (i : ℕ) (hi : i < w.length) :
    bit (w ++ extra) i = bit w i := by simp [bit, List.getElem?_append_left hi]

private theorem bit_last (w : List Bool) (b : Bool) : bit (w ++ [b]) w.length = b := by
  simp [bit]

private theorem length_eval (w : List Bool) (gs : List Gate) :
    (eval w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [eval]
  | cons g gs ih =>
    change (eval (advance w g) gs).length = _
    rw [ih]
    simp [advance]
    omega

private theorem bit_eval_old (w : List Bool) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    bit (eval w gs) i = bit w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change bit (eval (advance w g) gs) i = bit w i
    have h : i < (advance w g).length := by simp [advance]; omega
    rw [ih (advance w g) h]
    exact bit_old _ _ _ hi

private theorem valid_append (length : ℕ) (gs hs : List Gate)
    (hg : validGates length gs) (hh : validGates (length+gs.length) hs) :
    validGates length (gs++hs) := by
  intro i hi
  by_cases h : i < gs.length
  · rw [List.getElem_append_left h]
    exact hg i h
  · have left : gs.length ≤ i := by omega
    rw [List.getElem_append_right left]
    have pos : i-gs.length < hs.length := by simp at hi; omega
    have h' := hh (i-gs.length) pos
    have he : length+gs.length+(i-gs.length) = length+i := by omega
    rw [he] at h'
    exact h'

private theorem size_tree (n offset select first : ℕ) :
    (tree n offset select first).1.length = 3*(2^n-1) := by
  induction n generalizing offset select first with
  | zero => rfl
  | succ n ih =>
    simp only [tree, node, List.length_append, List.length_cons, List.length_nil, ih, pow_succ]
    have h : 0 < (2 : ℕ)^n := by positivity
    omega

private theorem valid_node (select left right first : ℕ)
    (hs : select < first) (hl : left < first) (hr : right < first) :
    validGates first (node select left right first) := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i <;> simp [node] <;> omega

private theorem valid_tree (n offset select first : ℕ) (ht : offset+2^n ≤ first)
    (hs : select+n ≤ first) :
    validGates first (tree n offset select first).1 ∧
      (tree n offset select first).2 < first+(tree n offset select first).1.length := by
  induction n generalizing offset select first with
  | zero =>
    simp [tree, validGates]
    omega
  | succ n ih =>
    let l := tree n offset (select+1) first
    let r := tree n (offset+2^n) (select+1) (first+l.1.length)
    let next := first+l.1.length+r.1.length
    change validGates first (l.1++r.1++node select l.2 r.2 next) ∧ next+2 <
      first+(l.1++r.1++node select l.2 r.2 next).length
    rw [pow_succ] at ht
    have vl : validGates first l.1 ∧ l.2 < first+l.1.length := ih offset (select+1) first
      (by omega) (by omega)
    have vr : validGates (first+l.1.length) r.1 ∧ r.2 < next :=
      ih (offset+2^n) (select+1) (first+l.1.length) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · apply valid_append _ _ _ (valid_append _ _ _ vl.1 vr.1)
      simp only [List.length_append]
      rw [← Nat.add_assoc]
      change validGates next (node select l.2 r.2 next)
      apply valid_node <;> dsimp [next] at * <;> omega
    · simp [next, node]
      omega

private theorem eval_node (w : List Bool) (select left right : ℕ)
    (hs : select < w.length) (hr : right < w.length) :
    bit (eval w (node select left right w.length)) (w.length+2) =
      if bit w select then bit w right else bit w left := by
  let first := w ++ [!bit w select && bit w left]
  let second := first ++ [bit w select && bit w right]
  have hSelect : bit first select = bit w select := bit_old _ _ _ hs
  have hRight : bit first right = bit w right := bit_old _ _ _ hr
  have hFirstLen : first.length = w.length+1 := by simp [first]
  have hSecondLen : second.length = w.length+2 := by simp [second, hFirstLen]
  have hLeftOutput : bit second w.length = (!bit w select && bit w left) := by
    calc
      _ = bit first w.length := bit_old _ _ _ (by omega)
      _ = _ := bit_last _ _
  have hRightOutput : bit second (w.length+1) = (bit w select && bit w right) := by
    rw [← hFirstLen]
    exact bit_last _ _
  change bit ((first ++ [bit first select && bit first right]) ++
    [bit (first ++ [bit first select && bit first right]) w.length ||
      bit (first ++ [bit first select && bit first right]) (w.length+1)]) (w.length+2) = _
  rw [hSelect, hRight]
  change bit (second ++ [bit second w.length || bit second (w.length+1)]) (w.length+2) = _
  rw [← hSecondLen, bit_last, hLeftOutput, hRightOutput]
  cases bit w select <;> simp

private def index (a : List Bool) : ℕ :=
  a.foldl (fun j b => 2*j + cond b 1 0) 0

private theorem fold_index (a : List Bool) (k : ℕ) :
    a.foldl (fun j b => 2*j + cond b 1 0) k = 2^a.length*k + index a := by
  induction a generalizing k with
  | nil => simp [index]
  | cons b a ih =>
    simp only [List.foldl_cons, List.length_cons, index, Nat.mul_zero, Nat.zero_add]
    rw [ih, ih, pow_succ]
    ring

private theorem index_cons (b : Bool) (a : List Bool) :
    index (b::a) = 2^a.length * cond b 1 0 + index a := by
  simpa only [index, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using fold_index a (cond b 1 0)

private theorem index_lt (a : List Bool) : index a < 2^a.length := by
  induction a with
  | nil => decide
  | cons b a ih => cases b <;> simp [index_cons, pow_succ] <;> omega

private theorem eval_tree (a w : List Bool) (offset select : ℕ)
    (ht : offset+2^a.length ≤ w.length) (hs : select+a.length ≤ w.length)
    (address : ∀ i < a.length, bit w (select+i) = bit a i) :
    bit (eval w (tree a.length offset select w.length).1) (tree a.length offset select w.length).2 =
      bit w (offset+index a) := by
  induction a generalizing w offset select with
  | nil => simp [tree, eval, index]
  | cons b a ih =>
    let l := tree a.length offset (select+1) w.length
    let wL := eval w l.1
    let r := tree a.length (offset+2^a.length) (select+1) (w.length+l.1.length)
    let wR := eval wL r.1
    let next := w.length+l.1.length+r.1.length
    change bit (eval w (l.1++r.1++node select l.2 r.2 next)) (next+2) =
      bit w (offset+index (b::a))
    have hLlen : wL.length = w.length+l.1.length := length_eval _ _
    have hRlen : wR.length = next := by
      change (eval wL r.1).length = next
      rw [length_eval, hLlen]
    simp only [List.length_cons, pow_succ] at ht hs
    have hvL := (valid_tree a.length offset (select+1) w.length (by omega) (by omega)).2
    change l.2 < w.length+l.1.length at hvL
    have hvR := (valid_tree a.length (offset+2^a.length) (select+1)
      (w.length+l.1.length) (by omega) (by omega)).2
    change r.2 < next at hvR
    have firstBit : bit w select = b := by simpa [bit] using address 0 (by simp)
    have addrRest : ∀ i < a.length, bit w (select+1+i) = bit a i := by
      intro i hi
      have h := address (i+1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i, bit] using h
    have lEval : bit wL l.2 = bit w (offset+index a) :=
      ih w offset (select+1) (by omega) (by omega) addrRest
    have rEval : bit wR r.2 = bit wL (offset+2^a.length+index a) := by
      dsimp only [wR, r]
      rw [← hLlen]
      apply ih wL (offset+2^a.length) (select+1) (by omega) (by omega)
      intro i hi
      rw [bit_eval_old w l.1 _ (by omega)]
      exact addrRest i hi
    have rOld : bit wL (offset+2^a.length+index a) = bit w (offset+2^a.length+index a) :=
      bit_eval_old w l.1 _ (by have := index_lt a; omega)
    have selR : bit wR select = b := by
      rw [bit_eval_old wL r.1 _ (by omega), bit_eval_old w l.1 _ (by omega), firstBit]
    have leftR : bit wR l.2 = bit w (offset+index a) := by
      rw [bit_eval_old wL r.1 _ (by omega), lEval]
    have hEval : eval w (l.1++r.1++node select l.2 r.2 next) =
        eval wR (node select l.2 r.2 next) := by
      simp only [eval, List.foldl_append, wR, wL]
    rw [hEval, ← hRlen, eval_node wR select l.2 r.2 (by omega) (by omega),
      selR, leftR, rEval, rOld, index_cons]
    cases b <;> simp [Nat.add_assoc]

set_option maxHeartbeats 1200000 in
/-- The construction also covers zero address bits, with zero gates. -/
theorem all_widths (n : ℕ) :
    ∃ c : Circuit, c.2 < 2^n+n+c.1.length ∧ validGates (2^n+n) c.1 ∧
      c.1.length ≤ 3*(2^n-1) ∧
      ∀ table addr : List Bool, table.length = 2^n → addr.length = n →
        bit (eval (table++addr) c.1) c.2 = bit table (index addr) := by
  let c := tree n 0 (2^n) (2^n+n)
  have v := valid_tree n 0 (2^n) (2^n+n) (by omega) (by omega)
  refine ⟨c, v.2, v.1, (size_tree n 0 _ _).le, ?_⟩
  intro table addr hTable hAddr
  have hLen : (table++addr).length = 2^n+n := by simp [hTable, hAddr]
  have hAddress (i : ℕ) (hi : i < addr.length) :
      bit (table++addr) (2^n+i) = bit addr i := by
    simp [bit, List.getElem?_append_right (by omega : table.length ≤ 2^n+i), hTable]
  have result := eval_tree addr (table++addr) 0 (2^n) (by rw [hAddr, hLen]; omega)
    (by omega) hAddress
  rw [hAddr,hLen] at result
  change bit (eval (table++addr) c.1) c.2 = _ at result
  rw [Nat.zero_add, bit_old _ _ _ (by have h := index_lt addr; rwa [hAddr, ← hTable] at h)] at result
  exact result

end GapMuxProof

theorem GapMuxProof.lookup : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H1 := by
  intro n _
  obtain ⟨c,hOut,hValid,hSize,hRun⟩ := GapMuxProof.all_widths n
  exact ⟨c,⟨hOut,hValid⟩,hSize,hRun⟩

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
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv]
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

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H3 :=
  OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.main GapMuxProof.lookup GapInsertion.solution
