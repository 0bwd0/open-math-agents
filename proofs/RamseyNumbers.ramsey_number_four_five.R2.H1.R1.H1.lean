import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1
import Mathlib

/-!
# Edges of fourteen-vertex Ramsey (4,4)-graphs

We formalize the fourteen-vertex bound in the reduction by @sturdy4days.
The small graph representatives come from Brendan McKay's Ramsey graph catalogue.
The finite classification recursively verifies all one-vertex extensions and every relabeling.
At least four vertices of a hypothetical sparse graph have degree five. Two of those are
nonadjacent. One separates the vertices into five neighbors and eight nonneighbors, and
the other has at most one neighbor among the first five. The remaining cross edges form eight five-bit columns. Lower bounds on their
weights prune the extension search, whose completeness is proved for every such graph.

Lean proof and search certificates by OpenAI Codex for @follperson.
-/

/- The template words encode graph6 column order, with edges (0,1), (0,2), (1,2), and so on. -/
namespace Ramsey14

def edgeIndex (i j : ℕ) := max i j * (max i j - 1) / 2 + min i j

def maskAdj (w i j : ℕ) : Prop := i ≠ j ∧ w.testBit (edgeIndex i j) = true

instance (w i j : ℕ) : Decidable (maskAdj w i j) := inferInstanceAs (Decidable (_ ∧ _))

def maskGraph (n w : ℕ) : SimpleGraph (Fin n) where
  Adj i j := maskAdj w i.val j.val
  symm := ⟨by intro i j h; simpa [maskAdj, edgeIndex, max_comm, min_comm, ne_comm] using h⟩
  loopless := ⟨by intro i; simp [maskAdj]⟩

instance (n w : ℕ) : DecidableRel (maskGraph n w).Adj := fun i j => inferInstanceAs (Decidable (maskAdj w i.val j.val))

def template5Words : List ℕ := [224, 736, 784, 496, 424, 504, 516, 788, 787]

def template6Words : List ℕ := [10592, 26976, 25872, 7952, 14728, 15240, 24852, 15242, 24833, 15169, 16417, 24865, 23137, 12931, 15243]

def template7Words : List ℕ := [480904, 944196, 944204, 483585, 746529, 1581345, 666115, 1714691, 946323]

def template8Words : List ℕ := [153315680, 206327905, 60117131]

end Ramsey14

namespace Ramsey14

/-- The classifying equivalence maps template vertices into the given graph. -/
def Classified (n : ℕ) (ts : List ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 → Gᶜ.CliqueFree 4 →
    ∃ e : Equiv.Perm (Fin n), ∃ w ∈ ts,
      ∀ i j, G.Adj (e i) (e j) ↔ maskAdj w i.val j.val

def Good (n w : ℕ) : Prop := (maskGraph n w).CliqueFree 3 ∧ (maskGraph n w)ᶜ.CliqueFree 4

def GoodChecks (n w : ℕ) : Prop :=
  (∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, ¬ (maskGraph n w).IsClique s) ∧
  (∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, ¬ (maskGraph n w)ᶜ.IsClique s)

lemma goodChecks_iff (n w : ℕ) : GoodChecks n w ↔ Good n w := by
  constructor
  · rintro ⟨h3,h4⟩
    constructor <;> intro s hs
    · exact h3 s (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs.card_eq⟩) hs.isClique
    · exact h4 s (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs.card_eq⟩) hs.isClique
  · rintro ⟨h3,h4⟩
    constructor <;> intro s hs hc
    · exact h3 s ⟨hc,(Finset.mem_powersetCard.mp hs).2⟩
    · exact h4 s ⟨hc,(Finset.mem_powersetCard.mp hs).2⟩

instance (n w : ℕ) : Decidable (Good n w) :=
  by
  have : Decidable (GoodChecks n w) := by unfold GoodChecks; infer_instance
  exact decidable_of_iff (GoodChecks n w) (goodChecks_iff n w)

def extendWord (n w s : ℕ) := w ||| (s <<< (n*(n-1)/2))

def decodePerm (n code : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((code >>> (4*i.val)) % 16) % (n+1), Nat.mod_lt _ (by omega)⟩

def certificateCheck (n source : ℕ) (targets : List ℕ) (cert : ℕ) : Prop :=
  Good (n+1) source →
    cert%16 < targets.length ∧ Function.Injective (decodePerm n (cert/16)) ∧
    ∀ i j : Fin (n+1), maskAdj source (decodePerm n (cert/16) i).val
      (decodePerm n (cert/16) j).val ↔ maskAdj targets[cert%16]! i.val j.val

instance (n source : ℕ) (targets : List ℕ) (cert : ℕ) :
    Decidable (certificateCheck n source targets cert) :=
  inferInstanceAs (Decidable (_ → _ ∧ _ ∧ _))


/-- Pack a prescribed finite Boolean string, least significant bit first. -/
def packBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (packBits n (fun i => f (i+1)))

lemma packBits_bound (n : ℕ) (f : ℕ → Bool) : packBits n f < 2^n := by
  induction n generalizing f with
  | zero => simp [packBits]
  | succ n ih =>
    have h := ih (fun i => f (i+1))
    cases h0 : f 0 <;> simp only [packBits,h0,Nat.bit_false,Nat.bit_true,pow_succ] <;> omega

lemma packBits_bit (n : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i<n) :
    (packBits n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [packBits]
    | succ i => simpa [packBits, Nat.testBit_bit_succ] using ih (fun j => f (j+1)) i (by omega)

end Ramsey14

namespace Ramsey14

lemma certificate_sound {n source cert : ℕ} {targets : List ℕ}
    (h : certificateCheck n source targets cert) (hg : Good (n+1) source) :
    ∃ e : Equiv.Perm (Fin (n+1)), ∃ w ∈ targets,
      ∀ i j, (maskGraph (n+1) source).Adj (e i) (e j) ↔ maskAdj w i.val j.val := by
  obtain ⟨hi,hinj,ha⟩ := h hg
  let e := Equiv.ofBijective (decodePerm n (cert/16))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩)
  refine ⟨e,targets[cert%16]!,?_,?_⟩
  · simpa only [getElem!_pos targets (cert%16) hi] using List.getElem_mem (show cert%16<targets.length from hi)
  · exact ha

lemma free_comap {V W : Type*} (G : SimpleGraph W) (f : V ↪ W) {r : ℕ}
    (h : G.CliqueFree r) : (G.comap f).CliqueFree r :=
  h.comap (SimpleGraph.Embedding.comap f G).isContained

lemma compl_comap {V W : Type*} (G : SimpleGraph W) (f : V ↪ W) :
    (G.comap f)ᶜ = Gᶜ.comap f := by
  ext i j
  simp only [SimpleGraph.compl_adj,SimpleGraph.comap_adj,f.injective.ne_iff]

/-- Extend a permutation of the initial segment, fixing the final vertex. -/
def liftPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

@[simp] lemma liftPerm_castSucc {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm e i.castSucc = (e i).castSucc := by simp [liftPerm]

@[simp] lemma liftPerm_last {n : ℕ} (e : Equiv.Perm (Fin n)) :
    liftPerm e (Fin.last n) = Fin.last n := by simp [liftPerm]

private theorem index_bound_finite : ∀ n i j : Fin 9,
    i.val<n.val → j.val<n.val → i.val≠j.val → edgeIndex i.val j.val < n.val*(n.val-1)/2 := by
  decide +kernel

lemma edgeIndex_bound {n i j : ℕ} (hn : n≤8) (hi : i<n) (hj : j<n) (hne : i≠j) :
    edgeIndex i j < n*(n-1)/2 :=
  index_bound_finite ⟨n,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ hi hj hne

lemma extend_old {n w s i j : ℕ} (hn : n≤8) (hi : i<n) (hj : j<n) :
    maskAdj (extendWord n w s) i j ↔ maskAdj w i j := by
  by_cases he : i=j
  · subst j; simp [maskAdj]
  have hb := edgeIndex_bound hn hi hj he
  simp [maskAdj,extendWord,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.not_le_of_gt hb]

lemma extend_last {n w s i : ℕ} (hw : w<2^(n*(n-1)/2)) (hi : i<n) :
    maskAdj (extendWord n w s) i n ↔ s.testBit i = true := by
  have ix : edgeIndex i n = n*(n-1)/2+i := by
    simp [edgeIndex,max_eq_right hi.le,min_eq_left hi.le]
  have hb : w<2^(n*(n-1)/2+i) := hw.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  simp [maskAdj,extendWord,ix,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_eq_false_of_lt hb,hi.ne]

lemma maskAdj_symm (w i j : ℕ) : maskAdj w i j ↔ maskAdj w j i := by
  simp [maskAdj,edgeIndex,max_comm,min_comm,ne_comm]

/-- A finite check for one added vertex suffices to classify the next order. -/
theorem classify_step {n : ℕ} {parents targets : List ℕ} (hn : n≤8)
    (old : Classified n parents)
    (bounds : ∀ w∈parents, w<2^(n*(n-1)/2))
    (checked : ∀ r : Fin parents.length, ∀ s : Fin (2^n),
      Good (n+1) (extendWord n parents[r.val]! s.val) →
      ∃ e : Equiv.Perm (Fin (n+1)), ∃ w∈targets,
        ∀ i j, (maskGraph (n+1) (extendWord n parents[r.val]! s.val)).Adj (e i) (e j) ↔
          maskAdj w i.val j.val) : Classified (n+1) targets := by
  intro G _ h3 h4
  let f : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc,Fin.castSucc_injective n⟩
  let H := G.comap f
  have hh3 : H.CliqueFree 3 := free_comap G f h3
  have hh4 : Hᶜ.CliqueFree 4 := by rw [show Hᶜ=Gᶜ.comap f from compl_comap G f]; exact free_comap Gᶜ f h4
  obtain ⟨e,w,hw,he⟩ := old H hh3 hh4
  obtain ⟨r,hr,hrw⟩ := List.getElem_of_mem hw
  have hrw' : parents[r]! = w := by simpa only [getElem!_pos parents r hr] using hrw
  let E := liftPerm e
  let bits : ℕ → Bool := fun i => if h:i<n then decide (G.Adj ((e ⟨i,h⟩).castSucc) (Fin.last n)) else false
  let s := packBits n bits
  have sb : s<2^n := packBits_bound n bits
  let K := G.comap E
  have oldAdj (i j : Fin n) : K.Adj i.castSucc j.castSucc ↔ maskAdj w i.val j.val := by
    simpa [K,E,H,f] using he i j
  have lastAdj (i : Fin n) : K.Adj i.castSucc (Fin.last n) ↔ s.testBit i.val=true := by
    rw [show s.testBit i.val=bits i.val from packBits_bit n bits i.val i.isLt]
    simp [K,E,bits,i.isLt]
  have eqK : K = maskGraph (n+1) (extendWord n w s) := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [K,maskGraph,maskAdj]
      · rw [K.adj_comm]
        change K.Adj j.castSucc (Fin.last n) ↔ maskAdj (extendWord n w s) n j.val
        rw [maskAdj_symm]
        exact (lastAdj j).trans (extend_last (bounds w hw) j.isLt).symm
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (lastAdj i).trans (extend_last (bounds w hw) i.isLt).symm
      · exact (oldAdj i j).trans (extend_old hn i.isLt j.isLt).symm
  have kgood : Good (n+1) (extendWord n w s) := by
    rw [Good,←eqK]
    exact ⟨free_comap G E.toEmbedding h3,by change (G.comap E.toEmbedding)ᶜ.CliqueFree 4; rw [compl_comap]; exact free_comap Gᶜ E.toEmbedding h4⟩
  obtain ⟨q,v,hv,hq'⟩ := checked ⟨r,hr⟩ ⟨s,sb⟩ (by simpa only [hrw'] using kgood)
  refine ⟨q.trans E,v,hv,?_⟩
  intro i j
  have h := hq' i j
  change (maskGraph (n+1) (extendWord n parents[r]! s)).Adj (q i) (q j) ↔ maskAdj v i.val j.val at h
  rw [hrw',←eqK] at h
  exact h

end Ramsey14

namespace Ramsey14
def template0Words : List ℕ := [0]
def template1Words : List ℕ := [0]
def template2Words : List ℕ := [0, 1]
def template3Words : List ℕ := [0, 1, 3]
def template4Words : List ℕ := [1, 3, 11, 12, 13, 30]

def packedCertificate (data : Array ℕ) (i : ℕ) : ℕ := (data[i/32]! >>> (36*(i%32))) % 2^36

def certificateData1 : Array ℕ := #[0x0]
def certificate1 (r s : ℕ) := packedCertificate certificateData1 (r*1+s)

def certificateData2 : Array ℕ := #[0x101000000100]
def certificate2 (r s : ℕ) := packedCertificate certificateData2 (r*2+s)

def certificateData3 : Array ℕ := #[0x2012000002102000002101000001022000000211000001201000002100]
def certificate3 (r s : ℕ) := packedCertificate certificateData3 (r*4+s)

def certificateData4 : Array ℕ := #[0x21305000000000000013204000000000000023104000032102000032101000000000000002314000012304000013203000000000000023011000023101000032100000021032000002131000012031000010320000021031000020310000021300000000000]
def certificate4 (r s : ℕ) := packedCertificate certificateData4 (r*8+s)

def certificateData5 : Array ℕ := #[0x402133000000000000402314000000000000401324000043211000043210000000000000421037000000000000204132000000000000104232000000000000000000000000000000410321000401321000410320000000000000413022000403122000431026000000000000412032000402132000421036000000000000000000000000000000000000, 0x324014000000000000314024000000000000321400000000000000000000000204134000230410000104234000130420000021430000213046000000000000403215000000000000043213000000000000043123000000000000034211000000000000042133000000000000024311000000000000014321000000000000000000, 0x324105000000000000000000000000000000321043000000000000000000000000000000231043000104325000103243000013243000132047000000000000000000000000000000423108000000000000134023000000000000310424000000000000000000000024133000201434000000000000103421000012431000102342]
def certificate5 (r s : ℕ) := packedCertificate certificateData5 (r*16+s)

def certificateData6 : Array ℕ := #[0x543102400345120000345021000000000000542103400245130000245031000000000000154032b004105328004015328000000000, 0x5431025004315021004305121000000000005410239004253103004253013000000000004531024004312502004302512000000000, 0x5413021000000000004530122000000000000000000000000000005324011000000000000000000000000000003540212000000000005432103002453106003542100000000000004531200000000000004321508000000000, 0x432105900000000000542103700214530500425013c00421305100415023c004123051004302154000000000, 0x403521300000000000000000000000000000000000000000000000000000000314520300000000000000000000524103c00213540400204531400243105200124530d001342500000432510000000000, 0x215430e004321057004320157004321055004310257004312055004302155000000000, 0x542310200000000000541320200000000000540321800000000000000000000000000000532410200000000000531420200000000000530421800000000000000000000000000000520143800000000000510243800000000000432150a000000000, 0x415320500000000000415320400000000000000000000000000000325410500000000000000000000000000000325410400000000000000000000000000000235410400000000000145320400000000000432150b000000000, 0x4153209004052319004103253000000000000000000000000000003254109000000000000000000003051429003204153000000000002150439000000000002314053000000000001423053000432153004321056]
def certificate6 (r s : ℕ) := packedCertificate certificateData6 (r*32+s)

def certificateData7 : Array ℕ := #[0x63150247000000000030462513000000000062041357021563403000000000000000000012536406000000000000000000000000000, 0x0, 0x64530120000000000043520611000000000065421030052431601000000000000000000054321067000000000000000000000000000, 0x0, 0x65401321000000000000000000000000000000000000000000000065302411000000000000000000000000000000000000000000000065042134000000000052640313000000000051630423000000000000000000000000000, 0x0, 0x54612030000000000054260134000000000000000000000000000053621040000000000000000000000000000053160244000000000021654302021564301052061437000000000051062347000000000054321063000000000, 0x0, 0x65210342000000000052143607000000000051243607000000000000000000000000000, 0x0, 0x21546308000000000032540612000000000031540622000000000000000000000000000, 0x0, 0x43652101000000000000000000000000000000000000000000000041625301000000000043152603000000000000000000000000000032615401000000000000000000000000000034251603000000000000000000000000000025341603000000000015432603000000000054321605000000000, 0x52643101000000000051634201000000000052143603000000000, 0x54321068000000000000000000000000000, 0x0, 0x65432103065432013035642105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x32654108032645018054321062000000000041530260050431260054321061000000000041520360050421360054231061000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x31546200000000000000000000000000000000000000002546130000000000000000000000000000000000000000000000, 0x0, 0x42653104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030625414000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x51643204000000000000000000, 0x0, 0x0]
def certificate7 (r s : ℕ) := packedCertificate certificateData7 (r*64+s)

def certificateData8 : Array ℕ := #[0x241657302000000000000000000000000000165043270000000000000000000000000000, 0x0, 0x0, 0x0, 0x274563010000000000174653020000000000465321071000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x376201541000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x163574200000000000000000000000000000000000000260574130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def certificate8 (r s : ℕ) := packedCertificate certificateData8 (r*128+s)
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck1_0 : ∀ s : Fin 1,
    certificateCheck 0 (extendWord 0 template0Words[0]! s.val)
      template1Words (certificate1 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck1 (r : Fin template0Words.length) (s : Fin 1) :
    certificateCheck 0 (extendWord 0 template0Words[r.val]! s.val)
      template1Words (certificate1 r.val s.val) := by
  fin_cases r
  · exact classCheck1_0 s
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck2_0 : ∀ s : Fin 2,
    certificateCheck 1 (extendWord 1 template1Words[0]! s.val)
      template2Words (certificate2 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck2 (r : Fin template1Words.length) (s : Fin 2) :
    certificateCheck 1 (extendWord 1 template1Words[r.val]! s.val)
      template2Words (certificate2 r.val s.val) := by
  fin_cases r
  · exact classCheck2_0 s
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck3_0 : ∀ s : Fin 4,
    certificateCheck 2 (extendWord 2 template2Words[0]! s.val)
      template3Words (certificate3 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck3_1 : ∀ s : Fin 4,
    certificateCheck 2 (extendWord 2 template2Words[1]! s.val)
      template3Words (certificate3 1 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck3 (r : Fin template2Words.length) (s : Fin 4) :
    certificateCheck 2 (extendWord 2 template2Words[r.val]! s.val)
      template3Words (certificate3 r.val s.val) := by
  fin_cases r
  · exact classCheck3_0 s
  · exact classCheck3_1 s
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck4_0 : ∀ s : Fin 8,
    certificateCheck 3 (extendWord 3 template3Words[0]! s.val)
      template4Words (certificate4 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck4_1 : ∀ s : Fin 8,
    certificateCheck 3 (extendWord 3 template3Words[1]! s.val)
      template4Words (certificate4 1 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck4_2 : ∀ s : Fin 8,
    certificateCheck 3 (extendWord 3 template3Words[2]! s.val)
      template4Words (certificate4 2 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck4 (r : Fin template3Words.length) (s : Fin 8) :
    certificateCheck 3 (extendWord 3 template3Words[r.val]! s.val)
      template4Words (certificate4 r.val s.val) := by
  fin_cases r
  · exact classCheck4_0 s
  · exact classCheck4_1 s
  · exact classCheck4_2 s
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck5_0 : ∀ s : Fin 16,
    certificateCheck 4 (extendWord 4 template4Words[0]! s.val)
      template5Words (certificate5 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck5_1 : ∀ s : Fin 16,
    certificateCheck 4 (extendWord 4 template4Words[1]! s.val)
      template5Words (certificate5 1 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck5_2 : ∀ s : Fin 16,
    certificateCheck 4 (extendWord 4 template4Words[2]! s.val)
      template5Words (certificate5 2 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck5_3 : ∀ s : Fin 16,
    certificateCheck 4 (extendWord 4 template4Words[3]! s.val)
      template5Words (certificate5 3 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck5_4 : ∀ s : Fin 16,
    certificateCheck 4 (extendWord 4 template4Words[4]! s.val)
      template5Words (certificate5 4 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck5_5 : ∀ s : Fin 16,
    certificateCheck 4 (extendWord 4 template4Words[5]! s.val)
      template5Words (certificate5 5 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck5 (r : Fin template4Words.length) (s : Fin 16) :
    certificateCheck 4 (extendWord 4 template4Words[r.val]! s.val)
      template5Words (certificate5 r.val s.val) := by
  fin_cases r
  · exact classCheck5_0 s
  · exact classCheck5_1 s
  · exact classCheck5_2 s
  · exact classCheck5_3 s
  · exact classCheck5_4 s
  · exact classCheck5_5 s
end Ramsey14

namespace Ramsey14
theorem classified0 : Classified 0 template0Words := by
  intro G _ _ _
  refine ⟨Equiv.refl _,0,by decide,?_⟩
  intro i; exact Fin.elim0 i
theorem classified1 : Classified 1 template1Words := by
  apply classify_step (by decide) classified0 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck1 r s) hg
theorem classified2 : Classified 2 template2Words := by
  apply classify_step (by decide) classified1 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck2 r s) hg
theorem classified3 : Classified 3 template3Words := by
  apply classify_step (by decide) classified2 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck3 r s) hg
theorem classified4 : Classified 4 template4Words := by
  apply classify_step (by decide) classified3 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck4 r s) hg
theorem classified5 : Classified 5 template5Words := by
  apply classify_step (by decide) classified4 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck5 r s) hg

theorem classify5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (card : Fintype.card V = 5)
    (h3 : G.CliqueFree 3) (h4 : Gᶜ.CliqueFree 4) :
    ∃ e : Fin 5 ≃ V, ∃ w∈template5Words,
      ∀ i j, G.Adj (e i) (e j) ↔ maskAdj w i.val j.val := by
  let E : Fin 5 ≃ V := (Fintype.equivFinOfCardEq card).symm
  have a3 : (G.comap E).CliqueFree 3 := free_comap G E.toEmbedding h3
  have a4 : (G.comap E)ᶜ.CliqueFree 4 := by
    change (G.comap E.toEmbedding)ᶜ.CliqueFree 4
    rw [compl_comap]
    exact free_comap Gᶜ E.toEmbedding h4
  obtain ⟨q,w,hw,hq⟩ := classified5 (G.comap E) a3 a4
  exact ⟨q.trans E,w,hw,hq⟩
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_0 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[0]! s.val)
      template6Words (certificate6 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_1 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[1]! s.val)
      template6Words (certificate6 1 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_2 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[2]! s.val)
      template6Words (certificate6 2 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_3 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[3]! s.val)
      template6Words (certificate6 3 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_4 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[4]! s.val)
      template6Words (certificate6 4 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_5 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[5]! s.val)
      template6Words (certificate6 5 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_6 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[6]! s.val)
      template6Words (certificate6 6 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_7 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[7]! s.val)
      template6Words (certificate6 7 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck6_8 : ∀ s : Fin 32,
    certificateCheck 5 (extendWord 5 template5Words[8]! s.val)
      template6Words (certificate6 8 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck6 (r : Fin template5Words.length) (s : Fin 32) :
    certificateCheck 5 (extendWord 5 template5Words[r.val]! s.val)
      template6Words (certificate6 r.val s.val) := by
  fin_cases r
  · exact classCheck6_0 s
  · exact classCheck6_1 s
  · exact classCheck6_2 s
  · exact classCheck6_3 s
  · exact classCheck6_4 s
  · exact classCheck6_5 s
  · exact classCheck6_6 s
  · exact classCheck6_7 s
  · exact classCheck6_8 s
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_0 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[0]! s.val)
      template7Words (certificate7 0 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_1 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[1]! s.val)
      template7Words (certificate7 1 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_2 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[2]! s.val)
      template7Words (certificate7 2 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_3 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[3]! s.val)
      template7Words (certificate7 3 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_4 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[4]! s.val)
      template7Words (certificate7 4 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_5 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[5]! s.val)
      template7Words (certificate7 5 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_6 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[6]! s.val)
      template7Words (certificate7 6 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_7 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[7]! s.val)
      template7Words (certificate7 7 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_8 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[8]! s.val)
      template7Words (certificate7 8 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_9 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[9]! s.val)
      template7Words (certificate7 9 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_10 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[10]! s.val)
      template7Words (certificate7 10 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_11 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[11]! s.val)
      template7Words (certificate7 11 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_12 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[12]! s.val)
      template7Words (certificate7 12 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_13 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[13]! s.val)
      template7Words (certificate7 13 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck7_14 : ∀ s : Fin 64,
    certificateCheck 6 (extendWord 6 template6Words[14]! s.val)
      template7Words (certificate7 14 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck7 (r : Fin template6Words.length) (s : Fin 64) :
    certificateCheck 6 (extendWord 6 template6Words[r.val]! s.val)
      template7Words (certificate7 r.val s.val) := by
  fin_cases r
  · exact classCheck7_0 s
  · exact classCheck7_1 s
  · exact classCheck7_2 s
  · exact classCheck7_3 s
  · exact classCheck7_4 s
  · exact classCheck7_5 s
  · exact classCheck7_6 s
  · exact classCheck7_7 s
  · exact classCheck7_8 s
  · exact classCheck7_9 s
  · exact classCheck7_10 s
  · exact classCheck7_11 s
  · exact classCheck7_12 s
  · exact classCheck7_13 s
  · exact classCheck7_14 s
end Ramsey14

namespace Ramsey14
 theorem classCheck8_0 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[0]! s.val)
      template8Words (certificate8 0 s.val) := by decide +kernel
end Ramsey14

namespace Ramsey14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_1 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[1]! s.val)
      template8Words (certificate8 1 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_2 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[2]! s.val)
      template8Words (certificate8 2 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_3 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[3]! s.val)
      template8Words (certificate8 3 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_4 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[4]! s.val)
      template8Words (certificate8 4 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_5 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[5]! s.val)
      template8Words (certificate8 5 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_6 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[6]! s.val)
      template8Words (certificate8 6 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_7 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[7]! s.val)
      template8Words (certificate8 7 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem classCheck8_8 : ∀ s : Fin 128,
    certificateCheck 7 (extendWord 7 template7Words[8]! s.val)
      template8Words (certificate8 8 s.val) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem classCheck8 (r : Fin template7Words.length) (s : Fin 128) :
    certificateCheck 7 (extendWord 7 template7Words[r.val]! s.val)
      template8Words (certificate8 r.val s.val) := by
  fin_cases r
  · exact classCheck8_0 s
  · exact classCheck8_1 s
  · exact classCheck8_2 s
  · exact classCheck8_3 s
  · exact classCheck8_4 s
  · exact classCheck8_5 s
  · exact classCheck8_6 s
  · exact classCheck8_7 s
  · exact classCheck8_8 s
end Ramsey14

namespace Ramsey14
theorem classified6 : Classified 6 template6Words := by
  apply classify_step (by decide) classified5 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck6 r s) hg
theorem classified7 : Classified 7 template7Words := by
  apply classify_step (by decide) classified6 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck7 r s) hg
theorem classified8 : Classified 8 template8Words := by
  apply classify_step (by decide) classified7 (by decide +kernel)
  intro r s hg
  exact certificate_sound (classCheck8 r s) hg

theorem classify8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (card : Fintype.card V = 8)
    (h3 : G.CliqueFree 3) (h4 : Gᶜ.CliqueFree 4) :
    ∃ e : Fin 8 ≃ V, ∃ w∈template8Words,
      ∀ i j, G.Adj (e i) (e j) ↔ maskAdj w i.val j.val := by
  let E : Fin 8 ≃ V := (Fintype.equivFinOfCardEq card).symm
  have a3 : (G.comap E).CliqueFree 3 := free_comap G E.toEmbedding h3
  have a4 : (G.comap E)ᶜ.CliqueFree 4 := by
    change (G.comap E.toEmbedding)ᶜ.CliqueFree 4
    rw [compl_comap]
    exact free_comap Gᶜ E.toEmbedding h4
  obtain ⟨q,w,hw,hq⟩ := classified8 (G.comap E) a3 a4
  exact ⟨q.trans E,w,hw,hq⟩

end Ramsey14

namespace Ramsey14
open Finset
open scoped BigOperators

-- Incidence identities reused from the accepted SmallEleven reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/514c462e559beb0960d35408f31124da6ec6f5ee/reductions/RamseyNumbers.ramsey_number_four_five.R2.H1.R1.lean
private theorem incident_bijection {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) (hv : v∈s) :
    ((s.filter (G.Adj v))).card = ((((G.cliqueFinset 2).filter (· ⊆ s))).filter (v∈·)).card := by
  refine Finset.card_nbij (fun x => ({v,x} : Finset V)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨xs,edge⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr
      ⟨?_,by simp [edge.ne]⟩,?_⟩,by simp⟩
    · simpa [SimpleGraph.isClique_pair,edge.ne] using edge
    · simp [insert_subset_iff,hv,xs]
  · intro x hx y hy eqn
    have xx := (Finset.mem_filter.mp hx).2.ne
    have yy := (Finset.mem_filter.mp hy).2.ne
    have eq := congrArg (fun e : Finset V => e.erase v) eqn
    simpa [xx,yy,Ne.symm xx,Ne.symm yy] using eq
  · intro e he
    obtain ⟨insideE,hvE⟩:= Finset.mem_filter.mp he
    obtain ⟨cl,sub⟩:= Finset.mem_filter.mp insideE
    have c := G.mem_cliqueFinset_iff.mp cl
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp c.card_eq
    have ab := c.isClique (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ne
    rcases Finset.mem_insert.mp hvE with rfl|h
    · exact ⟨b,Finset.mem_filter.mpr ⟨sub (by simp),ab⟩,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨a,Finset.mem_filter.mpr ⟨sub (by simp),ab.symm⟩,Finset.pair_comm ..⟩

theorem degree_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    ∑x∈s, (s.filter (G.Adj x)).card = (((G.cliqueFinset 2).filter (· ⊆ s))).card*2 := by
  have eq (e : Finset V) (he : e∈((G.cliqueFinset 2).filter (· ⊆ s))) : (s.filter (·∈e)).card=2 := by
    have sub := (Finset.mem_filter.mp he).2
    have filter : s.filter (·∈e)=e := by ext x; simp [and_iff_right_of_imp (fun hx => sub hx)]
    rw [filter]
    exact (G.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp he).1).card_eq
  calc
    _ = ∑x∈s, ((((G.cliqueFinset 2).filter (· ⊆ s))).filter (x∈·)).card := Finset.sum_congr rfl (incident_bijection G s)
    _ = ∑e∈((G.cliqueFinset 2).filter (· ⊆ s)), (s.filter (·∈e)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (x:V) (e:Finset V) => x∈e)
    _ = _ := Finset.sum_const_nat eq


variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem independent_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (k : ℕ) (red : G.CliqueFreeOn s 2)
    (blue : Gᶜ.CliqueFreeOn s k) : s.card < k := by
  by_contra! big
  obtain ⟨t,ts,ht⟩ := Finset.exists_subset_card_eq (s:=s) big
  apply blue (t:=t) ts
  refine ⟨?_,ht⟩
  intro x hx y hy ne
  exact (G.compl_adj x y).mpr ⟨ne,
    (SimpleGraph.cliqueFreeOn_two G).mp red (ts hx) (ts hy) ne⟩

omit [Fintype V] in
theorem split_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) (hv : v∈s) :
    (s.filter (G.Adj v)).card + (s.filter (Gᶜ.Adj v)).card + 1 = s.card := by
  have hn : (s.erase v).filter (G.Adj v) = s.filter (G.Adj v) := by
    ext x
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · intro h
      exact ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩
  have hb : (s.erase v).filter (fun x => ¬G.Adj v x) = s.filter (Gᶜ.Adj v) := by
    ext x
    simp only [mem_filter,mem_erase,SimpleGraph.compl_adj]
    tauto
  have h := Finset.card_filter_add_card_filter_not (s:=s.erase v) (G.Adj v)
  rw [hn,hb,Finset.card_erase_of_mem hv] at h
  have := Finset.card_pos.mpr ⟨v,hv⟩
  omega

omit [Fintype V] in
theorem ramsey33 (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (red : G.CliqueFreeOn s 3) (blue : Gᶜ.CliqueFreeOn s 3) : s.card ≤ 5 := by
  by_cases hs : s.Nonempty
  · obtain ⟨v,hv⟩ := hs
    have nr : G.CliqueFreeOn (s.filter (G.Adj v)) 2 := by
      exact (red.of_succ G hv).subset G (by intro x hx; exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have nb : Gᶜ.CliqueFreeOn (s.filter (Gᶜ.Adj v)) 2 := by
      exact (blue.of_succ Gᶜ hv).subset Gᶜ (by intro x hx; exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have na := independent_bound G _ 3 nr (blue.subset Gᶜ (by intro x hx; exact (mem_filter.mp hx).1))
    have ba := independent_bound Gᶜ _ 3 nb (by simpa using red.subset G (show (↑(s.filter (Gᶜ.Adj v)) : Set V) ⊆ s from by intro x hx; exact (mem_filter.mp hx).1))
    have := split_card G s v hv
    omega
  · have : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [this]

theorem ramsey34 (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (red : G.CliqueFreeOn s 3) (blue : Gᶜ.CliqueFreeOn s 4) : s.card ≤ 8 := by
  by_contra! big
  obtain ⟨t,ts,ht⟩ := Finset.exists_subset_card_eq (s:=s) (show (9 : ℕ) ≤ Finset.card s by omega)
  have tr : G.CliqueFreeOn t 3 := red.subset G ts
  have tb : Gᶜ.CliqueFreeOn t 4 := blue.subset Gᶜ ts
  have degrees (v : V) (hv : v∈t) : (t.filter (G.Adj v)).card = 3 := by
    have nr : G.CliqueFreeOn (t.filter (G.Adj v)) 2 :=
      (tr.of_succ G hv).subset G (by intro x hx; exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have upper := independent_bound G _ 4 nr (tb.subset Gᶜ (by intro x hx; exact (mem_filter.mp hx).1))
    have nb : Gᶜ.CliqueFreeOn (t.filter (Gᶜ.Adj v)) 3 :=
      (tb.of_succ Gᶜ hv).subset Gᶜ (by intro x hx; exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have lower := ramsey33 G _ (tr.subset G (by intro x hx; exact (mem_filter.mp hx).1)) nb
    have := split_card G t v hv
    omega
  have eq := degree_sum G t
  have sum : ∑v∈t, (t.filter (G.Adj v)).card = 27 := by
    rw [Finset.sum_const_nat degrees,ht]
  omega

theorem degree_ge_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (size : Fintype.card V = 14) (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4)
    (v : V) : 5 ≤ G.degree v := by
  have antired : Gᶜ.CliqueFreeOn (Gᶜ.neighborFinset v) 3 := by
    exact (blue.cliqueFreeOn.of_succ Gᶜ (show v∈(Set.univ : Set V) from Set.mem_univ v)).subset Gᶜ
      (by intro x hx; exact ⟨Set.mem_univ x,by simpa using hx⟩)
  have upper := ramsey34 Gᶜ (Gᶜ.neighborFinset v) antired (by simpa using red.cliqueFreeOn)
  simp only [Gᶜ.card_neighborFinset_eq_degree,SimpleGraph.degree_compl,size] at upper
  have deg := G.degree_lt_card_verts v
  omega

end Ramsey14

namespace Ramsey14Extension
open Ramsey14

/-- Number of set bits in the five-coordinate cross-column. -/
def weight (m : ℕ) : ℕ := ((Finset.range 5).filter (fun a => m.testBit a)).card

def degA (aw a : ℕ) : ℕ :=
  ((Finset.range 5).filter (fun b => maskAdj aw a b)).card

def degB (tw b : ℕ) : ℕ :=
  ((Finset.range 8).filter (fun c => b ≠ c ∧ ¬maskAdj tw b c)).card

def edgesA (aw : ℕ) : ℕ := ((List.range 5).map (degA aw)).sum / 2
def edgesB (tw : ℕ) : ℕ := ((List.range 8).map (degB tw)).sum / 2

/-- A is the center's neighborhood; tw encodes the complement of B. -/
structure Conditions (aw tw : ℕ) (x : Fin 8 → ℕ) : Prop where
  bounded : ∀ b, x b < 32
  hitTriple : ∀ a c d : Fin 5, a < c → c < d →
    ¬maskAdj aw a.val c.val → ¬maskAdj aw a.val d.val → ¬maskAdj aw c.val d.val →
    ∀ b, (x b).testBit a.val = true ∨ (x b).testBit c.val = true ∨
      (x b).testBit d.val = true
  edgePair : ∀ b c : Fin 8, b < c → ¬maskAdj tw b.val c.val →
    ∀ a d : Fin 5, a < d → maskAdj aw a.val d.val →
    ¬((x b).testBit a.val = true ∧ (x c).testBit a.val = true ∧
      (x b).testBit d.val = true ∧ (x c).testBit d.val = true)
  nonedgePair : ∀ b c : Fin 8, b < c → maskAdj tw b.val c.val →
    ∀ a d : Fin 5, a < d → ¬maskAdj aw a.val d.val →
    (x b).testBit a.val = true ∨ (x c).testBit a.val = true ∨
      (x b).testBit d.val = true ∨ (x c).testBit d.val = true
  triangle : ∀ b c d : Fin 8, b < c → c < d →
    ¬maskAdj tw b.val c.val → ¬maskAdj tw b.val d.val → ¬maskAdj tw c.val d.val →
    ∀ a : Fin 5, ¬((x b).testBit a.val = true ∧ (x c).testBit a.val = true ∧
      (x d).testBit a.val = true)
  lowerA : ∀ a : Fin 5,
    5 ≤ 1 + degA aw a.val + ∑ b : Fin 8, if (x b).testBit a.val then 1 else 0
  columnBounds : ∀ b : Fin 8,
    5 ≤ degB tw b.val + weight (x b) ∧ degB tw b.val + weight (x b) ≤ 8
  budget : (∑ b : Fin 8, weight (x b)) + edgesA aw + edgesB tw ≤ 35

end Ramsey14Extension

namespace Ramsey14

theorem neighbor_triangle_free {V : Type*} (G : SimpleGraph V) (v : V)
    (h : G.CliqueFree 4) : (G.induce (G.neighborSet v)).CliqueFree 3 := by
  apply (G.cliqueFree_induce_iff _ _).mpr
  simpa using (h.cliqueFreeOn (s := Set.univ)).of_succ G (Set.mem_univ v)

theorem induced_complement {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext a b
  change (a ≠ b ∧ ¬G.Adj a b) ↔ (a.val ≠ b.val ∧ ¬G.Adj a b)
  exact and_congr_left fun _ => not_congr Subtype.ext_iff

theorem induced_free {V : Type*} (G : SimpleGraph V) (s : Set V) {n : ℕ}
    (h : G.CliqueFree n) : (G.induce s).CliqueFree n :=
  (G.cliqueFree_induce_iff _ _).mpr h.cliqueFreeOn

theorem exclude_four {V : Type*} (G : SimpleGraph V) (h : G.CliqueFree 4)
    {a b c d : V} (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  classical
  have h1 : G.IsNClique 1 {d} := by simp
  have h2 : G.IsNClique 2 {c,d} := h1.insert (by simpa using cd)
  have h3 : G.IsNClique 3 {b,c,d} := h2.insert (by simpa using And.intro bc bd)
  exact h _ (h3.insert (by simpa using And.intro ab (And.intro ac ad)))

def packColumn (f : Fin 5 → Bool) : ℕ := ∑ i, if f i then 2^i.val else 0

theorem packedColumn_spec : ∀ f : Fin 5 → Bool, packColumn f < 32 ∧
    ∀ i : Fin 5, (packColumn f).testBit i.val = f i := by decide +kernel

section Cross
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (a : Fin 5 ≃ G.neighborSet v) (b : Fin 8 ≃ Gᶜ.neighborSet v)

def crossColumn (j : Fin 8) : ℕ := packColumn fun i => decide (G.Adj (a i).val (b j).val)

theorem crossColumn_lt (j : Fin 8) : crossColumn G a b j < 32 := (packedColumn_spec _).1

theorem crossColumn_bit (i : Fin 5) (j : Fin 8) :
    (crossColumn G a b j).testBit i.val = true ↔ G.Adj (a i).val (b j).val := by
  rw [crossColumn,(packedColumn_spec _).2]
  simp

omit [DecidableRel G.Adj] in
theorem cross_parts_ne (i : Fin 5) (j : Fin 8) : (a i).val ≠ (b j).val := by
  intro h
  have ha : G.Adj v (a i).val := (a i).property
  have hb : Gᶜ.Adj v (b j).val := (b j).property
  exact ((G.compl_adj ..).mp hb).2 (h ▸ ha)

theorem within_part_ne {n : ℕ} {S : Set V} (e : Fin n ≃ S) {i j : Fin n}
    (h : i ≠ j) : (e i).val ≠ (e j).val := by
  exact fun h' => h (e.injective (Subtype.ext h'))

-- Adjacency within the two labeled parts and across the partition.
omit [DecidableRel G.Adj] in
theorem blue_AA {i j : Fin 5} (h : i ≠ j) (h' : ¬G.Adj (a i).val (a j).val) :
    Gᶜ.Adj (a i).val (a j).val := (G.compl_adj ..).mpr ⟨within_part_ne a h,h'⟩

omit [DecidableRel G.Adj] in
theorem blue_BB {i j : Fin 8} (h : i ≠ j) (h' : ¬G.Adj (b i).val (b j).val) :
    Gᶜ.Adj (b i).val (b j).val := (G.compl_adj ..).mpr ⟨within_part_ne b h,h'⟩

theorem blue_AB {i : Fin 5} {j : Fin 8} (h : ¬(crossColumn G a b j).testBit i.val = true) :
    Gᶜ.Adj (a i).val (b j).val := (G.compl_adj ..).mpr
    ⟨cross_parts_ne G a b i j,fun h' => h ((crossColumn_bit G a b ..).mpr h')⟩

theorem no_blue_aaab (blue : Gᶜ.CliqueFree 4) {i j k : Fin 5} (c : Fin 8)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hij : ¬G.Adj (a i).val (a j).val) (hik : ¬G.Adj (a i).val (a k).val)
    (hjk : ¬G.Adj (a j).val (a k).val) :
    (crossColumn G a b c).testBit i.val = true ∨ (crossColumn G a b c).testBit j.val = true ∨
      (crossColumn G a b c).testBit k.val = true := by
  by_contra! h
  exact exclude_four Gᶜ blue (blue_AA G a ij hij) (blue_AA G a ik hik)
    (blue_AB G a b h.1) (blue_AA G a jk hjk)
    (blue_AB G a b h.2.1) (blue_AB G a b h.2.2)

theorem no_red_aabb (red : G.CliqueFree 4) {i j : Fin 5} {c d : Fin 8}
    (hij : G.Adj (a i).val (a j).val) (hcd : G.Adj (b c).val (b d).val)
    (ic : (crossColumn G a b c).testBit i.val = true) (id' : (crossColumn G a b d).testBit i.val = true)
    (jc : (crossColumn G a b c).testBit j.val = true) (jd : (crossColumn G a b d).testBit j.val = true) : False :=
  exclude_four G red hij ((crossColumn_bit G a b ..).mp ic) ((crossColumn_bit G a b ..).mp id')
    ((crossColumn_bit G a b ..).mp jc) ((crossColumn_bit G a b ..).mp jd) hcd

theorem no_blue_aabb (blue : Gᶜ.CliqueFree 4) {i j : Fin 5} {c d : Fin 8}
    (ij : i ≠ j) (cd : c ≠ d) (hij : ¬G.Adj (a i).val (a j).val)
    (hcd : ¬G.Adj (b c).val (b d).val) (ic : ¬(crossColumn G a b c).testBit i.val = true)
    (id' : ¬(crossColumn G a b d).testBit i.val = true) (jc : ¬(crossColumn G a b c).testBit j.val = true)
    (jd : ¬(crossColumn G a b d).testBit j.val = true) : False :=
  exclude_four Gᶜ blue (blue_AA G a ij hij) (blue_AB G a b ic) (blue_AB G a b id')
    (blue_AB G a b jc) (blue_AB G a b jd) (blue_BB G b cd hcd)

theorem no_red_abbb (red : G.CliqueFree 4) {i : Fin 5} {c d e : Fin 8}
    (cd : G.Adj (b c).val (b d).val) (ce : G.Adj (b c).val (b e).val)
    (de : G.Adj (b d).val (b e).val) (ic : (crossColumn G a b c).testBit i.val = true)
    (id' : (crossColumn G a b d).testBit i.val = true) (ie : (crossColumn G a b e).testBit i.val = true) : False :=
  exclude_four G red ((crossColumn_bit G a b ..).mp ic) ((crossColumn_bit G a b ..).mp id')
    ((crossColumn_bit G a b ..).mp ie) cd ce de

open Ramsey14Extension

theorem graph_conditions (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4) {aw tw : ℕ}
    (ha : ∀ i j, G.Adj (a i).val (a j).val ↔ maskAdj aw i.val j.val)
    (hb : ∀ i j, Gᶜ.Adj (b i).val (b j).val ↔ maskAdj tw i.val j.val)
    (lo : ∀ i : Fin 5, 5 ≤ 1 + degA aw i.val +
      ∑ j : Fin 8, if (crossColumn G a b j).testBit i.val then 1 else 0)
    (bounds : ∀ j : Fin 8, 5 ≤ degB tw j.val + weight (crossColumn G a b j) ∧
      degB tw j.val + weight (crossColumn G a b j) ≤ 8)
    (budget : (∑ j : Fin 8, weight (crossColumn G a b j)) + edgesA aw + edgesB tw ≤ 35) :
    Conditions aw tw (crossColumn G a b) := by
  have redB {i j : Fin 8} (h : i < j) (h' : ¬maskAdj tw i.val j.val) :
      G.Adj (b i).val (b j).val := by
    by_contra hred
    exact h' ((hb i j).mp (blue_BB G b h.ne hred))
  refine ⟨crossColumn_lt G a b, ?_, ?_, ?_, ?_, lo, bounds, budget⟩
  · intro i j k ij jk hij hik hjk c
    exact no_blue_aaab G a b blue c ij.ne (lt_trans ij jk).ne jk.ne
      (fun h => hij ((ha ..).mp h)) (fun h => hik ((ha ..).mp h)) (fun h => hjk ((ha ..).mp h))
  · intro c d cd hcd i j _ hij h
    exact no_red_aabb G a b red ((ha ..).mpr hij) (redB cd hcd) h.1 h.2.1 h.2.2.1 h.2.2.2
  · intro c d cd hcd i j ij hij
    by_contra! h
    exact no_blue_aabb G a b blue ij.ne cd.ne (fun h => hij ((ha ..).mp h))
      (((G.compl_adj ..).mp ((hb ..).mpr hcd)).2) h.1 h.2.1 h.2.2.1 h.2.2.2
  · intro c d e cd de hcd hce hde i h
    exact no_red_abbb G a b red (redB cd hcd) (redB (lt_trans cd de) hce) (redB de hde)
      h.1 h.2.1 h.2.2
end Cross
end Ramsey14

namespace Ramsey14

theorem neighborhood_sizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (card : Fintype.card V = 14) (deg : G.degree v = 5) :
    Fintype.card (G.neighborSet v) = 5 ∧ Fintype.card (Gᶜ.neighborSet v) = 8 := by
  rw [G.card_neighborSet_eq_degree,Gᶜ.card_neighborSet_eq_degree, SimpleGraph.degree_compl, card, deg]
  decide

theorem classify_neighborhoods {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (card : Fintype.card V = 14) (deg : G.degree v = 5)
    (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4)
    (five : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U = 5 → H.CliqueFree 3 → Hᶜ.CliqueFree 4 →
      ∃ e : Fin 5 ≃ U, ∃ w ∈ template5Words, ∀ i j, H.Adj (e i) (e j) ↔ maskAdj w i.val j.val)
    (eight : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U = 8 → H.CliqueFree 3 → Hᶜ.CliqueFree 4 →
      ∃ e : Fin 8 ≃ U, ∃ w ∈ template8Words, ∀ i j, H.Adj (e i) (e j) ↔ maskAdj w i.val j.val) :
    ∃ a : Fin 5 ≃ G.neighborSet v, ∃ aw ∈ template5Words,
    ∃ b : Fin 8 ≃ Gᶜ.neighborSet v, ∃ tw ∈ template8Words,
    (∀ i j, G.Adj (a i).val (a j).val ↔ maskAdj aw i.val j.val) ∧
    (∀ i j, Gᶜ.Adj (b i).val (b j).val ↔ maskAdj tw i.val j.val) := by
  obtain ⟨cA,cB⟩ := neighborhood_sizes G card deg
  obtain ⟨a,aw,hA,ha⟩ := five (G.induce (G.neighborSet v)) cA (neighbor_triangle_free G v red)
    (by rw [induced_complement]; exact induced_free Gᶜ _ blue)
  obtain ⟨b,tw,hB,hb⟩ := eight (Gᶜ.induce (Gᶜ.neighborSet v)) cB (neighbor_triangle_free Gᶜ v blue)
    (by rw [induced_complement,compl_compl]; exact induced_free G _ red)
  exact ⟨a, aw, hA, b, tw, hB, ha, hb⟩

end Ramsey14

namespace Ramsey14.Counting
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
variable (a : Fin 5 ≃ G.neighborSet v) (b : Fin 8 ≃ Gᶜ.neighborSet v)

private def vertex : Option (Fin 5 ⊕ Fin 8) → V
  | none => v
  | some (.inl i) => a i
  | some (.inr j) => b j

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem a_ne (i : Fin 5) : (a i).val ≠ v := (a i).property.ne.symm
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem b_ne (j : Fin 8) : (b j).val ≠ v := (show Gᶜ.Adj v (b j) from (b j).property).ne.symm
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem ab_ne (i : Fin 5) (j : Fin 8) : (a i).val ≠ (b j).val := by
  intro h
  exact ((G.compl_adj _ _).mp (b j).property).2 (h ▸ (a i).property)

omit [Fintype V] in
private theorem vertex_bijective : Function.Bijective (vertex G v a b) := by
  have ai : Function.Injective (fun i => (a i).val) := fun _ _ h => a.injective (Subtype.ext h)
  have bi : Function.Injective (fun i => (b i).val) := fun _ _ h => b.injective (Subtype.ext h)
  constructor
  · intro x y h
    rcases x with _ | (i|i) <;> rcases y with _ | (j|j) <;> simp only [vertex] at h
    · rfl
    · exact False.elim (a_ne G v a j h.symm)
    · exact False.elim (b_ne G v b j h.symm)
    · exact False.elim (a_ne G v a i h)
    · exact congrArg (fun z => some (Sum.inl z)) (ai h)
    · exact False.elim (ab_ne G v a b i j h)
    · exact False.elim (b_ne G v b i h)
    · exact False.elim (ab_ne G v a b j i h.symm)
    · exact congrArg (fun z => some (Sum.inr z)) (bi h)
  · intro x
    by_cases hx : x = v
    · exact ⟨none,hx.symm⟩
    by_cases adj : G.Adj v x
    · refine ⟨some (.inl (a.symm ⟨x,adj⟩)),?_⟩
      exact congrArg Subtype.val (a.apply_symm_apply ⟨x,adj⟩)
    · have blue : Gᶜ.Adj v x := (G.compl_adj _ _).mpr ⟨Ne.symm hx,adj⟩
      refine ⟨some (.inr (b.symm ⟨x,blue⟩)),?_⟩
      exact congrArg Subtype.val (b.apply_symm_apply ⟨x,blue⟩)

theorem sum_parts (f : V → ℕ) :
    ∑ x, f x = f v + (∑ i : Fin 5, f (a i)) + ∑ j : Fin 8, f (b j) := by
  have h := (vertex_bijective G v a b).sum_comp f
  simpa [Fintype.sum_option,Fintype.sum_sum_type,vertex,add_assoc,add_comm,add_left_comm] using h.symm

def insideA (i : Fin 5) : ℕ := ∑ j : Fin 5, if G.Adj (a i) (a j) then 1 else 0
def insideB (i : Fin 8) : ℕ := ∑ j : Fin 8, if G.Adj (b i) (b j) then 1 else 0
def crossRow (i : Fin 5) : ℕ := ∑ j : Fin 8, if G.Adj (a i) (b j) then 1 else 0
def crossCol (j : Fin 8) : ℕ := ∑ i : Fin 5, if G.Adj (a i) (b j) then 1 else 0

omit [DecidableEq V] in
private theorem degree_sum_ite (x : V) :
    G.degree x = ∑ y : V, if G.Adj x y then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [Finset.card_filter]

theorem degree_A (i : Fin 5) :
    G.degree (a i) = 1 + insideA G v a i + crossRow G v a b i := by
  rw [degree_sum_ite, sum_parts G v a b]
  simp [insideA,crossRow,(a i).property.symm]

theorem degree_B (j : Fin 8) :
    G.degree (b j) = insideB G v b j + crossCol G v a b j := by
  rw [degree_sum_ite, sum_parts G v a b]
  have no : ¬ G.Adj (b j) v := fun h => ((G.compl_adj _ _).mp (b j).property).2 h.symm
  simp only [no,ite_false,zero_add]
  have sym : (∑ i : Fin 5, if G.Adj (b j) (a i) then 1 else 0) = crossCol G v a b j := by
    apply Finset.sum_congr rfl
    intro i _
    simp [G.adj_comm]
  change _ + insideB G v b j = _
  rw [sym,add_comm]

private def graphA : SimpleGraph (Fin 5) := G.comap (fun i => (a i).val)
private def graphB : SimpleGraph (Fin 8) := G.comap (fun i => (b i).val)

private instance graphA_dec : DecidableRel (graphA G v a).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj (a i) (a j)))
private instance graphB_dec : DecidableRel (graphB G v b).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj (b i) (b j)))

omit [Fintype V] [DecidableEq V] in
private theorem insideA_degree (i : Fin 5) : insideA G v a i = (graphA G v a).degree i := by
  rw [degree_sum_ite]
  rfl
omit [Fintype V] [DecidableEq V] in
private theorem insideB_degree (i : Fin 8) : insideB G v b i = (graphB G v b).degree i := by
  rw [degree_sum_ite]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem insideA_even : ∃ e, (∑i : Fin 5, insideA G v a i) = 2*e := by
  simp_rw [insideA_degree]
  have h := Ramsey14.degree_sum (graphA G v a) (Finset.univ : Finset (Fin 5))
  simp only [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,
    Finset.subset_univ,Finset.filter_true] at h
  exact ⟨((graphA G v a).cliqueFinset 2).card,by omega⟩
omit [Fintype V] [DecidableEq V] in
private theorem insideB_even : ∃ e, (∑i : Fin 8, insideB G v b i) = 2*e := by
  simp_rw [insideB_degree]
  have h := Ramsey14.degree_sum (graphB G v b) (Finset.univ : Finset (Fin 8))
  simp only [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,
    Finset.subset_univ,Finset.filter_true] at h
  exact ⟨((graphB G v b).cliqueFinset 2).card,by omega⟩

theorem edge_budget (edges : (G.cliqueFinset 2).card ≤ 40) :
    (∑j : Fin 8, crossCol G v a b j) + (∑i : Fin 5, insideA G v a i)/2 +
      (∑j : Fin 8, insideB G v b j)/2 ≤ 35 := by
  obtain ⟨ea,hea⟩ := insideA_even G v a
  obtain ⟨eb,heb⟩ := insideB_even G v b
  have center : G.degree v = 5 := by
    rw [← G.card_neighborSet_eq_degree]
    exact (Fintype.card_congr a).symm
  have total := sum_parts G v a b (fun x => G.degree x)
  simp_rw [degree_A G v a b,degree_B G v a b] at total
  have cross : (∑i : Fin 5, crossRow G v a b i) = ∑j : Fin 8, crossCol G v a b j := by
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at total
  rw [center,cross,hea,heb] at total
  have mass := Ramsey14.degree_sum G (Finset.univ : Finset V)
  simp only [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,
    Finset.subset_univ,Finset.filter_true] at mass
  rw [hea,heb]
  omega


omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem range_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card = ∑ i : Fin n, if P i.val then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if P i then (1 : ℕ) else 0) n]
  exact (Finset.sum_boole P (Finset.range n)).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem list_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.sum_append,Finset.sum_range_succ,ih]

omit [Fintype V] [DecidableEq V] in
private theorem insideB_mask (tw : ℕ)
    (hb : ∀ i j : Fin 8, Gᶜ.Adj (b i).val (b j).val ↔ Ramsey14.maskAdj tw i.val j.val)
    (j : Fin 8) : insideB G v b j = Ramsey14Extension.degB tw j.val := by
  have adjb (i j : Fin 8) : G.Adj (b i) (b j) ↔
      i.val ≠ j.val ∧ ¬Ramsey14.maskAdj tw i.val j.val := by
    have ne : (b i).val ≠ (b j).val ↔ i.val ≠ j.val := by
      constructor
      · intro h he
        exact h (congrArg (fun k => (b k).val) (Fin.ext he))
      · intro h he
        exact h (congrArg Fin.val (b.injective (Subtype.ext he)))
    have eq : G.Adj (b i) (b j) ↔ (Gᶜ)ᶜ.Adj (b i) (b j) := by simp
    rw [eq,SimpleGraph.compl_adj,ne,hb i j]
  rw [Ramsey14Extension.degB,range_count]
  unfold insideB
  apply Finset.sum_congr rfl
  intro i _
  simp only [adjb j i]

omit [Fintype V] [DecidableEq V] in
private theorem crossCol_mask (x : Fin 8 → ℕ)
    (bits : ∀ (i : Fin 5) (j : Fin 8), (x j).testBit i.val = true ↔ G.Adj (a i).val (b j).val)
    (j : Fin 8) : crossCol G v a b j = Ramsey14Extension.weight (x j) := by
  rw [Ramsey14Extension.weight,range_count]
  unfold crossCol
  apply Finset.sum_congr rfl
  intro i _
  simp only [←bits i j]

/-- Recover the full degree of a labeled antineighbor from its internal
B-degree and the weight of its five-bit cross-column. -/
theorem degree_B_mask (tw : ℕ) (x : Fin 8 → ℕ)
    (hb : ∀ i j : Fin 8, Gᶜ.Adj (b i).val (b j).val ↔ Ramsey14.maskAdj tw i.val j.val)
    (bits : ∀ (i : Fin 5) (j : Fin 8), (x j).testBit i.val = true ↔ G.Adj (a i).val (b j).val)
    (j : Fin 8) :
    G.degree (b j).val = Ramsey14Extension.degB tw j.val + Ramsey14Extension.weight (x j) := by
  rw [degree_B G v a b j,insideB_mask G v b tw hb j,crossCol_mask G v a b x bits j]

/-- The last three extension constraints, without assuming any unproved
Ramsey or catalogue classification theorem. -/
theorem extension_scalars
    (size : Fintype.card V = 14) (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4)
    (edges : (G.cliqueFinset 2).card ≤ 40) (aw tw : ℕ) (x : Fin 8 → ℕ)
    (ha : ∀ i j : Fin 5, G.Adj (a i).val (a j).val ↔ Ramsey14.maskAdj aw i.val j.val)
    (hb : ∀ i j : Fin 8, Gᶜ.Adj (b i).val (b j).val ↔ Ramsey14.maskAdj tw i.val j.val)
    (bits : ∀ (i : Fin 5) (j : Fin 8), (x j).testBit i.val = true ↔ G.Adj (a i).val (b j).val) :
    (∀ i : Fin 5, 5 ≤ 1 + Ramsey14Extension.degA aw i.val +
      ∑ j : Fin 8, if (x j).testBit i.val then 1 else 0) ∧
    (∀ j : Fin 8, 5 ≤ Ramsey14Extension.degB tw j.val + Ramsey14Extension.weight (x j) ∧
      Ramsey14Extension.degB tw j.val + Ramsey14Extension.weight (x j) ≤ 8) ∧
    ((∑ j : Fin 8, Ramsey14Extension.weight (x j)) + Ramsey14Extension.edgesA aw +
      Ramsey14Extension.edgesB tw ≤ 35) := by
  have da (i : Fin 5) : insideA G v a i = Ramsey14Extension.degA aw i.val := by
    rw [Ramsey14Extension.degA,range_count]
    unfold insideA
    apply Finset.sum_congr rfl
    intro j _
    simp only [ha i j]
  have db := insideB_mask G v b tw hb
  have cr (i : Fin 5) : crossRow G v a b i =
      ∑ j : Fin 8, if (x j).testBit i.val then 1 else 0 := by
    unfold crossRow
    apply Finset.sum_congr rfl
    intro j _
    simp only [←bits i j]
  have cc := crossCol_mask G v a b x bits
  have dA (i : Fin 5) := degree_A G v a b i
  have dB (j : Fin 8) := degree_B G v a b j
  simp_rw [da,cr] at dA
  simp_rw [db,cc] at dB
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [←dA i]
    exact Ramsey14.degree_ge_five G size red blue _
  · intro j
    rw [←dB j]
    have lower := Ramsey14.degree_ge_five G size red blue (b j)
    have upper := Ramsey14.degree_ge_five Gᶜ size blue (by simpa using red) (b j)
    rw [SimpleGraph.degree_compl,size] at upper
    have bound := G.degree_lt_card_verts (b j)
    omega
  · have budget := edge_budget G v a b edges
    simp_rw [da,db,cc] at budget
    simpa only [Ramsey14Extension.edgesA,Ramsey14Extension.edgesB,list_range_sum] using budget

end Ramsey14.Counting

namespace Ramsey14Extension
open Ramsey14

def ColumnRule (aw tw b m : ℕ) : Prop :=
  (5 ≤ degB tw b + weight m ∧ degB tw b + weight m ≤ 8) ∧
  ∀ a c d : Fin 5, a < c → c < d →
    ¬maskAdj aw a.val c.val → ¬maskAdj aw a.val d.val → ¬maskAdj aw c.val d.val →
    m.testBit a.val = true ∨ m.testBit c.val = true ∨ m.testBit d.val = true

def PairRule (aw : ℕ) (edge : Bool) (m n : ℕ) : Prop :=
  if edge then
    ∀ a d : Fin 5, a < d → maskAdj aw a.val d.val →
      ¬(m.testBit a.val = true ∧ n.testBit a.val = true ∧
        m.testBit d.val = true ∧ n.testBit d.val = true)
  else
    ∀ a d : Fin 5, a < d → ¬maskAdj aw a.val d.val →
      m.testBit a.val = true ∨ n.testBit a.val = true ∨
        m.testBit d.val = true ∨ n.testBit d.val = true

def NoHitRule (u m : ℕ) : Prop :=
  ∀ a : Fin 5, ¬(u.testBit a.val = true ∧ m.testBit a.val = true)

end Ramsey14Extension

namespace Ramsey14Extension
open Ramsey14

private instance (aw tw b m : ℕ) : Decidable (ColumnRule aw tw b m) := by
  unfold ColumnRule
  infer_instance

private instance (aw : ℕ) (e : Bool) (m n : ℕ) : Decidable (PairRule aw e m n) := by
  unfold PairRule
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private instance (u m : ℕ) : Decidable (NoHitRule u m) := by
  unfold NoHitRule
  infer_instance
private def columnTable : Array ℕ := #[
  376340206, 376340206, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046,
  376340206, 376340206, 376340206, 376340206, 2129592046, 2129592046, 2129592046, 2129592046,
  2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046,
  376340206, 376340206, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046,
  376340206, 376340206, 376340206, 376340206, 2129592046, 2129592046, 2129592046, 2129592046,
  2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046, 2129592046,
  377122538, 377122538, 2130374378, 2130374378, 2130374378, 2130374378, 2130374378, 2130374378,
  377122538, 377122538, 377122538, 377122538, 2130374378, 2130374378, 2130374378, 2130374378,
  2130374378, 2130374378, 2130374378, 2130374378, 2130374378, 2130374378, 2130374378, 2130374378,
  377388798, 377388798, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638,
  377388798, 377388798, 377388798, 377388798, 2130640638, 2130640638, 2130640638, 2130640638,
  2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638,
  377388798, 377388798, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638,
  377388798, 377388798, 377388798, 377388798, 2130640638, 2130640638, 2130640638, 2130640638,
  2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638,
  377388798, 377388798, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638,
  377388798, 377388798, 377388798, 377388798, 2130640638, 2130640638, 2130640638, 2130640638,
  2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638, 2130640638,
  392850154, 392850154, 2146101994, 2146101994, 2146101994, 2146101994, 2146101994, 2146101994,
  392850154, 392850154, 392850154, 392850154, 2146101994, 2146101994, 2146101994, 2146101994,
  2146101994, 2146101994, 2146101994, 2146101994, 2146101994, 2146101994, 2146101994, 2146101994,
  393899754, 393899754, 2147151594, 2147151594, 2147151594, 2147151594, 2147151594, 2147151594,
  393899754, 393899754, 393899754, 393899754, 2147151594, 2147151594, 2147151594, 2147151594,
  2147151594, 2147151594, 2147151594, 2147151594, 2147151594, 2147151594, 2147151594, 2147151594,
  394231807, 394231807, 2147483646, 2147483646, 2147483646, 2147483646, 2147483646, 2147483646,
  394231807, 394231807, 394231807, 394231807, 2147483646, 2147483646, 2147483646, 2147483646,
  2147483646, 2147483646, 2147483646, 2147483646, 2147483646, 2147483646, 2147483646, 2147483646
]
private def pairTable : Array ℕ := #[
  3901284352, 4241289216, 4205506560, 4294963200, 4001951232, 4291624704, 4289396480, 4294967040, 3907576032, 4244435184, 4210749680, 4294963440, 4008636142, 4294967295, 4294967295, 4294967295, 3901286536, 4241292492, 4205509290, 4294967295, 4001951368, 4291624908, 4289396650, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 268374015, 268374015, 268374015, 268374015, 4294967295, 1431699455, 859045887, 286392319, 4294967295, 1431699455, 859045887, 286392319, 4294967295, 1431699455, 859045887, 286392319, 268374015, 89460735, 53678079, 17895423,
  3901284480, 4241289408, 4205506720, 4294963440, 4001951368, 4291624908, 4289396650, 4294967295, 3907576032, 4244435184, 4210749680, 4294963440, 4008636142, 4294967295, 4294967295, 4294967295, 3901286536, 4241292492, 4205509290, 4294967295, 4001951368, 4291624908, 4289396650, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 268374015, 268374015, 268374015, 268374015, 4294967295, 1431699455, 859045887, 286392319, 4294967295, 1431699455, 859045887, 286392319, 16777215, 5636095, 3407871, 1179647, 16715775, 5574655, 3346431, 1118207,
  3902834816, 4243639488, 4204833440, 4293984240, 4004153480, 4294954188, 4289374890, 4294967295, 3907553416, 4244425932, 4210731690, 4294967295, 4008609928, 4294954188, 4294945450, 4294967295, 3902859424, 4243651824, 4204853920, 4293984240, 4004179626, 4294967295, 4289396650, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 872363007, 872363007, 4294967295, 4294967295, 872363007, 872363007, 4294967295, 4294967295, 4294967295, 4294967295, 252706815, 252706815, 252706815, 252706815, 16777215, 16777215, 16724991, 16724991, 1048575, 1048575, 996351, 996351,
  3903383552, 4244438016, 4205509120, 4294967040, 4004179456, 4294967040, 4289396480, 4294967040, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295, 3903383720, 4244438268, 4205509290, 4294967295, 4004179626, 4294967295, 4289396650, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 872363007, 872363007, 268374015, 268374015, 67044351, 67044351, 4294967295, 1431699455, 859045887, 286392319, 252706815, 84279295, 50593791, 16908287, 4294967295, 1431699455, 858993663, 286340095, 252645375, 84217855, 50529279, 16843775,
  3905464320, 4241292288, 4210731520, 4294967040, 4006390272, 4291624704, 4294945280, 4294967040, 3907561640, 4244438268, 4210731690, 4294967295, 4008618666, 4294967295, 4294945450, 4294967295, 3905480904, 4241292492, 4210752250, 4294967295, 4006407884, 4291624908, 4294967295, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 1442797055, 4294967295, 1442797055, 268374015, 100599295, 268374015, 100599295, 4294967295, 4294967295, 859045887, 859045887, 252706815, 252706815, 50593791, 50593791, 4294967295, 1442797055, 859045887, 288577023, 252645375, 84870655, 50532351, 16975359,
  3907577856, 4244438016, 4210752000, 4294967040, 4008635904, 4294967040, 4294967040, 4294967040, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295, 3907578088, 4244438268, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 1442797055, 872363007, 301928959, 268374015, 100599295, 67044351, 33489407, 4294967295, 1431699455, 859045887, 286392319, 252706815, 84279295, 50593791, 16908287, 4294967295, 1431655935, 858993663, 286331391, 252645375, 84215295, 50529279, 16843263,
  3934290048, 4290822336, 4204830880, 4293980400, 4001925256, 4291611852, 4289374890, 4294967295, 3941236864, 4294951104, 4210729120, 4294963440, 4008609928, 4294954188, 4294945450, 4294967295, 3934317184, 4290838464, 4204853920, 4293984240, 4001951368, 4291624908, 4289396650, 4294967295, 3941264106, 4294967295, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 1061109567, 1061109567, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 1061109567, 1061109567, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 1061109567, 1061109567, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 4144959, 4144959,
  3936389248, 4293971136, 4204833440, 4293984240, 4004153480, 4294954188, 4289374890, 4294967295, 3941238920, 4294954188, 4210731690, 4294967295, 4008609928, 4294954188, 4294945450, 4294967295, 3936414368, 4293984240, 4204853920, 4293984240, 4004179626, 4294967295, 4289396650, 4294967295, 3941264106, 4294967295, 4210752250, 4294967295, 4008636142, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 1061109567, 1061109567, 4294967295, 4294967295, 872363007, 872363007, 4294967295, 4294967295, 859779903, 859779903, 4294967295, 4294967295, 4294967295, 4294967295, 252706815, 252706815, 252657471, 252657471, 16777215, 16777215, 16724991, 16724991, 1048575, 1048575, 996159, 996159,
  4238379136, 4243639488, 4288719520, 4293984240, 4289366152, 4294954188, 4289374890, 4294967295, 4244408456, 4244425932, 4294945450, 4294967295, 4294936712, 4294954188, 4294945450, 4294967295, 4238408864, 4243651824, 4288741280, 4293984240, 4289396650, 4294967295, 4289396650, 4294967295, 4244438268, 4244438268, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295, 4294967295,
  4294967295, 4294967295, 4294967295, 2004318071, 4294967295, 1600085855, 4294967295, 1465341783, 4294967295, 4294967295, 872363007, 863449975, 4294967295, 1600085855, 872363007, 324473687, 4294967295, 4294967295, 4294967295, 2004318071, 252706815, 252665695, 252706815, 117921623, 16777215, 16777215, 16724991, 7811959, 1048575, 1007455, 996351, 463703
]
private def noHitTable : Array ℕ := #[
  4294967295, 1431655765, 858993459, 286331153, 252645135, 84215045, 50529027, 16843009, 16711935, 5570645, 3342387, 1114129, 983055, 327685, 196611, 65537, 65535, 21845, 13107, 4369, 3855, 1285, 771, 257, 255, 85, 51, 17, 15, 5, 3, 1
]
private def weightTable : Array ℕ := #[
  1, 65815, 18290559, 394231807, 2147483647, 4294967295
]

def initialMask (ai ti b : ℕ) : ℕ := columnTable[(ai*3+ti)*8+b]!
def pairMask (ai : ℕ) (edge : Bool) (m : ℕ) : ℕ := pairTable[(ai*2+edge.toNat)*32+m]!
def noHitMask (u : ℕ) : ℕ := noHitTable[u]!
def weightMask (r : ℕ) : ℕ := weightTable[r]!

private def checkColumn (ai : ℕ) := ∀ (t : Fin 3) (b : Fin 8) (m : Fin 32),
  (initialMask ai t b).testBit m = true ↔ ColumnRule template5Words[ai]! template8Words[t.val]! b m
private instance (ai : ℕ) : Decidable (checkColumn ai) := by unfold checkColumn; infer_instance

private def checkPair (ai : ℕ) := ∀ (e : Bool) (m n : Fin 32),
  (pairMask ai e m).testBit n = true ↔ PairRule template5Words[ai]! e m n
private instance (ai : ℕ) : Decidable (checkPair ai) := by unfold checkPair; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_0 : checkColumn 0 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_1 : checkColumn 1 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_2 : checkColumn 2 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_3 : checkColumn 3 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_4 : checkColumn 4 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_5 : checkColumn 5 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_6 : checkColumn 6 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_7 : checkColumn 7 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkColumn_8 : checkColumn 8 := by decide +kernel
private theorem checkColumn_all (i : Fin 9) : checkColumn i.val := by
  fin_cases i
  · exact checkColumn_0
  · exact checkColumn_1
  · exact checkColumn_2
  · exact checkColumn_3
  · exact checkColumn_4
  · exact checkColumn_5
  · exact checkColumn_6
  · exact checkColumn_7
  · exact checkColumn_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_0 : checkPair 0 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_1 : checkPair 1 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_2 : checkPair 2 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_3 : checkPair 3 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_4 : checkPair 4 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_5 : checkPair 5 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_6 : checkPair 6 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_7 : checkPair 7 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem checkPair_8 : checkPair 8 := by decide +kernel
private theorem checkPair_all (i : Fin 9) : checkPair i.val := by
  fin_cases i
  · exact checkPair_0
  · exact checkPair_1
  · exact checkPair_2
  · exact checkPair_3
  · exact checkPair_4
  · exact checkPair_5
  · exact checkPair_6
  · exact checkPair_7
  · exact checkPair_8

theorem initialMask_spec (ai ti b m : ℕ) (hai : ai < 9) (hti : ti < 3) (hb : b < 8) (hm : m < 32) :
    (initialMask ai ti b).testBit m = true ↔ ColumnRule template5Words[ai]! template8Words[ti]! b m :=
  checkColumn_all ⟨ai,hai⟩ ⟨ti,hti⟩ ⟨b,hb⟩ ⟨m,hm⟩

theorem pairMask_spec (ai : ℕ) (edge : Bool) (m n : ℕ) (hai : ai < 9) (hm : m < 32) (hn : n < 32) :
    (pairMask ai edge m).testBit n = true ↔ PairRule template5Words[ai]! edge m n :=
  checkPair_all ⟨ai,hai⟩ edge ⟨m,hm⟩ ⟨n,hn⟩

private theorem noHit_checked : ∀ u m : Fin 32,
    (noHitMask u).testBit m = true ↔ NoHitRule u m := by decide +kernel

theorem noHitMask_spec (u m : ℕ) (hu : u < 32) (hm : m < 32) :
    (noHitMask u).testBit m = true ↔ NoHitRule u m := noHit_checked ⟨u,hu⟩ ⟨m,hm⟩

private theorem weight_checked : ∀ (r : Fin 6) (m : Fin 32),
    (weightMask r).testBit m = true ↔ weight m ≤ r := by decide +kernel

theorem weightMask_spec (r m : ℕ) (hr : r ≤ 5) (hm : m < 32) :
    (weightMask r).testBit m = true ↔ weight m ≤ r := weight_checked ⟨r,by omega⟩ ⟨m,hm⟩

end Ramsey14Extension

/- Six marked-vertex orderings of the three eight-vertex Ramsey templates.
The chosen vertex is kept at position zero. All permutations, marked transports,
adjacencies, degrees, and exact degree-five filters are kernel checked below. -/
namespace Ramsey14

def seedWords : List ℕ := [153315680, 15100232, 54732129, 218777676, 15028328, 30724739]
def seedBase : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]
def fixedOptPerm : Fin 6 → Fin 8 → Fin 8 := ![![0, 1, 2, 3, 4, 5, 6, 7], ![2, 0, 5, 6, 3, 7, 1, 4], ![4, 5, 6, 7, 2, 0, 1, 3], ![0, 2, 3, 1, 4, 5, 6, 7], ![4, 2, 7, 6, 0, 1, 3, 5], ![0, 1, 3, 5, 4, 7, 2, 6]]

private def markedSeed : Fin 3 → Fin 8 → Fin 6 := ![![0, 0, 1, 1, 2, 2, 2, 2], ![3, 3, 3, 3, 4, 4, 4, 4], ![5, 5, 5, 5, 5, 5, 5, 5]]
private def markedFn : Fin 3 → Fin 8 → Fin 8 → Fin 8 := ![![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 2, 3, 6, 7, 4, 5], ![2, 0, 5, 6, 3, 7, 1, 4], ![3, 0, 6, 5, 2, 4, 1, 7], ![4, 5, 6, 7, 2, 0, 1, 3], ![5, 4, 7, 6, 3, 1, 0, 2], ![6, 7, 4, 5, 2, 1, 0, 3], ![7, 6, 5, 4, 3, 0, 1, 2]], ![![0, 2, 3, 1, 4, 5, 6, 7], ![1, 2, 3, 0, 7, 5, 6, 4], ![2, 0, 1, 3, 5, 4, 7, 6], ![3, 0, 1, 2, 6, 4, 7, 5], ![4, 2, 7, 6, 0, 1, 3, 5], ![5, 0, 6, 7, 2, 3, 1, 4], ![6, 0, 5, 7, 3, 2, 1, 4], ![7, 2, 4, 6, 1, 0, 3, 5]], ![![0, 1, 3, 5, 4, 7, 2, 6], ![1, 0, 6, 7, 2, 5, 4, 3], ![2, 0, 7, 6, 1, 4, 5, 3], ![3, 6, 0, 4, 5, 2, 7, 1], ![4, 1, 5, 3, 0, 2, 7, 6], ![5, 2, 4, 3, 0, 1, 6, 7], ![6, 3, 1, 2, 7, 4, 5, 0], ![7, 3, 2, 1, 6, 5, 4, 0]]]

private theorem fixed_checked : ∀ s : Fin 6, Function.Bijective (fixedOptPerm s) ∧
    (∀ i j : Fin 8, maskAdj template8Words[(seedBase s).val]! (fixedOptPerm s i).val (fixedOptPerm s j).val ↔
      maskAdj seedWords[s.val]! i.val j.val) ∧
    ∀ b : Fin 8, Ramsey14Extension.degB template8Words[(seedBase s).val]! (fixedOptPerm s b).val =
      Ramsey14Extension.degB seedWords[s.val]! b.val := by decide +kernel

private theorem marked_checked : ∀ (t : Fin 3) (k : Fin 8),
    Function.Bijective (markedFn t k) ∧ markedFn t k 0 = k ∧
    seedBase (markedSeed t k) = t ∧
    ∀ i j : Fin 8, maskAdj template8Words[t.val]! (markedFn t k i).val (markedFn t k j).val ↔
      maskAdj seedWords[(markedSeed t k).val]! i.val j.val := by decide +kernel

private noncomputable def markedEquiv (t : Fin 3) (k : Fin 8) : Fin 8 ≃ Fin 8 :=
  Equiv.ofBijective (markedFn t k) (marked_checked t k).1

/-- The seed case depends only on the old marked index, not the ambient graph labeling. -/
theorem seed_transport {V : Type*} (H : SimpleGraph V) (t : Fin 3) (k : Fin 8) :
    ∃ s : Fin 6, ∀ b : Fin 8 ≃ V,
      (∀ i j, H.Adj (b i) (b j) ↔ maskAdj template8Words[t.val]! i.val j.val) →
      ∃ b' : Fin 8 ≃ V, b' 0 = b k ∧
        ∀ i j, H.Adj (b' i) (b' j) ↔ maskAdj seedWords[s.val]! i.val j.val := by
  refine ⟨markedSeed t k,?_⟩
  intro b hb
  refine ⟨(markedEquiv t k).trans b,?_,?_⟩
  · change b (markedFn t k 0) = b k
    rw [(marked_checked t k).2.1]
  · intro i j
    exact (hb (markedFn t k i) (markedFn t k j)).trans ((marked_checked t k).2.2.2 i j)

theorem seed_ordered_B {V : Type*} (H : SimpleGraph V) (b : Fin 8 ≃ V)
    (t : Fin 3) (k : Fin 8)
    (hb : ∀ i j, H.Adj (b i) (b j) ↔ maskAdj template8Words[t.val]! i.val j.val) :
    ∃ s : Fin 6, ∃ b' : Fin 8 ≃ V, b' 0 = b k ∧
      ∀ i j, H.Adj (b' i) (b' j) ↔ maskAdj seedWords[s.val]! i.val j.val := by
  obtain ⟨s,hs⟩ := seed_transport H t k
  obtain ⟨b',hm,ha⟩ := hs b hb
  exact ⟨s,b',hm,ha⟩

end Ramsey14

namespace Ramsey14Extension
open Ramsey14

def seedInitialMask (ai si b : ℕ) : ℕ :=
  initialMask ai (seedBase (Fin.ofNat 6 si)).val
    (fixedOptPerm (Fin.ofNat 6 si) (Fin.ofNat 8 b)).val

theorem seedInitialMask_spec (ai si b m : ℕ) (ha : ai < 9) (hsi : si < 6)
    (hb : b < 8) (hm : m < 32) :
    (seedInitialMask ai si b).testBit m = true ↔
      ColumnRule template5Words[ai]! seedWords[si]! b m := by
  let s : Fin 6 := ⟨si,hsi⟩
  let j : Fin 8 := ⟨b,hb⟩
  have es : Fin.ofNat 6 si = s := Fin.ext (Nat.mod_eq_of_lt hsi)
  have ej : Fin.ofNat 8 b = j := Fin.ext (Nat.mod_eq_of_lt hb)
  rw [seedInitialMask,es,ej,initialMask_spec ai (seedBase s).val _ m ha
    (seedBase s).isLt (fixedOptPerm s j).isLt hm]
  unfold ColumnRule
  rw [(fixed_checked s).2.2 j]

def seedFilter : Fin 6 → ℕ := ![1, 65814, 65814, 1, 65814, 65814]

private theorem seedFilter_checked : ∀ (s : Fin 6) (m : Fin 32),
    (seedFilter s).testBit m.val = true ↔ degB seedWords[s.val]! 0 + weight m.val = 5 := by
  decide +kernel

theorem seedFilter_spec (s : Fin 6) (m : ℕ) (hm : m < 32) :
    (seedFilter s).testBit m = true ↔ degB seedWords[s.val]! 0 + weight m = 5 :=
  seedFilter_checked s ⟨m,hm⟩

end Ramsey14Extension

namespace Ramsey14

/-- Bit m selects the least numerical mask in an Aut(A)-orbit. No completeness
of the automorphism list is needed for the normalization theorem: the finite
certificate below supplies an actual adjacency-preserving permutation. -/
def firstReps (ai : Fin 9) : ℕ :=
  ![0xb0bbb0bb, 0xbbbbbbbb, 0xcf00ffcf, 0xcfcfcfcf, 0xbb00ffbb, 0x8b008b8b, 0xc000cccf, 0xc000f0cf, 0x8000a0cb] ai

private def firstCodes (ai : Fin 9) (m : Fin 32) : ℕ :=
  (![![2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2830, 2830, 2826, 2830, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2830, 2830, 2826, 2830, 2930, 2930, 2926, 2930],
    ![2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930, 2930, 2930, 2926, 2930],
    ![2930, 2930, 2930, 2930, 2410, 2410, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2410, 2410, 2410, 2410, 2410, 2410, 2410, 2410, 2930, 2930, 2930, 2930, 2410, 2410, 2930, 2930],
    ![2930, 2930, 2930, 2930, 2910, 2910, 2930, 2930, 2930, 2930, 2930, 2930, 2910, 2910, 2930, 2930, 2930, 2930, 2930, 2930, 2910, 2910, 2930, 2930, 2930, 2930, 2930, 2930, 2910, 2910, 2930, 2930],
    ![2930, 2930, 2426, 2930, 2930, 2930, 2426, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2930, 2426, 2426, 2426, 2426, 2426, 2426, 2426, 2426, 2930, 2930, 2426, 2930, 2930, 2930, 2426, 2930],
    ![2930, 2930, 2926, 2930, 2902, 2910, 2886, 2930, 2930, 2930, 2926, 2930, 2902, 2910, 2886, 2930, 2430, 2430, 2426, 2430, 2402, 2410, 2386, 2430, 2930, 2930, 2926, 2930, 2902, 2910, 2886, 2930],
    ![2930, 2930, 2930, 2930, 2910, 2910, 2930, 2930, 1490, 1490, 2930, 2930, 2910, 2910, 2930, 2930, 1470, 1470, 2430, 2430, 2410, 2410, 2430, 2430, 1490, 1490, 1490, 1490, 990, 990, 2930, 2930],
    ![2930, 2930, 2930, 2930, 2410, 2410, 2930, 2930, 1790, 1790, 2830, 2830, 2930, 2930, 2930, 2930, 1070, 1070, 2410, 2410, 2110, 2110, 2410, 2410, 1490, 1490, 1790, 1790, 1070, 1070, 2930, 2930],
    ![2930, 2930, 2826, 2930, 2102, 2410, 2930, 2930, 1358, 2826, 1766, 2826, 714, 2930, 2826, 2930, 714, 2102, 1358, 2410, 1022, 2102, 2102, 2410, 298, 1358, 1358, 1766, 714, 1022, 298, 2930]] : Fin 9 → Fin 32 → ℕ) ai m

private def permFun (c : ℕ) (i : Fin 5) : Fin 5 :=
  ⟨(c / 5^i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Pull a five-bit column back along a coordinate permutation. -/
def permuteColumn (m : ℕ) (p : Fin 5 → Fin 5) : ℕ :=
  packColumn fun i => m.testBit (p i).val

set_option maxRecDepth 4000 in
private theorem first_certificate : ∀ (ai : Fin 9) (m : Fin 32),
    Function.Bijective (permFun (firstCodes ai m)) ∧
    (∀ i j : Fin 5,
      maskAdj template5Words[ai.val]! i.val j.val ↔
      maskAdj template5Words[ai.val]! (permFun (firstCodes ai m) i).val
        (permFun (firstCodes ai m) j).val) ∧
    (firstReps ai).testBit (permuteColumn m.val (permFun (firstCodes ai m))) = true := by
  decide +kernel

private noncomputable def firstPermutation (ai : Fin 9) (m : Fin 32) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (permFun (firstCodes ai m)) (first_certificate ai m).1

private theorem firstPermutation_adj (ai : Fin 9) (m : Fin 32) (i j : Fin 5) :
    maskAdj template5Words[ai.val]! i.val j.val ↔
      maskAdj template5Words[ai.val]! (firstPermutation ai m i).val
        (firstPermutation ai m j).val := (first_certificate ai m).2.1 i j

section
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
  (a : Fin 5 ≃ G.neighborSet v) (b : Fin 8 ≃ Gᶜ.neighborSet v)

theorem crossColumn_relabel (p : Equiv.Perm (Fin 5)) (j : Fin 8) :
    crossColumn G (p.trans a) b j = permuteColumn (crossColumn G a b j) p := by
  unfold crossColumn permuteColumn
  congr 1
  funext i
  rw [(packedColumn_spec _).2]
  rfl

/-- Relabel only the five neighbors of the center so an arbitrary chosen
cross-column is one of the certified first-column orbit representatives. -/
theorem canonical_first_column (ai : Fin 9) (j0 : Fin 8)
    (ha : ∀ i j : Fin 5,
      G.Adj (a i).val (a j).val ↔ maskAdj template5Words[ai.val]! i.val j.val) :
    ∃ a' : Fin 5 ≃ G.neighborSet v,
      (∀ i j : Fin 5, G.Adj (a' i).val (a' j).val ↔
        maskAdj template5Words[ai.val]! i.val j.val) ∧
      (firstReps ai).testBit (crossColumn G a' b j0) = true := by
  let m : Fin 32 := ⟨crossColumn G a b j0, crossColumn_lt G a b j0⟩
  let p := firstPermutation ai m
  refine ⟨p.trans a,?_,?_⟩
  · intro i j
    exact (ha (p i) (p j)).trans (firstPermutation_adj ai m i j).symm
  · rw [crossColumn_relabel]
    exact (first_certificate ai m).2.2

end
end Ramsey14

namespace Ramsey14
open Ramsey14Extension

private theorem index_of_mem {ws : List ℕ} {n w : ℕ} (len : ws.length = n)
    (h : w ∈ ws) : ∃ i : Fin n, ws[i.val]! = w := by
  obtain ⟨i, hi, hw⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, by omega⟩, by simpa [getElem!_pos, hi] using hw⟩

theorem count_for_classified {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v w : V) (nonadj : Gᶜ.Adj v w) (dw : G.degree w = 5) (size : Fintype.card V = 14)
    (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4) (edges : (G.cliqueFinset 2).card ≤ 40)
    (classified : ∃ a : Fin 5 ≃ G.neighborSet v, ∃ aw ∈ template5Words,
      ∃ b : Fin 8 ≃ Gᶜ.neighborSet v, ∃ tw ∈ template8Words,
      (∀ i j, G.Adj (a i).val (a j).val ↔ maskAdj aw i.val j.val) ∧
      (∀ i j, Gᶜ.Adj (b i).val (b j).val ↔ maskAdj tw i.val j.val))
    (noExt : ∀ (i : Fin 9) (t : Fin 6) (x : Fin 8 → ℕ),
      Conditions template5Words[i.val]! seedWords[t.val]! x →
      (firstReps i &&& seedFilter t).testBit (x 0) = true → False) : False := by
  obtain ⟨a, aw, hA, b, tw, hB, ha, hb⟩ := classified
  obtain ⟨i, rfl⟩ := index_of_mem (n := 9) (by decide) hA
  obtain ⟨t, rfl⟩ := index_of_mem (n := 3) (by decide) hB
  let mark : Gᶜ.neighborSet v := ⟨w, nonadj⟩
  let k : Fin 8 := b.symm mark
  obtain ⟨s, b', hmark, hb'⟩ := seed_ordered_B (Gᶜ.induce (Gᶜ.neighborSet v)) b t k hb
  have marked : (b' 0).val = w := by rw [hmark]; simp [k,mark]
  obtain ⟨a', ha', first⟩ := canonical_first_column G a b' i 0 ha
  have ⟨lo, bounds, budget⟩ := Counting.extension_scalars G v a' b' size red blue edges
    _ _ (crossColumn G a' b') ha' hb' (crossColumn_bit G a' b')
  have seedDeg := Counting.degree_B_mask G v a' b' _ _ hb' (crossColumn_bit G a' b') 0
  rw [marked,dw] at seedDeg
  have seed := (seedFilter_spec s _ (crossColumn_lt G a' b' 0)).mpr seedDeg.symm
  apply noExt i s _ (graph_conditions G a' b' red blue ha' hb' lo bounds budget)
  simp only [Nat.testBit_and,first,seed,Bool.true_and]

end Ramsey14

namespace Ramsey14Fast
open Ramsey14 Ramsey14Extension

-- A domain has one bit per permitted five-bit column.
def safeCost (w : ℕ) : ℕ :=
  if w = 0 then 36 else if w &&& weightMask 0 ≠ 0 then 0 else
    if w &&& weightMask 1 ≠ 0 then 1 else if w &&& weightMask 2 ≠ 0 then 2 else
    if w &&& weightMask 3 ≠ 0 then 3 else if w &&& weightMask 4 ≠ 0 then 4 else 5

def lookupWeight (m : ℕ) : ℕ :=
  (#[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5] : Array ℕ)[m]!

-- Collect the already chosen columns joined to both new B vertices.
def shared (bm : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::ms => (if bm % 2 = 1 then m else 0) ||| shared (bm/2) ms

def restrict (ai b m : ℕ) (rows : Array ℕ) (past : List ℕ) (dom : ℕ) (c : ℕ) : ℕ :=
  let rb := rows[b]!
  let rc := rows[c]!
  if rb.testBit c then
    dom &&& pairMask ai true m &&& noHitMask (m &&& shared (rb &&& rc) past)
  else dom &&& pairMask ai false m

def advance (ai b m : ℕ) (rows : Array ℕ) (past : List ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | c, u :: us => restrict ai b m rows past u c :: advance ai b m rows past (c+1) us

def dfs (ai : ℕ) (rows : Array ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | fuel+1, b, budget, past, w :: ds =>
    decide (((w :: ds).map safeCost).sum ≤ budget) &&
    w.bitIndices.any (fun m => decide (lookupWeight m ≤ budget) &&
      dfs ai rows fuel (b+1) (budget-lookupWeight m) (past++[m]) (advance ai b m rows past (b+1) ds))

def rowMasks (tw : ℕ) : Array ℕ := (List.range 8 |>.map fun i =>
  (List.range 8 |>.map fun j => if i ≠ j ∧ ¬maskAdj tw i j then 2^j else 0).sum).toArray

def initialDomains (ai : Fin 9) (ti : Fin 6) (first : ℕ) : List ℕ :=
  (List.range 8).map (fun b => if b=0 then seedInitialMask ai ti b &&& first
    else seedInitialMask ai ti b)

def runWith (ai : Fin 9) (ti : Fin 6) (first : ℕ) : Bool :=
  let aw := template5Words[ai.val]!
  let tw := seedWords[ti.val]!
  dfs ai (rowMasks tw) 8 0 (35-edgesA aw-edgesB tw) [] (initialDomains ai ti first)

def run (ai : Fin 9) (ti : Fin 6) : Bool := runWith ai ti (firstReps ai &&& seedFilter ti)

end Ramsey14Fast

namespace Ramsey14Extension
open Ramsey14

def getX (x : Fin 8 → ℕ) (i : ℕ) : ℕ := if h : i<8 then x ⟨i,h⟩ else 0

def partialCols (x : Fin 8 → ℕ) (b : ℕ) : List ℕ := (List.range b).map (getX x)

@[simp] theorem prefix_length (x : Fin 8 → ℕ) (b : ℕ) : (partialCols x b).length = b := by
  simp [partialCols]

theorem prefix_succ (x : Fin 8 → ℕ) (b : ℕ) :
    partialCols x (b+1) = partialCols x b ++ [getX x b] := by simp [partialCols,List.range_succ]

theorem pair_rule_of_conditions {aw tw : ℕ} {x : Fin 8 → ℕ} (h : Conditions aw tw x)
    (i c : Fin 8) (hic : i<c) :
    PairRule aw (decide (¬maskAdj tw i.val c.val)) (x i) (x c) := by
  unfold PairRule
  by_cases ht : maskAdj tw i.val c.val
  · simp only [ht,not_true_eq_false,decide_false]
    exact h.nonedgePair i c hic ht
  · simp only [ht,not_false_eq_true,decide_true,if_true]
    exact h.edgePair i c hic ht

end Ramsey14Extension

namespace Ramsey14Fast
open Ramsey14 Ramsey14Extension

private theorem weights_checked : ∀ m : Fin 32, lookupWeight m = weight m := by decide +kernel

theorem lookupWeight_eq {m : ℕ} (h : m < 32) : lookupWeight m = weight m :=
  weights_checked ⟨m,h⟩

theorem safeCost_le {w m : ℕ} (hm : m < 32) (h : w.testBit m = true) :
    safeCost w ≤ weight m := by
  have wn : w ≠ 0 := by rintro rfl; simp at h
  have nz (r : ℕ) (hr : r ≤ 5) (hwr : weight m ≤ r) : w &&& weightMask r ≠ 0 := by
    intro he
    have bit := (weightMask_spec r m hr hm).mpr hwr
    have bad := congrArg (fun z : ℕ => z.testBit m) he
    simp [Nat.testBit_and,h,bit] at bad
  have h0 := nz 0 (by decide)
  have h1 := nz 1 (by decide)
  have h2 := nz 2 (by decide)
  have h3 := nz 3 (by decide)
  have h4 := nz 4 (by decide)
  unfold safeCost
  split_ifs <;> omega

def remWeight (x : Fin 8 → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => weight (getX x b) + remWeight x (b+1) n

theorem remWeight_zero_eight (x : Fin 8 → ℕ) :
    remWeight x 0 8 = ∑ j, weight (x j) := by
  simp [remWeight, getX, Fin.sum_univ_succ]

end Ramsey14Fast

namespace Ramsey14Fast
open Ramsey14Extension

def Covers (x : Fin 8 → ℕ) (b : ℕ) : List ℕ → Prop
  | [] => True
  | w :: ws => w.testBit (getX x b) = true ∧ Covers x (b+1) ws

end Ramsey14Fast

namespace Ramsey14Fast
open Ramsey14 Ramsey14Extension

private theorem coverCost {x : Fin 8 → ℕ} (bounded : ∀ j, x j < 32)
    (ds : List ℕ) (b : ℕ) (lengthBound : b + ds.length ≤ 8)
    (cov : Covers x b ds) : (ds.map safeCost).sum ≤ remWeight x b ds.length := by
  induction ds generalizing b with
  | nil => simp [remWeight]
  | cons u us ih =>
    have hb : b < 8 := by simp only [List.length_cons] at lengthBound; omega
    have tail := ih (b+1) (by simp only [List.length_cons] at lengthBound; omega) cov.2
    have hm : getX x b < 32 := by simpa [getX,hb] using bounded ⟨b,hb⟩
    have head := safeCost_le hm cov.1
    simpa [remWeight] using Nat.add_le_add head tail

theorem initial_covers (ai : Fin 9) (ti : Fin 6) {x : Fin 8 → ℕ}
    (h : Conditions template5Words[ai.val]! seedWords[ti.val]! x) (first : ℕ)
    (hf : first.testBit (x 0) = true) : Covers x 0 (initialDomains ai ti first) := by
  have he (j : Fin 8) : (seedInitialMask ai ti j).testBit (x j) = true := by
    apply (seedInitialMask_spec ai ti j _ ai.isLt ti.isLt j.isLt (h.bounded j)).mpr
    exact ⟨h.columnBounds j,fun i l m il lm hil him hlm => h.hitTriple i l m il lm hil him hlm j⟩
  refine ⟨?_,he 1,he 2,he 3,he 4,he 5,he 6,he 7,trivial⟩
  change (seedInitialMask ai ti 0 &&& first).testBit (x 0) = true
  rw [Nat.testBit_and,hf,Bool.and_true]
  exact he 0

theorem dfs_complete (ai : Fin 9) (ti : Fin 6) {x : Fin 8 → ℕ}
    (h : Conditions template5Words[ai.val]! seedWords[ti.val]! x)
    (al : ∀ (b m c : ℕ) (p ds : List ℕ),
      (advance ai b m (rowMasks seedWords[ti.val]!) p c ds).length = ds.length)
    (preserve : ∀ (b c : ℕ) (ds : List ℕ), b < c → c + ds.length ≤ 8 → Covers x c ds →
      Covers x c (advance ai b (getX x b) (rowMasks seedWords[ti.val]!) (partialCols x b) c ds))
    (fuel b budget : ℕ) (ds : List ℕ) (hlen : ds.length = fuel) (hb : b+fuel = 8)
    (cov : Covers x b ds) (cost : remWeight x b fuel ≤ budget) :
    dfs ai (rowMasks seedWords[ti.val]!) fuel b budget (partialCols x b) ds = true := by
  induction fuel generalizing b budget ds with
  | zero =>
    have emp := List.length_eq_zero_iff.mp hlen
    simp [emp,dfs]
  | succ fuel ih =>
    cases ds with
    | nil => simp at hlen
    | cons u us =>
      have hlen' : us.length = fuel := by simpa using hlen
      have hb8 : b < 8 := by omega
      have cs := coverCost h.bounded (u::us) b (by simp [hlen'];omega) cov
      have test : ((u::us).map safeCost).sum ≤ budget := le_trans (hlen ▸ cs) cost
      rw [dfs,Bool.and_eq_true]
      refine ⟨decide_eq_true test,List.any_eq_true.mpr ⟨getX x b,Nat.mem_bitIndices.mpr cov.1,?_⟩⟩
      have hm : getX x b < 32 := by simpa [getX,hb8] using h.bounded ⟨b,hb8⟩
      have cost' : weight (getX x b) + remWeight x (b+1) fuel ≤ budget := cost
      have part := preserve b (b+1) us (by omega) (by omega) cov.2
      rw [Bool.and_eq_true,lookupWeight_eq hm]
      have small : weight (getX x b) ≤ budget := by omega
      refine ⟨decide_eq_true small,?_⟩
      rw [← prefix_succ]
      apply ih (b+1) (budget - weight (getX x b)) _
      · rw [al,hlen']
      · omega
      · exact part
      · omega

end Ramsey14Fast

namespace Ramsey14Fast
open Ramsey14 Ramsey14Extension

private theorem rowMasks_checked : ∀ (t : Fin 6) (i j : Fin 8),
    ((rowMasks seedWords[t.val]!)[i.val]!).testBit j.val = true ↔
      i.val ≠ j.val ∧ ¬maskAdj seedWords[t.val]! i.val j.val := by decide +kernel

theorem rowMasks_bit (t : Fin 6) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    ((rowMasks seedWords[t.val]!)[i]!).testBit j = true ↔
      i ≠ j ∧ ¬maskAdj seedWords[t.val]! i j :=
  rowMasks_checked t ⟨i,hi⟩ ⟨j,hj⟩

/-- A bit in the collected OR has a concrete contributing earlier column. -/
theorem shared_bit_witness (bm : ℕ) (past : List ℕ) (a : ℕ)
    (h : (shared bm past).testBit a = true) :
    ∃ i : Fin past.length, bm.testBit i.val = true ∧ (past.get i).testBit a = true := by
  induction past generalizing bm with
  | nil => simp [shared] at h
  | cons m ms ih =>
    simp only [shared,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hm | ht
    · have hb : bm % 2 = 1 := by
        by_contra no
        simp [no] at hm
      refine ⟨⟨0,by simp⟩,?_,?_⟩
      · simpa only [Nat.testBit_zero,decide_eq_true_eq] using hb
      · simpa only [if_pos hb,List.get_eq_getElem,List.getElem_cons_zero] using hm
    · obtain ⟨i,hi,ha⟩ := ih (bm/2) ht
      refine ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,?_,?_⟩
      · simpa only [Nat.testBit_div_two] using hi
      · simpa using ha

theorem shared_prefix_witness {x : Fin 8 → ℕ} {b bm a : ℕ}
    (h : (shared bm (partialCols x b)).testBit a = true) :
    ∃ i < b, bm.testBit i = true ∧ (getX x i).testBit a = true := by
  obtain ⟨i,hi,ha⟩ := shared_bit_witness bm (partialCols x b) a h
  refine ⟨i.val,by simpa using i.isLt,hi,?_⟩
  have hi' : i.val < ((List.range b).map (getX x)).length := by simpa [partialCols] using i.isLt
  have ha' : (((List.range b).map (getX x))[i.val]'hi').testBit a = true := ha
  simpa only [List.getElem_map,List.getElem_range] using ha'

private theorem mask_comm (w i j : ℕ) : maskAdj w i j ↔ maskAdj w j i := by
  simp [maskAdj,edgeIndex,max_comm,min_comm,ne_comm]

theorem restrict_preserves (ai : Fin 9) (ti : Fin 6) {x : Fin 8 → ℕ}
    (h : Conditions template5Words[ai.val]! seedWords[ti.val]! x)
    {b c dom : ℕ} (hbc : b < c) (hc : c < 8)
    (hd : dom.testBit (getX x c) = true) :
    (restrict ai.val b (getX x b) (rowMasks seedWords[ti.val]!)
      (partialCols x b) dom c).testBit (getX x c) = true := by
  have hb : b < 8 := by omega
  have hm : getX x b < 32 := by simpa [getX,hb] using h.bounded ⟨b,hb⟩
  have hn : getX x c < 32 := by simpa [getX,hc] using h.bounded ⟨c,hc⟩
  let rows := rowMasks seedWords[ti.val]!
  have edge_eq : rows[b]!.testBit c = decide (¬maskAdj seedWords[ti.val]! b c) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact (rowMasks_bit ti hb hc).trans (and_iff_right (by omega))
  have pr : PairRule template5Words[ai.val]! (rows[b]!.testBit c) (getX x b) (getX x c) := by
    rw [edge_eq]
    simpa [getX,hb,hc] using pair_rule_of_conditions h ⟨b,hb⟩ ⟨c,hc⟩ (by change b<c; exact hbc)
  have pairbit := (pairMask_spec ai.val (rows[b]!.testBit c) _ _ ai.isLt hm hn).mpr pr
  change (let rb := rows[b]!; let rc := rows[c]!; if rb.testBit c then
    dom &&& pairMask ai.val true (getX x b) &&& noHitMask (getX x b &&& shared (rb &&& rc) (partialCols x b))
    else dom &&& pairMask ai.val false (getX x b)).testBit (getX x c) = true
  dsimp only
  split_ifs with edge
  · have ht := (rowMasks_bit ti hb hc).mp edge
    have uBound : getX x b &&& shared (rows[b]! &&& rows[c]!) (partialCols x b) < 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left hm
    have nh : NoHitRule (getX x b &&& shared (rows[b]! &&& rows[c]!) (partialCols x b)) (getX x c) := by
      intro a ha
      have both : (getX x b).testBit a.val = true ∧
          (shared (rows[b]! &&& rows[c]!) (partialCols x b)).testBit a.val = true := by
        simpa only [Nat.testBit_and,Bool.and_eq_true] using ha.1
      obtain ⟨i,hi,hrow,hxi⟩ := shared_prefix_witness both.2
      have hi8 : i<8 := by omega
      have rowbits : rows[b]!.testBit i = true ∧ rows[c]!.testBit i = true := by
        simpa only [Nat.testBit_and,Bool.and_eq_true] using hrow
      have ib := (rowMasks_bit ti hb hi8).mp rowbits.1
      have ic := (rowMasks_bit ti hc hi8).mp rowbits.2
      apply h.triangle ⟨i,hi8⟩ ⟨b,hb⟩ ⟨c,hc⟩ (by change i<b; exact hi)
        (by change b<c; exact hbc) (fun q => ib.2 ((mask_comm _ _ _).mp q))
        (fun q => ic.2 ((mask_comm _ _ _).mp q)) ht.2 a
      simpa [getX,hi8,hb,hc] using And.intro hxi (And.intro both.1 ha.2)
    have nb := (noHitMask_spec _ _ uBound hn).mpr nh
    simp only [edge] at pairbit
    simpa only [Nat.testBit_and,Bool.and_eq_true] using And.intro (And.intro hd pairbit) nb
  · have en : rows[b]!.testBit c = false := Bool.eq_false_iff.mpr edge
    simp only [en] at pairbit
    simpa only [Nat.testBit_and,Bool.and_eq_true] using And.intro hd pairbit

theorem advance_length (ai b m : ℕ) (rows : Array ℕ) (past : List ℕ) (c : ℕ) (ds : List ℕ) :
    (advance ai b m rows past c ds).length = ds.length := by
  induction ds generalizing c with
  | nil => rfl
  | cons u us ih => simp only [advance,List.length_cons,ih]

theorem advance_preserves (ai : Fin 9) (ti : Fin 6) {x : Fin 8 → ℕ}
    (h : Conditions template5Words[ai.val]! seedWords[ti.val]! x)
    {b c : ℕ} {ds : List ℕ} (hbc : b < c) (hcap : c+ds.length ≤ 8)
    (cover : Covers x c ds) :
    Covers x c (advance ai.val b (getX x b) (rowMasks seedWords[ti.val]!) (partialCols x b) c ds) := by
  induction ds generalizing c with
  | nil => trivial
  | cons u us ih =>
    rcases cover with ⟨head,tail⟩
    change _ ∧ _
    refine ⟨restrict_preserves ai ti h hbc (by simp only [List.length_cons] at hcap; omega) head,?_⟩
    exact ih (by omega) (by simp only [List.length_cons] at hcap; omega) tail

end Ramsey14Fast

namespace Ramsey14Fast
open Ramsey14 Ramsey14Extension

theorem runWith_complete (ai : Fin 9) (ti : Fin 6) {x : Fin 8 → ℕ}
    (h : Conditions template5Words[ai.val]! seedWords[ti.val]! x)
    {first : ℕ} (hf : first.testBit (x 0) = true) : runWith ai ti first = true := by
  have budget : remWeight x 0 8 ≤ 35 - edgesA template5Words[ai.val]! - edgesB seedWords[ti.val]! := by
    rw [remWeight_zero_eight]
    have := h.budget
    omega
  exact dfs_complete ai ti h
    (fun b m c p ds => advance_length ai b m _ p c ds)
    (fun b c ds hbc hc cov => advance_preserves ai ti h hbc hc cov)
    8 0 _ (initialDomains ai ti first) (by simp [initialDomains]) rfl (initial_covers ai ti h first hf) budget

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked0_0 : run 0 0 = false := by
  change dfs 0 #[110,157,163,83,202,197,57,54] 8 0 15 [] [0x0,0x166e7eee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked0_1 : run 0 1 = false := by
  change dfs 0 #[102,93,43,150,202,197,179,120] 8 0 15 [] [0x2,0x166e7eee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x166e7eee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked0_2 : run 0 2 = false := by
  change dfs 0 #[204,60,163,83,106,214,185,101] 8 0 15 [] [0x2,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x166e7eee,0x166e7eee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked0_3 : run 0 3 = false := by
  change dfs 0 #[230,217,185,118,142,77,43,23] 8 0 14 [] [0x0,0x166e7eee,0x166e7eee,0x166e7eee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked0_4 : run 0 4 = false := by
  change dfs 0 #[102,61,83,178,206,203,181,120] 8 0 14 [] [0x2,0x166e7eee,0x7eeefeee,0x7eeefeee,0x166e7eee,0x166e7eee,0x166e7eee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked0_5 : run 0 5 = false := by
  change dfs 0 #[184,108,90,39,197,139,150,113] 8 0 16 [] [0x2,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked1_0 : run 1 0 = false := by
  change dfs 1 #[110,157,163,83,202,197,57,54] 8 0 14 [] [0x0,0x166e7eee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked1_1 : run 1 1 = false := by
  change dfs 1 #[102,93,43,150,202,197,179,120] 8 0 14 [] [0x2,0x166e7eee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x166e7eee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked1_2 : run 1 2 = false := by
  change dfs 1 #[204,60,163,83,106,214,185,101] 8 0 14 [] [0x2,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x166e7eee,0x166e7eee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked1_3 : run 1 3 = false := by
  change dfs 1 #[230,217,185,118,142,77,43,23] 8 0 13 [] [0x0,0x166e7eee,0x166e7eee,0x166e7eee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked1_4 : run 1 4 = false := by
  change dfs 1 #[102,61,83,178,206,203,181,120] 8 0 13 [] [0x2,0x166e7eee,0x7eeefeee,0x7eeefeee,0x166e7eee,0x166e7eee,0x166e7eee,0x7eeefeee] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked1_5 : run 1 5 = false := by
  change dfs 1 #[184,108,90,39,197,139,150,113] 8 0 15 [] [0x2,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee,0x7eeefeee] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked2_0 : run 2 0 = false := by
  change dfs 2 #[110,157,163,83,202,197,57,54] 8 0 15 [] [0x0,0x167a6eea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked2_1 : run 2 1 = false := by
  change dfs 2 #[102,93,43,150,202,197,179,120] 8 0 15 [] [0x2,0x167a6eea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x167a6eea,0x7efaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked2_2 : run 2 2 = false := by
  change dfs 2 #[204,60,163,83,106,214,185,101] 8 0 15 [] [0x2,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x167a6eea,0x167a6eea,0x7efaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked2_3 : run 2 3 = false := by
  change dfs 2 #[230,217,185,118,142,77,43,23] 8 0 14 [] [0x0,0x167a6eea,0x167a6eea,0x167a6eea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked2_4 : run 2 4 = false := by
  change dfs 2 #[102,61,83,178,206,203,181,120] 8 0 14 [] [0x2,0x167a6eea,0x7efaeeea,0x7efaeeea,0x167a6eea,0x167a6eea,0x167a6eea,0x7efaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked2_5 : run 2 5 = false := by
  change dfs 2 #[184,108,90,39,197,139,150,113] 8 0 16 [] [0x2,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea,0x7efaeeea] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked3_0 : run 3 0 = false := by
  change dfs 3 #[110,157,163,83,202,197,57,54] 8 0 13 [] [0x0,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked3_1 : run 3 1 = false := by
  change dfs 3 #[102,93,43,150,202,197,179,120] 8 0 13 [] [0x6,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked3_2 : run 3 2 = false := by
  change dfs 3 #[204,60,163,83,106,214,185,101] 8 0 13 [] [0x6,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x167e7efe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked3_3 : run 3 3 = false := by
  change dfs 3 #[230,217,185,118,142,77,43,23] 8 0 12 [] [0x0,0x167e7efe,0x167e7efe,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked3_4 : run 3 4 = false := by
  change dfs 3 #[102,61,83,178,206,203,181,120] 8 0 12 [] [0x6,0x167e7efe,0x7efefefe,0x7efefefe,0x167e7efe,0x167e7efe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked3_5 : run 3 5 = false := by
  change dfs 3 #[184,108,90,39,197,139,150,113] 8 0 14 [] [0x6,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked4_0 : run 4 0 = false := by
  change dfs 4 #[110,157,163,83,202,197,57,54] 8 0 14 [] [0x0,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked4_1 : run 4 1 = false := by
  change dfs 4 #[102,93,43,150,202,197,179,120] 8 0 14 [] [0x12,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked4_2 : run 4 2 = false := by
  change dfs 4 #[204,60,163,83,106,214,185,101] 8 0 14 [] [0x12,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x167e7efe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked4_3 : run 4 3 = false := by
  change dfs 4 #[230,217,185,118,142,77,43,23] 8 0 13 [] [0x0,0x167e7efe,0x167e7efe,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked4_4 : run 4 4 = false := by
  change dfs 4 #[102,61,83,178,206,203,181,120] 8 0 13 [] [0x12,0x167e7efe,0x7efefefe,0x7efefefe,0x167e7efe,0x167e7efe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked4_5 : run 4 5 = false := by
  change dfs 4 #[184,108,90,39,197,139,150,113] 8 0 15 [] [0x12,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked5_0 : run 5 0 = false := by
  change dfs 5 #[110,157,163,83,202,197,57,54] 8 0 12 [] [0x0,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked5_1 : run 5 1 = false := by
  change dfs 5 #[102,93,43,150,202,197,179,120] 8 0 12 [] [0x2,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked5_2 : run 5 2 = false := by
  change dfs 5 #[204,60,163,83,106,214,185,101] 8 0 12 [] [0x2,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x167e7efe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked5_3 : run 5 3 = false := by
  change dfs 5 #[230,217,185,118,142,77,43,23] 8 0 11 [] [0x0,0x167e7efe,0x167e7efe,0x167e7efe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked5_4 : run 5 4 = false := by
  change dfs 5 #[102,61,83,178,206,203,181,120] 8 0 11 [] [0x2,0x167e7efe,0x7efefefe,0x7efefefe,0x167e7efe,0x167e7efe,0x167e7efe,0x7efefefe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked5_5 : run 5 5 = false := by
  change dfs 5 #[184,108,90,39,197,139,150,113] 8 0 13 [] [0x2,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe,0x7efefefe] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked6_0 : run 6 0 = false := by
  change dfs 6 #[110,157,163,83,202,197,57,54] 8 0 16 [] [0x0,0x176a6aea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked6_1 : run 6 1 = false := by
  change dfs 6 #[102,93,43,150,202,197,179,120] 8 0 16 [] [0x2,0x176a6aea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x176a6aea,0x7feaeaea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked6_2 : run 6 2 = false := by
  change dfs 6 #[204,60,163,83,106,214,185,101] 8 0 16 [] [0x2,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x176a6aea,0x176a6aea,0x7feaeaea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked6_3 : run 6 3 = false := by
  change dfs 6 #[230,217,185,118,142,77,43,23] 8 0 15 [] [0x0,0x176a6aea,0x176a6aea,0x176a6aea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked6_4 : run 6 4 = false := by
  change dfs 6 #[102,61,83,178,206,203,181,120] 8 0 15 [] [0x2,0x176a6aea,0x7feaeaea,0x7feaeaea,0x176a6aea,0x176a6aea,0x176a6aea,0x7feaeaea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked6_5 : run 6 5 = false := by
  change dfs 6 #[184,108,90,39,197,139,150,113] 8 0 17 [] [0x2,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea,0x7feaeaea] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked7_0 : run 7 0 = false := by
  change dfs 7 #[110,157,163,83,202,197,57,54] 8 0 14 [] [0x0,0x177a6eea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked7_1 : run 7 1 = false := by
  change dfs 7 #[102,93,43,150,202,197,179,120] 8 0 14 [] [0x2,0x177a6eea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x177a6eea,0x7ffaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked7_2 : run 7 2 = false := by
  change dfs 7 #[204,60,163,83,106,214,185,101] 8 0 14 [] [0x2,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x177a6eea,0x177a6eea,0x7ffaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked7_3 : run 7 3 = false := by
  change dfs 7 #[230,217,185,118,142,77,43,23] 8 0 13 [] [0x0,0x177a6eea,0x177a6eea,0x177a6eea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked7_4 : run 7 4 = false := by
  change dfs 7 #[102,61,83,178,206,203,181,120] 8 0 13 [] [0x2,0x177a6eea,0x7ffaeeea,0x7ffaeeea,0x177a6eea,0x177a6eea,0x177a6eea,0x7ffaeeea] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked7_5 : run 7 5 = false := by
  change dfs 7 #[184,108,90,39,197,139,150,113] 8 0 15 [] [0x2,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea,0x7ffaeeea] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked8_0 : run 8 0 = false := by
  change dfs 8 #[110,157,163,83,202,197,57,54] 8 0 13 [] [0x1,0x177f7fff,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked8_1 : run 8 1 = false := by
  change dfs 8 #[102,93,43,150,202,197,179,120] 8 0 13 [] [0x2,0x177f7fff,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x177f7fff,0x7ffffffe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked8_2 : run 8 2 = false := by
  change dfs 8 #[204,60,163,83,106,214,185,101] 8 0 13 [] [0x2,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x177f7fff,0x177f7fff,0x7ffffffe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked8_3 : run 8 3 = false := by
  change dfs 8 #[230,217,185,118,142,77,43,23] 8 0 12 [] [0x1,0x177f7fff,0x177f7fff,0x177f7fff,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked8_4 : run 8 4 = false := by
  change dfs 8 #[102,61,83,178,206,203,181,120] 8 0 12 [] [0x2,0x177f7fff,0x7ffffffe,0x7ffffffe,0x177f7fff,0x177f7fff,0x177f7fff,0x7ffffffe] = false
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem checked8_5 : run 8 5 = false := by
  change dfs 8 #[184,108,90,39,197,139,150,113] 8 0 14 [] [0x2,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe,0x7ffffffe] = false
  decide +kernel

end Ramsey14Fast

namespace Ramsey14Fast
open Ramsey14 Ramsey14Extension

set_option maxRecDepth 10000 in
theorem checked (ai : Fin 9) (ti : Fin 6) : run ai ti = false := by
  fin_cases ai <;> fin_cases ti
  · exact checked0_0
  · exact checked0_1
  · exact checked0_2
  · exact checked0_3
  · exact checked0_4
  · exact checked0_5
  · exact checked1_0
  · exact checked1_1
  · exact checked1_2
  · exact checked1_3
  · exact checked1_4
  · exact checked1_5
  · exact checked2_0
  · exact checked2_1
  · exact checked2_2
  · exact checked2_3
  · exact checked2_4
  · exact checked2_5
  · exact checked3_0
  · exact checked3_1
  · exact checked3_2
  · exact checked3_3
  · exact checked3_4
  · exact checked3_5
  · exact checked4_0
  · exact checked4_1
  · exact checked4_2
  · exact checked4_3
  · exact checked4_4
  · exact checked4_5
  · exact checked5_0
  · exact checked5_1
  · exact checked5_2
  · exact checked5_3
  · exact checked5_4
  · exact checked5_5
  · exact checked6_0
  · exact checked6_1
  · exact checked6_2
  · exact checked6_3
  · exact checked6_4
  · exact checked6_5
  · exact checked7_0
  · exact checked7_1
  · exact checked7_2
  · exact checked7_3
  · exact checked7_4
  · exact checked7_5
  · exact checked8_0
  · exact checked8_1
  · exact checked8_2
  · exact checked8_3
  · exact checked8_4
  · exact checked8_5

theorem no_extension (ai : Fin 9) (ti : Fin 6) (x : Fin 8 → ℕ)
    (h : Conditions template5Words[ai.val]! seedWords[ti.val]! x)
    (hf : (firstReps ai &&& seedFilter ti).testBit (x 0) = true) : False := by
  have yes := runWith_complete ai ti h hf
  have no := checked ai ti
  change runWith ai ti (firstReps ai &&& seedFilter ti) = false at no
  exact (by decide : true ≠ false) (yes.symm.trans no)

end Ramsey14Fast

namespace Ramsey14
open Finset
open scoped BigOperators

/-- With minimum degree five and at most forty edges on fourteen vertices,
at least four vertices attain the minimum. -/
theorem four_degree_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (size : Fintype.card V = 14) (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4)
    (edges : (G.cliqueFinset 2).card ≤ 40) :
    4 ≤ ((Finset.univ : Finset V).filter (fun v => G.degree v = 5)).card := by
  let S := (Finset.univ : Finset V).filter (fun v => G.degree v = 5)
  have lower (v : V) : 5 ≤ G.degree v := degree_ge_five G size red blue v
  have weighted := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (f := fun v => if v∈S then 5 else 6)
    (g := fun v => G.degree v) (fun v _ => by
      by_cases hv : v∈S
      · have eq : G.degree v = 5 := (Finset.mem_filter.mp hv).2
        simp [hv,eq]
      · have ne : G.degree v ≠ 5 := by simpa [S] using hv
        have := lower v
        simp only [if_neg hv]
        omega)
  have total := degree_sum G (Finset.univ : Finset V)
  simp only [←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree,
    Finset.subset_univ,Finset.filter_true] at total
  have sumsplit : (∑ v : V, if v∈S then 5 else 6) = 5*S.card + 6*(14-S.card) := by
    have h := Finset.sum_ite (s := (Finset.univ : Finset V)) (p := fun v => v∈S)
      (f := fun _ => (5 : ℕ)) (g := fun _ => (6 : ℕ))
    have eqS : ((Finset.univ : Finset V).filter (fun v => v∈S)) = S := by ext v; simp
    have cc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => v∈S)
    rw [eqS,Finset.card_univ,size] at cc
    have bound : S.card ≤ 14 := by
      simpa only [Finset.card_univ,size] using Finset.card_le_card (Finset.subset_univ S)
    simp only [eqS,Finset.sum_const,smul_eq_mul] at h
    rw [show ((Finset.univ : Finset V).filter (fun v => ¬v∈S)).card = 14-S.card by omega] at h
    simpa only [mul_comm] using h
  rw [sumsplit] at weighted
  have bound : S.card ≤ 14 := by
    simpa only [Finset.card_univ,size] using Finset.card_le_card (Finset.subset_univ S)
  change 4 ≤ S.card
  omega

/-- Two minimum-degree vertices can be chosen nonadjacent. -/
theorem exists_nonadjacent_degree_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (size : Fintype.card V = 14) (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4)
    (edges : (G.cliqueFinset 2).card ≤ 40) :
    ∃ v w, G.degree v = 5 ∧ G.degree w = 5 ∧ Gᶜ.Adj v w := by
  let S := (Finset.univ : Finset V).filter (fun v => G.degree v = 5)
  have card : 4 ≤ S.card := four_degree_five G size red blue edges
  obtain ⟨t,ts,ht⟩ := Finset.exists_subset_card_eq card
  by_contra! none
  apply red t
  refine ⟨?_,ht⟩
  intro v hv w hw ne
  have dv := (Finset.mem_filter.mp (ts hv)).2
  have dw := (Finset.mem_filter.mp (ts hw)).2
  by_contra bad
  exact none v w dv dw ((G.compl_adj ..).mpr ⟨ne,bad⟩)

end Ramsey14

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.H1 := by
  intro V _ _ G _ size red blue
  by_contra! h
  have edges : (G.cliqueFinset 2).card ≤ 40 := by omega
  obtain ⟨v,w,hv,hw,vw⟩ := Ramsey14.exists_nonadjacent_degree_five G size red blue edges
  have labels := Ramsey14.classify_neighborhoods G v size hv red blue
    @Ramsey14.classify5 @Ramsey14.classify8
  exact Ramsey14.count_for_classified G v w vw hw size red blue edges labels Ramsey14Fast.no_extension
