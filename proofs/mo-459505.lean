import OMAStatements.S_mo_459505
import Mathlib
open OMA.S_mo_459505
namespace Counter
abbrev I := Fin 27
abbrev V := I → ℂ
abbrev G := Aut 27
private def sg (b : Bool) : ℂ := if b then -1 else 1
private def C (g : G) (p : I → I) := ∀ i, ∃ b : Bool, ∀ v : V, g v i = sg b * v (p i)
private theorem cm {g h : G} {p q} (a : C g p) (b : C h q) : C (g*h) (fun i => q (p i)) := by
  intro i
  obtain ⟨x,hx⟩ := a i
  obtain ⟨y,hy⟩ := b (p i)
  refine ⟨xor x y, fun v => ?_⟩
  rw [LinearEquiv.mul_apply,hx,hy]
  cases x <;> cases y <;> simp [sg]
private theorem ci {g : G} {p q : I → I} (a : C g p) (h : ∀ i, p (q i) = i) : C g⁻¹ q := by
  intro i
  obtain ⟨b,hb⟩ := a (q i)
  refine ⟨b,fun v => ?_⟩
  have he := hb (g⁻¹ v)
  simp [h] at he
  cases b <;> simp [sg] at he ⊢ <;> simp [he]
private theorem unique {g : G} {p q} (a : C g p) (b : C g q) : p = q := by
  funext i
  by_contra hn
  obtain ⟨x,hx⟩ := a i
  obtain ⟨y,hy⟩ := b i
  have hh := (hx (Pi.single (p i) 1)).symm.trans (hy _)
  cases x <;> simp [sg,Pi.single_eq_of_ne (Ne.symm hn)] at hh
private def shift (k : I) (i : I) := i+k
private def H : Subgroup G where
  carrier := {g | ∃ k, C g (shift k)}
  one_mem' := ⟨0,fun i => ⟨false,by simp [sg,shift]⟩⟩
  mul_mem' := by
    rintro a b ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, ?_⟩
    change C (a*b) (fun i => i + (k+l))
    simpa [shift, add_assoc] using cm hk hl
  inv_mem' := by
    rintro a ⟨k,hk⟩
    exact ⟨-k,ci hk (by simp [shift])⟩
private theorem finiteH : Finite H := by
  classical
  have par (g : H) : ∃ a : I × (I → Bool), ∀ i v, g.val v i = sg (a.2 i) * v (shift a.1 i) := by
    obtain ⟨k,hk⟩ := g.property
    choose b hb using hk
    exact ⟨(k,b), hb⟩
  choose f hf using par
  apply Finite.of_injective f
  intro a b e
  apply Subtype.ext
  ext v i
  rw [hf a,hf b,e]
private def perm (p q : I → I) (hp : ∀ i,p (q i)=i) (hq : ∀ i,q (p i)=i) : G where
  toFun v i := v (p i)
  invFun v i := v (q i)
  left_inv v := by ext; simp [hp]
  right_inv v := by ext; simp [hq]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem cp (p q : I → I) (hp hq) : C (perm p q hp hq) p := fun _ => ⟨false,by simp [perm,sg]⟩
private def tr (k : I) := perm (shift k) (shift (-k)) (by simp [shift]) (by simp [shift])
private theorem trH (k : I) : tr k ∈ H := by
  refine ⟨k, ?_⟩
  exact cp (shift k) (shift (-k)) (by simp [shift]) (by simp [shift])
private def flip (j : I) : G where
  toFun v i := if i=j then -v i else v i
  invFun v i := if i=j then -v i else v i
  left_inv v := by ext i; by_cases h : i=j <;> simp [h]
  right_inv v := by ext i; by_cases h : i=j <;> simp [h]
  map_add' v w := by ext i; by_cases h : i=j <;> simp [h, add_comm]
  map_smul' c v := by ext i; by_cases h : i=j <;> simp [h]
private theorem flipH (j : I) : flip j ∈ H := by
  refine ⟨0,fun i => ⟨decide (i=j),fun v => ?_⟩⟩
  by_cases h : i=j <;> simp [flip,sg,h,shift]
private theorem irr (W : Submodule ℂ V) (h : ∀ g ∈ H, ∀ v ∈ W, g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨v,hv,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by contrapose! vn; ext i; exact vn i
  have he : Pi.single j (1 : ℂ) ∈ W := by
    convert W.smul_mem ((2*v j)⁻¹) (W.sub_mem hv (h _ (flipH j) _ hv)) using 1
    ext i
    by_cases eq : i=j
    · subst i; simp [flip]; field_simp; ring
    · simp [flip,eq]
  apply Submodule.eq_top_iff'.2
  intro w
  rw [← Finset.univ_sum_single w]
  apply W.sum_mem
  intro i _
  convert W.smul_mem (w i) (h _ (trH (j-i)) _ he) using 1
  ext t
  change (Pi.single i (w i) : V) t = w i * (Pi.single j 1 : V) (t+(j-i))
  by_cases ht : t=i
  · subst t; simp [add_comm i,sub_add_cancel]
  · have hd : t+(j-i) ≠ j := by
      intro e
      apply ht
      calc t = (t+(j-i)) - (j-i) := by simp
           _ = i := by rw [e]; abel
    simp [Pi.single_eq_of_ne ht,Pi.single_eq_of_ne hd]
private def f : I → I := ![0,1,5,21,4,17,15,7,2,9,10,14,3,13,26,24,16,11,18,19,23,12,22,8,6,25,20]
private def d : I → I := ![0,1,8,12,4,2,24,7,23,9,10,17,21,13,11,6,16,5,18,19,26,3,22,20,15,25,14]
set_option maxRecDepth 10000 in
private theorem fd : ∀ i, f (d i)=i := by decide
set_option maxRecDepth 10000 in
private theorem df : ∀ i, d (f i)=i := by decide
private def g := perm d f df fd
private def a (k i : I) := f (d i + k)
private def b (k i : I) := d (f i + k)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem affine : ∀ k i, a k i = a k 0 + (a k 1 - a k 0)*i := by decide
private theorem good : g ∈ level H 2 := by
  rintro h ⟨k,hk⟩ j ⟨l,hl⟩
  have cg : C g d := cp d f df fd
  have ch : C (g*h*g⁻¹) (a k) := by
    change C (g*h*g⁻¹) (fun i => f (d i + k))
    simpa [shift] using cm (cm cg hk) (ci cg df)
  have chi := ci (q := a (-k)) ch (by simp [a,df,fd])
  refine ⟨(a (-k) 1 - a (-k) 0)*l,?_⟩
  have eq : (fun i => a (-k) (a k i + l)) = shift ((a (-k) 1 - a (-k) 0)*l) := by
    funext i
    have e : a (-k) (a k i) = i := by simp [a,df,fd]
    rw [affine (-k)] at e
    simp only [shift]; rw [affine (-k) (a k i+l),mul_add,← add_assoc,e]
  exact eq ▸ cm (cm ch hl) chi
private theorem bad : g⁻¹ ∉ level H 2 := by
  intro h
  obtain ⟨k,hk⟩ := h _ (trH 1) _ (trH 1)
  have cg : C g d := cp d f df fd
  have ct : C (tr 1) (shift 1) := cp (shift 1) (shift (-1)) (by simp [shift]) (by simp [shift])
  have ch : C (g⁻¹ * tr 1 * (g⁻¹)⁻¹) (b 1) := by
    change C (g⁻¹ * tr 1 * (g⁻¹)⁻¹) (fun i => d (f i + 1))
    simpa [shift] using cm (cm (ci cg df) ct) (ci (ci cg df) fd)
  have chi := ci (q := b (-1)) ch (by simp [b,fd,df])
  have eq := unique (cm (cm ch ct) chi) hk
  have eq' (i : I) : b (-1) (b 1 i + 1) = i+k := congrFun eq i
  have en : b (-1) (b 1 1 + 1) ≠ 1 + b (-1) (b 1 0 + 1) := by decide
  apply en
  simp only [eq',zero_add]
end Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459505.main) := by
  intro h
  exact Counter.bad (h 27 (by decide) Counter.H Counter.finiteH Counter.irr 2 _ Counter.good)
