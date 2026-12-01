import OMAStatements.S_mo_364689
import Mathlib
open OMA.S_mo_364689
namespace OMA.M364689
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
private def cen (x : G) := Finset.univ.filter (fun a : G => a*x=x*a)
private theorem memO {x y z : G} : z ∈ orb x y ↔ ∃ a, a*x=x*a ∧ a*y*a⁻¹=z := by simp [orb]
private def transport (x u v : G) := (cen x).filter (fun a => a*u*a⁻¹=v)
private theorem trans_card {x u v : G} (h : v ∈ orb x u) : (transport x u v).card = (transport x u u).card := by
  obtain ⟨b,hb,rfl⟩ := memO.mp h
  symm
  apply Finset.card_bij (fun a _ => b*a)
  · intro a ha
    simp [transport,cen] at ha ⊢
    refine ⟨by rw [mul_assoc,ha.1,← mul_assoc,hb,mul_assoc], ?_⟩
    calc
      _ = b*(a*u*a⁻¹)*b⁻¹ := by group
      _ = _ := by rw [ha.2]
  · intro a ha c hc he
    exact mul_left_cancel he
  · intro c hc
    simp [transport,cen] at hc
    refine ⟨b⁻¹*c, ?_, by simp⟩
    simp [transport,cen]
    constructor
    · have hh := (Commute.inv_left (show Commute b x from hb)).eq
      rw [mul_assoc,hc.1,← mul_assoc,hh,mul_assoc]
    · calc
        _ = b⁻¹*(c*u*c⁻¹)*b := by group
        _ = _ := by rw [hc.2]; group
private theorem wt (x y : G) : weight x y = (transport x (x*y) (y⁻¹*(x*y)*y)).card := by
  unfold weight transport cen
  apply Finset.card_bij (fun a _ => a⁻¹)
  · intro a h
    simp at h ⊢
    refine ⟨(Commute.inv_left (show Commute a x from h.1)).eq, ?_⟩
    calc
      _ = a⁻¹*((x*y)*(a*y⁻¹))*y := by group
      _ = _ := by rw [← h.2]; group
  · intro a ha b hb h; exact inv_injective h
  · intro b h
    simp at h
    refine ⟨b⁻¹, ?_, by simp⟩
    simp
    refine ⟨(Commute.inv_left (show Commute b x from h.1)).eq, ?_⟩
    calc
      _ = b⁻¹*(y⁻¹*(x*y)*y)*y⁻¹ := by group
      _ = _ := by rw [← h.2]; group
private theorem orbit_size (x y : G) : (orb x y).card * (transport x y y).card = (cen x).card := by
  have h := Finset.sum_fiberwise_of_maps_to (g := fun a : G => a*y*a⁻¹) (s := cen x) (t := orb x y) (fun a ha => Finset.mem_image_of_mem _ ha) (fun _ => (1:ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  calc
    _ = ∑ _a ∈ orb x y, (transport x y y).card := by simp
    _ = ∑ a ∈ orb x y, (transport x y a).card := Finset.sum_congr rfl fun a ha => (trans_card ha).symm
    _ = _ := h
private theorem size_weight (x y : G) : (orb x y).card * weight x y = if y⁻¹*(x*y)*y ∈ orb x (x*y) then (cen x).card else 0 := by
  rw [wt]; split_ifs with h
  · rw [trans_card h]
    have hh : transport x (x*y) (x*y) = transport x y y := by
      ext a
      simp only [transport, Finset.mem_filter,cen,Finset.mem_univ,true_and]
      apply and_congr_right
      intro ha
      have eq : a*(x*y)*a⁻¹ = x*(a*y*a⁻¹) := by rw [← mul_assoc a x y,ha]; group
      rw [eq,mul_right_inj]
    rw [hh,orbit_size]
  · have hh : transport x (x*y) (y⁻¹*(x*y)*y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      simp [transport,cen] at ha
      exact h (memO.mpr ⟨a,ha⟩)
    simp [hh]
private theorem weight_map (e : G ≃* G) (x y : G) : weight x y = weight (e x) (e y) := by
  unfold weight
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,← map_inv,← map_mul,e.injective.eq_iff] using ha
  · intro a ha b hb h; exact e.injective h
  · intro b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    refine ⟨a,?_,rfl⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,← map_inv,← map_mul,e.injective.eq_iff] using hb
end OMA.M364689
open OMA.M364689
theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  intro G _ _ _ V _ _ _ ρ x R hR
  let f := fun y : G => (weight x y : ℂ) * ρ.character (y*x*y⁻¹*x⁻¹)
  have invf {y z} (hz : z ∈ orb x y) : f z = f y := by
    obtain ⟨a,ha,rfl⟩ := memO.mp hz
    let e := MulAut.conj a
    have hx : e x = x := by simp [e,MulAut.conj_apply,ha,mul_assoc]
    change (weight x (e y) : ℂ) * _ = _
    have hw := weight_map e x y
    rw [hx] at hw
    have hc := ρ.char_conj (y*x*y⁻¹*x⁻¹) a
    change ρ.character (e (y*x*y⁻¹*x⁻¹)) = _ at hc
    simp only [map_mul,map_inv,hx] at hc
    change (weight x (e y) : ℂ) * ρ.character (e y*x*(e y)⁻¹*x⁻¹) = _
    rw [← hw,hc]
  let p := fun y => (hR y).exists.choose
  have hp (y) : p y ∈ R ∧ y ∈ orb x (p y) := (hR y).exists.choose_spec
  have hf {r} (hr : r ∈ R) : Finset.univ.filter (fun y => p y = r) = orb x r := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    exact ⟨fun h => h ▸ (hp y).2, fun h => (hR y).unique (hp y) ⟨hr,h⟩⟩
  change (∑ y, f y) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := R) (fun y _ => (hp y).1) f, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [hf hr, Finset.sum_congr rfl (fun y hy => invf hy), Finset.sum_const, nsmul_eq_mul]
  change _ * ((weight x r : ℂ) * _) = _
  rw [← mul_assoc, ← Nat.cast_mul,size_weight]
  split_ifs <;> simp [cen]
