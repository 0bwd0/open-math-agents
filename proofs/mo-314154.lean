import OMAStatements.S_mo_314154

namespace OMA.P_mo_314154

open OMA.S_mo_314154 Real

private lemma height_segment {u v p : Pt} (θ : ℝ) (o : Pt) (h : segment u v p)
    (hu : height θ o u = 0) (hv : height θ o v = 0) : height θ o p = 0 := by
  obtain ⟨t,-,hx,hy⟩ := h
  unfold height at *
  rw [hx,hy]
  linear_combination (1-t)*hu + t*hv

private lemma height_step {p q : Pt} (θ δ : ℝ) (o : Pt) {t : ℝ}
    (hx : q.1=p.1+t*cos δ) (hy : q.2=p.2+t*sin δ) :
    height θ o q = height θ o p + t*sin (δ-θ) := by
  simp only [height,hx,hy,sin_sub]
  ring

private lemma two_chords {g h z : Pt} {α β δ ε γ : ℝ} {u v : Pt}
    (hg : height α u g = 0) (hh : height β v h = 0)
    (hgh : heading γ g h) (hgz : heading δ g z) (hhz : heading ε h z) :
    height β v z * sin (ε-γ) * sin (δ-α) =
      height α u z * sin (δ-γ) * sin (ε-β) := by
  obtain ⟨r,hrx,hry⟩ := hgh
  obtain ⟨s,hsx,hsy⟩ := hgz
  obtain ⟨t,htx,hty⟩ := hhz
  have hgh' := height_step γ γ u hrx hry
  have hgz' := height_step γ δ u hsx hsy
  have hhz' := height_step γ ε u htx hty
  simp only [sub_self,sin_zero,mul_zero,add_zero] at hgh'
  rw [height_step α δ u hsx hsy,height_step β ε v htx hty,hg,hh,zero_add,zero_add]
  linear_combination (sin (δ-α)*sin (ε-β))*(hgz'-hhz'-hgh')

private lemma transfer {x y u v α β : ℝ} (hn : x ≠ 0 ∨ y ≠ 0)
    (h : x*v=y*u) (w : x*β=y*α) : u*β=v*α := by
  rcases hn with h₁ | h₂
  · apply mul_left_cancel₀ h₁
    linear_combination u*w - α*h
  · apply mul_left_cancel₀ h₂
    linear_combination v*w - β*h

private lemma angle_pos {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : a+b+c=π) : 0 < sin ((2*a+b)/3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

end OMA.P_mo_314154

open OMA.S_mo_314154 OMA.P_mo_314154 Real in
theorem OMA.solution : type_of% @OMA.S_mo_314154.main := by
  intro a b c ha hb hc habc D E F G H I A₁ B₁ C₁
  dsimp only
  intro hD hE hF hG hH hI hDE hEF hFG hGH hHI hGA hHA hDB hHB hEC hFC p hp hA hB hC
  let r₁ := (2*b+c)/3
  let r₂ := (a+2*b)/3
  let r₃ := (a+2*c)/3
  let r₄ := (b+2*c)/3
  let r₅ := (2*a+b)/3
  let r₆ := (2*a+c)/3
  have h₁ := angle_pos hb hc ha (by linarith)
  have h₂ : 0 < sin r₂ := sin_pos_of_pos_of_lt_pi (by dsimp [r₂]; linarith) (by dsimp [r₂]; linarith)
  have h₃ : 0 < sin r₃ := sin_pos_of_pos_of_lt_pi (by dsimp [r₃]; linarith) (by dsimp [r₃]; linarith)
  have h₄ : 0 < sin r₄ := sin_pos_of_pos_of_lt_pi (by dsimp [r₄]; linarith) (by dsimp [r₄]; linarith)
  have h₅ := angle_pos ha hb hc habc
  have h₆ := angle_pos ha hc hb (by linarith)
  change 0 < sin r₁ at h₁
  change 0 < sin r₅ at h₅
  change 0 < sin r₆ at h₆
  have hac : height (π+a) (0,0) (sin b*cos a,sin b*sin a) = 0 := by
    simp [height,cos_add,sin_add]; ring
  have hbc : height (π-b) (sin c,0) (sin b*cos a,sin b*sin a) = 0 := by
    have he : sin c = sin (a+b) := by rw [show c = π-(a+b) by linarith,sin_pi_sub]
    simp [height,he,sin_add]; ring
  have hg := height_segment 0 (0,0) hG (by simp [height]) (by simp [height])
  have hh := height_segment (π+a) (0,0) hH hac (by simp [height])
  have hE' := height_segment (π+a) (0,0) hE hac (by simp [height])
  have hF' := height_segment (π-b) (sin c,0) hF (by simp [height]) hbc
  have hA' := two_chords hg hh hGH hGA hHA
  have hC' := two_chords hE' hF' hEF hEC hFC
  change height (π+a) (0,0) A₁ * sin ((a-r₅)-(π-r₄)) * sin ((π-b-r₃)-0) =
    height 0 (0,0) A₁ * sin ((π-b-r₃)-(π-r₄))*sin ((a-r₅)-(π+a)) at hA'
  rw [show (a-r₅)-(π-r₄)=r₃-π by dsimp [r₅,r₄,r₃]; ring,
    show (π-b-r₃)-0=r₆ by dsimp [r₃,r₆]; linarith,
    show (π-b-r₃)-(π-r₄) = -r₂ by dsimp [r₂,r₃,r₄]; ring,
    show (a-r₅)-(π+a) = -(π+r₅) by ring] at hA'
  simp only [sin_sub_pi,sin_neg,show sin (π+r₅) = -sin r₅ by simp [sin_add],neg_neg] at hA'
  change height (π-b) (sin c,0) C₁ * sin ((π-b-r₃)-(a-r₂)) * sin ((π-r₁)-(π+a)) =
    height (π+a) (0,0) C₁ * sin ((π-r₁)-(a-r₂)) * sin ((π-b-r₃)-(π-b)) at hC'
  rw [show (π-b-r₃)-(a-r₂)=r₁ by dsimp [r₁,r₂,r₃]; linarith,
    show (π-r₁)-(π+a)=r₄-π by dsimp [r₁,r₄]; linarith,
    show (π-r₁)-(a-r₂)=π-r₆ by dsimp [r₁,r₂,r₆]; ring,
    show (π-b-r₃)-(π-b)= -r₃ by ring] at hC'
  simp only [sin_sub_pi,sin_pi_sub,sin_neg] at hC'
  let X := sin a / (sin r₁*sin r₄)
  let Y := sin b / (sin r₃*sin r₆)
  let Z := sin c / (sin r₂*sin r₅)
  have eA : areas a b c A₁ 1 * Z = areas a b c A₁ 2 * Y := by
    change (sin b * height (π+a) (0,0) A₁) * _ = (sin c * height 0 (0,0) A₁) * _
    dsimp only [Y,Z]
    field_simp [h₂.ne',h₃.ne',h₅.ne',h₆.ne']
    linear_combination -(sin b * sin c) * hA'
  have eC : areas a b c C₁ 0 * Y = areas a b c C₁ 1 * X := by
    change (sin a * height (π-b) (sin c,0) C₁) * _ = (sin b * height (π+a) (0,0) C₁) * _
    dsimp only [X,Y]
    field_simp [h₁.ne',h₃.ne',h₄.ne',h₆.ne']
    linear_combination -(sin a * sin b) * hC'
  have ea := transfer hA.1 hA.2 eA
  have ec := transfer hC.1 hC.2 eC
  have hsa := sin_pos_of_pos_of_lt_pi ha (show a < π by linarith)
  have hsb := sin_pos_of_pos_of_lt_pi hb (show b < π by linarith)
  have hsc := sin_pos_of_pos_of_lt_pi hc (show c < π by linarith)
  have hX : 0 < X := div_pos hsa (mul_pos h₁ h₄)
  have hY : 0 < Y := div_pos hsb (mul_pos h₃ h₆)
  have hZ : 0 < Z := div_pos hsc (mul_pos h₂ h₅)
  have eac : p 0*Z = p 2*X := by
    apply mul_left_cancel₀ hY.ne'
    linear_combination Z*ec + X*ea
  have wx : weight a b c = X := rfl
  have wy : weight b c a = Y := by simp only [weight,Y,r₃,r₆,add_comm (2*c) a,add_comm c (2*a)]
  have wz : weight c a b = Z := by
    dsimp only [weight,Z,r₂,r₅]
    rw [mul_comm (sin ((2*a+b)/3))]
  rw [wx,wy,wz]
  have hn : X+Y+Z ≠ 0 := by positivity
  intro i
  fin_cases i <;> change _ = _ / (X+Y+Z) <;> apply (eq_div_iff hn).2
  · change p 0*(X+Y+Z) = X
    linear_combination X*hp + ec + eac
  · change p 1*(X+Y+Z) = Y
    linear_combination Y*hp - ec + ea
  · change p 2*(X+Y+Z) = Z
    linear_combination Z*hp - eac - ea

