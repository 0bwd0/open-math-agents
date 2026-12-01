import OMAStatements.S_mo_251196
import Mathlib

open Filter Topology Set Function OMA.S_mo_251196

private theorem orient (f : ℝ ≃ₜ ℝ) : Monotone f ∨ Antitone f := by
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hc : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    change a * p.1 + b * q.1 < a * p.2 + b * q.2
    change p.1 < p.2 at hp
    change q.1 < q.2 at hq
    rcases lt_or_eq_of_le ha with ha|ha
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha) (mul_le_mul_of_nonneg_left hq.le hb)
    · subst a
      simp_all
  let g : ℝ × ℝ → ℝ := fun p => f p.2 - f p.1
  have hg : Continuous g := (f.continuous.comp continuous_snd).sub (f.continuous.comp continuous_fst)
  have hpre := hc.isPreconnected.image g hg.continuousOn
  have hz : 0 ∉ g '' D := by
    rintro ⟨p,hp,he⟩
    exact (ne_of_lt hp) (f.injective (sub_eq_zero.mp he).symm)
  by_cases h : ∀ p ∈ D, 0 < g p
  · left
    intro a b hab
    rcases hab.lt_or_eq with hh|rfl
    · exact (sub_pos.mp (h (a,b) hh)).le
    · rfl
  · push Not at h
    obtain ⟨p,hp,hle⟩ := h
    right
    intro a b hab
    rcases hab.lt_or_eq with hh|rfl
    · by_contra! hlt
      apply hz
      exact hpre.ordConnected.out ⟨p,hp,rfl⟩ ⟨(a,b),hh,rfl⟩ ⟨hle,(sub_pos.mpr hlt).le⟩
    · rfl

private theorem monoLimit (u : ℕ → ℝ) (hu : Monotone u ∨ Antitone u) :
    ∃ a : ℝ, ∀ (s : ℕ → ℕ), StrictMono s → ∀ b, Tendsto (u ∘ s) atTop (𝓝 b) → b = a := by
  classical
  by_cases h : ∃ (t : ℕ → ℕ) (a : ℝ), StrictMono t ∧ Tendsto (u ∘ t) atTop (𝓝 a)
  · obtain ⟨t,a,ht,ha⟩ := h
    refine ⟨a, fun s hs b hb => ?_⟩
    have aux (v : ℕ → ℝ) (hv : Monotone v) (i j : ℕ → ℕ) (hi : StrictMono i) (hj : StrictMono j) (c d : ℝ) (hc : Tendsto (v ∘ i) atTop (𝓝 c)) (hd : Tendsto (v ∘ j) atTop (𝓝 d)) : c ≤ d := by
      apply le_of_tendsto_of_tendsto' hc (hd.comp hi.tendsto_atTop)
      intro n
      exact hv (hj.id_le (i n))
    rcases hu with hm|hm
    · exact le_antisymm (aux u hm s t hs ht b a hb ha) (aux u hm t s ht hs a b ha hb)
    · have h₁ := aux (fun n => -u n) hm.neg s t hs ht (-b) (-a) hb.neg ha.neg
      have h₂ := aux (fun n => -u n) hm.neg t s ht hs (-a) (-b) ha.neg hb.neg
      linarith
  · exact ⟨0, fun s hs b hb => (h ⟨s,b,hs,hb⟩).elim⟩

private theorem half (f : ℝ ≃ₜ ℝ) (x : ℝ) (k : ℕ) :
    ∃ a : ℝ, ∀ (s : ℕ → ℕ), StrictMono s → ∀ b, Tendsto ((fun n : ℕ => (f : ℝ → ℝ)^[2*n+k] x) ∘ s) atTop (𝓝 b) → b = a := by
  apply monoLimit
  let u := fun n : ℕ => (f : ℝ → ℝ)^[2*n+k] x
  have step (n : ℕ) : u (n+1) = f (f (u n)) := by
    dsimp [u]
    rw [show 2*(n+1)+k = (2*n+k)+1+1 by omega, iterate_succ_apply', iterate_succ_apply']
  have hm : Monotone (f ∘ f) := by
    rcases orient f with h|h
    · exact h.comp h
    · exact h.comp h
  change Monotone u ∨ Antitone u
  rcases le_total (u 0) (u 1) with h|h
  · left; apply monotone_nat_of_le_succ
    intro n; induction n with
    | zero => exact h
    | succ n ih =>
      calc u (n+1) = f (f (u n)) := step n
           _ ≤ f (f (u (n+1))) := hm ih
           _ = _ := (step (n+1)).symm
  · right; apply antitone_nat_of_succ_le
    intro n; induction n with
    | zero => exact h
    | succ n ih =>
      calc u (n+1+1) = f (f (u (n+1))) := step (n+1)
           _ ≤ f (f (u n)) := hm ih
           _ = _ := (step n).symm

theorem OMA.solution : type_of% @OMA.S_mo_251196.main := by
  intro f x
  obtain ⟨a,ha⟩ := half f x 0
  obtain ⟨b,hb⟩ := half f x 1
  refine ⟨a,b,?_⟩
  rintro y ⟨s,hs,hy⟩
  have h : ∃ k : Fin 2, ∃ᶠ n in atTop, (s n)%2 = k.val := by
    by_contra! hn
    obtain ⟨n,h0,h1⟩ := ((hn (0 : Fin 2)).and (hn (1 : Fin 2))).exists
    change s n % 2 ≠ 0 at h0
    change s n % 2 ≠ 1 at h1
    omega
  obtain ⟨k,hk⟩ := h
  obtain ⟨t,ht,he⟩ := extraction_of_frequently_atTop hk
  let v := fun n => s (t n) / 2
  have hv : StrictMono v := by
    intro i j hij
    have hh := hs (ht hij)
    have := he i
    have := he j
    dsimp [v]; omega
  have htend : Tendsto ((fun n : ℕ => (f : ℝ → ℝ)^[2*n+k.val] x) ∘ v) atTop (𝓝 y) := by
    convert hy.comp ht.tendsto_atTop using 1
    funext n
    change (f : ℝ → ℝ)^[2*(s (t n)/2)+k.val] x = (f : ℝ → ℝ)^[s (t n)] x
    rw [← he n]; congr 2; omega
  fin_cases k
  · exact Or.inl (ha v hv y htend)
  · exact Or.inr (hb v hv y htend)
