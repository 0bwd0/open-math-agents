import OMAStatements.S_mo_223525

namespace OMA.X_mo_223525

open OMA.S_mo_223525

private def holds : Formula → ℕ → Prop
  | .atom _, _ => False
  | .falsum, _ => False
  | .imp p q, n => holds p n → holds q n
  | .conj p q, n => holds p n ∧ holds q n
  | .box p, n => ∀ m < n, holds p m

private theorem holds_prop (p : Formula) (n : ℕ) :
    propositionalValue (fun q => holds q n) p ↔ holds p n := by
  induction p with
  | atom => rfl
  | falsum => rfl
  | imp p q hp hq => simp only [propositionalValue, holds, hp, hq]
  | conj p q hp hq => simp only [propositionalValue, holds, hp, hq]
  | box => rfl

private theorem sound {c : Bool} {p : Formula} (h : Derivable c p) :
    ∀ n : ℕ, holds p n := by
  induction h with
  | tautology p h =>
    intro n
    exact (holds_prop p n).1 (h (fun q => holds q n))
  | distribution p q =>
    intro n hImp hP m hm
    exact hImp m hm (hP m hm)
  | loeb p =>
    intro n h m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      exact h m hm (fun k hk => ih k hk (hk.trans hm))
  | modusPonens _ _ hImp hP => exact fun n => hImp n (hP n)
  | necessitation _ hP => exact fun _ m _ => hP m
  | coNecessitation _ _ hP => exact fun n => hP (n + 1) n (Nat.lt_succ_self n)

theorem result : type_of% @OMA.S_mo_223525.main := by
  intro Γ h
  have hfixed (n : ℕ) : holds Γ n ↔ ¬ holds Γ.box n := by
    have e := sound h n
    exact ⟨e.1, e.2⟩
  have h0 : ¬ holds Γ 0 := fun hΓ => (hfixed 0).1 hΓ (fun m hm => by omega)
  have h1 : holds Γ 1 := (hfixed 1).2 (fun hbox => h0 (hbox 0 (by omega)))
  exact ⟨fun hΓ => h0 (sound hΓ 0), fun hnΓ => sound hnΓ 1 h1⟩

end OMA.X_mo_223525

theorem OMA.solution : type_of% @OMA.S_mo_223525.main := OMA.X_mo_223525.result
