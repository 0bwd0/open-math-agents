import OMAReductions.R_oeis_a237184_R1
import Mathlib

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((23 < n) ∧ (n ≤ 1023))) || decide (((e % 480 : ℕ)).Prime ∧ (n - (1 + n % 2) * ((e % 480 : ℕ))).Prime ∧ n = (1 + n % 2) * ((e % 480 : ℕ)) + (n - (1 + n % 2) * ((e % 480 : ℕ))) ∧ (Nat.totient (((e % 480 : ℕ)) + 1) - 1).Prime ∧ (Nat.totient ((n - (1 + n % 2) * ((e % 480 : ℕ))) - 1) + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 480 900 6852441520557627288722552364517176056594667119314067274344211100538480443450823196811418675567053163192340949137608282737453527665699112530452041996475196398559975415786514611580130651849017399552242276464060712860959577367424446487124741259244254225546401226820242542380184240901443911412487797872369410746517423913054139900260814301951921057635885296675300590606240347920679263892756476756905191152330758031488473269682776452537147812973311369900423612760580603707570442637172538193858585918194405480262967818665504738400940389965252121127385175141369361638702191900979443111874889496222484591487737960924373652527995321113692519739624675402503624950831187129423375594305330376560027002822198145559999525033448574239765616307825568287997340537727339247344301755231835101637865647007381640996863150555260562328713705567206895867790054325604247996629843102111499700756673334851879377547985358140828014050848396171018808731856720742312902234300837561405371224519401586529176116548174972318881143374571864774936076147577716109455600401264238112915300216272343851037195151806121207429423861660683968539038134490663918069934274078720798425260590712883345791827157872384875948082005723342063242055208789718812407561463854973957118739559420467158807717026769509297614706712420044866679752975433840891385262266381739273700824417822980508997307746934135308778282047850970178458299753818054750468251861161117520337462810518560198642217438285641100572527626777881449871066382797357602521516827549142378131831936118390334912445857849373138974357057780115897599586706321873479275262794009826855419889611349828486179328038508654455138764474836350731499195296426817232457441266204734052129063763439932456279776626448506888255561808038891589570451496893887510063762462878355408483562558695200191056203025225424787178443581600179090618777202264241014514337024151025612445359915126735572291909117365862877815616236950566762471643319476619654538382685516062201889717956483239700644792351289161797765580255069354604736751365396834670402935140124074114211275762471963465731221300724172665817893868944932372009765986750967623948381927913339597631052837251379518908647317904325471643994338237778566713360669000296000568289911422056724413975798757469206368208327090714355622562912503612276943605166097659423305170639329423074628821361089964612234382453741014845370077698961833484666215519306144273890240854925277164783097952244979280171 24 = true ∧ goW P 480 100 6303151095545790911587439848007238629027989176388180382803946437932345131136450047299503333452536796261652531602086510774673071371993764220154702182676027645686521461960582794368714120887237872685914963789482106353374662845204864517569110203216123392698213601946709957 924 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a237184_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 924
    · have := goWS _ _ _ _ _ hgo.1 (n - 24) (by omega)
      rwa [show 24 + (n - 24) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 924) (by omega)
      rwa [show 924 + (n - 924) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, he⟩
