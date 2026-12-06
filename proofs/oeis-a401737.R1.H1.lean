import OMAReductions.R_oeis_a401737_R1

/-! Period-32 row propagation certificate for `oeis-a401737.R1.H1`. -/

namespace OMA.P_oeis_a401737_R1_H1

open OMA.S_oeis_a401737

private def rowData : ℕ → ℕ
  | 0 => 0
  | 1 => 27241260556073848075325003170957909592339028968822640513470093092006123743641492270327617621672438710227366315045558960464769793649669221478468366234583560
  | 2 => 30174934769804877868052311204753376779206309011618924876459180040376013992956729899439822596314085955944159610512003771591745002196556676099226497982923328
  | 3 => 57416195325878725943377314375711286371545337980441565389929273132382137736598222169767440217986524666171525925557562732056514795846225897577694864217506888
  | 4 => 8298557152931754661424835741889789585920293366987990130321478387897323702908004207319907547955076286089991146647907364366814177389945421950172720041984
  | 5 => 27249559113226779829986428006699799381924949262189628503600414570394021067344400274534937529220393786513456306192206867829136607827059166900418538954625544
  | 6 => 30183348407103227782639703411098775055858906165756795596807025237262356734091573453782529066524493413873662251767002728518945870807839548345209878028821056
  | 7 => 57423675535330906338565193464939338030879333930548942854068314834781089869674032928567566791045929472993348182600380953640728334049266141139853340398130248
  | 8 => 33990888072889052605518516630655470699148326182711525360996632926496220740684975522434197895764057448527077002758324518345838194634130364917122875600666624
  | 9 => 61232148629359216414770356160859326173032238805175010418847091586829211801485188088575186646476899148086401019559504783203118198037024289371736070313509384
  | 10 => 64637191090236311596984316879826096357117332253711099031073091336844378556928653501814650959325150581643364892447507268546737848681879009195270535628718656
  | 11 => 88055131416630417923946981697886995634903847113594949749929287085473635270995012044505185927761881084368395651967783054082176121479670187554582759012074568
  | 12 => 84750652962809348325994888691129072928433183070073992567728721689099347089376378568755465979667795100481142852188407748728907690341329826858169373504868352
  | 13 => 88475057043769149394824309538575119885413294033755806429169662096317838315397970649553722686703962072551613217803929063634986672406690605844707664082833928
  | 14 => 64645604727479787025335685590275902127094483978883314352968270531962385823379981938275506042437656087203827236536343275634975765173484614875326170193011264
  | 15 => 88062713919135157883583211772209433052305588595727520135823706691102254367069610883697377691817476197449033599726417944536657871396360124231588990891398216
  | 16 => 495515642907287503083576016196614067023938828880884321964131088252353295948880481938294579503882335683190343514929678432505416943987732900741120
  | 17 => 27241260556971790223717380361379010709785431379990298013017668552411023391395484850120226344366096744464601339933964614986088806683265682793349220539597320
  | 18 => 30174934770354615819663177804616771700892497702016580338393361038670091608459273025654376071704572311258170049844735488030830781924364580925862982155764288
  | 19 => 57416195326332430936267842647274479967727483938805812642629143162526824238081306086516208472602419961159956536205885790431191345847331230445672181835007048
  | 20 => 9116905592503161866353588117121358102765902802390774423773294030693549677246267603986174865786436727439769610459173750470977237270883496683589677387776
  | 21 => 27249559113283406946176271430946565043909178803786029511309298774324684276403833168770760578344832827719104148996754584777056195967307215366552775287181832
  | 22 => 30183348407597329125631218899896156436721474763439767563745103363700810004133478546949075821000213994821766733448582750456483488561736483717096942003364416
  | 23 => 57423675535784602585723344229344145661663428628118968450925270438021546257852156547932630860308305205762626907624459422963690761968050963628946125344019528
  | 24 => 33990888073286337678887896676160263735778221388363603687758814744973453802670925608330750777858198674164251949506876520937741610265976853676227565379911680
  | 25 => 61232148629469935083649344855723296774649393349366705373636503483748980260055598187646537497267461720659354943954239268107298753167646830204418543857992200
  | 26 => 64637191090690087884674904318592775686054777634908932150889794261783286711432066460703173584728117896525024344700574000533922640402939723907960227458449984
  | 27 => 88055131416741146798049707756616081630281700592830308939381966349268367762645073384130913306253689858565999993338106196544018446932464510816995382449701960
  | 28 => 84750652963359001449359147888781106103422518903078561346711113420901535105975023626377162481147392673788423598236214336344418216875714887809282240187764736
  | 29 => 88481603824657436619346618422675207899418546886861870375023814750627991829956518844563851537024964078594850044255460207653350818290463462858285982211969544
  | 30 => 64645617515051477419182481023896340349989608780207597968709164954649172988611933746500814664281816069284794294072862363690029641877789975576710154415841856
  | _ => 0

private def tbl (x y : ℕ) : ℕ :=
  (rowData y >>> (3 * x)) % 8

private def hasSquare (x y c : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 =>
    let k := d + 1
    (tbl (x - k) y == c && tbl x (y - k) == c && tbl (x - k) (y - k) == c) ||
    hasSquare x y c d

private lemma hasSquare_iff (x y c : ℕ) :
    ∀ m : ℕ, hasSquare x y c m = true ↔
      ∃ d, 1 ≤ d ∧ d ≤ m ∧ tbl (x - d) y = c ∧ tbl x (y - d) = c ∧ tbl (x - d) (y - d) = c
  | 0 => by
    simp [hasSquare]
  | m + 1 => by
    unfold hasSquare
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hasSquare_iff x y c m]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨d, hd1, hdm, h1, h2, h3⟩)
      · exact ⟨m + 1, by omega, le_rfl, h1, h2, h3⟩
      · exact ⟨d, hd1, by omega, h1, h2, h3⟩
    · rintro ⟨d, hd1, hdm, h1, h2, h3⟩
      by_cases hdeq : d = m + 1
      · subst hdeq; exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨d, hd1, by omega, h1, h2, h3⟩

private def checkBelow (x y m : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => hasSquare x y c m && checkBelow x y m c

private lemma checkBelow_iff (x y m : ℕ) :
    ∀ k : ℕ, checkBelow x y m k = true ↔ ∀ c < k, hasSquare x y c m = true
  | 0 => by simp [checkBelow]
  | k + 1 => by
    unfold checkBelow
    simp only [Bool.and_eq_true, checkBelow_iff x y m k]
    constructor
    · intro ⟨hk, hlt⟩ c hc
      by_cases hck : c = k
      · subst hck; exact hk
      · exact hlt c (by omega)
    · intro h
      exact ⟨h k (by omega), fun c hc => h c (by omega)⟩

private def checkCell (x y : ℕ) : Bool :=
  let c := tbl x y
  let m := min x y
  !(hasSquare x y c m) && checkBelow x y m c

private lemma checkCell_sound (x y : ℕ) (hc : checkCell x y = true) :
    IsLeast {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧
      tbl (x - d) y = c ∧ tbl x (y - d) = c ∧ tbl (x - d) (y - d) = c} (tbl x y) := by
  unfold checkCell at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases hc with ⟨hno, hbelow⟩
  have hbelow' := (checkBelow_iff x y (min x y) (tbl x y)).mp hbelow
  constructor
  · rintro ⟨d, hd1, hdx, hdy, h1, h2, h3⟩
    have hsq : hasSquare x y (tbl x y) (min x y) = true :=
      (hasSquare_iff x y (tbl x y) (min x y)).mpr ⟨d, hd1, le_min hdx hdy, h1, h2, h3⟩
    rw [hno] at hsq; cases hsq
  · intro c hc_mem
    by_contra hlt
    push_neg at hlt
    have hsq := hbelow' c hlt
    obtain ⟨d, hd1, hdm, h1, h2, h3⟩ := (hasSquare_iff x y c (min x y)).mp hsq
    exact hc_mem ⟨d, hd1, le_trans hdm (min_le_left _ _), le_trans hdm (min_le_right _ _), h1, h2, h3⟩

private def checkRowRange (y : ℕ) : ℕ → ℕ → Bool
  | 0, x => if x < 172 then checkCell x y else true
  | d + 1, x => checkRowRange y d x && checkRowRange y d (x + 2 ^ d)

private lemma checkRowRange_sound (y : ℕ) :
    ∀ d x : ℕ, checkRowRange y d x = true →
      ∀ z, x ≤ z → z < x + 2 ^ d → z < 172 → checkCell z y = true
  | 0, x, h, z, hxz, hzx, hz172 => by
    have : z = x := by omega
    subst this
    unfold checkRowRange at h
    simpa [hz172] using h
  | d + 1, x, h, z, hxz, hzx, hz172 => by
    unfold checkRowRange at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : z < x + 2 ^ d
    · exact checkRowRange_sound y d x h.1 z hxz hlt hz172
    · exact checkRowRange_sound y d (x + 2 ^ d) h.2 z (by omega) (by rw [pow_succ] at hzx; omega) hz172

private lemma row_ok_0 : checkRowRange 0 8 0 = true := rfl
private lemma row_ok_1 : checkRowRange 1 8 0 = true := rfl
private lemma row_ok_2 : checkRowRange 2 8 0 = true := rfl
private lemma row_ok_3 : checkRowRange 3 8 0 = true := rfl
private lemma row_ok_4 : checkRowRange 4 8 0 = true := rfl
private lemma row_ok_5 : checkRowRange 5 8 0 = true := rfl
private lemma row_ok_6 : checkRowRange 6 8 0 = true := rfl
private lemma row_ok_7 : checkRowRange 7 8 0 = true := rfl
private lemma row_ok_8 : checkRowRange 8 8 0 = true := rfl
private lemma row_ok_9 : checkRowRange 9 8 0 = true := rfl
private lemma row_ok_10 : checkRowRange 10 8 0 = true := rfl
private lemma row_ok_11 : checkRowRange 11 8 0 = true := rfl
private lemma row_ok_12 : checkRowRange 12 8 0 = true := rfl
private lemma row_ok_13 : checkRowRange 13 8 0 = true := rfl
private lemma row_ok_14 : checkRowRange 14 8 0 = true := rfl
private lemma row_ok_15 : checkRowRange 15 8 0 = true := rfl
private lemma row_ok_16 : checkRowRange 16 8 0 = true := rfl
private lemma row_ok_17 : checkRowRange 17 8 0 = true := rfl
private lemma row_ok_18 : checkRowRange 18 8 0 = true := rfl
private lemma row_ok_19 : checkRowRange 19 8 0 = true := rfl
private lemma row_ok_20 : checkRowRange 20 8 0 = true := rfl
private lemma row_ok_21 : checkRowRange 21 8 0 = true := rfl
private lemma row_ok_22 : checkRowRange 22 8 0 = true := rfl
private lemma row_ok_23 : checkRowRange 23 8 0 = true := rfl
private lemma row_ok_24 : checkRowRange 24 8 0 = true := rfl
private lemma row_ok_25 : checkRowRange 25 8 0 = true := rfl
private lemma row_ok_26 : checkRowRange 26 8 0 = true := rfl
private lemma row_ok_27 : checkRowRange 27 8 0 = true := rfl
private lemma row_ok_28 : checkRowRange 28 8 0 = true := rfl
private lemma row_ok_29 : checkRowRange 29 8 0 = true := rfl
private lemma row_ok_30 : checkRowRange 30 8 0 = true := rfl

private lemma all_cells_ok (x y : ℕ) (hx : x < 172) (hy : y ≤ 30) :
    checkCell x y = true := by
  interval_cases y
  · exact checkRowRange_sound 0 8 0 row_ok_0 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 1 8 0 row_ok_1 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 2 8 0 row_ok_2 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 3 8 0 row_ok_3 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 4 8 0 row_ok_4 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 5 8 0 row_ok_5 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 6 8 0 row_ok_6 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 7 8 0 row_ok_7 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 8 8 0 row_ok_8 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 9 8 0 row_ok_9 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 10 8 0 row_ok_10 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 11 8 0 row_ok_11 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 12 8 0 row_ok_12 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 13 8 0 row_ok_13 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 14 8 0 row_ok_14 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 15 8 0 row_ok_15 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 16 8 0 row_ok_16 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 17 8 0 row_ok_17 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 18 8 0 row_ok_18 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 19 8 0 row_ok_19 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 20 8 0 row_ok_20 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 21 8 0 row_ok_21 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 22 8 0 row_ok_22 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 23 8 0 row_ok_23 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 24 8 0 row_ok_24 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 25 8 0 row_ok_25 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 26 8 0 row_ok_26 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 27 8 0 row_ok_27 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 28 8 0 row_ok_28 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 29 8 0 row_ok_29 x (Nat.zero_le _) (by omega) hx
  · exact checkRowRange_sound 30 8 0 row_ok_30 x (Nat.zero_le _) (by omega) hx

private lemma T_eq_tbl {T : ℕ → ℕ → ℕ} (h : Good T) :
    ∀ x y : ℕ, x < 172 → y ≤ 30 → T x y = tbl x y := by
  intro x y hx hy
  induction s : x + y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    have hT := h x y
    have htbl := checkCell_sound x y (all_cells_ok x y hx hy)
    have hset :
        {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧
          T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c} =
        {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧
          tbl (x - d) y = c ∧ tbl x (y - d) = c ∧ tbl (x - d) (y - d) = c} := by
      ext c
      simp only [Set.mem_setOf_eq]
      apply not_congr
      constructor <;> rintro ⟨d, hd1, hdx, hdy, h1, h2, h3⟩ <;> refine ⟨d, hd1, hdx, hdy, ?_, ?_, ?_⟩
      · rwa [← ih ((x - d) + y) (by omega) (x - d) y (by omega) hy rfl]
      · rwa [← ih (x + (y - d)) (by omega) x (y - d) hx (by omega) rfl]
      · rwa [← ih ((x - d) + (y - d)) (by omega) (x - d) (y - d) (by omega) (by omega) rfl]
      · rwa [ih ((x - d) + y) (by omega) (x - d) y (by omega) hy rfl]
      · rwa [ih (x + (y - d)) (by omega) x (y - d) hx (by omega) rfl]
      · rwa [ih ((x - d) + (y - d)) (by omega) (x - d) (y - d) (by omega) (by omega) rfl]
    rw [hset] at hT
    exact hT.unique htbl

private def checkPeriodic : ℕ → ℕ → Bool
  | 0, x => if x < 172 then (List.range 31).all fun y => tbl x y == tbl (x - 32) y else true
  | d + 1, x => checkPeriodic d x && checkPeriodic d (x + 2 ^ d)

private lemma checkPeriodic_sound :
    ∀ d x : ℕ, checkPeriodic d x = true →
      ∀ z, x ≤ z → z < x + 2 ^ d → z < 172 → ∀ y ≤ 30, tbl z y = tbl (z - 32) y
  | 0, x, h, z, hxz, hzx, hz172, y, hy => by
    have : z = x := by omega
    subst this
    unfold checkPeriodic at h
    simp only [hz172, ↓reduceIte] at h
    have hy' := List.all_eq_true.mp h y (List.mem_range.mpr (by omega))
    exact beq_iff_eq.mp hy'
  | d + 1, x, h, z, hxz, hzx, hz172, y, hy => by
    unfold checkPeriodic at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : z < x + 2 ^ d
    · exact checkPeriodic_sound d x h.1 z hxz hlt hz172 y hy
    · exact checkPeriodic_sound d (x + 2 ^ d) h.2 z (by omega) (by rw [pow_succ] at hzx; omega) hz172 y hy

private lemma tbl_periodic_ok : checkPeriodic 5 142 = true := rfl

private lemma tbl_periodic (x y : ℕ) (hx1 : 142 ≤ x) (hx2 : x < 172) (hy : y ≤ 30) :
    tbl x y = tbl (x - 32) y :=
  checkPeriodic_sound 5 142 tbl_periodic_ok x hx1 (by omega) hx2 y hy

private lemma T_periodic {T : ℕ → ℕ → ℕ} (h : Good T) :
    ∀ x y : ℕ, 142 ≤ x → y ≤ 30 → T x y = T (x - 32) y := by
  intro x y hx hy
  induction s : x + y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    by_cases hlt : x < 172
    · rw [T_eq_tbl h x y hlt hy, T_eq_tbl h (x - 32) y (by omega) hy]
      exact tbl_periodic x y hx hlt hy
    · have hx172 : 172 ≤ x := by omega
      have h1 := h x y
      have h2 := h (x - 32) y
      have hset :
          {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧
            T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c} =
          {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ x - 32 ∧ d ≤ y ∧
            T (x - 32 - d) y = c ∧ T (x - 32) (y - d) = c ∧ T (x - 32 - d) (y - d) = c} := by
        ext c
        simp only [Set.mem_setOf_eq]
        apply not_congr
        constructor <;> rintro ⟨d, hd1, hdx, hdy, hc1, hc2, hc3⟩ <;>
          refine ⟨d, hd1, by omega, hdy, ?_, ?_, ?_⟩
        · have heq : x - d - 32 = x - 32 - d := by omega
          rw [← heq, ← ih ((x - d) + y) (by omega) (x - d) y (by omega) hy rfl]; exact hc1
        · rw [← ih (x + (y - d)) (by omega) x (y - d) (by omega) (by omega) rfl]; exact hc2
        · have heq : x - d - 32 = x - 32 - d := by omega
          rw [← heq, ← ih ((x - d) + (y - d)) (by omega) (x - d) (y - d) (by omega) (by omega) rfl]; exact hc3
        · have heq : x - d - 32 = x - 32 - d := by omega
          rw [ih ((x - d) + y) (by omega) (x - d) y (by omega) hy rfl, heq]; exact hc1
        · rw [ih (x + (y - d)) (by omega) x (y - d) (by omega) (by omega) rfl]; exact hc2
        · have heq : x - d - 32 = x - 32 - d := by omega
          rw [ih ((x - d) + (y - d)) (by omega) (x - d) (y - d) (by omega) (by omega) rfl, heq]; exact hc3
      rw [hset] at h1
      exact h1.unique h2

private lemma T_mod32 {T : ℕ → ℕ → ℕ} (h : Good T) (n y : ℕ) (hn : 110 ≤ n) (hy : y ≤ 30) :
    T n y = tbl (110 + (n - 110) % 32) y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 142
    · have hmod : (n - 110) % 32 = n - 110 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show 110 + (n - 110) = n by omega]
      exact T_eq_tbl h n y (by omega) hy
    · have hn142 : 142 ≤ n := by omega
      rw [T_periodic h n y hn142 hy, ih (n - 32) (by omega) (by omega)]
      have hmod : (n - 32 - 110) % 32 = (n - 110) % 32 := by
        rw [show n - 110 = (n - 32 - 110) + 32 by omega, Nat.add_mod_right]
      rw [hmod]

end OMA.P_oeis_a401737_R1_H1

theorem OMA.solution : OMA.R_oeis_a401737_R1.H1 := by
  intro T h n hn hmod
  rw [OMA.R_oeis_a401737_R1.matching_iff h n 7]
  intro c hc
  rcases hmod with h29 | h30
  · have hcol : 110 + (n - 110) % 32 = 125 := by omega
    interval_cases c
    · exact ⟨0, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 0 0 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 0 hn (by omega), hcol]; rfl⟩
    · exact ⟨1, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 1 1 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 1 hn (by omega), hcol]; rfl⟩
    · exact ⟨5, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 5 5 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 5 hn (by omega), hcol]; rfl⟩
    · exact ⟨11, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 11 11 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 11 hn (by omega), hcol]; rfl⟩
    · exact ⟨13, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 13 13 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 13 hn (by omega), hcol]; rfl⟩
    · exact ⟨25, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 25 25 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 25 hn (by omega), hcol]; rfl⟩
    · exact ⟨29, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 29 29 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 29 hn (by omega), hcol]; rfl⟩
  · have hcol : 110 + (n - 110) % 32 = 126 := by omega
    interval_cases c
    · exact ⟨0, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 0 0 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 0 hn (by omega), hcol]; rfl⟩
    · exact ⟨2, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 2 2 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 2 hn (by omega), hcol]; rfl⟩
    · exact ⟨5, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 5 5 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 5 hn (by omega), hcol]; rfl⟩
    · exact ⟨6, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 6 6 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 6 hn (by omega), hcol]; rfl⟩
    · exact ⟨14, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 14 14 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 14 hn (by omega), hcol]; rfl⟩
    · exact ⟨22, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 22 22 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 22 hn (by omega), hcol]; rfl⟩
    · exact ⟨30, by omega, OMA.P_oeis_a401737_R1_H1.T_eq_tbl h 30 30 (by omega) (by omega),
        by rw [OMA.P_oeis_a401737_R1_H1.T_mod32 h n 30 hn (by omega), hcol]; rfl⟩
