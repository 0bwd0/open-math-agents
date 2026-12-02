import OMAStatements.S_mo_89219

/-!
# Strictly decreasing increments of the minimax integrals

Write r+r^c=1 and U(z)=1-(1-z^c)^c. The two coordinates z^c and 1-z
intertwine the minimax iteration with U on [r,1]. Changing coordinates
and integrating by parts expresses each second difference as an integral
against the derivative of the (n+2)-fold iterate. The score in that integral
has no depth parameter.

Three interval bounds on the score certify the sign at every depth. The
derivative of U decreases on [r,1], so a length comparison checked after
three iterations persists. Binary and ternary branching admit direct
polynomial bounds. For branching factors 4 to 31, concavity reduces the
bounds to rational endpoint comparisons. Directed rounding keeps these
checks small, and Lean proves that the enclosures contain the true values.

For c ≥ 32, choose t such that U(U(t))=1-1/(2c). Bernoulli's inequality
bounds the remaining tail after three iterations by 2^(-c). With
L=c*r^(c-1), the derivative of U is at least L/2 up to U(t) and at most
L² on the whole interval. These estimates give a positive middle contribution
of at least 1/(12288*c²), which strictly exceeds the possible tail loss.

The initial depth has a separate proof using monotone Riemann sums for
small arities and an integrated Bernoulli bound for all arities at least
15. The same strict inequality therefore holds from depth zero, and each
increment is positive and at most 1/(2(n+1)). The integrals converge to
the unique root r in [0,1] of r+r^c=1. The distribution functions converge
to zero or one on opposite sides of 1-r, and equal 1-r there at every depth.

Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

namespace MinimaxBinary
open Set MeasureTheory intervalIntegral OMA.S_mo_89219
noncomputable def U (z : ℝ) := 2*z^2-z^4
noncomputable def B (n : ℕ) := U^[n]
noncomputable def speed (z : ℝ) := 4*z*(1-z^2)
noncomputable def J : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed (B n z)*J n z
noncomputable def r := (Real.sqrt 5-1)/2

theorem r_bounds : 3/5 ≤ r ∧ r ≤ 17/25 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  dsimp [r]
  constructor <;> nlinarith [Real.sqrt_nonneg 5]
theorem r_eq : r^2=1-r := by
  dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
theorem U_r : U r=r := by
  unfold U
  rw [show r^4=(r^2)^2 by ring,r_eq]
  nlinarith only [r_eq]
theorem U_one : U 1=1 := by norm_num [U]
theorem U_step (n : ℕ) (z : ℝ) : B (n+1) z=U (B n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (i n : ℕ) (z : ℝ) : B i (B n z)=B (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem B_r (n : ℕ) : B n r=r := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r]
theorem B_one (n : ℕ) : B n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (n : ℕ) : Continuous (B n) := (show Continuous U by unfold U; fun_prop).iterate _
theorem J_cont (n : ℕ) : Continuous (J n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous speed by unfold speed; fun_prop).comp (B_cont n)).mul ih
theorem B_deriv (n : ℕ) (z : ℝ) : HasDerivAt (B n) (J n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    have h (v : ℝ) : HasDerivAt U (speed v) v := by
      convert (((hasDerivAt_id v).pow 2).const_mul 2).sub ((hasDerivAt_id v).pow 4) using 1 <;> try rfl
      simp [speed]; ring
    rw [show B (n+1) = U ∘ B n from funext (U_step n)]
    exact (h (B n z)).comp z ih

theorem U_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : U a ≤ U b := by
  have aa := mul_self_le_mul_self ha (hab.trans hb)
  have bb := mul_self_le_mul_self (ha.trans hab) hb
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ a+b))
    (show 0 ≤ 2-a^2-b^2 by nlinarith only [aa,bb])
  unfold U; linarith only [h]
theorem B_mem (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : B n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r ▸ U_le _ _ (by linarith [r_bounds.1]) ih.1 ih.2,
      U_one ▸ U_le _ _ (by linarith [r_bounds.1,ih.1]) ih.2 le_rfl⟩
theorem B_order (n : ℕ) {x y : ℝ} (hx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    B n x ≤ B n y := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le _ _ (by linarith [(B_mem n ⟨hx,hxy.trans hy⟩).1,r_bounds.1]) ih (B_mem n ⟨hx.trans hxy,hy⟩).2
theorem J_nonneg (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : 0 ≤ J n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have mem := B_mem n hz
    have hp : 0 ≤ B n z := by linarith [r_bounds.1,mem.1]
    have h := mul_self_le_mul_self hp mem.2
    exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith [h] : 0≤1-(B n z)^2)) ih

theorem U_lt_one {z : ℝ} (ha : r ≤ z) (hb : z < 1) : U z < 1 := by
  have h : 0 < (1-z^2)^2 := by
    apply sq_pos_of_pos
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1+z by linarith [r_bounds.1])]
  unfold U; linarith only [h]
theorem B_lt_one (n : ℕ) {z : ℝ} (ha : r ≤ z) (hb : z < 1) : B n z < 1 := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [U_step]; exact U_lt_one (B_mem n ⟨ha,hb.le⟩).1 ih

/-- The middle interval remains more than ten times as long as the upper tail
after three applications of U and after every subsequent application. -/
theorem separation (n : ℕ) : 10*(1-B (3+n) (4/5)) < B (3+n) (39/50)-B (3+n) (17/25) := by
  induction n with
  | zero => norm_num [B,Function.iterate_succ_apply',U]
  | succ n ih =>
    let a := B (3+n) (17/25)
    let b := B (3+n) (39/50)
    let t := B (3+n) (4/5)
    have ha : 3/5 ≤ a := r_bounds.1.trans (B_mem _ ⟨r_bounds.2,by norm_num⟩).1
    have ab : a ≤ b := B_order _ r_bounds.2 (by norm_num) (by norm_num)
    have bt : b ≤ t := B_order _ (by linarith [r_bounds.2]) (by norm_num) (by norm_num)
    have ht : t < 1 := B_lt_one _ (by linarith [r_bounds.2]) (by norm_num)
    have ta : 0 < speed t := by
      dsimp [speed]; apply mul_pos (by linarith) ; nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)]
    have bb : 9/25 ≤ b*b := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) (ha.trans ab)]
    have aa : 9/25 ≤ a*a := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) ha]
    have cross : a*a ≤ a*b := mul_le_mul_of_nonneg_left ab (by linarith)
    have sl : (b-a)*speed b ≤ U b-U a := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0≤a^2+2*a*b+3*b^2-2 by nlinarith only [aa,bb,cross])]
    have cross2 : b*b ≤ b*t := mul_le_mul_of_nonneg_left bt (by linarith)
    have tt := mul_self_le_mul_self (by linarith : 0≤b) bt
    have dec : speed t ≤ speed b := by
      dsimp [speed]
      nlinarith only [mul_nonneg (sub_nonneg.mpr bt) (show 0≤b^2+b*t+t^2-1 by nlinarith only [bb,cross2,tt])]
    have tail : 1-U t ≤ (1-t)*speed t := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (1-t)) (show 0≤(1+t)*(3*t-1) by apply mul_nonneg <;> linarith)]
    have mult := mul_lt_mul_of_pos_right ih ta
    have more := mul_le_mul_of_nonneg_left dec (sub_nonneg.mpr ab)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change 10*(1-U t) < U b-U a
    change (10*(1-t))*speed t < (b-a)*speed t at mult
    linarith only [mult,more,sl,tail]

end MinimaxBinary

namespace MinimaxBinary
noncomputable def P (z : ℝ) := U (U z)^2-2*U z^2+z^2
noncomputable def Q (z : ℝ) := U (U z)-2*U z+z
noncomputable def score (w z : ℝ) := 2*w*P z-Q z
noncomputable def mixPoly : List ℕ → ℝ → ℝ
  | [] , _ => 0
  | [n], _ => n
  | n::m::l, t => (n:ℝ)*(1-t)+t*mixPoly (m::l) t

private theorem mix_nonneg (s : List ℕ) (t : ℝ) (hl : 0≤t) (hr : t≤1) : 0 ≤ mixPoly s t := by
  induction s with
  | nil => exact le_rfl
  | cons a l ih =>
    cases l with
    | nil => exact Nat.cast_nonneg _
    | cons b tail =>
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hr)) (mul_nonneg hl ih)

private theorem left_factor {z : ℝ} (hz : r ≤ z) (h1 : z ≤ 1) : 0 ≤ U z-z := by
  have hz0 : 0≤z := by linarith [r_bounds.1]
  have e := mul_self_le_mul_self (by linarith [r_bounds.1] : 0≤r) hz
  have h : 0≤z^2+z-1 := by nlinarith only [r_eq,hz,e]
  dsimp [U]
  nlinarith only [mul_nonneg (mul_nonneg hz0 (sub_nonneg.mpr h1)) h]

private theorem piece0 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (3/5) z := by
  let t := (z-(3/5))/((4/5)-(3/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [34513600693032081509,184450773007003702743,131866267966613018821,11332876240218675338,6929481641756436988,31936348962104823128,36529954781596425043,33664548538021118073,32658015333748342443,32816450562813106768,32940401572762289278,32947368983285725738,32939117504043601733,32937243443365015763,32937406941831488363,32937529666173259283,32937542542412457053,32937539896742490293,32937539061395235953,32937539010849183503,32937539023627387823,32937539026454428943,32937539026624309433,32937539026607557193,32937539026603490093,32937539026603123931,32937539026603105619,32937539026603105115,32937539026603105109]
  have val := mix_nonneg co t ht ht'

  have ident : (186264514923095703125:ℝ)*score (3/5) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  have pos := mul_nonneg (left_factor hzr (by linarith)) val
  linarith only [ident,pos]

private theorem lowFirst (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) : 0 ≤ score (3/5) z := by

  exact piece0 z (by linarith) hb hzr

private theorem piece1 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (1) z := by
  let t := (z-(3/5))/((4/5)-(3/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [24848913345431266753,73275975340713473831,44200996487731683357,2692290533848933446,2219245345429228996,10828732938540149376,12347902916293860431,11378368901508341441,11041176314862728731,11094121826601764756,11135483995933783926,11137810128217637746,11135059736862190161,11134435049969328171,11134489549458152371,11134530457572076011,11134534749651808601,11134533867761819681,11134533589312734901,11134533572464050751,11134533576723452191,11134533577665799231,11134533577722426061,11134533577716841981,11134533577715486281,11134533577715364227,11134533577715358123,11134533577715357955,11134533577715357953]
  have val := mix_nonneg co t ht ht'

  have ident : (37252902984619140625:ℝ)*score (1) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  have pos := mul_nonneg (left_factor hzr (by linarith)) val
  linarith only [ident,pos]

private theorem lowSecond (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) : 0 ≤ score (1) z := by

  exact piece1 z (by linarith) hb hzr

theorem low_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : r≤z) (hb : z≤4/5) :
    0 ≤ score w z := by
  have h0 := lowFirst z (r_bounds.1.trans ha) hb ha
  have h1 := lowSecond z (r_bounds.1.trans ha) hb ha
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece2 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (3/5) z := by
  let t := (z-(17/25))/((39/50)-(17/25))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [17822570191207779407922920584451987827182746434797568,156558804210098369663458739427144161021347661912997888,130675919865662210623642675370845902475987355422425088,40821235314150141334460790920490596238342892277465088,37154940292079061527143432149252748138854152130265088,48669809246362097697904610319270034431639327067865088,49946897534791551581718605559390922153905394011865088,49365383231318187823751004515622500112717615451865088,49271052162890569046920357128069673575307055451865088,49288655245541280044487760026396257005655855451865088,49293054271435664679701045414399016279332655451865088,49292789737019703547588440711904392686884655451865088,49292643905411612117876469757400419380004655451865088,49292638634744975830383039090741912116004655451865088,49292641461858003499434730321544610036004655451865088,49292641825424621787483359048935927316004655451865088,49292641810430875020998233006537570641004655451865088,49292641803530330989385985514943842641004655451865088,49292641803083490812247843568648042641004655451865088,49292641803121267331670510076724542641004655451865088,49292641803129127996503322347606855141004655451865088,49292641803129501027558717071305605141004655451865088,49292641803129475111161622700547011391004655451865088,49292641803129470532540257360341933266004655451865088,49292641803129470292857311533977797523817155451865088,49292641803129470294410439943831313148817155451865088,49292641803129470295455944812505019203504655451865088,49292641803129470295532679109708083168348405451865088,49292641803129470295535879906240714088758561701865088,49292641803129470295535966043058646217664811701865088,49292641803129470295535967533293974891981217951865088,49292641803129470295535967548493159309705827326865088,49292641803129470295535967548563008502801988215536963]
  have val := mix_nonneg co t ht ht'

  have ident : (5820766091346740722656250000000000000000000000000000000:ℝ)*(score (3/5) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem middleFirst (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) : 1/100 ≤ score (3/5) z := by

  exact piece2 z (by linarith) hb

private theorem piece3 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (1) z := by
  let t := (z-(17/25))/((39/50)-(17/25))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [24178238670427228004315973528150662609060915478265856,80659518796653220834244579809048053673782553970999296,58457250306675286262639225123615300825329118474141696,24673441959139549770411930306830198746114297425821696,24828685201519077503910310716417582712951384043421696,29058860210248934144164036773090011477213109022621696,29472207279520905490852035186463640717968464670621696,29267336834873622128821168171874166704239205150621696,29235105959305401994552098209356557858435685150621696,29241064386942471676032899175465419001885285150621696,29242547806894444085361806804799672093110885150621696,29242460286174855214338594820634797562294885150621696,29242411616256266868810418304550139793334885150621696,29242409851612426456735785165663970705334885150621696,29242410793614880292891850211348203345334885150621696,29242410914795309064231546115270309105334885150621696,29242410909797315865188619477927888130334885150621696,29242410907497134521317870314063312130334885150621696,29242410907348187795605156331964712130334885150621696,29242410907360779968746045167990212130334885150621696,29242410907363400190356982591617649630334885150621696,29242410907363524534042114166183899630334885150621696,29242410907363515895243082709264368380334885150621696,29242410907363514369035960929196009005334885150621696,29242410907363514289141645653741297091272385150621696,29242410907363514289659355123692468966272385150621696,29242410907363514290007856746583704317834885150621696,29242410907363514290033434845651392306116135150621696,29242410907363514290034501777828935946252853900621696,29242410907363514290034530490101579989221603900621696,29242410907363514290034530986846689547327072650621696,29242410907363514290034530991913084353235275775621696,29242410907363514290034530991936367417600662738512321]
  have val := mix_nonneg co t ht ht'

  have ident : (1164153218269348144531250000000000000000000000000000000:ℝ)*(score (1) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem middleSecond (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) : 1/100 ≤ score (1) z := by

  exact piece3 z (by linarith) hb

theorem middle_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 17/25≤z) (hb : z≤39/50) :
    1/100 ≤ score w z := by
  have h0 := middleFirst z ha hb
  have h1 := middleSecond z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece4 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(4/5))/((9/10)-(4/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [28112244364459648229134521335808,18988655303123396501585096867840,11359767489275965739050469425152,13640477458309954557674145185792,15865328240167161522099293519872,15890301508504066555089180950528,15734189192402508530801151311872,15729260272874256027362835562496,15736595970925035921059029712896,15736780127661783588532645789696,15736442187315278148635539275776,15736416484630368427517774135296,15736427314075481048886663970816,15736429228434845858202875068416,15736429139838869612629108719616,15736429085487538585453168951296,15736429081038291655523691298816,15736429081447053339715950247936,15736429081557068509597338075136,15736429081564154895287808065536,15736429081563749574186423648256,15736429081563641231418327924736,15736429081563633095628760662016,15736429081563632992357562761216,15736429081563633028787094639616,15736429081563633032905190167552,15736429081563633033158985450496,15736429081563633033169556300800,15736429081563633033169867905280,15736429081563633033169874371840,15736429081563633033169874462272,15736429081563633033169874463040,15736429081563633033169874463043]
  have val := mix_nonneg co t ht ht'

  have ident : (250000000000000000000000000000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece5 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(9/10))/((1)-(9/10))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [15736429081563633033169874463043,6307121019743441686476177052707,16870266494484255386018887087795,25389699129247947838475969148115,25689032286177882509778237929595,25021475805991019207208413976027,24981612658785014415931135064843,25004133250565902895261770959275,25000844601056038388162084538175,24999502491150110002346127663775,24999869840111322107610544482095,25000006521486554639704556431055,25000006188510734899794946905575,25000000714271991423353929336775,24999999942599439255581995219575,24999999976352849857933986558615,24999999997787481114116953612585,25000000000071069135238030868425,25000000000038963669656318623225,25000000000004218486582291406425,25000000000000150455855513122545,24999999999999983047151784927505,24999999999999996837951121192225,24999999999999999723689983021825,24999999999999999983678892584725,24999999999999999999293900132917,24999999999999999999977135176933,24999999999999999999999448299205,24999999999999999999999990331885,24999999999999999999999999883405,24999999999999999999999999999133,24999999999999999999999999999997,25000000000000000000000000000000]
  have val := mix_nonneg co t ht ht'

  have ident : (250000000000000000000000000000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem tailFirst (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 1) : -1/10 ≤ score (3/5) z := by

  by_cases hpiece4 : z ≤ 9/10
  · exact piece4 z (by linarith) hpiece4

  exact piece5 z (by linarith) hb

private theorem piece6 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 17/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(4/5))/((17/20)-(4/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [25993546088341297390869107840636531245056,17087753810565379684569807788379071315968,13909475475717907646662860543888315121664,14481696001365779139898425674024011956224,14712133973310972885539305830999480336384,14712837858294685467909968410305615626240,14709012450409603248116990384356104077312,14708942829026651086962373473687115399168,14708984860257807102400306169566847827968,14708985487498734362830623008103772192768,14708985017807052767369735610290518622208,14708984999720202288392421755823889317888,14708985003494757789798043257499946057728,14708985003828971845181892183394592227328,14708985003821224198813852286926012284928,14708985003818849497003000952000241205248,14708985003818752301502280999251096895488,14708985003818756766269903536564845150208,14708985003818757367099417982117565431808,14708985003818757386449975174227619217408,14708985003818757385896576763804094824448,14708985003818757385822614767450747568128,14708985003818757385819837751278455226368,14708985003818757385819820126327346823168,14708985003818757385819823234980733779968,14708985003818757385819823410686142971904,14708985003818757385819823416100442341376,14708985003818757385819823416213198077952,14708985003818757385819823416214859968512,14708985003818757385819823416214877212672,14708985003818757385819823416214877333248,14708985003818757385819823416214877333760,14708985003818757385819823416214877333761]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece7 (z : ℝ) (ha : 17/20 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (1) z := by
  let t := (z-(17/20))/((9/10)-(17/20))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [14708985003818757385819823416214877333761,2065466197639004878496443321347107043617,1935850552392527370896520250015034888721,3360264921439748290961401841673977513841,3537323162454710338131988366002977620201,3515922010506692169982233351391464122249,3512735849610752068183598851808646686297,3512966247171085682523873146208808876089,3512992061990960895639349385868426210389,3512988038534890963950771535651651084789,3512987699043551234054081411971238002149,3512987745909620200722297150536920314309,3512987752106201022959125131140238491149,3512987752044414589440095120808717371949,3512987751994451598901404087650205172349,3512987751991681186194002089078545069789,3512987751991766174233711836491592377379,3512987751991783615715869401911283614339,3512987751991784360295765495699233046739,3512987751991784348780732712156928349939,3512987751991784346045147639698347557179,3512987751991784345914538335750999093019,3512987751991784345912708756756440768779,3512987751991784345912834678922375262379,3512987751991784345912844305816807892679,3512987751991784345912844667742746892967,3512987751991784345912844676896048228215,3512987751991784345912844677062843879447,3512987751991784345912844677065060638607,3512987751991784345912844677065081743087,3512987751991784345912844677065081880031,3512987751991784345912844677065081880575,3512987751991784345912844677065081880576]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece8 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 73/80) :
    -1/10 ≤ score (1) z := by
  let t := (z-(9/10))/((73/80)-(9/10))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [64803185995068687964075927122585860151543548811583019810816,27699329025587980991890475853899641603558418780054578266112,33405802780936522571113069929456993110689442569810415190016,33943079331311135328463615910762244423592739941829979406336,33945354276494515840209766377789723852994599087731581648896,33944727370499638275908646375230438659968749446269537091584,33944721818832374621313179831632155317263465307520003735552,33944722124415393803093107457046242490578024445879301177344,33944722120159767262113780560494366650762932095179653382144,33944722119904038371492049299315762010001448255000143724544,33944722119913011390563963099637190960388950759128856264704,33944722119913429411502502124528763036769453518526835851264,33944722119913429259386799834849014982222259859927391535104,33944722119913428996265461894027469804453773267044510203904,33944722119913428991631187308052031449730518167328395362304,33944722119913428991656521535089993510333434296981933522944,33944722119913428991658532638262955454568953950011742224384,33944722119913428991658559420466499695745721430434165817344,33944722119913428991658559373399389399406023487655975583744,33944722119913428991658559367032267266222892045740166610944,33944722119913428991658559366939082951926167561966278672384,33944722119913428991658559366938603608654448661319672397824,33944722119913428991658559366938608544573793240942938947584,33944722119913428991658559366938608673679564452967883997184,33944722119913428991658559366938608675133527817414963625984,33944722119913428991658559366938608675144443498851532275712,33944722119913428991658559366938608675144503200840658452480,33944722119913428991658559366938608675144503444559455322112,33944722119913428991658559366938608675144503445299510607872,33944722119913428991658559366938608675144503445301140733952,33944722119913428991658559366938608675144503445301143202816,33944722119913428991658559366938608675144503445301143205120,33944722119913428991658559366938608675144503445301143205121]
  have val := mix_nonneg co t ht ht'

  have ident : (3961408125713216879677197516800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece9 (z : ℝ) (ha : 73/80 ≤ z) (hb : z ≤ 37/40) :
    -1/10 ≤ score (1) z := by
  let t := (z-(73/80))/((37/40)-(73/80))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [33944722119913428991658559366938608675144503445301143205121,9871576355838080787515481392151309268994298511233217917985,17197183387759378882839549510400908319868506277146547196689,17737190062328448558610850546135935025578565745804079693169,17736257569840472590512502877587021532488934050100444509929,17735603503002347576976493393897385989118639808331075006601,17735599951854302069282591896144713285552939091281264441689,17735600215400190349062419869386526360290233396779811107897,17735600209315335443978598387457870142473673512902875098197,17735600209172097171119808576119145459880012880385740567797,17735600209185578581969582066904907125938433185475232470757,17735600209185972610874565133686514792476245454642960505797,17735600209185968631814285185820344398273939428100373786637,17735600209185968307662572959280935399096078397286639489837,17735600209185968303667634329911479737863959130331087226237,17735600209185968303728724031837798527291246271135623282397,17735600209185968303731176600630658075551019511060518961187,17735600209185968303731201337892874986379262339776523492227,17735600209185968303731201151548549461141419123941184412627,17735600209185968303731201143225887274601775576106798301427,17735600209185968303731201143124021639017169036797902347067,17735600209185968303731201143123686634636590676660911936027,17735600209185968303731201143123694967301130547460544139787,17735600209185968303731201143123695134736302885819408854187,17735600209185968303731201143123695136483289657817173196487,17735600209185968303731201143123695136495845599760492049319,17735600209185968303731201143123695136495912167922564018807,17735600209185968303731201143123695136495912433034836362775,17735600209185968303731201143123695136495912433823249653135,17735600209185968303731201143123695136495912433824954921455,17735600209185968303731201143123695136495912433824957462239,17735600209185968303731201143123695136495912433824957464575,17735600209185968303731201143123695136495912433824957464576]
  have val := mix_nonneg co t ht ht'

  have ident : (3961408125713216879677197516800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece10 (z : ℝ) (ha : 37/40 ≤ z) (hb : z ≤ 19/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(37/40))/((19/20)-(37/40))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [4129391212292473833945393828471120245870182391681,493074120967169222557276336977285626562156817697,8812991744533543491654120398376791036871682682001,9799586239485470124016370627975937706492906071921,9783763773685203067610425989738931068251409247081,9778770435645232941418382334796805085683560721289,9778742336139827123390980461547594962592017536217,9778748637976469977161535652930315578867588094009,9778748238344046285741498053679059518214883460309,9778748239790364937526054695676030163069190366709,9778748243952344628921840961982026703402242247269,9778748244104759232271726421127491501543789081029,9778748244096629956680838736229395910101924745869,9778748244095919972947668273506011622772092378669,9778748244095909413352632577322931197872214371069,9778748244095910203064841648089417767567021209309,9778748244095910246339182730215832907582539323299,9778748244095910246944712339916453691629777264259,9778748244095910246922482841325682891343198232659,9778748244095910246921211364964068497827272111859,9778748244095910246921185324898581360916624883899,9778748244095910246921185273323644868222349114139,9778748244095910246921185285721825937982194805899,9778748244095910246921185286138442042848509923499,9778748244095910246921185286146579979463497417799,9778748244095910246921185286146692341903125153447,9778748244095910246921185286146693498629917769975,9778748244095910246921185286146693507626498166807,9778748244095910246921185286146693507678934532367,9778748244095910246921185286146693507679157355247,9778748244095910246921185286146693507679158008671,9778748244095910246921185286146693507679158009855,9778748244095910246921185286146693507679158009856]
  have val := mix_nonneg co t ht ht'

  have ident : (922337203685477580800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece11 (z : ℝ) (ha : 19/20 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (1) z := by
  let t := (z-(19/20))/((1)-(19/20))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [2276792247801998221995584966183335871361,9669126749169661040648409196018440531169,20038968537737242230661248077589460074065,21665072822172003135747683341300616865905,21512272751823990283949827274386814684265,21474642239863869093096165745536035673929,21474729870733203875226285117435170160281,21474840106297192402609462053502526522425,21474829428610339075136424897460334656725,21474835286097126795897676802357647455925,21474836499912664477464731846723518262565,21474836498441401586544898841102833919685,21474836481390999975582372783409476976525,21474836479961536641045857681626766770925,21474836479987503099112485371814668590525,21474836479999259858648950733919039952605,21474836480000004624737443296290656908195,21474836480000003353781578390747145601475,21474836480000000222806605040549891869075,21474836480000000005526392872093410431475,21474836479999999999806516356934559222715,21474836479999999999974758693732386783835,21474836479999999999998687302193864048075,21474836479999999999999954501326270383275,21474836479999999999999998838628215573575,21474836479999999999999999977474338595559,21474836479999999999999999999666334118711,21474836479999999999999999999996270214935,21474836479999999999999999999999969454095,21474836479999999999999999999999999826735,21474836479999999999999999999999999999391,21474836479999999999999999999999999999999,21474836480000000000000000000000000000000]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem tailSecond (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 1) : -1/10 ≤ score (1) z := by

  by_cases hpiece6 : z ≤ 17/20
  · exact piece6 z (by linarith) hpiece6

  by_cases hpiece7 : z ≤ 9/10
  · exact piece7 z (by linarith) hpiece7

  by_cases hpiece8 : z ≤ 73/80
  · exact piece8 z (by linarith) hpiece8

  by_cases hpiece9 : z ≤ 37/40
  · exact piece9 z (by linarith) hpiece9

  by_cases hpiece10 : z ≤ 19/20
  · exact piece10 z (by linarith) hpiece10

  exact piece11 z (by linarith) hb

theorem tail_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 4/5≤z) (hb : z≤1) :
    -1/10 ≤ score w z := by
  have h0 := tailFirst z ha hb
  have h1 := tailSecond z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

private theorem two_coords (n : ℕ) (z : ℝ) :
    distribution 2 n (z^2)=(B n z)^2 ∧ distribution 2 n (1-z)=1-B n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution 2 (n+1) x = (1-(1-distribution 2 n x)^2)^2 :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    dsimp [U]
    constructor <;> ring

noncomputable def density (n : ℕ) (z : ℝ) := 2*z*(B n z)^2+1-B n z
theorem density_cont (n : ℕ) : Continuous (density n) :=
  ((((continuous_id.const_mul 2).mul ((B_cont n).pow 2)).add continuous_const).sub (B_cont n))

theorem folded (n : ℕ) : integralValue 2 n = ∫ z in r..1, density n z := by
  let f := distribution 2 n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^2)^2) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^2) (f':=fun z => 2*z)
    (fun z _ => by convert (hasDerivAt_id z).pow 2 using 1 <;> first | rfl | norm_num) (continuous_const.mul continuous_id).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, 2*z*(B n z)^2) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords n _).1,mul_comm (B n _ ^ 2),r_eq,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr
    intro z _
    dsimp [density]; ring
  · exact (((continuous_id.const_mul 2).mul ((B_cont n).pow _))).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont n)).intervalIntegrable _ _

noncomputable def kernel (m j : ℕ) (z : ℝ) :=
    (2*B m z*(B j z)^2-B j z)*J m z
theorem kernel_cont (m j : ℕ) : Continuous (kernel m j) :=
  (((((B_cont m).const_mul 2).mul ((B_cont j).pow 2)).sub (B_cont j)).mul (J_cont m))

/-- Integration by parts after the two-coordinate change of variables. -/
theorem primitive (n j : ℕ) :
    integralValue 2 n + (∫ z in r..1, kernel (n+j) j z) = 1-(r^4+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B j z ^ 2 * B m z ^ 2 + B j z*(1-B m z)
  let D := fun z : ℝ => density n (B j z) * J j z + kernel m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((B_deriv j z).pow 2).mul ((B_deriv m z).pow 2)).add
      ((B_deriv j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv m z)))
    convert h using 1 <;> try rfl
    change density n (B j z)*J j z + kernel m j z = _
    simp only [density,kernel,B_add,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.sub_apply,Pi.one_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont n).comp (B_cont j)).mul (J_cont j)).add (kernel_cont _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density n (B j z)*J j z + kernel m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density n (B j z)*J j z) (g:=kernel m j)
      ((((density_cont n).comp (B_cont j)).mul (J_cont j)).intervalIntegrable _ _) ((kernel_cont m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density n)
    (fun z _ => B_deriv j z) (J_cont j).continuousOn (density_cont n)
  simp only [B_r,B_one,Function.comp_apply] at sub
  rw [sub,←folded] at h
  dsimp [Z] at h
  simp only [B_one,B_r,one_pow,mul_one,sub_self,mul_zero,add_zero] at h
  linarith only [h,show r^2*r^2=r^4 by ring]

theorem gap_identity (n : ℕ) :
    2*integralValue 2 (n+1)-integralValue 2 n-integralValue 2 (n+2) =
      ∫ z in r..1, (2*B (n+2) z*(U (U z)^2-2*U z^2+z^2) -
        (U (U z)-2*U z+z))*J (n+2) z := by
  let m := n+2
  have a := primitive n 2
  have b := primitive (n+1) 1
  have c := primitive (n+2) 0
  have cf (j : ℕ) := (kernel_cont m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z) =
      (∫ z in r..1, kernel m 2 z) + (∫ z in r..1, kernel m 0 z) - 2*(∫ z in r..1, kernel m 1 z) := by
    have p (z : ℝ) : (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z = kernel m 2 z + kernel m 0 z - 2*kernel m 1 z := by
      dsimp only [kernel]
      change _ = (2*B m z*(U (U z))^2-U (U z))*J m z+
        (2*B m z*z^2-z)*J m z-2*((2*B m z*(U z)^2-U z)*J m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) - (U (U z)-2*U z+z))*J m z
  rw [eq]
  change integralValue 2 n + _ = _ at a
  change integralValue 2 (n+1) + (∫ z in r..1, kernel m 1 z) = _ at b
  change integralValue 2 (n+2) + (∫ z in r..1, kernel m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

theorem binary_gap (n : ℕ) (hn : 1 ≤ n) :
    integralValue 2 (n+2)-integralValue 2 (n+1) < integralValue 2 (n+1)-integralValue 2 n := by
  let m := n+2
  let F := fun z => score (B m z) z * J m z
  have contP : Continuous P := by
    have uc : Continuous U := by unfold U; fun_prop
    exact ((((uc.comp uc).pow 2).sub ((uc.pow 2).const_mul 2)).add (continuous_id.pow 2))
  have contQ : Continuous Q := by
    have uc : Continuous U := by unfold U; fun_prop
    exact (((uc.comp uc).sub (uc.const_mul 2)).add continuous_id)
  have cont : Continuous F :=
    (((((B_cont m).const_mul 2).mul contP).sub contQ).mul (J_cont m))
  have bound (a b v : ℝ) (ha : r≤a) (hab : a≤b) (hb : b≤1)
      (score_bound : ∀ z ∈ Icc a b, v ≤ score (B m z) z) :
      v*(B m b-B m a) ≤ ∫ z in a..b, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J m z) (g:=F) hab
      (((J_cont m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg m ⟨ha.trans hz.1,hz.2.trans hb⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv m z) ((J_cont m).intervalIntegrable _ _)] at est
    exact est
  have start := bound r (17/25) 0 le_rfl r_bounds.2 (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨hz.1,by linarith [hz.2]⟩).1 (B_mem m ⟨hz.1,by linarith [hz.2]⟩).2 hz.1 (by linarith [hz.2]))
  have main := bound (17/25) (39/50) (1/100) r_bounds.2 (by norm_num) (by norm_num) (fun z hz =>
    middle_score _ _ (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).1
      (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).2 hz.1 hz.2)
  have extra := bound (39/50) (4/5) 0 (by linarith [r_bounds.2]) (by norm_num) (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).2 (by linarith [r_bounds.2,hz.1]) hz.2)
  have last := bound (4/5) 1 (-1/10) (by linarith [r_bounds.2]) (by norm_num) le_rfl (fun z hz =>
    tail_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).2 hz.1 hz.2)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have em : 3+k=m := by dsimp [m];omega
  have sep := separation k
  rw [em] at sep
  rw [B_one] at last
  have pos : 0 < ∫ z in r..1, F z := by
    linarith only [start,main,extra,last,sep,split r (17/25) (39/50),split r (39/50) (4/5),split r (4/5) 1]
  have identity := gap_identity n
  change _ = ∫ z in r..1, F z at identity
  linarith only [identity,pos]

end MinimaxBinary

namespace MinimaxArity
open Set MeasureTheory intervalIntegral OMA.S_mo_89219

noncomputable def U (k : ℕ) (z : ℝ) := 1-(1-z^(k+1))^(k+1)
noncomputable def B (k n : ℕ) := (U k)^[n]
noncomputable def v (k : ℕ) (z : ℝ) := (k+1:ℕ)*z^k
noncomputable def speed (k : ℕ) (z : ℝ) := ((k+1:ℕ):ℝ)^2*(z*(1-z^(k+1)))^k
noncomputable def J (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed k (B k n z)*J k n z

theorem pow_deriv (k : ℕ) (z : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)) (v k z) z := by
  convert (hasDerivAt_id z).pow (k+1) using 1 <;> first | rfl | simp [v]
theorem U_deriv (k : ℕ) (z : ℝ) : HasDerivAt (U k) (speed k z) z := by
  have h := (hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_const z (1:ℝ)).sub (pow_deriv k z)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring
theorem U_cont (k : ℕ) : Continuous (U k) := by unfold U; fun_prop
theorem U_step (k n : ℕ) (z : ℝ) : B k (n+1) z=U k (B k n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (k i n : ℕ) (z : ℝ) : B k i (B k n z)=B k (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem U_r {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]
theorem U_one (k : ℕ) : U k 1=1 := by simp [U]
theorem B_r (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : B k n r=r := by
  induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r hr]
theorem B_one (k n : ℕ) : B k n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (k n : ℕ) : Continuous (B k n) := (U_cont k).iterate _
theorem J_cont (k n : ℕ) : Continuous (J k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous (speed k) by unfold speed; fun_prop).comp (B_cont k n)).mul ih
theorem B_deriv (k n : ℕ) (z : ℝ) : HasDerivAt (B k n) (J k n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    rw [show B k (n+1) = U k ∘ B k n from funext (U_step k n)]
    exact (U_deriv k (B k n z)).comp z ih
theorem U_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤1) : U k x≤U k y := by
  have h : y^(k+1) ≤ 1 := pow_le_one₀ (hx.trans xy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx xy _) 1) _) 1
theorem B_mem (k n : ℕ) {r z : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) :
    B k n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r hr ▸ U_le k hr₀ ih.1 ih.2,U_one k ▸ U_le k (hr₀.trans ih.1) ih.2 le_rfl⟩
theorem B_order (k n : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    B k n x≤B k n y := by
  induction n with
  | zero => exact xy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le k (h₀.trans (B_mem k n h₀ hr ⟨hx,xy.trans hy⟩).1) ih (B_mem k n h₀ hr ⟨hx.trans xy,hy⟩).2
theorem B_lt_one (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : r≤z) (z1 : z<1) :
    B k n z < 1 := by
  induction n with
  | zero => exact z1
  | succ n ih =>
    rw [U_step,U]
    have h := pow_lt_one₀ (h₀.trans (B_mem k n h₀ hr ⟨hz,z1.le⟩).1) ih (Nat.succ_ne_zero k)
    exact sub_lt_self _ (pow_pos (sub_pos.mpr h) (k+1))
theorem J_nonneg (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) : 0 ≤ J k n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have ⟨lx,ux⟩ := B_mem k n h₀ hr hz
    have hs := pow_nonneg (mul_nonneg (h₀.trans lx) (sub_nonneg.mpr (pow_le_one₀ (n:=k+1) (h₀.trans lx) ux))) k
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hs) ih

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219
theorem two_coords (k n : ℕ) (z : ℝ) :
    distribution (k+1) n (z^(k+1))=(B k n z)^(k+1) ∧ distribution (k+1) n (1-z)=1-B k n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution (k+1) (n+1) x = (1-(1-distribution (k+1) n x)^(k+1))^(k+1) :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    simp [U]
noncomputable def density (k n : ℕ) (z : ℝ) := v k z*(B k n z)^(k+1)+1-B k n z
theorem density_cont (k n : ℕ) : Continuous (density k n) := by
  exact (((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).add continuous_const).sub (B_cont k n)
theorem folded (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : integralValue (k+1) n = ∫ z in r..1, density k n z := by
  let f := distribution (k+1) n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^(k+1))^(k+1)) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^(k+1)) (f':=v k)
    (fun z _ => pow_deriv k z) (show Continuous (v k) by unfold v; fun_prop).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B k n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords k n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, v k z*(B k n z)^(k+1)) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords k n _).1,mul_comm (B k n _ ^ (k+1)),hr,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr; intro z _; dsimp [density];ring
  · exact ((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont k n)).intervalIntegrable _ _

noncomputable def kernel (k m j : ℕ) (z : ℝ) :=
    (v k (B k m z)*(B k j z)^(k+1)-B k j z)*J k m z
theorem kernel_cont (k m j : ℕ) : Continuous (kernel k m j) :=
  (((((show Continuous (v k) by unfold v; fun_prop).comp (B_cont k m)).mul ((B_cont k j).pow _)).sub (B_cont k j)).mul (J_cont k m))

theorem primitive (k n j : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    integralValue (k+1) n + (∫ z in r..1, kernel k (n+j) j z) = 1-(r^(k+1)*r^(k+1)+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B k j z ^ (k+1) * B k m z ^ (k+1) + B k j z*(1-B k m z)
  let D := fun z : ℝ => density k n (B k j z) * J k j z + kernel k m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((pow_deriv k _).comp z (B_deriv k j z)).mul ((pow_deriv k _).comp z (B_deriv k m z))).add
      ((B_deriv k j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv k m z)))
    convert h using 1 <;> try rfl
    change density k n (B k j z)*J k j z + kernel k m j z = _
    simp only [density,kernel,B_add,Function.comp_apply,Pi.sub_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).add (kernel_cont _ _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density k n (B k j z)*J k j z + kernel k m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density k n (B k j z)*J k j z) (g:=kernel k m j)
      ((((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).intervalIntegrable _ _) ((kernel_cont k m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density k n)
    (fun z _ => B_deriv k j z) (J_cont k j).continuousOn (density_cont k n)
  simp only [B_r k j hr,B_one,Function.comp_apply] at sub
  rw [sub,←folded k n hr] at h
  dsimp [Z] at h
  simpa only [B_one,B_r k _ hr,one_pow,mul_one,sub_self,mul_zero,add_zero] using h

noncomputable def score (k : ℕ) (w z : ℝ) :=
    v k w*((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) - (U k (U k z)-2*U k z+z)
theorem gap_identity (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) =
      ∫ z in r..1, score k (B k (n+2) z) z*J k (n+2) z := by
  let m := n+2
  have a := primitive k n 2 hr
  have b := primitive k (n+1) 1 hr
  have c := primitive k (n+2) 0 hr
  have cf (j : ℕ) := (kernel_cont k m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, score k (B k m z) z*J k m z) =
      (∫ z in r..1, kernel k m 2 z) + (∫ z in r..1, kernel k m 0 z) - 2*(∫ z in r..1, kernel k m 1 z) := by
    have p (z : ℝ) : score k (B k m z) z*J k m z = kernel k m 2 z + kernel k m 0 z - 2*kernel k m 1 z := by
      dsimp only [kernel,score]
      change _ = (v k (B k m z)*(U k (U k z))^(k+1)-U k (U k z))*J k m z+
        (v k (B k m z)*z^(k+1)-z)*J k m z-2*((v k (B k m z)*(U k z)^(k+1)-U k z)*J k m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, score k (B k m z) z*J k m z
  rw [eq]
  change integralValue (k+1) n + _ = _ at a
  change integralValue (k+1) (n+1) + (∫ z in r..1, kernel k m 1 z) = _ at b
  change integralValue (k+1) (n+2) + (∫ z in r..1, kernel k m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxArity

namespace MinimaxArity
open Set

theorem speed_dec (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y ≤ speed k x := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · exact le_rfl
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z-z^(k+2)) (fun z => 1-v (k+1) z) xy
    (by fun_prop) (fun z _ => (hasDerivAt_id z).sub (pow_deriv (k+1) z))
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
  have hp := pow_le_pow_left₀ h₀ (hx.trans hs.1.le) (k+1)
  have hcrit : 1 ≤ ((k+1:ℕ)+1:ℝ)*r^(k+1) := by
    rw [hr] at bern ⊢
    push_cast at *
    linarith only [bern]
  have d : 1-v (k+1) s ≤ 0 := by
    change 1-((k+1+1:ℕ):ℝ)*s^(k+1) ≤ 0
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤(k:ℝ)+1+1 by positivity),hcrit]
  have delta := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp hslope
  have nn := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr xy.le)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1),pow_succ x (k+1)] at delta
    linarith only [delta,nn]
  have yn := h₀.trans (hx.trans xy.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg yn (sub_nonneg.mpr (pow_le_one₀ yn hy))) core k) (sq_nonneg _)

theorem separation (k : ℕ) {r a b t γ β : ℝ} (hr₀ : 0<r) (hr : r^(k+1)=1-r)
    (ha : r≤a) (hab : a≤b) (hbt : b≤t) (ht : t<1) (hg : 0<γ) (hb : 0<β)
    (base : β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)) (n : ℕ) :
    β*(1-B k (3+n) t) < γ*(B k (3+n) b-B k (3+n) a) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let A := B k (3+n) a
    let C := B k (3+n) b
    let T := B k (3+n) t
    have ra : r≤A := (B_mem k _ hr₀.le hr ⟨ha,hab.trans (hbt.trans ht.le)⟩).1
    have ct : C≤T := B_order k _ hr₀.le hr (ha.trans hab) hbt ht.le
    have tu : T<1 := B_lt_one k _ hr₀.le hr (ha.trans (hab.trans hbt)) ht
    have ac : A<C := by
      apply lt_of_not_ge
      intro hh
      have aux := mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hh)
      have pos := mul_nonneg hb.le (sub_nonneg.mpr tu.le)
      exact (not_lt_of_ge (aux.trans pos)) ih
    obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) ac (U_cont k).continuousOn (fun z _ => U_deriv k z)
    obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) tu (U_cont k).continuousOn (fun z _ => U_deriv k z)
    have dec := speed_dec k hr₀.le hr (ra.trans hx.1.le) (hx.2.le.trans (ct.trans hy.1.le)) hy.2.le
    have ypos : 0<y := hr₀.trans_le (ra.trans (ac.le.trans (ct.trans hy.1.le)))
    have sy : 0<speed k y := by
      unfold speed
      have hp := pow_lt_one₀ ypos.le hy.2 (Nat.succ_ne_zero k)
      exact mul_pos (sq_pos_of_pos (by positivity)) (pow_pos (mul_pos ypos (sub_pos.mpr hp)) k)
    have dx' := (eq_div_iff (sub_ne_zero.mpr ac.ne')).mp dx
    have dy' := (eq_div_iff (sub_ne_zero.mpr tu.ne')).mp dy
    rw [U_one] at dy'
    have order := mul_le_mul_of_nonneg_right dec (sub_nonneg.mpr ac.le)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change β*(1-U k T) < γ*(U k C-U k A)
    rw [←dx',←dy']
    have strict := mul_lt_mul_of_pos_left ih sy
    change speed k y*(β*(1-T)) < speed k y*(γ*(C-A)) at strict
    linarith only [strict,mul_le_mul_of_nonneg_left order hg.le]

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219

def HasBands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0<r ∧ r^(k+1)=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)

theorem bands_gap (k n : ℕ) (hn : 1≤n) (bands : HasBands k) :
    0 < 2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) := by
  obtain ⟨r,a,b,t,γ,β,hr₀,hr,ha,ab,bt,ht,hg,hb,low,middle,tail,base⟩ := bands
  let m := n+2
  let F := fun z => score k (B k m z) z * J k m z
  have cont : Continuous F := by
    unfold F score v
    have cu := U_cont k
    have cb := B_cont k m
    have cj := J_cont k m
    fun_prop
  have bound (x y v : ℝ) (hx : r≤x) (hxy : x≤y) (hy : y≤1)
      (score_bound : ∀ z ∈ Icc x y, v ≤ score k (B k m z) z) :
      v*(B k m y-B k m x) ≤ ∫ z in x..y, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J k m z) (g:=F) hxy
      (((J_cont k m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg k m hr₀.le hr ⟨hx.trans hz.1,hz.2.trans hy⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv k m z) ((J_cont k m).intervalIntegrable _ _)] at est
    exact est
  have mem {z : ℝ} (h1 : r≤z) (h2 : z≤1) := B_mem k m hr₀.le hr (show z ∈ Icc r 1 from ⟨h1,h2⟩)
  have start := bound r a 0 le_rfl ha (by linarith) (fun z hz =>
    low _ (mem hz.1 (by linarith [hz.2])) z ⟨hz.1,by linarith [hz.2]⟩)
  have main := bound a b γ ha ab (by linarith) (fun z hz =>
    middle _ (mem (ha.trans hz.1) (by linarith [hz.2])) z hz)
  have extra := bound b t 0 (ha.trans ab) bt ht.le (fun z hz =>
    low _ (mem (by linarith [hz.1]) (hz.2.trans ht.le)) z ⟨by linarith [hz.1],hz.2⟩)
  have last := bound t 1 (-β) (by linarith) ht.le le_rfl (fun z hz =>
    tail _ (mem (by linarith [hz.1]) hz.2) z hz)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  have sep := separation k hr₀ hr ha ab bt ht hg hb base (n-1)
  rw [show 3+(n-1)=m by dsimp [m];omega] at sep
  rw [B_one] at last
  rw [gap_identity k n hr]
  change 0 < ∫ z in r..1, F z
  linarith only [start,main,extra,last,sep,split r a b,split r b t,split r t 1]

end MinimaxArity

namespace MinimaxTernary
open MinimaxArity Set

def C {α : Type*} [Ring α] (x : α) := 1-(1-x^3)^3
def D {α : Type*} [Ring α] (x y : α) := x^2+x*y+y^2
def K {α : Type*} [Ring α] (z : α) := D z (C z) * D (1-(C z)^3) (1-z^3)
def raw {α : Type*} [Ring α] (s z : α) :=
  s*((C (C z))^3-2*(C z)^3+z^3) - (C (C z)-2*C z+z)
def factor {α : Type*} [Ring α] (s z : α) :=
  K z*(s*D (C z) (C (C z))-1)-s*D z (C z)+1

theorem raw_factor (s z : ℝ) : raw s z = (C z-z)*factor s z := by
  have dd (x y : ℝ) : y^3-x^3=(y-x)*D x y := by unfold D;ring
  have dv : C (C z)-C z=(C z-z)*K z := by
    calc
      _ = (1-z^3)^3-(1-(C z)^3)^3 := by unfold C;ring
      _ = ((1-z^3)-(1-(C z)^3))*D (1-(C z)^3) (1-z^3) := dd _ _
      _ = ((C z)^3-z^3)*D (1-(C z)^3) (1-z^3) := by ring
      _ = _ := by rw [dd];unfold K;ring
  have y := dd (C z) (C (C z))
  rw [dv] at y
  dsimp only [raw,factor]
  linear_combination s*y - s*(dd z (C z)) - dv

def directLower {α : Type*} [Ring α] (s l h : α) :=
  s*((C (C l))^3-2*(C h)^3+l^3)-(C (C h)-2*C l+h)

def factorTerm {α : Type*} [Ring α] (s l : α) := s*D (C l) (C (C l))-1
def factorLower {α : Type*} [Ring α] (s l h : α) :=
  D l (C l)*D (1-(C h)^3) (1-h^3)*factorTerm s l-s*D h (C h)+1

theorem C_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C x ∈ Icc (0:ℝ) 1 := by
  have h := pow_le_one₀ (n:=3) hx.1 hx.2
  have h' : 1-x^3 ≤ 1 := sub_le_self _ (pow_nonneg hx.1 _)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h) h'),sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _)⟩
theorem D_nn {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0 ≤ D x y := by unfold D; positivity
theorem D_le {x y X Y : ℝ} (hx : 0≤x) (hy : 0≤y) (hX : x≤X) (hY : y≤Y) : D x y ≤ D X Y :=
  add_le_add (add_le_add (pow_le_pow_left₀ hx hX _) (mul_le_mul hX hY hy (hx.trans hX))) (pow_le_pow_left₀ hy hY _)

theorem cell_bound (s l z h : ℝ) (hs : 0 ≤ s) (hl : 0≤l) (lz : l≤z) (zh : z≤h) (hh : h≤1) :
    directLower s l h ≤ raw s z ∧ (0≤factorTerm s l → factorLower s l h ≤ factor s z) := by
  have cz : C l≤C z := U_le 2 hl lz (zh.trans hh)
  have ch : C z≤C h := U_le 2 (hl.trans lz) zh hh
  have lm := C_mem (show l ∈ Icc (0:ℝ) 1 from ⟨hl,lz.trans (zh.trans hh)⟩)
  have hm := C_mem (show h ∈ Icc (0:ℝ) 1 from ⟨hl.trans (lz.trans zh),hh⟩)
  have zm := C_mem (show z ∈ Icc (0:ℝ) 1 from ⟨hl.trans lz,zh.trans hh⟩)
  have ccz : C (C l) ≤ C (C z) := U_le 2 lm.1 cz zm.2
  have cch : C (C z) ≤ C (C h) := U_le 2 zm.1 ch hm.2
  have d₁ := D_le hl lm.1 lz cz
  have d₂ := D_le (hl.trans lz) zm.1 zh ch
  have zp := pow_le_pow_left₀ hl lz 3
  have zp' := pow_le_pow_left₀ (hl.trans lz) zh 3
  have cp := pow_le_pow_left₀ zm.1 ch 3
  have ccp := pow_le_pow_left₀ (C_mem lm).1 ccz 3
  constructor
  · unfold directLower raw
    have p : (C (C l))^3-2*(C h)^3+l^3 ≤ (C (C z))^3-2*(C z)^3+z^3 := by linarith only [zp,cp,ccp]
    linarith only [mul_le_mul_of_nonneg_left p hs,cch,cz,zh]
  · intro ft
    have ha := sub_nonneg.mpr (pow_le_one₀ (n:=3) hm.1 hm.2)
    have hb := sub_nonneg.mpr (pow_le_one₀ (n:=3) (hl.trans (lz.trans zh)) hh)
    have d₃ := D_le ha hb (sub_le_sub_left cp 1) (sub_le_sub_left zp' 1)
    have kl : D l (C l)*D (1-(C h)^3) (1-h^3) ≤ K z :=
      mul_le_mul d₁ d₃ (D_nn ha hb) (D_nn (hl.trans lz) zm.1)
    have kn : 0 ≤ K z := (mul_nonneg (D_nn hl lm.1) (D_nn ha hb)).trans kl
    have e := D_le lm.1 (C_mem lm).1 cz ccz
    have term : factorTerm s l ≤ s*D (C z) (C (C z))-1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left e hs) 1
    unfold factorLower factor
    linarith only [mul_le_mul kl term ft kn,mul_le_mul_of_nonneg_left d₂ hs]

end MinimaxTernary

namespace MinimaxTernary
open Set
def test (fact : Bool) (s g l h : ℚ) : Bool :=
  if fact then decide (0≤factorTerm s l ∧ g≤factorLower s l h) else decide (g≤directLower s l h)

def check (fact : Bool) (s g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => test fact s g l h
  | n+1,l,h => test fact s g l h ||
    (check fact s g n l ((l+h)/2) && check fact s g n ((l+h)/2) h)

theorem test_sound (fact : Bool) (s g l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hl : 0≤l)
    (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : test fact s g l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  have b := cell_bound s l z h (by exact_mod_cast hs) (by exact_mod_cast hl) lz zh (by exact_mod_cast hh)
  cases fact with
  | false =>
    simp only [test,Bool.false_eq_true,if_false,decide_eq_true_eq] at pass ⊢
    apply le_trans _ b.1
    unfold directLower C at pass ⊢
    exact_mod_cast pass
  | true =>
    simp only [test,if_true,decide_eq_true_eq] at pass ⊢
    have ⟨nn,fl⟩ := pass
    have nn' : 0≤factorTerm (s:ℝ) (l:ℝ) := by
      unfold factorTerm D C at nn ⊢
      exact_mod_cast nn
    apply le_trans _ (b.2 nn')
    unfold factorLower factorTerm D C at fl ⊢
    exact_mod_cast fl

theorem check_sound (fact : Bool) (s g : ℚ) (n : ℕ) (l h : ℚ) (z : ℝ)
    (hs : 0 ≤ s) (hl : 0≤l) (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : check fact s g n l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  induction n generalizing l h with
  | zero => exact test_sound fact s g l h z hs hl lz zh hh pass
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with ok|⟨lo,hi⟩
    · exact test_sound fact s g l h z hs hl lz zh hh ok
    · have lh : l≤h := by exact_mod_cast lz.trans zh
      by_cases mid : z ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih l _ hl lz mid (by linarith) lo
      · exact ih _ h (by linarith) (le_of_lt (lt_of_not_ge mid)) zh hh hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificates : ∀ s ∈ [3*(17/25:ℚ)^2,3],
    check true s 0 10 (17/25) (41/50)=true ∧
    check false s (7/200) 10 (143/200) (4/5)=true ∧
    check false s (-(43/100)) 10 (41/50) 1=true := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> decide +kernel

end MinimaxTernary

namespace MinimaxTernary
open Set MinimaxArity

theorem left_factor {r z : ℝ} (hr : r^3=1-r) (h0 : 17/25≤r) (hz : r≤z) (h1 : z≤1) :
    0≤C z-z := by
  have hpos : 0≤r := by linarith
  have zp := hpos.trans hz
  have p := pow_le_pow_left₀ hpos hz 3
  have q := pow_le_one₀ (n:=3) zp h1
  have q' := pow_le_one₀ (n:=4) zp h1
  have hnon := mul_nonneg (mul_nonneg (mul_nonneg zp (sub_nonneg.mpr h1))
    (show 0≤z^3+z-1 by linarith only [hr,hz,p])) (show 0≤1+2*z-z^4-z^3 by linarith only [q,q',h0,hz])
  unfold C
  linarith only [hnon]

theorem extend (s g z : ℝ) (lo : 3*(17/25:ℝ)^2 ≤ s) (hi : s≤3)
    (p : g ≤ raw (3*(17/25:ℝ)^2) z) (q : g ≤ raw 3 z) : g≤raw s z := by
  unfold raw at *
  by_cases sign : 0 ≤ (C (C z))^3-2*(C z)^3+z^3
  · linarith only [p,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [q,mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]

theorem ternary_bands : HasBands 2 := by
  let f := fun z : ℝ => z^3+z
  obtain ⟨r,hrb,hrv⟩ := intermediate_value_Icc (show (17/25:ℝ)≤143/200 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f];fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f (17/25)) (f (143/200)) by constructor <;> norm_num [f])
  have hr : r^3=1-r := by change r^3+r=1 at hrv;linarith
  have hr₀ : 0<r := by linarith [hrb.1]
  refine ⟨r,143/200,4/5,41/50,7/200,43/100,hr₀,hr,hrb.2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : 0≤raw (s:ℝ) z := by
      have f := check_sound true s 0 10 (17/25) (41/50) z hs₀ (by norm_num)
        (by push_cast;linarith [hrb.1,hz.1]) (by push_cast;linarith [hz.2]) (by norm_num) (certificates s hs).1
      rw [raw_factor]
      exact mul_nonneg (left_factor hr hrb.1 hz.1 (by linarith [hz.2])) (by simpa using f)
    change 0 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : (7/200:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (7/200) 10 (143/200) (4/5) z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.1
      simpa using f
    change 7/200 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : -(43/100:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (-(43/100)) 10 (41/50) 1 z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.2
      simpa using f
    change -(43/100) ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · norm_num [B,Function.iterate_succ_apply',U]

end MinimaxTernary

namespace MinimaxArity
open Set

theorem U_concave (k : ℕ) {r : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) :
    ConcaveOn ℝ (Icc r 1) (U k) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc r 1) (U_cont k).continuousOn
    (fun x _ => (U_deriv k x).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(U_deriv k x).deriv,(U_deriv k y).deriv]
  exact speed_dec k h₀ hr (interior_subset hx).1 hxy (interior_subset hy).2

theorem U_above (k : ℕ) {r x : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (h1 : x≤1) : x≤U k x := by
  rcases eq_or_lt_of_le hx with rfl|hx
  · rw [U_r hr]
  have h := (U_concave k h₀ hr).antitoneOn_slope_gt (show r ∈ Icc r 1 from ⟨le_rfl,hx.le.trans h1⟩)
      (show x ∈ {y ∈ Icc r 1 | r < y} from ⟨⟨hx.le,h1⟩,hx⟩)
      (show (1:ℝ) ∈ {y ∈ Icc r 1 | r < y} from ⟨⟨hx.le.trans h1,le_rfl⟩,hx.trans_le h1⟩) h1
  simp only [slope_def_field,U_one,U_r hr,div_self (sub_ne_zero.mpr (hx.trans_le h1).ne')] at h
  have he := (le_div_iff₀ (sub_pos.mpr hx)).mp h
  linarith

theorem low_curvature (k : ℕ) {r z t : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r)
    (hz : r≤z) (zt : z≤t) (ht : t≤1) (tU : t<U k t) (qt : U k t-t≤U k (U k t)-U k t) :
    U k z-z≤U k (U k z)-U k z := by
  let f := U k
  have z1 := zt.trans ht
  have uz := U_above k h₀ hr hz z1
  rcases eq_or_lt_of_le uz with he|he
  · rw [←he,←he]
  have cc := U_concave k h₀ hr
  have tmem : t∈Icc r 1 := ⟨hz.trans zt,ht⟩
  have zmem : z∈Icc r 1 := ⟨hz,z1⟩
  have utmem : f t∈Icc r 1 := B_mem k 1 h₀ hr tmem
  have uzmem : f z∈Icc r 1 := B_mem k 1 h₀ hr zmem
  have utle : f z≤f t := U_le k (h₀.trans hz) zt ht
  have left := cc.antitoneOn_slope_lt utmem
    (show z ∈ {y ∈ Icc r 1 | y<f t} from ⟨zmem,zt.trans_lt tU⟩)
    (show t ∈ {y ∈ Icc r 1 | y<f t} from ⟨tmem,tU⟩) zt
  have right := cc.antitoneOn_slope_gt zmem
    (show f z ∈ {y ∈ Icc r 1 | z<y} from ⟨uzmem,he⟩)
    (show f t ∈ {y ∈ Icc r 1 | z<y} from ⟨utmem,zt.trans_lt tU⟩) utle
  change slope f (f t) t ≤ slope f (f t) z at left
  rw [slope_comm f (f t) t,slope_comm f (f t) z] at left
  have h := left.trans right
  simp only [slope_def_field] at h
  have base : (1:ℝ)≤(f (f t)-f t)/(f t-t) := (one_le_div (sub_pos.mpr tU)).mpr qt
  exact (one_le_div (sub_pos.mpr he)).mp (base.trans h)

theorem v_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) : v k x≤v k y :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx xy _) (Nat.cast_nonneg _)

theorem power_secants (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) :
    v k x*(y-x) ≤ y^(k+1)-x^(k+1) ∧ y^(k+1)-x^(k+1) ≤ v k y*(y-x) := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · simp
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^(k+1)) (v k) xy (by fun_prop) (fun z _ => pow_deriv k z)
  have eq := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp he
  rw [←eq]
  exact ⟨mul_le_mul_of_nonneg_right (v_le k hx hs.1.le) (sub_nonneg.mpr xy.le),
    mul_le_mul_of_nonneg_right (v_le k (hx.trans hs.1.le) hs.2.le) (sub_nonneg.mpr xy.le)⟩

theorem U_secants (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y*(y-x) ≤ U k y-U k x ∧ U k y-U k x ≤ speed k x*(y-x) := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · simp
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) xy (U_cont k).continuousOn (fun z _ => U_deriv k z)
  have eq := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp he
  rw [←eq]
  exact ⟨mul_le_mul_of_nonneg_right (speed_dec k h₀ hr (hx.trans hs.1.le) hs.2.le hy) (sub_nonneg.mpr xy.le),
    mul_le_mul_of_nonneg_right (speed_dec k h₀ hr hx hs.1.le (hs.2.le.trans hy)) (sub_nonneg.mpr xy.le)⟩

end MinimaxArity

namespace MinimaxArity
open Set

theorem score_from_delta (k : ℕ) {r z w L : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r)
    (hz : z∈Icc r 1) (hw : w∈Icc r 1) (hL : 0≤L) (hLv : L≤v k r)
    (hQ : 0≤U k (U k z)-2*U k z+z) :
    (L^2-1)*(U k (U k z)-2*U k z+z) ≤ score k w z := by
  have hu := B_mem k 1 h₀ hr hz
  change U k z∈Icc r 1 at hu
  have u1 := U_above k h₀ hr hz.1 hz.2
  have u2 := U_above k h₀ hr hu.1 hu.2
  have p1 := (power_secants k (h₀.trans hz.1) u1).2
  have p2 := (power_secants k (h₀.trans hu.1) u2).1
  have p : v k (U k z)*(U k (U k z)-2*U k z+z) ≤ (U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1) := by
    linarith only [p1,p2]
  have hw' := hLv.trans (v_le k h₀ hw.1)
  have hu' := hLv.trans (v_le k h₀ hu.1)
  have h := mul_le_mul hw' hu' hL (hL.trans hw')
  unfold score
  linarith only [mul_le_mul_of_nonneg_right h hQ,mul_le_mul_of_nonneg_left p (hL.trans hw')]

theorem delta_lower (k : ℕ) {r z b d : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (rz : r≤z) (zb : z≤b) (b1 : b≤1)
    (hd : 1≤d) (ds : d ≤ speed k (U k b)) :
    (d-1)^2*(z-r) ≤ U k (U k z)-2*U k z+z := by
  have zu := U_above k h₀ hr rz (zb.trans b1)
  have ubmem : U k b∈Icc r 1 := B_mem k 1 h₀ hr ⟨rz.trans zb,b1⟩
  have uzmem : U k z∈Icc r 1 := B_mem k 1 h₀ hr ⟨rz,zb.trans b1⟩
  have ub := U_le k (h₀.trans rz) zb b1
  have d₁ := ds.trans (speed_dec k h₀ hr rz (zu.trans ub) ubmem.2)
  have d₂ := ds.trans (speed_dec k h₀ hr uzmem.1 ub ubmem.2)
  have h := (mul_le_mul_of_nonneg_right d₁ (sub_nonneg.mpr rz)).trans (U_secants k h₀ hr le_rfl rz (zb.trans b1)).1
  rw [U_r hr] at h
  have h' := (mul_le_mul_of_nonneg_right d₂ (sub_nonneg.mpr zu)).trans (U_secants k h₀ hr rz zu uzmem.2).1
  have gap : (d-1)*(z-r) ≤ U k z-z := by linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr hd),h']

theorem tail_lower (k : ℕ) {r z w : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z∈Icc r 1) (hw : w∈Icc r 1) :
    -(2*((k+1:ℕ):ℝ)+2) ≤ score k w z := by
  have hu : U k z∈Icc r 1 := B_mem k 1 h₀ hr hz
  have hv : U k (U k z)∈Icc r 1 := B_mem k 1 h₀ hr hu
  have p : -(2:ℝ) ≤ (U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1) := by
    linarith only [pow_nonneg (h₀.trans hv.1) (k+1),pow_le_one₀ (n:=k+1) (h₀.trans hu.1) hu.2,pow_nonneg (h₀.trans hz.1) (k+1)]
  have vpos : 0 ≤ v k w := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h₀.trans hw.1) _)
  have vmax : v k w ≤ (k+1:ℕ) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=k) (h₀.trans hw.1) hw.2) (Nat.cast_nonneg (α:=ℝ) (k+1))
    simpa only [v,mul_one] using h
  unfold score
  linarith only [mul_le_mul_of_nonneg_left p vpos,vmax,hv.2,h₀.trans hu.1,hz.2]

theorem quantitative_bands (k : ℕ) {r a b t L d g : ℝ} (h₀ : 0<r) (hr : r^(k+1)=1-r) (ra : r≤a) (ab : a≤b) (bt : b≤t)
    (t1 : t<1) (L1 : 1≤L) (Lv : L≤v k r) (d1 : 1≤d) (ds : d ≤ speed k (U k b))
    (tU : t<U k t) (qt : U k t-t≤U k (U k t)-U k t) (hg : 0<g)
    (gl : g ≤ (L^2-1)*(d-1)^2*(a-r))
    (base : (2*((k+1:ℕ):ℝ)+2)*(1-B k 3 t)<g*(B k 3 b-B k 3 a)) : HasBands k := by
  have L0 := zero_le_one.trans L1
  have Lsq : 0≤L^2-1 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) L1]
  refine ⟨r,a,b,t,g,2*((k+1:ℕ):ℝ)+2,h₀,hr,ra,ab,bt,t1,hg,by positivity,?_,?_,?_,base⟩
  · intro w hw z hz
    have q := low_curvature k h₀.le hr hz.1 hz.2 t1.le tU qt
    have q' : 0≤U k (U k z)-2*U k z+z := by linarith only [q]
    exact (mul_nonneg Lsq q').trans (score_from_delta k h₀.le hr ⟨hz.1,hz.2.trans t1.le⟩ hw L0 Lv q')
  · intro w hw z hz
    have rz := ra.trans hz.1
    have q := delta_lower k h₀.le hr rz hz.2 (bt.trans t1.le) d1 ds
    have q' := (mul_nonneg (sq_nonneg (d-1)) (sub_nonneg.mpr rz)).trans q
    have v := score_from_delta k h₀.le hr ⟨rz,hz.2.trans (bt.trans t1.le)⟩ hw L0 Lv q'
    have low := mul_le_mul_of_nonneg_left (sub_le_sub_right hz.1 r) (mul_nonneg Lsq (sq_nonneg (d-1)))
    linarith only [gl,low,mul_le_mul_of_nonneg_left q Lsq,v]
  · intro w hw z hz
    exact tail_lower k h₀.le hr ⟨ra.trans (ab.trans (bt.trans hz.1)),hz.2⟩ hw

end MinimaxArity

namespace MinimaxFinite
open Set MinimaxArity
def scale : ℚ := 1000000000000
def dn (q : ℚ) : ℚ := ⌊q*scale⌋ / scale
def up (q : ℚ) : ℚ := ⌈q*scale⌉ / scale
theorem dn_le (q : ℚ) : dn q ≤ q := (div_le_iff₀ (by norm_num [scale])).mpr (Int.floor_le _)
theorem le_up (q : ℚ) : q ≤ up q := (le_div_iff₀ (by norm_num [scale])).mpr (Int.le_ceil _)
def lowerU (k : ℕ) (x : ℚ) : ℚ := max 0 (dn (1-(1-dn (x^(k+1)))^(k+1)))
def upperU (k : ℕ) (x : ℚ) : ℚ := min 1 (up (1-(1-up (x^(k+1)))^(k+1)))
theorem enclose (k : ℕ) {x y : ℚ} {z : ℝ} (hx : 0≤x) (hy : y≤1) (xz : (x:ℝ)≤z) (zy : z≤(y:ℝ)) :
    (lowerU k x:ℝ)≤U k z ∧ U k z≤(upperU k y:ℝ) := by
  have x₀ : (0:ℝ)≤x := by exact_mod_cast hx
  have y₁ : (y:ℝ)≤1 := by exact_mod_cast hy
  have z₀ := x₀.trans xz
  have z₁ := zy.trans y₁
  have xy : x≤y := by exact_mod_cast xz.trans zy
  have lo : dn (x^(k+1)) ≤ x^(k+1) := dn_le _
  have lo' : (dn (x^(k+1)):ℝ) ≤ z^(k+1) :=
    (show (dn (x^(k+1)):ℝ)≤(x:ℝ)^(k+1) by exact_mod_cast lo).trans (pow_le_pow_left₀ x₀ xz _)
  have hi : y^(k+1) ≤ up (y^(k+1)) := le_up _
  have hi' : z^(k+1) ≤ (up (y^(k+1)):ℝ) :=
    (pow_le_pow_left₀ z₀ zy _).trans (show (y:ℝ)^(k+1) ≤ (up (y^(k+1)):ℝ) by exact_mod_cast hi)
  have pc : up (y^(k+1))≤1 := by
    apply (div_le_iff₀ (by norm_num [scale])).mpr
    change (⌈y^(k+1)*scale⌉:ℚ) ≤ 1*scale
    rw [one_mul]
    change (⌈y^(k+1)*scale⌉:ℚ) ≤ ((1000000000000:ℤ):ℚ)
    exact_mod_cast Int.ceil_le.mpr (show y^(k+1)*scale ≤ (1000000000000:ℤ) from
      (mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=k+1) (hx.trans xy) hy) (by norm_num [scale] : 0 ≤ scale)).trans_eq (by norm_num [scale]))
  have pc' : (up (y^(k+1)):ℝ)≤1 := by exact_mod_cast pc
  have zp := pow_le_one₀ (n:=k+1) z₀ z₁
  have zc : U k z ∈ Icc (0:ℝ) 1 := by
    have e := pow_nonneg z₀ (k+1)
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr zp) (sub_le_self _ e)),sub_le_self _ (pow_nonneg (sub_nonneg.mpr zp) _)⟩
  constructor
  · simp only [lowerU,Rat.cast_max,Rat.cast_zero,max_le_iff]
    refine ⟨zc.1,?_⟩
    have round := dn_le (1-(1-dn (x^(k+1)))^(k+1))
    have cast : (dn (1-(1-dn (x^(k+1)))^(k+1)):ℝ) ≤ 1-(1-(dn (x^(k+1)):ℝ))^(k+1) := by exact_mod_cast round
    exact cast.trans (sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr zp) (sub_le_sub_left lo' 1) _) 1)
  · simp only [upperU,Rat.cast_min,Rat.cast_one,le_min_iff]
    refine ⟨zc.2,?_⟩
    have round := le_up (1-(1-up (y^(k+1)))^(k+1))
    have cast : 1-(1-(up (y^(k+1)):ℝ))^(k+1) ≤ (up (1-(1-up (y^(k+1)))^(k+1)):ℝ) := by exact_mod_cast round
    exact (sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr pc') (sub_le_sub_left hi' 1) _) 1).trans cast

theorem iterate_bounds (k n : ℕ) (x : ℚ) (hx : 0≤x) (hy : x≤1) :
    (((lowerU k)^[n] x : ℚ):ℝ) ≤ B k n x ∧ B k n x ≤ (((upperU k)^[n] x : ℚ):ℝ) := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',U_step]
    apply enclose _ _ _ ih.1 ih.2
    · cases n with
      | zero => exact hx
      | succ j => rw [Function.iterate_succ_apply'];exact le_max_left _ _
    · cases n with
      | zero => exact hy
      | succ j => rw [Function.iterate_succ_apply'];exact min_le_left _ _

end MinimaxFinite

namespace MinimaxFinite
open Set MinimaxArity

def rootHi (l : ℚ) := l+1/100000000
def dcore (k : ℕ) (b : ℚ) :=
  max 0 (dn (lowerU k b*(1-up ((upperU k b)^(k+1)))))
def dval (k : ℕ) (b : ℚ) := dn (((k+1:ℕ):ℚ)^2*(dcore k b)^k)
def lval (k : ℕ) (l : ℚ) := dn (((k+1:ℕ):ℚ)*l^k)
def gamma (k : ℕ) (l a b : ℚ) := dn ((lval k l^2-1)*(dval k b-1)^2*(a-rootHi l))
def finiteTest (k : ℕ) (l a b t : ℚ) : Bool := decide (
    0<l ∧ l+l^(k+1)≤1 ∧ 1≤ rootHi l+(rootHi l)^(k+1) ∧ rootHi l≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧
    1≤lval k l ∧ 1≤dval k b ∧ t<lowerU k t ∧ 2*upperU k t-t≤(lowerU k)^[2] t ∧
    0<gamma k l a b ∧ (2*((k+1:ℕ):ℚ)+2)*(1-(lowerU k)^[3] t) <
      gamma k l a b*((lowerU k)^[3] b-(upperU k)^[3] a))

theorem dval_le (k : ℕ) (b : ℚ) (b₀ : 0≤b) (b₁ : b≤1) : (dval k b:ℝ) ≤ speed k (U k b) := by
  obtain ⟨lb,ub⟩ := enclose k b₀ b₁ (le_refl (b:ℝ)) (le_refl (b:ℝ))
  have lpos : 0 ≤ (lowerU k b:ℝ) := by exact_mod_cast (le_max_left 0 _ : 0≤lowerU k b)
  have uone : (upperU k b:ℝ) ≤ 1 := by exact_mod_cast (min_le_left 1 _ : upperU k b≤1)
  have hn := lpos.trans lb
  have above := le_up ((upperU k b)^(k+1))
  have hpow : U k b^(k+1) ≤ (up ((upperU k b)^(k+1)):ℝ) :=
    (pow_le_pow_left₀ hn ub _).trans (by exact_mod_cast above)
  have truepos := sub_nonneg.mpr (pow_le_one₀ (n:=k+1) hn (ub.trans uone))
  have hraw := (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) lpos).trans (mul_le_mul_of_nonneg_right lb truepos)
  have dr := dn_le (lowerU k b*(1-up ((upperU k b)^(k+1))))
  have dr' : (dn (lowerU k b*(1-up ((upperU k b)^(k+1)))):ℝ) ≤
      (lowerU k b:ℝ)*(1-(up ((upperU k b)^(k+1)):ℝ)) := by exact_mod_cast dr
  have bound : (dcore k b:ℝ) ≤ U k b*(1-U k b^(k+1)) := by
    simp only [dcore,Rat.cast_max,Rat.cast_zero,max_le_iff]
    exact ⟨mul_nonneg hn truepos,dr'.trans hraw⟩
  have hnn : 0 ≤ (dcore k b:ℝ) := by exact_mod_cast (le_max_left 0 _ : 0≤dcore k b)
  have df := dn_le (((k+1:ℕ):ℚ)^2*(dcore k b)^k)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn bound k) (sq_nonneg ((k+1:ℕ):ℝ)))
  unfold dval;exact_mod_cast df

theorem finite_sound (k : ℕ) (l a b t : ℚ) (h : finiteTest k l a b t=true) : HasBands k := by
  simp only [finiteTest,decide_eq_true_eq] at h
  obtain ⟨lp,lf,hf,ha,ab,bt,tu,l₁,d₁,tU,qt,g₀,base⟩ := h
  have lh : l≤rootHi l := by unfold rootHi;linarith
  let f := fun z : ℝ => z+z^(k+1)
  obtain ⟨r,hrr,he⟩ := intermediate_value_Icc (show (l:ℝ)≤(rootHi l:ℝ) by exact_mod_cast lh)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f];fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f l) (f (rootHi l)) by constructor <;> dsimp [f] <;> assumption_mod_cast)
  change r+r^(k+1)=1 at he
  have hp : (0:ℝ)<l := by exact_mod_cast lp
  have hr := hp.trans_le hrr.1
  have b₀ := lp.le.trans (lh.trans (ha.trans ab))
  have t₀ := b₀.trans bt
  have tb := iterate_bounds k 1 t t₀ tu.le
  have tb₂ := (iterate_bounds k 2 t t₀ tu.le).1
  change (lowerU k t:ℝ) ≤ U k t ∧ U k t ≤ (upperU k t:ℝ) at tb
  change (((lowerU k)^[2] t:ℚ):ℝ) ≤ U k (U k t) at tb₂
  have hz₁ : (1:ℝ)≤(lval k l:ℝ) := by exact_mod_cast l₁
  have hz₂ : (1:ℝ)≤(dval k b:ℝ) := by exact_mod_cast d₁
  have pg : (0:ℝ)<(gamma k l a b:ℝ) := by exact_mod_cast g₀
  apply quantitative_bands k (r:=r) (a:=(a:ℝ)) (b:=(b:ℝ)) (t:=(t:ℝ)) (L:=(lval k l:ℝ)) (d:=(dval k b:ℝ)) (g:=(gamma k l a b:ℝ))
    hr (by linarith only [he]) (hrr.2.trans (by exact_mod_cast ha)) (by exact_mod_cast ab) (by exact_mod_cast bt) (by exact_mod_cast tu) hz₁
  · have low := dn_le (((k+1:ℕ):ℚ)*l^k)
    apply le_trans _ (v_le k hp.le hrr.1)
    unfold lval v;exact_mod_cast low
  · exact hz₂
  · exact dval_le k b b₀ (bt.trans tu.le)
  · exact (show (t:ℝ)<(lowerU k t:ℝ) by exact_mod_cast tU).trans_le tb.1
  · have q : 2*(upperU k t:ℝ)-(t:ℝ) ≤ (((lowerU k)^[2] t:ℚ):ℝ) := by exact_mod_cast qt
    linarith only [q,tb.2,tb₂]
  · exact pg
  · have fl := dn_le ((lval k l^2-1)*(dval k b-1)^2*(a-rootHi l))
    have c₁ : 0≤(lval k l:ℝ)^2-1 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hz₁]
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hrr.2 (a:ℝ)) (mul_nonneg c₁ (sq_nonneg ((dval k b:ℝ)-1))))
    unfold gamma;exact_mod_cast fl
  · have c₁ := (iterate_bounds k 3 t t₀ tu.le).1
    have c₂ := (iterate_bounds k 3 b b₀ (bt.trans tu.le)).1
    have c₃ := (iterate_bounds k 3 a (lp.le.trans (lh.trans ha)) (ab.trans (bt.trans tu.le))).2
    have mm := mul_le_mul_of_nonneg_left (sub_le_sub c₂ c₃) pg.le
    have nn := mul_le_mul_of_nonneg_left (sub_le_sub_left c₁ 1) (show 0≤2*((k+1:ℕ):ℝ)+2 by positivity)
    exact nn.trans_lt ((show (2*((k+1:ℕ):ℝ)+2)*(1-(((lowerU k)^[3] t:ℚ):ℝ)) <
      (gamma k l a b:ℝ)*((((lowerU k)^[3] b:ℚ):ℝ)-(((upperU k)^[3] a:ℚ):ℝ)) by exact_mod_cast base).trans_le mm)

end MinimaxFinite

namespace MinimaxFinite
open MinimaxArity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands4 : HasBands 3 :=
  finite_sound 3 (72449195/100000000) (73475389/100000000) (74912061/100000000) (81245145/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands5 : HasBands 4 :=
  finite_sound 4 (75487766/100000000) (76171667/100000000) (77129129/100000000) (82326779/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands6 : HasBands 5 :=
  finite_sound 5 (77808959/100000000) (78294010/100000000) (78973082/100000000) (83352400/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands7 : HasBands 6 :=
  finite_sound 6 (79654435/100000000) (80020955/100000000) (80534083/100000000) (84284162/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands8 : HasBands 7 :=
  finite_sound 7 (81165232/100000000) (81432178/100000000) (81877088/100000000) (85119988/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands9 : HasBands 8 :=
  finite_sound 8 (82430056/100000000) (82636345/100000000) (82980159/100000000) (85868202/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands10 : HasBands 9 :=
  finite_sound 9 (83507904/100000000) (83678426/100000000) (83962629/100000000) (86539403/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands11 : HasBands 10 :=
  finite_sound 10 (84439752/100000000) (84581715/100000000) (84818319/100000000) (87143800/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands12 : HasBands 11 :=
  finite_sound 11 (85255071/100000000) (85373795/100000000) (85571668/100000000) (87690430/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands13 : HasBands 12 :=
  finite_sound 12 (85975667/100000000) (86075178/100000000) (86241031/100000000) (88187038/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands14 : HasBands 13 :=
  finite_sound 13 (86618067/100000000) (86701479/100000000) (86840498/100000000) (88640174/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands15 : HasBands 14 :=
  finite_sound 14 (87195053/100000000) (87271791/100000000) (87399687/100000000) (89055363/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands16 : HasBands 15 :=
  finite_sound 15 (87716686/100000000) (87781208/100000000) (87888744/100000000) (89437265/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands17 : HasBands 16 :=
  finite_sound 16 (88191004/100000000) (88250960/100000000) (88350886/100000000) (89789825/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands18 : HasBands 17 :=
  finite_sound 17 (88624516/100000000) (88674246/100000000) (88773704/100000000) (90116396/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands19 : HasBands 18 :=
  finite_sound 18 (89022556/100000000) (89069715/100000000) (89148312/100000000) (90419841/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands20 : HasBands 19 :=
  finite_sound 19 (89389541/100000000) (89428933/100000000) (89507718/100000000) (90702620/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands21 : HasBands 20 :=
  finite_sound 20 (89729162/100000000) (89766292/100000000) (89840554/100000000) (90966850/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands22 : HasBands 21 :=
  finite_sound 21 (90044532/100000000) (90075728/100000000) (90138119/100000000) (91214372/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands23 : HasBands 22 :=
  finite_sound 22 (90338297/100000000) (90367856/100000000) (90426975/100000000) (91446784/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands24 : HasBands 23 :=
  finite_sound 23 (90612718/100000000) (90640792/100000000) (90696939/100000000) (91665486/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands25 : HasBands 24 :=
  finite_sound 24 (90869746/100000000) (90893125/100000000) (90939883/100000000) (91871709/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands26 : HasBands 25 :=
  finite_sound 25 (91111068/100000000) (91133362/100000000) (91177950/100000000) (92066537/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands27 : HasBands 26 :=
  finite_sound 26 (91338155/100000000) (91359453/100000000) (91402049/100000000) (92250930/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands28 : HasBands 27 :=
  finite_sound 27 (91552295/100000000) (91572676/100000000) (91613437/100000000) (92425742/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands29 : HasBands 28 :=
  finite_sound 28 (91754622/100000000) (91774154/100000000) (91813219/100000000) (92591735/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands30 : HasBands 29 :=
  finite_sound 29 (91946135/100000000) (91962204/100000000) (91994342/100000000) (92749590/100000000) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem bands31 : HasBands 30 :=
  finite_sound 30 (92127722/100000000) (92143166/100000000) (92174054/100000000) (92899917/100000000) (by decide +kernel)

theorem finite_bands (k : ℕ) (lo : 3≤k) (hi : k≤30) : HasBands k := by
  interval_cases k
  · exact bands4
  · exact bands5
  · exact bands6
  · exact bands7
  · exact bands8
  · exact bands9
  · exact bands10
  · exact bands11
  · exact bands12
  · exact bands13
  · exact bands14
  · exact bands15
  · exact bands16
  · exact bands17
  · exact bands18
  · exact bands19
  · exact bands20
  · exact bands21
  · exact bands22
  · exact bands23
  · exact bands24
  · exact bands25
  · exact bands26
  · exact bands27
  · exact bands28
  · exact bands29
  · exact bands30
  · exact bands31
end MinimaxFinite

namespace MinimaxLarge
open Set MinimaxArity

theorem fixed_exists (k : ℕ) : ∃ r : ℝ, 1/2≤r ∧ r<1 ∧ r^(k+1)=1-r := by
  let f := fun z : ℝ => z+z^(k+1)
  obtain ⟨r,hm,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f];fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f 0) (f 1) by constructor <;> simp [f])
  change r+r^(k+1)=1 at he
  have bound := mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=k) hm.1 hm.2) hm.1
  rw [←pow_succ,one_mul] at bound
  refine ⟨r,by linarith,lt_of_le_of_ne hm.2 ?_,by linarith⟩
  rintro rfl
  simp at he

theorem power_step {d : ℝ} (n : ℕ) (hd : 0≤d) (h : d < n) :
    (1-d/n)^n ≤ (1-d/(n+1))^(n+1) := by
  have nn : (0:ℝ)<n := hd.trans_lt h
  have den : 0<((n:ℝ)+1)*(n-d) := mul_pos (by linarith) (sub_pos.mpr h)
  let x := d/(((n:ℝ)+1)*(n-d))
  have xx : 0≤x := div_nonneg hd den.le
  have e : 1-d/((n:ℝ)+1)=(1-d/n)*(1+x) := by
    dsimp [x];field_simp [nn.ne',den.ne',(sub_pos.mpr h).ne',show (n:ℝ)+1≠0 by positivity];ring
  have bern := one_add_mul_le_pow (show -2≤x by linarith) n
  have fac₀ : 0≤1-d/n := sub_nonneg.mpr ((div_le_one nn).mpr h.le)
  have fac₁ : 0≤1-d/((n:ℝ)+1) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have prod : 1≤(1-d/((n:ℝ)+1))*(1+n*x) := by
    have eq : (1-d/((n:ℝ)+1))*(1+n*x)-1 = d^2/(((n:ℝ)+1)^2*(n-d)) := by
      dsimp [x]
      field_simp [show (n:ℝ)+1≠0 by positivity,(sub_pos.mpr h).ne']
      ring
    linarith only [eq,div_nonneg (sq_nonneg d) (mul_nonneg (sq_nonneg ((n:ℝ)+1)) (sub_nonneg.mpr h.le))]
  have mul := prod.trans (mul_le_mul_of_nonneg_left bern fac₁)
  push_cast
  rw [pow_succ]
  nth_rw 1 [e]
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left mul (pow_nonneg fac₀ n)]

theorem fixed_size (c : ℕ) (hc : 32≤c) : (12/5:ℝ)/c ≤ (1-(12/5:ℝ)/c)^c := by
  induction c,hc using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have nn : (32:ℝ)≤n := by exact_mod_cast hn
    have hstep := power_step (d:=12/5) n (by norm_num) (by linarith : (12/5:ℝ)<n)
    push_cast
    apply le_trans _ (ih.trans hstep)
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem lambda_lower (k : ℕ) (hk : 32≤k+1) {r : ℝ} (r₀ : 0<r) (r₁ : r≤1) (hr : r^(k+1)=1-r) :
    12/5 ≤ v k r ∧ (12/5:ℝ)/((k+1:ℕ):ℝ) ≤ 1-r := by
  let c : ℝ := (k+1:ℕ)
  have cc : (32:ℝ)≤c := by dsimp only [c];exact_mod_cast hk
  have cp : 0<c := by linarith
  have test := fixed_size (k+1) hk
  change (12/5:ℝ)/c ≤ (1-(12/5:ℝ)/c)^(k+1) at test
  have xx : 0≤1-(12/5:ℝ)/c := sub_nonneg.mpr ((div_le_one cp).mpr (by linarith))
  have br : (12/5:ℝ)/c ≤ 1-r := by
    by_contra! no
    have ge : 1-(12/5:ℝ)/c ≤ r := by linarith
    have pow := pow_le_pow_left₀ xx ge (k+1)
    linarith only [no,test,pow,hr]
  have prod : v k r * r = c*(1-r) := by
    change c*r^k*r=c*(1-r)
    rw [mul_assoc,←pow_succ,hr]
  have v₀ : 0≤v k r := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg r₀.le _)
  refine ⟨?_,br⟩
  have dl := (div_le_iff₀ cp).mp br
  linarith only [prod,dl,mul_le_mul_of_nonneg_left r₁ v₀]

theorem power_wins (c : ℕ) (hc : 32≤c) :
    (12288:ℝ)*(c:ℝ)^2*(2*c+2)<2^c := by
  induction c,hc using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have nn : (32:ℝ)≤n := by exact_mod_cast hn
    have three : 0≤(n:ℝ)^2-3*n-2 := by nlinarith only [mul_nonneg (show 0≤(n:ℝ)-4 by linarith) (show 0≤(n:ℝ)+1 by positivity),nn]
    push_cast
    rw [pow_succ (2:ℝ) n]
    nlinarith only [mul_nonneg three (show 0≤(n:ℝ)+1 by positivity),ih]

end MinimaxLarge

namespace MinimaxLarge
open Set MinimaxArity

theorem R_speed (k : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : speed k r=(v k r)^2 := by
  simp only [speed,v,hr,sub_sub_cancel,mul_pow]
  ring

theorem stretch (k n : ℕ) {r x : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (x1 : x≤1) :
    B k n x-r ≤ (v k r)^(2*n)*(x-r) := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    have m := B_mem k n h₀ hr ⟨hx,x1⟩
    have s := (U_secants k h₀ hr le_rfl m.1 m.2).2
    rw [U_r hr,R_speed k hr] at s
    rw [U_step,show 2*(n+1)=2+2*n by omega,pow_add]
    exact s.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih (sq_nonneg (v k r)))

theorem points (k : ℕ) (hk : 32≤k+1) {r : ℝ} (r₀ : 0<r) (r₁ : r<1) (hr : r^(k+1)=1-r) :
    ∃ t : ℝ, r≤t ∧ t<1 ∧ v k r/2 ≤ speed k (U k t) ∧ t<U k t ∧
      U k t-t≤U k (U k t)-U k t ∧ 1-B k 3 t ≤ (1/2:ℝ)^(k+1) := by
  let c : ℝ := (k+1:ℕ)
  let target : ℝ := 1-1/(2*c)
  obtain ⟨lam,sz⟩ := lambda_lower k hk r₀ r₁.le hr
  change (12/5:ℝ)/c ≤ 1-r at sz
  have cc : (32:ℝ)≤c := by dsimp only [c];exact_mod_cast hk
  have cp : 0<c := by linarith
  have rt : r<target := by
    dsimp only [target]
    have h : (1:ℝ)/(2*c)<(12/5)/c := by
      rw [div_mul_eq_div_div];exact div_lt_div_of_pos_right (by norm_num) cp
    linarith only [h,sz]
  have t1 : target<1 := sub_lt_self _ (by positivity)
  have surj (x : ℝ) (hx : x∈Icc r 1) : ∃ y ∈ Icc r 1, U k y=x := by
    apply intermediate_value_Icc r₁.le (U_cont k).continuousOn
    simpa only [U_r hr,U_one] using hx
  obtain ⟨y,hy,ey⟩ := surj target ⟨rt.le,t1.le⟩
  obtain ⟨t,ht,et⟩ := surj y hy
  have yt : y<1 := lt_of_le_of_ne hy.2 (by rintro rfl; rw [U_one] at ey;linarith)
  have tu : t<1 := lt_of_le_of_ne ht.2 (by rintro rfl;rw [U_one] at et;linarith)
  have rr : r<t := lt_of_le_of_ne ht.1 (by rintro rfl;rw [U_r hr] at et;rw [←et,U_r hr] at ey;linarith)
  have yp := r₀.le.trans hy.1
  have yp' : y^(k+1)<1 := pow_lt_one₀ yp yt (Nat.succ_ne_zero k)
  have fl : (1-y^(k+1))^(k+1) = 1/(2*c) := by change 1-_=1-_ at ey;linarith only [ey]
  have vel : speed k y*(1-y^(k+1)) = c*y^k/2 := by
    unfold speed
    rw [mul_pow]
    change c^2*(y^k*(1-y^(k+1))^k)*(1-y^(k+1))=c*y^k/2
    calc
      _ = c^2*y^k*(1-y^(k+1))^(k+1) := by rw [pow_succ (1-y^(k+1)) k];ring
      _ = _ := by rw [fl];field_simp <;> ring
  have sy : 0 ≤ speed k y := mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg yp (sub_nonneg.mpr yp'.le)) _)
  have vs := v_le k r₀.le hy.1
  change v k r≤c*y^k at vs
  have d : v k r/2 ≤ speed k y := by
    have bound := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (pow_nonneg yp (k+1))) sy
    linarith only [bound,vel,vs]
  have ty : t≤y := et ▸ U_above k r₀.le hr ht.1 ht.2
  have ds := d.trans (speed_dec k r₀.le hr ht.1 ty hy.2)
  have inc := (U_secants k r₀.le hr le_rfl ht.1 ht.2).1
  rw [U_r hr] at inc
  have htU : t<U k t := by
    have pos := mul_pos (show 0 < speed k t-1 by linarith only [ds,lam]) (sub_pos.mpr rr)
    linarith only [inc,pos]
  have hq := delta_lower k r₀.le hr ht.1 le_rfl ht.2 (show 1≤v k r/2 by linarith only [lam]) (et ▸ d)
  refine ⟨t,ht.1,tu,et ▸ d,htU,?_,?_⟩
  · linarith only [hq,mul_nonneg (sq_nonneg (v k r/2-1)) (sub_nonneg.mpr ht.1)]
  · change 1-U k (U k (U k t)) ≤ _
    rw [et,ey]
    have tp : 0≤target := r₀.le.trans rt.le
    have bern := one_add_mul_sub_le_pow (show -1≤target by linarith) (k+1)
    change 1+c*(target-1) ≤ target^(k+1) at bern
    have ex : 1+c*(target-1) = 1/2 := by dsimp [target];field_simp <;> ring
    rw [ex] at bern
    have bound := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (n:=k+1) tp t1.le)) (show 1-target^(k+1)≤1/2 by linarith only [bern]) (k+1)
    simpa [U] using bound

end MinimaxLarge

namespace MinimaxLarge

theorem mass {c l p : ℝ} (cp : 0<c) (hl : 12/5≤l) (hp : l/(4*c)≤p) :
    1/(12288*c^2) ≤ (l^2-1)*(l/2-1)^2*(p/(2*l^6))*(p/2) := by
  have lp : 0<l := by linarith
  have pp : 0<p := (div_pos lp (by positivity)).trans_le hp
  have h₁ : 3/4*l^2≤l^2-1 := by nlinarith only [sq_nonneg (l-2),hl]
  have h₂ : (l/12)^2≤(l/2-1)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hl]) 2
  have h₃ := mul_le_mul h₁ h₂ (sq_nonneg _) (show 0≤l^2-1 by linarith only [h₁, sq_nonneg l])
  have den : 0<2*l^6 := by positivity
  have h₄ := mul_le_mul h₃ (div_le_div_of_nonneg_right hp den.le) (div_nonneg (by positivity) den.le)
    (mul_nonneg (show 0≤l^2-1 by linarith only [h₁,sq_nonneg l]) (sq_nonneg _))
  have h₅ := mul_le_mul h₄ (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤2)) (by positivity)
    (mul_nonneg (mul_nonneg (show 0≤l^2-1 by linarith only [h₁,sq_nonneg l]) (sq_nonneg _)) (div_nonneg pp.le den.le))
  apply le_trans _ h₅
  apply le_of_eq
  field_simp
  ring

theorem tail_small (c : ℕ) (hc : 32≤c) :
    (2*(c:ℝ)+2)*(1/2:ℝ)^c < 1/(12288*(c:ℝ)^2) ∧ (1/2:ℝ)^c ≤ 1/(c:ℝ) := by
  have cc : (32:ℝ)≤c := by exact_mod_cast hc
  have cp : 0<(c:ℝ) := by linarith
  have p := power_wins c hc
  rw [div_pow,one_pow]
  constructor
  · rw [mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [p]
  · apply one_div_le_one_div_of_le cp
    have b := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤1) c
    norm_num at b
    linarith only [b]

end MinimaxLarge

namespace MinimaxLarge
open Set MinimaxArity

theorem large_bands (k : ℕ) (hk : 32≤k+1) : HasBands k := by
  obtain ⟨r,half,r1,hr⟩ := fixed_exists k
  have r₀ : 0<r := by linarith
  let c : ℝ := (k+1:ℕ)
  let L := v k r
  have cp : 0<c := by dsimp [c];positivity
  obtain ⟨lamLower,size⟩ := lambda_lower k hk r₀ r1.le hr
  change 12/5≤L at lamLower
  change (12/5:ℝ)/c≤1-r at size
  have lp : 0<L := by linarith
  obtain ⟨t,rt,t1,ds,tU,qt,tail⟩ := points k hk r₀ r1 hr
  have ⟨tiny,coarse⟩ := tail_small (k+1) hk
  let p := B k 3 t-r
  have half_gap : (1-r)/2 ≤ p := by
    have e : (1:ℝ)/c ≤ ((12/5:ℝ)/c)/2 := by field_simp;norm_num
    change (1/2:ℝ)^(k+1) ≤ 1/c at coarse
    dsimp only [p]
    linarith only [tail,coarse,e,size]
  have prod : L*r=c*(1-r) := by
    change c*r^k*r=c*(1-r)
    rw [mul_assoc,←pow_succ,hr]
  have lower : L/(4*c) ≤ p := by
    apply le_trans _ half_gap
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [prod,mul_le_mul_of_nonneg_left half lp.le]
  have pp : 0<p := (div_pos lp (by positivity)).trans_le lower
  let a := r+p/(2*L^6)
  have den : 0<2*L^6 := by positivity
  have ra : r≤a := le_add_of_nonneg_right (div_nonneg pp.le den.le)
  have at' : a≤t := by
    have lip : p ≤ L^6*(t-r) := stretch k 3 r₀.le hr rt t1.le
    have est : p/(2*L^6) ≤ t-r := (div_le_iff₀ den).mpr (by linarith only [lip,mul_nonneg (pow_nonneg lp.le 6) (sub_nonneg.mpr rt)])
    dsimp only [a]
    linarith only [est]
  have width : p/2 ≤ B k 3 t-B k 3 a := by
    have lip : B k 3 a-r ≤ L^6*(a-r) := stretch k 3 r₀.le hr ra (at'.trans t1.le)
    have e : L^6*(a-r)=p/2 := by dsimp [a];field_simp <;> ring
    rw [e] at lip
    dsimp only [p] at *
    linarith only [lip]
  let g := (L^2-1)*(L/2-1)^2*(p/(2*L^6))
  have gpos : 0<g := by
    have h : 0<L^2-1 := by nlinarith only [sq_nonneg (L-2),lamLower]
    have d : 0<L/2-1 := by linarith
    exact mul_pos (mul_pos h (sq_pos_of_pos d)) (div_pos pp den)
  apply quantitative_bands k r₀ hr ra at' le_rfl t1 (show 1≤L by linarith) (le_refl L)
    (show 1≤L/2 by linarith) ds tU qt gpos
  · dsimp only [g,a];rw [add_sub_cancel_left]
  · have m : 1/(12288*c^2)≤g*(p/2) := mass cp lamLower lower
    have β : 0≤2*c+2 := by positivity
    exact (mul_le_mul_of_nonneg_left tail β).trans_lt (tiny.trans_le (m.trans (mul_le_mul_of_nonneg_left width gpos.le)))

end MinimaxLarge

private theorem positive_depths : type_of% @OMA.S_mo_89219.main := by
  intro c n hc hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  by_cases binary : k=1
  · subst k; exact MinimaxBinary.binary_gap n hn
  have bands : MinimaxArity.HasBands k := by
    by_cases ternary : k=2
    · subst k; exact MinimaxTernary.ternary_bands
    by_cases small : k≤30
    · exact MinimaxFinite.finite_bands k (by omega) small
    · exact MinimaxLarge.large_bands k (by omega)
  linarith only [MinimaxArity.bands_gap k n hn bands]

namespace MiniFirst
open Set MeasureTheory Finset OMA.S_mo_89219
open scoped Interval

private def F {K : Type*} [Ring K] (c : ℕ) (x : K) := (1-(1-x)^c)^c

private theorem continuousF (c : ℕ) : Continuous (F (K:=ℝ) c) := by unfold F;fun_prop
private theorem unit {x : ℝ} (c : ℕ) (hx : x∈Icc (0:ℝ) 1) : F c x∈Icc (0:ℝ) 1 := by
  have p := pow_le_one₀ (sub_nonneg.mpr hx.2) (show 1-x≤1 by linarith [hx.1]) (n:=c)
  have q := pow_nonneg (sub_nonneg.mpr hx.2) c
  exact ⟨pow_nonneg (sub_nonneg.mpr p) c,pow_le_one₀ (sub_nonneg.mpr p) (by linarith)⟩

private theorem mono (c : ℕ) : MonotoneOn (F (K:=ℝ) c) (Icc 0 1) := by
  intro x hx y hy xy
  have cd := pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (show 1-y≤1-x by linarith) c
  have bx := pow_le_one₀ (sub_nonneg.mpr hx.2) (show 1-x≤1 by linarith [hx.1]) (n:=c)
  exact pow_le_pow_left₀ (sub_nonneg.mpr bx) (sub_le_sub_left cd 1) c

private theorem grid (f : ℝ → ℝ) (cont : Continuous f) (ord : MonotoneOn f (Icc 0 1))
    (N : ℕ) (pos : 0<N) :
    (∑ i ∈ range N,f (i/N))/N ≤ ∫ x in (0:ℝ)..1,f x ∧
    (∫ x in (0:ℝ)..1,f x)≤(∑ i ∈ range N,f ((i+1)/N))/N := by
  let A (i : ℕ) : ℝ := i/N
  have np : (0:ℝ)<N := by exact_mod_cast pos
  have e0 : A 0=0 := by simp [A]
  have eN : A N=1 := by simp [A,np.ne']
  have len (i : ℕ) : A (i+1)-A i=1/N := by simp [A,add_div]
  have seg (i : ℕ) (hi : i<N) : A i≤A (i+1) ∧ Icc (A i) (A (i+1))⊆Icc 0 1 := by
    have lo : 0≤A i := by dsimp [A];positivity
    have h := len i
    have last : A (i+1)≤1 := by
      dsimp [A];apply (div_le_one np).mpr;exact_mod_cast hi
    exact ⟨by linarith [one_div_pos.mpr np],fun _ hx => ⟨lo.trans hx.1,hx.2.trans last⟩⟩
  have eq := intervalIntegral.sum_integral_adjacent_intervals (a:=A) (n:=N)
    (fun i _ => cont.intervalIntegrable (μ:=volume) (A i) (A (i+1)))
  rw [e0,eN] at eq
  have bounds (i : ℕ) (hi : i<N) :
      f (A i)/N≤∫ x in A i..A (i+1),f x ∧
      (∫ x in A i..A (i+1),f x)≤f (A (i+1))/N := by
    obtain ⟨ord',subset⟩ := seg i hi
    have l := intervalIntegral.integral_mono_on (μ:=volume) ord'
      (continuous_const.intervalIntegrable ..) (cont.intervalIntegrable ..)
      (fun x hx => ord (subset (left_mem_Icc.mpr ord')) (subset hx) hx.1)
    have r := intervalIntegral.integral_mono_on (μ:=volume) ord'
      (cont.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      (fun x hx => ord (subset hx) (subset (right_mem_Icc.mpr ord')) hx.2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,len,one_div,div_eq_mul_inv,mul_one,one_mul,mul_comm] using And.intro l r
  constructor
  · rw [←eq,Finset.sum_div]
    exact Finset.sum_le_sum (fun i hi => (bounds i (mem_range.mp hi)).1)
  · rw [←eq,Finset.sum_div]
    simpa only [A,Nat.cast_add,Nat.cast_one] using Finset.sum_le_sum (s:=range N) (fun i hi => (bounds i (mem_range.mp hi)).2)

private def mesh (c : ℕ) : ℕ := if c=2 then 512 else if c≤4 then 128 else 32
private def certificate (c : ℕ) : Bool :=
  let N := mesh c
  decide ((N:ℚ)/2+(∑ i ∈ range N,F c (F c (((i:ℚ)+1)/N))) <
    2*(∑ i ∈ range N,F c ((i:ℚ)/N)))

private theorem tables : (List.range 13).all (fun i => certificate (i+2))=true := by decide +kernel

private theorem first_small {c : ℕ} (lc : 2≤c) (hc : c<15) :
    (∫ x in (0:ℝ)..1,F c (F c x)) + 1/2 < 2*(∫ x in (0:ℝ)..1,F c x) := by
  have yes := List.all_eq_true.mp tables (c-2) (List.mem_range.mpr (show c-2<13 by omega))
  rw [Nat.sub_add_cancel lc] at yes
  let N := mesh c
  have np : 0<N := by dsimp [N,mesh];split <;> first | decide | (split <;> decide)
  have r : (N:ℚ)/2 + (∑ i ∈ range N,F c (F c (((i:ℚ)+1)/N))) <
       2*(∑ i ∈ range N,F c ((i:ℚ)/N)) := of_decide_eq_true yes
  have real : (N:ℝ)/2 + (∑ i ∈ range N,F c (F c (((i:ℝ)+1)/N))) <
       2*(∑ i ∈ range N,F c ((i:ℝ)/N)) := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr r
    push_cast [F] at h
    exact h
  have lower := (grid _ (continuousF c) (mono c) N np).1
  have upper := (grid _ ((continuousF c).comp (continuousF c))
    (fun x hx y hy xy => mono c (unit c hx) (unit c hy) (mono c hx hy xy)) N np).2
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have l := (div_le_iff₀ nr).mp lower
  have u := (le_div_iff₀ nr).mp upper
  apply lt_of_mul_lt_mul_right (a:=(N:ℝ)) _ nr.le
  dsimp [Function.comp_def] at u
  nlinarith only [real,l,u]

private theorem first_large {c : ℕ} (hc : 15≤c) :
    (∫ x in (0:ℝ)..1,F c (F c x)) + 1/2 < 2*(∫ x in (0:ℝ)..1,F c x) := by
  let a : ℝ := 1/8
  have lo : 0≤a := by norm_num [a]
  have hi : a≤1 := by norm_num [a]
  have sub (x : ℝ) (hx : x∈Icc a 1) : 1-(c:ℝ)*(1-x)^c ≤ F c x := by
    have xp : 0≤x := lo.trans hx.1
    have w := pow_le_one₀ (sub_nonneg.mpr hx.2) (show 1-x≤1 by linarith) (n:=c)
    have b := one_add_mul_le_pow (a:=-((1-x)^c)) (by linarith) c
    simpa [F,sub_eq_add_neg] using b
  have upper : (∫ x in (0:ℝ)..1,F c (F c x))≤1 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
      (((continuousF c).comp (continuousF c)).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      (fun x hx => (unit c (unit c hx)).2)
    simpa using h
  have init : 0≤∫ x in 0..a,F c x  := intervalIntegral.integral_nonneg lo
    (fun x hx => (unit c ⟨hx.1,hx.2.trans hi⟩).1)
  have polynomial : Continuous (fun x : ℝ => (c:ℝ)*(1-x)^c) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ:=volume) hi
    ((continuous_const.sub polynomial).intervalIntegrable ..) ((continuousF c).intervalIntegrable ..) sub
  change (∫ x in a..1,1-(c:ℝ)*(1-x)^c) ≤ _ at h
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..) (polynomial.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at h
  have split := intervalIntegral.integral_add_adjacent_intervals ((continuousF c).intervalIntegrable 0 a)
    ((continuousF c).intervalIntegrable a 1) (μ:=volume)
  have calcPow : (∫ x in a..1,(1-x)^c)=(7/8:ℝ)^(c+1)/(c+1) := by
    rw [intervalIntegral.integral_comp_sub_left (f:=fun x : ℝ => x^c) 1,integral_pow]
    norm_num [a]
  rw [calcPow] at h
  have q := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤7/8) (by norm_num : (7/8:ℝ)≤1) (show 16≤c+1 by omega)
  have cr : 0≤(c:ℝ) := Nat.cast_nonneg _
  have cut : (c:ℝ)*((7/8:ℝ)^(c+1)/(c+1))≤(7/8:ℝ)^(c+1) := by
    rw [←mul_div_assoc];apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [pow_nonneg (by norm_num : (0:ℝ)≤7/8) (c+1)]
  norm_num [a,smul_eq_mul] at h
  norm_num at q
  linarith

private theorem zero (c : ℕ) : integralValue c 0=1/2 := by
  change (∫ x in (0:ℝ)..1,x)=1/2
  rw [integral_id];norm_num

theorem first {c : ℕ} (hc : 2≤c) :
    integralValue c 2-integralValue c 1 < integralValue c 1-integralValue c 0 := by
  rw [zero]
  change (∫ x in (0:ℝ)..1, F c (F c x))-(∫ x in (0:ℝ)..1,F c x) <
    (∫ x in (0:ℝ)..1,F c x) - 1/2
  by_cases small : c<15
  · linarith only [first_small hc small]
  · linarith only [first_large (le_of_not_gt small)]

private theorem interval (c n : ℕ) : integralValue c n ∈ Icc (0:ℝ) 1 := by
  have mem (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : (F c)^[n] x∈Icc (0:ℝ) 1 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply'];exact unit c ih
  have ct := (continuousF c).iterate n
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => (mem x hx).1)
  · have b := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
      (ct.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) (fun x hx => (mem x hx).2)
    change (∫ x in (0:ℝ)..1,(F c)^[n] x)≤1
    simpa using b

/-- An everywhere strictly concave cumulative integral in the unit interval
has positive increments. Since it starts at one half, the nth increment
is bounded above by 1/(2(n+1)). -/
theorem increments {c : ℕ}
    (strict : ∀ n, integralValue c (n+2)-integralValue c (n+1) <
      integralValue c (n+1)-integralValue c n) (n : ℕ) :
    0 < integralValue c (n+1)-integralValue c n ∧
    integralValue c (n+1)-integralValue c n ≤ 1/(2*((n:ℝ)+1)) := by
  let I := integralValue c
  let D := fun j => I (j+1)-I j
  have anti : StrictAnti D := strictAnti_nat_of_succ_lt strict
  have hb (j : ℕ) : I j∈Icc (0:ℝ) 1 := interval c j
  have chord (j k : ℕ) : I (j+k)≤I j+k*D j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have comp := anti.antitone (show j≤j+k by omega)
      change I (j+k+1)-I (j+k)≤D j at comp
      rw [←Nat.add_assoc];push_cast;linarith only [ih,comp]
  constructor
  · by_contra! non
    have neg : D (n+1)<0 := (anti (Nat.lt_succ_self n)).trans_le non
    obtain ⟨k,gt⟩ := exists_nat_gt (I (n+1)/(-D (n+1)))
    have high := (div_lt_iff₀ (by linarith : 0 < -D (n+1))).mp gt
    have low := (hb (n+1+k)).1
    linarith only [low,high,chord (n+1) k]
  · have below (k : ℕ) (cap : k≤n+1) : k*D n≤I k-I 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have v := ih (by omega)
        have m := anti.antitone (show k≤n by omega)
        change D n≤I (k+1)-I k at m
        push_cast;linarith
    have z : I 0=1/2 := zero c
    have v := below (n+1) le_rfl
    rw [z] at v
    push_cast at v
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*((n:ℝ)+1))).mpr
    change D n*(2*((n:ℝ)+1))≤1
    nlinarith only [v,(hb (n+1)).2]

end MiniFirst

/-- Strict discrete concavity includes the increment from the uniform starting law. -/
theorem OMA.minimax_all_depths (c n : ℕ) (hc : 2≤c) :
    OMA.S_mo_89219.integralValue c (n+2)-OMA.S_mo_89219.integralValue c (n+1) <
    OMA.S_mo_89219.integralValue c (n+1)-OMA.S_mo_89219.integralValue c n := by
  cases n with
  | zero => exact MiniFirst.first hc
  | succ n => exact positive_depths c (n+1) hc (by omega)

/-- Every increment is strictly positive and tends to zero with an explicit bound. -/
theorem OMA.minimax_increment_bounds (c n : ℕ) (hc : 2≤c) :
    0 < OMA.S_mo_89219.integralValue c (n+1)-OMA.S_mo_89219.integralValue c n ∧
    OMA.S_mo_89219.integralValue c (n+1)-OMA.S_mo_89219.integralValue c n ≤ 1/(2*((n:ℝ)+1)) :=
  MiniFirst.increments (fun i => OMA.minimax_all_depths c i hc) n

namespace MiniLimit
open MinimaxArity Set Real MeasureTheory Filter OMA.S_mo_89219
open scoped Topology

private theorem above {k : ℕ} (hk : 0<k) {x r : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r)
    (rx : r<x) (x1 : x<1) : x<U k x := by
  by_contra! bad
  have eq := le_antisymm bad (U_above k hr₀ hr rx.le x1.le)
  have identity (z : ℝ) (hz : z∈Icc x 1) : U k z=z := by
    have zbig := rx.trans_le hz.1
    have h := (U_concave k hr₀ hr).antitoneOn_slope_gt
      (show r∈Icc r 1 from ⟨le_rfl,(rx.trans x1).le⟩)
      (show x∈{y∈Icc r 1 | r<y} from ⟨⟨rx.le,x1.le⟩,rx⟩)
      (show z∈{y∈Icc r 1 | r<y} from ⟨⟨zbig.le,hz.2⟩,zbig⟩) hz.1
    simp only [slope_def_field,U_r hr,eq,div_self (sub_ne_zero.mpr rx.ne')] at h
    have le := (div_le_iff₀ (sub_pos.mpr zbig)).mp h
    exact le_antisymm (by linarith) (U_above k hr₀ hr zbig.le hz.2)
  have ud := uniqueDiffOn_Icc x1 1 (right_mem_Icc.mpr x1.le)
  have slope := ((hasDerivWithinAt_id (1:ℝ) (Icc x 1)).congr identity (U_one k)).derivWithin ud
  have actual := (U_deriv k 1).hasDerivWithinAt.derivWithin ud
  rw [slope] at actual
  simp [speed,show k≠0 by omega] at actual

private theorem iterate_limit {k : ℕ} (hk : 0<k) {r z : ℝ} (r₀ : 0≤r)
    (root : r^(k+1)=1-r) (rz : r<z) (z1 : z≤1) : Tendsto (fun n => B k n z) atTop (𝓝 1) := by
  let b := fun n => B k n z
  have mem (n : ℕ) : b n∈Icc r 1 := B_mem k n r₀ root ⟨rz.le,z1⟩
  have inc : Monotone b := monotone_nat_of_le_succ (fun n => by
    change B k n z≤B k (n+1) z
    rw [U_step]
    exact U_above k r₀ root (mem n).1 (mem n).2)
  have bd : BddAbove (range b) := ⟨1,by rintro x ⟨n,rfl⟩;exact (mem n).2⟩
  let t := ⨆ n,b n
  have lim : Tendsto b atTop (𝓝 t) := tendsto_atTop_ciSup inc bd
  have fixed : U k t=t := isFixedPt_of_tendsto_iterate (f:=U k) (x:=z) lim (U_cont k).continuousAt
  have lo : r<t := rz.trans_le (le_ciSup bd 0 : b 0≤t)
  have hi : t≤1 := ciSup_le (fun n => (mem n).2)
  obtain eq|lt := eq_or_lt_of_le hi
  · rwa [eq] at lim
  · exact False.elim ((above hk r₀ root lo lt).ne fixed.symm)

theorem limit_integral {k : ℕ} (hk : 0<k) {r : ℝ} (r₀ : 0≤r) (r1 : r<1)
    (root : r^(k+1)=1-r) : Tendsto (integralValue (k+1)) atTop (𝓝 r) := by
  let μ := volume.restrict (Ioc r 1)
  have typ : ∀ᵐ x ∂μ, x∈Ioc r 1 := ae_restrict_mem measurableSet_Ioc
  have major (n : ℕ) : ∀ᵐ x ∂μ, ‖density k n x‖≤(k+2:ℕ) := by
    filter_upwards [typ] with x hx
    have h := B_mem k n r₀ root ⟨hx.1.le,hx.2⟩
    have bx := pow_le_one₀ (r₀.trans h.1) h.2 (n:=k+1)
    have vx := pow_le_one₀ (r₀.trans hx.1.le) hx.2 (n:=k)
    have nn := pow_nonneg (r₀.trans h.1) (k+1)
    have nx := pow_nonneg (r₀.trans hx.1.le) k
    have prod := mul_le_mul vx bx nn (by norm_num : (0:ℝ)≤1)
    have low : 0≤v k x*(B k n x)^(k+1) := by dsimp [v];positivity
    have vhi := mul_le_mul_of_nonneg_left prod (by positivity : (0:ℝ)≤(k+1:ℕ))
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤density k n x by dsimp [density];linarith [h.2])]
    dsimp [density,v] at *
    push_cast at *
    nlinarith only [vhi,h.1,r₀]
  have point : ∀ᵐ x ∂μ, Tendsto (fun n => density k n x) atTop (𝓝 (v k x)) := by
    filter_upwards [typ] with x hx
    have converge := iterate_limit hk r₀ root hx.1 hx.2
    simpa only [density,one_pow,mul_one,add_sub_cancel_right] using
      (((tendsto_const_nhds (x:=v k x)).mul (converge.pow (k+1))).add (tendsto_const_nhds (x:=(1:ℝ)))).sub converge
  have limit := tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ => ((k+2:ℕ):ℝ))
    (fun n => (density_cont k n).aestronglyMeasurable) (integrableOn_const (s:=Ioc r 1) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) major point
  have value : (∫ x in r..1, v k x)=r := by
    unfold v
    rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,root]
    push_cast
    field_simp
    ring
  dsimp only [μ] at limit
  simp_rw [←intervalIntegral.integral_of_le r1.le] at limit
  rw [value] at limit
  have e : integralValue (k+1) = (fun n => ∫ x in r..1,density k n x) := funext (fun n => folded k n root)
  rwa [e]

theorem laws {k : ℕ} (hk : 0<k) {r : ℝ} (r₀ : 0≤r) (r1 : r<1) (hr : r^(k+1)=1-r) :
    (∀ x∈Ico (0:ℝ) (1-r), Tendsto (fun n => distribution (k+1) n x) atTop (𝓝 0)) ∧
    (∀ x∈Ioc (1-r) (1:ℝ), Tendsto (fun n => distribution (k+1) n x) atTop (𝓝 1)) ∧
    (∀ n, distribution (k+1) n (1-r)=1-r) := by
  refine ⟨?_,?_,fun n => by rw [(two_coords k n r).2,B_r k n hr]⟩
  · intro x hx
    obtain ⟨x₀,xr⟩ := hx
    have lim := iterate_limit hk r₀ hr (show r<1-x by linarith) (show 1-x≤1 by linarith)
    have exact' (n : ℕ) : distribution (k+1) n x=1-B k n (1-x) := by
      convert (two_coords k n (1-x)).2 using 2 <;> ring
    simp_rw [exact']
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  · intro x hx
    have target : x∈Icc (r^(k+1)) ((1:ℝ)^(k+1)) := by rw [hr,one_pow];exact ⟨hx.1.le,hx.2⟩
    obtain ⟨z,mem,eq⟩ := intermediate_value_Icc r1.le
      (show ContinuousOn (fun z : ℝ => z^(k+1)) _ from (continuous_id.pow _).continuousOn) target
    have rz : r<z := lt_of_le_of_ne mem.1 (by
      rintro rfl
      change r^(k+1)=x at eq
      linarith [hr,hx.1])
    change z^(k+1)=x at eq
    rw [←eq]
    simp_rw [(two_coords k _ z).1]
    simpa using (iterate_limit hk r₀ hr rz mem.2).pow (k+1)

/-- The limiting minimax integral and the threshold in the distribution
function are determined by the unique unit-interval root of r+r^c=1. -/
theorem law_limit (c : ℕ) (hc : 2≤c) :
    ∃ r : ℝ, r∈Icc (0:ℝ) 1 ∧ r^c=1-r ∧
    (∀ z∈Icc (0:ℝ) 1, z^c=1-z → z=r) ∧
    Tendsto (integralValue c) atTop (𝓝 r) ∧
    (∀ x∈Ico (0:ℝ) (1-r), Tendsto (fun n => distribution c n x) atTop (𝓝 0)) ∧
    (∀ x∈Ioc (1-r) (1:ℝ), Tendsto (fun n => distribution c n x) atTop (𝓝 1)) ∧
    (∀ n, distribution c n (1-r)=1-r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  obtain ⟨r,half,one,hr⟩ := MinimaxLarge.fixed_exists k
  have r₀ : 0≤r := by linarith
  refine ⟨r,⟨r₀,one.le⟩,hr,?_,limit_integral (by omega) r₀ one hr,laws (by omega) r₀ one hr⟩
  intro z hz h
  change z^(k+1)=1-z at h
  rcases lt_trichotomy z r with small|same|big
  · have := pow_le_pow_left₀ hz.1 small.le (k+1)
    linarith
  · exact same
  · have := pow_le_pow_left₀ r₀ big.le (k+1)
    linarith

end MiniLimit

namespace MiniTails
open Set Filter OMA.S_mo_89219
open scoped Topology

private def F (c : ℕ) (x : ℝ) := (1-(1-x)^c)^c

private theorem inner (c : ℕ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    1-(1-x)^c∈Icc (0:ℝ) 1 := by
  have l : 0≤1-x := by linarith [hx.2]
  have h := pow_le_one₀ l (by linarith [hx.1] : 1-x≤1) (n:=c)
  exact ⟨by linarith,by linarith [pow_nonneg l c]⟩

private theorem stage (c : ℕ) (n : ℕ) :
    MapsTo (distribution c n) (Icc (0:ℝ) 1) (Icc 0 1) ∧
    MonotoneOn (distribution c n) (Icc (0:ℝ) 1) := by
  induction n with
  | zero => exact ⟨fun _ h => h,fun _ _ _ _ h => h⟩
  | succ n ih =>
    have step (x : ℝ) : distribution c (n+1) x=F c (distribution c n x) :=
      Function.iterate_succ_apply' _ _ _
    constructor
    · intro x hx
      rw [step]
      have h := inner c (ih.1 hx)
      exact ⟨pow_nonneg h.1 c,pow_le_one₀ h.1 h.2⟩
    · intro x hx y hy le
      rw [step,step]
      apply pow_le_pow_left₀ (inner c (ih.1 hx)).1
      apply sub_le_sub_left
      exact pow_le_pow_left₀ (sub_nonneg.mpr (ih.1 hy).2) (sub_le_sub_left (ih.2 hx hy le) _) _

private theorem sandwich {c : ℕ} (hc : 2≤c) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    x^c ≤ F c x ∧ (c:ℝ)^2 * F c x ≤ ((c:ℝ)^2*x)^c ∧
    (1-x)^c ≤ 1-F c x ∧ (c:ℝ)^2*(1-F c x) ≤ ((c:ℝ)^2*(1-x))^c := by
  have cc : 1≤(c:ℝ) := by exact_mod_cast (by omega : 1≤c)
  have pos : 0≤(c:ℝ) := by positivity
  have powlow {t : ℝ} (h : t∈Icc (0:ℝ) 1) : t^c≤t := by
    simpa using pow_le_pow_of_le_one h.1 h.2 (show 1≤c by omega)
  have bern {t : ℝ} (h : t∈Icc (0:ℝ) 1) : 1-(1-t)^c ≤ c*t := by
    have b := one_add_mul_le_pow (by linarith [h.2] : -2≤-t) c
    rw [←sub_eq_add_neg] at b
    linarith
  have u := inner c hx
  have v : 1-x∈Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have cs : (c:ℝ)^2≤(c:ℝ)^c := pow_le_pow_right₀ cc hc
  have c1 : (c:ℝ)≤(c:ℝ)^c := by simpa using pow_le_pow_right₀ cc (show 1≤c by omega)
  have mult (y : ℝ) (hy : 0≤y) : (c:ℝ)^2*(c^c*y^c)≤((c:ℝ)^2*y)^c := by
    rw [mul_pow, sq (c:ℝ), mul_pow]
    exact (by nlinarith only [mul_le_mul_of_nonneg_right cs (mul_nonneg (pow_nonneg pos c) (pow_nonneg hy c))] :
      (c:ℝ)*c*(↑c^c*y^c) ≤ c^c*c^c*y^c)
  refine ⟨pow_le_pow_left₀ hx.1 (by linarith [powlow v]) _,?_,by dsimp [F];linarith [powlow u],?_⟩
  · apply le_trans _ (mult x hx.1)
    rw [←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.1 (bern hx) _) (sq_nonneg _)
  · apply le_trans _ (mult (1-x) v.1)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have b := bern (show (1-x)^c∈Icc (0:ℝ) 1 from ⟨pow_nonneg v.1 _,pow_le_one₀ v.1 v.2⟩)
    exact b.trans (mul_le_mul_of_nonneg_right c1 (pow_nonneg v.1 c))

private theorem amplify {c : ℕ} {e : ℕ → ℝ} (non : ∀ n,0≤e n)
    (step : ∀ n,e n^c ≤ e (n+1) ∧ (c:ℝ)^2*e (n+1) ≤ ((c:ℝ)^2*e n)^c)
    (N j : ℕ) : (e N)^(c^j) ≤ e (N+j) ∧ (c:ℝ)^2*e (N+j) ≤ ((c:ℝ)^2*e N)^(c^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul, Nat.add_succ]
    exact ⟨(pow_le_pow_left₀ (pow_nonneg (non N) _) ih.1 c).trans (step _).1,
      (step _).2.trans (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (non _)) ih.2 c)⟩

/-- Two-sided bounds for both tails after any number of additional minimax rounds. -/
theorem tails {c : ℕ} (hc : 2≤c) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (N j : ℕ) :
    let D := fun n => distribution c n x
    D N^(c^j) ≤ D (N+j) ∧ (c:ℝ)^2*D (N+j)≤((c:ℝ)^2*D N)^(c^j) ∧
    (1-D N)^(c^j) ≤ 1-D (N+j) ∧ (c:ℝ)^2*(1-D (N+j))≤((c:ℝ)^2*(1-D N))^(c^j) := by
  intro D
  have h (n : ℕ) := (stage c n).1 hx
  have s (n : ℕ) := sandwich hc (h n)
  have lo := amplify (e:=D) (fun n => (h n).1) (fun n => by
    rw [show D (n+1)=F c (D n) from Function.iterate_succ_apply' _ _ _]
    exact ⟨(s n).1,(s n).2.1⟩) N j
  have hi := amplify (e:=fun n=>1-D n) (fun n => sub_nonneg.mpr (h n).2) (fun n => by
    have eq : D (n+1)=F c (D n) := Function.iterate_succ_apply' _ _ _
    rw [eq];exact (s n).2.2) N j
  exact ⟨lo.1,lo.2,hi⟩

/-- Outside every fixed interval containing the threshold in its interior,
both tails converge uniformly at a doubly exponential rate in the depth. -/
theorem uniform_tails (c : ℕ) (hc : 2≤c) {r a b : ℝ} (hr : r∈Icc (0:ℝ) 1)
    (root : r^c=1-r) (ha : a∈Ico (0:ℝ) (1-r)) (hb : b∈Ioc (1-r) (1:ℝ)) :
    ∃ N : ℕ, ∀ j : ℕ,
      (∀ x∈Icc (0:ℝ) a, (c:ℝ)^2*distribution c (N+j) x≤(1/2:ℝ)^(c^j)) ∧
      (∀ x∈Icc b (1:ℝ), (c:ℝ)^2*(1-distribution c (N+j) x)≤(1/2:ℝ)^(c^j)) := by
  obtain ⟨s,_,_,uniq,_,low,high,_⟩ := MiniLimit.law_limit c hc
  obtain rfl := uniq r hr root
  have alo : a∈Icc (0:ℝ) 1 := ⟨ha.1,by linarith [ha.2,hr.1]⟩
  have bhi : b∈Icc (0:ℝ) 1 := ⟨by linarith [hb.1,hr.2],hb.2⟩
  have e := (tendsto_const_nhds (x:=(c:ℝ)^2)).mul (low a ha)
  have f := (tendsto_const_nhds (x:=(c:ℝ)^2)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (high b hb))
  simp only [sub_self,mul_zero] at e f
  obtain ⟨N,hN⟩ := ((e.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).and
    (f.eventually_lt_const (by norm_num : (0:ℝ)<1/2))).exists
  refine ⟨N,?_⟩
  intro j
  constructor
  · intro x hx
    have mon := (stage c (N+j)).2 (show x∈Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans alo.2⟩) alo hx.2
    exact ((mul_le_mul_of_nonneg_left mon (sq_nonneg _)).trans (tails hc alo N j).2.1).trans
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ((stage c N).1 alo).1) hN.1.le _)
  · intro x hx
    have mon := (stage c (N+j)).2 bhi (show x∈Icc (0:ℝ) 1 from ⟨bhi.1.trans hx.1,hx.2⟩) hx.1
    exact ((mul_le_mul_of_nonneg_left (sub_le_sub_left mon 1) (sq_nonneg _)).trans (tails hc bhi N j).2.2.2).trans
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((stage c N).1 bhi).2)) hN.2.le _)

/-- The normalized roots of either tail converge to a base whose powers
approximate that tail, at every depth, within the same factor c². -/
private theorem rate {c : ℕ} (hc : 2≤c) (e : ℕ→ℝ) (unit : ∀ n,e n∈Icc (0:ℝ) 1)
    (step : ∀ n,e n^c ≤ e (n+1) ∧ (c:ℝ)^2*e (n+1) ≤ ((c:ℝ)^2*e n)^c) :
    ∃ q∈Icc (0:ℝ) 1, Tendsto (fun n=> (e n)^(((c^n:ℕ):ℝ)⁻¹)) atTop (𝓝 q) ∧
      ∀ n, e n≤q^(c^n) ∧ q^(c^n)≤(c:ℝ)^2*e n := by
  let K := (c:ℝ)^2
  let lo := fun n : ℕ => (e n)^(((c^n:ℕ):ℝ)⁻¹)
  let hi := fun n : ℕ => (K*e n)^(((c^n:ℕ):ℝ)⁻¹)
  have Kn : 0≤K := sq_nonneg _
  have one : 1≤K := by
    have h : 1≤(c:ℝ) := by exact_mod_cast (show 1≤c by omega)
    exact one_le_pow₀ h
  have expne (n : ℕ) : c^n≠0 := pow_ne_zero _ (by omega)
  have lp (n : ℕ) : lo n^(c^n)=e n := Real.rpow_inv_natCast_pow (unit n).1 (expne n)
  have up (n : ℕ) : hi n^(c^n)=K*e n := Real.rpow_inv_natCast_pow (mul_nonneg Kn (unit n).1) (expne n)
  have ln (n : ℕ) : 0≤lo n := Real.rpow_nonneg (unit n).1 _
  have un (n : ℕ) : 0≤hi n := Real.rpow_nonneg (mul_nonneg Kn (unit n).1) _
  have inc : Monotone lo := monotone_nat_of_le_succ (fun n => by
    apply le_of_pow_le_pow_left₀ (expne (n+1)) (ln _)
    rw [lp,pow_succ,pow_mul,lp];exact (step n).1)
  have dec : Antitone hi := antitone_nat_of_succ_le (fun n => by
    apply le_of_pow_le_pow_left₀ (expne (n+1)) (un _)
    rw [up,pow_succ,pow_mul,up];exact (step n).2)
  have lh (n : ℕ) : lo n≤hi n := by
    apply le_of_pow_le_pow_left₀ (expne n) (un _)
    rw [lp,up];exact le_mul_of_one_le_left (unit n).1 one
  have bound (n : ℕ) : lo n≤1 := by
    apply le_of_pow_le_pow_left₀ (expne n) zero_le_one
    rw [lp,one_pow];exact (unit n).2
  have bd : BddAbove (range lo) := ⟨1,by rintro x ⟨n,rfl⟩;exact bound n⟩
  let q := ⨆ n,lo n
  have le (n : ℕ) : lo n≤q := le_ciSup bd n
  have qn := (ln 0).trans (le 0)
  refine ⟨q,⟨qn,ciSup_le bound⟩,tendsto_atTop_ciSup inc bd,fun n => ⟨?_,?_⟩⟩
  · rw [←lp n];exact pow_le_pow_left₀ (ln _) (le _) _
  · have h : q≤hi n := ciSup_le (fun j => (inc (Nat.le_max_left j n)).trans
        ((lh (max j n)).trans (dec (Nat.le_max_right j n))))
    rw [←up n];exact pow_le_pow_left₀ qn h _

/-- Every point strictly inside either basin has a rate base strictly between
zero and one. Its tail lies between q^(c^n)/c² and q^(c^n) at every depth. -/
theorem sharp_tail {c : ℕ} (hc : 2≤c) {r x : ℝ} (hr : r∈Icc (0:ℝ) 1)
    (root : r^c=1-r) (hx : x∈Ioo (0:ℝ) 1) (off : x≠1-r) :
    let e := fun n => if x<1-r then distribution c n x else 1-distribution c n x
    ∃ q∈Ioo (0:ℝ) 1, Tendsto (fun n=> (e n)^(((c^n:ℕ):ℝ)⁻¹)) atTop (𝓝 q) ∧
      ∀ n, e n≤q^(c^n) ∧ q^(c^n)≤(c:ℝ)^2*e n := by
  intro e
  obtain ⟨s,_,_,uniq,_,low,high,_⟩ := MiniLimit.law_limit c hc
  obtain rfl := uniq r hr root
  have mem (n : ℕ) := (stage c n).1 (show x∈Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2.le⟩)
  have split (n : ℕ) := sandwich hc (mem n)
  have nextStep (n : ℕ) : distribution c (n+1) x=F c (distribution c n x) :=
    Function.iterate_succ_apply' _ _ _
  have info : (∀ n,e n∈Icc (0:ℝ) 1) ∧
      (∀ n,e n^c≤e (n+1) ∧ (c:ℝ)^2*e (n+1)≤((c:ℝ)^2*e n)^c) ∧
      0<e 0 ∧ Tendsto e atTop (𝓝 0) := by
    by_cases lt : x<1-r
    · simp only [e,if_pos lt]
      exact ⟨mem,fun n => by rw [nextStep];exact ⟨(split n).1,(split n).2.1⟩,hx.1,low _ ⟨hx.1.le,lt⟩⟩
    · simp only [e,if_neg lt]
      refine ⟨fun n => ⟨sub_nonneg.mpr (mem n).2,by linarith [(mem n).1]⟩,
        fun n => by rw [nextStep];exact (split n).2.2,sub_pos.mpr hx.2,?_⟩
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (high _ ⟨lt_of_le_of_ne (le_of_not_gt lt) off.symm,hx.2.le⟩)
  obtain ⟨q,hq,lim,est⟩ := rate hc e info.1 info.2.1
  have pos : 0<q := by simpa using info.2.2.1.trans_le (est 0).1
  have conv := (tendsto_const_nhds (x:=(c:ℝ)^2)).mul info.2.2.2
  simp only [mul_zero] at conv
  obtain ⟨n,hn⟩ := (conv.eventually_lt_const zero_lt_one).exists
  have lt : q<1 := lt_of_le_of_ne hq.2 (by
    rintro rfl;have eq := (est n).2;rw [one_pow] at eq;exact (not_lt_of_ge eq) hn)
  exact ⟨q,⟨pos,lt⟩,lim,est⟩

end MiniTails

namespace MiniPrefactor
open Set Filter Real OMA.S_mo_89219
open scoped Topology

/-- A bounded sequence reconstructed backwards by a strict contraction
converges whenever its forcing term converges. -/
private theorem backward {b : ℝ} (hb : 1<b) (u d : ℕ→ℝ) {A B : ℝ}
    (bound : ∀ n,|u n|≤B) (eqn : ∀ n,b*u n=d n+u (n+1)) (lim : Tendsto d atTop (𝓝 A)) :
    Tendsto u atTop (𝓝 (A/(b-1))) := by
  let v := A/(b-1)
  have vb : v*(b-1)=A := div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')
  rw [Metric.tendsto_atTop]
  intro ε eps
  have eps' : 0<ε*(b-1)/2 := by positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim _ eps'
  let S := (fun j => |u j-v|) '' Ici N
  have bdd : BddAbove S := ⟨B+|v|,by
    rintro z ⟨j,_,rfl⟩;exact (abs_sub _ _).trans (add_le_add (bound j) (le_refl |v|))⟩
  have ne : S.Nonempty := ⟨_,N,(show N≤N from le_rfl),rfl⟩
  let M := sSup S
  have leM (j : ℕ) (h : N≤j) : |u j-v|≤M := le_csSup bdd ⟨j,h,rfl⟩
  have up : M≤(ε*(b-1)/2+M)/b := by
    apply csSup_le ne
    rintro z ⟨j,h,rfl⟩
    change N≤j at h
    apply (le_div_iff₀ (by linarith : 0<b)).mpr
    have id : (u j-v)*b=(d j-A)+(u (j+1)-v) := by linarith only [eqn j,vb]
    have est := abs_add_le (d j-A) (u (j+1)-v)
    rw [←id,abs_mul,abs_of_pos (by linarith : 0<b)] at est
    exact est.trans (add_le_add (le_of_lt (by simpa [Real.dist_eq] using hN j h)) (leM _ (by omega)))
  have mb := (le_div_iff₀ (by linarith : 0<b)).mp up
  have small : M≤ε/2 := by
    apply le_of_mul_le_mul_right (a:=b-1) _ (by linarith : 0<b-1)
    linarith only [mb]
  exact ⟨N,fun j h => by rw [Real.dist_eq];exact (leM j h).trans_lt (small.trans_lt (by linarith))⟩

private def geom (c : ℕ) (t : ℝ) := ∑ i ∈ Finset.range c,(1-t)^i

private theorem geom_id (c : ℕ) (x : ℝ) : geom c x*x=1-(1-x)^c := by
  simpa [geom] using geom_sum_mul_neg (1-x) c

private theorem geom_zero (c : ℕ) : geom c 0=c := by simp [geom]

private theorem geom_limit (c : ℕ) {e : ℕ→ℝ} (h : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n=>geom c (e n)) atTop (𝓝 (c:ℝ)) := by
  have ct : Continuous (geom c) := by unfold geom;fun_prop
  simpa only [geom_zero,Function.comp_def] using (ct.tendsto 0).comp h

private theorem limit_factor {c : ℕ} (hc : 2≤c) (e : ℕ→ℝ) {q A : ℝ}
    (qn : 0<q) (pos : ∀ n,0<e n) (Ap : 0<A)
    (est : ∀ n,e n≤q^(c^n) ∧ q^(c^n)≤(c:ℝ)^2*e n)
    (lim : Tendsto (fun n=>e (n+1)/(e n)^c) atTop (𝓝 A)) :
    Tendsto (fun n=>q^(c^n)/e n) atTop (𝓝 (Real.exp (Real.log A/(c-1)))) := by
  let R := fun n => q^(c^n)/e n
  let u := fun n => log (R n)
  let d := fun n => log (e (n+1)/(e n)^c)
  have cc : 1<(c:ℝ) := by exact_mod_cast (show 1<c by omega)
  have lo (n : ℕ) : 1≤R n := (one_le_div (pos n)).mpr (est n).1
  have hi (n : ℕ) : R n≤(c:ℝ)^2 := (div_le_iff₀ (pos n)).mpr (est n).2
  have bounded (n : ℕ) : |u n|≤log ((c:ℝ)^2) := by
    rw [abs_of_nonneg (log_nonneg (lo n))]
    exact log_le_log (zero_lt_one.trans_le (lo n)) (hi n)
  have eqn (n : ℕ) : (c:ℝ)*u n=d n+u (n+1) := by
    simp only [u,R,d,log_div (pow_pos qn _).ne' (pos _).ne',
      log_div (pos _).ne' (pow_pos (pos _) _).ne',log_pow,pow_succ,Nat.cast_mul]
    ring
  have conv := backward cc u d bounded eqn ((continuousAt_log Ap.ne').tendsto.comp lim)
  have out := continuous_exp.continuousAt.tendsto.comp conv
  simpa only [Function.comp_def,u,exp_log (zero_lt_one.trans_le (lo _))] using out

/-- Exact asymptotic equivalent on each side of the minimax threshold.
The inverse leading factor is exp(log A / (c-1)), with A=c^c below
the threshold and A=c above it. -/
theorem asymptotic {c : ℕ} (hc : 2≤c) {r x : ℝ} (hr : r∈Icc (0:ℝ) 1)
    (root : r^c=1-r) (hx : x∈Ioo (0:ℝ) 1) (off : x≠1-r) :
    let e := fun n => if x<1-r then distribution c n x else 1-distribution c n x
    let A := if x<1-r then (c:ℝ)^c else (c:ℝ)
    ∃ q∈Ioo (0:ℝ) 1, Tendsto (fun n=> (e n)^(((c^n:ℕ):ℝ)⁻¹)) atTop (𝓝 q) ∧
      Tendsto (fun n=>e n/q^(c^n)) atTop (𝓝 (Real.exp (-(Real.log A)/(c-1)))) := by
  intro e A
  obtain ⟨q,hq,normalized,est⟩ := MiniTails.sharp_tail hc hr root hx off
  have pos (n : ℕ) : 0<e n := by
    have h := (pow_pos hq.1 (c^n)).trans_le (est n).2
    change 0<(c:ℝ)^2*e n at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have Ap : 0<A := by dsimp only [A];split <;> positivity
  obtain ⟨s,_,_,uniq,_,low,high,_⟩ := MiniLimit.law_limit c hc
  obtain rfl := uniq r hr root
  have nextStep (n : ℕ) : distribution c (n+1) x=(1-(1-distribution c n x)^c)^c :=
    Function.iterate_succ_apply' _ _ _
  have lp : Tendsto (fun n=>e (n+1)/(e n)^c) atTop (𝓝 A) := by
    by_cases below : x<1-r
    · have el : Tendsto e atTop (𝓝 0) := by simpa [e,below] using low x ⟨hx.1.le,below⟩
      change Tendsto _ _ (𝓝 (if x<1-r then (c:ℝ)^c else ↑c))
      rw [if_pos below]
      apply ((geom_limit c el).pow c).congr'
      filter_upwards with n
      have rel : e (n+1)=(geom c (e n)*e n)^c := by
        rw [geom_id];simpa [e,below] using nextStep n
      rw [rel,mul_pow,mul_div_cancel_right₀ _ (pow_pos (pos _) c).ne']
    · have el : Tendsto e atTop (𝓝 0) := by
        simpa [e,below] using (tendsto_const_nhds (x:=(1:ℝ))).sub (high x ⟨lt_of_le_of_ne (le_of_not_gt below) off.symm,hx.2.le⟩)
      have lp : Tendsto (fun n=>e n^c) atTop (𝓝 0) := by simpa [show c≠0 by omega] using el.pow c
      change Tendsto _ _ (𝓝 (if x<1-r then (c:ℝ)^c else ↑c))
      rw [if_neg below]
      apply (geom_limit c lp).congr'
      filter_upwards with n
      have rel : e (n+1)=geom c ((e n)^c)*(e n)^c := by
        rw [geom_id];simp [e,below,nextStep]
      rw [rel,mul_div_cancel_right₀ _ (pow_pos (pos _) c).ne']
  have inv := (limit_factor hc e hq.1 pos Ap est lp).inv₀ (exp_pos _).ne'
  refine ⟨q,hq,normalized,?_⟩
  simpa only [inv_div,←Real.exp_neg,neg_div] using inv

end MiniPrefactor

theorem OMA.solution : type_of% @OMA.S_mo_89219.main := by
  intro c n hc _
  exact OMA.minimax_all_depths c n hc
