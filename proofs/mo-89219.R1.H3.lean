import OMAReductions.R_mo_89219_R1

/-!
# Strict concavity of the binary minimax integrals at every positive depth

Fold the two sides of the fixed point together using the coordinates (z^2)
and (1-z). Their common iterate is U(z)=2z²-z⁴ on [r,1], where r²=1-r.
Integrating by parts expresses the second difference as the integral of an
explicit polynomial score against the derivative of U iterated n+2 times.

The score is nonnegative up to 4/5, at least 1/100 on [17/25,39/50], and
at least −1/10 on [4/5,1]. The integer interpolation coefficients verify
these bounds in the kernel. At depth three the image of the middle interval
is more than ten times as long as the image of the tail. Concavity preserves
that inequality under every subsequent iteration, giving a positive integral.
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

theorem OMA.solution : OMA.R_mo_89219_R1.H3 := MinimaxBinary.binary_gap
