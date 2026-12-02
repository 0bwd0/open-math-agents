import OMAStatements.S_mo_504268
import Mathlib

namespace OMA.W258

open PowerSeries

def T : List ℚ :=
  [1, 1/2, 1/6, 0, (-1)/30, 0, 1/42, 0, (-1)/30, 0, 5/66, 0, (-691)/2730, 0, 7/6, 0, (-3617)/510, 0, 43867/798, 0, (-174611)/330, 0, 854513/138, 0, (-236364091)/2730, 0, 8553103/6, 0, (-23749461029)/870, 0, 8615841276005/14322, 0, (-7709321041217)/510, 0, 2577687858367/6, 0, (-26315271553053477373)/1919190, 0, 2929993913841559/6, 0, (-261082718496449122051)/13530, 0, 1520097643918070802691/1806, 0, (-27833269579301024235023)/690, 0, 596451111593912163277961/282, 0, (-5609403368997817686249127547)/46410, 0, 495057205241079648212477525/66, 0, (-801165718135489957347924991853)/1590, 0, 29149963634884862421418123812691/798, 0, (-2479392929313226753685415739663229)/870, 0, 84483613348880041862046775994036021/354, 0, (-1215233140483755572040304994079820246041491)/56786730, 0, 12300585434086858541953039857403386151/6, 0, (-106783830147866529886385444979142647942017)/510, 0, 1472600022126335654051619428551932342241899101/64722, 0, (-78773130858718728141909149208474606244347001)/30, 0, 1505381347333367003803076567377857208511438160235/4686, 0, (-5827954961669944110438277244641067365282488301844260429)/140100870, 0, 34152417289221168014330073731472635186688307783087/6, 0, (-24655088825935372707687196040585199904365267828865801)/30, 0, 414846365575400828295179035549542073492199375372400483487/3318, 0, (-4603784299479457646935574969019046849794257872751288919656867)/230010, 0, 1677014149185145836823154509786269900207736027570253414881613/498, 0, (-2024576195935290360231131160111731009989917391198090877281083932477)/3404310, 0, 660714619417678653573847847426261496277830686653388931761996983/6, 0, (-1311426488674017507995511424019311843345750275572028644296919890574047)/61410, 0, 1179057279021082799884123351249215083775254949669647116231545215727922535/272118, 0, (-1295585948207537527989427828538576749659341483719435143023316326829946247)/1410, 0, 1220813806579744469607301679413201203958508415202696621436215105284649447/6, 0, (-211600449597266513097597728109824233673043954389060234150638733420050668349987259)/4501770, 0, 67908260672905495624051117546403605607342195728504487509073961249992947058239/6]

def ch (n k : ℕ) : ℚ := (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ))

def chz (n k : ℕ) : ℚ := if k ≤ n then ch n k else 0

def bern (m : ℕ) : ℚ := (-1) ^ m * T.getD m 0

def cf (e k : ℕ) : ℚ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, chz e p.1 * (2 ^ p.2 * chz e p.2)

def lc (j : ℕ) : ℚ := if j = 0 then 0 else (-1) ^ (j + 1) / (j : ℚ) * (1 + 2 ^ j)

def lhs (n : ℕ) : ℚ := -bern (8 * n + 2) / (3 * ((8 * n + 2 : ℕ) : ℚ)) * (1 + 1 / (2 : ℚ) ^ (1 + 4 * n)) *
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (1 + 6 * n), cf (2 * n) p.1 * lc p.2

def rhs (n : ℕ) : ℚ := ∑ k ∈ Finset.range (4 * n + 1), cf (2 * n) k *
        (bern (1 + k + 2 * n) / ((1 + k + 2 * n : ℕ) : ℚ)) *
        (bern (6 * n - k + 1) / ((6 * n - k + 1 : ℕ) : ℚ))

theorem T_rec : ∀ n ∈ Finset.range 99, T.getD n 0 =
    1 - ∑ k ∈ Finset.range n, ch n k / ((n : ℚ) - k + 1) * T.getD k 0 := by
  decide +kernel

theorem chk : ∀ n ∈ Finset.Icc 1 12, lhs n = rhs n := by
  decide +kernel

theorem ch_eq (n k : ℕ) (h : k ≤ n) : (n.choose k : ℚ) = ch n k := by
  rw [Nat.cast_choose ℚ h, ch]

theorem chz_eq (n k : ℕ) : (n.choose k : ℚ) = chz n k := by
  unfold chz
  split_ifs with h
  · exact ch_eq n k h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem hB' : ∀ n, n < 99 → bernoulli' n = T.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [bernoulli'_def, T_rec n (Finset.mem_range.mpr hn)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [ih k hk' (by omega), ch_eq n k hk'.le]

theorem hB (n : ℕ) (hn : n < 99) : bernoulli n = bern n := by
  rw [bernoulli, hB' n hn, bern]

theorem coeff_one_add_X_pow (e k : ℕ) : coeff k ((1 + X : PowerSeries ℚ) ^ e) = (e.choose k : ℚ) := by
  have : (1 + X : PowerSeries ℚ) = ((1 + Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) := by
    simp
  rw [this, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem fB_eq : S_mo_504268.fB = (1 + X) * rescale (2 : ℚ) (1 + X) := by
  rw [S_mo_504268.fB, map_add, map_one, rescale_X]
  congr 2

theorem hcf (e k : ℕ) : coeff k (S_mo_504268.fB ^ e) = cf e k := by
  rw [fB_eq, mul_pow, ← map_pow, coeff_mul, cf]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_rescale, coeff_one_add_X_pow, coeff_one_add_X_pow, chz_eq, chz_eq]

theorem hlc (j : ℕ) : coeff j S_mo_504268.logfB = lc j := by
  rw [S_mo_504268.logfB, map_add, coeff_rescale, coeff_log, lc]
  split_ifs with h
  · simp
  · simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring

end OMA.W258

theorem OMA.solution : type_of% @OMA.S_mo_504268.main := by
  intro n hn
  have h12 := Finset.mem_Icc.mp hn
  have e1 : PowerSeries.coeff (1 + 6 * n) (OMA.S_mo_504268.fB ^ (2 * n) * OMA.S_mo_504268.logfB) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (1 + 6 * n), OMA.W258.cf (2 * n) p.1 * OMA.W258.lc p.2 := by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl (fun p _ => by rw [OMA.W258.hcf, OMA.W258.hlc])
  have e2 : ∑ k ∈ Finset.range (4 * n + 1), PowerSeries.coeff k (OMA.S_mo_504268.fB ^ (2 * n)) *
        (bernoulli (1 + k + 2 * n) / ((1 + k + 2 * n : ℕ) : ℚ)) *
        (bernoulli (6 * n - k + 1) / ((6 * n - k + 1 : ℕ) : ℚ)) = OMA.W258.rhs n := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [OMA.W258.hcf, OMA.W258.hB _ (by omega), OMA.W258.hB _ (by omega)]
  rw [e1, e2, OMA.W258.hB _ (by omega)]
  exact OMA.W258.chk n hn
