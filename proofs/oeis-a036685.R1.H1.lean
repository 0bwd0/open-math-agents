import OMAReductions.R_oeis_a036685_R1

namespace OMA.P_oeis_a036685_R1_H1

open OMA.S_oeis_a036685

private def gTbl : List ℕ := [0, 0, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 3, 2, 1, 3, 2, 4, 3, 0, 4, 3, 0, 4, 3, 0, 4, 1, 2, 3, 1, 2, 4, 1, 2, 4, 1, 2, 4, 1, 5, 4, 1, 5, 4, 1, 5, 4, 1, 0, 2, 1, 0, 2, 1, 5, 2, 1, 3, 2, 1, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 5, 2, 4, 5, 2, 4, 3, 7, 4, 3, 7, 4, 3, 7, 4, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 3, 5, 2, 4, 5, 2, 4, 5, 2, 4, 5, 2, 4, 5, 2, 4, 8, 2, 4, 8, 2, 4, 3, 2, 6, 3, 2, 6, 3, 2, 6, 3, 2, 8, 3, 2, 11, 3, 2, 11, 3, 2, 11, 3, 2, 11, 3, 2, 8, 3, 5, 8, 3, 5, 7, 3, 5, 7, 3, 12, 7, 3, 8, 7, 3, 8, 7, 3, 12, 5, 3, 12, 5, 3, 10, 5, 3, 4, 5, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 10, 1, 2, 5, 1, 2, 5, 1, 2, 5, 3, 2, 5, 3, 4, 5, 3, 4, 5, 3, 4, 5, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 3, 4, 0, 3, 4, 0, 3, 4, 0, 3, 4, 2, 3, 1, 0, 14, 1, 0, 14, 1, 0, 5, 1, 13, 5, 1, 13, 5, 1, 13, 2, 1, 13, 2, 1, 13, 2, 1, 13, 2, 1, 13, 2, 3, 13, 2, 3, 13, 0, 3, 14, 2, 3, 16, 2, 3, 1, 2, 16, 1, 2, 16, 1, 2, 16, 1, 0, 16, 1, 0, 12, 1, 0, 12, 1, 5, 2, 1, 0, 2, 1, 5, 2, 1, 5, 2, 8, 3, 2, 4, 3, 0, 8, 5, 0, 3, 5, 0, 3, 5, 2, 3, 5, 2, 4, 5, 2, 4, 5, 2, 4, 12, 7, 4, 3, 7, 4, 3, 0, 4, 3, 0, 2, 3, 0, 2, 3, 5, 2, 3, 5, 2, 3]
private def wTbl : List ℕ := [0, 0, 0, 1, 0, 1025, 2, 0, 1025, 2, 0, 1025, 2, 524805, 1028, 3, 524805, 1031, 268700163, 526341, 0, 269486593, 790018, 0, 270273025, 791554, 0, 271059457, 2, 525, 263172, 3, 525, 671351815, 3, 525, 671351818, 3, 525, 671351826, 3, 137845015056, 672138258, 3, 138247668243, 672924690, 3, 138650321430, 673711125, 3, 0, 1025, 2, 0, 1025, 2, 621965476357, 1028, 3, 524805, 1031, 3, 524805, 1034, 268700163, 526341, 10258, 268700166, 527877, 10261, 268700169, 529413, 10253, 268700172, 533509, 10253, 268700175, 535045, 10253, 268700186, 72746545157, 10253, 2684619282, 72746546693, 11789, 2684620818, 544261, 90212867616289805, 269489682, 803333, 54289623713594381, 270273042, 804872, 54395176829860880, 271059474, 806411, 137580526611, 2578, 271374, 206293187597, 2578, 271377, 206293187589, 2578, 272925, 206293187589, 2578, 274461, 206293187589, 2578, 268829, 206293187589, 2578, 268829, 206293181445, 2581, 268830, 206293181445, 2584, 268830, 206293181445, 2587, 268830, 206293181445, 2593, 3758365214, 69256881157, 2593, 3758365214, 69659534341, 4132, 3758365214, 70062187525, 5671, 3758365214, 74357154821, 7210, 3758365214, 120446062912132883461, 8749, 3758365214, 120446062912535536645, 14896, 3758365202, 533509, 14907, 109607834098194, 533509, 14899, 215160950360594, 533509, 14899, 320714066627090, 533509, 15411, 28733392095965088274, 535045, 15373, 21052328726502423807041735186, 536581, 15373, 3728421759095291078317967890, 538117, 15373, 3735689508783388203954735637, 541189, 15373, 3742957258470640904661371416, 541189, 15373, 277765775127975561755, 542725, 2542762212365, 277764051712219286049, 806405, 206300003341, 918775418500942369, 807944, 206300003341, 54084290046593572, 809483, 12686443495319826000768933051405, 54189911888366119, 811022, 18771179581199105037, 54295465004632618, 816657, 18771179787357535245, 54401018121685549, 816669, 14599034231313562150242368889869, 5978873137712, 816669, 16526514126561603069984646374413, 206437878352, 812573, 21869325785492282032530445, 206438664784, 812573, 141568525, 69000497744, 812574, 141570061, 2619, 288286, 134755853, 2619, 288286, 134758917, 2619, 288286, 134758917, 2619, 288286, 134760453, 2619, 268830, 134761989, 2619, 268830, 134763525, 2619, 268830, 134765061, 2619, 268830, 134766597, 2619, 268830, 134790149, 2619, 99297366147933598759787038, 5, 571, 1378147894302, 3, 571, 206829782046, 3, 571, 206829782046, 573955, 2107, 206427134494, 573957, 137629243, 68988963358, 836101, 137630779, 68989749790, 836104, 137640507, 68990536222, 836107, 138426893, 2590, 311822, 134756877, 2590, 311825, 134757381, 2643, 292381, 134757381, 2689, 292381, 134757381, 2692, 268829, 134757381, 0, 793089, 141573122, 0, 793089, 135596034, 0, 793089, 135597570, 1674, 268804, 13, 0, 14496925959027738922029813160842363905, 2, 0, 14996361914569465054211414327974953985, 2, 0, 1375062983681, 2, 1688656906408005289671419333706384, 206832665604, 3, 1041524996079260320551462109446800, 206833452039, 3, 1043430193067442375801536089686672, 1034, 3, 1045335390055624648138772867187259, 1054, 3, 1047240587043834589677533098672645, 1054, 3, 1049145784032044531216293330158085, 1054, 3, 1051050751324348943852627972063749, 1054, 268803, 1061195669960487260655157300955141, 9351, 268806, 1061199383795196545401687940533765, 0, 793089, 14456415657258768735715741856542495746, 1694, 268804, 133235502499262461367664385552293229567496, 2698, 268807, 5, 650, 490435287088088026916852731224749563446282, 3, 653, 621358928735746133397466916778983228179509, 3, 676, 752282570382136588829495588891371298358322, 3, 0, 1275211498721448154605789525189163708580865, 2, 0, 98430109367529397090416951297025, 2, 0, 98414023400573658878019998581761, 2, 1857039893162, 1028, 3, 0, 1025, 2, 415807046149, 1028, 3, 226560049669, 1031, 47179791975961672707, 526341, 10250, 268704262, 527877, 0, 74958029433651333633, 281589584898, 0, 1837569, 206293969410, 0, 790529, 206293967874, 1549, 267780, 206293181454, 2573, 1745099783, 69256882693, 2576, 1745101322, 69659537413, 4115, 1745103893, 12234661239279098558376646812677, 90212867925612054, 2148538904, 4465669, 54289623713586201, 270277147, 795656, 0, 271059457, 795650, 0, 2561, 271362, 0, 2561, 271362, 1374524278277, 2564, 272925, 206293175301, 2567, 274461]

private def checkRow (n : ℕ) : Bool :=
  let v := gTbl.getD n 0
  let w := wTbl.getD n 0
  let half := (n - 1) / 2
  ((List.range half).all fun i =>
    let a := i + 1
    decide ((gTbl.getD a 0 ^^^ gTbl.getD (n - a) 0) ≠ v)) &&
  ((List.range v).all fun m =>
    let a := (w >>> (9 * m)) % 512
    decide (1 ≤ a) && decide (a < n - a) && decide ((gTbl.getD a 0 ^^^ gTbl.getD (n - a) 0) = m))

private def checkBlock (lo len : ℕ) : Bool :=
  (List.range len).all fun d => checkRow (lo + d)

set_option maxRecDepth 8000 in
private lemma chk0 : checkBlock 0 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk50 : checkBlock 50 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk100 : checkBlock 100 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk150 : checkBlock 150 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk200 : checkBlock 200 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk250 : checkBlock 250 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk300 : checkBlock 300 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk350 : checkBlock 350 51 = true := by rfl

private lemma checkRow_true {n : ℕ} (hn : n ≤ 400) : checkRow n = true := by
  have hblk : ∀ lo len, lo ≤ n → n < lo + len → checkBlock lo len = true → checkRow n = true := by
    intro lo len h1 h2 hc
    unfold checkBlock at hc
    rw [List.all_eq_true] at hc
    have h := hc (n - lo) (List.mem_range.mpr (by omega))
    have heq : lo + (n - lo) = n := by omega
    rw [heq] at h; exact h
  if h0 : n < 50 then exact hblk 0 50 (by omega) (by omega) chk0 else
  if h50 : n < 100 then exact hblk 50 50 (by omega) (by omega) chk50 else
  if h100 : n < 150 then exact hblk 100 50 (by omega) (by omega) chk100 else
  if h150 : n < 200 then exact hblk 150 50 (by omega) (by omega) chk150 else
  if h200 : n < 250 then exact hblk 200 50 (by omega) (by omega) chk200 else
  if h250 : n < 300 then exact hblk 250 50 (by omega) (by omega) chk250 else
  if h300 : n < 350 then exact hblk 300 50 (by omega) (by omega) chk300 else
  exact hblk 350 51 (by omega) (by omega) chk350

private lemma g_eq_tbl {g : ℕ → ℕ} (hg : IsGrundyFunction g) :
    ∀ n ≤ 400, g n = gTbl.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hrow := checkRow_true hn
    unfold checkRow at hrow
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
    obtain ⟨hno, hbelow⟩ := hrow
    rw [hg n]
    set S : Set ℕ := {m : ℕ | ∀ a b : ℕ, 1 ≤ a → a < b → a + b = n → (g a ^^^ g b) ≠ m}
    have hv_mem : gTbl.getD n 0 ∈ S := by
      intro a b ha1 hab hsum
      have hi : a - 1 < (n - 1) / 2 := by omega
      have h1 := hno (a - 1) (List.mem_range.mpr hi)
      have ha_eq : a - 1 + 1 = a := by omega
      have hb_eq : n - a = b := by omega
      rw [ha_eq, hb_eq] at h1
      rw [ih a (by omega) (by omega), ih b (by omega) (by omega)]
      exact h1
    have hle1 : sInf S ≤ gTbl.getD n 0 := Nat.sInf_le hv_mem
    have hle2 : gTbl.getD n 0 ≤ sInf S := by
      by_contra hlt
      push_neg at hlt
      have hmem_inf : sInf S ∈ S := Nat.sInf_mem ⟨gTbl.getD n 0, hv_mem⟩
      have h1 := hbelow (sInf S) (List.mem_range.mpr hlt)
      obtain ⟨⟨ha1, hab⟩, heq⟩ := h1
      set a := (wTbl.getD n 0 >>> (9 * sInf S)) % 512
      have hsum : a + (n - a) = n := by omega
      have hne := hmem_inf a (n - a) ha1 hab hsum
      rw [ih a (by omega) (by omega), ih (n - a) (by omega) (by omega)] at hne
      exact hne heq
    omega

private def listed400 : List ℕ := [0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282, 285, 288, 316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392]

private def checkZeros : Bool :=
  (List.range 401).all fun n =>
    decide (gTbl.getD n 0 = 0) == listed400.contains n

set_option maxRecDepth 8000 in
private lemma checkZeros_eq : checkZeros = true := by rfl

set_option maxHeartbeats 800000 in
private lemma solve_main : OMA.R_oeis_a036685_R1.H1 := by
  intro g hg n hn
  rw [g_eq_tbl hg n hn]
  have hcz := checkZeros_eq
  unfold checkZeros at hcz
  rw [List.all_eq_true] at hcz
  have h := hcz n (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h
  have hiff : gTbl.getD n 0 = 0 ↔ n ∈ listed400 := by
    constructor
    · intro h0; have : decide (gTbl.getD n 0 = 0) = true := decide_eq_true h0
      rw [h] at this; exact List.contains_iff_mem.mp this
    · intro hmem
      have : listed400.contains n = true := List.contains_iff_mem.mpr hmem
      rw [← h] at this; exact decide_eq_true_eq.mp this
  rw [hiff]
  constructor
  · intro hmem
    simp only [listed400, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | decide

end OMA.P_oeis_a036685_R1_H1

theorem OMA.solution : OMA.R_oeis_a036685_R1.H1 := OMA.P_oeis_a036685_R1_H1.solve_main
