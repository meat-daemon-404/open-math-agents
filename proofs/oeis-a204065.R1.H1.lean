import OMAReductions.R_oeis_a204065_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @PhantasticUniverse
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/212126
-- Credit: @meat-daemon-404
-- Encode only the witnesses, one byte each. Recompute the threshold
-- index p and verify the bound and the two primes as before.

namespace OMA.P_oeis_a204065_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]
private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 266).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 265) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 70000) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 265 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def expThresh : List ℕ := [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 28, 30, 32, 34, 36, 38, 40, 43, 46, 49, 52, 55, 59, 62, 66, 71, 75, 80, 85, 91, 96, 103, 109, 116, 124, 131, 140, 149, 158, 169, 180, 191, 203, 216, 230, 245, 261, 278, 296, 315, 335, 357, 380, 404, 430, 458, 487, 519, 552, 588, 625, 666, 709, 754, 803, 855, 910, 968, 1031, 1097, 1168, 1243, 1323, 1409, 1499, 1596, 1699, 1809, 1925, 2049, 2182, 2322, 2472, 2631, 2801, 2982, 3174]

private def checkThresh : Bool :=
  (List.range 130).all fun p =>
    let t := expThresh.getD p 0
    decide (27183 ^ p ≤ 10000 ^ p * t ^ 16)

set_option maxRecDepth 8000 in
private lemma checkThresh_eq : checkThresh = true := by rfl

private lemma log_gt_of_thresh {p n : ℕ} (hp : p < 130) (hn2 : 2 ≤ n) (ht : expThresh.getD p 0 ≤ n) :
    (p : ℝ) / 16 < Real.log (n : ℝ) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Nat.cast_zero, zero_div]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  · have hchk := checkThresh_eq
    unfold checkThresh at hchk
    rw [List.all_eq_true] at hchk
    have hnat : 27183 ^ p ≤ 10000 ^ p * (expThresh.getD p 0) ^ 16 :=
      decide_eq_true_eq.mp (hchk p (List.mem_range.mpr hp))
    have hnat_n : 27183 ^ p ≤ 10000 ^ p * n ^ 16 :=
      le_trans hnat (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 16))
    have hreal : (27183 : ℝ) ^ p ≤ (10000 : ℝ) ^ p * (n : ℝ) ^ 16 := by exact_mod_cast hnat_n
    have he1 : Real.exp 1 < (27183 : ℝ) / 10000 := by
      have := Real.exp_one_lt_d9
      linarith
    have he_pow : (Real.exp 1) ^ p < ((27183 : ℝ) / 10000) ^ p :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) hp0
    have hdiv_le : ((27183 : ℝ) / 10000) ^ p ≤ (n : ℝ) ^ 16 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith
    have hexp_lt : Real.exp ((p : ℝ) / 16) ^ 16 < (n : ℝ) ^ 16 := by
      rw [← Real.exp_nat_mul]
      have hmul : (16 : ℕ) * ((p : ℝ) / 16) = (p : ℝ) * 1 := by push_cast; ring
      rw [hmul, Real.exp_nat_mul]
      exact lt_of_lt_of_le he_pow hdiv_le
    have hlt_n : Real.exp ((p : ℝ) / 16) < (n : ℝ) := by
      by_contra hge
      push_neg at hge
      have := pow_le_pow_left₀ (by positivity) hge 16
      linarith
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact hlt_n

private lemma bound_of_check {k p n : ℕ} (hp : p < 130) (hn2 : 2 ≤ n)
    (ht : expThresh.getD p 0 ≤ n) (hk : k = 0 ∨ 256 * k ^ 2 < n * p ^ 2) :
    (k : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hlog : (p : ℝ) / 16 < Real.log (n : ℝ) := log_gt_of_thresh hp hn2 ht
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rcases hk with rfl | hsq
  · simp only [Nat.cast_zero]
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact mul_pos hsqrt_pos hlog_pos
  · have hreal : (256 : ℝ) * (k : ℝ) ^ 2 < (n : ℝ) * (p : ℝ) ^ 2 := by exact_mod_cast hsq
    have h1 : (k : ℝ) ^ 2 < (Real.sqrt (n : ℝ) * ((p : ℝ) / 16)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
      linarith
    have h2 : (k : ℝ) < Real.sqrt (n : ℝ) * ((p : ℝ) / 16) := by
      have hpos : 0 ≤ Real.sqrt (n : ℝ) * ((p : ℝ) / 16) := by positivity
      nlinarith
    have h3 : Real.sqrt (n : ℝ) * ((p : ℝ) / 16) < Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_left hlog hsqrt_pos
    exact lt_trans h2 h3

private def checkRange (lo W : ℕ) : Bool :=
  (List.range 100).all fun d =>
    let n := lo + d
    decide (n ≤ 1) || decide (3000 < n) || decide (n = 21) || decide (n = 326) ||
    decide (n = 341) || decide (n = 626) ||
      let k := (W >>> (8 * d)) % 256
      let p := Nat.sqrt (256 * k ^ 2 / n) + 1
      decide (p < 130) && decide (expThresh.getD p 0 ≤ n) &&
      (decide (k = 0) || decide (256 * k ^ 2 < n * p ^ 2)) &&
      decide (n + k ≤ 70000) && isPrimeB (n + k) &&
      decide (n + k ^ 2 ≤ 70000) && isPrimeB (n + k ^ 2)

private def w0 : ℕ := 0x203000106030409060700010e0f04050001100300010619082100010001020f00010603041500010001020f040500010a030a050001080300010001020300010603080900010001020f0407000100030001000102030001000102030001000100000000
set_option maxRecDepth 8000 in
private lemma chk0 : checkRange 0 w0 = true := by decide +kernel

private def w1 : ℕ := 0x10001022100010001020306052a070a0900010001020f040500010a030a0500010803000106130809000112030e15000100010215060706070a2100010001020f04050001080300010c07040f060b0c090e15160d0001101b00010001020300010001
set_option maxRecDepth 8000 in
private lemma chk1 : checkRange 100 w1 = true := by decide +kernel

private def w2 : ℕ := 0xc090a0f0c0d0001101b12051815081b00010001020f00010603080900010001020f0407000114030a050001160304050001080304050607080f00010001020f040700010a0300010001020300010603080f0a0b0c0d0a1500011e0f041506171e091a1b
set_option maxRecDepth 8000 in
private lemma chk2 : checkRange 200 w2 = true := by decide +kernel

private def w3 : ℕ := 0xa150001060704270a0700010a2d04050001500300010c6f080f00016003140f00011803041b060700010a2d0c0500011003000100010203040500070a0900010c0d040f00011203140016071e0f0a1b0c0d0001102d00010001020300010c0308090607
set_option maxRecDepth 8000 in
private lemma chk3 : checkRange 300 w3 = true := by decide +kernel

private def w4 : ℕ := 0x10c2d0e0f0a0700013a150001060f0409280b00010a0f0405060710150a1300010e1b000100010203000106031a0f060700010a15040d00011a0300011815080f00010001020f04410619080900010001020f0405060714090001180f043f06110001
set_option maxRecDepth 8000 in
private lemma chk4 : checkRange 400 w4 = true := by decide +kernel

private def w5 : ℕ := 0x1022d060500010a030c050001160304050613080900010c0d0e0f000100010233060700010a030a0d0001080304050607080f00012a2b0e15000112031415061718090a1b0c231e0f16210001000102271805300708093c0b00012287042500012e03
set_option maxRecDepth 8000 in
private lemma chk5 : checkRange 500 w5 = true := by decide +kernel

private def w6 : ℕ := 0x1c4b161f300708090001960d0e0f100700012e3f0c310001080300011e07088d220b0c2d0e0f000100010215065500010a031c050001080300010001020304052a070a0f00010c0d040006071213141500010001023f00010603082100012403040f0001
set_option maxRecDepth 8000 in
private lemma chk6 : checkRange 600 w6 = true := by decide +kernel

private def w7 : ℕ := 0x160b00010e0f04130607081500010c0d1a1b280712090a150c1700011a1b00011e2d082d0a0700010a0f00013637041500013c03160f18110001101500010619043f000142030a0f00011203041506070001162d0c051e07103f0001242d1c0f06070001
set_option maxRecDepth 8000 in
private lemma chk7 : checkRange 700 w7 = true := by decide +kernel

private def w8 : ℕ := 0x2a310a4b0c0d120f142712130001381b00010001020300010603080906070c0f0a0f0c0d00011015000100010203000106032009060b240d0e15100d0001101516051807320900010001020f000100010203060b2a07082d00010001020f040506091409
set_option maxRecDepth 8000 in
private lemma chk8 : checkRange 800 w8 = true := by decide +kernel

private def w9 : ℕ := 0x140f00011219041500011e030a2d0607000110210c230001080312050001080300010c071c0f06070c090e0f160d00011a21161d00010803220500011c03000106070809060b00010e0f040d1807141500010c1f1621181100010a21000106070409060b
set_option maxRecDepth 8000 in
private lemma chk9 : checkRange 900 w9 = true := by decide +kernel

private def w10 : ℕ := 0x120500010e0300010001020300010c030e0906070c0f1a0f12371e0f10150001541f1621000100010227061f0607086300010001026904051207321500010c33040f00010001024b0605060f080900010001022d04050001320300010c0f040f06071e13
set_option maxRecDepth 8000 in
private lemma chk10 : checkRange 1000 w10 = true := by decide +kernel

private def w11 : ℕ := 0x120f0415061700010a271c05000108030a0b0001160304050c0708150001123d14150607000138150c0d060f1a2100010001020f04050607140928170c0d220f121136131415000124a51a3900013c032021000124030427280d000138ab0c0500017403
set_option maxRecDepth 8000 in
private lemma chk11 : checkRange 1100 w11 = true := by decide +kernel

private def w12 : ℕ := 0x20300010c030e0900010001020f040d00010a0300010001020304050607140f0a3d0c0d0e0f1e110001141518050607281b0001241f20210607780926870001180f042d00010001028d180500010a030a130001080300015a0714090a0b480d0a0f0001
set_option maxRecDepth 8000 in
private lemma chk12 : checkRange 1200 w12 = true := by decide +kernel

private def w13 : ℕ := 0x11e1f1c0f062324090a270c29420f2c1b0001481f164b180700010a451e2900010803240b0001080304050c0d0e090a0b0c130e0f10171239141b1617181f1a1b3023782546210001242526270001000102330c0d300710330a0b0001163f00010001
set_option maxRecDepth 8000 in
private lemma chk13 : checkRange 1300 w13 = true := by decide +kernel

private def w14 : ℕ := 0x10e0f041100016e03000100010203000100010203040b06070e0900010c0d041510111209141500011e1904210001000102270001060304091e070001102d04050001140300010001020300013c030809061f0c0d0e0f100d00011015160506072e09
set_option maxRecDepth 8000 in
private lemma chk14 : checkRange 1400 w14 = true := by decide +kernel

private def w15 : ℕ := 0x80300012a21042d06110c090e0f160d0001281b000106151a21060700010a21000106070415060700010a2d04050001140300010615081b00011e033a151e47180f101500015a0f044b1c2300010a210c05060f082d0a130001160f0405360708090a0b
set_option maxRecDepth 8000 in
private lemma chk15 : checkRange 1500 w15 = true := by decide +kernel

private def w16 : ℕ := 0x10001021b00011e030815063d30190a0f3c1d1213102d121724151a1b00010001022100010603083300014203040f1007120f0a150c194e0fa0391c130001205722050621080900012a212c0f0001000102330c070001100300010001020304050001
set_option maxRecDepth 8000 in
private lemma chk16 : checkRange 1600 w16 = true := by decide +kernel

private def w17 : ℕ := 0x48190e3306111e09282100010001025d00017e030a2d00013003040f10132a0f0a15120d180f106f00011e5b162100013c03623f00014203042d0001840304330c0700010a510c05540f083f0001000102690405122108150a0b00011a0f041112132815
set_option maxRecDepth 8000 in
private lemma chk17 : checkRange 1700 w17 = true := by decide +kernel

private def w18 : ℕ := 0x3403040b060d0e09280b00010e0f042f1207141b00010001020f00010001020300010603040f00010c03040f0c1130090a1b0c0d00011a3f220506073221461f0c0d0e39000112212e1506070001381b2a0d361f08210a0b000116270405125508150001
set_option maxRecDepth 8000 in
private lemma chk18 : checkRange 1800 w18 = true := by decide +kernel

private def w19 : ℕ := 0x10001020300010603080900010c03040f060700011415160500011a030a05061f084b0a0b240d2815101f181922150001000102331c07061f2e270a230c0f0e3f000100010245160530070809420d0c0d0e0f121100011415160500011c030a2f0001
set_option maxRecDepth 8000 in
private lemma chk19 : checkRange 1900 w19 = true := by decide +kernel

private def w20 : ℕ := 0x10e8d04110607281500010001020f0001000102030623060d0809280d0001142d040500013203160518370e2d00012413320f062318250a452e2b000110331c230607380900010001022d0411780708090001180f040f000112033e15400700011a1b
set_option maxRecDepth 8000 in
private lemma chk20 : checkRange 2000 w20 = true := by decide +kernel

private def w21 : ℕ := 0x160f0a290c2d0a0f1017301322331c171e391a1b0001601f403f220724090a4b0c292a0f2c69000130512e8d180700010a390c1f5a0f223f000100010245000112031c0900010001020f040d12090a21780b180f0e0f000100010215060506070a271e0b
set_option maxRecDepth 8000 in
private lemma chk21 : checkRange 2100 w21 = true := by decide +kernel

private def w22 : ℕ := 0xa0d0001103f00015a071415000118030a1b00013c03044b061700010a1b0001000102031e05060732090a0b0c0d1c0f00013c131415060700010a1b0001000102030607060908090c0b120d2c0f000112131415062500010a1b1e0d000108030001062b
set_option maxRecDepth 8000 in
private lemma chk22 : checkRange 2200 w22 = true := by decide +kernel

private def w23 : ℕ := 0x10e0f041100011403000106191a0f00010001021500010603042d00012a03040f104d121510150c130001221b120500011603000106070e090001000102150407000114030c13180f080f0a131e1b140f16232a191415000100010269062306073209
set_option maxRecDepth 8000 in
private lemma chk23 : checkRange 2300 w23 = true := by decide +kernel

private def w24 : ℕ := 0x282d2a1930250a271e0d2a0f22ab3a253027b0332a2b00011c6900017821460900010c030e0f601100010a1516554e0f10090a5300011c2104050001080300010c2b1a0f060b12132869160d00011015161d000134035a05000108030423062b0815100b
set_option maxRecDepth 8000 in
private lemma chk24 : checkRange 2400 w24 = true := by decide +kernel

private def w25 : ℕ := 0xa0b0c150e0f0001000102212e1f06070809240d0001100f042b06071415340b0c19380f10111e612015000124251a2700010001024b0c0700011003000178af04390a4d00011c0f0405360f1c1500010c0d0e0f06111209286f2a0d180f1a7500015a1f
set_option maxRecDepth 8000 in
private lemma chk25 : checkRange 2500 w25 = true := by decide +kernel

private def w26 : ℕ := 0x10a2d040500014c0300010001020300011e03140f00010c03040f00013c03042d1c070001101b00010001020306050607080900010c1b0415060712091433160d0001101b121d0615085722230001280f000112070809060700010aab043512131015
set_option maxRecDepth 8000 in
private lemma chk26 : checkRange 2600 w26 = true := by decide +kernel

private def w27 : ℕ := 0x28d00011803082d00010001020f0407063710090a1700010e0f04051e07081500010c191c1b061112130a69222b00016e2700015a1516210a070001340f041f362108390001000102e704051e09140900010c51040f0001000102210001060304330a07
set_option maxRecDepth 8000 in
private lemma chk27 : checkRange 2700 w27 = true := by decide +kernel

private def w28 : ℕ := 0xa0b000120030405060708090001122b0e150611000150330c23061f1a270a130c150e0f105f0001141500014807081b0001300328a5223500012e391229000116030001420716090a230c370e4b28110001141516171807741b0a19781f0e3900010001
set_option maxRecDepth 8000 in
private lemma chk28 : checkRange 2800 w28 = true := by decide +kernel

private def w29 : ℕ := 0x1020f0405300714210a0b24370e0f12111e39162d1623242d401b0001000102e1064900010a032a0b0001080300013c071615100b0c1b140f460d00011aff121706151a09460b00010e210429060714090001180d0e0f102b000114150c1700013803
set_option maxRecDepth 8000 in
private lemma chk29 : checkRange 2900 w29 = true := by decide +kernel

private def w30 : ℕ := 0x1
set_option maxRecDepth 8000 in
private lemma chk30 : checkRange 3000 w30 = true := by decide +kernel

private lemma block (q : ℕ) (hq : q ≤ 30) : ∃ W, checkRange (100 * q) W = true := by
  interval_cases q
  · exact ⟨w0, chk0⟩
  · exact ⟨w1, chk1⟩
  · exact ⟨w2, chk2⟩
  · exact ⟨w3, chk3⟩
  · exact ⟨w4, chk4⟩
  · exact ⟨w5, chk5⟩
  · exact ⟨w6, chk6⟩
  · exact ⟨w7, chk7⟩
  · exact ⟨w8, chk8⟩
  · exact ⟨w9, chk9⟩
  · exact ⟨w10, chk10⟩
  · exact ⟨w11, chk11⟩
  · exact ⟨w12, chk12⟩
  · exact ⟨w13, chk13⟩
  · exact ⟨w14, chk14⟩
  · exact ⟨w15, chk15⟩
  · exact ⟨w16, chk16⟩
  · exact ⟨w17, chk17⟩
  · exact ⟨w18, chk18⟩
  · exact ⟨w19, chk19⟩
  · exact ⟨w20, chk20⟩
  · exact ⟨w21, chk21⟩
  · exact ⟨w22, chk22⟩
  · exact ⟨w23, chk23⟩
  · exact ⟨w24, chk24⟩
  · exact ⟨w25, chk25⟩
  · exact ⟨w26, chk26⟩
  · exact ⟨w27, chk27⟩
  · exact ⟨w28, chk28⟩
  · exact ⟨w29, chk29⟩
  · exact ⟨w30, chk30⟩

private lemma solve_from_range {lo n W : ℕ}
    (hlo : lo ≤ n) (hhi : n < lo + 100) (h0 : 0 < n) (hle : n ≤ 3000)
    (h1 : n ≠ 1) (h21 : n ≠ 21) (h326 : n ≠ 326) (h341 : n ≠ 341) (h626 : n ≠ 626)
    (hchk : checkRange lo W = true) :
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
  unfold checkRange at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (n - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (n - lo) = n := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((((h_le1 | h_gt) | h_21) | h_326) | h_341) | h_626) | hok
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hp, ht⟩, hk⟩, hnk_le⟩, hnk_p⟩, hnksq_le⟩, hnksq_p⟩ := hok
    exact ⟨(W >>> (8 * (n - lo))) % 256,
      bound_of_check hp (by omega) ht hk,
      isPrimeB_sound hnk_le hnk_p,
      isPrimeB_sound hnksq_le hnksq_p⟩

end OMA.P_oeis_a204065_R1_H1

theorem OMA.solution : OMA.R_oeis_a204065_R1.H1 := by
  intro n h0 hle h1 h21 h326 h341 h626
  obtain ⟨W, hW⟩ := OMA.P_oeis_a204065_R1_H1.block (n / 100) (by omega)
  exact OMA.P_oeis_a204065_R1_H1.solve_from_range
    (by omega) (by omega) h0 hle h1 h21 h326 h341 h626 hW
