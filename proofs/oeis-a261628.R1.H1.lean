import OMAReductions.R_oeis_a261628_R1
import Mathlib

namespace OeisA261628R1H1
private def maskB : ℕ := 11956381622597298301100
private def primB : ℕ := 40729680599249024150621323470

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 73 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 74).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 74).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 73) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 6240) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 73
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 73 := by
        by_contra hgt
        have hnext : 79 ≤ n.minFac := by
          have hgap : (List.range 5).all (fun k => !decide (74 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 74) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 74 + (n.minFac - 74) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 74 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private lemma div8_lt_log (m L : ℕ) (hm : 0 < m)
    (h : 27183 ^ L < 10000 ^ L * m ^ 8) : ((L : ℝ) / 8) < Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [Real.lt_log_iff_exp_lt hm_pos]
  have he : Real.exp 1 < (27183 : ℝ) / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp ((L : ℝ) / 8)) ^ 8 < (m : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have hmul : ((8 : ℕ) : ℝ) * ((L : ℝ) / 8) = (L : ℝ) := by push_cast; ring
    rw [hmul, show (L : ℝ) = ((L : ℕ) : ℝ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ L ≤ ((27183 : ℝ) / 10000) ^ L :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he) L
    have h2 : ((27183 : ℝ) / 10000) ^ L < (m : ℝ) ^ 8 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      have hR : (27183 : ℝ) ^ L < (10000 : ℝ) ^ L * (m : ℝ) ^ 8 := by exact_mod_cast h
      linarith
    linarith
  by_contra hge
  push Not at hge
  have : (m : ℝ) ^ 8 ≤ (Real.exp ((L : ℝ) / 8)) ^ 8 := pow_le_pow_left₀ (le_of_lt hm_pos) hge 8
  linarith


-- Repack the certificates from @walterreade (PR #194603).
-- The earlier merged proof by @PhantasticUniverse is in PR #212463.
-- Each six-bit index names one prime or the padding value.
-- The least L with 32*p^2 < n*L^2 suffices. Both inequalities are checked below.
private def values : List ℕ :=
  [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 241, 257, 271, 277, 281, 293, 311, 331, 367, 401, 421, 431, 563, 613]

private def unpack (n i : ℕ) : ℕ :=
  let p := values.getD i 0
  let L := Nat.sqrt (32 * p * p / n) + 1
  p + 1024 * L

private def okOne (n v : ℕ) : Bool :=
  if n ≤ 6 || 3000 < n then true
  else
    let p := v % 1024
    let L := v >>> 10
    let d := p * (2 - n % 2) - 1
    decide (27183 ^ L < 10000 ^ L * (5 * n) ^ 8) &&
    decide (64 * p * p < 2 * n * L * L) &&
    decide (d < n) &&
    isPrime_small p && isPrime_small (n - d) && isPrime_small (n + d)

private def checkWord : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | base, w, k + 1 => okOne base (unpack base (w % 64)) && checkWord (base + 1) (w >>> 6) k

private lemma checkWord_spec : ∀ k base w, checkWord base w k = true →
    ∀ i, base ≤ i → i < base + k → ∃ v, okOne i v = true
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, base, w, h, i, h1, h2 => by
    simp only [checkWord, Bool.and_eq_true] at h
    by_cases hi : i = base
    · subst i
      exact ⟨unpack base (w % 64), h.1⟩
    · exact checkWord_spec k (base + 1) (w >>> 6) h.2 i (by omega) (by omega)

private def checkWords : ℕ → List ℕ → Bool
  | _, [] => true
  | base, w :: ws => checkWord base w 64 && checkWords (base + 64) ws

private lemma checkWords_spec : ∀ base ws, checkWords base ws = true →
    ∀ i, base ≤ i → i < base + 64 * ws.length → ∃ v, okOne i v = true
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | base, w :: ws, h, i, h1, h2 => by
    simp only [checkWords, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.mul_add, mul_one] at h2
    by_cases hi : i < base + 64
    · exact checkWord_spec 64 base w h.1 i h1 hi
    · exact checkWords_spec (base + 64) ws h.2 i (by omega) (by omega)

private def cw0 : List ℕ :=
  [1877040002755597962081642393252712612922040804626877206393942356851085974964741844602741353661858455682561603534848,
   6811623921123854374270238353684897066822349515642229318843000629126698285356895720856317289647705052519508019781889,
   8648806473940420685262029654430301765386901008654754105915569521978635701643656553451941530886927813616702490431621,
   4320881746507274691785559999058641341112482987477662876502365698213377641607018773430766628757877259161884422574798,
   3801574210096238715046148710831340411521998864928856811778827841904852511617654806789374858042779989971616103686410,
   7542103009665026042445397799258058079051216285239789758933977409465036595334972987455122526433621836744883488698701,
   4320121258999468638077306310091375071877391526084551495022158468640157097548093951904218209001653495990472303186306,
   3802520856201158955527463374527253488204065335408652166558644863677573817814055729313728530596545012802514897691139,
   3704039572721734288398425134659561507878356352246596347561271474760895966769760126365577636789878231098546797453635,
   5589611496868846625945397563388099766020644050840148427064966335652951510515694126603610537249473074347410431685326,
   6831147576972100838281766721586544891848636284085248393669358889038862753825541611628151236273706726239843453297541,
   2559293901776927715853977795166657144097047009229427706451600080991778970131004362207978156369947597577550625009866,
   5573162409447005107592533177360303583328684032811520356827861520820366030867283295890488550398703812699165798494734,
   3734258234488220699840650097587904427436616208928036247455209777392957450944953024608917850072039911148557446160645,
   3819780480941494550911454797811252219602417839405787751052981432543947950875460529339034520408896933314444146528583,
   3108071164850810985642429235642550518467556536104933232299912651582174195318865205767502552630083489458005901587852]
private def cw1 : List ℕ :=
  [7467706209597891779461032261642038441009810350859621834092291650260229905455249579212297869692262945609130624164112,
   8669714381235973217010969343006409774921966889372413752640744463409753070892841804884475802455496362783852594729104,
   1393207429141291932082974291615476444487182102586505112331569390179775597906110821622028926367013828086222403994763,
   8969274617922546588383108959788930556679425973000914459034458449408017012686924573442239886977038247985522090714327,
   11853350926551711511495301441973179499504267816034429414295084099022546145317123182173529842894403617315550047277185,
   8074181773230876546727956077775020963490188749611579817183556115835746669264029700238065339474165993132266874042184,
   3800968472958901881867410722004084253029917342216212800625540623519642563234219403893745504969283099917287140393869,
   7475216923933626366468674044920190731916328148378735975387481585988561014248520791838833236857983117008791141414661,
   1521564603886700440349238888202722347688817244076175081711429046517226846397137114557479677589532814374413321933060,
   2484573008054664143062661472414495748635497879486930253948857424263239331022739403685990856951422254032910336139781,
   2531069370914911146666618211067438330240530191399381848363488882694804446158514050270174520321347609987323035127945,
   12410290437045718550542058740717689994628944036602247008902175786616528945192496472593957848706681095975061849174722,
   13736243137289978943674215358211114886017352675029219744756446137412743929341804721744876221135926652595580689237571,
   3916324371665498237660292309105905687474847043540357507083648713985051821346569096456506734645425467665392202404167,
   1973706792609217152980640473553150941814495135652149134836500623467965572360090301680866774100279536988514992535940,
   7571873212733809582555310892569775297106527599596744071601541871847871597007457743005743459878882313775307271455111]
private def cw2 : List ℕ :=
  [6821683391219039765210420571903830041381170595034519055939752057449068683694971884754373440446045208155150383348229,
   9303921052369759711829584309825927794341429519271940953347487160608080359062725960695826758478138847091186227602118,
   17230428931266780792299393820374172178690967433357208170949077738362666083367711189146699058827208260064284176311049,
   2495108308102638345713743613390847724679530209049327306084092276636562815578009786133938579903838897495411625099393,
   3146831401567459170344404721848691467331510493084944331795981556157359345231397797657838664873021070903834362278664,
   8697069063668221034941262495020226950663963920748903071525971068883145363831157450902559297095565984339106934309253,
   7486375030958109648822856626952315171470636135268473696264409544351088896486623060076351752045902306714467245343555,
   16201306736592820545025373719525090167698095572512368011739531920844124896440022576922125338672514454716428534994079,
   11900476350329645624548970730864121138965207753465975511237239111505124415793462588143971143664762005052302129685002,
   11707426209565505760417656676154009893310375581733959782974892137830478834994254973948969236973257613259730517521351,
   1376842635867046286176565789987725059674991423599511031894552466350927595888064429703830418689910178332501049086466,
   5006879401211095080288486791476615086114402671732787093256535088272955002204446328705204352748938358161211793622217,
   5177332108808946864043375781718204169568070635259750030476438287078608581888903782460507993978754105407977885376990,
   17367801606917643088534219435000152342975586300350061336707413021922736490486793461459719528624786028699721078168456,
   1150945235490464514728920896636059526443936849625321814132433021518546409657821511575687412182560657930]
private lemma cwl0 : checkWords 0 cw0 = true := by decide +kernel
private lemma cwl1 : checkWords 1024 cw1 = true := by decide +kernel
private lemma cwl2 : checkWords 2048 cw2 = true := by decide +kernel

private lemma exists_ok (n : ℕ) (hhi : n < 3008) : ∃ v, okOne n v = true := by
  by_cases h0 : n < 1024
  · exact checkWords_spec 0 cw0 cwl0 n (by omega) (by simp only [cw0, List.length_cons, List.length_nil]; omega)
  · by_cases h1 : n < 2048
    · exact checkWords_spec 1024 cw1 cwl1 n (by omega) (by simp only [cw1, List.length_cons, List.length_nil]; omega)
    · exact checkWords_spec 2048 cw2 cwl2 n (by omega) (by simp only [cw2, List.length_cons, List.length_nil]; omega)

end OeisA261628R1H1

theorem OMA.solution : OMA.R_oeis_a261628_R1.H1 := by
  intro n h1 h2
  obtain ⟨v, hv⟩ := OeisA261628R1H1.exists_ok n (by omega)
  unfold OeisA261628R1H1.okOne at hv
  have hcond : (n ≤ 6 || 3000 < n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond] at hv
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hlog_nat, hsq_nat⟩, hdlt⟩, hpp⟩, hpm⟩, hpp2⟩
  set p := v % 1024
  set L := v >>> 10
  have hnp_eq : OMA.S_oeis_a261628.np n = 2 - n % 2 := rfl
  refine ⟨p, (OeisA261628R1H1.isPrime_small_iff p (by omega)).mp hpp, ?_,
    (OeisA261628R1H1.isPrime_small_iff _ (by rw [hnp_eq]; omega)).mp hpm,
    (OeisA261628R1H1.isPrime_small_iff _ (by rw [hnp_eq]; omega)).mp hpp2⟩
  have hlog : (L : ℝ) / 8 < Real.log ((5 * n : ℕ) : ℝ) := OeisA261628R1H1.div8_lt_log (5 * n) L (by omega) hlog_nat
  have hlog' : (L : ℝ) / 8 < Real.log (5 * (n : ℝ)) := by simpa [Nat.cast_mul] using hlog
  have hsqR : (p : ℝ) ^ 2 < (2 * (n : ℝ)) * ((L : ℝ) / 8) ^ 2 := by
    have hR : (64 : ℝ) * (p : ℝ) * (p : ℝ) < 2 * (n : ℝ) * (L : ℝ) * (L : ℝ) := by exact_mod_cast hsq_nat
    linarith
  have hp_lt : (p : ℝ) < Real.sqrt (2 * (n : ℝ)) * ((L : ℝ) / 8) := by
    have hsq_rhs : (Real.sqrt (2 * (n : ℝ)) * ((L : ℝ) / 8)) ^ 2 = (2 * (n : ℝ)) * ((L : ℝ) / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hsq_rhs]; exact hsqR)
  have hsqrt_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  nlinarith
