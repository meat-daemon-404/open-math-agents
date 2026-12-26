import OMAReductions.R_oeis_a393024_R1

namespace OMA.A393024H1

-- Credit: @7fff-zip
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/177225
-- Credit: @meat-daemon-404
-- Retain the chain checks and their soundness proof. Each byte now
-- indexes a chain of higher powers and records whether to include 1.
-- The target determines the final square, if needed.
def DATA : ℕ := 0x887f7e594d4c25244a5f090855546564a37d030217160b0a27269b23226733321f1e3721202f2e6d6c991110010072050485842d2c747107069e1312971d1c7ed3454419184649480f0e53521b1a2b2a7a8f8e15143cb56539385f5e8d833b3a63623534730d0c5d5c55542928252430b109089421207d69687f4103020b0a27261f1e22a2333289433736a42f2e469b45443f111001005905042d2c529865640706701312501d1c4a5f1514a9491918790f0e7eaa1b1a39382b2a826b3d3c818063292120313035343b0d0c737291904d4c25244746090857567cb6874544411f1e030217164e23227f33325aa53736602f2e7b4b4a5f3f3e97111001007205048f8e9a8d6b6a0706511312931d1cde21204948393882190f0e31301b1a547e63622b2a3d3c656445443534730d0c4e85573b3a4c2524535209085d431f1e4b4a5f41405b0b0a03021716226b3332a4cd3715142f2e8cad67663f2120469c111001002c0504595864c429280706301312451d1c554948bc9f9eb76f6e0f0e18881b1a527372a7a64b2b2a35346c0d0c7a6b6a43424c25241f1e09085a474661609e5d1514200b0a27260302171633328f7f3736802f2e9045444f29286731309f9e1110010082050438545352515007065f13126b1d1c4863627b7a4746567e0f0e6f19181a595843423521200d0c2a5b1f15144c25247ccd0908b6c8453b3a6c8f4140ca0b0a27267f2303021716aca13736522f2e5f5e8f473f3e5554653938662d11100100910504818051508eb60706621312491d1c7671704342734f15140f0e5b5a1b19181f1e0d0cb03d3c9b4d2b252447460908285f313073725941403b0b0a2726a42322840302171637366d2f2e212038943f3e7372a18b4f4e2d2c45111001008c050451151443424607066b13125b1d1c594b4a5352b31f1e810f0e29281b0d0c1918b56f4d3d25247b7a09082a2120696888a94140550b0a2726442322473332030217165d2f2e595857563f1514c5954b4a5f2d2c426362111001005b0504ad616087862907063113121e1d1c204f4e6485474635340f0d0caa1b1a594d4c1918763d09086e838289882b2a41404a0b0a2726151422573332793b030217162e6543425d3f3e464f4e212029282c3130584544111001005005041f1ea78b8a4907067f13126d1d1c4b4a5f3534550d0c530f0e834d1b1a241514090819183c4e3938564121200b0a272645232242333229283731030217163a60633f3e6474c75d4b4a2d2c474669681f1e53111001005805044f4e974948ac0706151312201d1c34440d0c878665644d0f0e24391b09086c47292843311918405f0b0a2726c223222b2a32524f3736632f030217166a3f3e3b3a21201f1e2d2c785d15144674898851111001005905046749484b4a5f0706561312280d0c3038845343422524b90f09085b1b1a4661212041403d0b0a1918972322933332896d3715142f2eba030217163e974f4ed0776b2d2c474682535288292851313011100100210504486439387c3507060d0c125a1d1c4d4c25244b4709086b0f0e15141b1a4140a80b0a27263c2322541918451f1e3621202e29282b0302171696c15756d22d2c4f4e4b4a3b3a434251503938b011100100490504781514520d0c0706751312201d1c59580908a46b554f4e0f0e29281b0b0a271f1e23223d333264b8373619182e595845443f030217162a21202d1514384e65614746b151503b3a4a5f5e111001003505040d0c28543130070625131246090852624f21201f1e41400f0b0a271b1a23224a1514423d3736c02f2e5b5a6b19183844030217164e2d2c2b2928212030686e51507ca987594b4a3b111001000c050447464d4c25240706090812581d1c7743424121200b0a270f0e23221b1a3229283731302f2e46a645443f3e5554bb030217162c6b6ab29b212015145150bc4b4a564f3534490d0c1001003a05042524688709080706301312661d1c204f0b0a27265f23220f0e32451b1a15142f2e59583d3c3f3e744f4e6d570302171619184a5f5329284231301f1e2a345b0d0c4861601110010024050409081420385f0706441312520b0a27269c23226b3332680f0e29281b1a307b21203f3e3d3c7170767d2d03021716151462741918508c3534440d0c20492b2a384c25111001000805043130a9453b3a07060b0a12201d1c224215148d8c3736450f0e52611b1a3f1f1e7d21203d3c2d2c450302171630c939383534520d0c1821204915142524da850908100100440504934121200b0a07063b1312281d1c307a1f1e5c2120bf530f0e15141b1a843938452d21203cc7030217163534420d0c212029284d312519184a0908555469111001002a05040b0a1f1e86230706331312561d1c21202e29286631303e0f0e82aa1b15142c869561603d0302170d0c7b7a71704d4c25244890090828521f19188584111001000a05042b23228d333207063713122f1d1c69683b3a29286731300f0e15141b1a8c3534560d030217167b1f1e252442490908393829285a313015146c0b0a1001002305043332d9872b2a07062e1312a01d1c28d1151443423b2d2c0f0e34550d0c39385103021716246863090815143130b457564140990b0a27267d11100100190504371514282e3107061e1312391d1c6d6cb52d2c34570d0c0f0e29281b1a2503021709083d3c48d55b5a151440600b0a27263123221f1e111001001505042e191899292807063013126215142c0d0c6160788329280f0e1514090302171649481f1e1514430b0a2726a0231514333277613711100100620504563f151431190706550d0c421d1c30381f1e24513109080f0e7d0302171630403b0b0a27269223224233326ebb37365b2f2e111001003f05043534750d0c2d07068a1312251d1c9009085b5ab32b2a600f0302170b0a2726662322431f1e3a793736a72f2ebc5d5756111001000d0504712d2c424c250706380908511d19181f1e744140490b03020e16231b1a33325b5a37363d2f2e39383b35343e0d0c111001002d0504246f6e09087007065013129c1d1c390b0a1918e00302170f0eab1f1b1a2a2f2e8a35343d0d0c77555439384c11100100090504cfce5d511f1e0706570b0a271d1c2322383303021716180f0e2e341b0d0c3f1f1e2a4d3d25242d2c090811100100b905043a40ae0b0a2707061e1312331d1cc037030217160d0cdc0f0e19181b1a241f1e09086d3d2b2a6766111001000b0504267c23221f1e07068b1312750d0c030217163f3e2524680f09082d1b1a1918797841403d0b0a11100100220504323534370d0c07069813121e03021716090839382d2c8b0f0e41401b0b0a27269419183d111001000c05042f2b2a4c252407060908030217162d2c1f1e3a800b0a270f0e23221b1a0d0caf3736111001001805040908756766900706030212160b0a27263523220d0c32a30f0e364c1b1a709d09081001003c0504634119180b0a0302170d0c6e1d1c2a4d3725242f2e09080f0e3f3e1b1a3b111001000a05040c2322b30302070619131209081c9349483f3e2b2a35340b0a0c261b111001002505043709030217160706781312400d0b0a18262d23222524320f0908111001006f05040302170b0a2707063b1312330908b837365d2f0d0c189d0f0b0a01001a030209082c933d0d07062f1312510b0a27263b0908a20d0c110f01000205040b0a2709080c07062b1312781d1c750b09082671110301000e05041b1a2d27261907063d1312341d0d0ca32b030210010024050409081b1a78cb07063a13123c0b030217111001003305040f0e2a801b1a070671030217161c777601002d050419180f0eab0302065013122b1d1c0100490504660302990f0e07063b13121801000302043c5c8b8a2b2a0706030201001d0504bf8103023c1907060100120504925d5c2b2a030100169b0f0e9594ae010019183b3abe3d0f0e7776712b11100100d605046f6e6d6c191807063b1312a01d1c9d2b2a5d5c796968800f0e19181b1a6f6e3b3ac2773d2b2a67665d5cae75191890

set_option maxRecDepth 4096 in
def chains : Array (List (ℕ × ℕ)) := #[
  [(2, 9), (3, 6)],
  [(2, 10), (3, 5)],
  [(2, 7), (3, 6), (4, 4), (5, 3)],
  [(2, 10), (3, 4), (5, 3)],
  [(2, 9), (3, 5), (5, 4)],
  [(2, 7), (4, 5), (6, 3)],
  [(2, 10), (3, 5), (5, 3)],
  [(2, 6), (4, 5), (5, 3)],
  [(3, 5), (10, 3)],
  [(2, 9), (3, 5), (4, 4), (6, 3)],
  [(2, 11), (3, 3)],
  [(2, 7), (5, 4), (8, 3)],
  [(2, 9), (4, 4), (7, 3)],
  [(2, 7), (3, 4), (10, 3)],
  [(2, 8), (5, 4), (7, 3)],
  [(2, 9), (4, 5), (5, 3)],
  [(2, 10), (3, 6), (5, 4)],
  [(2, 5), (11, 3)],
  [(2, 7), (4, 4), (10, 3)],
  [(2, 8), (3, 6), (4, 4), (5, 3)],
  [(2, 9), (3, 5), (6, 4)],
  [(2, 7), (3, 5), (9, 3)],
  [(2, 7), (3, 5), (5, 4), (7, 3)],
  [(2, 9), (5, 4), (6, 3)],
  [(2, 11)],
  [(2, 6), (6, 4)],
  [(2, 6), (11, 3)],
  [(2, 7), (3, 5), (4, 4), (9, 3)],
  [(2, 7), (3, 5), (11, 3)],
  [(3, 5), (5, 4), (6, 3)],
  [(2, 8), (3, 6), (6, 3)],
  [(2, 4), (11, 3)],
  [(2, 7), (3, 5), (10, 3)],
  [(2, 7), (3, 6), (4, 4), (9, 3)],
  [(2, 11), (4, 4), (5, 3)],
  [(2, 8), (7, 4)],
  [(2, 6), (4, 4), (10, 3)],
  [(2, 7), (3, 4), (13, 3)],
  [(2, 5), (5, 4), (9, 3)],
  [(2, 7), (3, 6), (6, 4), (7, 3)],
  [(2, 7), (3, 6), (4, 4), (6, 3)],
  [(2, 8), (3, 6), (5, 4), (9, 3)],
  [(2, 6), (3, 4), (12, 3)],
  [(2, 8), (3, 5), (5, 4), (9, 3)],
  [(2, 11), (4, 4), (7, 3)],
  [(2, 10), (3, 4), (9, 3)],
  [(2, 6), (3, 5), (4, 4), (8, 3)],
  [(2, 10), (3, 5), (5, 4), (8, 3)],
  [(2, 8), (3, 5), (11, 3)],
  [(3, 5), (5, 4), (9, 3)],
  [(2, 9), (3, 5), (5, 4), (11, 3)],
  [(2, 10), (5, 3)],
  [(2, 5), (7, 3)],
  [(2, 9), (3, 6), (6, 4)],
  [(2, 7), (3, 4), (5, 3)],
  [(2, 8), (3, 5), (8, 3)],
  [(2, 8), (3, 5), (5, 4)],
  [(2, 9), (3, 6), (4, 5), (10, 3)],
  [(2, 6), (9, 3)],
  [(2, 9), (3, 4), (5, 3)],
  [(2, 9), (4, 4), (5, 3)],
  [(3, 7), (4, 3)],
  [(2, 6), (3, 4), (11, 3)],
  [(2, 11), (3, 5), (5, 4), (6, 3)],
  [(2, 5), (3, 3)],
  [(2, 6), (12, 3)],
  [(2, 9), (3, 5), (5, 4), (9, 3)],
  [(2, 11), (3, 4), (4, 3)],
  [(3, 5), (6, 4), (11, 3)],
  [(2, 7), (3, 6)],
  [(2, 7), (3, 6), (6, 4)],
  [(2, 6), (3, 5), (7, 4), (9, 3)],
  [(2, 6), (7, 3)],
  [(2, 5), (4, 4), (9, 3)],
  [(2, 6), (10, 3)],
  [(2, 5), (7, 4), (8, 3)],
  [(2, 6), (5, 4)],
  [(2, 7), (3, 5), (6, 3)],
  [(2, 8), (5, 3)],
  [(2, 8), (5, 5), (6, 3)],
  [(2, 6), (3, 5), (7, 3)],
  [(2, 7), (3, 5), (7, 3)],
  [(2, 7), (3, 6), (4, 4), (7, 3)],
  [(2, 7), (4, 5), (7, 3)],
  [(2, 8), (3, 6), (4, 4), (10, 3)],
  [(3, 5), (5, 4), (7, 3)],
  [(2, 6), (4, 5), (6, 4), (7, 3)],
  [(2, 7), (3, 5), (4, 4), (7, 3)],
  [(2, 7), (3, 6), (5, 4)],
  [(2, 8), (3, 4), (4, 3)],
  [(2, 9), (3, 5), (5, 4), (8, 3)],
  [(2, 10), (3, 6), (6, 4), (7, 3)],
  [(3, 6), (5, 3)],
  [(2, 3)],
  [(2, 4), (10, 3)],
  [(2, 7), (3, 5), (5, 4)],
  [(3, 5), (11, 3)],
  [(2, 4), (8, 3)],
  [(2, 4), (13, 3)],
  [(2, 6), (3, 4), (7, 3)],
  [(2, 6), (3, 5), (4, 4), (12, 3)],
  [(2, 6), (3, 5), (5, 4), (7, 3)],
  [(2, 7), (5, 5), (6, 3)],
  [(2, 8), (3, 5), (5, 4), (8, 3)],
  [(2, 8), (3, 5), (5, 4), (10, 3)],
  [(2, 8), (3, 6), (5, 4), (11, 3)],
  [(2, 4), (3, 3)],
  [(2, 5), (3, 4), (7, 3)],
  [(2, 5), (5, 4), (8, 3)],
  [(2, 5), (5, 4), (11, 3)],
  [(2, 6), (3, 4), (5, 3)],
  [(2, 6), (3, 5), (4, 4), (5, 3)],
  [(2, 6), (3, 5), (4, 4), (11, 3)]]

def validChain : List (ℕ × ℕ) → Bool
  | [] => true
  | [(s, x)] => decide (0 < s) && decide (1 < x)
  | (s1, x1) :: (s2, x2) :: rest =>
    decide (0 < s1) && decide (1 < x1) && decide (s1 < s2) && decide (x2 < x1) &&
    validChain ((s2, x2) :: rest)

def listSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (s, x) :: rest => s ^ x + listSum rest

def fullList (n w : ℕ) : List (ℕ × ℕ) :=
  let u := w % 2
  let c := chains[w/2]!
  let b := (n - u - listSum c).sqrt
  let l := if b == 0 then c else c ++ [(b, 2)]
  if u == 1 then
    match l with
    | [] => [(1, 2)]
    | (_, x) :: _ => (1, x+1) :: l
  else l

def checkOne (n w : ℕ) : Bool :=
  let l := fullList n w
  match l with
  | [] => false
  | (s0, x0) :: rest =>
    validChain l &&
    (if s0 == 1 then
      match rest with
      | [] => x0 == 2
      | (_, x1) :: _ => x0 == x1 + 1
     else true) &&
    (listSum l == n)

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, data =>
    let w := data &&& ((1 <<< 8) - 1)
    checkOne n w && checkAll k (n + 1) (data >>> 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checkAll_ok : checkAll 2905 1191 DATA = true := by
  decide +kernel

theorem validChain_pos_gt1 : ∀ l : List (ℕ × ℕ), validChain l = true →
    ∀ p ∈ l, 0 < p.1 ∧ 1 < p.2 := by
  intro l
  induction l with
  | nil => intro _ _ hp; cases hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro hv p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [validChain, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv
    | cons b tail =>
      intro hv p hp
      simp only [validChain, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hv.1.1.1.1, hv.1.1.1.2⟩
      · exact ih hv.2 p hp'

theorem validChain_adj : ∀ l : List (ℕ × ℕ), validChain l = true →
    ∀ i (h1 : i + 1 < l.length),
      (l[i]'(by omega)).1 < (l[i + 1]'h1).1 ∧ (l[i + 1]'h1).2 < (l[i]'(by omega)).2 := by
  intro l
  induction l with
  | nil => intro _ i h1; simp at h1
  | cons a rest ih =>
    cases rest with
    | nil => intro _ i h1; simp at h1
    | cons b tail =>
      intro hv i h1
      simp only [validChain, Bool.and_eq_true, decide_eq_true_eq] at hv
      cases i with
      | zero => exact ⟨hv.1.1.2, hv.1.2⟩
      | succ j => exact ih hv.2 j (by simpa using h1)

theorem listSum_eq_finset_sum (l : List (ℕ × ℕ)) :
    ∑ i : Fin l.length, (l[i.val]'i.isLt).1 ^ (l[i.val]'i.isLt).2 = listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons a rest ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, listSum,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    congr 1

theorem strictMono_of_adj {t : ℕ} (f : Fin t → ℕ)
    (hadj : ∀ i : ℕ, (h : i + 1 < t) → f ⟨i, by omega⟩ < f ⟨i + 1, h⟩) :
    StrictMono f := by
  intro a b hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val = a.val + k + 1 := ⟨b.val - a.val - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact hadj a.val (by omega)
  | succ m ih =>
    have hmid : a.val + m + 1 < t := by omega
    have h1 := ih (b := ⟨a.val + m + 1, hmid⟩) (by change a.val < a.val + m + 1; omega) rfl
    have h2 := hadj (a.val + m + 1) (by omega)
    have hb : b = ⟨a.val + m + 2, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact lt_trans h1 h2

theorem strictAnti_of_adj {t : ℕ} (f : Fin t → ℕ)
    (hadj : ∀ i : ℕ, (h : i + 1 < t) → f ⟨i + 1, h⟩ < f ⟨i, by omega⟩) :
    StrictAnti f := by
  intro a b hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val = a.val + k + 1 := ⟨b.val - a.val - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact hadj a.val (by omega)
  | succ m ih =>
    have hmid : a.val + m + 1 < t := by omega
    have h1 := ih (b := ⟨a.val + m + 1, hmid⟩) (by change a.val < a.val + m + 1; omega) rfl
    have h2 := hadj (a.val + m + 1) (by omega)
    have hb : b = ⟨a.val + m + 2, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact lt_trans h2 h1

theorem isTerm_of_checkOne (n w : ℕ) (h : checkOne n w = true) : OMA.S_oeis_a393024.IsTerm n := by
  unfold checkOne at h
  generalize hl : fullList n w = l at h
  cases l with
  | nil => simp at h
  | cons p0 rest =>
    obtain ⟨s0, x0⟩ := p0
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hv, hmin⟩, hsum⟩ := h
    refine ⟨( (s0, x0) :: rest ).length, by simp,
      fun i => (((s0, x0) :: rest)[i.val]'i.isLt).1,
      fun i => (((s0, x0) :: rest)[i.val]'i.isLt).2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact (validChain_pos_gt1 _ hv _ (List.getElem_mem i.isLt)).1
    · exact strictMono_of_adj _ fun i hi => (validChain_adj _ hv i hi).1
    · exact strictAnti_of_adj _ fun i hi => (validChain_adj _ hv i hi).2
    · intro i
      exact (validChain_pos_gt1 _ hv _ (List.getElem_mem i.isLt)).2
    · intro hs0 y hy hy1
      simp only [List.getElem_cons_zero] at hs0 ⊢
      rw [hs0] at hmin
      simp only [beq_self_eq_true, ↓reduceIte] at hmin
      cases rest with
      | nil =>
        simp only [beq_iff_eq] at hmin
        omega
      | cons p1 tail =>
        obtain ⟨s1, x1⟩ := p1
        simp only [beq_iff_eq] at hmin
        have hlt := hy1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlt
        omega
    · rw [listSum_eq_finset_sum]
      exact hsum

theorem checkAll_sound : ∀ k n data, checkAll k n data = true →
    ∀ m, n ≤ m → m < n + k → OMA.S_oeis_a393024.IsTerm m := by
  intro k
  induction k with
  | zero => intro n data _ m h1 h2; omega
  | succ k ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact isTerm_of_checkOne _ _ hc.1
    · exact ih (n + 1) (data >>> 8) hc.2 m (by omega) (by omega)

end OMA.A393024H1

theorem OMA.solution : OMA.R_oeis_a393024_R1.H1 := by
  intro n h1 h2
  exact OMA.A393024H1.checkAll_sound 2905 1191 OMA.A393024H1.DATA OMA.A393024H1.checkAll_ok n (by omega) (by omega)
