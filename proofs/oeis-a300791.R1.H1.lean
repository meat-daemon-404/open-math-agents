import OMAReductions.R_oeis_a300791_R1

-- Credit: @YevhenDiachenko0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a300791.R1.H1.lean
-- Credit: @meat-daemon-404
/-!
A300791, R1.H1. Retain the checks and soundness proof from the
merged certificate. A table of 121 triples covers the finite range
up to 764. Each entry uses two seven-bit indices into this table.
The remaining sum determines the positive fourth coordinate.
-/

namespace OMA.W56_oeis_a300791_R1_H1

open OMA.S_oeis_a300791

/-- The listed exceptions, as a Boolean test. -/
def isExc (n : ℕ) : Bool :=
  n == 1 || n == 3 || n == 4 || n == 6 || n == 7 || n == 21 || n == 23 || n == 24 || n == 39 || n == 47 || n == 86 || n == 95 || n == 344 || n == 651 || n == 764

/-- `(x, y, z, w)` satisfies `P n`, with square-root witnesses `s` and `r`. -/
def repOk (n x y z w s r : ℕ) : Bool :=
  (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n) && decide (0 < w) && (x == s * s || y == s * s || z == s * s) &&
    ((12 * x) ^ 2 + (15 * y) ^ 2 + (20 * z) ^ 2 == r * r)

theorem repOk_sound {n x y z w s r : ℕ} (h : repOk n x y z w s r = true) : P n x y z w := by
  simp only [repOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, ⟨r, h4⟩⟩
  rcases h3 with (h3 | h3) | h3
  · exact Or.inl ⟨s, h3⟩
  · exact Or.inr (Or.inl ⟨s, h3⟩)
  · exact Or.inr (Or.inr ⟨s, h3⟩)

/-- Two representations of `n`, distinct unless `n` is an exception. -/
def pairOk (n x y z w s r x' y' z' w' s' r' : ℕ) : Bool :=
  repOk n x y z w s r && repOk n x' y' z' w' s' r' &&
    (!(x == x' && y == y' && z == z' && w == w') || isExc n)

/-- What `H1` asks for `n`, with the two cases it excludes. -/
def Good (n : ℕ) : Prop :=
  16 ∣ n ∨ 764 < n ∨
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({1,3,4,6,7,21,23,24,39,47,86,95,344,651,764} : Finset ℕ))

theorem isExc_sound {n : ℕ} (h : isExc n = true) :
    n ∈ ({1,3,4,6,7,21,23,24,39,47,86,95,344,651,764} : Finset ℕ) := by
  simp only [isExc, Bool.or_eq_true, beq_iff_eq] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem pairOk_sound {n x y z w s r x' y' z' w' s' r' : ℕ}
    (h : pairOk n x y z w s r x' y' z' w' s' r' = true) : Good n := by
  simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Or.inr (Or.inr ⟨(x, y, z, w), (x', y', z', w'), repOk_sound h1, repOk_sound h2, ?_⟩)
  rcases h3 with h3 | h3
  · left
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    simp at h3
  · exact Or.inr (isExc_sound h3)

/-- Each row stores x, y, z in five bits each, s in three and r in ten. -/
def triples : ℕ :=
  0xf00005261110415000073f10e04384012f2a910ca2d0000f390001336494302a0000e3fd992f68a41ce360001251412a03f8855155a31503d4856f03c002015408a01b000091f085027224a0c525ad314d086101d010074e91156605c52a09000035dc3de0644d022349a4c54d1a2092851123559a649520400613508644a938c40c0000407800402b4856419010051e0000a120000625800ca2bc1ce0315116642db0693c484f23fda52a42da5693fca42f1d400694c8024c44400f55d148865dc48e03842520030000125818c021c8c2a42da470418b4413e10a0406000023b8acc11f510a57f6e4676f451a05acc86158486e657839c0529a5cf51da4f5518845b4a03808461120a44c2d60425ad254259d2f4241de0404ac2b3e829403d484743a0200e37801c6334856a3342860320200a2e9a4432e49c2a2d5106d2b520642a811402700c0c26910c824414e023884c9231088a224852121c982521484a91f414a01c488e11b884c51a0080819800c416490231380046131088212c0c6012c006511884450fc8c210f484630d004040cc00620c8084009c0023098844106404200000000

def entryOk (n e : ℕ) : Bool :=
  n % 16 == 0 || decide (764 < n) ||
    (let a := triples >>> (28 * (e % 128))
     let x := a % 32
     let y := a / 32 % 32
     let z := a / 1024 % 32
     let w := Nat.sqrt (n - (x ^ 2 + y ^ 2 + z ^ 2))
     let b := triples >>> (28 * (e / 128 % 128))
     let i := b % 32
     let j := b / 32 % 32
     let k := b / 1024 % 32
     let l := Nat.sqrt (n - (i ^ 2 + j ^ 2 + k ^ 2))
     pairOk n x y z w (a / 32768 % 8) (a / 262144 % 1024)
       i j k l (b / 32768 % 8) (b / 262144 % 1024))

theorem entryOk_sound (n e : ℕ) (h : entryOk n e = true) : Good n := by
  unfold entryOk at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr (Or.inl h)
  · exact pairOk_sound h

/-- Check of `k` consecutive entries (14 bits each, lowest first) of a chunk `c`, starting at `n`. -/
def chunkOk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | n, c, k + 1 => entryOk n (c % 16384) && chunkOk (n + 1) (c / 16384) k

/-- Check of a list of chunks of 32 entries each, starting at `n`. -/
def allOk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs => chunkOk n c 32 && allOk (n + 32) cs

theorem chunkOk_sound :
    ∀ k n c, chunkOk n c k = true → ∀ m, n ≤ m → m < n + k → Good m := by
  intro k
  induction k with
  | zero => intro n c _ m h1 h2; omega
  | succ k ih =>
    intro n c h m h1 h2
    simp only [chunkOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact entryOk_sound _ _ h.1
    · exact ih (n + 1) _ h.2 m h1 (by omega)

theorem allOk_sound :
    ∀ L n, allOk n L = true → ∀ m, n ≤ m → m < n + 32 * L.length → Good m := by
  intro L
  induction L with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons c cs ih =>
    intro n h m h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hm : m < n + 32
    · exact chunkOk_sound 32 n c h.1 m h1 hm
    · exact ih (n + 32) h.2 m (by omega) (by omega)

/-- The certificate: chunk `j`, entry `i` (14 bits) is for `n = 32 j + i`. -/
def chunks : List ℕ :=
  [0x120b30ef0146071c07c03ba002040e1c5820c1a987160ee81ce100001008283bae4404060738208029390408081cee400002073bf0000000,
   0x2a44705f03c608260fb12a01078d240b30bec1a9ce2607c0a1a000001020483cd38684162a802f03690c1227301cefc4001c0fc09cc10000,
   0x4083205cc40b088a0f28ef011f0c2c08993ece4b10320738bc0000002427311a015f0d6e23c03c8327042a47202c0429076e2f001ec34000,
   0x300a28ef068b8c9807398ee00e1a7a1f20bca1a98fb02b013ec140007a23303bb3df04b03bc02ee3290d404a601ce3fb80982fb06eef8000,
   0x7a7ed209c17994b022883e676684b427302ec42939a23bc01ee30000b446c51a06a687a22ce86a7367977a4a605c83fb88b00fb09cc10000,
   0xb4f72229643987b02f006a734b8d7646585cb3e708980ee8aee10000760a889cc3e6be8a07b0ef00398cb46201fc06a796a21f28be618000,
   0xb44a58ef03cb8ca24fb18ee6f99a401cf8bc81b7908b0281dc0140007022d03df393843c2b282e65f7a17627301de6bb803c3bc13ec30000,
   0x762733d446f996583bc12a83120f508d613ec86787942ed06e45c0007063205a042688940f91be6137ce7a0910ae4e5594b007909cc00000,
   0x9047809ea6aa47e0a7a8ef09268c7a4a422de3d714b01fb0be618000907e5199e15f249822803ee36a04b482002e49779aa229c01ce90000,
   0x8e27811eb2e317e83bc184832a1ab51ba125c96b07e82fa86ec880004652c05ace93888e0f848ea1398d760b21eac43ba8e007a8ae400000,
   0xdc45e0ef06f98c8ef391fea5d3a7dc1fa0bac1b7ba2c4fb1eca140007a22883d886684e903a82a83763970ae401e4e9700982ba1bee9c000,
   0xd08383cea961078a2f706e705d0f927e085ecb74088c0fa34e410000dc09ea3e28a38de007abc9a0362168ab70a744342ae8a7009cc90000,
   0xd44ada6ac16128d023b03ba5f9848c5ba02d86a925e12ba81ce34000d4eed19e2b7414b02b951c8cb790dc2731ec08762de83bc11ee30000,
   0xd009e26d8e6a165207898e60210dd47e4acb306b2a4c65e8a7c88000b453209cc43424e8df80ef09f60cdc46641e4b7ba1541e00bb218000,
   0xbc63823ea6b9aae82af19d6ca22dd427322c913610b03bc37c030000dcee891e33e687b82f586ee9192592835055a87788e00fa93ec10000,
   0xdc7f20ef04238ce053ab1e36f4c4b41fa0bd21b14fb8a262c9a14000c422183d83f104d04fb024e76b21af23701de96200565b8b8e434000,
   0xd126d059eb7108980f812ee1348fae0b513ece6328e80789dc200000c4c6dc3d28550d95032d7d693797bce248ac30749a8667909e6c8000,
   0x66c2dbb9677430e0f3ab3823622ddc598accaeb4a18c2ba40645c000d427319e269f24c43bc26c833990bcaae1fe496b07b02d186b308000,
   0xaec3809ea86f97d065e0ef0fb48c92e3729b2437b0e81f08be618000c446c34881592b6023903bad6784b44a602d23fbaaa24fb01cefc000,
   0xbcf5105de6f988c40f09f6a12124dc0ba12a4e568f9807593ee0000090828a3d2966b0b915a9de2caf8dd4cef4bd98711686ab28abf50000,
   0xd0c1e20d2d632be9479269a376c4928e441b6b71258629db4db2c000ae27355d75b6b01c3bc19da336216663531c86b487e02fa86c09c000,
   0xdcee58ef096f8c6c664b1dafb497bc1f20b881ab1a80df035a814000c422183e28b6848e53802eacb7b9d448f01ce3e780b84fb29da90000,
   0x920a0a2c6b6a14b007392da0398f62a2f13ed3f644e07baf1ef7c0006c82d4aa0eb10d8aa751dd6d76cdaead98ae5874168cf3a09cd54000,
   0x1b36a22acb3e2931babc27329cb134ab543bc726430000d48dd99c72f687e82f586c85ef905e63705c06b188b80f0918410000]

theorem cert_ok : allOk 0 chunks = true := by decide +kernel

theorem chunks_length : chunks.length = 24 := by decide +kernel

theorem main : OMA.R_oeis_a300791_R1.H1 := by
  intro n hn h16
  rcases allOk_sound chunks 0 cert_ok n (Nat.zero_le n)
      (by rw [chunks_length]; omega) with h | h | h
  · exact absurd h h16
  · omega
  · exact h

end OMA.W56_oeis_a300791_R1_H1

theorem OMA.solution : OMA.R_oeis_a300791_R1.H1 := OMA.W56_oeis_a300791_R1_H1.main
