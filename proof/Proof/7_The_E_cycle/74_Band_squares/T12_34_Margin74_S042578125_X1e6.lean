/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.42578125, X = 1000000, 40 windows, 408 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_42578125_1000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [16628733346701642055, 0, 0, 0, 0, 0, 0, 0]
def w0mb_1 : List ℤ := [8546649763503450138, (-16), 0, 0, 0, 0, 0, 0]
def w0mb_2 : List ℤ := [14675655738724073121, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .node (.node (.leaf w0mb_0) (.leaf w0mb_2)) (.leaf w0mb_1)
def w0rb_0 : List ℤ := [3224394870101639169, 2, 2, 0, 0, 0, 0, 0]
def w0rb_1 : List ℤ := [3224394870101639169, 11397, 0, 0, 0, 0, 0, 0]
def w0rb_2 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .node (.node (.leaf w0rb_0) (.leaf w0rb_2)) (.leaf w0rb_1)
def w0cc_0 : List ℤ := [78416368333503]
def w0cc_1 : List ℤ := [15119163570825, 0]
def w0cc_2 : List ℤ := [44224660252709, 0, 0]
def w0ccT : RowTree := .node (.node (.leaf w0cc_0) (.leaf w0cc_2)) (.leaf w0cc_1)
def w0far_0 : List ℤ := [0]
def w0far_1 : List ℤ := [0]
def w0far_2 : List ℤ := [0]
def w0farT : RowTree := .node (.node (.leaf w0far_0) (.leaf w0far_2)) (.leaf w0far_1)
def w0Sigma : ℤ := 556625245934022292467169
def w0Mu : ℤ := 345311303727040215364291
def w0C (k i : ℕ) : ℤ := w0ccT.get2 i (i - k)
def w0Wt : List ℕ := [181, 256, 181]
def w0wt (i : ℕ) : ℕ := w0Wt.getD i 1
theorem w0_check : gramBandCheck 3 (64 + 2 * 8) 48 8 8 (scaleBand w0wt w0mbT.get2)
    (scaleBand w0wt w0rbT.get2) (scaleFar w0wt 256 (fun i => w0farT.get2 i 0)) w0Sigma w0C w0Mu = true := by decide +kernel
theorem w0_wt : ∀ i < 3, 0 < w0wt i ∧ w0wt i ≤ 256 := by decide +kernel
theorem w0_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w0farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w0Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  gramBand_scaled w0wt 256 (fun i hi => (w0_wt i hi).1) (fun i hi => (w0_wt i hi).2) (by decide)
    (by decide) (by decide) w0_check W hWs hnear hfar x

def w1mb_0 : List ℤ := [3434235972294397730, 380630207, 0, 0, 0, 0, 0, 0]
def w1mb_1 : List ℤ := [18586350038311819038, 2539053957, 0, 0, 0, 0, 0, 0]
def w1mb_2 : List ℤ := [27027552470861323255, 42898781251, 0, 0, 0, 0, 0, 0]
def w1mb_3 : List ℤ := [3589402518273187729, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .node (.node (.leaf w1mb_0) (.leaf w1mb_2)) (.node (.leaf w1mb_1) (.leaf w1mb_3))
def w1rb_0 : List ℤ := [3224394861511704577, 37208061121, 2, 2, 0, 0, 0, 0]
def w1rb_1 : List ℤ := [3224394870101639169, 244116723713, 2, 0, 0, 0, 0, 0]
def w1rb_2 : List ℤ := [3224394870101639169, 996972666881, 0, 0, 0, 0, 0, 0]
def w1rb_3 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .node (.node (.leaf w1rb_0) (.leaf w1rb_2)) (.node (.leaf w1rb_1) (.leaf w1rb_3))
def w1cc_0 : List ℤ := [3002100221436]
def w1cc_1 : List ℤ := [213647566622576, 457337]
def w1cc_2 : List ℤ := [266865269364187, 36002, 0]
def w1cc_3 : List ℤ := [14611768919597, 486978, 0, 0]
def w1ccT : RowTree := .node (.node (.leaf w1cc_0) (.leaf w1cc_2)) (.node (.leaf w1cc_1) (.leaf w1cc_3))
def w1far_0 : List ℤ := [0]
def w1far_1 : List ℤ := [0]
def w1far_2 : List ℤ := [0]
def w1far_3 : List ℤ := [0]
def w1farT : RowTree := .node (.node (.leaf w1far_0) (.leaf w1far_2)) (.node (.leaf w1far_1) (.leaf w1far_3))
def w1Sigma : ℤ := 224928567230402444596951
def w1Mu : ℤ := 13614623538438005477994
def w1C (k i : ℕ) : ℤ := w1ccT.get2 i (i - k)
def w1Wt : List ℕ := [256, 215, 215, 215]
def w1wt (i : ℕ) : ℕ := w1Wt.getD i 1
theorem w1_check : gramBandCheck 4 (64 + 2 * 8) 48 8 8 (scaleBand w1wt w1mbT.get2)
    (scaleBand w1wt w1rbT.get2) (scaleFar w1wt 256 (fun i => w1farT.get2 i 0)) w1Sigma w1C w1Mu = true := by decide +kernel
theorem w1_wt : ∀ i < 4, 0 < w1wt i ∧ w1wt i ≤ 256 := by decide +kernel
theorem w1_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w1mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w1rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w1farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w1Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  gramBand_scaled w1wt 256 (fun i hi => (w1_wt i hi).1) (fun i hi => (w1_wt i hi).2) (by decide)
    (by decide) (by decide) w1_check W hWs hnear hfar x

def w2mb_0 : List ℤ := [12149512229935235110, 163717538229, 0, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [27265097808321464564, (-230999315882), 0, 0, 0, 0, 0, 0]
def w2mb_2 : List ℤ := [19768574638148584593, 842984042736, 0, 0, 0, 0, 0, 0]
def w2mb_3 : List ℤ := [15377379261330017427, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.node (.leaf w2mb_0) (.leaf w2mb_2)) (.node (.leaf w2mb_1) (.leaf w2mb_3))
def w2rb_0 : List ℤ := [3224394870101639169, 15207221035009, 6, 2, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [3224394870101639169, 28317234429953, 43, 0, 0, 0, 0, 0]
def w2rb_2 : List ℤ := [3224394861511704577, 48285742465025, 0, 0, 0, 0, 0, 0]
def w2rb_3 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.node (.leaf w2rb_0) (.leaf w2rb_2)) (.node (.leaf w2rb_1) (.leaf w2rb_3))
def w2cc_0 : List ℤ := [19578820663904]
def w2cc_1 : List ℤ := [255546775201822, 35914394]
def w2cc_2 : List ℤ := [181952440028098, (-3882398), 0]
def w2cc_3 : List ℤ := [119359840482433, 19898545, 0, 0]
def w2ccT : RowTree := .node (.node (.leaf w2cc_0) (.leaf w2cc_2)) (.node (.leaf w2cc_1) (.leaf w2cc_3))
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2far_2 : List ℤ := [0]
def w2far_3 : List ℤ := [0]
def w2farT : RowTree := .node (.node (.leaf w2far_0) (.leaf w2far_2)) (.node (.leaf w2far_1) (.leaf w2far_3))
def w2Sigma : ℤ := 12060322595575032820
def w2Mu : ℤ := 8835851131086330331
def w2C (k i : ℕ) : ℤ := w2ccT.get2 i (i - k)
theorem w2_check : gramBandCheck 4 64 48 8 8 w2mbT.get2 w2rbT.get2 (fun i => w2farT.get2 i 0) w2Sigma w2C w2Mu = true := by
  decide +kernel
theorem w2_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w2mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w2rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w2farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w2Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  (gramBand_blocks (by decide) (by decide) w2_check W hWs hnear hfar).2 x

def w3mb_0 : List ℤ := [3333147606479769311, 153113852015643, 496, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [36451500771871664539, 3166518687883, 1397, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [28759582451507952946, 10340206064582, 0, 0, 0, 0, 0, 0]
def w3mb_3 : List ℤ := [23760681209027290199, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.leaf w3mb_0) (.leaf w3mb_2)) (.node (.leaf w3mb_1) (.leaf w3mb_3))
def w3rb_0 : List ℤ := [3224394861511704577, 166068644216833, 45, 2, 0, 0, 0, 0]
def w3rb_1 : List ℤ := [3224394861511704577, 229788084600833, 151, 0, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [3224394861511704577, 307987335348225, 0, 0, 0, 0, 0, 0]
def w3rb_3 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.leaf w3rb_0) (.leaf w3rb_2)) (.node (.leaf w3rb_1) (.leaf w3rb_3))
def w3cc_0 : List ℤ := [2161019909833]
def w3cc_1 : List ℤ := [42040420882230, 38038693210]
def w3cc_2 : List ℤ := [35373309474533, 5054694, 0]
def w3cc_3 : List ℤ := [30262449666055, 19617036, 0, 0]
def w3ccT : RowTree := .node (.node (.leaf w3cc_0) (.leaf w3cc_2)) (.node (.leaf w3cc_1) (.leaf w3cc_3))
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3far_3 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.leaf w3far_0) (.leaf w3far_2)) (.node (.leaf w3far_1) (.leaf w3far_3))
def w3Sigma : ℤ := 218369902885751210227793
def w3Mu : ℤ := 7054600807386686409052
def w3C (k i : ℕ) : ℤ := w3ccT.get2 i (i - k)
def w3Wt : List ℕ := [256, 32, 32, 32]
def w3wt (i : ℕ) : ℕ := w3Wt.getD i 1
theorem w3_check : gramBandCheck 4 (64 + 2 * 8) 48 8 8 (scaleBand w3wt w3mbT.get2)
    (scaleBand w3wt w3rbT.get2) (scaleFar w3wt 256 (fun i => w3farT.get2 i 0)) w3Sigma w3C w3Mu = true := by decide +kernel
theorem w3_wt : ∀ i < 4, 0 < w3wt i ∧ w3wt i ≤ 256 := by decide +kernel
theorem w3_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w3mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w3rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w3farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w3Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  gramBand_scaled w3wt 256 (fun i hi => (w3_wt i hi).1) (fun i hi => (w3_wt i hi).2) (by decide)
    (by decide) (by decide) w3_check W hWs hnear hfar x

def w4mb_0 : List ℤ := [24173824984666068915, 604396664433859, 15781, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [6149312244585023305, (-3438365793787), 33582, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [7101884128636412043, 941491605888063, 390793, 0, 0, 0, 0, 0]
def w4mb_3 : List ℤ := [36235752681225709597, (-973516836316), 0, 0, 0, 0, 0, 0]
def w4mb_4 : List ℤ := [27478202030678598141, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.node (.leaf w4mb_0) (.leaf w4mb_4)) (.leaf w4mb_2)) (.node (.leaf w4mb_1) (.leaf w4mb_3))
def w4rb_0 : List ℤ := [3224394861511704577, 639780588093441, 7543, 2, 2, 0, 0, 0]
def w4rb_1 : List ℤ := [3224394861511704577, 785416150056961, 16610, 2, 0, 0, 0, 0]
def w4rb_2 : List ℤ := [3224394870101639169, 949518050787329, 34526, 0, 0, 0, 0, 0]
def w4rb_3 : List ℤ := [3224394870101639169, 1132454452658177, 0, 0, 0, 0, 0, 0]
def w4rb_4 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.node (.leaf w4rb_0) (.leaf w4rb_4)) (.leaf w4rb_2)) (.node (.leaf w4rb_1) (.leaf w4rb_3))
def w4cc_0 : List ℤ := [278466567474785]
def w4cc_1 : List ℤ := [11205491181895, 9321994849]
def w4cc_2 : List ℤ := [64926865454247, (-1317895698), 0]
def w4cc_3 : List ℤ := [359642900808243, 62280469394, 13, 0]
def w4cc_4 : List ℤ := [302875724562616, (-11626040), 26, 0, 0]
def w4ccT : RowTree := .node (.node (.node (.leaf w4cc_0) (.leaf w4cc_4)) (.leaf w4cc_2)) (.node (.leaf w4cc_1) (.leaf w4cc_3))
def w4far_0 : List ℤ := [0]
def w4far_1 : List ℤ := [0]
def w4far_2 : List ℤ := [0]
def w4far_3 : List ℤ := [0]
def w4far_4 : List ℤ := [0]
def w4farT : RowTree := .node (.node (.node (.leaf w4far_0) (.leaf w4far_4)) (.leaf w4far_2)) (.node (.leaf w4far_1) (.leaf w4far_3))
def w4Sigma : ℤ := 6120734087001566705
def w4Mu : ℤ := 2894257244396400410
def w4C (k i : ℕ) : ℤ := w4ccT.get2 i (i - k)
theorem w4_check : gramBandCheck 5 64 48 8 8 w4mbT.get2 w4rbT.get2 (fun i => w4farT.get2 i 0) w4Sigma w4C w4Mu = true := by
  decide +kernel
theorem w4_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 5, ∀ j < 5, near 8 i j → |W i j - (symm (bandUp 8 w4mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w4rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w4farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w4Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 5, x i ^ 2 ≤ qform 5 W x :=
  (gramBand_blocks (by decide) (by decide) w4_check W hWs hnear hfar).2 x

def w5mb_0 : List ℤ := [6209547130459317999, 2879358395652856, 0, 0, 0, 0, 0, 0]
def w5mb_1 : List ℤ := [15480822627469276975, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .node (.leaf w5mb_0) (.leaf w5mb_1)
def w5rb_0 : List ℤ := [3224394861511704577, 1796280460247041, 0, 0, 0, 0, 0, 0]
def w5rb_1 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .node (.leaf w5rb_0) (.leaf w5rb_1)
def w5cc_0 : List ℤ := [11326266970388]
def w5cc_1 : List ℤ := [21612357775338, 545932308285]
def w5ccT : RowTree := .node (.leaf w5cc_0) (.leaf w5cc_1)
def w5far_0 : List ℤ := [0]
def w5far_1 : List ℤ := [0]
def w5farT : RowTree := .node (.leaf w5far_0) (.leaf w5far_1)
def w5Sigma : ℤ := 404991417309706383926231
def w5Mu : ℤ := 193618615147553883881322
def w5C (k i : ℕ) : ℤ := w5ccT.get2 i (i - k)
def w5Wt : List ℕ := [256, 128]
def w5wt (i : ℕ) : ℕ := w5Wt.getD i 1
theorem w5_check : gramBandCheck 2 (64 + 2 * 8) 48 8 8 (scaleBand w5wt w5mbT.get2)
    (scaleBand w5wt w5rbT.get2) (scaleFar w5wt 256 (fun i => w5farT.get2 i 0)) w5Sigma w5C w5Mu = true := by decide +kernel
theorem w5_wt : ∀ i < 2, 0 < w5wt i ∧ w5wt i ≤ 256 := by decide +kernel
theorem w5_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 2, ∀ j < 2, near 8 i j → |W i j - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 2, ∑ j ∈ (range 2).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w5farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 2, x i ^ 2 ≤ qform 2 W x :=
  gramBand_scaled w5wt 256 (fun i hi => (w5_wt i hi).1) (fun i hi => (w5_wt i hi).2) (by decide)
    (by decide) (by decide) w5_check W hWs hnear hfar x

def w6mb_0 : List ℤ := [36770169986686611374, 29973153210046, 16451403, 0, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [30053425672054319898, 287958250641433, 15893955, 0, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [18915508272118629570, 1700782308618703, 42510253, 0, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [31666679623140909752, 13876354953534202, 0, 0, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [3266538959829295269, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.leaf w6mb_0) (.leaf w6mb_4)) (.leaf w6mb_2)) (.node (.leaf w6mb_1) (.leaf w6mb_3))
def w6rb_0 : List ℤ := [3224394861511704577, 2633065989931009, 1800454, 2, 2, 0, 0, 0]
def w6rb_1 : List ℤ := [3224394861511704577, 2949864434434049, 2802648, 2, 0, 0, 0, 0]
def w6rb_2 : List ℤ := [3224394870101639169, 3285215157944321, 4264540, 0, 0, 0, 0, 0]
def w6rb_3 : List ℤ := [3224394870101639169, 3638828413747201, 0, 0, 0, 0, 0, 0]
def w6rb_4 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.leaf w6rb_0) (.leaf w6rb_4)) (.leaf w6rb_2)) (.node (.leaf w6rb_1) (.leaf w6rb_3))
def w6cc_0 : List ℤ := [19610621954571]
def w6cc_1 : List ℤ := [16487532645860, 25642535]
def w6cc_2 : List ℤ := [9217621453581, 293017632, 14]
def w6cc_3 : List ℤ := [17261703036575, 3095635062, 16, 0]
def w6cc_4 : List ℤ := [1341686190544, 215790160546, 1238, 0, 0]
def w6ccT : RowTree := .node (.node (.node (.leaf w6cc_0) (.leaf w6cc_4)) (.leaf w6cc_2)) (.node (.leaf w6cc_1) (.leaf w6cc_3))
def w6far_0 : List ℤ := [0]
def w6far_1 : List ℤ := [0]
def w6far_2 : List ℤ := [0]
def w6far_3 : List ℤ := [0]
def w6far_4 : List ℤ := [0]
def w6farT : RowTree := .node (.node (.node (.leaf w6far_0) (.leaf w6far_4)) (.leaf w6far_2)) (.node (.leaf w6far_1) (.leaf w6far_3))
def w6Sigma : ℤ := 214047719060507128890818
def w6Mu : ℤ := 2718872775275718856679
def w6C (k i : ℕ) : ℤ := w6ccT.get2 i (i - k)
def w6Wt : List ℕ := [16, 16, 16, 16, 256]
def w6wt (i : ℕ) : ℕ := w6Wt.getD i 1
theorem w6_check : gramBandCheck 5 (64 + 2 * 8) 48 8 8 (scaleBand w6wt w6mbT.get2)
    (scaleBand w6wt w6rbT.get2) (scaleFar w6wt 256 (fun i => w6farT.get2 i 0)) w6Sigma w6C w6Mu = true := by decide +kernel
theorem w6_wt : ∀ i < 5, 0 < w6wt i ∧ w6wt i ≤ 256 := by decide +kernel
theorem w6_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 5, ∀ j < 5, near 8 i j → |W i j - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w6farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 5, x i ^ 2 ≤ qform 5 W x :=
  gramBand_scaled w6wt 256 (fun i hi => (w6_wt i hi).1) (fun i hi => (w6_wt i hi).2) (by decide)
    (by decide) (by decide) w6_check W hWs hnear hfar x

def w7mb_0 : List ℤ := [19065507093597853997, 178195053650329, 210467712, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [35817972173562856797, 2653830212186081, 171384901, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [20573778475621299676, 54307872860245, 389168102, 0, 0, 0, 0, 0]
def w7mb_3 : List ℤ := [35134924077555546013, 361193899153091, 106384457, 0, 0, 0, 0, 0]
def w7mb_4 : List ℤ := [7318126027802388382, 17363967903302672, 0, 0, 0, 0, 0, 0]
def w7mb_5 : List ℤ := [36884096662601370487, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.node (.leaf w7mb_0) (.leaf w7mb_4)) (.leaf w7mb_2)) (.node (.node (.leaf w7mb_1) (.leaf w7mb_5)) (.leaf w7mb_3))
def w7rb_0 : List ℤ := [3224394870101639169, 4805913860898817, 18844620, 2, 2, 2, 0, 0]
def w7rb_1 : List ℤ := [3224394870101639169, 5229139451707393, 26218709, 2, 2, 0, 0, 0]
def w7rb_2 : List ℤ := [3224394870101639169, 5668815488679937, 35965782, 2, 0, 0, 0, 0]
def w7rb_3 : List ℤ := [3224394861511704577, 6124537196314625, 48690584, 0, 0, 0, 0, 0]
def w7rb_4 : List ℤ := [3224394861511704577, 6595893448933377, 0, 0, 0, 0, 0, 0]
def w7rb_5 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.node (.leaf w7rb_0) (.leaf w7rb_4)) (.leaf w7rb_2)) (.node (.node (.leaf w7rb_1) (.leaf w7rb_5)) (.leaf w7rb_3))
def w7cc_0 : List ℤ := [81264996534966]
def w7cc_1 : List ℤ := [178778416424952, 3320161659]
def w7cc_2 : List ℤ := [94225870163177, 22476317297, 3921]
def w7cc_3 : List ℤ := [175836520396049, 872689483, 1452, 0]
def w7cc_4 : List ℤ := [13249835721608, 5238353578, 10532, 0, 0]
def w7cc_5 : List ℤ := [183202601721862, 3341965517932, 916, 0, 0, 0]
def w7ccT : RowTree := .node (.node (.node (.leaf w7cc_0) (.leaf w7cc_4)) (.leaf w7cc_2)) (.node (.node (.leaf w7cc_1) (.leaf w7cc_5)) (.leaf w7cc_3))
def w7far_0 : List ℤ := [0]
def w7far_1 : List ℤ := [0]
def w7far_2 : List ℤ := [0]
def w7far_3 : List ℤ := [0]
def w7far_4 : List ℤ := [0]
def w7far_5 : List ℤ := [0]
def w7farT : RowTree := .node (.node (.node (.leaf w7far_0) (.leaf w7far_4)) (.leaf w7far_2)) (.node (.node (.leaf w7far_1) (.leaf w7far_5)) (.leaf w7far_3))
def w7Sigma : ℤ := 476921902211421176118968
def w7Mu : ℤ := 265112983168720827572284
def w7C (k i : ℕ) : ℤ := w7ccT.get2 i (i - k)
def w7Wt : List ℕ := [152, 152, 152, 152, 256, 152]
def w7wt (i : ℕ) : ℕ := w7Wt.getD i 1
theorem w7_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w7wt w7mbT.get2)
    (scaleBand w7wt w7rbT.get2) (scaleFar w7wt 256 (fun i => w7farT.get2 i 0)) w7Sigma w7C w7Mu = true := by decide +kernel
theorem w7_wt : ∀ i < 6, 0 < w7wt i ∧ w7wt i ≤ 256 := by decide +kernel
theorem w7_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w7farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w7Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w7wt 256 (fun i hi => (w7_wt i hi).1) (fun i hi => (w7_wt i hi).2) (by decide)
    (by decide) (by decide) w7_check W hWs hnear hfar x

def w8mb_0 : List ℤ := [19050961299928124448, 9564994490734402, 1669111813, 0, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [28428795956954002883, 85217616500303, 2454609976, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [33565573343251645436, 54993282602774797, 318175087, 0, 0, 0, 0, 0]
def w8mb_3 : List ℤ := [3302698121049174413, (-1563551049038), 383297411, 0, 0, 0, 0, 0]
def w8mb_4 : List ℤ := [3419613237417131295, 61017618915225394, 3774510274, 0, 0, 0, 0, 0]
def w8mb_5 : List ℤ := [26521992504928517841, 20783395895874649, 2890283903, 0, 0, 0, 0, 0]
def w8mb_6 : List ℤ := [15947672712405186453, 19977986067105011, 3176481136, 0, 0, 0, 0, 0]
def w8mb_7 : List ℤ := [14308092880557963784, 49032908802665, 2809885139, 0, 0, 0, 0, 0]
def w8mb_8 : List ℤ := [10862973710837968734, 34778178941212395, 11190068181, 0, 0, 0, 0, 0]
def w8mb_9 : List ℤ := [34808849729977202458, 238407510743141, 2748444133, 0, 0, 0, 0, 0]
def w8mb_10 : List ℤ := [7324404900778922255, 117319237412659720, 2990921400, 0, 0, 0, 0, 0]
def w8mb_11 : List ℤ := [6340739137162865370, 33008112065965535, 0, 0, 0, 0, 0, 0]
def w8mb_12 : List ℤ := [12941005659335869452, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.node (.node (.leaf w8mb_0) (.leaf w8mb_8)) (.node (.leaf w8mb_4) (.leaf w8mb_12))) (.node (.node (.leaf w8mb_2) (.leaf w8mb_10)) (.leaf w8mb_6))) (.node (.node (.node (.leaf w8mb_1) (.leaf w8mb_9)) (.leaf w8mb_5)) (.node (.node (.leaf w8mb_3) (.leaf w8mb_11)) (.leaf w8mb_7)))
def w8rb_0 : List ℤ := [3224394870101639169, 8629346151432193, 186925440, 2, 2, 2, 2, 2]
def w8rb_1 : List ℤ := [3224394861511704577, 9172639029395457, 237603168, 2, 2, 2, 2, 2]
def w8rb_2 : List ℤ := [3224394861511704577, 9729081939591169, 299494271, 2, 2, 2, 2, 2]
def w8rb_3 : List ℤ := [3224394861511704577, 10298271641632769, 374527743, 2, 2, 2, 2, 2]
def w8rb_4 : List ℤ := [3224394861511704577, 10879810783936513, 464867758, 2, 2, 2, 2, 2]
def w8rb_5 : List ℤ := [3224394861511704577, 11473308423815169, 572929513, 2, 2, 2, 2, 2]
def w8rb_6 : List ℤ := [3224394870101639169, 12078380681789441, 701394952, 2, 2, 2, 2, 0]
def w8rb_7 : List ℤ := [3224394870101639169, 12694651043577857, 853228323, 2, 2, 2, 0, 0]
def w8rb_8 : List ℤ := [3224394870101639169, 13321750762749953, 1031691451, 3, 2, 0, 0, 0]
def w8rb_9 : List ℤ := [3224394861511704577, 13959319196270593, 1240358725, 4, 0, 0, 0, 0]
def w8rb_10 : List ℤ := [3224394861511704577, 14607003821277185, 1483131645, 0, 0, 0, 0, 0]
def w8rb_11 : List ℤ := [3224394861511704577, 15264460604178433, 0, 0, 0, 0, 0, 0]
def w8rb_12 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.node (.node (.leaf w8rb_0) (.leaf w8rb_8)) (.node (.leaf w8rb_4) (.leaf w8rb_12))) (.node (.node (.leaf w8rb_2) (.leaf w8rb_10)) (.leaf w8rb_6))) (.node (.node (.node (.leaf w8rb_1) (.leaf w8rb_9)) (.leaf w8rb_5)) (.node (.node (.leaf w8rb_3) (.leaf w8rb_11)) (.leaf w8rb_7)))
def w8cc_0 : List ℤ := [183546158350223]
def w8cc_1 : List ℤ := [231956742388694, 111886195202]
def w8cc_2 : List ℤ := [254601090219981, 788786479, 19524]
def w8cc_3 : List ℤ := [1658508241008, 655915442373, 32135, 0]
def w8cc_4 : List ℤ := [9601796027941, (-2862813543), 2683, 0, 0]
def w8cc_5 : List ℤ := [222517549476898, 13643941875709, 701805, 0, 0, 0]
def w8cc_6 : List ℤ := [164299347321292, 200534551100, 844005, 0, 0, 0, 0]
def w8cc_7 : List ℤ := [153203807447796, 261067582749, 27888, 0, 0, 0, 0, 0]
def w8cc_8 : List ℤ := [126775583603699, 687155671, 41510, 0, 0, 0, 0, 0]
def w8cc_9 : List ℤ := [259771781381249, 588990513013, 39378, 0, 0, 0, 0, 0]
def w8cc_10 : List ℤ := [92028139912112, 1970447855, 189511, 0, 0, 0, 0, 0]
def w8cc_11 : List ℤ := [79667621675110, 2737068506929, 22716, 0, 0, 0, 0, 0]
def w8cc_12 : List ℤ := [143373387674272, 889561363757, 69778, 0, 0, 0, 0, 0]
def w8ccT : RowTree := .node (.node (.node (.node (.leaf w8cc_0) (.leaf w8cc_8)) (.node (.leaf w8cc_4) (.leaf w8cc_12))) (.node (.node (.leaf w8cc_2) (.leaf w8cc_10)) (.leaf w8cc_6))) (.node (.node (.node (.leaf w8cc_1) (.leaf w8cc_9)) (.leaf w8cc_5)) (.node (.node (.leaf w8cc_3) (.leaf w8cc_11)) (.leaf w8cc_7)))
def w8far_0 : List ℤ := [10]
def w8far_1 : List ℤ := [8]
def w8far_2 : List ℤ := [6]
def w8far_3 : List ℤ := [4]
def w8far_4 : List ℤ := [2]
def w8far_5 : List ℤ := [0]
def w8far_6 : List ℤ := [0]
def w8far_7 : List ℤ := [0]
def w8far_8 : List ℤ := [2]
def w8far_9 : List ℤ := [4]
def w8far_10 : List ℤ := [6]
def w8far_11 : List ℤ := [8]
def w8far_12 : List ℤ := [10]
def w8farT : RowTree := .node (.node (.node (.node (.leaf w8far_0) (.leaf w8far_8)) (.node (.leaf w8far_4) (.leaf w8far_12))) (.node (.node (.leaf w8far_2) (.leaf w8far_10)) (.leaf w8far_6))) (.node (.node (.node (.leaf w8far_1) (.leaf w8far_9)) (.leaf w8far_5)) (.node (.node (.leaf w8far_3) (.leaf w8far_11)) (.leaf w8far_7)))
def w8Sigma : ℤ := 216397087765713803520665
def w8Mu : ℤ := 4155158637775792275892
def w8C (k i : ℕ) : ℤ := w8ccT.get2 i (i - k)
def w8Wt : List ℕ := [181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181, 181]
def w8wt (i : ℕ) : ℕ := w8Wt.getD i 1
theorem w8_check : gramBandCheck 13 (64 + 2 * 8) 48 8 8 (scaleBand w8wt w8mbT.get2)
    (scaleBand w8wt w8rbT.get2) (scaleFar w8wt 256 (fun i => w8farT.get2 i 0)) w8Sigma w8C w8Mu = true := by decide +kernel
theorem w8_wt : ∀ i < 13, 0 < w8wt i ∧ w8wt i ≤ 256 := by decide +kernel
theorem w8_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 13, ∀ j < 13, near 8 i j → |W i j - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 13, ∑ j ∈ (range 13).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w8farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 13, x i ^ 2 ≤ qform 13 W x :=
  gramBand_scaled w8wt 256 (fun i hi => (w8_wt i hi).1) (fun i hi => (w8_wt i hi).2) (by decide)
    (by decide) (by decide) w8_check W hWs hnear hfar x

def w9mb_0 : List ℤ := [10644761689914490411, 2475333899993989, 37481892281, 0, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [35761232448688665881, 6855788195596786, 38760577734, 0, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [31687286748126907067, 215922631157786, 19814715961, 0, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [14294735478658489775, 44974707673917748, 53254343572, 0, 0, 0, 0, 0]
def w9mb_4 : List ℤ := [32945659232666801143, 6504039241046821, 0, 0, 0, 0, 0, 0]
def w9mb_5 : List ℤ := [33288503970091621354, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.node (.leaf w9mb_0) (.leaf w9mb_4)) (.leaf w9mb_2)) (.node (.node (.leaf w9mb_1) (.leaf w9mb_5)) (.leaf w9mb_3))
def w9rb_0 : List ℤ := [3224394861511704577, 17985422109966337, 3369772913, 20, 2, 2, 0, 0]
def w9rb_1 : List ℤ := [3224394861511704577, 18686873417285633, 3919148321, 28, 2, 0, 0, 0]
def w9rb_2 : List ℤ := [3224394861511704577, 19396209110155265, 4540221513, 38, 0, 0, 0, 0]
def w9rb_3 : List ℤ := [3224394870101639169, 20113143875239937, 5239974521, 0, 0, 0, 0, 0]
def w9rb_4 : List ℤ := [3224394861511704577, 20837400183832577, 0, 0, 0, 0, 0, 0]
def w9rb_5 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.node (.leaf w9rb_0) (.leaf w9rb_4)) (.leaf w9rb_2)) (.node (.node (.leaf w9rb_1) (.leaf w9rb_5)) (.leaf w9rb_3))
def w9cc_0 : List ℤ := [17834089837680]
def w9cc_1 : List ℤ := [258762650031141, 500658040663]
def w9cc_2 : List ℤ := [233715322486556, 80262479655, 7581042]
def w9cc_3 : List ℤ := [43926244792272, 2798773828, 453780, 0]
def w9cc_4 : List ℤ := [241695400748164, 3101709513993, 256837, 0, 0]
def w9cc_5 : List ℤ := [243979150509254, 81521350554, 3672720, 0, 0, 0]
def w9ccT : RowTree := .node (.node (.node (.leaf w9cc_0) (.leaf w9cc_4)) (.leaf w9cc_2)) (.node (.node (.leaf w9cc_1) (.leaf w9cc_5)) (.leaf w9cc_3))
def w9far_0 : List ℤ := [0]
def w9far_1 : List ℤ := [0]
def w9far_2 : List ℤ := [0]
def w9far_3 : List ℤ := [0]
def w9far_4 : List ℤ := [0]
def w9far_5 : List ℤ := [0]
def w9farT : RowTree := .node (.node (.node (.leaf w9far_0) (.leaf w9far_4)) (.leaf w9far_2)) (.node (.node (.leaf w9far_1) (.leaf w9far_5)) (.leaf w9far_3))
def w9Sigma : ℤ := 692761971611907891038679
def w9Mu : ℤ := 480458112149467348798422
def w9C (k i : ℕ) : ℤ := w9ccT.get2 i (i - k)
def w9Wt : List ℕ := [256, 215, 215, 215, 215, 215]
def w9wt (i : ℕ) : ℕ := w9Wt.getD i 1
theorem w9_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w9wt w9mbT.get2)
    (scaleBand w9wt w9rbT.get2) (scaleFar w9wt 256 (fun i => w9farT.get2 i 0)) w9Sigma w9C w9Mu = true := by decide +kernel
theorem w9_wt : ∀ i < 6, 0 < w9wt i ∧ w9wt i ≤ 256 := by decide +kernel
theorem w9_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w9mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w9rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w9farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w9Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w9wt 256 (fun i hi => (w9_wt i hi).1) (fun i hi => (w9_wt i hi).2) (by decide)
    (by decide) (by decide) w9_check W hWs hnear hfar x

def w10mb_0 : List ℤ := [34791571292002724382, 10698157965833764, 111161279696, 0, 0, 0, 0, 0]
def w10mb_1 : List ℤ := [35049543657182239231, 3924974531201973, 130942137583, 0, 0, 0, 0, 0]
def w10mb_2 : List ℤ := [36547850240224031426, 52548720934898655, 68958901020, 0, 0, 0, 0, 0]
def w10mb_3 : List ℤ := [16873287523743841546, 1514649930602518, 0, 0, 0, 0, 0, 0]
def w10mb_4 : List ℤ := [36483107319426886364, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .node (.node (.node (.leaf w10mb_0) (.leaf w10mb_4)) (.leaf w10mb_2)) (.node (.leaf w10mb_1) (.leaf w10mb_3))
def w10rb_0 : List ℤ := [3224394861511704577, 23802366700552193, 10194144833, 220, 2, 0, 0, 0]
def w10rb_1 : List ℤ := [3224394861511704577, 24559341365362689, 11537461489, 290, 0, 0, 0, 0]
def w10rb_2 : List ℤ := [3224394861511704577, 25322134033137665, 13020913985, 0, 0, 0, 0, 0]
def w10rb_3 : List ℤ := [3224394870101639169, 26090519318757377, 0, 0, 0, 0, 0, 0]
def w10rb_4 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .node (.node (.node (.leaf w10rb_0) (.leaf w10rb_4)) (.leaf w10rb_2)) (.node (.leaf w10rb_1) (.leaf w10rb_3))
def w10cc_0 : List ℤ := [99224933684822]
def w10cc_1 : List ℤ := [101718618939147, 231486287176]
def w10cc_2 : List ℤ := [116352201684644, 82846361519, 2405303]
def w10cc_3 : List ℤ := [24181007091845, 1371469057775, 3909106, 0]
def w10cc_4 : List ℤ := [115970673272483, 190211246183, 1272485, 0, 0]
def w10ccT : RowTree := .node (.node (.node (.leaf w10cc_0) (.leaf w10cc_4)) (.leaf w10cc_2)) (.node (.leaf w10cc_1) (.leaf w10cc_3))
def w10far_0 : List ℤ := [0]
def w10far_1 : List ℤ := [0]
def w10far_2 : List ℤ := [0]
def w10far_3 : List ℤ := [0]
def w10far_4 : List ℤ := [0]
def w10farT : RowTree := .node (.node (.node (.leaf w10far_0) (.leaf w10far_4)) (.leaf w10far_2)) (.node (.leaf w10far_1) (.leaf w10far_3))
def w10Sigma : ℤ := 1096856934496037353493329
def w10Mu : ℤ := 883160735048741057253146
def w10C (k i : ℕ) : ℤ := w10ccT.get2 i (i - k)
def w10Wt : List ℕ := [181, 181, 181, 256, 181]
def w10wt (i : ℕ) : ℕ := w10Wt.getD i 1
theorem w10_check : gramBandCheck 5 (64 + 2 * 8) 48 8 8 (scaleBand w10wt w10mbT.get2)
    (scaleBand w10wt w10rbT.get2) (scaleFar w10wt 256 (fun i => w10farT.get2 i 0)) w10Sigma w10C w10Mu = true := by decide +kernel
theorem w10_wt : ∀ i < 5, 0 < w10wt i ∧ w10wt i ≤ 256 := by decide +kernel
theorem w10_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 5, ∀ j < 5, near 8 i j → |W i j - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w10farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w10Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 5, x i ^ 2 ≤ qform 5 W x :=
  gramBand_scaled w10wt 256 (fun i hi => (w10_wt i hi).1) (fun i hi => (w10_wt i hi).2) (by decide)
    (by decide) (by decide) w10_check W hWs hnear hfar x

def w11mb_0 : List ℤ := [8977132854894832436, 14190652856249677, 226513464241, 0, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [31699906287548308236, 580309294033338, 38667082873, 0, 0, 0, 0, 0]
def w11mb_2 : List ℤ := [4974930333201672833, 221234305296472003, 271883796344, 0, 0, 0, 0, 0]
def w11mb_3 : List ℤ := [30838035232348585445, 1033711855348243, 301870918283, 0, 0, 0, 0, 0]
def w11mb_4 : List ℤ := [31233384864524691353, 23801882388062320, 0, 0, 0, 0, 0, 0]
def w11mb_5 : List ℤ := [36593673407120065750, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.node (.node (.leaf w11mb_0) (.leaf w11mb_4)) (.leaf w11mb_2)) (.node (.node (.leaf w11mb_1) (.leaf w11mb_5)) (.leaf w11mb_3))
def w11rb_0 : List ℤ := [3224394861511704577, 29215715496034305, 22930082721, 1335, 2, 2, 0, 0]
def w11rb_1 : List ℤ := [3224394870101639169, 30008916163166209, 25495089025, 1691, 2, 0, 0, 0]
def w11rb_2 : List ℤ := [3224394861511704577, 30806494274387969, 28285036609, 2132, 0, 0, 0, 0]
def w11rb_3 : List ℤ := [3224394870101639169, 31608268031787009, 31314001089, 0, 0, 0, 0, 0]
def w11rb_4 : List ℤ := [3224394861511704577, 32414061744357377, 0, 0, 0, 0, 0, 0]
def w11rb_5 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.node (.node (.leaf w11rb_0) (.leaf w11rb_4)) (.leaf w11rb_2)) (.node (.node (.leaf w11rb_1) (.leaf w11rb_5)) (.leaf w11rb_3))
def w11cc_0 : List ℤ := [37224232433628]
def w11cc_1 : List ℤ := [188982350227668, 577223137747]
def w11cc_2 : List ℤ := [9100158207490, 7830673847, 15517857]
def w11cc_3 : List ℤ := [174815460954372, 61996477157034, 309804, 0]
def w11cc_4 : List ℤ := [187168656336839, 8926354797, 76189981, 0, 0]
def w11cc_5 : List ℤ := [207836897031400, 192550782782, 2614620, 0, 0, 0]
def w11ccT : RowTree := .node (.node (.node (.leaf w11cc_0) (.leaf w11cc_4)) (.leaf w11cc_2)) (.node (.node (.leaf w11cc_1) (.leaf w11cc_5)) (.leaf w11cc_3))
def w11far_0 : List ℤ := [0]
def w11far_1 : List ℤ := [0]
def w11far_2 : List ℤ := [0]
def w11far_3 : List ℤ := [0]
def w11far_4 : List ℤ := [0]
def w11far_5 : List ℤ := [0]
def w11farT : RowTree := .node (.node (.node (.leaf w11far_0) (.leaf w11far_4)) (.leaf w11far_2)) (.node (.node (.leaf w11far_1) (.leaf w11far_5)) (.leaf w11far_3))
def w11Sigma : ℤ := 324773409122597195376885
def w11Mu : ℤ := 111093016234733465926754
def w11C (k i : ℕ) : ℤ := w11ccT.get2 i (i - k)
def w11Wt : List ℕ := [152, 152, 256, 152, 152, 152]
def w11wt (i : ℕ) : ℕ := w11Wt.getD i 1
theorem w11_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w11wt w11mbT.get2)
    (scaleBand w11wt w11rbT.get2) (scaleFar w11wt 256 (fun i => w11farT.get2 i 0)) w11Sigma w11C w11Mu = true := by decide +kernel
theorem w11_wt : ∀ i < 6, 0 < w11wt i ∧ w11wt i ≤ 256 := by decide +kernel
theorem w11_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w11farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w11Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w11wt 256 (fun i hi => (w11_wt i hi).1) (fun i hi => (w11_wt i hi).2) (by decide)
    (by decide) (by decide) w11_check W hWs hnear hfar x

def w12mb_0 : List ℤ := [33866616640326032433, 18399746561621693, 577923911040, 64, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [36862832429993017477, 244468286801810291, 98494291002, 0, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [5654417140894348834, 1306676863540583, 628517558699, 8, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [33608154811229996601, 21957857966791442, 754973742103, 2, 0, 0, 0, 0]
def w12mb_4 : List ℤ := [36890390958488453724, 5951292330690087, 445027296336, 44, 0, 0, 0, 0]
def w12mb_5 : List ℤ := [20117172435713901997, 81066947477930622, 708508451766, 90, 0, 0, 0, 0]
def w12mb_6 : List ℤ := [29355811297147855269, 143895341714495440, 445868828998, 174, 0, 0, 0, 0]
def w12mb_7 : List ℤ := [16783844756508161994, 235953856930681636, 223577644125, (-1), 0, 0, 0, 0]
def w12mb_8 : List ℤ := [7734724107236970440, (-21635846717089), 161389593774, 324, 0, 0, 0, 0]
def w12mb_9 : List ℤ := [5287820349892931291, 309718674077753949, 357986747379, 603, 0, 0, 0, 0]
def w12mb_10 : List ℤ := [10814036085360509489, 500022279664099740, 215562411540, 0, 0, 0, 0, 0]
def w12mb_11 : List ℤ := [5892894077401662927, 470394526037925, 1043861211976, 543, 0, 0, 0, 0]
def w12mb_12 : List ℤ := [26926405231262403512, 334568575565252267, 311396671816, 3, 0, 0, 0, 0]
def w12mb_13 : List ℤ := [7334183594089073175, 1832756824785295, 1482466995422, 65, 0, 0, 0, 0]
def w12mb_14 : List ℤ := [32920298758299211690, 28881305255669969, 1045026900802, 250, 0, 0, 0, 0]
def w12mb_15 : List ℤ := [21666216443559832338, 96781890195611172, 540206199683, 1549, 0, 0, 0, 0]
def w12mb_16 : List ℤ := [10468039135876571002, 532473367878610501, 451681880498, 1110, 0, 0, 0, 0]
def w12mb_17 : List ℤ := [8000353111673262873, 336234912038431270, 398615553033, 0, 0, 0, 0, 0]
def w12mb_18 : List ℤ := [6588013535072072839, 5050545593626, 475361427691, 1474, 0, 0, 0, 0]
def w12mb_19 : List ℤ := [7501329807401639463, 332584017602656202, 2486622093994, 97, 0, 0, 0, 0]
def w12mb_20 : List ℤ := [36368650206248280843, 19139622869039586, 2517106570619, 321, 0, 0, 0, 0]
def w12mb_21 : List ℤ := [34515691257866015721, 56401641193675979, 2659712893069, 141, 0, 0, 0, 0]
def w12mb_22 : List ℤ := [34042736931461344558, 22351481546686451, 2993966957896, 0, 0, 0, 0, 0]
def w12mb_23 : List ℤ := [35995197903330393486, 362599434145471802, 0, 0, 0, 0, 0, 0]
def w12mb_24 : List ℤ := [7508556670169685176, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.node (.node (.node (.leaf w12mb_0) (.leaf w12mb_16)) (.node (.leaf w12mb_8) (.leaf w12mb_24))) (.node (.node (.leaf w12mb_4) (.leaf w12mb_20)) (.leaf w12mb_12))) (.node (.node (.node (.leaf w12mb_2) (.leaf w12mb_18)) (.leaf w12mb_10)) (.node (.node (.leaf w12mb_6) (.leaf w12mb_22)) (.leaf w12mb_14)))) (.node (.node (.node (.node (.leaf w12mb_1) (.leaf w12mb_17)) (.leaf w12mb_9)) (.node (.node (.leaf w12mb_5) (.leaf w12mb_21)) (.leaf w12mb_13))) (.node (.node (.node (.leaf w12mb_3) (.leaf w12mb_19)) (.leaf w12mb_11)) (.node (.node (.leaf w12mb_7) (.leaf w12mb_23)) (.leaf w12mb_15))))
def w12rb_0 : List ℤ := [3224394861511704577, 35674104728125441, 50570980097, 11, 2, 2, 2, 2]
def w12rb_1 : List ℤ := [3224394861511704577, 36497544179613697, 55356990209, 14, 2, 2, 2, 2]
def w12rb_2 : List ℤ := [3224394861511704577, 37324056344657921, 60494177153, 16, 2, 2, 2, 2]
def w12rb_3 : List ℤ := [3224394861511704577, 38153500361752577, 66000477569, 19, 2, 2, 2, 2]
def w12rb_4 : List ℤ := [3224394861511704577, 38985739261706241, 71894295681, 23, 2, 2, 2, 2]
def w12rb_5 : List ℤ := [3224394870101639169, 39820640571621377, 78194496513, 27, 2, 2, 2, 2]
def w12rb_6 : List ℤ := [3224394870101639169, 40658075845132289, 84920402689, 33, 2, 2, 2, 2]
def w12rb_7 : List ℤ := [3224394870101639169, 41497920461078529, 92091787393, 39, 2, 2, 2, 2]
def w12rb_8 : List ℤ := [3224394861511704577, 42340053824831489, 99728869377, 46, 2, 2, 2, 2]
def w12rb_9 : List ℤ := [3224394861511704577, 43184359166967809, 107852305153, 55, 2, 2, 2, 2]
def w12rb_10 : List ℤ := [3224394870101639169, 44030723073507329, 116483184129, 65, 2, 2, 2, 2]
def w12rb_11 : List ℤ := [3224394861511704577, 44879035821457409, 125643022337, 76, 2, 2, 2, 2]
def w12rb_12 : List ℤ := [3224394870101639169, 45729191177486337, 135353752321, 90, 2, 2, 2, 2]
def w12rb_13 : List ℤ := [3224394861511704577, 46581085861052417, 145637720065, 105, 2, 2, 2, 2]
def w12rb_14 : List ℤ := [3224394870101639169, 47434620081274881, 156517672961, 124, 2, 2, 2, 2]
def w12rb_15 : List ℤ := [3224394861511704577, 48289697067171841, 168016755969, 145, 2, 2, 2, 2]
def w12rb_16 : List ℤ := [3224394870101639169, 49146222933442561, 180158503425, 169, 2, 2, 2, 2]
def w12rb_17 : List ℤ := [3224394861511704577, 50004106948902913, 192966828545, 196, 2, 2, 2, 2]
def w12rb_18 : List ℤ := [3224394861511704577, 50863260664070145, 206466017793, 228, 2, 2, 2, 0]
def w12rb_19 : List ℤ := [3224394861511704577, 51723599119122433, 220680720897, 264, 2, 2, 0, 0]
def w12rb_20 : List ℤ := [3224394861511704577, 52585039233286145, 235635945473, 306, 2, 0, 0, 0]
def w12rb_21 : List ℤ := [3224394861511704577, 53447500878577665, 251357043201, 353, 0, 0, 0, 0]
def w12rb_22 : List ℤ := [3224394861511704577, 54310906477150209, 267869706753, 0, 0, 0, 0, 0]
def w12rb_23 : List ℤ := [3224394861511704577, 55175180464422913, 0, 0, 0, 0, 0, 0]
def w12rb_24 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.node (.node (.node (.leaf w12rb_0) (.leaf w12rb_16)) (.node (.leaf w12rb_8) (.leaf w12rb_24))) (.node (.node (.leaf w12rb_4) (.leaf w12rb_20)) (.leaf w12rb_12))) (.node (.node (.node (.leaf w12rb_2) (.leaf w12rb_18)) (.leaf w12rb_10)) (.node (.node (.leaf w12rb_6) (.leaf w12rb_22)) (.leaf w12rb_14)))) (.node (.node (.node (.node (.leaf w12rb_1) (.leaf w12rb_17)) (.leaf w12rb_9)) (.node (.node (.leaf w12rb_5) (.leaf w12rb_21)) (.leaf w12rb_13))) (.node (.node (.node (.leaf w12rb_3) (.leaf w12rb_19)) (.leaf w12rb_11)) (.node (.node (.leaf w12rb_7) (.leaf w12rb_23)) (.leaf w12rb_15))))
def w12cc_0 : List ℤ := [350889445286857]
def w12cc_1 : List ℤ := [368558333429261, 225217118378]
def w12cc_2 : List ℤ := [42201539270680, 2848893105632, 7073921]
def w12cc_3 : List ℤ := [349059228781007, 132984038554, 1147796, 0]
def w12cc_4 : List ℤ := [368689910188251, 270178426969, 63965969, 0, 0]
def w12cc_5 : List ℤ := [252754293060177, 69328188033, 9289505, 0, 0, 0]
def w12cc_6 : List ℤ := [321800107095258, 1377542923720, 5184242, 0, 0, 0, 0]
def w12cc_7 : List ℤ := [222598582809441, 1920526924942, 12039442, 0, 0, 0, 0, 0]
def w12cc_8 : List ℤ := [103248193846021, 4552652917476, 5950874, 0, 0, 0, 0, 0]
def w12cc_9 : List ℤ := [12818006912570, (-900208420), 4313858, 0, 0, 0, 0, 0]
def w12cc_10 : List ℤ := [114551343347281, 103778347539036, 6713561, 0, 0, 0, 0, 0]
def w12cc_11 : List ℤ := [48959771477751, 18747636014460, 119951673, 0, 0, 0, 0, 0]
def w12cc_12 : List ℤ := [305089296636247, 41261989616, 8082258, 0, 0, 0, 0, 0]
def w12cc_13 : List ℤ := [94350597954486, 4709968859566, 91572114, 0, 0, 0, 0, 0]
def w12cc_14 : List ℤ := [344685965997823, 83429359721, 4383761, 0, 0, 0, 0, 0]
def w12cc_15 : List ℤ := [265452516716746, 359876142766, 67483910, 0, 0, 0, 0, 0]
def w12cc_16 : List ℤ := [149531131671964, 1565911122977, 13021581, 0, 0, 0, 0, 0]
def w12cc_17 : List ℤ := [107341070308974, 15294177618878, 8740426, 0, 0, 0, 0, 0]
def w12cc_18 : List ℤ := [74173394081584, 13453543442421, 12973612, 0, 0, 0, 0, 0]
def w12cc_19 : List ℤ := [97969222016486, 289555987, 15949541, 0, 0, 0, 0, 0]
def w12cc_20 : List ℤ := [365187869782205, 14580471798861, 27525527, 0, 0, 0, 0, 0]
def w12cc_21 : List ℤ := [354413483675735, 225096372621, 109013426, 0, 0, 0, 0, 0]
def w12cc_22 : List ℤ := [351524913566983, 683504462617, 29603640, 0, 0, 0, 0, 0]
def w12cc_23 : List ℤ := [363247153097708, 273092621674, 32231787, 0, 0, 0, 0, 0]
def w12cc_24 : List ℤ := [99066941124055, 4287308759153, 36580594, 0, 0, 0, 0, 0]
def w12ccT : RowTree := .node (.node (.node (.node (.node (.leaf w12cc_0) (.leaf w12cc_16)) (.node (.leaf w12cc_8) (.leaf w12cc_24))) (.node (.node (.leaf w12cc_4) (.leaf w12cc_20)) (.leaf w12cc_12))) (.node (.node (.node (.leaf w12cc_2) (.leaf w12cc_18)) (.leaf w12cc_10)) (.node (.node (.leaf w12cc_6) (.leaf w12cc_22)) (.leaf w12cc_14)))) (.node (.node (.node (.node (.leaf w12cc_1) (.leaf w12cc_17)) (.leaf w12cc_9)) (.node (.node (.leaf w12cc_5) (.leaf w12cc_21)) (.leaf w12cc_13))) (.node (.node (.node (.leaf w12cc_3) (.leaf w12cc_19)) (.leaf w12cc_11)) (.node (.node (.leaf w12cc_7) (.leaf w12cc_23)) (.leaf w12cc_15))))
def w12far_0 : List ℤ := [34]
def w12far_1 : List ℤ := [32]
def w12far_2 : List ℤ := [30]
def w12far_3 : List ℤ := [28]
def w12far_4 : List ℤ := [26]
def w12far_5 : List ℤ := [24]
def w12far_6 : List ℤ := [22]
def w12far_7 : List ℤ := [20]
def w12far_8 : List ℤ := [20]
def w12far_9 : List ℤ := [20]
def w12far_10 : List ℤ := [20]
def w12far_11 : List ℤ := [20]
def w12far_12 : List ℤ := [20]
def w12far_13 : List ℤ := [20]
def w12far_14 : List ℤ := [20]
def w12far_15 : List ℤ := [20]
def w12far_16 : List ℤ := [20]
def w12far_17 : List ℤ := [20]
def w12far_18 : List ℤ := [22]
def w12far_19 : List ℤ := [24]
def w12far_20 : List ℤ := [26]
def w12far_21 : List ℤ := [28]
def w12far_22 : List ℤ := [30]
def w12far_23 : List ℤ := [32]
def w12far_24 : List ℤ := [34]
def w12farT : RowTree := .node (.node (.node (.node (.node (.leaf w12far_0) (.leaf w12far_16)) (.node (.leaf w12far_8) (.leaf w12far_24))) (.node (.node (.leaf w12far_4) (.leaf w12far_20)) (.leaf w12far_12))) (.node (.node (.node (.leaf w12far_2) (.leaf w12far_18)) (.leaf w12far_10)) (.node (.node (.leaf w12far_6) (.leaf w12far_22)) (.leaf w12far_14)))) (.node (.node (.node (.node (.leaf w12far_1) (.leaf w12far_17)) (.leaf w12far_9)) (.node (.node (.leaf w12far_5) (.leaf w12far_21)) (.leaf w12far_13))) (.node (.node (.node (.leaf w12far_3) (.leaf w12far_19)) (.leaf w12far_11)) (.node (.node (.leaf w12far_7) (.leaf w12far_23)) (.leaf w12far_15))))
def w12Sigma : ℤ := 5273527697352916768
def w12Mu : ℤ := 1939646497542465169
def w12C (k i : ℕ) : ℤ := w12ccT.get2 i (i - k)
theorem w12_check : gramBandCheck 25 64 48 8 8 w12mbT.get2 w12rbT.get2 (fun i => w12farT.get2 i 0) w12Sigma w12C w12Mu = true := by
  decide +kernel
theorem w12_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 25, ∀ j < 25, near 8 i j → |W i j - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 25, ∑ j ∈ (range 25).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w12farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w12Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 25, x i ^ 2 ≤ qform 25 W x :=
  (gramBand_blocks (by decide) (by decide) w12_check W hWs hnear hfar).2 x

def w13mb_0 : List ℤ := [31600823484858745400, 254139870798512280, 1503607282690, 331, 0, 0, 0, 0]
def w13mb_1 : List ℤ := [13248902671518408712, 25307173791102865, 4268270775659, 94, 0, 0, 0, 0]
def w13mb_2 : List ℤ := [35696017152162766957, 6072043204652549, 1437300300784, 6110, 0, 0, 0, 0]
def w13mb_3 : List ℤ := [11451781766895880224, 358104491345436274, 4297292694240, 56, 0, 0, 0, 0]
def w13mb_4 : List ℤ := [32014645057339255808, 2905061724357617, 2371859000756, 0, 0, 0, 0, 0]
def w13mb_5 : List ℤ := [16857425665560302933, 237422289103527786, 0, 0, 0, 0, 0, 0]
def w13mb_6 : List ℤ := [36922197277731259889, 0, 0, 0, 0, 0, 0, 0]
def w13mbT : RowTree := .node (.node (.node (.leaf w13mb_0) (.leaf w13mb_4)) (.node (.leaf w13mb_2) (.leaf w13mb_6))) (.node (.node (.leaf w13mb_1) (.leaf w13mb_5)) (.leaf w13mb_3))
def w13rb_0 : List ℤ := [3224394870101639169, 58639535042461697, 363228406273, 802, 2, 2, 2, 0]
def w13rb_1 : List ℤ := [3224394861511704577, 59507100451078145, 385047905281, 913, 2, 2, 0, 0]
def w13rb_2 : List ℤ := [3224394861511704577, 60375128508203009, 407847582721, 1038, 2, 0, 0, 0]
def w13rb_3 : List ℤ := [3224394870101639169, 61243559084294145, 431655528449, 1179, 0, 0, 0, 0]
def w13rb_4 : List ℤ := [3224394861511704577, 62112332989333505, 456500096001, 0, 0, 0, 0, 0]
def w13rb_5 : List ℤ := [3224394870101639169, 62981393851875329, 0, 0, 0, 0, 0, 0]
def w13rb_6 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w13rbT : RowTree := .node (.node (.node (.leaf w13rb_0) (.leaf w13rb_4)) (.node (.leaf w13rb_2) (.leaf w13rb_6))) (.node (.node (.leaf w13rb_1) (.leaf w13rb_5)) (.leaf w13rb_3))
def w13cc_0 : List ℤ := [295270433162417]
def w13cc_1 : List ℤ := [89969341357922, 3696687209751]
def w13cc_2 : List ℤ := [323278293340522, 1208116023694, 21871286]
def w13cc_3 : List ℤ := [19355919497343, 80670373967, 203759226, 0]
def w13cc_4 : List ℤ := [287001601638184, 79461328486620, 19095491, 0, 0]
def w13cc_5 : List ℤ := [153547375398417, 43210125349, 953544552, 0, 0, 0]
def w13cc_6 : List ℤ := [331627807357358, 6641083658131, 35494773, 0, 0, 0, 0]
def w13ccT : RowTree := .node (.node (.node (.leaf w13cc_0) (.leaf w13cc_4)) (.node (.leaf w13cc_2) (.leaf w13cc_6))) (.node (.node (.leaf w13cc_1) (.leaf w13cc_5)) (.leaf w13cc_3))
def w13far_0 : List ℤ := [0]
def w13far_1 : List ℤ := [0]
def w13far_2 : List ℤ := [0]
def w13far_3 : List ℤ := [0]
def w13far_4 : List ℤ := [0]
def w13far_5 : List ℤ := [0]
def w13far_6 : List ℤ := [0]
def w13farT : RowTree := .node (.node (.node (.leaf w13far_0) (.leaf w13far_4)) (.node (.leaf w13far_2) (.leaf w13far_6))) (.node (.node (.leaf w13far_1) (.leaf w13far_5)) (.leaf w13far_3))
def w13Sigma : ℤ := 11368024528158341643
def w13Mu : ℤ := 8018535499559877035
def w13C (k i : ℕ) : ℤ := w13ccT.get2 i (i - k)
theorem w13_check : gramBandCheck 7 64 48 8 8 w13mbT.get2 w13rbT.get2 (fun i => w13farT.get2 i 0) w13Sigma w13C w13Mu = true := by
  decide +kernel
theorem w13_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 7, ∀ j < 7, near 8 i j → |W i j - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w13farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w13Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 7, x i ^ 2 ≤ qform 7 W x :=
  (gramBand_blocks (by decide) (by decide) w13_check W hWs hnear hfar).2 x

def w14mb_0 : List ℤ := [5615827678960913869, 553652403458272013, 6797265169083, 10175, 0, 0, 0, 0]
def w14mb_1 : List ℤ := [36673748254194284906, 284975626072403495, 2938190667778, 842, 0, 0, 0, 0]
def w14mb_2 : List ℤ := [14969789835261697149, 21550071862440959, 7544698550173, 3678, 0, 0, 0, 0]
def w14mb_3 : List ℤ := [36739916370426557565, 84087865542431442, 6757257427874, 383, 0, 0, 0, 0]
def w14mb_4 : List ℤ := [31221002576423196082, 7882664835187891, 7665268377398, 2843, 0, 0, 0, 0]
def w14mb_5 : List ℤ := [33848700203823489265, 51522340940212415, 1289650182342, 41303, 0, 0, 0, 0]
def w14mb_6 : List ℤ := [5458903176269390735, 690553237601080828, 7305969925533, 0, 0, 0, 0, 0]
def w14mb_7 : List ℤ := [29118931111684250214, 36042336542518830, 0, 0, 0, 0, 0, 0]
def w14mb_8 : List ℤ := [36342624464908082692, 0, 0, 0, 0, 0, 0, 0]
def w14mbT : RowTree := .node (.node (.node (.node (.leaf w14mb_0) (.leaf w14mb_8)) (.leaf w14mb_4)) (.node (.leaf w14mb_2) (.leaf w14mb_6))) (.node (.node (.leaf w14mb_1) (.leaf w14mb_5)) (.node (.leaf w14mb_3) (.leaf w14mb_7)))
def w14rb_0 : List ℤ := [3224394861511704577, 66459427095445505, 597281737729, 2434, 2, 2, 2, 2]
def w14rb_1 : List ℤ := [3224394861511704577, 67329127773896705, 628954934273, 2732, 2, 2, 2, 2]
def w14rb_2 : List ℤ := [3224394870101639169, 68198809124995073, 661869785089, 3062, 2, 2, 2, 0]
def w14rb_3 : List ℤ := [3224394861511704577, 69068425112059905, 696056419329, 3426, 2, 2, 0, 0]
def w14rb_4 : List ℤ := [3224394861511704577, 69937931711676417, 731545146369, 3829, 2, 0, 0, 0]
def w14rb_5 : List ℤ := [3224394861511704577, 70807285705736193, 768366452737, 4274, 0, 0, 0, 0]
def w14rb_6 : List ℤ := [3224394861511704577, 71676445889396737, 806550992897, 0, 0, 0, 0, 0]
def w14rb_7 : List ℤ := [3224394861511704577, 72545371863121921, 0, 0, 0, 0, 0, 0]
def w14rb_8 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w14rbT : RowTree := .node (.node (.node (.node (.leaf w14rb_0) (.leaf w14rb_8)) (.leaf w14rb_4)) (.node (.leaf w14rb_2) (.leaf w14rb_6))) (.node (.node (.leaf w14rb_1) (.leaf w14rb_5)) (.node (.leaf w14rb_3) (.leaf w14rb_7)))
def w14cc_0 : List ℤ := [34298577481088]
def w14cc_1 : List ℤ := [359824020646534, 69329958874133]
def w14cc_2 : List ℤ := [202591052710992, 3401390435615, 851173248]
def w14cc_3 : List ℤ := [366809223436129, 456864868149, 35071124, 1]
def w14cc_4 : List ℤ := [332922245718388, 984584182581, 159948986, 0, 0]
def w14cc_5 : List ℤ := [349451838567112, 101692542949, 79120692, 0, 0, 0]
def w14cc_6 : List ℤ := [13246881726236, 633239648138, 98888186, 0, 0, 0, 0]
def w14cc_7 : List ℤ := [227285573045593, 223894469876056, 15850554, 0, 0, 0, 0, 0]
def w14cc_8 : List ℤ := [364856655664501, 678750959419, 2368776482, 1, 0, 0, 0, 0]
def w14ccT : RowTree := .node (.node (.node (.node (.leaf w14cc_0) (.leaf w14cc_8)) (.leaf w14cc_4)) (.node (.leaf w14cc_2) (.leaf w14cc_6))) (.node (.node (.leaf w14cc_1) (.leaf w14cc_5)) (.node (.leaf w14cc_3) (.leaf w14cc_7)))
def w14far_0 : List ℤ := [2]
def w14far_1 : List ℤ := [0]
def w14far_2 : List ℤ := [0]
def w14far_3 : List ℤ := [0]
def w14far_4 : List ℤ := [0]
def w14far_5 : List ℤ := [0]
def w14far_6 : List ℤ := [0]
def w14far_7 : List ℤ := [0]
def w14far_8 : List ℤ := [2]
def w14farT : RowTree := .node (.node (.node (.node (.leaf w14far_0) (.leaf w14far_8)) (.leaf w14far_4)) (.node (.leaf w14far_2) (.leaf w14far_6))) (.node (.node (.leaf w14far_1) (.leaf w14far_5)) (.node (.leaf w14far_3) (.leaf w14far_7)))
def w14Sigma : ℤ := 5419690037010400451
def w14Mu : ℤ := 2051072589379576144
def w14C (k i : ℕ) : ℤ := w14ccT.get2 i (i - k)
theorem w14_check : gramBandCheck 9 64 48 8 8 w14mbT.get2 w14rbT.get2 (fun i => w14farT.get2 i 0) w14Sigma w14C w14Mu = true := by
  decide +kernel
theorem w14_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 9, ∀ j < 9, near 8 i j → |W i j - (symm (bandUp 8 w14mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w14rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w14farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w14Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 9, x i ^ 2 ≤ qform 9 W x :=
  (gramBand_blocks (by decide) (by decide) w14_check W hWs hnear hfar).2 x

def w15mb_0 : List ℤ := [36906585617833735149, 56042738506399257, 11139653866671, 1786, 0, 0, 0, 0]
def w15mb_1 : List ℤ := [35204415533805976332, 17095594622965510, 11609389710049, 28632, 0, 0, 0, 0]
def w15mb_2 : List ℤ := [35159867057969900731, 252458909498651926, 7649723779548, 22052, 0, 0, 0, 0]
def w15mb_3 : List ℤ := [22038396008851169222, 179163960170288048, 8710362215294, 222, 0, 0, 0, 0]
def w15mb_4 : List ℤ := [24021923633231825443, 1610470814183257, 7081054669079, 41105, 0, 0, 0, 0]
def w15mb_5 : List ℤ := [18852681092437451336, 273177067556573546, 5343074570710, 0, 0, 0, 0, 0]
def w15mb_6 : List ℤ := [13638868226250774137, 400867846821092251, 0, 0, 0, 0, 0, 0]
def w15mb_7 : List ℤ := [30767590050405870847, 0, 0, 0, 0, 0, 0, 0]
def w15mbT : RowTree := .node (.node (.node (.leaf w15mb_0) (.leaf w15mb_4)) (.node (.leaf w15mb_2) (.leaf w15mb_6))) (.node (.node (.leaf w15mb_1) (.leaf w15mb_5)) (.node (.leaf w15mb_3) (.leaf w15mb_7)))
def w15rb_0 : List ℤ := [3224394870101639169, 76017968080748545, 1019005718529, 8034, 2, 2, 2, 2]
def w15rb_1 : List ℤ := [3224394870101639169, 76885159827210241, 1066021724161, 8887, 2, 2, 2, 0]
def w15rb_2 : List ℤ := [3224394870101639169, 77751900199452673, 1114619557889, 9818, 2, 2, 0, 0]
def w15rb_3 : List ℤ := [3224394870101639169, 78618156985221121, 1164830914561, 10835, 2, 0, 0, 0]
def w15rb_4 : List ℤ := [3224394870101639169, 79483898911784961, 1216687611905, 11944, 0, 0, 0, 0]
def w15rb_5 : List ℤ := [3224394870101639169, 80349095511719937, 1270221545473, 0, 0, 0, 0, 0]
def w15rb_6 : List ℤ := [3224394861511704577, 81213717659779073, 0, 0, 0, 0, 0, 0]
def w15rb_7 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w15rbT : RowTree := .node (.node (.node (.leaf w15rb_0) (.leaf w15rb_4)) (.node (.leaf w15rb_2) (.leaf w15rb_6))) (.node (.node (.leaf w15rb_1) (.leaf w15rb_5)) (.node (.leaf w15rb_3) (.leaf w15rb_7)))
def w15cc_0 : List ℤ := [317556409548932]
def w15cc_1 : List ℤ := [305287592964938, 757981013216]
def w15cc_2 : List ℤ := [304962694594432, 240510611314, 150664410]
def w15cc_3 : List ℤ := [191379018079410, 3555525773539, 163327794, 0]
def w15cc_4 : List ℤ := [212447994104739, 4020832451850, 107735517, 0, 0]
def w15cc_5 : List ℤ := [151463374467767, 32554477701, 195479741, 0, 0, 0]
def w15cc_6 : List ℤ := [21921886600266, 7746338483711, 143154556, 0, 0, 0, 0]
def w15cc_7 : List ℤ := [261313352229907, 78538546880361, 151510757, 1, 0, 0, 0, 0]
def w15ccT : RowTree := .node (.node (.node (.leaf w15cc_0) (.leaf w15cc_4)) (.node (.leaf w15cc_2) (.leaf w15cc_6))) (.node (.node (.leaf w15cc_1) (.leaf w15cc_5)) (.node (.leaf w15cc_3) (.leaf w15cc_7)))
def w15far_0 : List ℤ := [0]
def w15far_1 : List ℤ := [0]
def w15far_2 : List ℤ := [0]
def w15far_3 : List ℤ := [0]
def w15far_4 : List ℤ := [0]
def w15far_5 : List ℤ := [0]
def w15far_6 : List ℤ := [0]
def w15far_7 : List ℤ := [0]
def w15farT : RowTree := .node (.node (.node (.leaf w15far_0) (.leaf w15far_4)) (.node (.leaf w15far_2) (.leaf w15far_6))) (.node (.node (.leaf w15far_1) (.leaf w15far_5)) (.node (.leaf w15far_3) (.leaf w15far_7)))
def w15Sigma : ℤ := 13513005830850683300
def w15Mu : ℤ := 10127046939479700508
def w15C (k i : ℕ) : ℤ := w15ccT.get2 i (i - k)
theorem w15_check : gramBandCheck 8 64 48 8 8 w15mbT.get2 w15rbT.get2 (fun i => w15farT.get2 i 0) w15Sigma w15C w15Mu = true := by
  decide +kernel
theorem w15_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w15farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w15Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w15_check W hWs hnear hfar).2 x

def w16mb_0 : List ℤ := [30545585893962550937, 111176783704896057, 8389094750082, 113789, 0, 0, 0, 0]
def w16mb_1 : List ℤ := [17373418841741689661, 462755700872404383, 14802706564020, 1126, 0, 0, 0, 0]
def w16mb_2 : List ℤ := [29235800459728478569, 4179713709803963, 10135457738713, 205839, 0, 0, 0, 0]
def w16mb_3 : List ℤ := [19366243475482823292, 717094484972212831, 8002274574858, 0, 0, 0, 0, 0]
def w16mb_4 : List ℤ := [14566058997865926166, 671946650717597524, 0, 0, 0, 0, 0, 0]
def w16mb_5 : List ℤ := [7548098076688913327, 0, 0, 0, 0, 0, 0, 0]
def w16mbT : RowTree := .node (.node (.node (.leaf w16mb_0) (.leaf w16mb_4)) (.leaf w16mb_2)) (.node (.node (.leaf w16mb_1) (.leaf w16mb_5)) (.leaf w16mb_3))
def w16rb_0 : List ℤ := [3224394870101639169, 84665902447984641, 1564171644929, 20954, 2, 2, 0, 0]
def w16rb_1 : List ℤ := [3224394870101639169, 85527241630416897, 1628443062273, 22929, 2, 0, 0, 0]
def w16rb_2 : List ℤ := [3224394861511704577, 86387847984054273, 1694616965121, 25067, 0, 0, 0, 0]
def w16rb_3 : List ℤ := [3224394870101639169, 87247698423447553, 1762725732353, 0, 0, 0, 0, 0]
def w16rb_4 : List ℤ := [3224394870101639169, 88106770131582977, 0, 0, 0, 0, 0, 0]
def w16rb_5 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w16rbT : RowTree := .node (.node (.node (.leaf w16rb_0) (.leaf w16rb_4)) (.leaf w16rb_2)) (.node (.node (.leaf w16rb_1) (.leaf w16rb_5)) (.leaf w16rb_3))
def w16cc_0 : List ℤ := [315033819904021]
def w16cc_1 : List ℤ := [205676072042676, 1515712345527]
def w16cc_2 : List ℤ := [305209275819074, 9663352708904, 114371491]
def w16cc_3 : List ℤ := [225497815041856, 58807998461, 309112966, 2]
def w16cc_4 : List ℤ := [173316792236074, 13658213726542, 142628232, 0, 0]
def w16cc_5 : List ℤ := [13446096268620, 16651512934913, 152416145, 3, 0, 0]
def w16ccT : RowTree := .node (.node (.node (.leaf w16cc_0) (.leaf w16cc_4)) (.leaf w16cc_2)) (.node (.node (.leaf w16cc_1) (.leaf w16cc_5)) (.leaf w16cc_3))
def w16far_0 : List ℤ := [0]
def w16far_1 : List ℤ := [0]
def w16far_2 : List ℤ := [0]
def w16far_3 : List ℤ := [0]
def w16far_4 : List ℤ := [0]
def w16far_5 : List ℤ := [0]
def w16farT : RowTree := .node (.node (.node (.leaf w16far_0) (.leaf w16far_4)) (.leaf w16far_2)) (.node (.node (.leaf w16far_1) (.leaf w16far_5)) (.leaf w16far_3))
def w16Sigma : ℤ := 7528692892337714972
def w16Mu : ℤ := 4128941859063922877
def w16C (k i : ℕ) : ℤ := w16ccT.get2 i (i - k)
theorem w16_check : gramBandCheck 6 64 48 8 8 w16mbT.get2 w16rbT.get2 (fun i => w16farT.get2 i 0) w16Sigma w16C w16Mu = true := by
  decide +kernel
theorem w16_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w16farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w16Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  (gramBand_blocks (by decide) (by decide) w16_check W hWs hnear hfar).2 x

def w17mb_0 : List ℤ := [31899168295684900018, 157982623950323626, 19103367098560, 137944, 0, 0, 0, 0]
def w17mb_1 : List ℤ := [28801678294171298041, 306907705196342544, 14110011620326, 871, 0, 0, 0, 0]
def w17mb_2 : List ℤ := [20474223567745592729, 1777935832839841, 14382528560046, 223769, 0, 0, 0, 0]
def w17mb_3 : List ℤ := [20270602970422312713, 423666643537315890, 23985580176825, 4145, 0, 0, 0, 0]
def w17mb_4 : List ℤ := [32423980157962815842, 7174686620770874, 5129483988899, 514444, 0, 0, 0, 0]
def w17mb_5 : List ℤ := [6742851560486465766, 844023698250888003, 28832207663228, 226223, 0, 0, 0, 0]
def w17mb_6 : List ℤ := [36328684427587572934, 350244380261062532, 16761431843068, 519477, 0, 0, 0, 0]
def w17mb_7 : List ℤ := [20330337602300935622, 747805576078849942, 6838554633880, 40, 0, 0, 0, 0]
def w17mb_8 : List ℤ := [7993616152770164434, 58126959050534, 9874843328694, 501567, 0, 0, 0, 0]
def w17mb_9 : List ℤ := [11271681060956429884, 620908288357365606, 10236925385501, 685142, 0, 0, 0, 0]
def w17mb_10 : List ℤ := [11291859956704737262, 795743357911235580, 27801960606408, 232819, 0, 0, 0, 0]
def w17mb_11 : List ℤ := [29438206118718825426, 256218378102401608, 24352537777042, 0, 0, 0, 0, 0]
def w17mb_12 : List ℤ := [24920657995643220362, 3549966610751368, 0, 0, 0, 0, 0, 0]
def w17mb_13 : List ℤ := [21372783475414512697, 0, 0, 0, 0, 0, 0, 0]
def w17mbT : RowTree := .node (.node (.node (.node (.leaf w17mb_0) (.leaf w17mb_8)) (.node (.leaf w17mb_4) (.leaf w17mb_12))) (.node (.node (.leaf w17mb_2) (.leaf w17mb_10)) (.leaf w17mb_6))) (.node (.node (.node (.leaf w17mb_1) (.leaf w17mb_9)) (.node (.leaf w17mb_5) (.leaf w17mb_13))) (.node (.node (.leaf w17mb_3) (.leaf w17mb_11)) (.leaf w17mb_7)))
def w17rb_0 : List ℤ := [3224394861511704577, 91534839081074689, 2133427728385, 41969, 2, 2, 2, 2]
def w17rb_1 : List ℤ := [3224394861511704577, 92389700513300481, 2213827018753, 45593, 2, 2, 2, 2]
def w17rb_2 : List ℤ := [3224394870101639169, 93243661613006849, 2296388374529, 49487, 2, 2, 2, 2]
def w17rb_3 : List ℤ := [3224394870101639169, 94096703992365057, 2381144268801, 53670, 2, 2, 2, 2]
def w17rb_4 : List ℤ := [3224394870101639169, 94948810068852737, 2468127150081, 58158, 2, 2, 2, 2]
def w17rb_5 : List ℤ := [3224394861511704577, 95799963467907073, 2557369462785, 62972, 2, 2, 2, 2]
def w17rb_6 : List ℤ := [3224394861511704577, 96650147278094337, 2648903610369, 68130, 2, 2, 2, 2]
def w17rb_7 : List ℤ := [3224394870101639169, 97499346198593537, 2742761967617, 73654, 2, 2, 2, 0]
def w17rb_8 : List ℤ := [3224394861511704577, 98347544794365953, 2838976892929, 79566, 2, 2, 0, 0]
def w17rb_9 : List ℤ := [3224394870101639169, 99194728435679233, 2937580687361, 85887, 2, 0, 0, 0]
def w17rb_10 : List ℤ := [3224394861511704577, 100040882895454209, 3038605615105, 92642, 0, 0, 0, 0]
def w17rb_11 : List ℤ := [3224394870101639169, 100885994080829441, 3142083903489, 0, 0, 0, 0, 0]
def w17rb_12 : List ℤ := [3224394870101639169, 101730049106903041, 0, 0, 0, 0, 0, 0]
def w17rb_13 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w17rbT : RowTree := .node (.node (.node (.node (.leaf w17rb_0) (.leaf w17rb_8)) (.node (.leaf w17rb_4) (.leaf w17rb_12))) (.node (.node (.leaf w17rb_2) (.leaf w17rb_10)) (.leaf w17rb_6))) (.node (.node (.node (.leaf w17rb_1) (.leaf w17rb_9)) (.node (.leaf w17rb_5) (.leaf w17rb_13))) (.node (.node (.leaf w17rb_3) (.leaf w17rb_11)) (.leaf w17rb_7)))
def w17cc_0 : List ℤ := [329722547804578]
def w17cc_1 : List ℤ := [308240643503395, 2057882324763]
def w17cc_2 : List ℤ := [243361350776925, 4276392722395, 248840540]
def w17cc_3 : List ℤ := [241580540529659, 31374478595, 196606255, 2]
def w17cc_4 : List ℤ := [332408570426148, 7532205890613, 253830321, 0, 0]
def w17cc_5 : List ℤ := [15660766954073, 92692653485, 426430383, 4, 0, 0]
def w17cc_6 : List ℤ := [271529216298514, 231473604423341, 66276769, 0, 0, 0, 0]
def w17cc_7 : List ℤ := [241987295415759, 5533319260312, 7907236558, 7, 0, 0, 0, 0]
def w17cc_8 : List ℤ := [73615221826874, 13272593589979, 265127224, 62, 0, 0, 0, 0]
def w17cc_9 : List ℤ := [140240014667632, 3369444690, 121375663, 8, 0, 0, 0, 0]
def w17cc_10 : List ℤ := [139230218885144, 19015833652679, 576132600, 0, 0, 0, 0, 0]
def w17cc_11 : List ℤ := [311568288656014, 24547011157975, 313514369, 29, 0, 0, 0, 0]
def w17cc_12 : List ℤ := [279740802574397, 3531901487760, 857633581, 21, 0, 0, 0, 0]
def w17cc_13 : List ℤ := [251918011562409, 54499753689, 335699611, 7, 0, 0, 0, 0]
def w17ccT : RowTree := .node (.node (.node (.node (.leaf w17cc_0) (.leaf w17cc_8)) (.node (.leaf w17cc_4) (.leaf w17cc_12))) (.node (.node (.leaf w17cc_2) (.leaf w17cc_10)) (.leaf w17cc_6))) (.node (.node (.node (.leaf w17cc_1) (.leaf w17cc_9)) (.node (.leaf w17cc_5) (.leaf w17cc_13))) (.node (.node (.leaf w17cc_3) (.leaf w17cc_11)) (.leaf w17cc_7)))
def w17far_0 : List ℤ := [12]
def w17far_1 : List ℤ := [10]
def w17far_2 : List ℤ := [8]
def w17far_3 : List ℤ := [6]
def w17far_4 : List ℤ := [4]
def w17far_5 : List ℤ := [2]
def w17far_6 : List ℤ := [0]
def w17far_7 : List ℤ := [0]
def w17far_8 : List ℤ := [2]
def w17far_9 : List ℤ := [4]
def w17far_10 : List ℤ := [6]
def w17far_11 : List ℤ := [8]
def w17far_12 : List ℤ := [10]
def w17far_13 : List ℤ := [12]
def w17farT : RowTree := .node (.node (.node (.node (.leaf w17far_0) (.leaf w17far_8)) (.node (.leaf w17far_4) (.leaf w17far_12))) (.node (.node (.leaf w17far_2) (.leaf w17far_10)) (.leaf w17far_6))) (.node (.node (.node (.leaf w17far_1) (.leaf w17far_9)) (.node (.leaf w17far_5) (.leaf w17far_13))) (.node (.node (.leaf w17far_3) (.leaf w17far_11)) (.leaf w17far_7)))
def w17Sigma : ℤ := 6697610982755709926
def w17Mu : ℤ := 3270597030860469393
def w17C (k i : ℕ) : ℤ := w17ccT.get2 i (i - k)
theorem w17_check : gramBandCheck 14 64 48 8 8 w17mbT.get2 w17rbT.get2 (fun i => w17farT.get2 i 0) w17Sigma w17C w17Mu = true := by
  decide +kernel
theorem w17_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 14, ∀ j < 14, near 8 i j → |W i j - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 14, ∑ j ∈ (range 14).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w17farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w17Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 14, x i ^ 2 ≤ qform 14 W x :=
  (gramBand_blocks (by decide) (by decide) w17_check W hWs hnear hfar).2 x

def w18mb_0 : List ℤ := [24121189928944336030, 290463784120049499, 32316018354416, 0, 0, 0, 0, 0]
def w18mb_1 : List ℤ := [28244626668599835163, 354314798967297502, 0, 0, 0, 0, 0, 0]
def w18mb_2 : List ℤ := [32210514698717805487, 0, 0, 0, 0, 0, 0, 0]
def w18mbT : RowTree := .node (.node (.leaf w18mb_0) (.leaf w18mb_2)) (.leaf w18mb_1)
def w18rb_0 : List ℤ := [3224394870101639169, 105095456899465217, 3697399316481, 0, 0, 0, 0, 0]
def w18rb_1 : List ℤ := [3224394861511704577, 105934047116525569, 0, 0, 0, 0, 0, 0]
def w18rb_2 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w18rbT : RowTree := .node (.node (.leaf w18rb_0) (.leaf w18rb_2)) (.leaf w18rb_1)
def w18cc_0 : List ℤ := [31339557012756]
def w18cc_1 : List ℤ := [129045079183312, 39806958756955]
def w18cc_2 : List ℤ := [188634353879935, 11791183260277, 4428787615]
def w18ccT : RowTree := .node (.node (.leaf w18cc_0) (.leaf w18cc_2)) (.leaf w18cc_1)
def w18far_0 : List ℤ := [0]
def w18far_1 : List ℤ := [0]
def w18far_2 : List ℤ := [0]
def w18farT : RowTree := .node (.node (.leaf w18far_0) (.leaf w18far_2)) (.leaf w18far_1)
def w18Sigma : ℤ := 23998441501162124741
def w18Mu : ℤ := 20563017135634392221
def w18C (k i : ℕ) : ℤ := w18ccT.get2 i (i - k)
theorem w18_check : gramBandCheck 3 64 48 8 8 w18mbT.get2 w18rbT.get2 (fun i => w18farT.get2 i 0) w18Sigma w18C w18Mu = true := by
  decide +kernel
theorem w18_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w18farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w18Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  (gramBand_blocks (by decide) (by decide) w18_check W hWs hnear hfar).2 x

def w19mb_0 : List ℤ := [13604019635082376513, 829078984368640935, 38282676401191, 15550, 0, 0, 0, 0]
def w19mb_1 : List ℤ := [28521232764026470560, 8372340954534202, 34764720274251, 971950, 0, 0, 0, 0]
def w19mb_2 : List ℤ := [25245709466359038313, 494344770813846493, 41370294033902, 750536, 0, 0, 0, 0]
def w19mb_3 : List ℤ := [29024232306198389607, 363204744334979211, 33008882918956, 0, 0, 0, 0, 0]
def w19mb_4 : List ℤ := [22461391075868478420, 274836475206812935, 0, 0, 0, 0, 0, 0]
def w19mb_5 : List ℤ := [26188020105382945028, 0, 0, 0, 0, 0, 0, 0]
def w19mbT : RowTree := .node (.node (.node (.leaf w19mb_0) (.leaf w19mb_4)) (.leaf w19mb_2)) (.node (.node (.leaf w19mb_1) (.leaf w19mb_5)) (.leaf w19mb_3))
def w19rb_0 : List ℤ := [3224394870101639169, 109277040011640833, 4318846255105, 203600, 2, 2, 0, 0]
def w19rb_1 : List ℤ := [3224394861511704577, 110109897252667393, 4451419914241, 217866, 2, 0, 0, 0]
def w19rb_2 : List ℤ := [3224394870101639169, 110941580088573953, 4586828292097, 232993, 0, 0, 0, 0]
def w19rb_3 : List ℤ := [3224394870101639169, 111772079392555009, 4725102649345, 0, 0, 0, 0, 0]
def w19rb_4 : List ℤ := [3224394870101639169, 112601387379982337, 0, 0, 0, 0, 0, 0]
def w19rb_5 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w19rbT : RowTree := .node (.node (.node (.leaf w19rb_0) (.leaf w19rb_4)) (.leaf w19rb_2)) (.node (.node (.leaf w19rb_1) (.leaf w19rb_5)) (.leaf w19rb_3))
def w19cc_0 : List ℤ := [25256269998618]
def w19cc_1 : List ℤ := [210608364642955, 140989430500189]
def w19cc_2 : List ℤ := [223960803025570, 166380210942, 6510179181]
def w19cc_3 : List ℤ := [257468612760921, 9480205808132, 708962042, 3]
def w19cc_4 : List ℤ := [195317573501653, 6058777264616, 793371240, 20, 0]
def w19cc_5 : List ℤ := [233741193528769, 6043543934138, 550638274, 14, 0, 0]
def w19ccT : RowTree := .node (.node (.node (.leaf w19cc_0) (.leaf w19cc_4)) (.leaf w19cc_2)) (.node (.node (.leaf w19cc_1) (.leaf w19cc_5)) (.leaf w19cc_3))
def w19far_0 : List ℤ := [0]
def w19far_1 : List ℤ := [0]
def w19far_2 : List ℤ := [0]
def w19far_3 : List ℤ := [0]
def w19far_4 : List ℤ := [0]
def w19far_5 : List ℤ := [0]
def w19farT : RowTree := .node (.node (.node (.leaf w19far_0) (.leaf w19far_4)) (.leaf w19far_2)) (.node (.node (.leaf w19far_1) (.leaf w19far_5)) (.leaf w19far_3))
def w19Sigma : ℤ := 13570598511112902825
def w19Mu : ℤ := 10121825587410103858
def w19C (k i : ℕ) : ℤ := w19ccT.get2 i (i - k)
theorem w19_check : gramBandCheck 6 64 48 8 8 w19mbT.get2 w19rbT.get2 (fun i => w19farT.get2 i 0) w19Sigma w19C w19Mu = true := by
  decide +kernel
theorem w19_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w19farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w19Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  (gramBand_blocks (by decide) (by decide) w19_check W hWs hnear hfar).2 x

def w20mb_0 : List ℤ := [11811558378627514030, 235488394611516150, 48358971035654, 736541, 0, 0, 0, 0]
def w20mb_1 : List ℤ := [28499341996556364710, 252049330370738437, 49064879258145, 28129, 0, 0, 0, 0]
def w20mb_2 : List ℤ := [28110467722961095830, 8977987938632477, 44058851016307, 1161755, 0, 0, 0, 0]
def w20mb_3 : List ℤ := [24655881738771555640, 349396784920625222, 62114867726693, 584258, 0, 0, 0, 0]
def w20mb_4 : List ℤ := [33766217837111807969, 166478849221061397, 68550807027438, 314760, 0, 0, 0, 0]
def w20mb_5 : List ℤ := [36232014852227291883, 84494371480109231, 44558855316953, 0, 0, 0, 0, 0]
def w20mb_6 : List ℤ := [22965715528430330762, 746016744913863584, 0, 0, 0, 0, 0, 0]
def w20mb_7 : List ℤ := [25321977016616046473, 0, 0, 0, 0, 0, 0, 0]
def w20mbT : RowTree := .node (.node (.node (.leaf w20mb_0) (.leaf w20mb_4)) (.node (.leaf w20mb_2) (.leaf w20mb_6))) (.node (.node (.leaf w20mb_1) (.leaf w20mb_5)) (.node (.leaf w20mb_3) (.leaf w20mb_7)))
def w20rb_0 : List ℤ := [3224394861511704577, 115906553692815361, 5460549976065, 344336, 2, 2, 2, 2]
def w20rb_1 : List ℤ := [3224394861511704577, 116729792623017985, 5616670244865, 366785, 2, 2, 2, 0]
def w20rb_2 : List ℤ := [3224394870101639169, 117551797555429377, 5775872155649, 390489, 2, 2, 0, 0]
def w20rb_3 : List ℤ := [3224394870101639169, 118372562584469505, 5938186051585, 415505, 2, 0, 0, 0]
def w20rb_4 : List ℤ := [3224394870101639169, 119192080730816513, 6103642169345, 441895, 0, 0, 0, 0]
def w20rb_5 : List ℤ := [3224394861511704577, 120010347162632193, 6272270630913, 0, 0, 0, 0, 0]
def w20rb_6 : List ℤ := [3224394870101639169, 120827356511207425, 0, 0, 0, 0, 0, 0]
def w20rb_7 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w20rbT : RowTree := .node (.node (.node (.leaf w20rb_0) (.leaf w20rb_4)) (.node (.leaf w20rb_2) (.leaf w20rb_6))) (.node (.node (.leaf w20rb_1) (.leaf w20rb_5)) (.node (.leaf w20rb_3) (.leaf w20rb_7)))
def w20cc_0 : List ℤ := [19870135945022]
def w20cc_1 : List ℤ := [127410230910837, 35988781394390]
def w20cc_2 : List ℤ := [129519038493694, 4245265139559, 7390514679]
def w20cc_3 : List ℤ := [96812068017108, 148800159688, 826805763, 113]
def w20cc_4 : List ℤ := [169909249194120, 7748656778996, 730359421, 0, 0]
def w20cc_5 : List ℤ := [184973998096607, 2103614497574, 1377536604, 19, 0, 0]
def w20cc_6 : List ℤ := [75711759478254, 980730798895, 866228825, 13, 0, 0, 0]
def w20cc_7 : List ℤ := [102967453068312, 21155445705720, 517202270, 4, 0, 0, 0, 0]
def w20ccT : RowTree := .node (.node (.node (.leaf w20cc_0) (.leaf w20cc_4)) (.node (.leaf w20cc_2) (.leaf w20cc_6))) (.node (.node (.leaf w20cc_1) (.leaf w20cc_5)) (.node (.leaf w20cc_3) (.leaf w20cc_7)))
def w20far_0 : List ℤ := [0]
def w20far_1 : List ℤ := [0]
def w20far_2 : List ℤ := [0]
def w20far_3 : List ℤ := [0]
def w20far_4 : List ℤ := [0]
def w20far_5 : List ℤ := [0]
def w20far_6 : List ℤ := [0]
def w20far_7 : List ℤ := [0]
def w20farT : RowTree := .node (.node (.node (.leaf w20far_0) (.leaf w20far_4)) (.node (.leaf w20far_2) (.leaf w20far_6))) (.node (.node (.leaf w20far_1) (.leaf w20far_5)) (.node (.leaf w20far_3) (.leaf w20far_7)))
def w20Sigma : ℤ := 768057779671116889943101
def w20Mu : ℤ := 551372938935111347454944
def w20C (k i : ℕ) : ℤ := w20ccT.get2 i (i - k)
def w20Wt : List ℕ := [256, 181, 181, 181, 181, 181, 181, 181]
def w20wt (i : ℕ) : ℕ := w20Wt.getD i 1
theorem w20_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w20wt w20mbT.get2)
    (scaleBand w20wt w20rbT.get2) (scaleFar w20wt 256 (fun i => w20farT.get2 i 0)) w20Sigma w20C w20Mu = true := by decide +kernel
theorem w20_wt : ∀ i < 8, 0 < w20wt i ∧ w20wt i ≤ 256 := by decide +kernel
theorem w20_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w20mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w20rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w20farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w20Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w20wt 256 (fun i hi => (w20_wt i hi).1) (fun i hi => (w20_wt i hi).2) (by decide)
    (by decide) (by decide) w20_check W hWs hnear hfar x

def w21mb_0 : List ℤ := [37954474756301828969, 55867765113142226, 30863663152124, 10128582, 0, 0, 0, 0]
def w21mb_1 : List ℤ := [13942797012538879103, 1998268510199875865, 10817042528504, 389736, 0, 0, 0, 0]
def w21mb_2 : List ℤ := [4719332974410782442, 73965741821300284, 85800985820916, 1102285, 0, 0, 0, 0]
def w21mb_3 : List ℤ := [36662254096764463643, 197357941941726031, 80827039206784, 604962, 0, 0, 0, 0]
def w21mb_4 : List ℤ := [33639640687210062569, 103142723085243713, 89671631879784, 246902, 0, 0, 0, 0]
def w21mb_5 : List ℤ := [36411701167883007178, 39242472901469747, 41705785018141, 4324344, 0, 0, 0, 0]
def w21mb_6 : List ℤ := [16572935704453079389, 657828845184110347, 45644157878185, 6727346, 0, 0, 0, 0]
def w21mb_7 : List ℤ := [17688484233722417909, 978781923679985388, 68554551690490, 5627298, 0, 0, 0, 0]
def w21mb_8 : List ℤ := [25788293802743360262, 784434614912301664, 38222012919794, 0, 0, 0, 0, 0]
def w21mb_9 : List ℤ := [14011321267825888145, 511062099880477396, 0, 0, 0, 0, 0, 0]
def w21mb_10 : List ℤ := [21025835951620481217, 0, 0, 0, 0, 0, 0, 0]
def w21mbT : RowTree := .node (.node (.node (.node (.leaf w21mb_0) (.leaf w21mb_8)) (.leaf w21mb_4)) (.node (.node (.leaf w21mb_2) (.leaf w21mb_10)) (.leaf w21mb_6))) (.node (.node (.node (.leaf w21mb_1) (.leaf w21mb_9)) (.leaf w21mb_5)) (.node (.leaf w21mb_3) (.leaf w21mb_7)))
def w21rb_0 : List ℤ := [3224394861511704577, 124082721336066049, 7164042428417, 632718, 2, 2, 2, 2]
def w21rb_1 : List ℤ := [3224394861511704577, 124893371448688641, 7352329764865, 670593, 2, 2, 2, 2]
def w21rb_2 : List ℤ := [3224394861511704577, 125702737097654273, 7543996530689, 710405, 2, 2, 2, 2]
def w21rb_3 : List ℤ := [3224394861511704577, 126510813987995649, 7739071709185, 752235, 2, 2, 2, 2]
def w21rb_4 : List ℤ := [3224394861511704577, 127317598898487297, 7937584201729, 796168, 2, 2, 2, 0]
def w21rb_5 : List ℤ := [3224394861511704577, 128123087802597377, 8139562778625, 842292, 2, 2, 0, 0]
def w21rb_6 : List ℤ := [3224394870101639169, 128927278015971329, 8345035997185, 890694, 2, 0, 0, 0]
def w21rb_7 : List ℤ := [3224394870101639169, 129730166317383681, 8554032332801, 941469, 0, 0, 0, 0]
def w21rb_8 : List ℤ := [3224394870101639169, 130531749754044417, 8766580064257, 0, 0, 0, 0, 0]
def w21rb_9 : List ℤ := [3224394861511704577, 131332025373163521, 0, 0, 0, 0, 0, 0]
def w21rb_10 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w21rbT : RowTree := .node (.node (.node (.node (.leaf w21rb_0) (.leaf w21rb_8)) (.leaf w21rb_4)) (.node (.node (.leaf w21rb_2) (.leaf w21rb_10)) (.leaf w21rb_6))) (.node (.node (.node (.leaf w21rb_1) (.leaf w21rb_9)) (.leaf w21rb_5)) (.node (.leaf w21rb_3) (.leaf w21rb_7)))
def w21cc_0 : List ℤ := [121220956291276]
def w21cc_1 : List ℤ := [131258378646828, 478696498654]
def w21cc_2 : List ℤ := [6630841755221, 44729582005044, 386578984]
def w21cc_3 : List ℤ := [116551248176406, 16936186307382, 85596924, 45]
def w21cc_4 : List ℤ := [111221925939629, 906042305658, 19646811973, 3, 0]
def w21cc_5 : List ℤ := [117719806534192, 497763016134, 372234642, 252, 0, 0]
def w21cc_6 : List ℤ := [56645595921561, 178928480991, 432754658, 3, 0, 0, 0]
def w21cc_7 : List ℤ := [61382532335175, 6233382970193, 190162050, 1, 0, 0, 0, 0]
def w21cc_8 : List ℤ := [89889810286987, 8558861511363, 432509985, 20, 0, 0, 0, 0]
def w21cc_9 : List ℤ := [42535556995343, 4684012901317, 599471552, 64, 0, 0, 0, 0]
def w21cc_10 : List ℤ := [74998474217617, 6449067869049, 228233910, 49, 0, 0, 0, 0]
def w21ccT : RowTree := .node (.node (.node (.node (.leaf w21cc_0) (.leaf w21cc_8)) (.leaf w21cc_4)) (.node (.node (.leaf w21cc_2) (.leaf w21cc_10)) (.leaf w21cc_6))) (.node (.node (.node (.leaf w21cc_1) (.leaf w21cc_9)) (.leaf w21cc_5)) (.node (.leaf w21cc_3) (.leaf w21cc_7)))
def w21far_0 : List ℤ := [6]
def w21far_1 : List ℤ := [4]
def w21far_2 : List ℤ := [2]
def w21far_3 : List ℤ := [0]
def w21far_4 : List ℤ := [0]
def w21far_5 : List ℤ := [0]
def w21far_6 : List ℤ := [0]
def w21far_7 : List ℤ := [0]
def w21far_8 : List ℤ := [2]
def w21far_9 : List ℤ := [4]
def w21far_10 : List ℤ := [6]
def w21farT : RowTree := .node (.node (.node (.node (.leaf w21far_0) (.leaf w21far_8)) (.leaf w21far_4)) (.node (.node (.leaf w21far_2) (.leaf w21far_10)) (.leaf w21far_6))) (.node (.node (.node (.leaf w21far_1) (.leaf w21far_9)) (.leaf w21far_5)) (.node (.leaf w21far_3) (.leaf w21far_7)))
def w21Sigma : ℤ := 71190145371681692415295815
def w21Mu : ℤ := 14914744912990520848356393
def w21C (k i : ℕ) : ℤ := w21ccT.get2 i (i - k)
def w21Wt : List ℕ := [1448, 2802, 4096, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448]
def w21wt (i : ℕ) : ℕ := w21Wt.getD i 1
theorem w21_check : gramBandCheck 11 (64 + 2 * 12) 48 8 8 (scaleBand w21wt w21mbT.get2)
    (scaleBand w21wt w21rbT.get2) (scaleFar w21wt 4096 (fun i => w21farT.get2 i 0)) w21Sigma w21C w21Mu = true := by decide +kernel
theorem w21_wt : ∀ i < 11, 0 < w21wt i ∧ w21wt i ≤ 4096 := by decide +kernel
theorem w21_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 11, ∀ j < 11, near 8 i j → |W i j - (symm (bandUp 8 w21mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w21rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w21farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w21Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 11, x i ^ 2 ≤ qform 11 W x :=
  gramBand_scaled w21wt 4096 (fun i hi => (w21_wt i hi).1) (fun i hi => (w21_wt i hi).2) (by decide)
    (by decide) (by decide) w21_check W hWs hnear hfar x

def w22mb_0 : List ℤ := [22489919166886805268, 5202997944570615, 60205434182078, 12370274, 0, 0, 0, 0]
def w22mb_1 : List ℤ := [19693035133127199617, 1286423454392678215, 52546726492569, 6473565, 0, 0, 0, 0]
def w22mb_2 : List ℤ := [16696836226124734047, 646261742634822492, 58656301450587, 127238, 0, 0, 0, 0]
def w22mb_3 : List ℤ := [18212704393935668881, 12178978652113608, 98168089115503, 3096347, 0, 0, 0, 0]
def w22mb_4 : List ℤ := [29911136701710710163, 277756056358582821, 25198809680441, 14644416, 0, 0, 0, 0]
def w22mb_5 : List ℤ := [7523235829922649931, 1262225179920451935, 125928644984708, 0, 0, 0, 0, 0]
def w22mb_6 : List ℤ := [36613912538781603376, 237278087094742057, 0, 0, 0, 0, 0, 0]
def w22mb_7 : List ℤ := [36384850496161715348, 0, 0, 0, 0, 0, 0, 0]
def w22mbT : RowTree := .node (.node (.node (.leaf w22mb_0) (.leaf w22mb_4)) (.node (.leaf w22mb_2) (.leaf w22mb_6))) (.node (.node (.leaf w22mb_1) (.leaf w22mb_5)) (.node (.leaf w22mb_3) (.leaf w22mb_7)))
def w22rb_0 : List ℤ := [3224394870101639169, 134520004040196097, 9883570110465, 1301489, 2, 2, 2, 2]
def w22rb_1 : List ℤ := [3224394870101639169, 135313707017175041, 10118012207105, 1371712, 2, 2, 2, 0]
def w22rb_2 : List ℤ := [3224394870101639169, 136106089291710465, 10356199555073, 1445157, 2, 2, 0, 0]
def w22rb_3 : List ℤ := [3224394870101639169, 136897149253189633, 10598159204353, 1521946, 2, 0, 0, 0]
def w22rb_4 : List ℤ := [3224394870101639169, 137686885827870721, 10843918073857, 1602203, 0, 0, 0, 0]
def w22rb_5 : List ℤ := [3224394861511704577, 138475297405140993, 11093502935041, 0, 0, 0, 0, 0]
def w22rb_6 : List ℤ := [3224394861511704577, 139262382642823169, 0, 0, 0, 0, 0, 0]
def w22rb_7 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w22rbT : RowTree := .node (.node (.node (.leaf w22rb_0) (.leaf w22rb_4)) (.node (.leaf w22rb_2) (.leaf w22rb_6))) (.node (.node (.leaf w22rb_1) (.leaf w22rb_5)) (.node (.leaf w22rb_3) (.leaf w22rb_7)))
def w22cc_0 : List ℤ := [108271268643306]
def w22cc_1 : List ℤ := [85339868167839, 72762487099]
def w22cc_2 : List ℤ := [47147143572463, 22824384501156, 841956344]
def w22cc_3 : List ℤ := [67866726202191, 20754425846999, 932310992, 173]
def w22cc_4 : List ℤ := [150348419749540, 271143591769, 1883763523, 115, 0]
def w22cc_5 : List ℤ := [22191705672422, 4711156596361, 3688730452, 7, 0, 0]
def w22cc_6 : List ℤ := [108210018324294, 145047243034633, 253774666, 69, 0, 0, 0]
def w22cc_7 : List ℤ := [180951656071807, 3300749449149, 14470959548, 147, 0, 0, 0, 0]
def w22ccT : RowTree := .node (.node (.node (.leaf w22cc_0) (.leaf w22cc_4)) (.node (.leaf w22cc_2) (.leaf w22cc_6))) (.node (.node (.leaf w22cc_1) (.leaf w22cc_5)) (.node (.leaf w22cc_3) (.leaf w22cc_7)))
def w22far_0 : List ℤ := [0]
def w22far_1 : List ℤ := [0]
def w22far_2 : List ℤ := [0]
def w22far_3 : List ℤ := [0]
def w22far_4 : List ℤ := [0]
def w22far_5 : List ℤ := [0]
def w22far_6 : List ℤ := [0]
def w22far_7 : List ℤ := [0]
def w22farT : RowTree := .node (.node (.node (.leaf w22far_0) (.leaf w22far_4)) (.node (.leaf w22far_2) (.leaf w22far_6))) (.node (.node (.leaf w22far_1) (.leaf w22far_5)) (.node (.leaf w22far_3) (.leaf w22far_7)))
def w22Sigma : ℤ := 485189591047357844152565
def w22Mu : ℤ := 263128782463346404318752
def w22C (k i : ℕ) : ℤ := w22ccT.get2 i (i - k)
def w22Wt : List ℕ := [152, 152, 152, 152, 152, 256, 152, 152]
def w22wt (i : ℕ) : ℕ := w22Wt.getD i 1
theorem w22_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w22wt w22mbT.get2)
    (scaleBand w22wt w22rbT.get2) (scaleFar w22wt 256 (fun i => w22farT.get2 i 0)) w22Sigma w22C w22Mu = true := by decide +kernel
theorem w22_wt : ∀ i < 8, 0 < w22wt i ∧ w22wt i ≤ 256 := by decide +kernel
theorem w22_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w22mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w22rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w22farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w22Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w22wt 256 (fun i hi => (w22_wt i hi).1) (fun i hi => (w22_wt i hi).2) (by decide)
    (by decide) (by decide) w22_check W hWs hnear hfar x

def w23mb_0 : List ℤ := [34754127074133882159, 176505407972883767, 121561664816982, 4151230, 0, 0, 0, 0]
def w23mb_1 : List ℤ := [31648981605175777897, 272854077180783827, 133417387634831, 5264941, 0, 0, 0, 0]
def w23mb_2 : List ℤ := [33975948180876539804, 333250926918140383, 141976259525843, 0, 0, 0, 0, 0]
def w23mb_3 : List ℤ := [35328120853643198927, 50098499165998611, 0, 0, 0, 0, 0, 0]
def w23mb_4 : List ℤ := [36571639485253253453, 0, 0, 0, 0, 0, 0, 0]
def w23mbT : RowTree := .node (.node (.node (.leaf w23mb_0) (.leaf w23mb_4)) (.leaf w23mb_2)) (.node (.leaf w23mb_1) (.leaf w23mb_3))
def w23rb_0 : List ℤ := [3224394870101639169, 142397441944059905, 12399741272065, 2163981, 2, 0, 0, 0]
def w23rb_1 : List ℤ := [3224394861511704577, 143177882330464257, 12672834404353, 2272298, 0, 0, 0, 0]
def w23rb_2 : List ℤ := [3224394870101639169, 143956991545442305, 12949936111617, 0, 0, 0, 0, 0]
def w23rb_3 : List ℤ := [3224394870101639169, 144734770125864961, 0, 0, 0, 0, 0, 0]
def w23rb_4 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w23rbT : RowTree := .node (.node (.node (.leaf w23rb_0) (.leaf w23rb_4)) (.leaf w23rb_2)) (.node (.leaf w23rb_1) (.leaf w23rb_3))
def w23cc_0 : List ℤ := [123837471009636]
def w23cc_1 : List ℤ := [36698792831884, 6121612050295]
def w23cc_2 : List ℤ := [101745280836032, 31932209173648, 4216037122]
def w23cc_3 : List ℤ := [130287820878231, 14062600485509, 15614227922, 144]
def w23cc_4 : List ℤ := [152082573420889, 1650861404990, 5993234937, 616, 0]
def w23ccT : RowTree := .node (.node (.node (.leaf w23cc_0) (.leaf w23cc_4)) (.leaf w23cc_2)) (.node (.leaf w23cc_1) (.leaf w23cc_3))
def w23far_0 : List ℤ := [0]
def w23far_1 : List ℤ := [0]
def w23far_2 : List ℤ := [0]
def w23far_3 : List ℤ := [0]
def w23far_4 : List ℤ := [0]
def w23farT : RowTree := .node (.node (.node (.leaf w23far_0) (.leaf w23far_4)) (.leaf w23far_2)) (.node (.leaf w23far_1) (.leaf w23far_3))
def w23Sigma : ℤ := 31329796288655129791
def w23Mu : ℤ := 27816696984045578845
def w23C (k i : ℕ) : ℤ := w23ccT.get2 i (i - k)
theorem w23_check : gramBandCheck 5 64 48 8 8 w23mbT.get2 w23rbT.get2 (fun i => w23farT.get2 i 0) w23Sigma w23C w23Mu = true := by
  decide +kernel
theorem w23_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 5, ∀ j < 5, near 8 i j → |W i j - (symm (bandUp 8 w23mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w23rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w23farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w23Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 5, x i ^ 2 ≤ qform 5 W x :=
  (gramBand_blocks (by decide) (by decide) w23_check W hWs hnear hfar).2 x

def w24mb_0 : List ℤ := [8692549013065336702, 1576813795012105018, 134378332474954, 9392309, 0, 0, 0, 0]
def w24mb_1 : List ℤ := [30055042969762377641, 464389592176356525, 117136660474589, 3977736, 0, 0, 0, 0]
def w24mb_2 : List ℤ := [25651242796599146157, 189037059610387158, 160867353028227, 10267262, 0, 0, 0, 0]
def w24mb_3 : List ℤ := [34544896365893299917, 467206293438772617, 125215477761351, 209076, 0, 0, 0, 0]
def w24mb_4 : List ℤ := [26319706806579154912, 9000356621530052, 73296312756785, 28458819, 0, 0, 0, 0]
def w24mb_5 : List ℤ := [15163660690867996545, 1185167827720871864, 156550702015227, 444935, 0, 0, 0, 0]
def w24mb_6 : List ℤ := [31617598147494236067, 17616483564231836, 36060562284031, 38405086, 0, 0, 0, 0]
def w24mb_7 : List ℤ := [7172749988761645638, 1475650945968452852, 193198522503325, 46499786, 0, 0, 0, 0]
def w24mb_8 : List ℤ := [37543264997418255195, 1722424226748889657, 24038021403397, 21219648, 0, 0, 0, 0]
def w24mb_9 : List ℤ := [4560310251847673410, 758820831905522337, 100694859022065, 97092, 0, 0, 0, 0]
def w24mb_10 : List ℤ := [18763158860749038088, 3302179946770893, 69409386156431, 33046700, 0, 0, 0, 0]
def w24mb_11 : List ℤ := [12749590126527090560, 1083118610515272777, 93674815373933, 32106036, 0, 0, 0, 0]
def w24mb_12 : List ℤ := [16868717692468274321, 1013510435423102999, 205313482404895, 16981285, 0, 0, 0, 0]
def w24mb_13 : List ℤ := [36164744382465282362, 519771320021774876, 153534223437791, 2423344, 0, 0, 0, 0]
def w24mb_14 : List ℤ := [26500629107191183306, 71585629280982133, 215368606782106, 18531489, 0, 0, 0, 0]
def w24mb_15 : List ℤ := [36541091863955399836, 524768685667249440, 172545780353520, 0, 0, 0, 0, 0]
def w24mb_16 : List ℤ := [28681105791773220573, 573239430261097211, 0, 0, 0, 0, 0, 0]
def w24mb_17 : List ℤ := [24327593565449902708, 0, 0, 0, 0, 0, 0, 0]
def w24mbT : RowTree := .node (.node (.node (.node (.node (.leaf w24mb_0) (.leaf w24mb_16)) (.leaf w24mb_8)) (.node (.leaf w24mb_4) (.leaf w24mb_12))) (.node (.node (.leaf w24mb_2) (.leaf w24mb_10)) (.node (.leaf w24mb_6) (.leaf w24mb_14)))) (.node (.node (.node (.node (.leaf w24mb_1) (.leaf w24mb_17)) (.leaf w24mb_9)) (.node (.leaf w24mb_5) (.leaf w24mb_13))) (.node (.node (.leaf w24mb_3) (.leaf w24mb_11)) (.node (.leaf w24mb_7) (.leaf w24mb_15))))
def w24rb_0 : List ℤ := [3224394861511704577, 147832563606487041, 14396457582593, 3024402, 3, 2, 2, 2]
def w24rb_1 : List ℤ := [3224394870101639169, 148603682303246337, 14698138959873, 3168364, 3, 2, 2, 2]
def w24rb_2 : List ℤ := [3224394870101639169, 149373468754837505, 15004003368961, 3318120, 3, 2, 2, 2]
def w24rb_3 : List ℤ := [3224394861511704577, 150141924571873281, 15314075090945, 3473860, 3, 2, 2, 2]
def w24rb_4 : List ℤ := [3224394861511704577, 150909048949047297, 15628378177537, 3635777, 3, 2, 2, 2]
def w24rb_5 : List ℤ := [3224394861511704577, 151674842960101377, 15946936549377, 3804069, 3, 2, 2, 2]
def w24rb_6 : List ℤ := [3224394870101639169, 152439306605035521, 16269773897729, 3978939, 3, 2, 2, 2]
def w24rb_7 : List ℤ := [3224394861511704577, 153202440957591553, 16596913913857, 4160595, 4, 2, 2, 2]
def w24rb_8 : List ℤ := [3224394861511704577, 153964246554640385, 16928379830273, 4349250, 4, 2, 2, 2]
def w24rb_9 : List ℤ := [3224394861511704577, 154724724201488385, 17264194977793, 4545122, 4, 2, 2, 2]
def w24rb_10 : List ℤ := [3224394870101639169, 155483874703441921, 17604382425089, 4748433, 4, 2, 2, 2]
def w24rb_11 : List ℤ := [3224394870101639169, 156241698865807361, 17948964945921, 4959412, 4, 2, 2, 0]
def w24rb_12 : List ℤ := [3224394870101639169, 156998197762326529, 18297965248513, 5178291, 4, 2, 0, 0]
def w24rb_13 : List ℤ := [3224394861511704577, 157753372466741249, 18651406008321, 5405308, 5, 0, 0, 0]
def w24rb_14 : List ℤ := [3224394870101639169, 158507223784357889, 19009309474817, 5640709, 0, 0, 0, 0]
def w24rb_15 : List ℤ := [3224394870101639169, 159259753594224641, 19371697831937, 0, 0, 0, 0, 0]
def w24rb_16 : List ℤ := [3224394870101639169, 160010962164776961, 0, 0, 0, 0, 0, 0]
def w24rb_17 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w24rbT : RowTree := .node (.node (.node (.node (.node (.leaf w24rb_0) (.leaf w24rb_16)) (.leaf w24rb_8)) (.node (.leaf w24rb_4) (.leaf w24rb_12))) (.node (.node (.leaf w24rb_2) (.leaf w24rb_10)) (.node (.leaf w24rb_6) (.leaf w24rb_14)))) (.node (.node (.node (.node (.leaf w24rb_1) (.leaf w24rb_17)) (.leaf w24rb_9)) (.node (.leaf w24rb_5) (.leaf w24rb_13))) (.node (.node (.leaf w24rb_3) (.leaf w24rb_11)) (.node (.leaf w24rb_7) (.leaf w24rb_15))))
def w24cc_0 : List ℤ := [61634635876812]
def w24cc_1 : List ℤ := [185524054386374, 38736705574807]
def w24cc_2 : List ℤ := [170982471796380, 3789399280749, 3301197590]
def w24cc_3 : List ℤ := [206665194948156, 1674005852795, 956003971, 231]
def w24cc_4 : List ℤ := [173911307341433, 3423000674152, 1424568808, 32, 0]
def w24cc_5 : List ℤ := [115597033586143, 78342769235, 917397979, 91, 0, 0]
def w24cc_6 : List ℤ := [195020506456051, 15523879344205, 638148003, 2, 0, 0, 0]
def w24cc_7 : List ℤ := [35477105677715, 136611559479, 2050573952, 248, 0, 0, 0, 0]
def w24cc_8 : List ℤ := [207643183663545, 62979985746737, 279975043, 6, 0, 0, 0, 0]
def w24cc_9 : List ℤ := [15692219529163, 21149467846401, 13887341108, 502, 0, 0, 0, 0]
def w24cc_10 : List ℤ := [58602833072880, 123315458436850, 175285767, 1985, 0, 0, 0, 0]
def w24cc_11 : List ℤ := [98455888141932, 50885854004, 16363884346, 155, 0, 0, 0, 0]
def w24cc_12 : List ℤ := [125103071044931, 16657177217283, 1793356743, 16, 0, 0, 0, 0]
def w24cc_13 : List ℤ := [212114217212022, 12266497343827, 1440616080, 854, 0, 0, 0, 0]
def w24cc_14 : List ℤ := [174625305001232, 3710161540831, 2484943928, 494, 0, 0, 0, 0]
def w24cc_15 : List ℤ := [213793823840332, 620682474820, 1095979725, 206, 0, 0, 0, 0]
def w24cc_16 : List ℤ := [183823216256745, 3716543579705, 1867421383, 17, 0, 0, 0, 0]
def w24cc_17 : List ℤ := [165625454518880, 4721723257536, 1222014318, 161, 0, 0, 0, 0]
def w24ccT : RowTree := .node (.node (.node (.node (.node (.leaf w24cc_0) (.leaf w24cc_16)) (.leaf w24cc_8)) (.node (.leaf w24cc_4) (.leaf w24cc_12))) (.node (.node (.leaf w24cc_2) (.leaf w24cc_10)) (.node (.leaf w24cc_6) (.leaf w24cc_14)))) (.node (.node (.node (.node (.leaf w24cc_1) (.leaf w24cc_17)) (.leaf w24cc_9)) (.node (.leaf w24cc_5) (.leaf w24cc_13))) (.node (.node (.leaf w24cc_3) (.leaf w24cc_11)) (.node (.leaf w24cc_7) (.leaf w24cc_15))))
def w24far_0 : List ℤ := [20]
def w24far_1 : List ℤ := [18]
def w24far_2 : List ℤ := [16]
def w24far_3 : List ℤ := [14]
def w24far_4 : List ℤ := [12]
def w24far_5 : List ℤ := [10]
def w24far_6 : List ℤ := [8]
def w24far_7 : List ℤ := [6]
def w24far_8 : List ℤ := [6]
def w24far_9 : List ℤ := [6]
def w24far_10 : List ℤ := [6]
def w24far_11 : List ℤ := [8]
def w24far_12 : List ℤ := [10]
def w24far_13 : List ℤ := [12]
def w24far_14 : List ℤ := [14]
def w24far_15 : List ℤ := [16]
def w24far_16 : List ℤ := [18]
def w24far_17 : List ℤ := [20]
def w24farT : RowTree := .node (.node (.node (.node (.node (.leaf w24far_0) (.leaf w24far_16)) (.leaf w24far_8)) (.node (.leaf w24far_4) (.leaf w24far_12))) (.node (.node (.leaf w24far_2) (.leaf w24far_10)) (.node (.leaf w24far_6) (.leaf w24far_14)))) (.node (.node (.node (.node (.leaf w24far_1) (.leaf w24far_17)) (.leaf w24far_9)) (.node (.leaf w24far_5) (.leaf w24far_13))) (.node (.node (.leaf w24far_3) (.leaf w24far_11)) (.node (.leaf w24far_7) (.leaf w24far_15))))
def w24Sigma : ℤ := 288281821510370651733688
def w24Mu : ℤ := 64954857032469009120233
def w24C (k i : ℕ) : ℤ := w24ccT.get2 i (i - k)
def w24Wt : List ℕ := [152, 152, 152, 152, 152, 152, 152, 152, 152, 256, 152, 152, 152, 152, 152, 152, 152, 152]
def w24wt (i : ℕ) : ℕ := w24Wt.getD i 1
theorem w24_check : gramBandCheck 18 (64 + 2 * 8) 48 8 8 (scaleBand w24wt w24mbT.get2)
    (scaleBand w24wt w24rbT.get2) (scaleFar w24wt 256 (fun i => w24farT.get2 i 0)) w24Sigma w24C w24Mu = true := by decide +kernel
theorem w24_wt : ∀ i < 18, 0 < w24wt i ∧ w24wt i ≤ 256 := by decide +kernel
theorem w24_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 18, ∀ j < 18, near 8 i j → |W i j - (symm (bandUp 8 w24mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w24rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w24farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w24Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 18, x i ^ 2 ≤ qform 18 W x :=
  gramBand_scaled w24wt 256 (fun i hi => (w24_wt i hi).1) (fun i hi => (w24_wt i hi).2) (by decide)
    (by decide) (by decide) w24_check W hWs hnear hfar x

def w25mb_0 : List ℤ := [33452665419964284790, 1105629745294977064, 122139745141307, 68920350, 0, 0, 0, 0]
def w25mb_1 : List ℤ := [18493219886401191451, 1561511562956516633, 46161666263020, 6892, 0, 0, 0, 0]
def w25mb_2 : List ℤ := [6854368758361675554, 150667570556659, 44020098265254, 78798167, 0, 0, 0, 0]
def w25mb_3 : List ℤ := [6463446530039387561, 1654289296348552799, 249967869503192, 15203300, 0, 0, 0, 0]
def w25mb_4 : List ℤ := [35941627526860620271, 308103973447577773, 259991155098157, 6478385, 0, 0, 0, 0]
def w25mb_5 : List ℤ := [36699253809712313239, 126643336438508556, 256906805703817, 0, 0, 0, 0, 0]
def w25mb_6 : List ℤ := [35650384367708227982, 194115634297484289, 0, 0, 0, 0, 0, 0]
def w25mb_7 : List ℤ := [29077740316363680497, 0, 0, 0, 0, 0, 0, 0]
def w25mbT : RowTree := .node (.node (.node (.leaf w25mb_0) (.leaf w25mb_4)) (.node (.leaf w25mb_2) (.leaf w25mb_6))) (.node (.node (.leaf w25mb_1) (.leaf w25mb_5)) (.node (.leaf w25mb_3) (.leaf w25mb_7)))
def w25rb_0 : List ℤ := [3224394870101639169, 163002617339838465, 21251678502913, 7243483, 7, 2, 2, 2]
def w25rb_1 : List ℤ := [3224394870101639169, 163747242799267841, 21641432924161, 7544849, 7, 2, 2, 0]
def w25rb_2 : List ℤ := [3224394861511704577, 164490556414623745, 22035822837761, 7856748, 8, 2, 0, 0]
def w25rb_3 : List ℤ := [3224394861511704577, 165232559796518913, 22434869116929, 8179476, 8, 0, 0, 0]
def w25rb_4 : List ℤ := [3224394870101639169, 165973253750259713, 22838592339969, 8513333, 0, 0, 0, 0]
def w25rb_5 : List ℤ := [3224394861511704577, 166712640691765249, 23247013052417, 0, 0, 0, 0, 0]
def w25rb_6 : List ℤ := [3224394861511704577, 167450722231648257, 0, 0, 0, 0, 0, 0]
def w25rb_7 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w25rbT : RowTree := .node (.node (.node (.leaf w25rb_0) (.leaf w25rb_4)) (.node (.leaf w25rb_2) (.leaf w25rb_6))) (.node (.node (.leaf w25rb_1) (.leaf w25rb_5)) (.node (.leaf w25rb_3) (.leaf w25rb_7)))
def w25cc_0 : List ℤ := [342275463441965]
def w25cc_1 : List ℤ := [228049099812985, 13873748207873]
def w25cc_2 : List ℤ := [36592822118720, 29408666103993, 1532643344]
def w25cc_3 : List ℤ := [22771100631283, 16985429148, 869386615, 865]
def w25cc_4 : List ℤ := [172514681644924, 312023492110866, 5166720451, 0, 0]
def w25cc_5 : List ℤ := [360984840352010, 7585356235471, 47147647441, 9249, 0, 0]
def w25cc_6 : List ℤ := [354759379359862, 1506655762203, 6472797579, 2868, 0, 0, 0]
def w25cc_7 : List ℤ := [313588419229669, 2350087817626, 3056655582, 161, 0, 0, 0, 0]
def w25ccT : RowTree := .node (.node (.node (.leaf w25cc_0) (.leaf w25cc_4)) (.node (.leaf w25cc_2) (.leaf w25cc_6))) (.node (.node (.leaf w25cc_1) (.leaf w25cc_5)) (.node (.leaf w25cc_3) (.leaf w25cc_7)))
def w25far_0 : List ℤ := [0]
def w25far_1 : List ℤ := [0]
def w25far_2 : List ℤ := [0]
def w25far_3 : List ℤ := [0]
def w25far_4 : List ℤ := [0]
def w25far_5 : List ℤ := [0]
def w25far_6 : List ℤ := [0]
def w25far_7 : List ℤ := [0]
def w25farT : RowTree := .node (.node (.node (.leaf w25far_0) (.leaf w25far_4)) (.node (.leaf w25far_2) (.leaf w25far_6))) (.node (.node (.leaf w25far_1) (.leaf w25far_5)) (.node (.leaf w25far_3) (.leaf w25far_7)))
def w25Sigma : ℤ := 6347137422268009922
def w25Mu : ℤ := 2788556359232208113
def w25C (k i : ℕ) : ℤ := w25ccT.get2 i (i - k)
theorem w25_check : gramBandCheck 8 64 48 8 8 w25mbT.get2 w25rbT.get2 (fun i => w25farT.get2 i 0) w25Sigma w25C w25Mu = true := by
  decide +kernel
theorem w25_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w25mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w25rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w25farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w25Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w25_check W hWs hnear hfar).2 x

def w26mb_0 : List ℤ := [16589620117346573801, 994147529390544520, 60264238954780, 108091754, 0, 0, 0, 0]
def w26mb_1 : List ℤ := [7685709481186794533, 1715217206925393453, 302615313027915, 124586773, 0, 0, 0, 0]
def w26mb_2 : List ℤ := [37820085534303313056, 1915295788327017364, 37385569102598, 5774147, 0, 0, 0, 0]
def w26mb_3 : List ℤ := [4577731997462577678, 86485004046344056, 304276595702944, 37502515, 0, 0, 0, 0]
def w26mb_4 : List ℤ := [36770428916209669536, 539874535344785181, 252867908368606, 1503600, 0, 0, 0, 0]
def w26mb_5 : List ℤ := [30011682792658663541, 20709602304864968, 143840625516488, 87083358, 0, 0, 0, 0]
def w26mb_6 : List ℤ := [16844274741186957679, 1166625350372032501, 318686739311655, 6692638, 0, 0, 0, 0]
def w26mb_7 : List ℤ := [36617747748234697511, 86370732419108521, 217042903670195, 61127384, 0, 0, 0, 0]
def w26mb_8 : List ℤ := [24574570219848290774, 766209447897737446, 331650538060351, 0, 0, 0, 0, 0]
def w26mb_9 : List ℤ := [36881381419236658186, 440460012918695529, 0, 0, 0, 0, 0, 0]
def w26mb_10 : List ℤ := [34517653231558921134, 0, 0, 0, 0, 0, 0, 0]
def w26mbT : RowTree := .node (.node (.node (.node (.leaf w26mb_0) (.leaf w26mb_8)) (.leaf w26mb_4)) (.node (.node (.leaf w26mb_2) (.leaf w26mb_10)) (.leaf w26mb_6))) (.node (.node (.node (.leaf w26mb_1) (.leaf w26mb_9)) (.leaf w26mb_5)) (.node (.leaf w26mb_3) (.leaf w26mb_7)))
def w26rb_0 : List ℤ := [3224394870101639169, 170390031150612481, 25360283729921, 10767838, 12, 2, 2, 2]
def w26rb_1 : List ℤ := [3224394861511704577, 171121613599670273, 25797309956097, 11188557, 13, 2, 2, 2]
def w26rb_2 : List ℤ := [3224394870101639169, 171851901921394689, 26239172280321, 11623042, 14, 2, 2, 2]
def w26rb_3 : List ℤ := [3224394861511704577, 172580897994833921, 26685889970177, 12071652, 15, 2, 2, 2]
def w26rb_4 : List ℤ := [3224394870101639169, 173308604504342529, 27137481900033, 12534753, 16, 2, 2, 0]
def w26rb_5 : List ℤ := [3224394870101639169, 174035023328968705, 27593966813185, 13012717, 17, 2, 0, 0]
def w26rb_6 : List ℤ := [3224394861511704577, 174760156347760641, 28055363518465, 13505924, 18, 0, 0, 0]
def w26rb_7 : List ℤ := [3224394861511704577, 175484005976637441, 28521690300417, 14014760, 0, 0, 0, 0]
def w26rb_8 : List ℤ := [3224394870101639169, 176206574631518209, 28992965640193, 0, 0, 0, 0, 0]
def w26rb_9 : List ℤ := [3224394870101639169, 176927863654580225, 0, 0, 0, 0, 0, 0]
def w26rb_10 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w26rbT : RowTree := .node (.node (.node (.node (.leaf w26rb_0) (.leaf w26rb_8)) (.leaf w26rb_4)) (.node (.node (.leaf w26rb_2) (.leaf w26rb_10)) (.leaf w26rb_6))) (.node (.node (.node (.leaf w26rb_1) (.leaf w26rb_9)) (.leaf w26rb_5)) (.node (.leaf w26rb_3) (.leaf w26rb_7)))
def w26cc_0 : List ℤ := [125058538700458]
def w26cc_1 : List ℤ := [41878719764183, 12036621232599]
def w26cc_2 : List ℤ := [208567629978140, 62014231466336, 729648062]
def w26cc_3 : List ℤ := [6833763213830, 23412662749161, 18427268873, 2204]
def w26cc_4 : List ℤ := [211447881034842, 32272443887511, 271407630, 4504, 0]
def w26cc_5 : List ℤ := [188890817466353, 3848623297135, 113546069502, 42, 0, 0]
def w26cc_6 : List ℤ := [125518994819748, 165970724884, 1810743659, 13995, 0, 0, 0]
def w26cc_7 : List ℤ := [213294817662497, 14073075449866, 1153022609, 11, 0, 0, 0, 0]
def w26cc_8 : List ℤ := [165695689862778, 612877536926, 3844338725, 698, 0, 0, 0, 0]
def w26cc_9 : List ℤ := [214565961283667, 7001692674066, 1540750766, 81, 0, 0, 0, 0]
def w26cc_10 : List ℤ := [206798675303364, 3108128378487, 3030655701, 434, 0, 0, 0, 0]
def w26ccT : RowTree := .node (.node (.node (.node (.leaf w26cc_0) (.leaf w26cc_8)) (.leaf w26cc_4)) (.node (.node (.leaf w26cc_2) (.leaf w26cc_10)) (.leaf w26cc_6))) (.node (.node (.node (.leaf w26cc_1) (.leaf w26cc_9)) (.leaf w26cc_5)) (.node (.leaf w26cc_3) (.leaf w26cc_7)))
def w26far_0 : List ℤ := [6]
def w26far_1 : List ℤ := [4]
def w26far_2 : List ℤ := [2]
def w26far_3 : List ℤ := [0]
def w26far_4 : List ℤ := [0]
def w26far_5 : List ℤ := [0]
def w26far_6 : List ℤ := [0]
def w26far_7 : List ℤ := [0]
def w26far_8 : List ℤ := [2]
def w26far_9 : List ℤ := [4]
def w26far_10 : List ℤ := [6]
def w26farT : RowTree := .node (.node (.node (.node (.leaf w26far_0) (.leaf w26far_8)) (.leaf w26far_4)) (.node (.node (.leaf w26far_2) (.leaf w26far_10)) (.leaf w26far_6))) (.node (.node (.node (.leaf w26far_1) (.leaf w26far_9)) (.leaf w26far_5)) (.node (.leaf w26far_3) (.leaf w26far_7)))
def w26Sigma : ℤ := 290929501079126631880540
def w26Mu : ℤ := 66210948097585715829027
def w26C (k i : ℕ) : ℤ := w26ccT.get2 i (i - k)
def w26Wt : List ℕ := [152, 152, 152, 256, 152, 152, 152, 152, 152, 152, 152]
def w26wt (i : ℕ) : ℕ := w26Wt.getD i 1
theorem w26_check : gramBandCheck 11 (64 + 2 * 8) 48 8 8 (scaleBand w26wt w26mbT.get2)
    (scaleBand w26wt w26rbT.get2) (scaleFar w26wt 256 (fun i => w26farT.get2 i 0)) w26Sigma w26C w26Mu = true := by decide +kernel
theorem w26_wt : ∀ i < 11, 0 < w26wt i ∧ w26wt i ≤ 256 := by decide +kernel
theorem w26_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 11, ∀ j < 11, near 8 i j → |W i j - (symm (bandUp 8 w26mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w26rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w26farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w26Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 11, x i ^ 2 ≤ qform 11 W x :=
  gramBand_scaled w26wt 256 (fun i hi => (w26_wt i hi).1) (fun i hi => (w26_wt i hi).2) (by decide)
    (by decide) (by decide) w26_check W hWs hnear hfar x

def w27mb_0 : List ℤ := [27344619549958911883, 1006787716930887071, 304956294026366, 8643041, 0, 0, 0, 0]
def w27mb_1 : List ℤ := [31261342573985990784, 89892056354528900, 356613536718821, 130219060, 0, 0, 0, 0]
def w27mb_2 : List ℤ := [36030939505386805469, 1310247341776810810, 162879204455996, 10334995, 0, 0, 0, 0]
def w27mb_3 : List ℤ := [16159528831679080784, 101336795439439721, 376011735776841, 49152663, 0, 0, 0, 0]
def w27mb_4 : List ℤ := [36807037147811249810, 464584389438737533, 343607783030293, 7161503, 0, 0, 0, 0]
def w27mb_5 : List ℤ := [33086938815804558667, 65447412909289286, 340504544780074, 40892570, 0, 0, 0, 0]
def w27mb_6 : List ℤ := [32335854900749871129, 360377725221842771, 44336977358946, 280524896, 0, 0, 0, 0]
def w27mb_7 : List ℤ := [4156624122282096356, 2412339078465646535, 354805180310381, 62220863, 0, 0, 0, 0]
def w27mb_8 : List ℤ := [32616538994966436780, 521317267900340263, 329533856777115, 235891945, 0, 0, 0, 0]
def w27mb_9 : List ℤ := [29836463709875413707, 1911206601158413960, 68059937350981, 4557799, 0, 0, 0, 0]
def w27mb_10 : List ℤ := [6057391590910884506, 36101806257708710, 375393707374232, 45516507, 0, 0, 0, 0]
def w27mb_11 : List ℤ := [33034724841756506428, 344693909431511729, 150539880549329, 188420339, 0, 0, 0, 0]
def w27mb_12 : List ℤ := [13070542806842117961, 1389169631017599259, 272230510047312, 326383022, 0, 0, 0, 0]
def w27mb_13 : List ℤ := [23269890280210900799, 2343082283966200232, 131318939164863, 943407, 0, 0, 0, 0]
def w27mb_14 : List ℤ := [11016675316130931116, 6620303691571020, 251348269689466, 208590139, 0, 0, 0, 0]
def w27mb_15 : List ℤ := [20862854969940848379, 1410438786077961889, 375042450300905, 302557904, 0, 0, 0, 0]
def w27mb_16 : List ℤ := [30599793395835074930, 1991110233927088757, 72886416829343, 874793, 0, 0, 0, 0]
def w27mb_17 : List ℤ := [5848859605763583097, 5641976084771176, 256385285088892, 156834307, 0, 0, 0, 0]
def w27mb_18 : List ℤ := [20371448828842643546, 969045989699639277, 229158622778391, 188177251, 0, 0, 0, 0]
def w27mb_19 : List ℤ := [17950305961312334891, 1130324734766294215, 356833328754700, 164861679, 0, 0, 0, 0]
def w27mb_20 : List ℤ := [27535455284284100777, 964657764410721350, 444131407148022, 322629944, 0, 0, 0, 0]
def w27mb_21 : List ℤ := [33727518360749652734, 1839854328766627492, 113305304069712, 82214904, 0, 0, 0, 0]
def w27mb_22 : List ℤ := [8466950743715727083, 457400282610743834, 420872000262836, 5376641, 0, 0, 0, 0]
def w27mb_23 : List ℤ := [31062192260926258901, 28684197520340165, 93826363516808, 491139282, 0, 0, 0, 0]
def w27mb_24 : List ℤ := [6852878997711726203, 2569595335065087376, 394893324717424, 7092880, 0, 0, 0, 0]
def w27mb_25 : List ℤ := [28332132811563916282, 36100225220243100, 396508342177997, 126611149, 0, 0, 0, 0]
def w27mb_26 : List ℤ := [28119072463626772441, 623968723527662765, 406095379423876, 286850191, 0, 0, 0, 0]
def w27mb_27 : List ℤ := [28403409749621966731, 1381694596335242825, 356896226459876, 110392980, 0, 0, 0, 0]
def w27mb_28 : List ℤ := [24563489285213617625, 519623118953144859, 451001648099478, 0, 0, 0, 0, 0]
def w27mb_29 : List ℤ := [30633105440184013068, 1786523761184003448, 0, 0, 0, 0, 0, 0]
def w27mb_30 : List ℤ := [9724934247934724433, 0, 0, 0, 0, 0, 0, 0]
def w27mbT : RowTree := .node (.node (.node (.node (.node (.leaf w27mb_0) (.leaf w27mb_16)) (.node (.leaf w27mb_8) (.leaf w27mb_24))) (.node (.node (.leaf w27mb_4) (.leaf w27mb_20)) (.node (.leaf w27mb_12) (.leaf w27mb_28)))) (.node (.node (.node (.leaf w27mb_2) (.leaf w27mb_18)) (.node (.leaf w27mb_10) (.leaf w27mb_26))) (.node (.node (.leaf w27mb_6) (.leaf w27mb_22)) (.node (.leaf w27mb_14) (.leaf w27mb_30))))) (.node (.node (.node (.node (.leaf w27mb_1) (.leaf w27mb_17)) (.node (.leaf w27mb_9) (.leaf w27mb_25))) (.node (.node (.leaf w27mb_5) (.leaf w27mb_21)) (.node (.leaf w27mb_13) (.leaf w27mb_29)))) (.node (.node (.node (.leaf w27mb_3) (.leaf w27mb_19)) (.node (.leaf w27mb_11) (.leaf w27mb_27))) (.node (.node (.leaf w27mb_7) (.leaf w27mb_23)) (.leaf w27mb_15))))
def w27rb_0 : List ℤ := [3224394870101639169, 179800276578861057, 31424198868993, 17418565, 27, 2, 2, 2]
def w27rb_1 : List ℤ := [3224394861511704577, 180515205023793153, 31925540421633, 18048243, 29, 2, 2, 2]
def w27rb_2 : List ℤ := [3224394870101639169, 181228868869292033, 32431954067457, 18696906, 31, 2, 2, 2]
def w27rb_3 : List ℤ := [3224394870101639169, 181941269725970433, 32943456780289, 19365008, 33, 2, 2, 2]
def w27rb_4 : List ℤ := [3224394870101639169, 182652410546618369, 33460065402881, 20053009, 35, 2, 2, 2]
def w27rb_5 : List ℤ := [3224394861511704577, 183362293747154945, 33981796712449, 20761377, 37, 2, 2, 2]
def w27rb_6 : List ℤ := [3224394861511704577, 184070921743499265, 34508667092993, 21490591, 39, 2, 2, 2]
def w27rb_7 : List ℤ := [3224394861511704577, 184778296683134977, 35040693059585, 22241133, 41, 2, 2, 2]
def w27rb_8 : List ℤ := [3224394870101639169, 185484421787287553, 35577890865153, 23013497, 44, 2, 2, 2]
def w27rb_9 : List ℤ := [3224394861511704577, 186189299203440641, 36120276303873, 23808184, 46, 2, 2, 2]
def w27rb_10 : List ℤ := [3224394861511704577, 186892931347513345, 36667865497601, 24625703, 49, 2, 2, 2]
def w27rb_11 : List ℤ := [3224394870101639169, 187595321172295681, 37220674109441, 25466570, 52, 2, 2, 2]
def w27rb_12 : List ℤ := [3224394861511704577, 188296471362142209, 37778717671425, 26331312, 55, 2, 2, 2]
def w27rb_13 : List ℤ := [3224394861511704577, 188996383796101121, 38342011781121, 27220461, 58, 2, 2, 2]
def w27rb_14 : List ℤ := [3224394861511704577, 189695061695397889, 38910571511809, 28134562, 62, 2, 2, 2]
def w27rb_15 : List ℤ := [3224394870101639169, 190392507744387073, 39484412067841, 29074163, 66, 2, 2, 2]
def w27rb_16 : List ℤ := [3224394861511704577, 191088724358987777, 40063548588033, 30039825, 69, 2, 2, 2]
def w27rb_17 : List ℤ := [3224394861511704577, 191783713955119105, 40647995752449, 31032117, 73, 2, 2, 2]
def w27rb_18 : List ℤ := [3224394870101639169, 192477480290877441, 41237768175617, 32051614, 78, 2, 2, 2]
def w27rb_19 : List ℤ := [3224394870101639169, 193170024976875521, 41832880406529, 33098902, 82, 2, 2, 2]
def w27rb_20 : List ℤ := [3224394861511704577, 193861351234338817, 42433346863105, 34174577, 87, 2, 2, 2]
def w27rb_21 : List ℤ := [3224394870101639169, 194551461479186433, 43039181766657, 35279241, 92, 2, 2, 2]
def w27rb_22 : List ℤ := [3224394861511704577, 195240358395772929, 43650399141889, 36413507, 97, 2, 2, 2]
def w27rb_23 : List ℤ := [3224394870101639169, 195928045205323777, 44267012882433, 37577996, 103, 2, 2, 2]
def w27rb_24 : List ℤ := [3224394861511704577, 196614524860628993, 44889036881921, 38773340, 108, 2, 2, 0]
def w27rb_25 : List ℤ := [3224394870101639169, 197299798972301313, 45516484706305, 40000178, 114, 2, 0, 0]
def w27rb_26 : List ℤ := [3224394870101639169, 197983871566872577, 46149369724929, 41259159, 121, 0, 0, 0]
def w27rb_27 : List ℤ := [3224394870101639169, 198666745060261889, 46787705438209, 42550942, 0, 0, 0, 0]
def w27rb_28 : List ℤ := [3224394870101639169, 199348421331517441, 47431504953345, 0, 0, 0, 0, 0]
def w27rb_29 : List ℤ := [3224394861511704577, 200028904675606529, 0, 0, 0, 0, 0, 0]
def w27rb_30 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w27rbT : RowTree := .node (.node (.node (.node (.node (.leaf w27rb_0) (.leaf w27rb_16)) (.node (.leaf w27rb_8) (.leaf w27rb_24))) (.node (.node (.leaf w27rb_4) (.leaf w27rb_20)) (.node (.leaf w27rb_12) (.leaf w27rb_28)))) (.node (.node (.node (.leaf w27rb_2) (.leaf w27rb_18)) (.node (.leaf w27rb_10) (.leaf w27rb_26))) (.node (.node (.leaf w27rb_6) (.leaf w27rb_22)) (.node (.leaf w27rb_14) (.leaf w27rb_30))))) (.node (.node (.node (.node (.leaf w27rb_1) (.leaf w27rb_17)) (.node (.leaf w27rb_9) (.leaf w27rb_25))) (.node (.node (.leaf w27rb_5) (.leaf w27rb_21)) (.node (.leaf w27rb_13) (.leaf w27rb_29)))) (.node (.node (.node (.leaf w27rb_3) (.leaf w27rb_19)) (.node (.leaf w27rb_11) (.leaf w27rb_27))) (.node (.node (.leaf w27rb_7) (.leaf w27rb_23)) (.leaf w27rb_15))))
def w27cc_0 : List ℤ := [153274657223250]
def w27cc_1 : List ℤ := [165695803467928, 7052895104398]
def w27cc_2 : List ℤ := [180621844927438, 582427504284, 2136323991]
def w27cc_3 : List ℤ := [105951046698383, 7789013700245, 2310926776, 61]
def w27cc_4 : List ℤ := [182903805647291, 1026908342269, 968267231, 844, 0]
def w27cc_5 : List ℤ := [171614188595126, 2727334047488, 3810623294, 61, 0, 0]
def w27cc_6 : List ℤ := [168680460718697, 409454041197, 2017158943, 498, 0, 0, 0]
def w27cc_7 : List ℤ := [31271680313069, 4587985615431, 4260882784, 84, 0, 0, 0, 0]
def w27cc_8 : List ℤ := [36162257976721, 165659708007763, 282228698, 256, 0, 0, 0, 0]
def w27cc_9 : List ℤ := [160394682207557, 15367509280896, 24365122281, 1786, 0, 0, 0, 0]
def w27cc_10 : List ℤ := [16275252587682, 12793392328521, 9784609602, 4273, 0, 0, 0, 0]
def w27cc_11 : List ℤ := [171429471784676, 2381418671876, 455617933, 7004, 0, 0, 0, 0]
def w27cc_12 : List ℤ := [89169440908607, 2158632844900, 24766185441, 31, 0, 0, 0, 0]
def w27cc_13 : List ℤ := [136477071307253, 16727787938097, 942900641, 3003, 0, 0, 0, 0]
def w27cc_14 : List ℤ := [73537114997344, 18433943417072, 3278088086, 1180, 0, 0, 0, 0]
def w27cc_15 : List ℤ := [127742956211045, 96406444001, 1033159418, 3930, 0, 0, 0, 0]
def w27cc_16 : List ℤ := [163190629207587, 11855422842160, 3670026346, 7, 0, 0, 0, 0]
def w27cc_17 : List ℤ := [4743208804257, 13100635566727, 3152414633, 3046, 0, 0, 0, 0]
def w27cc_18 : List ℤ := [125636443143819, 1275875316372, 479568982, 2543, 0, 0, 0, 0]
def w27cc_19 : List ℤ := [114526802510098, 8281284727751, 58039107057, 6, 0, 0, 0, 0]
def w27cc_20 : List ℤ := [152850122395700, 10597176355597, 1958485501, 35503, 0, 0, 0, 0]
def w27cc_21 : List ℤ := [173426452256281, 6776297713366, 3345477631, 1608, 0, 0, 0, 0]
def w27cc_22 : List ℤ := [53554522288066, 11391038538552, 3119935028, 1546, 0, 0, 0, 0]
def w27cc_23 : List ℤ := [164844535707032, 9170501422154, 701511372, 2266, 0, 0, 0, 0]
def w27cc_24 : List ℤ := [35521194354848, 186369776879, 8438276435, 509, 0, 0, 0, 0]
def w27cc_25 : List ℤ := [135241269595172, 77674242609964, 611153347, 108, 0, 0, 0, 0]
def w27cc_26 : List ℤ := [155219738048796, 279760245932, 11936915013, 3199, 0, 0, 0, 0]
def w27cc_27 : List ℤ := [156135999877258, 4316335300134, 3148059577, 214, 0, 0, 0, 0]
def w27cc_28 : List ℤ := [142064237191704, 9501787876238, 2809189080, 1005, 0, 0, 0, 0]
def w27cc_29 : List ℤ := [163624254802847, 3927221697248, 2454362843, 1984, 0, 0, 0, 0]
def w27cc_30 : List ℤ := [66445083521130, 11723517991918, 3408734912, 759, 0, 0, 0, 0]
def w27ccT : RowTree := .node (.node (.node (.node (.node (.leaf w27cc_0) (.leaf w27cc_16)) (.node (.leaf w27cc_8) (.leaf w27cc_24))) (.node (.node (.leaf w27cc_4) (.leaf w27cc_20)) (.node (.leaf w27cc_12) (.leaf w27cc_28)))) (.node (.node (.node (.leaf w27cc_2) (.leaf w27cc_18)) (.node (.leaf w27cc_10) (.leaf w27cc_26))) (.node (.node (.leaf w27cc_6) (.leaf w27cc_22)) (.node (.leaf w27cc_14) (.leaf w27cc_30))))) (.node (.node (.node (.node (.leaf w27cc_1) (.leaf w27cc_17)) (.node (.leaf w27cc_9) (.leaf w27cc_25))) (.node (.node (.leaf w27cc_5) (.leaf w27cc_21)) (.node (.leaf w27cc_13) (.leaf w27cc_29)))) (.node (.node (.node (.leaf w27cc_3) (.leaf w27cc_19)) (.node (.leaf w27cc_11) (.leaf w27cc_27))) (.node (.node (.leaf w27cc_7) (.leaf w27cc_23)) (.leaf w27cc_15))))
def w27far_0 : List ℤ := [46]
def w27far_1 : List ℤ := [44]
def w27far_2 : List ℤ := [42]
def w27far_3 : List ℤ := [40]
def w27far_4 : List ℤ := [38]
def w27far_5 : List ℤ := [36]
def w27far_6 : List ℤ := [34]
def w27far_7 : List ℤ := [32]
def w27far_8 : List ℤ := [32]
def w27far_9 : List ℤ := [32]
def w27far_10 : List ℤ := [32]
def w27far_11 : List ℤ := [32]
def w27far_12 : List ℤ := [32]
def w27far_13 : List ℤ := [32]
def w27far_14 : List ℤ := [32]
def w27far_15 : List ℤ := [32]
def w27far_16 : List ℤ := [32]
def w27far_17 : List ℤ := [32]
def w27far_18 : List ℤ := [32]
def w27far_19 : List ℤ := [32]
def w27far_20 : List ℤ := [32]
def w27far_21 : List ℤ := [32]
def w27far_22 : List ℤ := [32]
def w27far_23 : List ℤ := [32]
def w27far_24 : List ℤ := [34]
def w27far_25 : List ℤ := [36]
def w27far_26 : List ℤ := [38]
def w27far_27 : List ℤ := [40]
def w27far_28 : List ℤ := [42]
def w27far_29 : List ℤ := [44]
def w27far_30 : List ℤ := [46]
def w27farT : RowTree := .node (.node (.node (.node (.node (.leaf w27far_0) (.leaf w27far_16)) (.node (.leaf w27far_8) (.leaf w27far_24))) (.node (.node (.leaf w27far_4) (.leaf w27far_20)) (.node (.leaf w27far_12) (.leaf w27far_28)))) (.node (.node (.node (.leaf w27far_2) (.leaf w27far_18)) (.node (.leaf w27far_10) (.leaf w27far_26))) (.node (.node (.leaf w27far_6) (.leaf w27far_22)) (.node (.leaf w27far_14) (.leaf w27far_30))))) (.node (.node (.node (.node (.leaf w27far_1) (.leaf w27far_17)) (.node (.leaf w27far_9) (.leaf w27far_25))) (.node (.node (.leaf w27far_5) (.leaf w27far_21)) (.node (.leaf w27far_13) (.leaf w27far_29)))) (.node (.node (.node (.leaf w27far_3) (.leaf w27far_19)) (.node (.leaf w27far_11) (.leaf w27far_27))) (.node (.node (.leaf w27far_7) (.leaf w27far_23)) (.leaf w27far_15))))
def w27Sigma : ℤ := 257165482287612618345021
def w27Mu : ℤ := 33762827723841405019126
def w27C (k i : ℕ) : ℤ := w27ccT.get2 i (i - k)
def w27Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 256, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]
def w27wt (i : ℕ) : ℕ := w27Wt.getD i 1
theorem w27_check : gramBandCheck 31 (64 + 2 * 8) 48 8 8 (scaleBand w27wt w27mbT.get2)
    (scaleBand w27wt w27rbT.get2) (scaleFar w27wt 256 (fun i => w27farT.get2 i 0)) w27Sigma w27C w27Mu = true := by decide +kernel
theorem w27_wt : ∀ i < 31, 0 < w27wt i ∧ w27wt i ≤ 256 := by decide +kernel
theorem w27_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 31, ∀ j < 31, near 8 i j → |W i j - (symm (bandUp 8 w27mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w27rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 31, ∑ j ∈ (range 31).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w27farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w27Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 31, x i ^ 2 ≤ qform 31 W x :=
  gramBand_scaled w27wt 256 (fun i hi => (w27_wt i hi).1) (fun i hi => (w27_wt i hi).2) (by decide)
    (by decide) (by decide) w27_check W hWs hnear hfar x

def w28mb_0 : List ℤ := [17129012246821847669, 116920113949752479, 585156154222598, 278979812, 0, 0, 0, 0]
def w28mb_1 : List ℤ := [36706536266355151294, 1085348996485489797, 374704586165400, 10592524, 0, 0, 0, 0]
def w28mb_2 : List ℤ := [23162141960836151366, 40212684597068664, 504339768194927, 148089715, 0, 0, 0, 0]
def w28mb_3 : List ℤ := [30836435345811667054, 543307597051662743, 518759777587031, 152654873, 0, 0, 0, 0]
def w28mb_4 : List ℤ := [31305451663507704665, 545890479400689308, 572877558216538, 102308972, 0, 0, 0, 0]
def w28mb_5 : List ℤ := [34116632622982787643, 355899285396679064, 170792370295875, 0, 0, 0, 0, 0]
def w28mb_6 : List ℤ := [10058417232986385731, 3729544085514500955, 0, 0, 0, 0, 0, 0]
def w28mb_7 : List ℤ := [11835960470224515526, 0, 0, 0, 0, 0, 0, 0]
def w28mbT : RowTree := .node (.node (.node (.leaf w28mb_0) (.leaf w28mb_4)) (.node (.leaf w28mb_2) (.leaf w28mb_6))) (.node (.node (.leaf w28mb_1) (.leaf w28mb_5)) (.node (.leaf w28mb_3) (.leaf w28mb_7)))
def w28rb_0 : List ℤ := [3224394870101639169, 203413513924771841, 51409762910209, 52569180, 185, 2, 2, 2]
def w28rb_1 : List ℤ := [3224394861511704577, 204086894466695169, 52092166602753, 54148226, 195, 2, 2, 0]
def w28rb_2 : List ℤ := [3224394870101639169, 204759100871933953, 52780134432769, 55766432, 205, 2, 0, 0]
def w28rb_3 : List ℤ := [3224394870101639169, 205430136361713665, 53473678458881, 57424553, 216, 0, 0, 0]
def w28rb_4 : List ℤ := [3224394870101639169, 206100003620388865, 54172810346497, 59123355, 0, 0, 0, 0]
def w28rb_5 : List ℤ := [3224394861511704577, 206768705869185025, 54877541892097, 0, 0, 0, 0, 0]
def w28rb_6 : List ℤ := [3224394861511704577, 207436245792456705, 0, 0, 0, 0, 0, 0]
def w28rb_7 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w28rbT : RowTree := .node (.node (.node (.leaf w28rb_0) (.leaf w28rb_4)) (.node (.leaf w28rb_2) (.leaf w28rb_6))) (.node (.node (.leaf w28rb_1) (.leaf w28rb_5)) (.node (.leaf w28rb_3) (.leaf w28rb_7)))
def w28cc_0 : List ℤ := [209171207098098]
def w28cc_1 : List ℤ := [356307600593798, 2400751387466]
def w28cc_2 : List ℤ := [261936969114489, 13082823918039, 12015164899]
def w28cc_3 : List ℤ := [318962013016859, 659139770445, 4516726353, 5728]
def w28cc_4 : List ℤ := [322012923567482, 7315864632562, 8269633783, 128, 0]
def w28cc_5 : List ℤ := [340236695752897, 7280858875133, 6985334261, 2428, 0, 0]
def w28cc_6 : List ℤ := [111620260594665, 4492519994818, 7640967744, 2056, 0, 0, 0]
def w28cc_7 : List ℤ := [20189887474225, 143506744251437, 2155992120, 1365, 0, 0, 0, 0]
def w28ccT : RowTree := .node (.node (.node (.leaf w28cc_0) (.leaf w28cc_4)) (.node (.leaf w28cc_2) (.leaf w28cc_6))) (.node (.node (.leaf w28cc_1) (.leaf w28cc_5)) (.node (.leaf w28cc_3) (.leaf w28cc_7)))
def w28far_0 : List ℤ := [0]
def w28far_1 : List ℤ := [0]
def w28far_2 : List ℤ := [0]
def w28far_3 : List ℤ := [0]
def w28far_4 : List ℤ := [0]
def w28far_5 : List ℤ := [0]
def w28far_6 : List ℤ := [0]
def w28far_7 : List ℤ := [0]
def w28farT : RowTree := .node (.node (.node (.leaf w28far_0) (.leaf w28far_4)) (.node (.leaf w28far_2) (.leaf w28far_6))) (.node (.node (.leaf w28far_1) (.leaf w28far_5)) (.node (.leaf w28far_3) (.leaf w28far_7)))
def w28Sigma : ℤ := 7152861844676140506
def w28Mu : ℤ := 3514207858634889183
def w28C (k i : ℕ) : ℤ := w28ccT.get2 i (i - k)
theorem w28_check : gramBandCheck 8 64 48 8 8 w28mbT.get2 w28rbT.get2 (fun i => w28farT.get2 i 0) w28Sigma w28C w28Mu = true := by
  decide +kernel
theorem w28_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w28mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w28rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w28farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w28Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w28_check W hWs hnear hfar).2 x

def w29mb_0 : List ℤ := [26483957777233602617, 1498544165176477813, 494327654788893, 102665953, 0, 0, 0, 0]
def w29mb_1 : List ℤ := [26884347964741434403, 301960574269685918, 662823231689623, 90283451, 0, 0, 0, 0]
def w29mb_2 : List ℤ := [35626311126234461537, 258277856261983233, 695494347432094, 469557895, 0, 0, 0, 0]
def w29mb_3 : List ℤ := [36932056123005351055, 1310738882281730681, 377379138683385, 73448616, 0, 0, 0, 0]
def w29mb_4 : List ℤ := [19764850320198970934, 200689815724306433, 709887341991771, 51007452, 0, 0, 0, 0]
def w29mb_5 : List ℤ := [36775226804867378950, 134398216854477706, 98534876764721, 902191948, 0, 0, 0, 0]
def w29mb_6 : List ℤ := [5056120439114334153, 2332546552333325978, 459774252207694, 1064674747, 0, 0, 0, 0]
def w29mb_7 : List ℤ := [23271986427294442784, 2689008367793889553, 268546118192500, 118903990, 0, 0, 0, 0]
def w29mb_8 : List ℤ := [13388624974737296333, 294642957794452856, 737452532361529, 950341573, 0, 0, 0, 0]
def w29mb_9 : List ℤ := [36383533010898062320, 2289002705303087329, 140622237855386, 2156707, 0, 0, 0, 0]
def w29mb_10 : List ℤ := [6840504417440111470, 5106103978182661, 363508221331194, 594296689, 0, 0, 0, 0]
def w29mb_11 : List ℤ := [17541331768720636721, 1359405003319894948, 137657602340113, 1880278460, 0, 0, 0, 0]
def w29mb_12 : List ℤ := [6569585622739432497, 4212955465415005948, 237763247621579, 4585269, 0, 0, 0, 0]
def w29mb_13 : List ℤ := [11162522329644237209, 10092447152105881, 457155441791965, 641406690, 0, 0, 0, 0]
def w29mb_14 : List ℤ := [21284834136531904057, 1368255617804731513, 795214832290041, 455238907, 0, 0, 0, 0]
def w29mb_15 : List ℤ := [36536498470817839633, 952604290098700811, 588780408931546, 1043381731, 0, 0, 0, 0]
def w29mb_16 : List ℤ := [26717433964811069953, 2130710655639594107, 189613839560001, 1176040, 0, 0, 0, 0]
def w29mb_17 : List ℤ := [8494527844220739614, 2349060534146572, 258634523364219, 970442913, 0, 0, 0, 0]
def w29mb_18 : List ℤ := [11499740178574594942, 1885824790935857502, 582417452178962, 479707600, 0, 0, 0, 0]
def w29mb_19 : List ℤ := [25576809776984392878, 909525189309136683, 435502096399007, 1365242708, 0, 0, 0, 0]
def w29mb_20 : List ℤ := [18914714468708517159, 2538674319196472966, 487593924598083, 1113551903, 0, 0, 0, 0]
def w29mb_21 : List ℤ := [20880275054620552202, 2027453837906328751, 236398975460437, 20920628, 0, 0, 0, 0]
def w29mb_22 : List ℤ := [10001628648581037512, 37422402869119199, 730156729094700, 673060376, 0, 0, 0, 0]
def w29mb_23 : List ℤ := [30627613938728960991, 1169086168503819526, 764560609392093, 36206074, 0, 0, 0, 0]
def w29mb_24 : List ℤ := [31666276085279547813, 61335288837583931, 628397442359796, 571237839, 0, 0, 0, 0]
def w29mb_25 : List ℤ := [25780331743810359860, 945982751994418347, 794605502517593, 381084724, 0, 0, 0, 0]
def w29mb_26 : List ℤ := [32224186756056938835, 617270319874872309, 874402939392514, 269813049, 0, 0, 0, 0]
def w29mb_27 : List ℤ := [35059783841311321174, 427321862768924605, 854807307198256, 1653815438, 0, 0, 0, 0]
def w29mb_28 : List ℤ := [33903264543783268889, 2571395733230668507, 256480458455301, 1348969881, 0, 0, 0, 0]
def w29mb_29 : List ℤ := [10037842355431002985, 2054227719401065377, 265992368314684, 0, 0, 0, 0, 0]
def w29mb_30 : List ℤ := [10294859169751748654, 1785891454033550, 0, 0, 0, 0, 0, 0]
def w29mb_31 : List ℤ := [3427895831714465348, 0, 0, 0, 0, 0, 0, 0]
def w29mbT : RowTree := .node (.node (.node (.node (.node (.leaf w29mb_0) (.leaf w29mb_16)) (.node (.leaf w29mb_8) (.leaf w29mb_24))) (.node (.node (.leaf w29mb_4) (.leaf w29mb_20)) (.node (.leaf w29mb_12) (.leaf w29mb_28)))) (.node (.node (.node (.leaf w29mb_2) (.leaf w29mb_18)) (.node (.leaf w29mb_10) (.leaf w29mb_26))) (.node (.node (.leaf w29mb_6) (.leaf w29mb_22)) (.node (.leaf w29mb_14) (.leaf w29mb_30))))) (.node (.node (.node (.node (.leaf w29mb_1) (.leaf w29mb_17)) (.node (.leaf w29mb_9) (.leaf w29mb_25))) (.node (.node (.leaf w29mb_5) (.leaf w29mb_21)) (.node (.leaf w29mb_13) (.leaf w29mb_29)))) (.node (.node (.node (.leaf w29mb_3) (.leaf w29mb_19)) (.node (.leaf w29mb_11) (.leaf w29mb_27))) (.node (.node (.leaf w29mb_7) (.leaf w29mb_23)) (.node (.leaf w29mb_15) (.leaf w29mb_31)))))
def w29rb_0 : List ℤ := [3224394870101639169, 210756607699582977, 59224157978625, 72220467, 324, 2, 2, 2]
def w29rb_1 : List ℤ := [3224394870101639169, 211417233262379009, 59968401440769, 74273499, 341, 2, 2, 2]
def w29rb_2 : List ℤ := [3224394870101639169, 212076716363874305, 60718333034497, 76374564, 358, 2, 2, 2]
def w29rb_3 : List ℤ := [3224394861511704577, 212735060225294337, 61473962983425, 78524530, 376, 2, 2, 2]
def w29rb_4 : List ℤ := [3224394870101639169, 213392266994122753, 62235301642241, 80724279, 395, 2, 2, 2]
def w29rb_5 : List ℤ := [3224394870101639169, 214048340965326849, 63002359234561, 82974701, 415, 2, 2, 2]
def w29rb_6 : List ℤ := [3224394861511704577, 214703283749519361, 63775145852929, 85276698, 435, 2, 2, 2]
def w29rb_7 : List ℤ := [3224394870101639169, 215357098567925761, 64553671458817, 87631182, 457, 2, 2, 2]
def w29rb_8 : List ℤ := [3224394870101639169, 216009788104900609, 65337945751553, 90039077, 479, 2, 2, 2]
def w29rb_9 : List ℤ := [3224394861511704577, 216661356118540289, 66127978561537, 92501316, 503, 2, 2, 2]
def w29rb_10 : List ℤ := [3224394861511704577, 217311804756328449, 66923779457025, 95018847, 527, 2, 2, 2]
def w29rb_11 : List ℤ := [3224394861511704577, 217961137239490561, 67725357613057, 97592625, 553, 2, 2, 2]
def w29rb_12 : List ℤ := [3224394861511704577, 218609355715510273, 68532722728961, 100223618, 580, 2, 2, 2]
def w29rb_13 : List ℤ := [3224394870101639169, 219256463405613057, 69345883717633, 102912805, 607, 2, 2, 2]
def w29rb_14 : List ℤ := [3224394870101639169, 219902464604766209, 70164849885185, 105661177, 636, 2, 2, 2]
def w29rb_15 : List ℤ := [3224394861511704577, 220547359849840641, 70989630275585, 108469735, 667, 2, 2, 2]
def w29rb_16 : List ℤ := [3224394870101639169, 221191153435803649, 71820233146369, 111339492, 698, 2, 2, 2]
def w29rb_17 : List ℤ := [3224394861511704577, 221833848047009793, 72656667672577, 114271472, 731, 2, 2, 2]
def w29rb_18 : List ℤ := [3224394861511704577, 222475446904684545, 73498942373889, 117266712, 766, 2, 2, 2]
def w29rb_19 : List ℤ := [3224394870101639169, 223115951619440641, 74347065769985, 120326258, 802, 2, 2, 2]
def w29rb_20 : List ℤ := [3224394870101639169, 223755366486245377, 75201045987329, 123451170, 839, 2, 2, 2]
def w29rb_21 : List ℤ := [3224394870101639169, 224393694189453313, 76060891545601, 126642518, 878, 2, 2, 2]
def w29rb_22 : List ℤ := [3224394861511704577, 225030935802806273, 76926610440193, 129901385, 918, 2, 2, 2]
def w29rb_23 : List ℤ := [3224394861511704577, 225667096695013377, 77798210928641, 133228864, 960, 2, 2, 2]
def w29rb_24 : List ℤ := [3224394870101639169, 226302177939816449, 78675700350977, 136626063, 1004, 2, 2, 2]
def w29rb_25 : List ℤ := [3224394861511704577, 226936183832182785, 79559087095809, 140094097, 1050, 2, 2, 0]
def w29rb_26 : List ℤ := [3224394870101639169, 227569115445854209, 80448378503169, 143634097, 1098, 2, 0, 0]
def w29rb_27 : List ℤ := [3224394861511704577, 228200977075798017, 81343582175233, 147247204, 1147, 0, 0, 0]
def w29rb_28 : List ℤ := [3224394861511704577, 228831771406368769, 82244705583105, 150934572, 0, 0, 0, 0]
def w29rb_29 : List ℤ := [3224394861511704577, 229461500585050113, 83151756066817, 0, 0, 0, 0, 0]
def w29rb_30 : List ℤ := [3224394861511704577, 230090168369938433, 0, 0, 0, 0, 0, 0]
def w29rb_31 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w29rbT : RowTree := .node (.node (.node (.node (.node (.leaf w29rb_0) (.leaf w29rb_16)) (.node (.leaf w29rb_8) (.leaf w29rb_24))) (.node (.node (.leaf w29rb_4) (.leaf w29rb_20)) (.node (.leaf w29rb_12) (.leaf w29rb_28)))) (.node (.node (.node (.leaf w29rb_2) (.leaf w29rb_18)) (.node (.leaf w29rb_10) (.leaf w29rb_26))) (.node (.node (.leaf w29rb_6) (.leaf w29rb_22)) (.node (.leaf w29rb_14) (.leaf w29rb_30))))) (.node (.node (.node (.node (.leaf w29rb_1) (.leaf w29rb_17)) (.node (.leaf w29rb_9) (.leaf w29rb_25))) (.node (.node (.leaf w29rb_5) (.leaf w29rb_21)) (.node (.leaf w29rb_13) (.leaf w29rb_29)))) (.node (.node (.node (.leaf w29rb_3) (.leaf w29rb_19)) (.node (.leaf w29rb_11) (.leaf w29rb_27))) (.node (.node (.leaf w29rb_7) (.leaf w29rb_23)) (.node (.leaf w29rb_15) (.leaf w29rb_31)))))
def w29cc_0 : List ℤ := [156280951425814]
def w29cc_1 : List ℤ := [156590670375650, 10295877588287]
def w29cc_2 : List ℤ := [184411188725439, 2070319572101, 3396321003]
def w29cc_3 : List ℤ := [188175789586342, 1503782546184, 4544977148, 705]
def w29cc_4 : List ℤ := [130084168408801, 7479118709734, 4049544787, 619, 0]
def w29cc_5 : List ℤ := [187719006265574, 1656411739356, 2153346940, 2734, 0, 0]
def w29cc_6 : List ℤ := [34366228045013, 768698298258, 5859557974, 419, 0, 0, 0]
def w29cc_7 : List ℤ := [124209950688929, 72878302301256, 563613774, 421, 0, 0, 0, 0]
def w29cc_8 : List ℤ := [97907211852134, 23236897042905, 14365232041, 5160, 0, 0, 0, 0]
def w29cc_9 : List ℤ := [186559722807721, 3230778588520, 2321446655, 33265, 0, 0, 0, 0]
def w29cc_10 : List ℤ := [54022438195175, 13174182367576, 8087592204, 1028, 0, 0, 0, 0]
def w29cc_11 : List ℤ := [120749746395901, 101290779704, 809349104, 10422, 0, 0, 0, 0]
def w29cc_12 : List ℤ := [51499211348644, 12088218149994, 7225034513, 12, 0, 0, 0, 0]
def w29cc_13 : List ℤ := [3596317716006, 87838465295272, 1224091381, 11812, 0, 0, 0, 0]
def w29cc_14 : List ℤ := [136336070129074, 2892192332553, 4957282537, 16720, 0, 0, 0, 0]
def w29cc_15 : List ℤ := [186694330701492, 10773073637895, 136491530584, 96, 0, 0, 0, 0]
def w29cc_16 : List ℤ := [156193189280550, 5478385946637, 6262868438, 191503, 0, 0, 0, 0]
def w29cc_17 : List ℤ := [68144706255874, 14647339010274, 3386273751, 3585, 0, 0, 0, 0]
def w29cc_18 : List ℤ := [89909318586788, 36733475256, 1303490107, 6001, 0, 0, 0, 0]
def w29cc_19 : List ℤ := [150632768096632, 22521456428470, 4075249862, 8, 0, 0, 0, 0]
def w29cc_20 : List ℤ := [126493797447770, 6482245527729, 6955519035, 15291, 0, 0, 0, 0]
def w29cc_21 : List ℤ := [132994195857748, 21549362307736, 3104349022, 5729, 0, 0, 0, 0]
def w29cc_22 : List ℤ := [78750776222298, 16368178900477, 4138937540, 9732, 0, 0, 0, 0]
def w29cc_23 : List ℤ := [169159557842220, 509845882345, 1908589031, 9452, 0, 0, 0, 0]
def w29cc_24 : List ℤ := [172261534802401, 7420755027071, 9955455082, 169, 0, 0, 0, 0]
def w29cc_25 : List ℤ := [152995453813304, 382106496685, 4853055358, 9177, 0, 0, 0, 0]
def w29cc_26 : List ℤ := [174015380613616, 6639019157743, 3916931398, 230, 0, 0, 0, 0]
def w29cc_27 : List ℤ := [182631495568188, 3808582513689, 5576643874, 3561, 0, 0, 0, 0]
def w29cc_28 : List ℤ := [179218571398591, 2512232657911, 5395402326, 2675, 0, 0, 0, 0]
def w29cc_29 : List ℤ := [79129784771013, 15405783550618, 5025652054, 1665, 0, 0, 0, 0]
def w29cc_30 : List ℤ := [75826272971974, 27874289708191, 1536636347, 9723, 0, 0, 0, 0]
def w29cc_31 : List ℤ := [7420665364160, 47924769017, 7218697916, 16164, 0, 0, 0, 0]
def w29ccT : RowTree := .node (.node (.node (.node (.node (.leaf w29cc_0) (.leaf w29cc_16)) (.node (.leaf w29cc_8) (.leaf w29cc_24))) (.node (.node (.leaf w29cc_4) (.leaf w29cc_20)) (.node (.leaf w29cc_12) (.leaf w29cc_28)))) (.node (.node (.node (.leaf w29cc_2) (.leaf w29cc_18)) (.node (.leaf w29cc_10) (.leaf w29cc_26))) (.node (.node (.leaf w29cc_6) (.leaf w29cc_22)) (.node (.leaf w29cc_14) (.leaf w29cc_30))))) (.node (.node (.node (.node (.leaf w29cc_1) (.leaf w29cc_17)) (.node (.leaf w29cc_9) (.leaf w29cc_25))) (.node (.node (.leaf w29cc_5) (.leaf w29cc_21)) (.node (.leaf w29cc_13) (.leaf w29cc_29)))) (.node (.node (.node (.leaf w29cc_3) (.leaf w29cc_19)) (.node (.leaf w29cc_11) (.leaf w29cc_27))) (.node (.node (.leaf w29cc_7) (.leaf w29cc_23)) (.node (.leaf w29cc_15) (.leaf w29cc_31)))))
def w29far_0 : List ℤ := [48]
def w29far_1 : List ℤ := [46]
def w29far_2 : List ℤ := [44]
def w29far_3 : List ℤ := [42]
def w29far_4 : List ℤ := [40]
def w29far_5 : List ℤ := [38]
def w29far_6 : List ℤ := [36]
def w29far_7 : List ℤ := [34]
def w29far_8 : List ℤ := [34]
def w29far_9 : List ℤ := [34]
def w29far_10 : List ℤ := [34]
def w29far_11 : List ℤ := [34]
def w29far_12 : List ℤ := [34]
def w29far_13 : List ℤ := [34]
def w29far_14 : List ℤ := [34]
def w29far_15 : List ℤ := [34]
def w29far_16 : List ℤ := [34]
def w29far_17 : List ℤ := [34]
def w29far_18 : List ℤ := [34]
def w29far_19 : List ℤ := [34]
def w29far_20 : List ℤ := [34]
def w29far_21 : List ℤ := [34]
def w29far_22 : List ℤ := [34]
def w29far_23 : List ℤ := [34]
def w29far_24 : List ℤ := [34]
def w29far_25 : List ℤ := [36]
def w29far_26 : List ℤ := [38]
def w29far_27 : List ℤ := [40]
def w29far_28 : List ℤ := [42]
def w29far_29 : List ℤ := [44]
def w29far_30 : List ℤ := [46]
def w29far_31 : List ℤ := [48]
def w29farT : RowTree := .node (.node (.node (.node (.node (.leaf w29far_0) (.leaf w29far_16)) (.node (.leaf w29far_8) (.leaf w29far_24))) (.node (.node (.leaf w29far_4) (.leaf w29far_20)) (.node (.leaf w29far_12) (.leaf w29far_28)))) (.node (.node (.node (.leaf w29far_2) (.leaf w29far_18)) (.node (.leaf w29far_10) (.leaf w29far_26))) (.node (.node (.leaf w29far_6) (.leaf w29far_22)) (.node (.leaf w29far_14) (.leaf w29far_30))))) (.node (.node (.node (.node (.leaf w29far_1) (.leaf w29far_17)) (.node (.leaf w29far_9) (.leaf w29far_25))) (.node (.node (.leaf w29far_5) (.leaf w29far_21)) (.node (.leaf w29far_13) (.leaf w29far_29)))) (.node (.node (.node (.leaf w29far_3) (.leaf w29far_19)) (.node (.leaf w29far_11) (.leaf w29far_27))) (.node (.node (.leaf w29far_7) (.leaf w29far_23)) (.node (.leaf w29far_15) (.leaf w29far_31)))))
def w29Sigma : ℤ := 223810300719733003435376
def w29Mu : ℤ := 4954039716861612868397
def w29C (k i : ℕ) : ℤ := w29ccT.get2 i (i - k)
def w29Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 256]
def w29wt (i : ℕ) : ℕ := w29Wt.getD i 1
theorem w29_check : gramBandCheck 32 (64 + 2 * 8) 48 8 8 (scaleBand w29wt w29mbT.get2)
    (scaleBand w29wt w29rbT.get2) (scaleFar w29wt 256 (fun i => w29farT.get2 i 0)) w29Sigma w29C w29Mu = true := by decide +kernel
theorem w29_wt : ∀ i < 32, 0 < w29wt i ∧ w29wt i ≤ 256 := by decide +kernel
theorem w29_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 32, ∀ j < 32, near 8 i j → |W i j - (symm (bandUp 8 w29mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w29rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 32, ∑ j ∈ (range 32).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w29farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w29Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 32, x i ^ 2 ≤ qform 32 W x :=
  gramBand_scaled w29wt 256 (fun i hi => (w29_wt i hi).1) (fun i hi => (w29_wt i hi).2) (by decide)
    (by decide) (by decide) w29_check W hWs hnear hfar x

def w30mb_0 : List ℤ := [30632913601585677306, 3087243157439308291, 193429461816060, 25715615, 0, 0, 0, 0]
def w30mb_1 : List ℤ := [7015075406342810994, 33829241227186944, 818862451096748, 926068855, 0, 0, 0, 0]
def w30mb_2 : List ℤ := [29468747375138307259, 1184157127793473714, 953347120707931, 56599007, 0, 0, 0, 0]
def w30mb_3 : List ℤ := [33904440488790970965, 70468489533727622, 192064200771000, 2035742501, 0, 0, 0, 0]
def w30mb_4 : List ℤ := [6776400474389839155, 2494927410958338545, 954217160043250, 995639783, 0, 0, 0, 0]
def w30mb_5 : List ℤ := [33260806787375628096, 1196138944725668403, 930186339758071, 2145418263, 0, 0, 0, 0]
def w30mb_6 : List ℤ := [32052386353756660083, 2525912192257633567, 190845807461371, 534583358, 0, 0, 0, 0]
def w30mb_7 : List ℤ := [6497998485713755012, 618345522350017839, 933215850542526, 43366635, 0, 0, 0, 0]
def w30mb_8 : List ℤ := [31493036906744935120, 48648653096959266, 299949983639821, 2068808376, 0, 0, 0, 0]
def w30mb_9 : List ℤ := [10043044203545948260, 2284528928259120479, 1082570460427567, 398469775, 27, 0, 0, 0]
def w30mb_10 : List ℤ := [35821223654353927575, 430216871640184383, 971387132442453, 1583910552, 22, 0, 0, 0]
def w30mb_11 : List ℤ := [31825649000986601845, 1681806789433817656, 756071303024187, 58311673, 29, 0, 0, 0]
def w30mb_12 : List ℤ := [24480115196594714968, 60792994844242223, 959841608771478, 1201355931, 34, 0, 0, 0]
def w30mb_13 : List ℤ := [30815749905330599009, 1223855295754580300, 1090026724048666, 2771849335, 4, 0, 0, 0]
def w30mb_14 : List ℤ := [34607393683082587367, 2769020723480510196, 139199172275307, 398431, 6, 0, 0, 0]
def w30mb_15 : List ℤ := [4366854469629064134, 392659718112891, 182286521785870, 2754106470, 27, 0, 0, 0]
def w30mb_16 : List ℤ := [5686511862963782604, 2640488128942955196, 804088633235889, 1447766629, 42, 0, 0, 0]
def w30mb_17 : List ℤ := [24803040779381585508, 1359270044065453535, 1210755461846890, 366621698, 45, 0, 0, 0]
def w30mb_18 : List ℤ := [36946901738476413989, 337598880260560295, 1245217118340578, 3444872645, 5, 0, 0, 0]
def w30mb_19 : List ℤ := [37638104377302689070, 3113602785698324318, 140333550337905, 483339645, 45, 0, 0, 0]
def w30mb_20 : List ℤ := [4189078086793881843, 430210973387697462, 1178920683010845, 129112665, 31, 0, 0, 0]
def w30mb_21 : List ℤ := [34914094505289289344, 111793930724651900, 806705236300063, 1439516555, 44, 0, 0, 0]
def w30mb_22 : List ℤ := [23690806375606889029, 1223967628046559269, 1090068796090574, 1451249672, 0, 0, 0, 0]
def w30mb_23 : List ℤ := [31688754081059622565, 1212927679181436758, 1152195151275581, 0, 0, 0, 0, 0]
def w30mb_24 : List ℤ := [33135485641732749183, 68176370359698186, 0, 0, 0, 0, 0, 0]
def w30mb_25 : List ℤ := [3937693318862433775, 0, 0, 0, 0, 0, 0, 0]
def w30mbT : RowTree := .node (.node (.node (.node (.node (.leaf w30mb_0) (.leaf w30mb_16)) (.node (.leaf w30mb_8) (.leaf w30mb_24))) (.node (.node (.leaf w30mb_4) (.leaf w30mb_20)) (.leaf w30mb_12))) (.node (.node (.node (.leaf w30mb_2) (.leaf w30mb_18)) (.leaf w30mb_10)) (.node (.node (.leaf w30mb_6) (.leaf w30mb_22)) (.leaf w30mb_14)))) (.node (.node (.node (.node (.leaf w30mb_1) (.leaf w30mb_17)) (.node (.leaf w30mb_9) (.leaf w30mb_25))) (.node (.node (.leaf w30mb_5) (.leaf w30mb_21)) (.leaf w30mb_13))) (.node (.node (.node (.leaf w30mb_3) (.leaf w30mb_19)) (.leaf w30mb_11)) (.node (.node (.leaf w30mb_7) (.leaf w30mb_23)) (.leaf w30mb_15))))
def w30rb_0 : List ℤ := [3224394861511704577, 233217675508056065, 88718925496321, 178924867, 1622, 2, 2, 2]
def w30rb_1 : List ℤ := [3224394861511704577, 233840030764761089, 89667661987841, 183249296, 1692, 2, 2, 2]
def w30rb_2 : List ℤ := [3224394870101639169, 234461343955025921, 90622380474369, 187658912, 1765, 2, 2, 2]
def w30rb_3 : List ℤ := [3224394870101639169, 235081617226334209, 91583087116289, 192154993, 1841, 2, 2, 2]
def w30rb_4 : List ℤ := [3224394861511704577, 235700854873653249, 92549788467201, 196738825, 1920, 2, 2, 2]
def w30rb_5 : List ℤ := [3224394861511704577, 236319057970724865, 93522490556417, 201411711, 2002, 2, 2, 2]
def w30rb_6 : List ℤ := [3224394870101639169, 236936230812516353, 94501199151105, 206174962, 2087, 2, 2, 2]
def w30rb_7 : List ℤ := [3224394861511704577, 237552375009640449, 95485920673793, 211029905, 2175, 2, 2, 2]
def w30rb_8 : List ℤ := [3224394861511704577, 238167493246451713, 96476660891649, 215977878, 2266, 2, 2, 2]
def w30rb_9 : List ℤ := [3224394861511704577, 238781590354788353, 97473425571841, 221020233, 4, 2, 2, 2]
def w30rb_10 : List ℤ := [3224394861511704577, 239394666334650369, 98476220219393, 226158333, 4, 2, 2, 2]
def w30rb_11 : List ℤ := [3224394861511704577, 240006724944134145, 99485050208257, 231393555, 5, 2, 2, 2]
def w30rb_12 : List ℤ := [3224394870101639169, 240617769941336065, 100499921567745, 236727288, 5, 2, 2, 2]
def w30rb_13 : List ℤ := [3224394861511704577, 241227802936868865, 101520839278593, 242160934, 5, 2, 2, 2]
def w30rb_14 : List ℤ := [3224394861511704577, 241836827688828929, 102547808583681, 247695909, 5, 2, 2, 2]
def w30rb_15 : List ℤ := [3224394861511704577, 242444845270958081, 103580834988033, 253333642, 5, 2, 2, 2]
def w30rb_16 : List ℤ := [3224394861511704577, 243051860515094529, 104619923210241, 259075571, 5, 2, 2, 2]
def w30rb_17 : List ℤ := [3224394861511704577, 243657874494980097, 105665078493185, 264923152, 5, 2, 2, 2]
def w30rb_18 : List ℤ := [3224394870101639169, 244262890431840257, 106716305817601, 270877852, 6, 2, 2, 2]
def w30rb_19 : List ℤ := [3224394870101639169, 244866911546900481, 107773609377793, 276941150, 6, 2, 2, 0]
def w30rb_20 : List ℤ := [3224394861511704577, 245469939450773505, 108836994678785, 283114540, 6, 2, 0, 0]
def w30rb_21 : List ℤ := [3224394870101639169, 246071977901555713, 109906465914881, 289399527, 6, 0, 0, 0]
def w30rb_22 : List ℤ := [3224394870101639169, 246673029583601665, 110982027542529, 295797631, 0, 0, 0, 0]
def w30rb_23 : List ℤ := [3224394861511704577, 247273096644395009, 112063684018177, 0, 0, 0, 0, 0]
def w30rb_24 : List ℤ := [3224394870101639169, 247872181231419393, 0, 0, 0, 0, 0, 0]
def w30rb_25 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w30rbT : RowTree := .node (.node (.node (.node (.node (.leaf w30rb_0) (.leaf w30rb_16)) (.node (.leaf w30rb_8) (.leaf w30rb_24))) (.node (.node (.leaf w30rb_4) (.leaf w30rb_20)) (.leaf w30rb_12))) (.node (.node (.node (.leaf w30rb_2) (.leaf w30rb_18)) (.leaf w30rb_10)) (.node (.node (.leaf w30rb_6) (.leaf w30rb_22)) (.leaf w30rb_14)))) (.node (.node (.node (.node (.leaf w30rb_1) (.leaf w30rb_17)) (.node (.leaf w30rb_9) (.leaf w30rb_25))) (.node (.node (.leaf w30rb_5) (.leaf w30rb_21)) (.leaf w30rb_13))) (.node (.node (.node (.leaf w30rb_3) (.leaf w30rb_19)) (.leaf w30rb_11)) (.node (.node (.leaf w30rb_7) (.leaf w30rb_23)) (.leaf w30rb_15))))
def w30cc_0 : List ℤ := [285009219011672]
def w30cc_1 : List ℤ := [88865818177276, 32814725759284]
def w30cc_2 : List ℤ := [277470290692241, 1152466639257, 2055987954]
def w30cc_3 : List ℤ := [300429149844846, 12928430347882, 27914706255, 273]
def w30cc_4 : List ℤ := [90767979943265, 710126791865, 10408578336, 31569, 0]
def w30cc_5 : List ℤ := [285541231843490, 83268744331056, 1936694856, 618, 0, 0]
def w30cc_6 : List ℤ := [290933209280154, 12680947449713, 31847210642, 20528, 0, 0, 0]
def w30cc_7 : List ℤ := [81810412715189, 26301147647738, 9868645592, 33230, 0, 0, 0, 0]
def w30cc_8 : List ℤ := [287361657126702, 22896408738494, 1987220047, 22761, 0, 0, 0, 0]
def w30cc_9 : List ℤ := [134596932045288, 510106630615, 34556547884, 5566, 0, 0, 0, 0]
def w30cc_10 : List ℤ := [305878214062742, 51418363497119, 3162109144, 1606, 0, 0, 0, 0]
def w30cc_11 : List ℤ := [289964293831745, 4256749183138, 24365642099, 21810, 0, 0, 0, 0]
def w30cc_12 : List ℤ := [248057261953596, 17570533113381, 9620565103, 8968, 0, 0, 0, 0]
def w30cc_13 : List ℤ := [284657786048109, 741875500095, 7899053770, 15687, 0, 0, 0, 0]
def w30cc_14 : List ℤ := [303881027707141, 13024553258420, 11722074459, 609, 0, 0, 0, 0]
def w30cc_15 : List ℤ := [11700746415365, 27603976411815, 11600345583, 14672, 0, 0, 0, 0]
def w30cc_16 : List ℤ := [69949714583073, 98388464648, 1387680614, 29499, 0, 0, 0, 0]
def w30cc_17 : List ℤ := [222988527822285, 114354924345512, 47195201147, 4, 0, 0, 0, 0]
def w30cc_18 : List ℤ := [315032511187399, 18448449459675, 34823692083, 713057, 0, 0, 0, 0]
def w30cc_19 : List ℤ := [318628560991817, 3245440073198, 16448637062, 62700, 0, 0, 0, 0]
def w30cc_20 : List ℤ := [6083476545561, 35248048023570, 14257653391, 5931, 0, 0, 0, 0]
def w30cc_21 : List ℤ := [167957043050333, 255079078661152, 1334238755, 33126, 0, 0, 0, 0]
def w30cc_22 : List ℤ := [243745259168012, 954784162539, 699022392789, 4595, 0, 0, 0, 0]
def w30cc_23 : List ℤ := [288802972475506, 15212093195250, 14550235950, 76555, 0, 0, 0, 0]
def w30cc_24 : List ℤ := [296405367893247, 12722303123659, 13547980960, 25964, 0, 0, 0, 0]
def w30cc_25 : List ℤ := [17741528537603, 696275663470, 12085961341, 18037, 0, 0, 0, 0]
def w30ccT : RowTree := .node (.node (.node (.node (.node (.leaf w30cc_0) (.leaf w30cc_16)) (.node (.leaf w30cc_8) (.leaf w30cc_24))) (.node (.node (.leaf w30cc_4) (.leaf w30cc_20)) (.leaf w30cc_12))) (.node (.node (.node (.leaf w30cc_2) (.leaf w30cc_18)) (.leaf w30cc_10)) (.node (.node (.leaf w30cc_6) (.leaf w30cc_22)) (.leaf w30cc_14)))) (.node (.node (.node (.node (.leaf w30cc_1) (.leaf w30cc_17)) (.node (.leaf w30cc_9) (.leaf w30cc_25))) (.node (.node (.leaf w30cc_5) (.leaf w30cc_21)) (.leaf w30cc_13))) (.node (.node (.node (.leaf w30cc_3) (.leaf w30cc_19)) (.leaf w30cc_11)) (.node (.node (.leaf w30cc_7) (.leaf w30cc_23)) (.leaf w30cc_15))))
def w30far_0 : List ℤ := [36]
def w30far_1 : List ℤ := [34]
def w30far_2 : List ℤ := [32]
def w30far_3 : List ℤ := [30]
def w30far_4 : List ℤ := [28]
def w30far_5 : List ℤ := [26]
def w30far_6 : List ℤ := [24]
def w30far_7 : List ℤ := [22]
def w30far_8 : List ℤ := [22]
def w30far_9 : List ℤ := [22]
def w30far_10 : List ℤ := [22]
def w30far_11 : List ℤ := [22]
def w30far_12 : List ℤ := [22]
def w30far_13 : List ℤ := [22]
def w30far_14 : List ℤ := [22]
def w30far_15 : List ℤ := [22]
def w30far_16 : List ℤ := [22]
def w30far_17 : List ℤ := [22]
def w30far_18 : List ℤ := [22]
def w30far_19 : List ℤ := [24]
def w30far_20 : List ℤ := [26]
def w30far_21 : List ℤ := [28]
def w30far_22 : List ℤ := [30]
def w30far_23 : List ℤ := [32]
def w30far_24 : List ℤ := [34]
def w30far_25 : List ℤ := [36]
def w30farT : RowTree := .node (.node (.node (.node (.node (.leaf w30far_0) (.leaf w30far_16)) (.node (.leaf w30far_8) (.leaf w30far_24))) (.node (.node (.leaf w30far_4) (.leaf w30far_20)) (.leaf w30far_12))) (.node (.node (.node (.leaf w30far_2) (.leaf w30far_18)) (.leaf w30far_10)) (.node (.node (.leaf w30far_6) (.leaf w30far_22)) (.leaf w30far_14)))) (.node (.node (.node (.node (.leaf w30far_1) (.leaf w30far_17)) (.node (.leaf w30far_9) (.leaf w30far_25))) (.node (.node (.leaf w30far_5) (.leaf w30far_21)) (.leaf w30far_13))) (.node (.node (.node (.leaf w30far_3) (.leaf w30far_19)) (.leaf w30far_11)) (.node (.node (.leaf w30far_7) (.leaf w30far_23)) (.leaf w30far_15))))
def w30Sigma : ℤ := 255012811333266858651617
def w30Mu : ℤ := 16698865326487937570724
def w30C (k i : ℕ) : ℤ := w30ccT.get2 i (i - k)
def w30Wt : List ℕ := [215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 256, 215, 215, 215, 215, 215]
def w30wt (i : ℕ) : ℕ := w30Wt.getD i 1
theorem w30_check : gramBandCheck 26 (64 + 2 * 8) 48 8 8 (scaleBand w30wt w30mbT.get2)
    (scaleBand w30wt w30rbT.get2) (scaleFar w30wt 256 (fun i => w30farT.get2 i 0)) w30Sigma w30C w30Mu = true := by decide +kernel
theorem w30_wt : ∀ i < 26, 0 < w30wt i ∧ w30wt i ≤ 256 := by decide +kernel
theorem w30_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 26, ∀ j < 26, near 8 i j → |W i j - (symm (bandUp 8 w30mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w30rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 26, ∑ j ∈ (range 26).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w30farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w30Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 26, x i ^ 2 ≤ qform 26 W x :=
  gramBand_scaled w30wt 256 (fun i hi => (w30_wt i hi).1) (fun i hi => (w30_wt i hi).2) (by decide)
    (by decide) (by decide) w30_check W hWs hnear hfar x

def w31mb_0 : List ℤ := [26530949723488284944, 0, 0, 0, 0, 0, 0, 0]
def w31mbT : RowTree := .leaf w31mb_0
def w31rb_0 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w31rbT : RowTree := .leaf w31rb_0
def w31cc_0 : List ℤ := [31638724828559]
def w31ccT : RowTree := .leaf w31cc_0
def w31far_0 : List ℤ := [0]
def w31farT : RowTree := .leaf w31far_0
def w31Sigma : ℤ := 26297884174954418217
def w31Mu : ℤ := 23073489304852775000
def w31C (k i : ℕ) : ℤ := w31ccT.get2 i (i - k)
theorem w31_check : gramBandCheck 1 64 48 8 8 w31mbT.get2 w31rbT.get2 (fun i => w31farT.get2 i 0) w31Sigma w31C w31Mu = true := by
  decide +kernel
theorem w31_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 1, ∀ j < 1, near 8 i j → |W i j - (symm (bandUp 8 w31mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w31rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w31farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w31Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 1, x i ^ 2 ≤ qform 1 W x :=
  (gramBand_blocks (by decide) (by decide) w31_check W hWs hnear hfar).2 x

def w32mb_0 : List ℤ := [36786499353060865648, 743634711705638141, 1282667055773944, 1057970691, 71, 0, 0, 0]
def w32mb_1 : List ℤ := [33550512685884752915, 719664467244252643, 1245385932530886, 156150493, 67, 0, 0, 0]
def w32mb_2 : List ℤ := [32271725055345310256, 103890338450505344, 1154337008103926, 1322301050, 70, 0, 0, 0]
def w32mb_3 : List ℤ := [29672905491478429943, 862143948423439260, 1162885755465875, 1331957727, 63, 0, 0, 0]
def w32mb_4 : List ℤ := [29618578793704851893, 852487438565902542, 1014543268569289, 2378876254, 0, 0, 0, 0]
def w32mb_5 : List ℤ := [25609286269792950308, 1497813763279629986, 1436082097938174, 0, 0, 0, 0, 0]
def w32mb_6 : List ℤ := [35880067794970118717, 398100524896677205, 0, 0, 0, 0, 0, 0]
def w32mb_7 : List ℤ := [48629127804494419869, 0, 0, 0, 0, 0, 0, 0]
def w32mbT : RowTree := .node (.node (.node (.leaf w32mb_0) (.leaf w32mb_4)) (.node (.leaf w32mb_2) (.leaf w32mb_6))) (.node (.node (.leaf w32mb_1) (.leaf w32mb_5)) (.node (.leaf w32mb_3) (.leaf w32mb_7)))
def w32rb_0 : List ℤ := [3224394870101639169, 253220207936405505, 123216382656513, 374090300, 9, 2, 2, 2]
def w32rb_1 : List ℤ := [3224394870101639169, 253809621867692033, 124365350895617, 381969150, 9, 2, 2, 0]
def w32rb_2 : List ℤ := [3224394861511704577, 254398082853109761, 125520460382209, 389982079, 9, 2, 0, 0]
def w32rb_3 : List ℤ := [3224394861511704577, 254985594113884161, 126681714262017, 398130795, 9, 0, 0, 0]
def w32rb_4 : List ℤ := [3224394870101639169, 255572157797498881, 127849115942913, 406417018, 0, 0, 0, 0]
def w32rb_5 : List ℤ := [3224394861511704577, 256157776588308481, 129022668832769, 0, 0, 0, 0, 0]
def w32rb_6 : List ℤ := [3224394870101639169, 256742452633796609, 0, 0, 0, 0, 0, 0]
def w32rb_7 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w32rbT : RowTree := .node (.node (.node (.leaf w32rb_0) (.leaf w32rb_4)) (.node (.leaf w32rb_2) (.leaf w32rb_6))) (.node (.node (.leaf w32rb_1) (.leaf w32rb_5)) (.node (.leaf w32rb_3) (.leaf w32rb_7)))
def w32cc_0 : List ℤ := [227338285885992]
def w32cc_1 : List ℤ := [191041237903666, 14049049215352]
def w32cc_2 : List ℤ := [175881977099155, 16177632321089, 24232667343]
def w32cc_3 : List ℤ := [141502143553317, 2534385057188, 27998622858, 19988]
def w32cc_4 : List ℤ := [138224956822127, 26167862405215, 28188446158, 3511, 0]
def w32cc_5 : List ℤ := [43182992582918, 26482063111620, 35296682308, 32290, 0, 0]
def w32cc_6 : List ℤ := [156484302587303, 148952768638659, 31524184931, 40428, 0, 0, 0]
def w32cc_7 : List ℤ := [320023106484073, 10790561410914, 142832242941, 73917, 0, 0, 0, 0]
def w32ccT : RowTree := .node (.node (.node (.leaf w32cc_0) (.leaf w32cc_4)) (.node (.leaf w32cc_2) (.leaf w32cc_6))) (.node (.node (.leaf w32cc_1) (.leaf w32cc_5)) (.node (.leaf w32cc_3) (.leaf w32cc_7)))
def w32far_0 : List ℤ := [0]
def w32far_1 : List ℤ := [0]
def w32far_2 : List ℤ := [0]
def w32far_3 : List ℤ := [0]
def w32far_4 : List ℤ := [0]
def w32far_5 : List ℤ := [0]
def w32far_6 : List ℤ := [0]
def w32far_7 : List ℤ := [0]
def w32farT : RowTree := .node (.node (.node (.leaf w32far_0) (.leaf w32far_4)) (.node (.leaf w32far_2) (.leaf w32far_6))) (.node (.node (.leaf w32far_1) (.leaf w32far_5)) (.node (.leaf w32far_3) (.leaf w32far_7)))
def w32Sigma : ℤ := 25012868578203167601
def w32Mu : ℤ := 21275445629365237892
def w32C (k i : ℕ) : ℤ := w32ccT.get2 i (i - k)
theorem w32_check : gramBandCheck 8 64 48 8 8 w32mbT.get2 w32rbT.get2 (fun i => w32farT.get2 i 0) w32Sigma w32C w32Mu = true := by
  decide +kernel
theorem w32_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w32mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w32rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w32farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w32Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w32_check W hWs hnear hfar).2 x

def w33mb_0 : List ℤ := [35515769265238991966, 693060873089605027, 1557518075488761, 1578156773, 107, 0, 0, 0]
def w33mb_1 : List ℤ := [36872836640602570469, 878032608179969644, 1382095400404799, 617966414, 126, 0, 0, 0]
def w33mb_2 : List ℤ := [32415273275333272159, 338068357721560763, 1588411292031350, 3098950109, 76, 0, 0, 0]
def w33mb_3 : List ℤ := [36942593019422681650, 1664136594604013432, 935627245472818, 841756612, 130, 0, 0, 0]
def w33mb_4 : List ℤ := [21548141241066654563, 445045010257196713, 1556478833688987, 251772102, 31, 0, 0, 0]
def w33mb_5 : List ℤ := [35559715523417439022, 129711331200344287, 370593259761289, 5221774783, 100, 0, 0, 0]
def w33mb_6 : List ℤ := [8409170596424647922, 2653809189728430975, 1141659582197523, 2674463982, 151, 0, 0, 0]
def w33mb_7 : List ℤ := [25656611081961952361, 1334406660679082210, 1672680348852895, 7020850638, 18, 0, 0, 0]
def w33mb_8 : List ℤ := [37251893862700611836, 3448712039283998143, 200729024755508, 1302026077, 144, 0, 0, 0]
def w33mb_9 : List ℤ := [4421297066010201802, 630890252727352297, 1515344143060273, 1481769635, 0, 0, 0, 0]
def w33mb_10 : List ℤ := [33141277475877647667, 705038285893579331, 1532687250621393, 0, 0, 0, 0, 0]
def w33mb_11 : List ℤ := [33233856261294815841, 81726226307016742, 0, 0, 0, 0, 0, 0]
def w33mb_12 : List ℤ := [3547102247693488955, 0, 0, 0, 0, 0, 0, 0]
def w33mbT : RowTree := .node (.node (.node (.node (.leaf w33mb_0) (.leaf w33mb_8)) (.node (.leaf w33mb_4) (.leaf w33mb_12))) (.node (.node (.leaf w33mb_2) (.leaf w33mb_10)) (.leaf w33mb_6))) (.node (.node (.node (.leaf w33mb_1) (.leaf w33mb_9)) (.leaf w33mb_5)) (.node (.node (.leaf w33mb_3) (.leaf w33mb_11)) (.leaf w33mb_7)))
def w33rb_0 : List ℤ := [3224394870101639169, 259651789928792065, 136193320943617, 468418152, 12, 2, 2, 2]
def w33rb_1 : List ℤ := [3224394861511704577, 260230866947538945, 137410011463681, 477868005, 13, 2, 2, 2]
def w33rb_2 : List ℤ := [3224394870101639169, 260809018937704449, 138632875737089, 487471465, 13, 2, 2, 2]
def w33rb_3 : List ℤ := [3224394870101639169, 261386249657384961, 139861915336705, 497230388, 13, 2, 2, 2]
def w33rb_4 : List ℤ := [3224394870101639169, 261962560180322305, 141097133408257, 507146648, 14, 2, 2, 2]
def w33rb_5 : List ℤ := [3224394870101639169, 262537954264612865, 142338531524609, 517222129, 14, 2, 2, 2]
def w33rb_6 : List ℤ := [3224394861511704577, 263112433520869377, 143586112307201, 527458732, 15, 2, 2, 0]
def w33rb_7 : List ℤ := [3224394861511704577, 263686002244059137, 144839877591041, 537858370, 15, 2, 0, 0]
def w33rb_8 : List ℤ := [3224394870101639169, 264258660434182145, 146099829735425, 548422968, 16, 0, 0, 0]
def w33rb_9 : List ℤ := [3224394861511704577, 264830411849334785, 147365970575361, 559154470, 0, 0, 0, 0]
def w33rb_10 : List ℤ := [3224394861511704577, 265401259173871617, 148638301945857, 0, 0, 0, 0, 0]
def w33rb_11 : List ℤ := [3224394870101639169, 265971204555276289, 0, 0, 0, 0, 0, 0]
def w33rb_12 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w33rbT : RowTree := .node (.node (.node (.node (.leaf w33rb_0) (.leaf w33rb_8)) (.node (.leaf w33rb_4) (.leaf w33rb_12))) (.node (.node (.leaf w33rb_2) (.leaf w33rb_10)) (.leaf w33rb_6))) (.node (.node (.node (.leaf w33rb_1) (.leaf w33rb_9)) (.leaf w33rb_5)) (.node (.node (.leaf w33rb_3) (.leaf w33rb_11)) (.leaf w33rb_7)))
def w33cc_0 : List ℤ := [261154112682144]
def w33cc_1 : List ℤ := [265563434391851, 5697857612443]
def w33cc_2 : List ℤ := [246845571445486, 7098435496464, 12804814941]
def w33cc_3 : List ℤ := [265880164412990, 2940145365979, 11173952341, 12974]
def w33cc_4 : List ℤ := [193560256089771, 13438016658792, 13815757494, 4996, 0]
def w33cc_5 : List ℤ := [260197058870446, 4936040111670, 7555339506, 26954, 0, 0]
def w33cc_6 : List ℤ := [97110034497956, 1069989946634, 17264901288, 6797, 0, 0, 0]
def w33cc_7 : List ℤ := [207405717294828, 58673556827033, 3057962856, 2793, 0, 0, 0, 0]
def w33cc_8 : List ℤ := [266762057552287, 13806385714067, 25241176283, 43088, 0, 0, 0, 0]
def w33cc_9 : List ℤ := [9573330198831, 27755939560242, 17315254996, 59130, 0, 0, 0, 0]
def w33cc_10 : List ℤ := [206164191365496, 141486004329122, 1615556628, 72679, 0, 0, 0, 0]
def w33cc_11 : List ℤ := [249862871336433, 7109144149775, 339848437558, 10479, 0, 0, 0, 0]
def w33cc_12 : List ℤ := [2401918367567, 992606807276, 22575250360, 470020, 0, 0, 0, 0]
def w33ccT : RowTree := .node (.node (.node (.node (.leaf w33cc_0) (.leaf w33cc_8)) (.node (.leaf w33cc_4) (.leaf w33cc_12))) (.node (.node (.leaf w33cc_2) (.leaf w33cc_10)) (.leaf w33cc_6))) (.node (.node (.node (.leaf w33cc_1) (.leaf w33cc_9)) (.leaf w33cc_5)) (.node (.node (.leaf w33cc_3) (.leaf w33cc_11)) (.leaf w33cc_7)))
def w33far_0 : List ℤ := [10]
def w33far_1 : List ℤ := [8]
def w33far_2 : List ℤ := [6]
def w33far_3 : List ℤ := [4]
def w33far_4 : List ℤ := [2]
def w33far_5 : List ℤ := [0]
def w33far_6 : List ℤ := [0]
def w33far_7 : List ℤ := [0]
def w33far_8 : List ℤ := [2]
def w33far_9 : List ℤ := [4]
def w33far_10 : List ℤ := [6]
def w33far_11 : List ℤ := [8]
def w33far_12 : List ℤ := [10]
def w33farT : RowTree := .node (.node (.node (.node (.leaf w33far_0) (.leaf w33far_8)) (.node (.leaf w33far_4) (.leaf w33far_12))) (.node (.node (.leaf w33far_2) (.leaf w33far_10)) (.leaf w33far_6))) (.node (.node (.node (.leaf w33far_1) (.leaf w33far_9)) (.leaf w33far_5)) (.node (.node (.leaf w33far_3) (.leaf w33far_11)) (.leaf w33far_7)))
def w33Sigma : ℤ := 232359819940969727571783
def w33Mu : ℤ := 8714949232389818626079
def w33C (k i : ℕ) : ℤ := w33ccT.get2 i (i - k)
def w33Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 256]
def w33wt (i : ℕ) : ℕ := w33Wt.getD i 1
theorem w33_check : gramBandCheck 13 (64 + 2 * 8) 48 8 8 (scaleBand w33wt w33mbT.get2)
    (scaleBand w33wt w33rbT.get2) (scaleFar w33wt 256 (fun i => w33farT.get2 i 0)) w33Sigma w33C w33Mu = true := by decide +kernel
theorem w33_wt : ∀ i < 13, 0 < w33wt i ∧ w33wt i ≤ 256 := by decide +kernel
theorem w33_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 13, ∀ j < 13, near 8 i j → |W i j - (symm (bandUp 8 w33mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w33rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 13, ∑ j ∈ (range 13).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w33farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w33Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 13, x i ^ 2 ≤ qform 13 W x :=
  gramBand_scaled w33wt 256 (fun i hi => (w33_wt i hi).1) (fun i hi => (w33_wt i hi).2) (by decide)
    (by decide) (by decide) w33_check W hWs hnear hfar x

def w34mb_0 : List ℤ := [40945690902885898795, 0, 0, 0, 0, 0, 0, 0]
def w34mbT : RowTree := .leaf w34mb_0
def w34rb_0 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w34rbT : RowTree := .leaf w34rb_0
def w34cc_0 : List ℤ := [40250681090330]
def w34ccT : RowTree := .leaf w34cc_0
def w34far_0 : List ℤ := [0]
def w34farT : RowTree := .leaf w34far_0
def w34Sigma : ℤ := 40568477942558057677
def w34Mu : ℤ := 37344083072456412454
def w34C (k i : ℕ) : ℤ := w34ccT.get2 i (i - k)
theorem w34_check : gramBandCheck 1 64 48 8 8 w34mbT.get2 w34rbT.get2 (fun i => w34farT.get2 i 0) w34Sigma w34C w34Mu = true := by
  decide +kernel
theorem w34_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 1, ∀ j < 1, near 8 i j → |W i j - (symm (bandUp 8 w34mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w34rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w34farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w34Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 1, x i ^ 2 ≤ qform 1 W x :=
  (gramBand_blocks (by decide) (by decide) w34_check W hWs hnear hfar).2 x

def w35mb_0 : List ℤ := [39807934001388961644, 481091349210626880, 1695509818568633, 4578828483, 171, 0, 0, 0]
def w35mb_1 : List ℤ := [33822358195782049014, 1806670275385803401, 1325058852484565, 5472398156, 102, 0, 0, 0]
def w35mb_2 : List ℤ := [26185426397123885570, 2126043805212025083, 773025701336027, 454631002, 252, 0, 0, 0]
def w35mb_3 : List ℤ := [15143716940340962297, 174192642492857310, 1860989109855010, 1318917106, 242, 0, 0, 0]
def w35mb_4 : List ℤ := [36210548838306503211, 494073834275860122, 1747125817871784, 3149983746, 259, 0, 0, 0]
def w35mb_5 : List ℤ := [33725672464461745401, 1163141878994617832, 1817819176706631, 327753107, 57, 0, 0, 0]
def w35mb_6 : List ℤ := [34781354129482600389, 118551115754122380, 396356794733603, 9260581002, 293, 0, 0, 0]
def w35mb_7 : List ℤ := [7537105254635511488, 3310304579981930665, 1958758829553107, 1541405605, 298, 0, 0, 0]
def w35mb_8 : List ℤ := [36877238513672500431, 543054610539585755, 1946465252340443, 3185454096, 274, 0, 0, 0]
def w35mb_9 : List ℤ := [36356735239104586819, 1104647462327348028, 1742369326613806, 9372144959, 36, 0, 0, 0]
def w35mb_10 : List ℤ := [32277081241918376532, 3193537586364870971, 224903387860592, 3879644, 65, 0, 0, 0]
def w35mb_11 : List ℤ := [4126929208180113213, 1307468564224926, 399702620723886, 8867983413, 169, 0, 0, 0]
def w35mb_12 : List ℤ := [7301779156743518361, 2924475013957925120, 1009393477134184, 6707191222, 355, 0, 0, 0]
def w35mb_13 : List ℤ := [18280561228822141114, 2176060051170300531, 2055874264325994, 7162376202, 179, 0, 0, 0]
def w35mb_14 : List ℤ := [36911492925611721877, 2292138679977121157, 1008989110206725, 385344102, 352, 0, 0, 0]
def w35mb_15 : List ℤ := [17951792920056766135, 121743887445313503, 1945147257827665, 3994842546, 361, 0, 0, 0]
def w35mb_16 : List ℤ := [34385230825003635868, 1237902229759673688, 1946223528136618, 7413524279, 168, 0, 0, 0]
def w35mb_17 : List ℤ := [34112898425115456745, 2264380556412279994, 886448641672665, 55397431, 205, 0, 0, 0]
def w35mb_18 : List ℤ := [15404071966993353449, 16657747447240623, 1059859266126486, 7497596464, 430, 0, 0, 0]
def w35mb_19 : List ℤ := [18315211479046211518, 2214837284551334743, 2163354143594769, 889339602, 78, 0, 0, 0]
def w35mb_20 : List ℤ := [37055524347876844379, 257941356496030705, 387331119541746, 11599333800, 481, 0, 0, 0]
def w35mb_21 : List ℤ := [6594497785578877898, 3324951352407149452, 2311148518550568, 10503451374, 141, 0, 0, 0]
def w35mb_22 : List ℤ := [38982251697488530682, 2967387986831317834, 661992171586690, 9552768680, 141, 0, 0, 0]
def w35mb_23 : List ℤ := [11068215981713705325, 2659124636401125568, 647054217161147, 155133381, 372, 0, 0, 0]
def w35mb_24 : List ℤ := [10733911936240799376, 42670680658780023, 1672539253084611, 4385797113, 340, 0, 0, 0]
def w35mb_25 : List ℤ := [27590717401053150926, 1180199008835288991, 1496104878877282, 5512957302, 419, 0, 0, 0]
def w35mb_26 : List ℤ := [24496460392166973048, 1461692810436418002, 1797892736330934, 7149139693, 473, 0, 0, 0]
def w35mb_27 : List ℤ := [29210472188907265935, 1870446354388216513, 1977892626358477, 582703252, 484, 0, 0, 0]
def w35mb_28 : List ℤ := [31860204333076608321, 150200180217703301, 1986566333078226, 7984631286, 432, 0, 0, 0]
def w35mb_29 : List ℤ := [31790355079246024629, 2028108980709788689, 1726032167606623, 1232245349, 629, 0, 0, 0]
def w35mb_30 : List ℤ := [27384165222688029228, 309091038429329547, 2464872582943521, 14347456267, 0, 0, 0, 0]
def w35mb_31 : List ℤ := [38846334929034832955, 3536273637073046593, 335088305390300, 0, 0, 0, 0, 0]
def w35mb_32 : List ℤ := [5232421254721070555, 1273609967251471, 0, 0, 0, 0, 0, 0]
def w35mb_33 : List ℤ := [5927857540537723055, 0, 0, 0, 0, 0, 0, 0]
def w35mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w35mb_0) (.leaf w35mb_32)) (.leaf w35mb_16)) (.node (.leaf w35mb_8) (.leaf w35mb_24))) (.node (.node (.leaf w35mb_4) (.leaf w35mb_20)) (.node (.leaf w35mb_12) (.leaf w35mb_28)))) (.node (.node (.node (.leaf w35mb_2) (.leaf w35mb_18)) (.node (.leaf w35mb_10) (.leaf w35mb_26))) (.node (.node (.leaf w35mb_6) (.leaf w35mb_22)) (.node (.leaf w35mb_14) (.leaf w35mb_30))))) (.node (.node (.node (.node (.node (.leaf w35mb_1) (.leaf w35mb_33)) (.leaf w35mb_17)) (.node (.leaf w35mb_9) (.leaf w35mb_25))) (.node (.node (.leaf w35mb_5) (.leaf w35mb_21)) (.node (.leaf w35mb_13) (.leaf w35mb_29)))) (.node (.node (.node (.leaf w35mb_3) (.leaf w35mb_19)) (.node (.leaf w35mb_11) (.leaf w35mb_27))) (.node (.node (.leaf w35mb_7) (.leaf w35mb_23)) (.node (.leaf w35mb_15) (.leaf w35mb_31)))))
def w35rb_0 : List ℤ := [3224394870101639169, 271060530347638785, 161702476251137, 688785827, 23, 2, 2, 2]
def w35rb_1 : List ℤ := [3224394861511704577, 271621591589191681, 163043011723265, 701676694, 23, 2, 2, 2]
def w35rb_2 : List ℤ := [3224394870101639169, 272181776657416193, 164389755289601, 714760979, 24, 2, 2, 2]
def w35rb_3 : List ℤ := [3224394870101639169, 272741088236666881, 165742708260865, 728040823, 25, 2, 2, 2]
def w35rb_4 : List ℤ := [3224394870101639169, 273299530621911041, 167101871685633, 741518378, 26, 2, 2, 2]
def w35rb_5 : List ℤ := [3224394870101639169, 273857104350019585, 168467246088193, 755195809, 26, 2, 2, 2]
def w35rb_6 : List ℤ := [3224394870101639169, 274413812642217985, 169838832779265, 769075301, 27, 2, 2, 2]
def w35rb_7 : List ℤ := [3224394861511704577, 274969657109118977, 171216632020993, 783159045, 28, 2, 2, 2]
def w35rb_8 : List ℤ := [3224394870101639169, 275524640435077121, 172600645124097, 797449257, 29, 2, 2, 2]
def w35rb_9 : List ℤ := [3224394870101639169, 276078765841317889, 173990871826433, 811948155, 30, 2, 2, 2]
def w35rb_10 : List ℤ := [3224394870101639169, 276632034401583105, 175387313438721, 826657979, 31, 2, 2, 2]
def w35rb_11 : List ℤ := [3224394861511704577, 277184448800227329, 176789970485249, 841580985, 32, 2, 2, 2]
def w35rb_12 : List ℤ := [3224394861511704577, 277736011721605121, 178198843228161, 856719439, 33, 2, 2, 2]
def w35rb_13 : List ℤ := [3224394870101639169, 278286725313200129, 179613931929601, 872075617, 34, 2, 2, 2]
def w35rb_14 : List ℤ := [3224394870101639169, 278836591722496001, 181035237113857, 887651819, 35, 2, 2, 2]
def w35rb_15 : List ℤ := [3224394870101639169, 279385612560105473, 182462759043073, 903450357, 36, 2, 2, 2]
def w35rb_16 : List ℤ := [3224394870101639169, 279933791584124929, 183896497717249, 919473551, 37, 2, 2, 2]
def w35rb_17 : List ℤ := [3224394870101639169, 280481130942038017, 185336453922817, 935723741, 38, 2, 2, 2]
def w35rb_18 : List ℤ := [3224394861511704577, 281027631170715649, 186782627135489, 952203283, 39, 2, 2, 2]
def w35rb_19 : List ℤ := [3224394870101639169, 281573296565125121, 188235017617409, 968914537, 40, 2, 2, 2]
def w35rb_20 : List ℤ := [3224394870101639169, 282118127662137345, 189693625106433, 985859893, 41, 2, 2, 2]
def w35rb_21 : List ℤ := [3224394861511704577, 282662128219848705, 191158450388993, 1003041741, 43, 2, 2, 2]
def w35rb_22 : List ℤ := [3224394861511704577, 283205299312001025, 192629492154369, 1020462495, 44, 2, 2, 2]
def w35rb_23 : List ℤ := [3224394861511704577, 283747644159819777, 194106751188993, 1038124577, 45, 2, 2, 2]
def w35rb_24 : List ℤ := [3224394861511704577, 284289163837046785, 195590226968577, 1056030429, 46, 2, 2, 2]
def w35rb_25 : List ℤ := [3224394870101639169, 284829862101778433, 197079919493121, 1074182509, 48, 2, 2, 2]
def w35rb_26 : List ℤ := [3224394870101639169, 285369740027756545, 198575827451905, 1092583273, 49, 2, 2, 2]
def w35rb_27 : List ℤ := [3224394870101639169, 285908799762464769, 200077950844929, 1111235209, 51, 2, 2, 0]
def w35rb_28 : List ℤ := [3224394861511704577, 286447043990257665, 201586290196481, 1130140817, 52, 2, 0, 0]
def w35rb_29 : List ℤ := [3224394861511704577, 286984475395489793, 203100843933697, 1149302601, 54, 0, 0, 0]
def w35rb_30 : List ℤ := [3224394861511704577, 287521094515032065, 204621611008001, 1168723095, 0, 0, 0, 0]
def w35rb_31 : List ℤ := [3224394870101639169, 288056905106980865, 206148592467969, 0, 0, 0, 0, 0]
def w35rb_32 : List ℤ := [3224394861511704577, 288591909318819841, 0, 0, 0, 0, 0, 0]
def w35rb_33 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w35rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w35rb_0) (.leaf w35rb_32)) (.leaf w35rb_16)) (.node (.leaf w35rb_8) (.leaf w35rb_24))) (.node (.node (.leaf w35rb_4) (.leaf w35rb_20)) (.node (.leaf w35rb_12) (.leaf w35rb_28)))) (.node (.node (.node (.leaf w35rb_2) (.leaf w35rb_18)) (.node (.leaf w35rb_10) (.leaf w35rb_26))) (.node (.node (.leaf w35rb_6) (.leaf w35rb_22)) (.node (.leaf w35rb_14) (.leaf w35rb_30))))) (.node (.node (.node (.node (.node (.leaf w35rb_1) (.leaf w35rb_33)) (.leaf w35rb_17)) (.node (.leaf w35rb_9) (.leaf w35rb_25))) (.node (.node (.leaf w35rb_5) (.leaf w35rb_21)) (.node (.leaf w35rb_13) (.leaf w35rb_29)))) (.node (.node (.node (.leaf w35rb_3) (.leaf w35rb_19)) (.node (.leaf w35rb_11) (.leaf w35rb_27))) (.node (.node (.leaf w35rb_7) (.leaf w35rb_23)) (.node (.leaf w35rb_15) (.leaf w35rb_31)))))
def w35cc_0 : List ℤ := [194745613582528]
def w35cc_1 : List ℤ := [176635789511000, 2652526510401]
def w35cc_2 : List ℤ := [151278399877324, 10982330622942, 9348296846]
def w35cc_3 : List ℤ := [104503201031882, 15089620820754, 8054828787, 25246]
def w35cc_4 : List ℤ := [183751328313655, 1788989529172, 5486769175, 33266, 0]
def w35cc_5 : List ℤ := [176323848738949, 2886909919673, 19121153925, 3227, 0, 0]
def w35cc_6 : List ℤ := [179389511430672, 7082902389484, 10209243413, 13552, 0, 0, 0]
def w35cc_7 : List ℤ := [54550658914890, 709154531903, 11069792540, 18407, 0, 0, 0, 0]
def w35cc_8 : List ℤ := [173877104335879, 65157980966794, 2372406559, 1996, 0, 0, 0, 0]
def w35cc_9 : List ℤ := [184139599718524, 3339072637627, 38555010718, 55430, 0, 0, 0, 0]
def w35cc_10 : List ℤ := [170875753463714, 6441124273674, 12019979177, 30340, 0, 0, 0, 0]
def w35cc_11 : List ℤ := [3368572389955, 40134066557623, 20319961117, 39342, 0, 0, 0, 0]
def w35cc_12 : List ℤ := [49186849927436, 816680813600, 1413236325, 54650, 0, 0, 0, 0]
def w35cc_13 : List ℤ := [102124716647092, 63836636006646, 254812645157, 24, 0, 0, 0, 0]
def w35cc_14 : List ℤ := [184351914816251, 22865376129589, 22034819832, 5653389, 0, 0, 0, 0]
def w35cc_15 : List ℤ := [118200200758567, 13347683015917, 21615421890, 146417, 0, 0, 0, 0]
def w35cc_16 : List ℤ := [178303996952397, 1105269380149, 5876760688, 75305, 0, 0, 0, 0]
def w35cc_17 : List ℤ := [177325612844176, 7454504053935, 17669901753, 2244, 0, 0, 0, 0]
def w35cc_18 : List ℤ := [105935500257930, 13710781552116, 11720104970, 36290, 0, 0, 0, 0]
def w35cc_19 : List ℤ := [120560872642256, 168145010950, 5367620804, 44644, 0, 0, 0, 0]
def w35cc_20 : List ℤ := [185113284405737, 19725816239995, 10742529315, 335, 0, 0, 0, 0]
def w35cc_21 : List ℤ := [44106153264073, 1494124854748, 19267310865, 75994, 0, 0, 0, 0]
def w35cc_22 : List ℤ := [173696696365775, 80944170116667, 2246697031, 7921, 0, 0, 0, 0]
def w35cc_23 : List ℤ := [80083319385324, 18317299264082, 56263730606, 67281, 0, 0, 0, 0]
def w35cc_24 : List ℤ := [71537887360205, 35652098372280, 4092121492, 255701, 0, 0, 0, 0]
def w35cc_25 : List ℤ := [156483317145128, 636138332308, 8675565636, 59052, 0, 0, 0, 0]
def w35cc_26 : List ℤ := [145252391645067, 8098071347396, 25103834352, 2080, 0, 0, 0, 0]
def w35cc_27 : List ℤ := [161578360436045, 10804624648496, 10265824939, 65828, 0, 0, 0, 0]
def w35cc_28 : List ℤ := [170040578697674, 12428847998659, 13290468390, 37828, 0, 0, 0, 0]
def w35cc_29 : List ℤ := [170268078682898, 947496503734, 13143749321, 52848, 0, 0, 0, 0]
def w35cc_30 : List ℤ := [155229754680561, 12789558484922, 12544413376, 3872, 0, 0, 0, 0]
def w35cc_31 : List ℤ := [191210717582149, 2137120978295, 10884676062, 50420, 0, 0, 0, 0]
def w35cc_32 : List ℤ := [8842038451527, 19857717787768, 17049802657, 7771, 0, 0, 0, 0]
def w35cc_33 : List ℤ := [39096091734877, 150436163376, 1881683834, 99243, 0, 0, 0, 0]
def w35ccT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w35cc_0) (.leaf w35cc_32)) (.leaf w35cc_16)) (.node (.leaf w35cc_8) (.leaf w35cc_24))) (.node (.node (.leaf w35cc_4) (.leaf w35cc_20)) (.node (.leaf w35cc_12) (.leaf w35cc_28)))) (.node (.node (.node (.leaf w35cc_2) (.leaf w35cc_18)) (.node (.leaf w35cc_10) (.leaf w35cc_26))) (.node (.node (.leaf w35cc_6) (.leaf w35cc_22)) (.node (.leaf w35cc_14) (.leaf w35cc_30))))) (.node (.node (.node (.node (.node (.leaf w35cc_1) (.leaf w35cc_33)) (.leaf w35cc_17)) (.node (.leaf w35cc_9) (.leaf w35cc_25))) (.node (.node (.leaf w35cc_5) (.leaf w35cc_21)) (.node (.leaf w35cc_13) (.leaf w35cc_29)))) (.node (.node (.node (.leaf w35cc_3) (.leaf w35cc_19)) (.node (.leaf w35cc_11) (.leaf w35cc_27))) (.node (.node (.leaf w35cc_7) (.leaf w35cc_23)) (.node (.leaf w35cc_15) (.leaf w35cc_31)))))
def w35far_0 : List ℤ := [52]
def w35far_1 : List ℤ := [50]
def w35far_2 : List ℤ := [48]
def w35far_3 : List ℤ := [46]
def w35far_4 : List ℤ := [44]
def w35far_5 : List ℤ := [42]
def w35far_6 : List ℤ := [40]
def w35far_7 : List ℤ := [38]
def w35far_8 : List ℤ := [38]
def w35far_9 : List ℤ := [38]
def w35far_10 : List ℤ := [38]
def w35far_11 : List ℤ := [38]
def w35far_12 : List ℤ := [38]
def w35far_13 : List ℤ := [38]
def w35far_14 : List ℤ := [38]
def w35far_15 : List ℤ := [38]
def w35far_16 : List ℤ := [38]
def w35far_17 : List ℤ := [38]
def w35far_18 : List ℤ := [38]
def w35far_19 : List ℤ := [38]
def w35far_20 : List ℤ := [38]
def w35far_21 : List ℤ := [38]
def w35far_22 : List ℤ := [38]
def w35far_23 : List ℤ := [38]
def w35far_24 : List ℤ := [38]
def w35far_25 : List ℤ := [38]
def w35far_26 : List ℤ := [38]
def w35far_27 : List ℤ := [40]
def w35far_28 : List ℤ := [42]
def w35far_29 : List ℤ := [44]
def w35far_30 : List ℤ := [46]
def w35far_31 : List ℤ := [48]
def w35far_32 : List ℤ := [50]
def w35far_33 : List ℤ := [52]
def w35farT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w35far_0) (.leaf w35far_32)) (.leaf w35far_16)) (.node (.leaf w35far_8) (.leaf w35far_24))) (.node (.node (.leaf w35far_4) (.leaf w35far_20)) (.node (.leaf w35far_12) (.leaf w35far_28)))) (.node (.node (.node (.leaf w35far_2) (.leaf w35far_18)) (.node (.leaf w35far_10) (.leaf w35far_26))) (.node (.node (.leaf w35far_6) (.leaf w35far_22)) (.node (.leaf w35far_14) (.leaf w35far_30))))) (.node (.node (.node (.node (.node (.leaf w35far_1) (.leaf w35far_33)) (.leaf w35far_17)) (.node (.leaf w35far_9) (.leaf w35far_25))) (.node (.node (.leaf w35far_5) (.leaf w35far_21)) (.node (.leaf w35far_13) (.leaf w35far_29)))) (.node (.node (.node (.leaf w35far_3) (.leaf w35far_19)) (.node (.leaf w35far_11) (.leaf w35far_27))) (.node (.node (.leaf w35far_7) (.leaf w35far_23)) (.node (.leaf w35far_15) (.leaf w35far_31)))))
def w35Sigma : ℤ := 245711288310880451349708
def w35Mu : ℤ := 16238393704937366015031
def w35C (k i : ℕ) : ℤ := w35ccT.get2 i (i - k)
def w35Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 256, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]
def w35wt (i : ℕ) : ℕ := w35Wt.getD i 1
theorem w35_check : gramBandCheck 34 (64 + 2 * 8) 48 8 8 (scaleBand w35wt w35mbT.get2)
    (scaleBand w35wt w35rbT.get2) (scaleFar w35wt 256 (fun i => w35farT.get2 i 0)) w35Sigma w35C w35Mu = true := by decide +kernel
theorem w35_wt : ∀ i < 34, 0 < w35wt i ∧ w35wt i ≤ 256 := by decide +kernel
theorem w35_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 34, ∀ j < 34, near 8 i j → |W i j - (symm (bandUp 8 w35mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w35rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 34, ∑ j ∈ (range 34).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w35farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w35Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 34, x i ^ 2 ≤ qform 34 W x :=
  gramBand_scaled w35wt 256 (fun i hi => (w35_wt i hi).1) (fun i hi => (w35_wt i hi).2) (by decide)
    (by decide) (by decide) w35_check W hWs hnear hfar x

def w36mb_0 : List ℤ := [18852888516551420692, 1449301690995617291, 1651365255849792, 165352392, 337, 0, 0, 0]
def w36mb_1 : List ℤ := [24696777218988011998, 36674886782490126, 1109604334783416, 11019149922, 778, 0, 0, 0]
def w36mb_2 : List ℤ := [16504012207251697215, 2412655007723903970, 2500566849935743, 3187136789, 801, 0, 0, 0]
def w36mb_3 : List ℤ := [36889008803398805151, 688209735161791481, 2518866711991751, 1741832340, 636, 0, 0, 0]
def w36mb_4 : List ℤ := [36889406081472059438, 369992749187892047, 1961046494148188, 5648694611, 649, 0, 0, 0]
def w36mb_5 : List ℤ := [28530437926601875577, 1183144265182495176, 1956639692935873, 17903405632, 360, 0, 0, 0]
def w36mb_6 : List ℤ := [28264494127724511607, 3704909628564801527, 1058741646688150, 15691218627, 160, 0, 0, 0]
def w36mb_7 : List ℤ := [15162768979514617512, 3202527219902506470, 461735118222518, 162203662, 632, 0, 0, 0]
def w36mb_8 : List ℤ := [6561356354189296654, 32771465730266394, 1787943252655552, 7236410810, 401, 0, 0, 0]
def w36mb_9 : List ℤ := [25283299162102190449, 1431836115099503137, 1112983901355193, 12113757020, 0, 0, 0, 0]
def w36mb_10 : List ℤ := [15633017980530081384, 2365150892558988408, 1978772914055315, 0, 0, 0, 0, 0]
def w36mb_11 : List ℤ := [27586109316917977108, 1416844550504499593, 0, 0, 0, 0, 0, 0]
def w36mb_12 : List ℤ := [38435185114125100493, 0, 0, 0, 0, 0, 0, 0]
def w36mbT : RowTree := .node (.node (.node (.node (.leaf w36mb_0) (.leaf w36mb_8)) (.node (.leaf w36mb_4) (.leaf w36mb_12))) (.node (.node (.leaf w36mb_2) (.leaf w36mb_10)) (.leaf w36mb_6))) (.node (.node (.node (.leaf w36mb_1) (.leaf w36mb_9)) (.leaf w36mb_5)) (.node (.node (.leaf w36mb_3) (.leaf w36mb_11)) (.leaf w36mb_7)))
def w36rb_0 : List ℤ := [3224394870101639169, 291254900174618625, 215440924606465, 1312125491, 68, 2, 2, 2]
def w36rb_1 : List ℤ := [3224394870101639169, 291785106907987969, 217011379503105, 1333708287, 70, 2, 2, 2]
def w36rb_2 : List ℤ := [3224394870101639169, 292314522830503937, 218588040921089, 1355573161, 72, 2, 2, 2]
def w36rb_3 : List ℤ := [3224394861511704577, 292843147942166529, 220170907811841, 1377722793, 74, 2, 2, 2]
def w36rb_4 : List ℤ := [3224394870101639169, 293370986001072129, 221759980175361, 1400159865, 76, 2, 2, 2]
def w36rb_5 : List ℤ := [3224394861511704577, 293898039154704385, 223355255914497, 1422887071, 78, 2, 2, 2]
def w36rb_6 : List ℤ := [3224394861511704577, 294424307403063297, 224956733456385, 1445907129, 80, 2, 2, 0]
def w36rb_7 : List ℤ := [3224394870101639169, 294949795041116161, 226564412801025, 1469222763, 82, 2, 0, 0]
def w36rb_8 : List ℤ := [3224394861511704577, 295474503142604801, 228178291851265, 1492836719, 85, 0, 0, 0]
def w36rb_9 : List ℤ := [3224394870101639169, 295998434391883777, 229798369034241, 1516751753, 0, 0, 0, 0]
def w36rb_10 : List ℤ := [3224394870101639169, 296521590399565825, 231424643301377, 0, 0, 0, 0, 0]
def w36rb_11 : List ℤ := [3224394870101639169, 297043973313134593, 0, 0, 0, 0, 0, 0]
def w36rb_12 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w36rbT : RowTree := .node (.node (.node (.node (.leaf w36rb_0) (.leaf w36rb_8)) (.node (.leaf w36rb_4) (.leaf w36rb_12))) (.node (.node (.leaf w36rb_2) (.leaf w36rb_10)) (.leaf w36rb_6))) (.node (.node (.node (.leaf w36rb_1) (.leaf w36rb_9)) (.leaf w36rb_5)) (.node (.node (.leaf w36rb_3) (.leaf w36rb_11)) (.leaf w36rb_7)))
def w36cc_0 : List ℤ := [96995446128487]
def w36cc_1 : List ℤ := [122931839270900, 16043803119937]
def w36cc_2 : List ℤ := [81063272015813, 317949108124, 18280651440]
def w36cc_3 : List ℤ := [165641687466745, 31957327193473, 9691781723, 1830]
def w36cc_4 : List ℤ := [168635340870764, 4454803031427, 33121820932, 96246, 0]
def w36cc_5 : List ℤ := [139537101625947, 2355401595743, 16328082803, 42216, 0, 0]
def w36cc_6 : List ℤ := [140579399334485, 9246368622088, 12681555824, 11468, 0, 0, 0]
def w36cc_7 : List ℤ := [144959756677519, 45129478096988, 23643246048, 56479, 0, 0, 0, 0]
def w36cc_8 : List ℤ := [9617327781135, 74495754033423, 16425972166, 275534, 0, 0, 0, 0]
def w36cc_9 : List ℤ := [124979034892551, 7276043446326, 5370668528, 121722, 0, 0, 0, 0]
def w36cc_10 : List ℤ := [73999359520529, 12278199045959, 399235509640, 1887, 0, 0, 0, 0]
def w36cc_11 : List ℤ := [131465044676661, 34317108221837, 9561968601, 1615841, 0, 0, 0, 0]
def w36cc_12 : List ℤ := [174053077060004, 11564594478122, 28712274997, 104074, 0, 0, 0, 0]
def w36ccT : RowTree := .node (.node (.node (.node (.leaf w36cc_0) (.leaf w36cc_8)) (.node (.leaf w36cc_4) (.leaf w36cc_12))) (.node (.node (.leaf w36cc_2) (.leaf w36cc_10)) (.leaf w36cc_6))) (.node (.node (.node (.leaf w36cc_1) (.leaf w36cc_9)) (.leaf w36cc_5)) (.node (.node (.leaf w36cc_3) (.leaf w36cc_11)) (.leaf w36cc_7)))
def w36far_0 : List ℤ := [10]
def w36far_1 : List ℤ := [8]
def w36far_2 : List ℤ := [6]
def w36far_3 : List ℤ := [4]
def w36far_4 : List ℤ := [2]
def w36far_5 : List ℤ := [0]
def w36far_6 : List ℤ := [0]
def w36far_7 : List ℤ := [0]
def w36far_8 : List ℤ := [2]
def w36far_9 : List ℤ := [4]
def w36far_10 : List ℤ := [6]
def w36far_11 : List ℤ := [8]
def w36far_12 : List ℤ := [10]
def w36farT : RowTree := .node (.node (.node (.node (.leaf w36far_0) (.leaf w36far_8)) (.node (.leaf w36far_4) (.leaf w36far_12))) (.node (.node (.leaf w36far_2) (.leaf w36far_10)) (.leaf w36far_6))) (.node (.node (.node (.leaf w36far_1) (.leaf w36far_9)) (.leaf w36far_5)) (.node (.node (.leaf w36far_3) (.leaf w36far_11)) (.leaf w36far_7)))
def w36Sigma : ℤ := 343913274019991309335459
def w36Mu : ℤ := 107725323601443342993290
def w36C (k i : ℕ) : ℤ := w36ccT.get2 i (i - k)
def w36Wt : List ℕ := [128, 128, 128, 128, 128, 128, 130, 201, 256, 128, 128, 128, 128]
def w36wt (i : ℕ) : ℕ := w36Wt.getD i 1
theorem w36_check : gramBandCheck 13 (64 + 2 * 8) 48 8 8 (scaleBand w36wt w36mbT.get2)
    (scaleBand w36wt w36rbT.get2) (scaleFar w36wt 256 (fun i => w36farT.get2 i 0)) w36Sigma w36C w36Mu = true := by decide +kernel
theorem w36_wt : ∀ i < 13, 0 < w36wt i ∧ w36wt i ≤ 256 := by decide +kernel
theorem w36_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 13, ∀ j < 13, near 8 i j → |W i j - (symm (bandUp 8 w36mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w36rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 13, ∑ j ∈ (range 13).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w36farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w36Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 13, x i ^ 2 ≤ qform 13 W x :=
  gramBand_scaled w36wt 256 (fun i hi => (w36_wt i hi).1) (fun i hi => (w36_wt i hi).2) (by decide)
    (by decide) (by decide) w36_check W hWs hnear hfar x

def w37mb_0 : List ℤ := [36330070584515486625, 535727358492871408, 2331703311318757, 5467358406, 535, 0, 0, 0]
def w37mb_1 : List ℤ := [31170345603442298075, 967070828765366698, 1256233344105075, 14805726414, 1233, 0, 0, 0]
def w37mb_2 : List ℤ := [16686849976561574218, 2587228078700416437, 2822537978777592, 3447193497, 1285, 0, 0, 0]
def w37mb_3 : List ℤ := [37197782570086311004, 594562151707661752, 2883106278413254, 19710110048, 0, 0, 0, 0]
def w37mb_4 : List ℤ := [37741429682306028431, 3355216307739637621, 780321023569408, 0, 0, 0, 0, 0]
def w37mb_5 : List ℤ := [10132960968371810902, 2558280682139323879, 0, 0, 0, 0, 0, 0]
def w37mb_6 : List ℤ := [13878486254127581054, 0, 0, 0, 0, 0, 0, 0]
def w37mbT : RowTree := .node (.node (.node (.leaf w37mb_0) (.leaf w37mb_4)) (.node (.leaf w37mb_2) (.leaf w37mb_6))) (.node (.node (.leaf w37mb_1) (.leaf w37mb_5)) (.leaf w37mb_3))
def w37rb_0 : List ℤ := [3224394870101639169, 299644361262497793, 241312343261185, 1692821605, 105, 2, 2, 0]
def w37rb_1 : List ℤ := [3224394870101639169, 300162148024188929, 242981954125825, 1719246189, 108, 2, 0, 0]
def w37rb_2 : List ℤ := [3224394861511704577, 300679176187281409, 244657749491713, 1745997297, 111, 0, 0, 0]
def w37rb_3 : List ℤ := [3224394870101639169, 301195447362387969, 246339727261697, 1773077837, 0, 0, 0, 0]
def w37rb_4 : List ℤ := [3224394870101639169, 301710963696992257, 248027885338625, 0, 0, 0, 0, 0]
def w37rb_5 : List ℤ := [3224394861511704577, 302225726801707009, 0, 0, 0, 0, 0, 0]
def w37rb_6 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w37rbT : RowTree := .node (.node (.node (.leaf w37rb_0) (.leaf w37rb_4)) (.node (.leaf w37rb_2) (.leaf w37rb_6))) (.node (.node (.leaf w37rb_1) (.leaf w37rb_5)) (.leaf w37rb_3))
def w37cc_0 : List ℤ := [347423340881096]
def w37cc_1 : List ℤ := [311783694028125, 6622846578080]
def w37cc_2 : List ℤ := [186718637125667, 13321244043016, 28825321410]
def w37cc_3 : List ℤ := [345816523704444, 59511089141970, 17305204810, 67589]
def w37cc_4 : List ℤ := [354128184416437, 7373161967094, 64924989708, 203956, 0]
def w37cc_5 : List ℤ := [72280283073110, 40692271702754, 35807549984, 79294, 0, 0]
def w37cc_6 : List ℤ := [33998727330112, 152010289486903, 9463950115, 244795, 0, 0, 0]
def w37ccT : RowTree := .node (.node (.node (.leaf w37cc_0) (.leaf w37cc_4)) (.node (.leaf w37cc_2) (.leaf w37cc_6))) (.node (.node (.leaf w37cc_1) (.leaf w37cc_5)) (.leaf w37cc_3))
def w37far_0 : List ℤ := [0]
def w37far_1 : List ℤ := [0]
def w37far_2 : List ℤ := [0]
def w37far_3 : List ℤ := [0]
def w37far_4 : List ℤ := [0]
def w37far_5 : List ℤ := [0]
def w37far_6 : List ℤ := [0]
def w37farT : RowTree := .node (.node (.node (.leaf w37far_0) (.leaf w37far_4)) (.node (.leaf w37far_2) (.leaf w37far_6))) (.node (.node (.leaf w37far_1) (.leaf w37far_5)) (.leaf w37far_3))
def w37Sigma : ℤ := 8531015923051412845
def w37Mu : ℤ := 4702438029567609819
def w37C (k i : ℕ) : ℤ := w37ccT.get2 i (i - k)
theorem w37_check : gramBandCheck 7 64 48 8 8 w37mbT.get2 w37rbT.get2 (fun i => w37farT.get2 i 0) w37Sigma w37C w37Mu = true := by
  decide +kernel
theorem w37_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 7, ∀ j < 7, near 8 i j → |W i j - (symm (bandUp 8 w37mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w37rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w37farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w37Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 7, x i ^ 2 ≤ qform 7 W x :=
  (gramBand_blocks (by decide) (by decide) w37_check W hWs hnear hfar).2 x

def w38mb_0 : List ℤ := [32701050465880592143, 1253939921901269923, 2951873165615557, 11872044498, 1037, 0, 0, 0]
def w38mb_1 : List ℤ := [36848047784022037909, 1840010419473450434, 1973911674283311, 6440232489, 1373, 0, 0, 0]
def w38mb_2 : List ℤ := [24460854282620160067, 986001603703384633, 2563477421828999, 4781850332, 1562, 0, 0, 0]
def w38mb_3 : List ℤ := [31564338505469698632, 722251628113824594, 2861804184031456, 1077642541, 453, 0, 0, 0]
def w38mb_4 : List ℤ := [35010780960617772034, 159717044002483073, 818196738620930, 20719272415, 964, 0, 0, 0]
def w38mb_5 : List ℤ := [9958372007485500658, 3039131240555456550, 1702896781024421, 17103765774, 1795, 0, 0, 0]
def w38mb_6 : List ℤ := [20579340936472941718, 2476074657080003188, 3099709267214468, 18660451754, 811, 0, 0, 0]
def w38mb_7 : List ℤ := [37184063397298231612, 2670503905206068645, 1370660822089460, 17392985491, 799, 0, 0, 0]
def w38mb_8 : List ℤ := [16321562282470993763, 2457743264442128069, 1323348770441822, 732608454, 1671, 0, 0, 0]
def w38mb_9 : List ℤ := [15654177462189803711, 102387874899326542, 2725222580087067, 8517476723, 1952, 0, 0, 0]
def w38mb_10 : List ℤ := [32072207862999628725, 1169658210746850902, 3118907587542392, 3529942799, 428, 0, 0, 0]
def w38mb_11 : List ℤ := [36457385951171520377, 477673230938901435, 673161630858925, 38475491293, 1316, 0, 0, 0]
def w38mb_12 : List ℤ := [7827480523556729225, 5156128550172247669, 2017449939134837, 1571755765, 2059, 0, 0, 0]
def w38mb_13 : List ℤ := [23257080604705649112, 208449953708514075, 3104333548070812, 4941530439, 0, 0, 0, 0]
def w38mb_14 : List ℤ := [35593664090686879075, 643770142641012368, 2444646318424853, 0, 0, 0, 0, 0]
def w38mb_15 : List ℤ := [27861068404271236610, 3512783527078949394, 0, 0, 0, 0, 0, 0]
def w38mb_16 : List ℤ := [22259085279926818634, 0, 0, 0, 0, 0, 0, 0]
def w38mbT : RowTree := .node (.node (.node (.node (.node (.leaf w38mb_0) (.leaf w38mb_16)) (.leaf w38mb_8)) (.node (.leaf w38mb_4) (.leaf w38mb_12))) (.node (.node (.leaf w38mb_2) (.leaf w38mb_10)) (.node (.leaf w38mb_6) (.leaf w38mb_14)))) (.node (.node (.node (.leaf w38mb_1) (.leaf w38mb_9)) (.node (.leaf w38mb_5) (.leaf w38mb_13))) (.node (.node (.leaf w38mb_3) (.leaf w38mb_11)) (.node (.leaf w38mb_7) (.leaf w38mb_15))))
def w38rb_0 : List ℤ := [3224394870101639169, 304788320649478145, 258286524825601, 1972112193, 138, 2, 2, 2]
def w38rb_1 : List ℤ := [3224394870101639169, 305298607861399553, 260017894195201, 2001934269, 142, 2, 2, 2]
def w38rb_2 : List ℤ := [3224394870101639169, 305808156338946049, 261755427618817, 2032112521, 145, 2, 2, 2]
def w38rb_3 : List ℤ := [3224394870101639169, 306316967692730369, 263499124047873, 2062649985, 149, 2, 2, 2]
def w38rb_4 : List ℤ := [3224394870101639169, 306825043533365249, 265248980336641, 2093549729, 153, 2, 2, 2]
def w38rb_5 : List ℤ := [3224394861511704577, 307332386545205249, 267004995436545, 2124814813, 157, 2, 2, 2]
def w38rb_6 : List ℤ := [3224394870101639169, 307838997801992193, 268767165153281, 2156448337, 161, 2, 2, 2]
def w38rb_7 : List ℤ := [3224394870101639169, 308344879451209729, 270535487913985, 2188453381, 166, 2, 2, 2]
def w38rb_8 : List ℤ := [3224394870101639169, 308850034177212417, 272309962670081, 2220833065, 170, 2, 2, 2]
def w38rb_9 : List ℤ := [3224394870101639169, 309354461980000257, 274090585227265, 2253590525, 174, 2, 2, 2]
def w38rb_10 : List ℤ := [3224394870101639169, 309858166617669633, 275877354536961, 2286728901, 179, 2, 2, 0]
def w38rb_11 : List ℤ := [3224394861511704577, 310361149700833281, 277670266929153, 2320251349, 183, 2, 0, 0]
def w38rb_12 : List ℤ := [3224394861511704577, 310863412303233025, 279469320830977, 2354161037, 188, 0, 0, 0]
def w38rb_13 : List ℤ := [3224394870101639169, 311364957109223425, 281274512572417, 2388461157, 0, 0, 0, 0]
def w38rb_14 : List ℤ := [3224394861511704577, 311865785729417217, 283085842153473, 0, 0, 0, 0, 0]
def w38rb_15 : List ℤ := [3224394870101639169, 312365899774427137, 0, 0, 0, 0, 0, 0]
def w38rb_16 : List ℤ := [3224394870101639169, 0, 0, 0, 0, 0, 0, 0]
def w38rbT : RowTree := .node (.node (.node (.node (.node (.leaf w38rb_0) (.leaf w38rb_16)) (.leaf w38rb_8)) (.node (.leaf w38rb_4) (.leaf w38rb_12))) (.node (.node (.leaf w38rb_2) (.leaf w38rb_10)) (.node (.leaf w38rb_6) (.leaf w38rb_14)))) (.node (.node (.node (.leaf w38rb_1) (.leaf w38rb_9)) (.node (.leaf w38rb_5) (.leaf w38rb_13))) (.node (.node (.leaf w38rb_3) (.leaf w38rb_11)) (.node (.leaf w38rb_7) (.leaf w38rb_15))))
def w38cc_0 : List ℤ := [339182432151140]
def w38cc_1 : List ℤ := [362343160056747, 15878272119102]
def w38cc_2 : List ℤ := [279035806877393, 21808583513801, 37378700978]
def w38cc_3 : List ℤ := [329562078257207, 15174878182077, 23397388536, 150332]
def w38cc_4 : List ℤ := [351498009989325, 9410816851759, 39457480920, 76338, 0]
def w38cc_5 : List ℤ := [126617362711124, 1950589975168, 37296021211, 73603, 0, 0]
def w38cc_6 : List ℤ := [225877432027706, 103089730395392, 9997576094, 14044, 0, 0, 0]
def w38cc_7 : List ℤ := [361588563297371, 47055187127175, 57763685268, 253170, 0, 0, 0, 0]
def w38cc_8 : List ℤ := [205783055720044, 31712710782554, 58939443398, 580174, 0, 0, 0, 0]
def w38cc_9 : List ℤ := [194552193896475, 51293876454620, 16280732595, 354821, 0, 0, 0, 0]
def w38cc_10 : List ℤ := [333147264169841, 2253050080127, 27620024976, 206595, 0, 0, 0, 0]
def w38cc_11 : List ℤ := [359992577685797, 15078941819045, 60162472790, 15291, 0, 0, 0, 0]
def w38cc_12 : List ℤ := [82587728436936, 5697296886249, 40209262104, 188033, 0, 0, 0, 0]
def w38cc_13 : List ℤ := [34893971772136, 268143441639753, 8031294761, 45508, 0, 0, 0, 0]
def w38cc_14 : List ℤ := [354234116758177, 24851079211526, 104917268686, 459040, 0, 0, 0, 0]
def w38cc_15 : List ℤ := [304670980091868, 7778686408927, 382100072589, 81739, 0, 0, 0, 0]
def w38cc_16 : List ℤ := [260215334651999, 49519188857879, 29640456342, 608234, 0, 0, 0, 0]
def w38ccT : RowTree := .node (.node (.node (.node (.node (.leaf w38cc_0) (.leaf w38cc_16)) (.leaf w38cc_8)) (.node (.leaf w38cc_4) (.leaf w38cc_12))) (.node (.node (.leaf w38cc_2) (.leaf w38cc_10)) (.node (.leaf w38cc_6) (.leaf w38cc_14)))) (.node (.node (.node (.leaf w38cc_1) (.leaf w38cc_9)) (.node (.leaf w38cc_5) (.leaf w38cc_13))) (.node (.node (.leaf w38cc_3) (.leaf w38cc_11)) (.node (.leaf w38cc_7) (.leaf w38cc_15))))
def w38far_0 : List ℤ := [18]
def w38far_1 : List ℤ := [16]
def w38far_2 : List ℤ := [14]
def w38far_3 : List ℤ := [12]
def w38far_4 : List ℤ := [10]
def w38far_5 : List ℤ := [8]
def w38far_6 : List ℤ := [6]
def w38far_7 : List ℤ := [4]
def w38far_8 : List ℤ := [4]
def w38far_9 : List ℤ := [4]
def w38far_10 : List ℤ := [6]
def w38far_11 : List ℤ := [8]
def w38far_12 : List ℤ := [10]
def w38far_13 : List ℤ := [12]
def w38far_14 : List ℤ := [14]
def w38far_15 : List ℤ := [16]
def w38far_16 : List ℤ := [18]
def w38farT : RowTree := .node (.node (.node (.node (.node (.leaf w38far_0) (.leaf w38far_16)) (.leaf w38far_8)) (.node (.leaf w38far_4) (.leaf w38far_12))) (.node (.node (.leaf w38far_2) (.leaf w38far_10)) (.node (.leaf w38far_6) (.leaf w38far_14)))) (.node (.node (.node (.leaf w38far_1) (.leaf w38far_9)) (.node (.leaf w38far_5) (.leaf w38far_13))) (.node (.node (.leaf w38far_3) (.leaf w38far_11)) (.node (.leaf w38far_7) (.leaf w38far_15))))
def w38Sigma : ℤ := 6234580081680391937
def w38Mu : ℤ := 2385672249207962868
def w38C (k i : ℕ) : ℤ := w38ccT.get2 i (i - k)
theorem w38_check : gramBandCheck 17 64 48 8 8 w38mbT.get2 w38rbT.get2 (fun i => w38farT.get2 i 0) w38Sigma w38C w38Mu = true := by
  decide +kernel
theorem w38_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 17, ∀ j < 17, near 8 i j → |W i j - (symm (bandUp 8 w38mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w38rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 17, ∑ j ∈ (range 17).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w38farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w38Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 17, x i ^ 2 ≤ qform 17 W x :=
  (gramBand_blocks (by decide) (by decide) w38_check W hWs hnear hfar).2 x

def w39mb_0 : List ℤ := [14669789867026874401, 5375507495593939187, 1316025130828607, 6638941233, 2418, 0, 0, 0]
def w39mb_1 : List ℤ := [14414032684296249488, 795069464390998076, 3125000121017051, 16713151913, 1643, 0, 0, 0]
def w39mb_2 : List ℤ := [34038815501496578440, 1974292014731217799, 2081127030115820, 2155092529, 2696, 0, 0, 0]
def w39mb_3 : List ℤ := [22517134863588687876, 251736161612522007, 3360734781576580, 5230021489, 0, 0, 0, 0]
def w39mb_4 : List ℤ := [36166914405684034919, 600511437586188799, 2724965570455838, 0, 0, 0, 0, 0]
def w39mb_5 : List ℤ := [29153202405303268296, 2127006354010313102, 0, 0, 0, 0, 0, 0]
def w39mb_6 : List ℤ := [33026594920477094690, 0, 0, 0, 0, 0, 0, 0]
def w39mbT : RowTree := .node (.node (.node (.leaf w39mb_0) (.leaf w39mb_4)) (.node (.leaf w39mb_2) (.leaf w39mb_6))) (.node (.node (.leaf w39mb_1) (.leaf w39mb_5)) (.leaf w39mb_3))
def w39rb_0 : List ℤ := [3224394861511704577, 314855817943711745, 294082513993729, 2639764525, 230, 2, 2, 0]
def w39rb_1 : List ℤ := [3224394861511704577, 315351684266065921, 295936717750273, 2677304441, 236, 2, 0, 0]
def w39rb_2 : List ℤ := [3224394870101639169, 315846848898138113, 297797036277761, 2715264077, 242, 0, 0, 0]
def w39rb_3 : List ℤ := [3224394870101639169, 316341313450541057, 299663464857601, 2753646777, 0, 0, 0, 0]
def w39rb_4 : List ℤ := [3224394870101639169, 316835080070758401, 301536001392641, 0, 0, 0, 0, 0]
def w39rb_5 : List ℤ := [3224394870101639169, 317328151443144705, 0, 0, 0, 0, 0, 0]
def w39rb_6 : List ℤ := [3224394861511704577, 0, 0, 0, 0, 0, 0, 0]
def w39rbT : RowTree := .node (.node (.node (.leaf w39rb_0) (.leaf w39rb_4)) (.node (.leaf w39rb_2) (.leaf w39rb_6))) (.node (.node (.leaf w39rb_1) (.leaf w39rb_5)) (.leaf w39rb_3))
def w39cc_0 : List ℤ := [154792124463756]
def w39cc_1 : List ℤ := [24419223698358, 148169294868494]
def w39cc_2 : List ℤ := [177680639488514, 98716008568606, 25647293073]
def w39cc_3 : List ℤ := [127660899327498, 23640684387555, 388611616576, 129383]
def w39cc_4 : List ℤ := [214809223226875, 4229089176167, 25146388424, 2078380, 0]
def w39cc_5 : List ℤ := [176252044408023, 6001017801579, 56521461679, 26041, 0, 0]
def w39cc_6 : List ℤ := [198559873783754, 25909328694238, 27236114263, 87959, 0, 0, 0]
def w39ccT : RowTree := .node (.node (.node (.leaf w39cc_0) (.leaf w39cc_4)) (.node (.leaf w39cc_2) (.leaf w39cc_6))) (.node (.node (.leaf w39cc_1) (.leaf w39cc_5)) (.leaf w39cc_3))
def w39far_0 : List ℤ := [0]
def w39far_1 : List ℤ := [0]
def w39far_2 : List ℤ := [0]
def w39far_3 : List ℤ := [0]
def w39far_4 : List ℤ := [0]
def w39far_5 : List ℤ := [0]
def w39far_6 : List ℤ := [0]
def w39farT : RowTree := .node (.node (.node (.leaf w39far_0) (.leaf w39far_4)) (.node (.leaf w39far_2) (.leaf w39far_6))) (.node (.node (.leaf w39far_1) (.leaf w39far_5)) (.leaf w39far_3))
def w39Sigma : ℤ := 153739689666680827805262970
def w39Mu : ℤ := 90651519911696973098029274
def w39C (k i : ℕ) : ℤ := w39ccT.get2 i (i - k)
def w39Wt : List ℕ := [4069, 4096, 2896, 2896, 2896, 2896, 2896]
def w39wt (i : ℕ) : ℕ := w39Wt.getD i 1
theorem w39_check : gramBandCheck 7 (64 + 2 * 12) 48 8 8 (scaleBand w39wt w39mbT.get2)
    (scaleBand w39wt w39rbT.get2) (scaleFar w39wt 4096 (fun i => w39farT.get2 i 0)) w39Sigma w39C w39Mu = true := by decide +kernel
theorem w39_wt : ∀ i < 7, 0 < w39wt i ∧ w39wt i ≤ 4096 := by decide +kernel
theorem w39_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 7, ∀ j < 7, near 8 i j → |W i j - (symm (bandUp 8 w39mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w39rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w39farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w39Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 7, x i ^ 2 ≤ qform 7 W x :=
  gramBand_scaled w39wt 4096 (fun i hi => (w39_wt i hi).1) (fun i hi => (w39_wt i hi).2) (by decide)
    (by decide) (by decide) w39_check W hWs hnear hfar x

/-- The centres of the wheels, window by window (`N / 2^60`, the published doubles). -/
def ctrNums_0 : List ℤ := [15859880826855706624, 23644046333414318080, 29307532654698663936]
def ctrNums_1 : List ℤ := [38729610328258756608, 42926953657092194304, 46902438044351004672, 50703515915718672384]
def ctrNums_2 : List ℤ := [57902380884411555840, 61340658458709901312, 64690657721807921152, 67962980141427425280]
def ctrNums_3 : List ℤ := [74307379478949478400, 77392411191055155200, 80426284569242435584, 83413266305989492736]
def ctrNums_4 : List ℤ := [89260819259489288192, 92127417221417205760, 94959324510637735936, 97758754357575319552, 100527685477282430976]
def ctrNums_5 : List ℤ := [105980990611689275392, 108668424751843065856]
def ctrNums_6 : List ℤ := [113971493603948675072, 116589446375279067136, 119186399903918587904, 121763293685002567680, 124320996229283184640]
def ctrNums_7 : List ℤ := [129381990129101930496, 131886725446183518208, 134375167974106202112, 136847924963756949504, 139305565170798624768, 141748622239253577728]
def ctrNums_8 : List ℤ := [148995165303801151488, 151384622745572409344, 153761733308448571392, 156126873081351962624, 158480398533514100736, 160822647941241405440, 163153942682951286784, 165474588417111982080, 167784876155830861824, 170085083245223510016, 172375474262314909696, 174656301837037469696, 176927807406868168704]
def ctrNums_9 : List ℤ := [183688652769104396288, 185925084017672650752, 188153255036933472256, 190373352935046709248, 192585557498256457728, 194790041592921849856]
def ctrNums_10 : List ℤ := [201358803603239993344, 203534008647241662464, 205702265981596991488, 207863713972283113472, 210018486209051623424]
def ctrNums_11 : List ℤ := [216444017420104499200, 218573334835623428096, 220696580436927512576, 222813863558056312832, 224925290112373293056, 227030962743362093056]
def ctrNums_12 : List ℤ := [233314437415792181248, 235398060207457304576, 237476397957938839552, 239549536419443343360, 241617558920979873792, 243680546465006649344, 245738577819130429440, 247791729603166339072, 249840076371843481600, 251883690693421301760, 253922643224461934592, 255957002780987817984, 257986836406236577792, 260012209435211005952, 262033185556209270784, 264049826869506211840, 266062193943347101696, 268070345867403132928, 270074340303828746240, 272074233536052133888, 274070080515420815360, 276061934905817563136, 278049849126354157568, 280033874392243470336, 282014060753945034752]
def ctrNums_13 : List ℤ := [287932070224074276864, 289897379459218997248, 291859083831148347392, 293817227137706557440, 295771852244484620288, 297723001112942739456, 299670714827439472640]
def ctrNums_14 : List ℤ := [305493643273097838592, 307428010562408808448, 309359135838873976832, 311287055436853936128, 313211804976228925440, 315133419382329835520, 317051932905153232896, 318967379137890353152, 320879791034801192960]
def ctrNums_15 : List ℤ := [326599141027215048704, 328499732936005779456, 330397446279455834112, 332292310520275795968, 334184354591215976448, 336073606908603400192, 337960095385434652672, 339843847444038680576]
def ctrNums_16 : List ℤ := [345478952228320968704, 347352023444612513792, 349222488409650757632, 351090371845772541952, 352955698062642905088, 354818490967045963776]
def ctrNums_17 : List ℤ := [360391903027383631872, 362244794018343813120, 364095265509852446720, 365943339180984238080, 367789036368668065792, 369632378075366883328, 371473384976535126016, 373312077427860963328, 375148475472301981696, 376982598846920065024, 378814466989523861504, 380644099045124669440, 382471513872212295680, 384296730048857243648]
def ctrNums_18 : List ℤ := [389759368374037184512, 391575970325554528256, 393390462512819077120]
def ctrNums_19 : List ℤ := [398821449430242689024, 400627670310604832768, 402431864127452610560, 404234046732719226880, 406034233759512199168, 407832440626415927296]
def ctrNums_20 : List ℤ := [413215331323095810048, 415005767590365888512, 416794297715926237184, 418580935915673878528, 420365696218216857600, 422148592468390969344, 423929638330689388544, 425708847292610772992]
def ctrNums_21 : List ℤ := [431035585064244871168, 432807577872478175232, 434577798674574213120, 436346259962020954112, 438112974070620618752, 439877953183255756800, 441641209332591624192, 443402754403717218304, 445162600136725757952, 446920758129237426176, 448677239838864375808]
def ctrNums_22 : List ℤ := [453936739796682801152, 455686628233978249216, 457434895658842587136, 459181552737627275264, 460926610012469329920, 462670077903355183104, 464411966710139584512, 466152286614521511936]
def ctrNums_23 : List ℤ := [471363932998228639744, 473098076813703708672, 474830700929204486144, 476561814856706949120, 478291428002743189504]
def ctrNums_24 : List ℤ := [483471355270509887488, 485195057304798167040, 486917304065829371904, 488638104361336766464, 490357466904597889024, 492075400315880800256, 493791913123861495808, 495507013767013138432, 497220710594968027136, 498933011869853220864, 500643925767599816704, 502353460379226931200, 504061623712100974592, 505768423691170676736, 507473868160178388992, 509177964882848579584, 510880721544053456896, 512582145750956834816]
def ctrNums_25 : List ℤ := [517678498575290728448, 519374667521299316736, 521069540921753468928, 522763125940415365120, 524455429670770180096, 526146459137010696192, 527836221295004286976, 529524723033242730496]
def ctrNums_26 : List ℤ := [534582733623170433024, 536266261252074373120, 537948561925100863488, 539629642145494728704, 541309508355312844800, 542988166936247402496, 544665624210433769472, 546341886441245179904, 548016959834073268224, 549690850537095102464, 551363564642027241472]
def ctrNums_27 : List ℤ := [556374707454018453504, 558042774980222713856, 559709695545514917888, 561375474917979324416, 563040118814171398144, 564703632899775987712, 566366022790254559232, 568027294051481550848, 569687452200370831360, 571346502705490952192, 573004450987671420928, 574661302420598292480, 576317062331400585216, 577971736001226866688, 579625328665813188608, 581277845516041191424, 582929291698487689216, 584579672315965603840, 586228992428056117248, 587877257051632566272, 589524471161375817728, 591170639690282303488, 592815767530163142656, 594459859532135923712, 596102920507109539840, 597744955226260242432, 599385968421501665280, 601025964785946066944, 602664948974360985600, 604302925603615932416, 605939899253124497408]
def ctrNums_28 : List ℤ := [612477854355176554496, 614109880516270620672, 615740930411420188672, 617371008369661706240, 619000118685877010432, 620628265621178810368, 622255453403290796032, 623881686226921586688]
def ctrNums_29 : List ℤ := [630377150695804108800, 631998670517673394176, 633619259876296097792, 635238922745314803712, 636857663068165111808, 638475484758402662400, 640092391700028719104, 641708387747808411648, 643323476727586750464, 644937662436598743040, 646550948643775578112, 648163339090046877696, 649774837488638230528, 651385447525365579776, 652995172858923974656, 654604017121173831680, 656211983917422608384, 657819076826702807040, 659425299402046177280, 661030655170753855488, 662635147634663489536, 664238780270412300288, 665841556529696866304, 667443479839529500672, 669044553602490302464, 670644781196977504256, 672244165977452838912, 673842711274685202432, 675440420395989073920, 677037296625462542336, 678633343224219435008, 680228563430620528640]
def ctrNums_30 : List ℤ := [686601244316163375104, 688192380355580002304, 689782708967512997888, 691372233237253718016, 692960956229079269376, 694548880986457374720, 696136010532248485888, 697722347868906061824, 699307895978673700864, 700892657823780175872, 702476636346631847936, 704059834470002458624, 705642255097221349376, 707223901112357879808, 708804775380405452800, 710384880747461738496, 711964220040907325440, 713542796069582012416, 715120611623959265280, 716697669476317921280, 718273972380912713728, 719849523074141519872, 721424324274711560192, 722998378683803631616, 724571688985233326080, 726144257845611724800]
def ctrNums_31 : List ℤ := [732427171615455838208]
def ctrNums_32 : List ℤ := [738698431289938804736, 740264444416306053120, 741829741855321489408, 743394326094372143104, 744958199605418131456, 746521364845129629696, 748083824255022923776, 749645580261593448448]
def ctrNums_33 : List ℤ := [755885618266235207680, 757443893137110466560, 759001478855525924864, 760558377746461097984, 762114592120893341696, 763670124275919093760, 765224976494873411584, 766779151047447805952, 768332650189807419392, 769885476164706762752, 771437631201603223552, 772989117516771229696, 774539937313413136384]
def ctrNums_34 : List ℤ := [780736594927409168384]
def ctrNums_35 : List ℤ := [786922761176636588032, 788467679347574702080, 790011952336792453120, 791555582210739011584, 793098571024041508864, 794640920819601768448, 796182633628693168128, 797723711471054225408, 799264156354984148992, 800803970277434195968, 802343155224100470784, 803881713169515020288, 805419646077135224832, 806956955899433582592, 808493644577985134592, 810029714043555545088, 811565166216186691584, 813100003005282123776, 814634226309692391424, 816167838017797750784, 817700840007591526400, 819233234146762031104, 820765022292773306368, 822296206292945731584, 823826787984535584768, 825356769194813423616, 826886151741142073344, 828414937431053697024, 829943128062325686272, 831470725423057338368, 832997731291742863360, 834524147437347274752, 836049975619377692672, 837575217587957923840]
def ctrNums_36 : List ℤ := [843670358005791064064, 845192694835504218112, 846714455759407677440, 848235642463905382400, 849756256626572001280, 851276299916219514880, 852795773992961835008, 854314680508281126912, 855833021105091248128, 857350797417801842688, 858868011072381911040, 860384663686421676032, 861900756869194842112]
def ctrNums_37 : List ℤ := [867959567185441456128, 869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800, 875520682598644449280, 877031268192307642368]
def ctrNums_38 : List ℤ := [883068203060107149312, 884576092414355963904, 886083447002998767616, 887590268302856552448, 889096557783453532160, 890602316907068522496, 892107547128787107840, 893612249896551317504, 895116426651211137024, 896620078826573529088, 898123207849451978752, 899625815139715645440, 901127902110337859584, 902629470167444226048, 904130520710360203264, 905631055131658027008, 907131074817204027392]
def ctrNums_39 : List ℤ := [913126033687062511616, 914623500250348519424, 916120460254817812480, 917616915040668352512, 919112865941751332864, 920608314285614825472, 922103261393545592832]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12, ctrNums_13, ctrNums_14, ctrNums_15, ctrNums_16, ctrNums_17, ctrNums_18, ctrNums_19, ctrNums_20, ctrNums_21, ctrNums_22, ctrNums_23, ctrNums_24, ctrNums_25, ctrNums_26, ctrNums_27, ctrNums_28, ctrNums_29, ctrNums_30, ctrNums_31, ctrNums_32, ctrNums_33, ctrNums_34, ctrNums_35, ctrNums_36, ctrNums_37, ctrNums_38, ctrNums_39]
def sizes : List ℕ := [3, 4, 4, 4, 5, 2, 5, 6, 13, 6, 5, 6, 25, 7, 9, 8, 6, 14, 3, 6, 8, 11, 8, 5, 18, 8, 11, 31, 8, 32, 26, 1, 8, 13, 1, 34, 13, 7, 17, 7]
def nw (w : Fin 40) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (490892359383384064 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 2, 1748, 947285, 97397775, 523111669, 7117638118, 7117638118, 8, 93, 637, 4157, 429363, 1371573, 4758457, 12876024, 26444248, 94400808, 135164728, 232287590, 434469666, 911714518, 1536352481, 2165614043, 5297800238, 7947786624, 12995045924, 12995045923, 265, 1366, 4451, 9632, 7781, 13638, 29249, 49963, 79107, 104185, 176232, 176232]
noncomputable def r (w : Fin 40) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 40 → ℝ := ![(w0Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w1Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w2Mu : ℝ) / 2 ^ 64, (w3Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w4Mu : ℝ) / 2 ^ 64, (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w10Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w11Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w12Mu : ℝ) / 2 ^ 64, (w13Mu : ℝ) / 2 ^ 64, (w14Mu : ℝ) / 2 ^ 64, (w15Mu : ℝ) / 2 ^ 64, (w16Mu : ℝ) / 2 ^ 64, (w17Mu : ℝ) / 2 ^ 64, (w18Mu : ℝ) / 2 ^ 64, (w19Mu : ℝ) / 2 ^ 64, (w20Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w21Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w22Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w23Mu : ℝ) / 2 ^ 64, (w24Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w25Mu : ℝ) / 2 ^ 64, (w26Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w27Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w28Mu : ℝ) / 2 ^ 64, (w29Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w30Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w31Mu : ℝ) / 2 ^ 64, (w32Mu : ℝ) / 2 ^ 64, (w33Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w34Mu : ℝ) / 2 ^ 64, (w35Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w36Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w37Mu : ℝ) / 2 ^ 64, (w38Mu : ℝ) / 2 ^ 64, (w39Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 41486699048068041

noncomputable def mbT : Fin 40 → RowTree := ![w0mbT, w1mbT, w2mbT, w3mbT, w4mbT, w5mbT, w6mbT, w7mbT, w8mbT, w9mbT, w10mbT, w11mbT, w12mbT, w13mbT, w14mbT, w15mbT, w16mbT, w17mbT, w18mbT, w19mbT, w20mbT, w21mbT, w22mbT, w23mbT, w24mbT, w25mbT, w26mbT, w27mbT, w28mbT, w29mbT, w30mbT, w31mbT, w32mbT, w33mbT, w34mbT, w35mbT, w36mbT, w37mbT, w38mbT, w39mbT]
noncomputable def rbT : Fin 40 → RowTree := ![w0rbT, w1rbT, w2rbT, w3rbT, w4rbT, w5rbT, w6rbT, w7rbT, w8rbT, w9rbT, w10rbT, w11rbT, w12rbT, w13rbT, w14rbT, w15rbT, w16rbT, w17rbT, w18rbT, w19rbT, w20rbT, w21rbT, w22rbT, w23rbT, w24rbT, w25rbT, w26rbT, w27rbT, w28rbT, w29rbT, w30rbT, w31rbT, w32rbT, w33rbT, w34rbT, w35rbT, w36rbT, w37rbT, w38rbT, w39rbT]
noncomputable def farT : Fin 40 → RowTree := ![w0farT, w1farT, w2farT, w3farT, w4farT, w5farT, w6farT, w7farT, w8farT, w9farT, w10farT, w11farT, w12farT, w13farT, w14farT, w15farT, w16farT, w17farT, w18farT, w19farT, w20farT, w21farT, w22farT, w23farT, w24farT, w25farT, w26farT, w27farT, w28farT, w29farT, w30farT, w31farT, w32farT, w33farT, w34farT, w35farT, w36farT, w37farT, w38farT, w39farT]

theorem loc0 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 3, ∀ j < 3, near 8 i j → |wheelForm Z S0 (ctrW 0 i) (ctrW 0 j) - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 0 i) (ctrW 0 j)| ≤
      (w0farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 3 → ℝ) :
    μw 0 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wheelForm Z S0 (ctrW 0 i) (ctrW 0 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 0 i) (ctrW 0 j)) (fun _ _ => rfl) _
    (w0_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc1 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 4, ∀ j < 4, near 8 i j → |wheelForm Z S0 (ctrW 1 i) (ctrW 1 j) - (symm (bandUp 8 w1mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w1rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 1 i) (ctrW 1 j)| ≤
      (w1farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 4 → ℝ) :
    μw 1 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, wheelForm Z S0 (ctrW 1 i) (ctrW 1 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 1 i) (ctrW 1 j)) (fun _ _ => rfl) _
    (w1_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc2 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 4, ∀ j < 4, near 8 i j → |wheelForm Z S0 (ctrW 2 i) (ctrW 2 j) - (symm (bandUp 8 w2mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w2rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 2 i) (ctrW 2 j)| ≤
      (w2farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 4 → ℝ) :
    μw 2 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, wheelForm Z S0 (ctrW 2 i) (ctrW 2 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 2 i) (ctrW 2 j)) (fun _ _ => rfl) _
    (w2_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc3 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 4, ∀ j < 4, near 8 i j → |wheelForm Z S0 (ctrW 3 i) (ctrW 3 j) - (symm (bandUp 8 w3mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w3rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 3 i) (ctrW 3 j)| ≤
      (w3farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 4 → ℝ) :
    μw 3 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, wheelForm Z S0 (ctrW 3 i) (ctrW 3 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 3 i) (ctrW 3 j)) (fun _ _ => rfl) _
    (w3_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc4 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 5, ∀ j < 5, near 8 i j → |wheelForm Z S0 (ctrW 4 i) (ctrW 4 j) - (symm (bandUp 8 w4mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w4rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 4 i) (ctrW 4 j)| ≤
      (w4farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 5 → ℝ) :
    μw 4 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wheelForm Z S0 (ctrW 4 i) (ctrW 4 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 4 i) (ctrW 4 j)) (fun _ _ => rfl) _
    (w4_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc5 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 2, ∀ j < 2, near 8 i j → |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 2, ∑ j ∈ (range 2).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)| ≤
      (w5farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 2 → ℝ) :
    μw 5 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)) (fun _ _ => rfl) _
    (w5_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc6 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 5, ∀ j < 5, near 8 i j → |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)| ≤
      (w6farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 5 → ℝ) :
    μw 6 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)) (fun _ _ => rfl) _
    (w6_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc7 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 7 i) (ctrW 7 j) - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 7 i) (ctrW 7 j)| ≤
      (w7farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 7 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 7 i) (ctrW 7 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 7 i) (ctrW 7 j)) (fun _ _ => rfl) _
    (w7_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc8 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 13, ∀ j < 13, near 8 i j → |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 13, ∑ j ∈ (range 13).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)| ≤
      (w8farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 13 → ℝ) :
    μw 8 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 13, ∑ j : Fin 13, wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)) (fun _ _ => rfl) _
    (w8_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc9 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 9 i) (ctrW 9 j) - (symm (bandUp 8 w9mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w9rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 9 i) (ctrW 9 j)| ≤
      (w9farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 9 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 9 i) (ctrW 9 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 9 i) (ctrW 9 j)) (fun _ _ => rfl) _
    (w9_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc10 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 5, ∀ j < 5, near 8 i j → |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)| ≤
      (w10farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 5 → ℝ) :
    μw 10 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)) (fun _ _ => rfl) _
    (w10_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc11 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)| ≤
      (w11farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 11 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)) (fun _ _ => rfl) _
    (w11_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc12 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 25, ∀ j < 25, near 8 i j → |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 25, ∑ j ∈ (range 25).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)| ≤
      (w12farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 25 → ℝ) :
    μw 12 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 25, ∑ j : Fin 25, wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)) (fun _ _ => rfl) _
    (w12_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc13 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 7, ∀ j < 7, near 8 i j → |wheelForm Z S0 (ctrW 13 i) (ctrW 13 j) - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 13 i) (ctrW 13 j)| ≤
      (w13farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 7 → ℝ) :
    μw 13 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 7, ∑ j : Fin 7, wheelForm Z S0 (ctrW 13 i) (ctrW 13 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 13 i) (ctrW 13 j)) (fun _ _ => rfl) _
    (w13_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc14 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 9, ∀ j < 9, near 8 i j → |wheelForm Z S0 (ctrW 14 i) (ctrW 14 j) - (symm (bandUp 8 w14mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w14rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 14 i) (ctrW 14 j)| ≤
      (w14farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 9 → ℝ) :
    μw 14 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 9, ∑ j : Fin 9, wheelForm Z S0 (ctrW 14 i) (ctrW 14 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 14 i) (ctrW 14 j)) (fun _ _ => rfl) _
    (w14_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc15 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)| ≤
      (w15farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 15 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)) (fun _ _ => rfl) _
    (w15_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc16 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)| ≤
      (w16farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 16 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)) (fun _ _ => rfl) _
    (w16_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc17 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 14, ∀ j < 14, near 8 i j → |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 14, ∑ j ∈ (range 14).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)| ≤
      (w17farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 14 → ℝ) :
    μw 17 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 14, ∑ j : Fin 14, wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)) (fun _ _ => rfl) _
    (w17_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc18 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 3, ∀ j < 3, near 8 i j → |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)| ≤
      (w18farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 3 → ℝ) :
    μw 18 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)) (fun _ _ => rfl) _
    (w18_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc19 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 19 i) (ctrW 19 j) - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 19 i) (ctrW 19 j)| ≤
      (w19farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 19 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 19 i) (ctrW 19 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 19 i) (ctrW 19 j)) (fun _ _ => rfl) _
    (w19_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc20 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 20 i) (ctrW 20 j) - (symm (bandUp 8 w20mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w20rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 20 i) (ctrW 20 j)| ≤
      (w20farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 20 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 20 i) (ctrW 20 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 20 i) (ctrW 20 j)) (fun _ _ => rfl) _
    (w20_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc21 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 11, ∀ j < 11, near 8 i j → |wheelForm Z S0 (ctrW 21 i) (ctrW 21 j) - (symm (bandUp 8 w21mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w21rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 21 i) (ctrW 21 j)| ≤
      (w21farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 11 → ℝ) :
    μw 21 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 11, ∑ j : Fin 11, wheelForm Z S0 (ctrW 21 i) (ctrW 21 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 21 i) (ctrW 21 j)) (fun _ _ => rfl) _
    (w21_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc22 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 22 i) (ctrW 22 j) - (symm (bandUp 8 w22mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w22rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 22 i) (ctrW 22 j)| ≤
      (w22farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 22 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 22 i) (ctrW 22 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 22 i) (ctrW 22 j)) (fun _ _ => rfl) _
    (w22_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc23 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 5, ∀ j < 5, near 8 i j → |wheelForm Z S0 (ctrW 23 i) (ctrW 23 j) - (symm (bandUp 8 w23mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w23rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 23 i) (ctrW 23 j)| ≤
      (w23farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 5 → ℝ) :
    μw 23 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wheelForm Z S0 (ctrW 23 i) (ctrW 23 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 23 i) (ctrW 23 j)) (fun _ _ => rfl) _
    (w23_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc24 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 18, ∀ j < 18, near 8 i j → |wheelForm Z S0 (ctrW 24 i) (ctrW 24 j) - (symm (bandUp 8 w24mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w24rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 24 i) (ctrW 24 j)| ≤
      (w24farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 18 → ℝ) :
    μw 24 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 18, ∑ j : Fin 18, wheelForm Z S0 (ctrW 24 i) (ctrW 24 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 24 i) (ctrW 24 j)) (fun _ _ => rfl) _
    (w24_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc25 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 25 i) (ctrW 25 j) - (symm (bandUp 8 w25mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w25rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 25 i) (ctrW 25 j)| ≤
      (w25farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 25 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 25 i) (ctrW 25 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 25 i) (ctrW 25 j)) (fun _ _ => rfl) _
    (w25_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc26 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 11, ∀ j < 11, near 8 i j → |wheelForm Z S0 (ctrW 26 i) (ctrW 26 j) - (symm (bandUp 8 w26mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w26rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 26 i) (ctrW 26 j)| ≤
      (w26farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 11 → ℝ) :
    μw 26 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 11, ∑ j : Fin 11, wheelForm Z S0 (ctrW 26 i) (ctrW 26 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 26 i) (ctrW 26 j)) (fun _ _ => rfl) _
    (w26_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc27 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 31, ∀ j < 31, near 8 i j → |wheelForm Z S0 (ctrW 27 i) (ctrW 27 j) - (symm (bandUp 8 w27mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w27rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 31, ∑ j ∈ (range 31).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 27 i) (ctrW 27 j)| ≤
      (w27farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 31 → ℝ) :
    μw 27 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 31, ∑ j : Fin 31, wheelForm Z S0 (ctrW 27 i) (ctrW 27 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 27 i) (ctrW 27 j)) (fun _ _ => rfl) _
    (w27_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc28 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 28 i) (ctrW 28 j) - (symm (bandUp 8 w28mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w28rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 28 i) (ctrW 28 j)| ≤
      (w28farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 28 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 28 i) (ctrW 28 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 28 i) (ctrW 28 j)) (fun _ _ => rfl) _
    (w28_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc29 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 32, ∀ j < 32, near 8 i j → |wheelForm Z S0 (ctrW 29 i) (ctrW 29 j) - (symm (bandUp 8 w29mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w29rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 32, ∑ j ∈ (range 32).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 29 i) (ctrW 29 j)| ≤
      (w29farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 32 → ℝ) :
    μw 29 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 32, ∑ j : Fin 32, wheelForm Z S0 (ctrW 29 i) (ctrW 29 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 29 i) (ctrW 29 j)) (fun _ _ => rfl) _
    (w29_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc30 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 26, ∀ j < 26, near 8 i j → |wheelForm Z S0 (ctrW 30 i) (ctrW 30 j) - (symm (bandUp 8 w30mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w30rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 26, ∑ j ∈ (range 26).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 30 i) (ctrW 30 j)| ≤
      (w30farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 26 → ℝ) :
    μw 30 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 26, ∑ j : Fin 26, wheelForm Z S0 (ctrW 30 i) (ctrW 30 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 30 i) (ctrW 30 j)) (fun _ _ => rfl) _
    (w30_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc31 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 1, ∀ j < 1, near 8 i j → |wheelForm Z S0 (ctrW 31 i) (ctrW 31 j) - (symm (bandUp 8 w31mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w31rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 31 i) (ctrW 31 j)| ≤
      (w31farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 1 → ℝ) :
    μw 31 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1, wheelForm Z S0 (ctrW 31 i) (ctrW 31 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 31 i) (ctrW 31 j)) (fun _ _ => rfl) _
    (w31_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc32 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 32 i) (ctrW 32 j) - (symm (bandUp 8 w32mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w32rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 32 i) (ctrW 32 j)| ≤
      (w32farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 32 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 32 i) (ctrW 32 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 32 i) (ctrW 32 j)) (fun _ _ => rfl) _
    (w32_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc33 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 13, ∀ j < 13, near 8 i j → |wheelForm Z S0 (ctrW 33 i) (ctrW 33 j) - (symm (bandUp 8 w33mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w33rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 13, ∑ j ∈ (range 13).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 33 i) (ctrW 33 j)| ≤
      (w33farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 13 → ℝ) :
    μw 33 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 13, ∑ j : Fin 13, wheelForm Z S0 (ctrW 33 i) (ctrW 33 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 33 i) (ctrW 33 j)) (fun _ _ => rfl) _
    (w33_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc34 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 1, ∀ j < 1, near 8 i j → |wheelForm Z S0 (ctrW 34 i) (ctrW 34 j) - (symm (bandUp 8 w34mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w34rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 34 i) (ctrW 34 j)| ≤
      (w34farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 1 → ℝ) :
    μw 34 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1, wheelForm Z S0 (ctrW 34 i) (ctrW 34 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 34 i) (ctrW 34 j)) (fun _ _ => rfl) _
    (w34_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc35 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 34, ∀ j < 34, near 8 i j → |wheelForm Z S0 (ctrW 35 i) (ctrW 35 j) - (symm (bandUp 8 w35mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w35rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 34, ∑ j ∈ (range 34).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 35 i) (ctrW 35 j)| ≤
      (w35farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 34 → ℝ) :
    μw 35 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 34, ∑ j : Fin 34, wheelForm Z S0 (ctrW 35 i) (ctrW 35 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 35 i) (ctrW 35 j)) (fun _ _ => rfl) _
    (w35_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc36 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 13, ∀ j < 13, near 8 i j → |wheelForm Z S0 (ctrW 36 i) (ctrW 36 j) - (symm (bandUp 8 w36mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w36rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 13, ∑ j ∈ (range 13).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 36 i) (ctrW 36 j)| ≤
      (w36farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 13 → ℝ) :
    μw 36 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 13, ∑ j : Fin 13, wheelForm Z S0 (ctrW 36 i) (ctrW 36 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 36 i) (ctrW 36 j)) (fun _ _ => rfl) _
    (w36_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc37 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 7, ∀ j < 7, near 8 i j → |wheelForm Z S0 (ctrW 37 i) (ctrW 37 j) - (symm (bandUp 8 w37mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w37rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 37 i) (ctrW 37 j)| ≤
      (w37farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 7 → ℝ) :
    μw 37 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 7, ∑ j : Fin 7, wheelForm Z S0 (ctrW 37 i) (ctrW 37 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 37 i) (ctrW 37 j)) (fun _ _ => rfl) _
    (w37_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc38 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 17, ∀ j < 17, near 8 i j → |wheelForm Z S0 (ctrW 38 i) (ctrW 38 j) - (symm (bandUp 8 w38mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w38rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 17, ∑ j ∈ (range 17).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 38 i) (ctrW 38 j)| ≤
      (w38farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 17 → ℝ) :
    μw 38 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 17, ∑ j : Fin 17, wheelForm Z S0 (ctrW 38 i) (ctrW 38 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 38 i) (ctrW 38 j)) (fun _ _ => rfl) _
    (w38_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc39 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 7, ∀ j < 7, near 8 i j → |wheelForm Z S0 (ctrW 39 i) (ctrW 39 j) - (symm (bandUp 8 w39mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w39rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 39 i) (ctrW 39 j)| ≤
      (w39farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 7 → ℝ) :
    μw 39 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 7, ∑ j : Fin 7, wheelForm Z S0 (ctrW 39 i) (ctrW 39 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 39 i) (ctrW 39 j)) (fun _ _ => rfl) _
    (w39_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem gap : ∀ w : Fin 40, (mucNum : ℝ) / 2 ^ 64 ≤ μw w - r w := by
  intro w; fin_cases w <;> norm_num [μw, r, rNums, mucNum, w0Mu, w1Mu, w2Mu, w3Mu, w4Mu, w5Mu, w6Mu, w7Mu, w8Mu, w9Mu, w10Mu, w11Mu, w12Mu, w13Mu, w14Mu, w15Mu, w16Mu, w17Mu, w18Mu, w19Mu, w20Mu, w21Mu, w22Mu, w23Mu, w24Mu, w25Mu, w26Mu, w27Mu, w28Mu, w29Mu, w30Mu, w31Mu, w32Mu, w33Mu, w34Mu, w35Mu, w36Mu, w37Mu, w38Mu, w39Mu]

theorem mbT_0 : mbT (⟨0, by decide⟩ : Fin 40) = w0mbT := rfl
theorem rbT_0 : rbT (⟨0, by decide⟩ : Fin 40) = w0rbT := rfl
theorem farT_0 : farT (⟨0, by decide⟩ : Fin 40) = w0farT := rfl
theorem mbT_1 : mbT (⟨1, by decide⟩ : Fin 40) = w1mbT := rfl
theorem rbT_1 : rbT (⟨1, by decide⟩ : Fin 40) = w1rbT := rfl
theorem farT_1 : farT (⟨1, by decide⟩ : Fin 40) = w1farT := rfl
theorem mbT_2 : mbT (⟨2, by decide⟩ : Fin 40) = w2mbT := rfl
theorem rbT_2 : rbT (⟨2, by decide⟩ : Fin 40) = w2rbT := rfl
theorem farT_2 : farT (⟨2, by decide⟩ : Fin 40) = w2farT := rfl
theorem mbT_3 : mbT (⟨3, by decide⟩ : Fin 40) = w3mbT := rfl
theorem rbT_3 : rbT (⟨3, by decide⟩ : Fin 40) = w3rbT := rfl
theorem farT_3 : farT (⟨3, by decide⟩ : Fin 40) = w3farT := rfl
theorem mbT_4 : mbT (⟨4, by decide⟩ : Fin 40) = w4mbT := rfl
theorem rbT_4 : rbT (⟨4, by decide⟩ : Fin 40) = w4rbT := rfl
theorem farT_4 : farT (⟨4, by decide⟩ : Fin 40) = w4farT := rfl
theorem mbT_5 : mbT (⟨5, by decide⟩ : Fin 40) = w5mbT := rfl
theorem rbT_5 : rbT (⟨5, by decide⟩ : Fin 40) = w5rbT := rfl
theorem farT_5 : farT (⟨5, by decide⟩ : Fin 40) = w5farT := rfl
theorem mbT_6 : mbT (⟨6, by decide⟩ : Fin 40) = w6mbT := rfl
theorem rbT_6 : rbT (⟨6, by decide⟩ : Fin 40) = w6rbT := rfl
theorem farT_6 : farT (⟨6, by decide⟩ : Fin 40) = w6farT := rfl
theorem mbT_7 : mbT (⟨7, by decide⟩ : Fin 40) = w7mbT := rfl
theorem rbT_7 : rbT (⟨7, by decide⟩ : Fin 40) = w7rbT := rfl
theorem farT_7 : farT (⟨7, by decide⟩ : Fin 40) = w7farT := rfl
theorem mbT_8 : mbT (⟨8, by decide⟩ : Fin 40) = w8mbT := rfl
theorem rbT_8 : rbT (⟨8, by decide⟩ : Fin 40) = w8rbT := rfl
theorem farT_8 : farT (⟨8, by decide⟩ : Fin 40) = w8farT := rfl
theorem mbT_9 : mbT (⟨9, by decide⟩ : Fin 40) = w9mbT := rfl
theorem rbT_9 : rbT (⟨9, by decide⟩ : Fin 40) = w9rbT := rfl
theorem farT_9 : farT (⟨9, by decide⟩ : Fin 40) = w9farT := rfl
theorem mbT_10 : mbT (⟨10, by decide⟩ : Fin 40) = w10mbT := rfl
theorem rbT_10 : rbT (⟨10, by decide⟩ : Fin 40) = w10rbT := rfl
theorem farT_10 : farT (⟨10, by decide⟩ : Fin 40) = w10farT := rfl
theorem mbT_11 : mbT (⟨11, by decide⟩ : Fin 40) = w11mbT := rfl
theorem rbT_11 : rbT (⟨11, by decide⟩ : Fin 40) = w11rbT := rfl
theorem farT_11 : farT (⟨11, by decide⟩ : Fin 40) = w11farT := rfl
theorem mbT_12 : mbT (⟨12, by decide⟩ : Fin 40) = w12mbT := rfl
theorem rbT_12 : rbT (⟨12, by decide⟩ : Fin 40) = w12rbT := rfl
theorem farT_12 : farT (⟨12, by decide⟩ : Fin 40) = w12farT := rfl
theorem mbT_13 : mbT (⟨13, by decide⟩ : Fin 40) = w13mbT := rfl
theorem rbT_13 : rbT (⟨13, by decide⟩ : Fin 40) = w13rbT := rfl
theorem farT_13 : farT (⟨13, by decide⟩ : Fin 40) = w13farT := rfl
theorem mbT_14 : mbT (⟨14, by decide⟩ : Fin 40) = w14mbT := rfl
theorem rbT_14 : rbT (⟨14, by decide⟩ : Fin 40) = w14rbT := rfl
theorem farT_14 : farT (⟨14, by decide⟩ : Fin 40) = w14farT := rfl
theorem mbT_15 : mbT (⟨15, by decide⟩ : Fin 40) = w15mbT := rfl
theorem rbT_15 : rbT (⟨15, by decide⟩ : Fin 40) = w15rbT := rfl
theorem farT_15 : farT (⟨15, by decide⟩ : Fin 40) = w15farT := rfl
theorem mbT_16 : mbT (⟨16, by decide⟩ : Fin 40) = w16mbT := rfl
theorem rbT_16 : rbT (⟨16, by decide⟩ : Fin 40) = w16rbT := rfl
theorem farT_16 : farT (⟨16, by decide⟩ : Fin 40) = w16farT := rfl
theorem mbT_17 : mbT (⟨17, by decide⟩ : Fin 40) = w17mbT := rfl
theorem rbT_17 : rbT (⟨17, by decide⟩ : Fin 40) = w17rbT := rfl
theorem farT_17 : farT (⟨17, by decide⟩ : Fin 40) = w17farT := rfl
theorem mbT_18 : mbT (⟨18, by decide⟩ : Fin 40) = w18mbT := rfl
theorem rbT_18 : rbT (⟨18, by decide⟩ : Fin 40) = w18rbT := rfl
theorem farT_18 : farT (⟨18, by decide⟩ : Fin 40) = w18farT := rfl
theorem mbT_19 : mbT (⟨19, by decide⟩ : Fin 40) = w19mbT := rfl
theorem rbT_19 : rbT (⟨19, by decide⟩ : Fin 40) = w19rbT := rfl
theorem farT_19 : farT (⟨19, by decide⟩ : Fin 40) = w19farT := rfl
theorem mbT_20 : mbT (⟨20, by decide⟩ : Fin 40) = w20mbT := rfl
theorem rbT_20 : rbT (⟨20, by decide⟩ : Fin 40) = w20rbT := rfl
theorem farT_20 : farT (⟨20, by decide⟩ : Fin 40) = w20farT := rfl
theorem mbT_21 : mbT (⟨21, by decide⟩ : Fin 40) = w21mbT := rfl
theorem rbT_21 : rbT (⟨21, by decide⟩ : Fin 40) = w21rbT := rfl
theorem farT_21 : farT (⟨21, by decide⟩ : Fin 40) = w21farT := rfl
theorem mbT_22 : mbT (⟨22, by decide⟩ : Fin 40) = w22mbT := rfl
theorem rbT_22 : rbT (⟨22, by decide⟩ : Fin 40) = w22rbT := rfl
theorem farT_22 : farT (⟨22, by decide⟩ : Fin 40) = w22farT := rfl
theorem mbT_23 : mbT (⟨23, by decide⟩ : Fin 40) = w23mbT := rfl
theorem rbT_23 : rbT (⟨23, by decide⟩ : Fin 40) = w23rbT := rfl
theorem farT_23 : farT (⟨23, by decide⟩ : Fin 40) = w23farT := rfl
theorem mbT_24 : mbT (⟨24, by decide⟩ : Fin 40) = w24mbT := rfl
theorem rbT_24 : rbT (⟨24, by decide⟩ : Fin 40) = w24rbT := rfl
theorem farT_24 : farT (⟨24, by decide⟩ : Fin 40) = w24farT := rfl
theorem mbT_25 : mbT (⟨25, by decide⟩ : Fin 40) = w25mbT := rfl
theorem rbT_25 : rbT (⟨25, by decide⟩ : Fin 40) = w25rbT := rfl
theorem farT_25 : farT (⟨25, by decide⟩ : Fin 40) = w25farT := rfl
theorem mbT_26 : mbT (⟨26, by decide⟩ : Fin 40) = w26mbT := rfl
theorem rbT_26 : rbT (⟨26, by decide⟩ : Fin 40) = w26rbT := rfl
theorem farT_26 : farT (⟨26, by decide⟩ : Fin 40) = w26farT := rfl
theorem mbT_27 : mbT (⟨27, by decide⟩ : Fin 40) = w27mbT := rfl
theorem rbT_27 : rbT (⟨27, by decide⟩ : Fin 40) = w27rbT := rfl
theorem farT_27 : farT (⟨27, by decide⟩ : Fin 40) = w27farT := rfl
theorem mbT_28 : mbT (⟨28, by decide⟩ : Fin 40) = w28mbT := rfl
theorem rbT_28 : rbT (⟨28, by decide⟩ : Fin 40) = w28rbT := rfl
theorem farT_28 : farT (⟨28, by decide⟩ : Fin 40) = w28farT := rfl
theorem mbT_29 : mbT (⟨29, by decide⟩ : Fin 40) = w29mbT := rfl
theorem rbT_29 : rbT (⟨29, by decide⟩ : Fin 40) = w29rbT := rfl
theorem farT_29 : farT (⟨29, by decide⟩ : Fin 40) = w29farT := rfl
theorem mbT_30 : mbT (⟨30, by decide⟩ : Fin 40) = w30mbT := rfl
theorem rbT_30 : rbT (⟨30, by decide⟩ : Fin 40) = w30rbT := rfl
theorem farT_30 : farT (⟨30, by decide⟩ : Fin 40) = w30farT := rfl
theorem mbT_31 : mbT (⟨31, by decide⟩ : Fin 40) = w31mbT := rfl
theorem rbT_31 : rbT (⟨31, by decide⟩ : Fin 40) = w31rbT := rfl
theorem farT_31 : farT (⟨31, by decide⟩ : Fin 40) = w31farT := rfl
theorem mbT_32 : mbT (⟨32, by decide⟩ : Fin 40) = w32mbT := rfl
theorem rbT_32 : rbT (⟨32, by decide⟩ : Fin 40) = w32rbT := rfl
theorem farT_32 : farT (⟨32, by decide⟩ : Fin 40) = w32farT := rfl
theorem mbT_33 : mbT (⟨33, by decide⟩ : Fin 40) = w33mbT := rfl
theorem rbT_33 : rbT (⟨33, by decide⟩ : Fin 40) = w33rbT := rfl
theorem farT_33 : farT (⟨33, by decide⟩ : Fin 40) = w33farT := rfl
theorem mbT_34 : mbT (⟨34, by decide⟩ : Fin 40) = w34mbT := rfl
theorem rbT_34 : rbT (⟨34, by decide⟩ : Fin 40) = w34rbT := rfl
theorem farT_34 : farT (⟨34, by decide⟩ : Fin 40) = w34farT := rfl
theorem mbT_35 : mbT (⟨35, by decide⟩ : Fin 40) = w35mbT := rfl
theorem rbT_35 : rbT (⟨35, by decide⟩ : Fin 40) = w35rbT := rfl
theorem farT_35 : farT (⟨35, by decide⟩ : Fin 40) = w35farT := rfl
theorem mbT_36 : mbT (⟨36, by decide⟩ : Fin 40) = w36mbT := rfl
theorem rbT_36 : rbT (⟨36, by decide⟩ : Fin 40) = w36rbT := rfl
theorem farT_36 : farT (⟨36, by decide⟩ : Fin 40) = w36farT := rfl
theorem mbT_37 : mbT (⟨37, by decide⟩ : Fin 40) = w37mbT := rfl
theorem rbT_37 : rbT (⟨37, by decide⟩ : Fin 40) = w37rbT := rfl
theorem farT_37 : farT (⟨37, by decide⟩ : Fin 40) = w37farT := rfl
theorem mbT_38 : mbT (⟨38, by decide⟩ : Fin 40) = w38mbT := rfl
theorem rbT_38 : rbT (⟨38, by decide⟩ : Fin 40) = w38rbT := rfl
theorem farT_38 : farT (⟨38, by decide⟩ : Fin 40) = w38farT := rfl
theorem mbT_39 : mbT (⟨39, by decide⟩ : Fin 40) = w39mbT := rfl
theorem rbT_39 : rbT (⟨39, by decide⟩ : Fin 40) = w39rbT := rfl
theorem farT_39 : farT (⟨39, by decide⟩ : Fin 40) = w39farT := rfl

attribute [local irreducible] Topimatic.GramCertificate.wheelForm Topimatic.GramCertificate.RowTree.get2
  Topimatic.GramCertificate.symm Topimatic.GramCertificate.bandUp Topimatic.GramCertificate.near ctrW S0

/-- **§ 7.4, S = 0.42578125, X = 1000000: `W ⪰ μ_c I` on the 408 wheels**, under the boxes of the windows
and the cross row sums. Each window is certified by T12; the gluing is `windows_by_margin` (T12_15). -/
theorem margin_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ w : Fin 40, ∀ i < nw w, ∀ j < nw w, near 8 i j →
      |wheelForm Z S0 (ctrW w i) (ctrW w j) - (symm (bandUp 8 (mbT w).get2) i j : ℝ) / 2 ^ 64| ≤
        |(symm (bandUp 8 (rbT w).get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ w : Fin 40, ∀ i < nw w, ∑ j ∈ (range (nw w)).filter (fun j => ¬ near 8 i j),
      |wheelForm Z S0 (ctrW w i) (ctrW w j)| ≤ ((farT w).get2 i 0 : ℝ) / 2 ^ 64)
    (hr : ∀ p : (Σ w, Fin (nw w)), ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1),
      |wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2)| ≤ r p.1)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    (mucNum : ℝ) / 2 ^ 64 * ∑ p, x p ^ 2 ≤
      ∑ p : (Σ w, Fin (nw w)), ∑ q : (Σ w, Fin (nw w)), wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2) * x p * x q := by
  refine gram_windows_by_margin nw (fun p q => wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2))
    (fun p q => wheelForm_symm Z _ _ _) μw r _ ?_ hr gap x
  intro w; fin_cases w
  · have hWw := hW (⟨0, by decide⟩ : Fin 40)
    have hFw := hF (⟨0, by decide⟩ : Fin 40)
    simp only [mbT_0, rbT_0] at hWw
    simp only [farT_0] at hFw
    exact loc0 Z hWw hFw
  · have hWw := hW (⟨1, by decide⟩ : Fin 40)
    have hFw := hF (⟨1, by decide⟩ : Fin 40)
    simp only [mbT_1, rbT_1] at hWw
    simp only [farT_1] at hFw
    exact loc1 Z hWw hFw
  · have hWw := hW (⟨2, by decide⟩ : Fin 40)
    have hFw := hF (⟨2, by decide⟩ : Fin 40)
    simp only [mbT_2, rbT_2] at hWw
    simp only [farT_2] at hFw
    exact loc2 Z hWw hFw
  · have hWw := hW (⟨3, by decide⟩ : Fin 40)
    have hFw := hF (⟨3, by decide⟩ : Fin 40)
    simp only [mbT_3, rbT_3] at hWw
    simp only [farT_3] at hFw
    exact loc3 Z hWw hFw
  · have hWw := hW (⟨4, by decide⟩ : Fin 40)
    have hFw := hF (⟨4, by decide⟩ : Fin 40)
    simp only [mbT_4, rbT_4] at hWw
    simp only [farT_4] at hFw
    exact loc4 Z hWw hFw
  · have hWw := hW (⟨5, by decide⟩ : Fin 40)
    have hFw := hF (⟨5, by decide⟩ : Fin 40)
    simp only [mbT_5, rbT_5] at hWw
    simp only [farT_5] at hFw
    exact loc5 Z hWw hFw
  · have hWw := hW (⟨6, by decide⟩ : Fin 40)
    have hFw := hF (⟨6, by decide⟩ : Fin 40)
    simp only [mbT_6, rbT_6] at hWw
    simp only [farT_6] at hFw
    exact loc6 Z hWw hFw
  · have hWw := hW (⟨7, by decide⟩ : Fin 40)
    have hFw := hF (⟨7, by decide⟩ : Fin 40)
    simp only [mbT_7, rbT_7] at hWw
    simp only [farT_7] at hFw
    exact loc7 Z hWw hFw
  · have hWw := hW (⟨8, by decide⟩ : Fin 40)
    have hFw := hF (⟨8, by decide⟩ : Fin 40)
    simp only [mbT_8, rbT_8] at hWw
    simp only [farT_8] at hFw
    exact loc8 Z hWw hFw
  · have hWw := hW (⟨9, by decide⟩ : Fin 40)
    have hFw := hF (⟨9, by decide⟩ : Fin 40)
    simp only [mbT_9, rbT_9] at hWw
    simp only [farT_9] at hFw
    exact loc9 Z hWw hFw
  · have hWw := hW (⟨10, by decide⟩ : Fin 40)
    have hFw := hF (⟨10, by decide⟩ : Fin 40)
    simp only [mbT_10, rbT_10] at hWw
    simp only [farT_10] at hFw
    exact loc10 Z hWw hFw
  · have hWw := hW (⟨11, by decide⟩ : Fin 40)
    have hFw := hF (⟨11, by decide⟩ : Fin 40)
    simp only [mbT_11, rbT_11] at hWw
    simp only [farT_11] at hFw
    exact loc11 Z hWw hFw
  · have hWw := hW (⟨12, by decide⟩ : Fin 40)
    have hFw := hF (⟨12, by decide⟩ : Fin 40)
    simp only [mbT_12, rbT_12] at hWw
    simp only [farT_12] at hFw
    exact loc12 Z hWw hFw
  · have hWw := hW (⟨13, by decide⟩ : Fin 40)
    have hFw := hF (⟨13, by decide⟩ : Fin 40)
    simp only [mbT_13, rbT_13] at hWw
    simp only [farT_13] at hFw
    exact loc13 Z hWw hFw
  · have hWw := hW (⟨14, by decide⟩ : Fin 40)
    have hFw := hF (⟨14, by decide⟩ : Fin 40)
    simp only [mbT_14, rbT_14] at hWw
    simp only [farT_14] at hFw
    exact loc14 Z hWw hFw
  · have hWw := hW (⟨15, by decide⟩ : Fin 40)
    have hFw := hF (⟨15, by decide⟩ : Fin 40)
    simp only [mbT_15, rbT_15] at hWw
    simp only [farT_15] at hFw
    exact loc15 Z hWw hFw
  · have hWw := hW (⟨16, by decide⟩ : Fin 40)
    have hFw := hF (⟨16, by decide⟩ : Fin 40)
    simp only [mbT_16, rbT_16] at hWw
    simp only [farT_16] at hFw
    exact loc16 Z hWw hFw
  · have hWw := hW (⟨17, by decide⟩ : Fin 40)
    have hFw := hF (⟨17, by decide⟩ : Fin 40)
    simp only [mbT_17, rbT_17] at hWw
    simp only [farT_17] at hFw
    exact loc17 Z hWw hFw
  · have hWw := hW (⟨18, by decide⟩ : Fin 40)
    have hFw := hF (⟨18, by decide⟩ : Fin 40)
    simp only [mbT_18, rbT_18] at hWw
    simp only [farT_18] at hFw
    exact loc18 Z hWw hFw
  · have hWw := hW (⟨19, by decide⟩ : Fin 40)
    have hFw := hF (⟨19, by decide⟩ : Fin 40)
    simp only [mbT_19, rbT_19] at hWw
    simp only [farT_19] at hFw
    exact loc19 Z hWw hFw
  · have hWw := hW (⟨20, by decide⟩ : Fin 40)
    have hFw := hF (⟨20, by decide⟩ : Fin 40)
    simp only [mbT_20, rbT_20] at hWw
    simp only [farT_20] at hFw
    exact loc20 Z hWw hFw
  · have hWw := hW (⟨21, by decide⟩ : Fin 40)
    have hFw := hF (⟨21, by decide⟩ : Fin 40)
    simp only [mbT_21, rbT_21] at hWw
    simp only [farT_21] at hFw
    exact loc21 Z hWw hFw
  · have hWw := hW (⟨22, by decide⟩ : Fin 40)
    have hFw := hF (⟨22, by decide⟩ : Fin 40)
    simp only [mbT_22, rbT_22] at hWw
    simp only [farT_22] at hFw
    exact loc22 Z hWw hFw
  · have hWw := hW (⟨23, by decide⟩ : Fin 40)
    have hFw := hF (⟨23, by decide⟩ : Fin 40)
    simp only [mbT_23, rbT_23] at hWw
    simp only [farT_23] at hFw
    exact loc23 Z hWw hFw
  · have hWw := hW (⟨24, by decide⟩ : Fin 40)
    have hFw := hF (⟨24, by decide⟩ : Fin 40)
    simp only [mbT_24, rbT_24] at hWw
    simp only [farT_24] at hFw
    exact loc24 Z hWw hFw
  · have hWw := hW (⟨25, by decide⟩ : Fin 40)
    have hFw := hF (⟨25, by decide⟩ : Fin 40)
    simp only [mbT_25, rbT_25] at hWw
    simp only [farT_25] at hFw
    exact loc25 Z hWw hFw
  · have hWw := hW (⟨26, by decide⟩ : Fin 40)
    have hFw := hF (⟨26, by decide⟩ : Fin 40)
    simp only [mbT_26, rbT_26] at hWw
    simp only [farT_26] at hFw
    exact loc26 Z hWw hFw
  · have hWw := hW (⟨27, by decide⟩ : Fin 40)
    have hFw := hF (⟨27, by decide⟩ : Fin 40)
    simp only [mbT_27, rbT_27] at hWw
    simp only [farT_27] at hFw
    exact loc27 Z hWw hFw
  · have hWw := hW (⟨28, by decide⟩ : Fin 40)
    have hFw := hF (⟨28, by decide⟩ : Fin 40)
    simp only [mbT_28, rbT_28] at hWw
    simp only [farT_28] at hFw
    exact loc28 Z hWw hFw
  · have hWw := hW (⟨29, by decide⟩ : Fin 40)
    have hFw := hF (⟨29, by decide⟩ : Fin 40)
    simp only [mbT_29, rbT_29] at hWw
    simp only [farT_29] at hFw
    exact loc29 Z hWw hFw
  · have hWw := hW (⟨30, by decide⟩ : Fin 40)
    have hFw := hF (⟨30, by decide⟩ : Fin 40)
    simp only [mbT_30, rbT_30] at hWw
    simp only [farT_30] at hFw
    exact loc30 Z hWw hFw
  · have hWw := hW (⟨31, by decide⟩ : Fin 40)
    have hFw := hF (⟨31, by decide⟩ : Fin 40)
    simp only [mbT_31, rbT_31] at hWw
    simp only [farT_31] at hFw
    exact loc31 Z hWw hFw
  · have hWw := hW (⟨32, by decide⟩ : Fin 40)
    have hFw := hF (⟨32, by decide⟩ : Fin 40)
    simp only [mbT_32, rbT_32] at hWw
    simp only [farT_32] at hFw
    exact loc32 Z hWw hFw
  · have hWw := hW (⟨33, by decide⟩ : Fin 40)
    have hFw := hF (⟨33, by decide⟩ : Fin 40)
    simp only [mbT_33, rbT_33] at hWw
    simp only [farT_33] at hFw
    exact loc33 Z hWw hFw
  · have hWw := hW (⟨34, by decide⟩ : Fin 40)
    have hFw := hF (⟨34, by decide⟩ : Fin 40)
    simp only [mbT_34, rbT_34] at hWw
    simp only [farT_34] at hFw
    exact loc34 Z hWw hFw
  · have hWw := hW (⟨35, by decide⟩ : Fin 40)
    have hFw := hF (⟨35, by decide⟩ : Fin 40)
    simp only [mbT_35, rbT_35] at hWw
    simp only [farT_35] at hFw
    exact loc35 Z hWw hFw
  · have hWw := hW (⟨36, by decide⟩ : Fin 40)
    have hFw := hF (⟨36, by decide⟩ : Fin 40)
    simp only [mbT_36, rbT_36] at hWw
    simp only [farT_36] at hFw
    exact loc36 Z hWw hFw
  · have hWw := hW (⟨37, by decide⟩ : Fin 40)
    have hFw := hF (⟨37, by decide⟩ : Fin 40)
    simp only [mbT_37, rbT_37] at hWw
    simp only [farT_37] at hFw
    exact loc37 Z hWw hFw
  · have hWw := hW (⟨38, by decide⟩ : Fin 40)
    have hFw := hF (⟨38, by decide⟩ : Fin 40)
    simp only [mbT_38, rbT_38] at hWw
    simp only [farT_38] at hFw
    exact loc38 Z hWw hFw
  · have hWw := hW (⟨39, by decide⟩ : Fin 40)
    have hFw := hF (⟨39, by decide⟩ : Fin 40)
    simp only [mbT_39, rbT_39] at hWw
    simp only [farT_39] at hFw
    exact loc39 Z hWw hFw

end Topimatic.WindowsByMargin_n1_0_42578125_1000000
