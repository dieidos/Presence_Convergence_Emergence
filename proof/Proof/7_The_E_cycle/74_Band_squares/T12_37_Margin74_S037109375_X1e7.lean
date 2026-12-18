/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.37109375, X = 10000000, 13 windows, 36 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_37109375_10000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [12809987514365760342, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .leaf w0mb_0
def w0rb_0 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .leaf w0rb_0
def w0cc_0 : List ℤ := [14908305223585]
def w0ccT : RowTree := .leaf w0cc_0
def w0far_0 : List ℤ := [0]
def w0farT : RowTree := .leaf w0far_0
def w0Sigma : ℤ := 12758239142533786133
def w0Mu : ℤ := 5123088811365361023
def w0C (k i : ℕ) : ℤ := w0ccT.get2 i (i - k)
theorem w0_check : gramBandCheck 1 64 48 8 8 w0mbT.get2 w0rbT.get2 (fun i => w0farT.get2 i 0) w0Sigma w0C w0Mu = true := by
  decide +kernel
theorem w0_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 1, ∀ j < 1, near 8 i j → |W i j - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w0farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w0Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 1, x i ^ 2 ≤ qform 1 W x :=
  (gramBand_blocks (by decide) (by decide) w0_check W hWs hnear hfar).2 x

def w1mb_0 : List ℤ := [20706573404877817908, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .leaf w1mb_0
def w1rb_0 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .leaf w1rb_0
def w1cc_0 : List ℤ := [23694162701763]
def w1ccT : RowTree := .leaf w1cc_0
def w1far_0 : List ℤ := [0]
def w1farT : RowTree := .leaf w1far_0
def w1Sigma : ℤ := 20575859174140725945
def w1Mu : ℤ := 12940708842972299923
def w1C (k i : ℕ) : ℤ := w1ccT.get2 i (i - k)
theorem w1_check : gramBandCheck 1 64 48 8 8 w1mbT.get2 w1rbT.get2 (fun i => w1farT.get2 i 0) w1Sigma w1C w1Mu = true := by
  decide +kernel
theorem w1_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 1, ∀ j < 1, near 8 i j → |W i j - (symm (bandUp 8 w1mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w1rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w1farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w1Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 1, x i ^ 2 ≤ qform 1 W x :=
  (gramBand_blocks (by decide) (by decide) w1_check W hWs hnear hfar).2 x

def w2mb_0 : List ℤ := [26185749221035695680, (-492765424272), 0, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [32573917330092346598, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.leaf w2mb_0) (.leaf w2mb_1)
def w2rb_0 : List ℤ := [7635150331168423937, 3397704654782465, 0, 0, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.leaf w2rb_0) (.leaf w2rb_1)
def w2cc_0 : List ℤ := [28224036302917]
def w2cc_1 : List ℤ := [168028477749967, (-74986133)]
def w2ccT : RowTree := .node (.leaf w2cc_0) (.leaf w2cc_1)
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2farT : RowTree := .node (.leaf w2far_0) (.leaf w2far_1)
def w2Sigma : ℤ := 26000277209183530682
def w2Mu : ℤ := 18361729173360297761
def w2C (k i : ℕ) : ℤ := w2ccT.get2 i (i - k)
theorem w2_check : gramBandCheck 2 64 48 8 8 w2mbT.get2 w2rbT.get2 (fun i => w2farT.get2 i 0) w2Sigma w2C w2Mu = true := by
  decide +kernel
theorem w2_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 2, ∀ j < 2, near 8 i j → |W i j - (symm (bandUp 8 w2mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w2rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 2, ∑ j ∈ (range 2).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w2farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w2Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 2, x i ^ 2 ≤ qform 2 W x :=
  (gramBand_blocks (by decide) (by decide) w2_check W hWs hnear hfar).2 x

def w3mb_0 : List ℤ := [29139818669932786299, 1350371877416, 832730814, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [29623485925734382372, 2016566152326748, 0, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [36427258906194798491, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.leaf w3mb_0) (.leaf w3mb_2)) (.leaf w3mb_1)
def w3rb_0 : List ℤ := [7635150331168423937, 17319084777537537, 215998911, 0, 0, 0, 0, 0]
def w3rb_1 : List ℤ := [7635150331168423937, 17902653728096257, 0, 0, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.leaf w3rb_0) (.leaf w3rb_2)) (.leaf w3rb_1)
def w3cc_0 : List ℤ := [30378851578745]
def w3cc_1 : List ℤ := [54067720107979, 190915810]
def w3cc_2 : List ℤ := [179498356647860, 160189585526, 117732]
def w3ccT : RowTree := .node (.node (.leaf w3cc_0) (.leaf w3cc_2)) (.leaf w3cc_1)
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.leaf w3far_0) (.leaf w3far_2)) (.leaf w3far_1)
def w3Sigma : ℤ := 28942847830903298583
def w3Mu : ℤ := 21272475761229226975
def w3C (k i : ℕ) : ℤ := w3ccT.get2 i (i - k)
theorem w3_check : gramBandCheck 3 64 48 8 8 w3mbT.get2 w3rbT.get2 (fun i => w3farT.get2 i 0) w3Sigma w3C w3Mu = true := by
  decide +kernel
theorem w3_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w3mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w3rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w3farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w3Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  (gramBand_blocks (by decide) (by decide) w3_check W hWs hnear hfar).2 x

def w4mb_0 : List ℤ := [30595663576794643038, 71159826239228, 12555025618, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [13145623314979455152, 44454660768019876, 0, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [36410738012258659203, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.leaf w4mb_0) (.leaf w4mb_2)) (.leaf w4mb_1)
def w4rb_0 : List ℤ := [7635150331168423937, 42144658515558401, 7352117905, 0, 0, 0, 0, 0]
def w4rb_1 : List ℤ := [7635150331168423937, 42922655602442241, 0, 0, 0, 0, 0, 0]
def w4rb_2 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.leaf w4rb_0) (.leaf w4rb_2)) (.leaf w4rb_1)
def w4cc_0 : List ℤ := [36257637739798]
def w4cc_1 : List ℤ := [15364845010320, 4214686140]
def w4cc_2 : List ℤ := [86707725645230, 6213252200788, 371807]
def w4ccT : RowTree := .node (.node (.leaf w4cc_0) (.leaf w4cc_2)) (.leaf w4cc_1)
def w4far_0 : List ℤ := [0]
def w4far_1 : List ℤ := [0]
def w4far_2 : List ℤ := [0]
def w4farT : RowTree := .node (.node (.leaf w4far_0) (.leaf w4far_2)) (.leaf w4far_1)
def w4Sigma : ℤ := 857909297842668510196531
def w4Mu : ℤ := 354744599990194875512695
def w4C (k i : ℕ) : ℤ := w4ccT.get2 i (i - k)
def w4Wt : List ℕ := [128, 256, 128]
def w4wt (i : ℕ) : ℕ := w4Wt.getD i 1
theorem w4_check : gramBandCheck 3 (64 + 2 * 8) 48 8 8 (scaleBand w4wt w4mbT.get2)
    (scaleBand w4wt w4rbT.get2) (scaleFar w4wt 256 (fun i => w4farT.get2 i 0)) w4Sigma w4C w4Mu = true := by decide +kernel
theorem w4_wt : ∀ i < 3, 0 < w4wt i ∧ w4wt i ≤ 256 := by decide +kernel
theorem w4_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w4mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w4rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w4farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w4Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  gramBand_scaled w4wt 256 (fun i hi => (w4_wt i hi).1) (fun i hi => (w4_wt i hi).2) (by decide)
    (by decide) (by decide) w4_check W hWs hnear hfar x

def w5mb_0 : List ℤ := [31116486783255314053, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .leaf w5mb_0
def w5rb_0 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .leaf w5rb_0
def w5cc_0 : List ℤ := [31757136540955]
def w5ccT : RowTree := .leaf w5cc_0
def w5far_0 : List ℤ := [0]
def w5farT : RowTree := .leaf w5far_0
def w5Sigma : ℤ := 30881673418734445528
def w5Mu : ℤ := 23246523087566021060
def w5C (k i : ℕ) : ℤ := w5ccT.get2 i (i - k)
theorem w5_check : gramBandCheck 1 64 48 8 8 w5mbT.get2 w5rbT.get2 (fun i => w5farT.get2 i 0) w5Sigma w5C w5Mu = true := by
  decide +kernel
theorem w5_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 1, ∀ j < 1, near 8 i j → |W i j - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w5farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w5Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 1, x i ^ 2 ≤ qform 1 W x :=
  (gramBand_blocks (by decide) (by decide) w5_check W hWs hnear hfar).2 x

def w6mb_0 : List ℤ := [36600459806147870325, 32437107803636094, 1308114164342, 23, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [32673013383365158640, 14247569722985076, 1499914555874, 8, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [36267229590840917684, 4457401716914268, 547814986630, 349, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [12874466111272299419, 183572341449671203, 615151172961, 510, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [13987512961169650626, 253042428950156877, 1049807441461, 490, 0, 0, 0, 0]
def w6mb_5 : List ℤ := [22953442677381776714, 230149861864571926, 487418724736, 0, 0, 0, 0, 0]
def w6mb_6 : List ℤ := [10300704266392688640, 131643637100139100, 0, 0, 0, 0, 0, 0]
def w6mb_7 : List ℤ := [17583565753243429615, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.leaf w6mb_0) (.leaf w6mb_4)) (.node (.leaf w6mb_2) (.leaf w6mb_6))) (.node (.node (.leaf w6mb_1) (.leaf w6mb_5)) (.node (.leaf w6mb_3) (.leaf w6mb_7)))
def w6rb_0 : List ℤ := [7635150331168423937, 107512965007147009, 305253933057, 181, 2, 2, 2, 2]
def w6rb_1 : List ℤ := [7635150331168423937, 108416477144547329, 315603328001, 195, 2, 2, 2, 0]
def w6rb_2 : List ℤ := [7635150331168423937, 109320347643281409, 326217823233, 209, 2, 2, 0, 0]
def w6rb_3 : List ℤ := [7635150331168423937, 110224556504907777, 337101835777, 225, 2, 0, 0, 0]
def w6rb_4 : List ℤ := [7635150331168423937, 111129083462549505, 348259807233, 242, 0, 0, 0, 0]
def w6rb_5 : List ℤ := [7635150331168423937, 112033909323071489, 359696207361, 0, 0, 0, 0, 0]
def w6rb_6 : List ℤ := [7635150331168423937, 112939014759120897, 0, 0, 0, 0, 0, 0]
def w6rb_7 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.leaf w6rb_0) (.leaf w6rb_4)) (.node (.leaf w6rb_2) (.leaf w6rb_6))) (.node (.node (.leaf w6rb_1) (.leaf w6rb_5)) (.node (.leaf w6rb_3) (.leaf w6rb_7)))
def w6cc_0 : List ℤ := [226610480853036]
def w6cc_1 : List ℤ := [206608609302726, 307325935440]
def w6cc_2 : List ℤ := [224499845148452, 148057155977, 12393750]
def w6cc_3 : List ℤ := [13094768479294, 42628760584, 15586736, 0]
def w6cc_4 : List ℤ := [40637467069283, 30098614397753, 5239079, 0, 0]
def w6cc_5 : List ℤ := [146714405884215, 13369075341551, 100860499, 0, 0, 0]
def w6cc_6 : List ℤ := [11683630429628, 4763605393986, 78447930, 0, 0, 0, 0]
def w6cc_7 : List ℤ := [96123624669938, 34215311276913, 7132906, 0, 0, 0, 0, 0]
def w6ccT : RowTree := .node (.node (.node (.leaf w6cc_0) (.leaf w6cc_4)) (.node (.leaf w6cc_2) (.leaf w6cc_6))) (.node (.node (.leaf w6cc_1) (.leaf w6cc_5)) (.node (.leaf w6cc_3) (.leaf w6cc_7)))
def w6far_0 : List ℤ := [0]
def w6far_1 : List ℤ := [0]
def w6far_2 : List ℤ := [0]
def w6far_3 : List ℤ := [0]
def w6far_4 : List ℤ := [0]
def w6far_5 : List ℤ := [0]
def w6far_6 : List ℤ := [0]
def w6far_7 : List ℤ := [0]
def w6farT : RowTree := .node (.node (.node (.leaf w6far_0) (.leaf w6far_4)) (.node (.leaf w6far_2) (.leaf w6far_6))) (.node (.node (.leaf w6far_1) (.leaf w6far_5)) (.node (.leaf w6far_3) (.leaf w6far_7)))
def w6Sigma : ℤ := 672637768456304394263941
def w6Mu : ℤ := 161836194805608787504281
def w6C (k i : ℕ) : ℤ := w6ccT.get2 i (i - k)
def w6Wt : List ℕ := [181, 181, 181, 181, 181, 181, 256, 181]
def w6wt (i : ℕ) : ℕ := w6Wt.getD i 1
theorem w6_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w6wt w6mbT.get2)
    (scaleBand w6wt w6rbT.get2) (scaleFar w6wt 256 (fun i => w6farT.get2 i 0)) w6Sigma w6C w6Mu = true := by decide +kernel
theorem w6_wt : ∀ i < 8, 0 < w6wt i ∧ w6wt i ≤ 256 := by decide +kernel
theorem w6_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w6farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w6wt 256 (fun i hi => (w6_wt i hi).1) (fun i hi => (w6_wt i hi).2) (by decide)
    (by decide) (by decide) w6_check W hWs hnear hfar x

def w7mb_0 : List ℤ := [35545908926942903636, 7449262789954561, 4773952663986, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [32391796778907451425, 311137884718147540, 0, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [14574891203610374116, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.leaf w7mb_0) (.leaf w7mb_2)) (.leaf w7mb_1)
def w7rb_0 : List ℤ := [7635150331168423937, 149188910788902913, 1126520625153, 0, 0, 0, 0, 0]
def w7rb_1 : List ℤ := [7635150331168423937, 150092474734346241, 0, 0, 0, 0, 0, 0]
def w7rb_2 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.leaf w7rb_0) (.leaf w7rb_2)) (.leaf w7rb_1)
def w7cc_0 : List ℤ := [114421064900012]
def w7cc_1 : List ℤ := [89002111839011, 98820081183]
def w7cc_2 : List ℤ := [17218141233862, 8925888474600, 106529773]
def w7ccT : RowTree := .node (.node (.leaf w7cc_0) (.leaf w7cc_2)) (.leaf w7cc_1)
def w7far_0 : List ℤ := [0]
def w7far_1 : List ℤ := [0]
def w7far_2 : List ℤ := [0]
def w7farT : RowTree := .node (.node (.leaf w7far_0) (.leaf w7far_2)) (.leaf w7far_1)
def w7Sigma : ℤ := 243056817147043312631350231
def w7Mu : ℤ := 113463253292106014881958395
def w7C (k i : ℕ) : ℤ := w7ccT.get2 i (i - k)
def w7Wt : List ℕ := [2435, 2435, 4096]
def w7wt (i : ℕ) : ℕ := w7Wt.getD i 1
theorem w7_check : gramBandCheck 3 (64 + 2 * 12) 48 8 8 (scaleBand w7wt w7mbT.get2)
    (scaleBand w7wt w7rbT.get2) (scaleFar w7wt 4096 (fun i => w7farT.get2 i 0)) w7Sigma w7C w7Mu = true := by decide +kernel
theorem w7_wt : ∀ i < 3, 0 < w7wt i ∧ w7wt i ≤ 4096 := by decide +kernel
theorem w7_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w7farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w7Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  gramBand_scaled w7wt 4096 (fun i hi => (w7_wt i hi).1) (fun i hi => (w7_wt i hi).2) (by decide)
    (by decide) (by decide) w7_check W hWs hnear hfar x

def w8mb_0 : List ℤ := [14249141671847511160, 369599784787693524, 9213201673479, 0, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [25031795505684170876, 248364303204902961, 0, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [32366309847236901797, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.leaf w8mb_0) (.leaf w8mb_2)) (.leaf w8mb_1)
def w8rb_0 : List ℤ := [7635150331168423937, 187689962924146689, 2814472544257, 0, 0, 0, 0, 0]
def w8rb_1 : List ℤ := [7635150331168423937, 188574743635427329, 0, 0, 0, 0, 0, 0]
def w8rb_2 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.leaf w8rb_0) (.leaf w8rb_2)) (.leaf w8rb_1)
def w8cc_0 : List ℤ := [20546426159045]
def w8cc_1 : List ℤ := [77314417542979, 54625306749877]
def w8cc_2 : List ℤ := [158843371631573, 6896125941436, 1361672783]
def w8ccT : RowTree := .node (.node (.leaf w8cc_0) (.leaf w8cc_2)) (.leaf w8cc_1)
def w8far_0 : List ℤ := [0]
def w8far_1 : List ℤ := [0]
def w8far_2 : List ℤ := [0]
def w8farT : RowTree := .node (.node (.leaf w8far_0) (.leaf w8far_2)) (.leaf w8far_1)
def w8Sigma : ℤ := 927390164928386487162900
def w8Mu : ℤ := 418316020291478701460848
def w8C (k i : ℕ) : ℤ := w8ccT.get2 i (i - k)
def w8Wt : List ℕ := [256, 181, 181]
def w8wt (i : ℕ) : ℕ := w8Wt.getD i 1
theorem w8_check : gramBandCheck 3 (64 + 2 * 8) 48 8 8 (scaleBand w8wt w8mbT.get2)
    (scaleBand w8wt w8rbT.get2) (scaleFar w8wt 256 (fun i => w8farT.get2 i 0)) w8Sigma w8C w8Mu = true := by decide +kernel
theorem w8_wt : ∀ i < 3, 0 < w8wt i ∧ w8wt i ≤ 256 := by decide +kernel
theorem w8_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w8farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  gramBand_scaled w8wt 256 (fun i hi => (w8_wt i hi).1) (fun i hi => (w8_wt i hi).2) (by decide)
    (by decide) (by decide) w8_check W hWs hnear hfar x

def w9mb_0 : List ℤ := [7945442558075808594, 729079285454726728, 17387462811717, 171040, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [22492996040466502389, 279845420821966875, 11924346689834, 0, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [15201974044272515819, 874225043479818679, 0, 0, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [17001059462827148308, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.leaf w9mb_0) (.leaf w9mb_2)) (.node (.leaf w9mb_1) (.leaf w9mb_3))
def w9rb_0 : List ℤ := [7635150331168423937, 226045283866247169, 5910398189569, 138037, 0, 0, 0, 0]
def w9rb_1 : List ℤ := [7635150331168423937, 226902399350996993, 6000345997313, 0, 0, 0, 0, 0]
def w9rb_2 : List ℤ := [7635150331168423937, 227758832741253121, 0, 0, 0, 0, 0, 0]
def w9rb_3 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.leaf w9rb_0) (.leaf w9rb_2)) (.node (.leaf w9rb_1) (.leaf w9rb_3))
def w9cc_0 : List ℤ := [15066808619322]
def w9cc_1 : List ℤ := [11051564680025, 51958111474305]
def w9cc_2 : List ℤ := [31623740063105, 6791441101018, 1239124124]
def w9cc_3 : List ℤ := [39178682612218, 7420723503536, 289634717, 12]
def w9ccT : RowTree := .node (.node (.leaf w9cc_0) (.leaf w9cc_2)) (.node (.leaf w9cc_1) (.leaf w9cc_3))
def w9far_0 : List ℤ := [0]
def w9far_1 : List ℤ := [0]
def w9far_2 : List ℤ := [0]
def w9far_3 : List ℤ := [0]
def w9farT : RowTree := .node (.node (.leaf w9far_0) (.leaf w9far_2)) (.node (.leaf w9far_1) (.leaf w9far_3))
def w9Sigma : ℤ := 517248645282148665180160
def w9Mu : ℤ := 13167810411863488967562
def w9C (k i : ℕ) : ℤ := w9ccT.get2 i (i - k)
def w9Wt : List ℕ := [256, 64, 64, 64]
def w9wt (i : ℕ) : ℕ := w9Wt.getD i 1
theorem w9_check : gramBandCheck 4 (64 + 2 * 8) 48 8 8 (scaleBand w9wt w9mbT.get2)
    (scaleBand w9wt w9rbT.get2) (scaleFar w9wt 256 (fun i => w9farT.get2 i 0)) w9Sigma w9C w9Mu = true := by decide +kernel
theorem w9_wt : ∀ i < 4, 0 < w9wt i ∧ w9wt i ≤ 256 := by decide +kernel
theorem w9_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w9mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w9rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w9farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w9Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  gramBand_scaled w9wt 256 (fun i hi => (w9_wt i hi).1) (fun i hi => (w9_wt i hi).2) (by decide)
    (by decide) (by decide) w9_check W hWs hnear hfar x

def w10mb_0 : List ℤ := [23906941101798968978, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .leaf w10mb_0
def w10rb_0 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .leaf w10rb_0
def w10cc_0 : List ℤ := [26436113407083]
def w10ccT : RowTree := .leaf w10cc_0
def w10far_0 : List ℤ := [0]
def w10farT : RowTree := .leaf w10far_0
def w10Sigma : ℤ := 23744223194092663890
def w10Mu : ℤ := 16109072862924233709
def w10C (k i : ℕ) : ℤ := w10ccT.get2 i (i - k)
theorem w10_check : gramBandCheck 1 64 48 8 8 w10mbT.get2 w10rbT.get2 (fun i => w10farT.get2 i 0) w10Sigma w10C w10Mu = true := by
  decide +kernel
theorem w10_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 1, ∀ j < 1, near 8 i j → |W i j - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w10farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w10Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 1, x i ^ 2 ≤ qform 1 W x :=
  (gramBand_blocks (by decide) (by decide) w10_check W hWs hnear hfar).2 x

def w11mb_0 : List ℤ := [36160145457772041103, 321222807029257814, 0, 0, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [28960498754993547136, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.leaf w11mb_0) (.leaf w11mb_1)
def w11rb_0 : List ℤ := [7635150331168423937, 300340742428033025, 0, 0, 0, 0, 0, 0]
def w11rb_1 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.leaf w11rb_0) (.leaf w11rb_1)
def w11cc_0 : List ℤ := [178566745755623]
def w11cc_1 : List ℤ := [30068945333697, 7726194735094]
def w11ccT : RowTree := .node (.leaf w11cc_0) (.leaf w11cc_1)
def w11far_0 : List ℤ := [0]
def w11far_1 : List ℤ := [0]
def w11farT : RowTree := .node (.leaf w11far_0) (.leaf w11far_1)
def w11Sigma : ℤ := 28736088301516262729
def w11Mu : ℤ := 20800597227919795714
def w11C (k i : ℕ) : ℤ := w11ccT.get2 i (i - k)
theorem w11_check : gramBandCheck 2 64 48 8 8 w11mbT.get2 w11rbT.get2 (fun i => w11farT.get2 i 0) w11Sigma w11C w11Mu = true := by
  decide +kernel
theorem w11_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 2, ∀ j < 2, near 8 i j → |W i j - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 2, ∑ j ∈ (range 2).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w11farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w11Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 2, x i ^ 2 ≤ qform 2 W x :=
  (gramBand_blocks (by decide) (by decide) w11_check W hWs hnear hfar).2 x

def w12mb_0 : List ℤ := [29552314080115917768, 301990123266048946, 48337958951188, 14206092, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [12954850075407929021, 1007105105219906147, 139328450434405, 0, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [36955487127975093216, 129289422149136278, 0, 0, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [37084060194832016659, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.leaf w12mb_0) (.leaf w12mb_2)) (.node (.leaf w12mb_1) (.leaf w12mb_3))
def w12rb_0 : List ℤ := [7635150331168423937, 335298578077450241, 28526083506177, 4733605, 0, 0, 0, 0]
def w12rb_1 : List ℤ := [7635150331168423937, 336059104579551233, 28785362763777, 0, 0, 0, 0, 0]
def w12rb_2 : List ℤ := [7635150331168423937, 336818929391370241, 0, 0, 0, 0, 0, 0]
def w12rb_3 : List ℤ := [7635150331168423937, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.leaf w12rb_0) (.leaf w12rb_2)) (.node (.leaf w12rb_1) (.leaf w12rb_3))
def w12cc_0 : List ℤ := [108400560751898]
def w12cc_1 : List ℤ := [22480721455217, 7104355650001]
def w12cc_2 : List ℤ := [96937596460717, 114242375666905, 675186712]
def w12cc_3 : List ℤ := [153283590001597, 2000845720320, 15804947030, 198]
def w12ccT : RowTree := .node (.node (.leaf w12cc_0) (.leaf w12cc_2)) (.node (.leaf w12cc_1) (.leaf w12cc_3))
def w12far_0 : List ℤ := [0]
def w12far_1 : List ℤ := [0]
def w12far_2 : List ℤ := [0]
def w12far_3 : List ℤ := [0]
def w12farT : RowTree := .node (.node (.leaf w12far_0) (.leaf w12far_2)) (.node (.leaf w12far_1) (.leaf w12far_3))
def w12Sigma : ℤ := 840527384828360421701140
def w12Mu : ℤ := 314025182481319806187973
def w12C (k i : ℕ) : ℤ := w12ccT.get2 i (i - k)
def w12Wt : List ℕ := [152, 256, 152, 152]
def w12wt (i : ℕ) : ℕ := w12Wt.getD i 1
theorem w12_check : gramBandCheck 4 (64 + 2 * 8) 48 8 8 (scaleBand w12wt w12mbT.get2)
    (scaleBand w12wt w12rbT.get2) (scaleFar w12wt 256 (fun i => w12farT.get2 i 0)) w12Sigma w12C w12Mu = true := by decide +kernel
theorem w12_wt : ∀ i < 4, 0 < w12wt i ∧ w12wt i ≤ 256 := by decide +kernel
theorem w12_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w12farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w12Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  gramBand_scaled w12wt 256 (fun i hi => (w12_wt i hi).1) (fun i hi => (w12_wt i hi).2) (by decide)
    (by decide) (by decide) w12_check W hWs hnear hfar x

/-- The centres of the wheels, window by window (`N / 2^60`, the published doubles). -/
def ctrNums_0 : List ℤ := [15859880826855706624]
def ctrNums_1 : List ℤ := [83413266305989492736]
def ctrNums_2 : List ℤ := [151384622745572409344, 153761733308448571392]
def ctrNums_3 : List ℤ := [222813863558056312832, 224925290112373293056, 227030962743362093056]
def ctrNums_4 : List ℤ := [295771852244484620288, 297723001112942739456, 299670714827439472640]
def ctrNums_5 : List ℤ := [367789036368668065792]
def ctrNums_6 : List ℤ := [436346259962020954112, 438112974070620618752, 439877953183255756800, 441641209332591624192, 443402754403717218304, 445162600136725757952, 446920758129237426176, 448677239838864375808]
def ctrNums_7 : List ℤ := [515981026848684769280, 517678498575290728448, 519374667521299316736]
def ctrNums_8 : List ℤ := [587877257051632566272, 589524471161375817728, 591170639690282303488]
def ctrNums_9 : List ℤ := [659425299402046177280, 661030655170753855488, 662635147634663489536, 664238780270412300288]
def ctrNums_10 : List ℤ := [732427171615455838208]
def ctrNums_11 : List ℤ := [800803970277434195968, 802343155224100470784]
def ctrNums_12 : List ℤ := [869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12]
def sizes : List ℕ := [1, 1, 2, 3, 3, 1, 8, 3, 3, 4, 1, 2, 4]
def nw (w : Fin 13) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (427841964600197120 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
noncomputable def r (w : Fin 13) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 13 → ℝ := ![(w0Mu : ℝ) / 2 ^ 64, (w1Mu : ℝ) / 2 ^ 64, (w2Mu : ℝ) / 2 ^ 64, (w3Mu : ℝ) / 2 ^ 64, (w4Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w5Mu : ℝ) / 2 ^ 64, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w10Mu : ℝ) / 2 ^ 64, (w11Mu : ℝ) / 2 ^ 64, (w12Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 200924841489616223

noncomputable def mbT : Fin 13 → RowTree := ![w0mbT, w1mbT, w2mbT, w3mbT, w4mbT, w5mbT, w6mbT, w7mbT, w8mbT, w9mbT, w10mbT, w11mbT, w12mbT]
noncomputable def rbT : Fin 13 → RowTree := ![w0rbT, w1rbT, w2rbT, w3rbT, w4rbT, w5rbT, w6rbT, w7rbT, w8rbT, w9rbT, w10rbT, w11rbT, w12rbT]
noncomputable def farT : Fin 13 → RowTree := ![w0farT, w1farT, w2farT, w3farT, w4farT, w5farT, w6farT, w7farT, w8farT, w9farT, w10farT, w11farT, w12farT]

theorem loc0 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 1, ∀ j < 1, near 8 i j → |wheelForm Z S0 (ctrW 0 i) (ctrW 0 j) - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 0 i) (ctrW 0 j)| ≤
      (w0farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 1 → ℝ) :
    μw 0 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1, wheelForm Z S0 (ctrW 0 i) (ctrW 0 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 0 i) (ctrW 0 j)) (fun _ _ => rfl) _
    (w0_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc1 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 1, ∀ j < 1, near 8 i j → |wheelForm Z S0 (ctrW 1 i) (ctrW 1 j) - (symm (bandUp 8 w1mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w1rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 1 i) (ctrW 1 j)| ≤
      (w1farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 1 → ℝ) :
    μw 1 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1, wheelForm Z S0 (ctrW 1 i) (ctrW 1 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 1 i) (ctrW 1 j)) (fun _ _ => rfl) _
    (w1_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc2 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 2, ∀ j < 2, near 8 i j → |wheelForm Z S0 (ctrW 2 i) (ctrW 2 j) - (symm (bandUp 8 w2mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w2rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 2, ∑ j ∈ (range 2).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 2 i) (ctrW 2 j)| ≤
      (w2farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 2 → ℝ) :
    μw 2 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, wheelForm Z S0 (ctrW 2 i) (ctrW 2 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 2 i) (ctrW 2 j)) (fun _ _ => rfl) _
    (w2_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc3 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 3, ∀ j < 3, near 8 i j → |wheelForm Z S0 (ctrW 3 i) (ctrW 3 j) - (symm (bandUp 8 w3mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w3rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 3 i) (ctrW 3 j)| ≤
      (w3farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 3 → ℝ) :
    μw 3 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wheelForm Z S0 (ctrW 3 i) (ctrW 3 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 3 i) (ctrW 3 j)) (fun _ _ => rfl) _
    (w3_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc4 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 3, ∀ j < 3, near 8 i j → |wheelForm Z S0 (ctrW 4 i) (ctrW 4 j) - (symm (bandUp 8 w4mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w4rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 4 i) (ctrW 4 j)| ≤
      (w4farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 3 → ℝ) :
    μw 4 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wheelForm Z S0 (ctrW 4 i) (ctrW 4 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 4 i) (ctrW 4 j)) (fun _ _ => rfl) _
    (w4_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc5 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 1, ∀ j < 1, near 8 i j → |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)| ≤
      (w5farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 1 → ℝ) :
    μw 5 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1, wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)) (fun _ _ => rfl) _
    (w5_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc6 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)| ≤
      (w6farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 6 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)) (fun _ _ => rfl) _
    (w6_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc7 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 3, ∀ j < 3, near 8 i j → |wheelForm Z S0 (ctrW 7 i) (ctrW 7 j) - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 7 i) (ctrW 7 j)| ≤
      (w7farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 3 → ℝ) :
    μw 7 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wheelForm Z S0 (ctrW 7 i) (ctrW 7 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 7 i) (ctrW 7 j)) (fun _ _ => rfl) _
    (w7_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc8 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 3, ∀ j < 3, near 8 i j → |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)| ≤
      (w8farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 3 → ℝ) :
    μw 8 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)) (fun _ _ => rfl) _
    (w8_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc9 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 4, ∀ j < 4, near 8 i j → |wheelForm Z S0 (ctrW 9 i) (ctrW 9 j) - (symm (bandUp 8 w9mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w9rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 9 i) (ctrW 9 j)| ≤
      (w9farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 4 → ℝ) :
    μw 9 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, wheelForm Z S0 (ctrW 9 i) (ctrW 9 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 9 i) (ctrW 9 j)) (fun _ _ => rfl) _
    (w9_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc10 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 1, ∀ j < 1, near 8 i j → |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 1, ∑ j ∈ (range 1).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)| ≤
      (w10farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 1 → ℝ) :
    μw 10 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1, wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)) (fun _ _ => rfl) _
    (w10_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc11 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 2, ∀ j < 2, near 8 i j → |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 2, ∑ j ∈ (range 2).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)| ≤
      (w11farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 2 → ℝ) :
    μw 11 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)) (fun _ _ => rfl) _
    (w11_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc12 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 4, ∀ j < 4, near 8 i j → |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)| ≤
      (w12farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 4 → ℝ) :
    μw 12 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)) (fun _ _ => rfl) _
    (w12_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem gap : ∀ w : Fin 13, (mucNum : ℝ) / 2 ^ 64 ≤ μw w - r w := by
  intro w; fin_cases w <;> norm_num [μw, r, rNums, mucNum, w0Mu, w1Mu, w2Mu, w3Mu, w4Mu, w5Mu, w6Mu, w7Mu, w8Mu, w9Mu, w10Mu, w11Mu, w12Mu]

theorem mbT_0 : mbT (⟨0, by decide⟩ : Fin 13) = w0mbT := rfl
theorem rbT_0 : rbT (⟨0, by decide⟩ : Fin 13) = w0rbT := rfl
theorem farT_0 : farT (⟨0, by decide⟩ : Fin 13) = w0farT := rfl
theorem mbT_1 : mbT (⟨1, by decide⟩ : Fin 13) = w1mbT := rfl
theorem rbT_1 : rbT (⟨1, by decide⟩ : Fin 13) = w1rbT := rfl
theorem farT_1 : farT (⟨1, by decide⟩ : Fin 13) = w1farT := rfl
theorem mbT_2 : mbT (⟨2, by decide⟩ : Fin 13) = w2mbT := rfl
theorem rbT_2 : rbT (⟨2, by decide⟩ : Fin 13) = w2rbT := rfl
theorem farT_2 : farT (⟨2, by decide⟩ : Fin 13) = w2farT := rfl
theorem mbT_3 : mbT (⟨3, by decide⟩ : Fin 13) = w3mbT := rfl
theorem rbT_3 : rbT (⟨3, by decide⟩ : Fin 13) = w3rbT := rfl
theorem farT_3 : farT (⟨3, by decide⟩ : Fin 13) = w3farT := rfl
theorem mbT_4 : mbT (⟨4, by decide⟩ : Fin 13) = w4mbT := rfl
theorem rbT_4 : rbT (⟨4, by decide⟩ : Fin 13) = w4rbT := rfl
theorem farT_4 : farT (⟨4, by decide⟩ : Fin 13) = w4farT := rfl
theorem mbT_5 : mbT (⟨5, by decide⟩ : Fin 13) = w5mbT := rfl
theorem rbT_5 : rbT (⟨5, by decide⟩ : Fin 13) = w5rbT := rfl
theorem farT_5 : farT (⟨5, by decide⟩ : Fin 13) = w5farT := rfl
theorem mbT_6 : mbT (⟨6, by decide⟩ : Fin 13) = w6mbT := rfl
theorem rbT_6 : rbT (⟨6, by decide⟩ : Fin 13) = w6rbT := rfl
theorem farT_6 : farT (⟨6, by decide⟩ : Fin 13) = w6farT := rfl
theorem mbT_7 : mbT (⟨7, by decide⟩ : Fin 13) = w7mbT := rfl
theorem rbT_7 : rbT (⟨7, by decide⟩ : Fin 13) = w7rbT := rfl
theorem farT_7 : farT (⟨7, by decide⟩ : Fin 13) = w7farT := rfl
theorem mbT_8 : mbT (⟨8, by decide⟩ : Fin 13) = w8mbT := rfl
theorem rbT_8 : rbT (⟨8, by decide⟩ : Fin 13) = w8rbT := rfl
theorem farT_8 : farT (⟨8, by decide⟩ : Fin 13) = w8farT := rfl
theorem mbT_9 : mbT (⟨9, by decide⟩ : Fin 13) = w9mbT := rfl
theorem rbT_9 : rbT (⟨9, by decide⟩ : Fin 13) = w9rbT := rfl
theorem farT_9 : farT (⟨9, by decide⟩ : Fin 13) = w9farT := rfl
theorem mbT_10 : mbT (⟨10, by decide⟩ : Fin 13) = w10mbT := rfl
theorem rbT_10 : rbT (⟨10, by decide⟩ : Fin 13) = w10rbT := rfl
theorem farT_10 : farT (⟨10, by decide⟩ : Fin 13) = w10farT := rfl
theorem mbT_11 : mbT (⟨11, by decide⟩ : Fin 13) = w11mbT := rfl
theorem rbT_11 : rbT (⟨11, by decide⟩ : Fin 13) = w11rbT := rfl
theorem farT_11 : farT (⟨11, by decide⟩ : Fin 13) = w11farT := rfl
theorem mbT_12 : mbT (⟨12, by decide⟩ : Fin 13) = w12mbT := rfl
theorem rbT_12 : rbT (⟨12, by decide⟩ : Fin 13) = w12rbT := rfl
theorem farT_12 : farT (⟨12, by decide⟩ : Fin 13) = w12farT := rfl

attribute [local irreducible] Topimatic.GramCertificate.wheelForm Topimatic.GramCertificate.RowTree.get2
  Topimatic.GramCertificate.symm Topimatic.GramCertificate.bandUp Topimatic.GramCertificate.near ctrW S0

/-- **§ 7.4, S = 0.37109375, X = 10000000: `W ⪰ μ_c I` on the 36 wheels**, under the boxes of the windows
and the cross row sums. Each window is certified by T12; the gluing is `windows_by_margin` (T12_15). -/
theorem margin_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ w : Fin 13, ∀ i < nw w, ∀ j < nw w, near 8 i j →
      |wheelForm Z S0 (ctrW w i) (ctrW w j) - (symm (bandUp 8 (mbT w).get2) i j : ℝ) / 2 ^ 64| ≤
        |(symm (bandUp 8 (rbT w).get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ w : Fin 13, ∀ i < nw w, ∑ j ∈ (range (nw w)).filter (fun j => ¬ near 8 i j),
      |wheelForm Z S0 (ctrW w i) (ctrW w j)| ≤ ((farT w).get2 i 0 : ℝ) / 2 ^ 64)
    (hr : ∀ p : (Σ w, Fin (nw w)), ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1),
      |wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2)| ≤ r p.1)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    (mucNum : ℝ) / 2 ^ 64 * ∑ p, x p ^ 2 ≤
      ∑ p : (Σ w, Fin (nw w)), ∑ q : (Σ w, Fin (nw w)), wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2) * x p * x q := by
  refine gram_windows_by_margin nw (fun p q => wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2))
    (fun p q => wheelForm_symm Z _ _ _) μw r _ ?_ hr gap x
  intro w; fin_cases w
  · have hWw := hW (⟨0, by decide⟩ : Fin 13)
    have hFw := hF (⟨0, by decide⟩ : Fin 13)
    simp only [mbT_0, rbT_0] at hWw
    simp only [farT_0] at hFw
    exact loc0 Z hWw hFw
  · have hWw := hW (⟨1, by decide⟩ : Fin 13)
    have hFw := hF (⟨1, by decide⟩ : Fin 13)
    simp only [mbT_1, rbT_1] at hWw
    simp only [farT_1] at hFw
    exact loc1 Z hWw hFw
  · have hWw := hW (⟨2, by decide⟩ : Fin 13)
    have hFw := hF (⟨2, by decide⟩ : Fin 13)
    simp only [mbT_2, rbT_2] at hWw
    simp only [farT_2] at hFw
    exact loc2 Z hWw hFw
  · have hWw := hW (⟨3, by decide⟩ : Fin 13)
    have hFw := hF (⟨3, by decide⟩ : Fin 13)
    simp only [mbT_3, rbT_3] at hWw
    simp only [farT_3] at hFw
    exact loc3 Z hWw hFw
  · have hWw := hW (⟨4, by decide⟩ : Fin 13)
    have hFw := hF (⟨4, by decide⟩ : Fin 13)
    simp only [mbT_4, rbT_4] at hWw
    simp only [farT_4] at hFw
    exact loc4 Z hWw hFw
  · have hWw := hW (⟨5, by decide⟩ : Fin 13)
    have hFw := hF (⟨5, by decide⟩ : Fin 13)
    simp only [mbT_5, rbT_5] at hWw
    simp only [farT_5] at hFw
    exact loc5 Z hWw hFw
  · have hWw := hW (⟨6, by decide⟩ : Fin 13)
    have hFw := hF (⟨6, by decide⟩ : Fin 13)
    simp only [mbT_6, rbT_6] at hWw
    simp only [farT_6] at hFw
    exact loc6 Z hWw hFw
  · have hWw := hW (⟨7, by decide⟩ : Fin 13)
    have hFw := hF (⟨7, by decide⟩ : Fin 13)
    simp only [mbT_7, rbT_7] at hWw
    simp only [farT_7] at hFw
    exact loc7 Z hWw hFw
  · have hWw := hW (⟨8, by decide⟩ : Fin 13)
    have hFw := hF (⟨8, by decide⟩ : Fin 13)
    simp only [mbT_8, rbT_8] at hWw
    simp only [farT_8] at hFw
    exact loc8 Z hWw hFw
  · have hWw := hW (⟨9, by decide⟩ : Fin 13)
    have hFw := hF (⟨9, by decide⟩ : Fin 13)
    simp only [mbT_9, rbT_9] at hWw
    simp only [farT_9] at hFw
    exact loc9 Z hWw hFw
  · have hWw := hW (⟨10, by decide⟩ : Fin 13)
    have hFw := hF (⟨10, by decide⟩ : Fin 13)
    simp only [mbT_10, rbT_10] at hWw
    simp only [farT_10] at hFw
    exact loc10 Z hWw hFw
  · have hWw := hW (⟨11, by decide⟩ : Fin 13)
    have hFw := hF (⟨11, by decide⟩ : Fin 13)
    simp only [mbT_11, rbT_11] at hWw
    simp only [farT_11] at hFw
    exact loc11 Z hWw hFw
  · have hWw := hW (⟨12, by decide⟩ : Fin 13)
    have hFw := hF (⟨12, by decide⟩ : Fin 13)
    simp only [mbT_12, rbT_12] at hWw
    simp only [farT_12] at hFw
    exact loc12 Z hWw hFw

end Topimatic.WindowsByMargin_n1_0_37109375_10000000
