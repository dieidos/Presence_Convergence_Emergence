/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.39453125, X = 10000000, 38 windows, 414 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_39453125_10000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [14623449312905453801, 0, 0, 0, 0, 0, 0, 0]
def w0mb_1 : List ℤ := [6784625473196267972, 0, 0, 0, 0, 0, 0, 0]
def w0mb_2 : List ℤ := [12530682005498011324, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .node (.node (.leaf w0mb_0) (.leaf w0mb_2)) (.leaf w0mb_1)
def w0rb_0 : List ℤ := [2176624032588234753, 2, 2, 0, 0, 0, 0, 0]
def w0rb_1 : List ℤ := [2176624032588234753, 34, 0, 0, 0, 0, 0, 0]
def w0rb_2 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .node (.node (.leaf w0rb_0) (.leaf w0rb_2)) (.leaf w0rb_1)
def w0cc_0 : List ℤ := [184025553077635]
def w0cc_1 : List ℤ := [14068125492521, 0]
def w0cc_2 : List ℤ := [157724560622719, 0, 0]
def w0ccT : RowTree := .node (.node (.leaf w0cc_0) (.leaf w0cc_2)) (.leaf w0cc_1)
def w0far_0 : List ℤ := [0]
def w0far_1 : List ℤ := [0]
def w0far_2 : List ℤ := [0]
def w0farT : RowTree := .node (.node (.leaf w0far_0) (.leaf w0far_2)) (.leaf w0far_1)
def w0Sigma : ℤ := 6738545463085154525
def w0Mu : ℤ := 4561921426201945096
def w0C (k i : ℕ) : ℤ := w0ccT.get2 i (i - k)
theorem w0_check : gramBandCheck 3 64 48 8 8 w0mbT.get2 w0rbT.get2 (fun i => w0farT.get2 i 0) w0Sigma w0C w0Mu = true := by
  decide +kernel
theorem w0_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 3, ∀ j < 3, near 8 i j → |W i j - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 3, ∑ j ∈ (range 3).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w0farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w0Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 3, x i ^ 2 ≤ qform 3 W x :=
  (gramBand_blocks (by decide) (by decide) w0_check W hWs hnear hfar).2 x

def w1mb_0 : List ℤ := [2266976210179671649, 14394181, 0, 0, 0, 0, 0, 0]
def w1mb_1 : List ℤ := [16571235771157856721, 58263138, 0, 0, 0, 0, 0, 0]
def w1mb_2 : List ℤ := [25670647206370917797, 1961975606, 0, 0, 0, 0, 0, 0]
def w1mb_3 : List ℤ := [2441584246881913883, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .node (.node (.leaf w1mb_0) (.leaf w1mb_2)) (.node (.leaf w1mb_1) (.leaf w1mb_3))
def w1rb_0 : List ℤ := [2176624032588234753, 1237930349, 2, 2, 0, 0, 0, 0]
def w1rb_1 : List ℤ := [2176624032588234753, 11071378849, 2, 0, 0, 0, 0, 0]
def w1rb_2 : List ℤ := [2176624032588234753, 57006841089, 0, 0, 0, 0, 0, 0]
def w1rb_3 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .node (.node (.leaf w1rb_0) (.leaf w1rb_2)) (.node (.leaf w1rb_1) (.leaf w1rb_3))
def w1cc_0 : List ℤ := [1969922954637]
def w1cc_1 : List ℤ := [146326116066375, 18634]
def w1cc_2 : List ℤ := [187587710308059, 603, 0]
def w1cc_3 : List ℤ := [4124162495782, 15836, 0, 0]
def w1ccT : RowTree := .node (.node (.leaf w1cc_0) (.leaf w1cc_2)) (.node (.leaf w1cc_1) (.leaf w1cc_3))
def w1far_0 : List ℤ := [0]
def w1far_1 : List ℤ := [0]
def w1far_2 : List ℤ := [0]
def w1far_3 : List ℤ := [0]
def w1farT : RowTree := .node (.node (.leaf w1far_0) (.leaf w1far_2)) (.node (.leaf w1far_1) (.leaf w1far_3))
def w1Sigma : ℤ := 148509339707710340245340
def w1Mu : ℤ := 5862107059834924455666
def w1C (k i : ℕ) : ℤ := w1ccT.get2 i (i - k)
def w1Wt : List ℕ := [256, 152, 152, 152]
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

def w2mb_0 : List ℤ := [10151919812972261343, 11586232056, 0, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [25933039396062803882, (-23944920376), 0, 0, 0, 0, 0, 0]
def w2mb_2 : List ℤ := [17866909095423700822, 67019116053, 0, 0, 0, 0, 0, 0]
def w2mb_3 : List ℤ := [13279123750207676303, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.node (.leaf w2mb_0) (.leaf w2mb_2)) (.node (.leaf w2mb_1) (.leaf w2mb_3))
def w2rb_0 : List ℤ := [2176624036883202049, 1362015086593, 2, 2, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [2176624032588234753, 2809630994433, 2, 0, 0, 0, 0, 0]
def w2rb_2 : List ℤ := [2176624032588234753, 5231029698561, 0, 0, 0, 0, 0, 0]
def w2rb_3 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.node (.leaf w2rb_0) (.leaf w2rb_2)) (.node (.leaf w2rb_1) (.leaf w2rb_3))
def w2cc_0 : List ℤ := [18507735864881]
def w2cc_1 : List ℤ := [261001756204162, 2688740]
def w2cc_2 : List ℤ := [182970309826064, (-394029), 0]
def w2cc_3 : List ℤ := [117361656037658, 1573178, 0, 0]
def w2ccT : RowTree := .node (.node (.leaf w2cc_0) (.leaf w2cc_2)) (.node (.leaf w2cc_1) (.leaf w2cc_3))
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2far_2 : List ℤ := [0]
def w2far_3 : List ℤ := [0]
def w2farT : RowTree := .node (.node (.leaf w2far_0) (.leaf w2far_2)) (.node (.leaf w2far_1) (.leaf w2far_3))
def w2Sigma : ℤ := 10072173543182160757
def w2Mu : ℤ := 7895541469933117506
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

def w3mb_0 : List ℤ := [2210550364617398329, 19881197993675, 0, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [36349792857309179093, 322694363415, 0, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [27624536185467176164, 745699580628, 0, 0, 0, 0, 0, 0]
def w3mb_3 : List ℤ := [22117113927837962071, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.leaf w3mb_0) (.leaf w3mb_2)) (.node (.leaf w3mb_1) (.leaf w3mb_3))
def w3rb_0 : List ℤ := [2176624032588234753, 22049909145601, 69, 2, 0, 0, 0, 0]
def w3rb_1 : List ℤ := [2176624032588234753, 32186554351617, 287, 0, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [2176624036883202049, 45271955800065, 0, 0, 0, 0, 0, 0]
def w3rb_3 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.leaf w3rb_0) (.leaf w3rb_2)) (.node (.leaf w3rb_1) (.leaf w3rb_3))
def w3cc_0 : List ℤ := [1207097460357]
def w3cc_1 : List ℤ := [11257559287442, 3039574520]
def w3cc_2 : List ℤ := [7585929846853, 227307, 0]
def w3cc_3 : List ℤ := [3724717637080, 779508, 0, 0]
def w3ccT : RowTree := .node (.node (.leaf w3cc_0) (.leaf w3cc_2)) (.node (.leaf w3cc_1) (.leaf w3cc_3))
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3far_3 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.leaf w3far_0) (.leaf w3far_2)) (.node (.leaf w3far_1) (.leaf w3far_3))
def w3Sigma : ℤ := 144848395353909312637747
def w3Mu : ℤ := 2201100661662443425730
def w3C (k i : ℕ) : ℤ := w3ccT.get2 i (i - k)
def w3Wt : List ℕ := [256, 11, 11, 11]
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

def w4mb_0 : List ℤ := [22577551815515607686, 98770221284872, 46, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [4562963558371850938, (-587826876619), 111, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [5411101996444953180, 162239701796207, 1952, 0, 0, 0, 0, 0]
def w4mb_3 : List ℤ := [36139736210160296776, 790782895245, 0, 0, 0, 0, 0, 0]
def w4mb_4 : List ℤ := [26165287389534796352, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.node (.leaf w4mb_0) (.leaf w4mb_4)) (.leaf w4mb_2)) (.node (.leaf w4mb_1) (.leaf w4mb_3))
def w4rb_0 : List ℤ := [2176624036883202049, 106075759837185, 21, 2, 2, 0, 0, 0]
def w4rb_1 : List ℤ := [2176624032588234753, 134695669202945, 51, 2, 0, 0, 0, 0]
def w4rb_2 : List ℤ := [2176624032588234753, 168007250739201, 118, 0, 0, 0, 0, 0]
def w4rb_3 : List ℤ := [2176624032588234753, 206275283255297, 0, 0, 0, 0, 0, 0]
def w4rb_4 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.node (.leaf w4rb_0) (.leaf w4rb_4)) (.leaf w4rb_2)) (.node (.leaf w4rb_1) (.leaf w4rb_3))
def w4cc_0 : List ℤ := [278343543258757]
def w4cc_1 : List ℤ := [10123347328396, 1524069376]
def w4cc_2 : List ℤ := [61195939601157, (-249393518), 0]
def w4cc_3 : List ℤ := [368406181355075, 11386608619, 0, 0]
def w4cc_4 : List ℤ := [304768608418373, 9219136, 0, 0, 0]
def w4ccT : RowTree := .node (.node (.node (.leaf w4cc_0) (.leaf w4cc_4)) (.leaf w4cc_2)) (.node (.leaf w4cc_1) (.leaf w4cc_3))
def w4far_0 : List ℤ := [0]
def w4far_1 : List ℤ := [0]
def w4far_2 : List ℤ := [0]
def w4far_3 : List ℤ := [0]
def w4far_4 : List ℤ := [0]
def w4farT : RowTree := .node (.node (.node (.leaf w4far_0) (.leaf w4far_4)) (.leaf w4far_2)) (.node (.leaf w4far_1) (.leaf w4far_3))
def w4Sigma : ℤ := 4539236081396738595
def w4Mu : ℤ := 2362237766274491975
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

def w5mb_0 : List ℤ := [4652384047907075144, 605800257414814, 0, 0, 0, 0, 0, 0]
def w5mb_1 : List ℤ := [13447264001686688614, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .node (.leaf w5mb_0) (.leaf w5mb_1)
def w5rb_0 : List ℤ := [2176624032588234753, 353017914195969, 0, 0, 0, 0, 0, 0]
def w5rb_1 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .node (.leaf w5rb_0) (.leaf w5rb_1)
def w5cc_0 : List ℤ := [10311481125757]
def w5cc_1 : List ℤ := [39683245083560, 126164818699]
def w5ccT : RowTree := .node (.leaf w5cc_0) (.leaf w5cc_1)
def w5far_0 : List ℤ := [0]
def w5far_1 : List ℤ := [0]
def w5farT : RowTree := .node (.leaf w5far_0) (.leaf w5far_1)
def w5Sigma : ℤ := 303276225146273065602908
def w5Mu : ℤ := 160617424855557786269400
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

def w6mb_0 : List ℤ := [36770152061926048293, 1767435927593, 152152, 0, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [29063139216354730180, 36633651728847, 146183, 0, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [16950085966087079171, 303575165565370, 459865, 0, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [30899112234904766642, 3785324233873338, 0, 0, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [2202995089317357868, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.leaf w6mb_0) (.leaf w6mb_4)) (.leaf w6mb_2)) (.node (.leaf w6mb_1) (.leaf w6mb_3))
def w6rb_0 : List ℤ := [2176624036883202049, 551108696080385, 11663, 2, 2, 0, 0, 0]
def w6rb_1 : List ℤ := [2176624036883202049, 629076444315649, 19527, 2, 0, 0, 0, 0]
def w6rb_2 : List ℤ := [2176624032588234753, 713126154600449, 31838, 0, 0, 0, 0, 0]
def w6rb_3 : List ℤ := [2176624036883202049, 803296691355649, 0, 0, 0, 0, 0, 0]
def w6rb_4 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.leaf w6rb_0) (.leaf w6rb_4)) (.leaf w6rb_2)) (.node (.leaf w6rb_1) (.leaf w6rb_3))
def w6cc_0 : List ℤ := [12741197451425]
def w6cc_1 : List ℤ := [10060696892117, 1100015]
def w6cc_2 : List ℤ := [2271908716960, 28874698, 0]
def w6cc_3 : List ℤ := [10753235712875, 1059596862, 0, 0]
def w6cc_4 : List ℤ := [1063552938790, 64964559875, 37, 0, 0]
def w6ccT : RowTree := .node (.node (.node (.leaf w6cc_0) (.leaf w6cc_4)) (.leaf w6cc_2)) (.node (.leaf w6cc_1) (.leaf w6cc_3))
def w6far_0 : List ℤ := [0]
def w6far_1 : List ℤ := [0]
def w6far_2 : List ℤ := [0]
def w6far_3 : List ℤ := [0]
def w6far_4 : List ℤ := [0]
def w6farT : RowTree := .node (.node (.node (.leaf w6far_0) (.leaf w6far_4)) (.leaf w6far_2)) (.node (.leaf w6far_1) (.leaf w6far_3))
def w6Sigma : ℤ := 144358161874679605243013
def w6Mu : ℤ := 1708667191493926401246
def w6C (k i : ℕ) : ℤ := w6ccT.get2 i (i - k)
def w6Wt : List ℕ := [11, 11, 11, 11, 256]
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

def w7mb_0 : List ℤ := [17082863850557682412, 29747174147408, 2960771, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [35639375764926175119, 537620180020559, 2333003, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [18702419383228660594, 9044081096956, 6057757, 0, 0, 0, 0, 0]
def w7mb_3 : List ℤ := [34851316285907645803, 52355573701312, 1336108, 0, 0, 0, 0, 0]
def w7mb_4 : List ℤ := [5599000107205702455, 4891094485244594, 0, 0, 0, 0, 0, 0]
def w7mb_5 : List ℤ := [36888447120815185847, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.node (.leaf w7mb_0) (.leaf w7mb_4)) (.leaf w7mb_2)) (.node (.node (.leaf w7mb_1) (.leaf w7mb_5)) (.leaf w7mb_3))
def w7rb_0 : List ℤ := [2176624032588234753, 1110675711590401, 179690, 2, 2, 2, 0, 0]
def w7rb_1 : List ℤ := [2176624036883202049, 1225400621465601, 263977, 2, 2, 0, 0, 0]
def w7rb_2 : List ℤ := [2176624036883202049, 1346215421673473, 381463, 2, 0, 0, 0, 0]
def w7rb_3 : List ℤ := [2176624032588234753, 1473078716530689, 542842, 0, 0, 0, 0, 0]
def w7rb_4 : List ℤ := [2176624032588234753, 1605940228915201, 0, 0, 0, 0, 0, 0]
def w7rb_5 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.node (.leaf w7rb_0) (.leaf w7rb_4)) (.leaf w7rb_2)) (.node (.node (.leaf w7rb_1) (.leaf w7rb_5)) (.leaf w7rb_3))
def w7cc_0 : List ℤ := [38194345527052]
def w7cc_1 : List ℤ := [146227204073121, 836269992]
def w7cc_2 : List ℤ := [56535155868060, 3947728307, 83]
def w7cc_3 : List ℤ := [143297321107220, 171769370, 17, 0]
def w7cc_4 : List ℤ := [12121412859801, 784611586, 230, 0, 0]
def w7cc_5 : List ℤ := [150737799220311, 866528147285, 10, 0, 0, 0]
def w7ccT : RowTree := .node (.node (.node (.leaf w7cc_0) (.leaf w7cc_4)) (.leaf w7cc_2)) (.node (.node (.leaf w7cc_1) (.leaf w7cc_5)) (.leaf w7cc_3))
def w7far_0 : List ℤ := [0]
def w7far_1 : List ℤ := [0]
def w7far_2 : List ℤ := [0]
def w7far_3 : List ℤ := [0]
def w7far_4 : List ℤ := [0]
def w7far_5 : List ℤ := [0]
def w7farT : RowTree := .node (.node (.node (.leaf w7far_0) (.leaf w7far_4)) (.leaf w7far_2)) (.node (.node (.leaf w7far_1) (.leaf w7far_5)) (.leaf w7far_3))
def w7Sigma : ℤ := 364694117743158219850383
def w7Mu : ℤ := 221945991850635851871194
def w7C (k i : ℕ) : ℤ := w7ccT.get2 i (i - k)
def w7Wt : List ℕ := [128, 128, 128, 128, 256, 128]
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

def w8mb_0 : List ℤ := [17097915561837262410, 2238157080572450, 33019912, 0, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [27228574828105652488, 7330752076336, 51765335, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [33054076694440279945, 18552801757620591, 4758962, 0, 0, 0, 0, 0]
def w8mb_3 : List ℤ := [2204202137305626088, 310409975056, 5988128, 0, 0, 0, 0, 0]
def w8mb_4 : List ℤ := [2325251380835403499, 21237669101221942, 85404156, 0, 0, 0, 0, 0]
def w8mb_5 : List ℤ := [25111629921201726736, 5533693319806490, 62645970, 0, 0, 0, 0, 0]
def w8mb_6 : List ℤ := [13900116369747544692, 5805026786307058, 69812026, 0, 0, 0, 0, 0]
def w8mb_7 : List ℤ := [12228726038793312580, 11632273047184, 60527926, 0, 0, 0, 0, 0]
def w8mb_8 : List ℤ := [8875501396637279154, 10749919857488359, 302939590, 0, 0, 0, 0, 0]
def w8mb_9 : List ℤ := [34481605282923408439, 29537118595635, 58957490, 0, 0, 0, 0, 0]
def w8mb_10 : List ℤ := [5605231165580072515, 40596390428029793, 65242791, 0, 0, 0, 0, 0]
def w8mb_11 : List ℤ := [4752205946987525861, 10393587506818884, 0, 0, 0, 0, 0, 0]
def w8mb_12 : List ℤ := [10901188731875968780, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.node (.node (.leaf w8mb_0) (.leaf w8mb_8)) (.node (.leaf w8mb_4) (.leaf w8mb_12))) (.node (.node (.leaf w8mb_2) (.leaf w8mb_10)) (.leaf w8mb_6))) (.node (.node (.node (.leaf w8mb_1) (.leaf w8mb_9)) (.leaf w8mb_5)) (.node (.node (.leaf w8mb_3) (.leaf w8mb_11)) (.leaf w8mb_7)))
def w8rb_0 : List ℤ := [2176624032588234753, 2196107673206785, 2600826, 2, 2, 2, 2, 2]
def w8rb_1 : List ℤ := [2176624036883202049, 2357963205378049, 3439165, 2, 2, 2, 2, 2]
def w8rb_2 : List ℤ := [2176624032588234753, 2525381194153985, 4503463, 2, 2, 2, 2, 2]
def w8rb_3 : List ℤ := [2176624032588234753, 2698273840168961, 5842957, 2, 2, 2, 2, 2]
def w8rb_4 : List ℤ := [2176624032588234753, 2876550651314177, 7515077, 2, 2, 2, 2, 2]
def w8rb_5 : List ℤ := [2176624036883202049, 3060118916694017, 9586374, 2, 2, 2, 2, 2]
def w8rb_6 : List ℤ := [2176624036883202049, 3248884184776705, 12133489, 2, 2, 2, 2, 0]
def w8rb_7 : List ℤ := [2176624036883202049, 3442750632493057, 15244172, 2, 2, 2, 0, 0]
def w8rb_8 : List ℤ := [2176624032588234753, 3641621430140929, 19018346, 2, 2, 0, 0, 0]
def w8rb_9 : List ℤ := [2176624036883202049, 3845399043375105, 23569208, 2, 0, 0, 0, 0]
def w8rb_10 : List ℤ := [2176624032588234753, 4053985568751617, 29024359, 0, 0, 0, 0, 0]
def w8rb_11 : List ℤ := [2176624032588234753, 4267282926665729, 0, 0, 0, 0, 0, 0]
def w8rb_12 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.node (.node (.leaf w8rb_0) (.leaf w8rb_8)) (.node (.leaf w8rb_4) (.leaf w8rb_12))) (.node (.node (.leaf w8rb_2) (.leaf w8rb_10)) (.leaf w8rb_6))) (.node (.node (.node (.leaf w8rb_1) (.leaf w8rb_9)) (.leaf w8rb_5)) (.node (.node (.leaf w8rb_3) (.leaf w8rb_11)) (.leaf w8rb_7)))
def w8cc_0 : List ℤ := [126147323571826]
def w8cc_1 : List ℤ := [163671401264728, 19050763806]
def w8cc_2 : List ℤ := [181770040977641, 48092306, 281]
def w8cc_3 : List ℤ := [1035284772046, 219188146654, 679, 0]
def w8cc_4 : List ℤ := [6677929456642, 643881140, 28, 0, 0]
def w8cc_5 : List ℤ := [156531563195906, 3414797012503, 12421, 0, 0, 0]
def w8cc_6 : List ℤ := [111692071668904, 37958848621, 13732, 0, 0, 0, 0]
def w8cc_7 : List ℤ := [103344398251609, 55806110109, 430, 0, 0, 0, 0, 0]
def w8cc_8 : List ℤ := [84137676025326, 120858588, 671, 0, 0, 0, 0, 0]
def w8cc_9 : List ℤ := [185938274849152, 137187513382, 629, 0, 0, 0, 0, 0]
def w8cc_10 : List ℤ := [59723090099060, 170568642, 3866, 0, 0, 0, 0, 0]
def w8cc_11 : List ℤ := [51477499293652, 729869171768, 340, 0, 0, 0, 0, 0]
def w8cc_12 : List ℤ := [96214300201112, 216794322952, 1173, 0, 0, 0, 0, 0]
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
def w8Sigma : ℤ := 144437503593415855856680
def w8Mu : ℤ := 1619102265241783678652
def w8C (k i : ℕ) : ℤ := w8ccT.get2 i (i - k)
def w8Wt : List ℕ := [128, 128, 128, 256, 128, 128, 128, 128, 128, 128, 128, 128, 128]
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

def w9mb_0 : List ℤ := [8690179052269214856, 497322962923971, 1238100394, 0, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [35578613870406988404, 1569296531723027, 1287173315, 0, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [30898352509779794181, 15073759420393, 589694245, 0, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [12237348963504350901, 14842041866919273, 1864316263, 0, 0, 0, 0, 0]
def w9mb_4 : List ℤ := [32346378154413007905, 1537870161513485, 0, 0, 0, 0, 0, 0]
def w9mb_5 : List ℤ := [32562534173395282438, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.node (.leaf w9mb_0) (.leaf w9mb_4)) (.leaf w9mb_2)) (.node (.node (.leaf w9mb_1) (.leaf w9mb_5)) (.leaf w9mb_3))
def w9rb_0 : List ℤ := [2176624032588234753, 5165626154811393, 75488783, 2, 2, 2, 0, 0]
def w9rb_1 : List ℤ := [2176624036883202049, 5401016014995457, 90006871, 2, 2, 0, 0, 0]
def w9rb_2 : List ℤ := [2176624032588234753, 5640536249597953, 106827302, 2, 0, 0, 0, 0]
def w9rb_3 : List ℤ := [2176624036883202049, 5884092864266241, 126237005, 0, 0, 0, 0, 0]
def w9rb_4 : List ℤ := [2176624036883202049, 6131592913223681, 0, 0, 0, 0, 0, 0]
def w9rb_5 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.node (.leaf w9rb_0) (.leaf w9rb_4)) (.leaf w9rb_2)) (.node (.node (.leaf w9rb_1) (.leaf w9rb_5)) (.leaf w9rb_3))
def w9cc_0 : List ℤ := [16720310166062]
def w9cc_1 : List ℤ := [271064071889539, 107288343212]
def w9cc_2 : List ℤ := [243513647500337, 17538397333, 267098]
def w9cc_3 : List ℤ := [52590487532780, 187523250, 14385, 0]
def w9cc_4 : List ℤ := [252352662020092, 854955097172, 7336, 0, 0]
def w9cc_5 : List ℤ := [253683356383600, 18461569610, 107391, 0, 0, 0]
def w9ccT : RowTree := .node (.node (.node (.leaf w9cc_0) (.leaf w9cc_4)) (.leaf w9cc_2)) (.node (.node (.leaf w9cc_1) (.leaf w9cc_5)) (.leaf w9cc_3))
def w9far_0 : List ℤ := [0]
def w9far_1 : List ℤ := [0]
def w9far_2 : List ℤ := [0]
def w9far_3 : List ℤ := [0]
def w9far_4 : List ℤ := [0]
def w9far_5 : List ℤ := [0]
def w9farT : RowTree := .node (.node (.node (.leaf w9far_0) (.leaf w9far_4)) (.leaf w9far_2)) (.node (.node (.leaf w9far_1) (.leaf w9far_5)) (.leaf w9far_3))
def w9Sigma : ℤ := 565253693448352777258700
def w9Mu : ℤ := 422322144780929554325326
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

def w10mb_0 : List ℤ := [34451648724325915311, 2502741481898922, 4393535341, 0, 0, 0, 0, 0]
def w10mb_1 : List ℤ := [34769366281963354424, 803217056997523, 5316608399, 0, 0, 0, 0, 0]
def w10mb_2 : List ℤ := [36504835071775779274, 17558112899659952, 2518793917, 0, 0, 0, 0, 0]
def w10mb_3 : List ℤ := [14836143143141947221, 301756660748757, 0, 0, 0, 0, 0, 0]
def w10mb_4 : List ℤ := [36408732304310840937, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .node (.node (.node (.leaf w10mb_0) (.leaf w10mb_4)) (.leaf w10mb_2)) (.node (.leaf w10mb_1) (.leaf w10mb_3))
def w10rb_0 : List ℤ := [2176624032588234753, 7159210588504065, 274035735, 2, 2, 0, 0, 0]
def w10rb_1 : List ℤ := [2176624032588234753, 7425076412547073, 316533949, 2, 0, 0, 0, 0]
def w10rb_2 : List ℤ := [2176624032588234753, 7694354386780161, 364420542, 0, 0, 0, 0, 0]
def w10rb_3 : List ℤ := [2176624036883202049, 7966960750952449, 0, 0, 0, 0, 0, 0]
def w10rb_4 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .node (.node (.node (.leaf w10rb_0) (.leaf w10rb_4)) (.leaf w10rb_2)) (.node (.leaf w10rb_1) (.leaf w10rb_3))
def w10cc_0 : List ℤ := [124493536043455]
def w10cc_1 : List ℤ := [127141041113651, 43162468034]
def w10cc_2 : List ℤ := [141006902147945, 13563889362, 75771]
def w10cc_3 : List ℤ := [23307707131067, 378125474139, 126984, 0]
def w10cc_4 : List ℤ := [140327203547337, 39314773386, 38352, 0, 0]
def w10ccT : RowTree := .node (.node (.node (.leaf w10cc_0) (.leaf w10cc_4)) (.leaf w10cc_2)) (.node (.leaf w10cc_1) (.leaf w10cc_3))
def w10far_0 : List ℤ := [0]
def w10far_1 : List ℤ := [0]
def w10far_2 : List ℤ := [0]
def w10far_3 : List ℤ := [0]
def w10far_4 : List ℤ := [0]
def w10farT : RowTree := .node (.node (.node (.leaf w10far_0) (.leaf w10far_4)) (.leaf w10far_2)) (.node (.leaf w10far_1) (.leaf w10far_3))
def w10Sigma : ℤ := 964009970214653711300495
def w10Mu : ℤ := 820637054620584757856760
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

def w11mb_0 : List ℤ := [7109600678131921303, 3867602137110454, 10057395273, 0, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [30903572980114418129, 102533812820760, 1281206075, 0, 0, 0, 0, 0]
def w11mb_2 : List ℤ := [3569607327600269154, 91459433372928116, 12443202891, 0, 0, 0, 0, 0]
def w11mb_3 : List ℤ := [29934368309180850925, 139216775628766, 14056839714, 0, 0, 0, 0, 0]
def w11mb_4 : List ℤ := [30384302657335150714, 6529780576510817, 0, 0, 0, 0, 0, 0]
def w11mb_5 : List ℤ := [36499313006983695944, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.node (.node (.leaf w11mb_0) (.leaf w11mb_4)) (.leaf w11mb_2)) (.node (.node (.leaf w11mb_1) (.leaf w11mb_5)) (.leaf w11mb_3))
def w11rb_0 : List ℤ := [2176624032588234753, 9089046282240001, 704436475, 3, 2, 2, 0, 0]
def w11rb_1 : List ℤ := [2176624032588234753, 9377089555791873, 797034017, 4, 2, 0, 0, 0]
def w11rb_2 : List ℤ := [2176624032588234753, 9667989536243713, 899507135, 4, 0, 0, 0, 0]
def w11rb_3 : List ℤ := [2176624036883202049, 9961672722612225, 1012657822, 0, 0, 0, 0, 0]
def w11rb_4 : List ℤ := [2176624036883202049, 10258067157417985, 0, 0, 0, 0, 0, 0]
def w11rb_5 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.node (.node (.leaf w11rb_0) (.leaf w11rb_4)) (.leaf w11rb_2)) (.node (.node (.leaf w11rb_1) (.leaf w11rb_5)) (.leaf w11rb_3))
def w11cc_0 : List ℤ := [39775112400401]
def w11cc_1 : List ℤ := [193870109441263, 147230396768]
def w11cc_2 : List ℤ := [7799749743470, 1348713107, 644819]
def w11cc_3 : List ℤ := [187674951578901, 29902763210243, 10006, 0]
def w11cc_4 : List ℤ := [191850072930404, 1122539551, 4068319, 0, 0]
def w11cc_5 : List ℤ := [214663774073308, 51535171493, 113409, 0, 0, 0]
def w11ccT : RowTree := .node (.node (.node (.leaf w11cc_0) (.leaf w11cc_4)) (.leaf w11cc_2)) (.node (.node (.leaf w11cc_1) (.leaf w11cc_5)) (.leaf w11cc_3))
def w11far_0 : List ℤ := [0]
def w11far_1 : List ℤ := [0]
def w11far_2 : List ℤ := [0]
def w11far_3 : List ℤ := [0]
def w11far_4 : List ℤ := [0]
def w11far_5 : List ℤ := [0]
def w11farT : RowTree := .node (.node (.node (.leaf w11far_0) (.leaf w11far_4)) (.leaf w11far_2)) (.node (.node (.leaf w11far_1) (.leaf w11far_5)) (.leaf w11far_3))
def w11Sigma : ℤ := 233009500636677928226652
def w11Mu : ℤ := 89621185856930640211004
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

def w12mb_0 : List ℤ := [33349788617344335354, 4835006678912449, 29949246098, 0, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [36852010187849943650, 105479482689175814, 3807739751, 0, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [4144644481399043851, 252298268208910, 33022928480, 0, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [33089247917296131629, 5895589758279948, 40886224868, 0, 0, 0, 0, 0]
def w12mb_4 : List ℤ := [36885678463898498653, 1393341057033853, 22079066789, 0, 0, 0, 0, 0]
def w12mb_5 : List ℤ := [18192409756369822830, 29381614330718393, 37969626955, 0, 0, 0, 0, 0]
def w12mb_6 : List ℤ := [28267188357832970952, 52841055710156182, 22123426615, 0, 0, 0, 0, 0]
def w12mb_7 : List ℤ := [14728675280094933205, 102665187694957866, 9916963527, 0, 0, 0, 0, 0]
def w12mb_8 : List ℤ := [5983748725413667061, (-29172056280112), 6783350986, 0, 0, 0, 0, 0]
def w12mb_9 : List ℤ := [3841994497006590305, 141022731021765279, 17118731366, 0, 0, 0, 0, 0]
def w12mb_10 : List ℤ := [8820462686024046020, 220568814020097998, 9503867596, 0, 0, 0, 0, 0]
def w12mb_11 : List ℤ := [4359593273470776632, 112584591950988, 59615137643, 0, 0, 0, 0, 0]
def w12mb_12 : List ℤ := [25556055260621650834, 143888113413198236, 14564272882, 0, 0, 0, 0, 0]
def w12mb_13 : List ℤ := [5616182271621178919, 364540969080069, 89704210256, 0, 0, 0, 0, 0]
def w12mb_14 : List ℤ := [32298274625901712509, 8769054342636027, 59701693093, 0, 0, 0, 0, 0]
def w12mb_15 : List ℤ := [19843576168918056602, 36393454663697576, 27677149770, 0, 0, 0, 0, 0]
def w12mb_16 : List ℤ := [8502526266073218372, 236602561919822139, 22451957536, 0, 0, 0, 0, 0]
def w12mb_17 : List ℤ := [6212096735643002031, 155194237533853300, 19458018807, 0, 0, 0, 0, 0]
def w12mb_18 : List ℤ := [4966697453851585564, (-28767051763256), 23834056727, 0, 0, 0, 0, 0]
def w12mb_19 : List ℤ := [5764885711679373488, 151413294271952746, 163825146228, 0, 0, 0, 0, 0]
def w12mb_20 : List ℤ := [36267898500268783629, 5109246606176895, 166211685922, 0, 0, 0, 0, 0]
def w12mb_21 : List ℤ := [34133781641937998416, 17303379238128769, 177305604124, 0, 0, 0, 0, 0]
def w12mb_22 : List ℤ := [33604213520504803642, 6262462998440086, 203380279762, 0, 0, 0, 0, 0]
def w12mb_23 : List ℤ := [35834800203515091776, 167594992631791914, 0, 0, 0, 0, 0, 0]
def w12mb_24 : List ℤ := [5773458568894227358, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.node (.node (.node (.leaf w12mb_0) (.leaf w12mb_16)) (.node (.leaf w12mb_8) (.leaf w12mb_24))) (.node (.node (.leaf w12mb_4) (.leaf w12mb_20)) (.leaf w12mb_12))) (.node (.node (.node (.leaf w12mb_2) (.leaf w12mb_18)) (.leaf w12mb_10)) (.node (.node (.leaf w12mb_6) (.leaf w12mb_22)) (.leaf w12mb_14)))) (.node (.node (.node (.node (.leaf w12mb_1) (.leaf w12mb_17)) (.leaf w12mb_9)) (.node (.node (.leaf w12mb_5) (.leaf w12mb_21)) (.leaf w12mb_13))) (.node (.node (.node (.leaf w12mb_3) (.leaf w12mb_19)) (.leaf w12mb_11)) (.node (.node (.leaf w12mb_7) (.leaf w12mb_23)) (.leaf w12mb_15))))
def w12rb_0 : List ℤ := [2176624036883202049, 11469368093310977, 1769733237, 14, 2, 2, 2, 2]
def w12rb_1 : List ℤ := [2176624036883202049, 11778289269997569, 1966284941, 18, 2, 2, 2, 2]
def w12rb_2 : List ℤ := [2176624032588234753, 12089519780134913, 2180393525, 22, 2, 2, 2, 2]
def w12rb_3 : List ℤ := [2176624036883202049, 12402997497692161, 2413232573, 27, 2, 2, 2, 2]
def w12rb_4 : List ℤ := [2176624036883202049, 12718661622038529, 2666025625, 33, 2, 2, 2, 2]
def w12rb_5 : List ℤ := [2176624036883202049, 13036452711497729, 2940046805, 41, 2, 2, 2, 2]
def w12rb_6 : List ℤ := [2176624032588234753, 13356312549130241, 3236621389, 51, 2, 2, 2, 2]
def w12rb_7 : List ℤ := [2176624036883202049, 13678184293728257, 3557126369, 62, 2, 2, 2, 2]
def w12rb_8 : List ℤ := [2176624032588234753, 14002012228157441, 3902990997, 76, 2, 2, 2, 2]
def w12rb_9 : List ℤ := [2176624032588234753, 14327741994237953, 4275697217, 93, 2, 2, 2, 2]
def w12rb_10 : List ℤ := [2176624032588234753, 14655320357863425, 4676780121, 113, 2, 2, 2, 2]
def w12rb_11 : List ℤ := [2176624032588234753, 14984695309664257, 5107828305, 138, 2, 2, 2, 2]
def w12rb_12 : List ℤ := [2176624032588234753, 15315815981121537, 5570484273, 167, 2, 2, 2, 2]
def w12rb_13 : List ℤ := [2176624032588234753, 15648632644567041, 6066444697, 201, 2, 2, 2, 2]
def w12rb_14 : List ℤ := [2176624036883202049, 15983096713183233, 6597460753, 243, 2, 2, 2, 2]
def w12rb_15 : List ℤ := [2176624036883202049, 16319160673894401, 7165338249, 292, 2, 2, 2, 2]
def w12rb_16 : List ℤ := [2176624032588234753, 16656778087366657, 7771937921, 350, 2, 2, 2, 2]
def w12rb_17 : List ℤ := [2176624032588234753, 16995903554453505, 8419175537, 418, 2, 2, 2, 2]
def w12rb_18 : List ℤ := [2176624032588234753, 17336492749750273, 9109022065, 498, 2, 2, 2, 0]
def w12rb_19 : List ℤ := [2176624032588234753, 17678502337708033, 9843503617, 592, 2, 2, 0, 0]
def w12rb_20 : List ℤ := [2176624036883202049, 18021889939079169, 10624701681, 702, 2, 0, 0, 0]
def w12rb_21 : List ℤ := [2176624036883202049, 18366614047031297, 11454753041, 831, 0, 0, 0, 0]
def w12rb_22 : List ℤ := [2176624036883202049, 18712634295582721, 12335849761, 0, 0, 0, 0, 0]
def w12rb_23 : List ℤ := [2176624036883202049, 19059911191166977, 0, 0, 0, 0, 0, 0]
def w12rb_24 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.node (.node (.node (.leaf w12rb_0) (.leaf w12rb_16)) (.node (.leaf w12rb_8) (.leaf w12rb_24))) (.node (.node (.leaf w12rb_4) (.leaf w12rb_20)) (.leaf w12rb_12))) (.node (.node (.node (.leaf w12rb_2) (.leaf w12rb_18)) (.leaf w12rb_10)) (.node (.node (.leaf w12rb_6) (.leaf w12rb_22)) (.leaf w12rb_14)))) (.node (.node (.node (.node (.leaf w12rb_1) (.leaf w12rb_17)) (.leaf w12rb_9)) (.node (.node (.leaf w12rb_5) (.leaf w12rb_21)) (.leaf w12rb_13))) (.node (.node (.node (.leaf w12rb_3) (.leaf w12rb_19)) (.leaf w12rb_11)) (.node (.node (.leaf w12rb_7) (.leaf w12rb_23)) (.leaf w12rb_15))))
def w12cc_0 : List ℤ := [356223292847337]
def w12cc_1 : List ℤ := [376678073040157, 58295445522]
def w12cc_2 : List ℤ := [37485971378206, 1202700557724, 361097]
def w12cc_3 : List ℤ := [354570283208202, 28907154296, 43417, 0]
def w12cc_4 : List ℤ := [376859289872927, 71414233770, 3783613, 0, 0]
def w12cc_5 : List ℤ := [248461729015919, 15879545490, 495261, 0, 0, 0]
def w12cc_6 : List ℤ := [324038699867591, 507897426094, 251629, 0, 0, 0, 0]
def w12cc_7 : List ℤ := [216450038797340, 700381176448, 656352, 0, 0, 0, 0, 0]
def w12cc_8 : List ℤ := [96358772313492, 2037161212039, 293235, 0, 0, 0, 0, 0]
def w12cc_9 : List ℤ := [9359958693311, (-1300280457), 196780, 0, 0, 0, 0, 0]
def w12cc_10 : List ℤ := [131452297260374, 64710543879249, 302352, 0, 0, 0, 0, 0]
def w12cc_11 : List ℤ := [47466986385196, 7206685270344, 7855205, 0, 0, 0, 0, 0]
def w12cc_12 : List ℤ := [305516489277115, 10186972872, 310522, 0, 0, 0, 0, 0]
def w12cc_13 : List ℤ := [87705642292939, 2022786864304, 5394172, 0, 0, 0, 0, 0]
def w12cc_14 : List ℤ := [349703044191617, 17851657945, 204745, 0, 0, 0, 0, 0]
def w12cc_15 : List ℤ := [262291451217146, 107699381420, 4392838, 0, 0, 0, 0, 0]
def w12cc_16 : List ℤ := [141718488494298, 595935158255, 733242, 0, 0, 0, 0, 0]
def w12cc_17 : List ℤ := [100959604471787, 7170555346180, 453208, 0, 0, 0, 0, 0]
def w12cc_18 : List ℤ := [69633333861841, 6602186818617, 680436, 0, 0, 0, 0, 0]
def w12cc_19 : List ℤ := [91201155532102, (-1774423322), 827772, 0, 0, 0, 0, 0]
def w12cc_20 : List ℤ := [373193387517161, 7130558196177, 1470079, 0, 0, 0, 0, 0]
def w12cc_21 : List ℤ := [360770326319714, 58800591870, 7715074, 0, 0, 0, 0, 0]
def w12cc_22 : List ℤ := [357599978861350, 205996564584, 1912879, 0, 0, 0, 0, 0]
def w12cc_23 : List ℤ := [370749377442666, 75215533909, 2110822, 0, 0, 0, 0, 0]
def w12cc_24 : List ℤ := [91756351432937, 1941513744698, 2442706, 0, 0, 0, 0, 0]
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
def w12Sigma : ℤ := 3831039276274439010
def w12Mu : ℤ := 1616642682449589569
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

def w13mb_0 : List ℤ := [30808726357923068084, 111307534631333165, 91185037899, 0, 0, 0, 0, 0]
def w13mb_1 : List ℤ := [11187768184583280543, 7535802233004390, 307460087891, 0, 0, 0, 0, 0]
def w13mb_2 : List ℤ := [35497584725118949754, 1469450450760442, 86641360025, 14, 0, 0, 0, 0]
def w13mb_3 : List ℤ := [9454136764302007562, 156776455024667674, 309863149899, 0, 0, 0, 0, 0]
def w13mb_4 : List ℤ := [31267938631673968668, 538872760507245, 155039561789, 0, 0, 0, 0, 0]
def w13mb_5 : List ℤ := [14809943482388171569, 98845138840807836, 0, 0, 0, 0, 0, 0]
def w13mb_6 : List ℤ := [36593385484642424650, 0, 0, 0, 0, 0, 0, 0]
def w13mbT : RowTree := .node (.node (.node (.leaf w13mb_0) (.leaf w13mb_4)) (.node (.leaf w13mb_2) (.leaf w13mb_6))) (.node (.node (.leaf w13mb_1) (.leaf w13mb_5)) (.leaf w13mb_3))
def w13rb_0 : List ℤ := [2176624036883202049, 20460824799739905, 17587597281, 2167, 2, 2, 2, 0]
def w13rb_1 : List ℤ := [2176624036883202049, 20813822323326977, 18824085249, 2523, 2, 2, 0, 0]
def w13rb_2 : List ℤ := [2176624036883202049, 21167857484169217, 20128502785, 3, 2, 0, 0, 0]
def w13rb_3 : List ℤ := [2176624032588234753, 21522896593616897, 21503479841, 4, 0, 0, 0, 0]
def w13rb_4 : List ℤ := [2176624032588234753, 21878906734772225, 22951700033, 0, 0, 0, 0, 0]
def w13rb_5 : List ℤ := [2176624036883202049, 22235855829598209, 0, 0, 0, 0, 0, 0]
def w13rb_6 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w13rbT : RowTree := .node (.node (.node (.leaf w13rb_0) (.leaf w13rb_4)) (.node (.leaf w13rb_2) (.leaf w13rb_6))) (.node (.node (.leaf w13rb_1) (.leaf w13rb_5)) (.leaf w13rb_3))
def w13cc_0 : List ℤ := [303526383220790]
def w13cc_1 : List ℤ := [88119329543288, 1575026908591]
def w13cc_2 : List ℤ := [334924159014135, 367297643722, 1290289]
def w13cc_3 : List ℤ := [17762998999013, 18843776882, 14985713, 0]
def w13cc_4 : List ℤ := [304245069744458, 37907435964514, 1111063, 0, 0]
def w13cc_5 : List ℤ := [152684063088440, 7597824862, 74922714, 0, 0, 0]
def w13cc_6 : List ℤ := [341990982668103, 2780490838964, 2188663, 0, 0, 0, 0]
def w13ccT : RowTree := .node (.node (.node (.leaf w13cc_0) (.leaf w13cc_4)) (.node (.leaf w13cc_2) (.leaf w13cc_6))) (.node (.node (.leaf w13cc_1) (.leaf w13cc_5)) (.leaf w13cc_3))
def w13far_0 : List ℤ := [0]
def w13far_1 : List ℤ := [0]
def w13far_2 : List ℤ := [0]
def w13far_3 : List ℤ := [0]
def w13far_4 : List ℤ := [0]
def w13far_5 : List ℤ := [0]
def w13far_6 : List ℤ := [0]
def w13farT : RowTree := .node (.node (.node (.leaf w13far_0) (.leaf w13far_4)) (.node (.leaf w13far_2) (.leaf w13far_6))) (.node (.node (.leaf w13far_1) (.leaf w13far_5)) (.leaf w13far_3))
def w13Sigma : ℤ := 9382096988507150563
def w13Mu : ℤ := 7161358167556019608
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

def w14mb_0 : List ℤ := [4117712916915039863, 271053283811384661, 528143496026, 27, 0, 0, 0, 0]
def w14mb_1 : List ℤ := [36599277372044116572, 125034658289349245, 199019311941, 1, 0, 0, 0, 0]
def w14mb_2 : List ℤ := [12901280824433921220, 6246039305570093, 596934768150, 7, 0, 0, 0, 0]
def w14mb_3 : List ℤ := [36710057323087871913, 28933370565668204, 525231010572, 0, 0, 0, 0, 0]
def w14mb_4 : List ℤ := [30382861906545214447, 1786401140973865, 608090775883, 6, 0, 0, 0, 0]
def w14mb_5 : List ℤ := [33369551453941730072, 17353600897622759, 76141411663, 134, 0, 0, 0, 0]
def w14mb_6 : List ℤ := [3977472740553850899, 337178059330388206, 574184293714, 0, 0, 0, 0, 0]
def w14mb_7 : List ℤ := [27963491842928734111, 11211328933584508, 0, 0, 0, 0, 0, 0]
def w14mb_8 : List ℤ := [35990531208198367848, 0, 0, 0, 0, 0, 0, 0]
def w14mbT : RowTree := .node (.node (.node (.node (.leaf w14mb_0) (.leaf w14mb_8)) (.leaf w14mb_4)) (.node (.leaf w14mb_2) (.leaf w14mb_6))) (.node (.node (.leaf w14mb_1) (.leaf w14mb_5)) (.node (.leaf w14mb_3) (.leaf w14mb_7)))
def w14rb_0 : List ℤ := [2176624032588234753, 23672424780267521, 31389097697, 7, 2, 2, 2, 2]
def w14rb_1 : List ℤ := [2176624036883202049, 24033612001181697, 33336101441, 8, 2, 2, 2, 2]
def w14rb_2 : List ℤ := [2176624036883202049, 24395560236613633, 35376610049, 8, 2, 2, 2, 0]
def w14rb_3 : List ℤ := [2176624036883202049, 24758242173255681, 37513723905, 9, 2, 2, 0, 0]
def w14rb_4 : List ℤ := [2176624032588234753, 25121631168888833, 39750593793, 10, 2, 0, 0, 0]
def w14rb_5 : List ℤ := [2176624032588234753, 25485701051056129, 42090420417, 12, 0, 0, 0, 0]
def w14rb_6 : List ℤ := [2176624032588234753, 25850426385498113, 44536453377, 0, 0, 0, 0, 0]
def w14rb_7 : List ℤ := [2176624036883202049, 26215782207717377, 0, 0, 0, 0, 0, 0]
def w14rb_8 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w14rbT : RowTree := .node (.node (.node (.node (.leaf w14rb_0) (.leaf w14rb_8)) (.leaf w14rb_4)) (.node (.leaf w14rb_2) (.leaf w14rb_6))) (.node (.node (.leaf w14rb_1) (.leaf w14rb_5)) (.node (.leaf w14rb_3) (.leaf w14rb_7)))
def w14cc_0 : List ℤ := [28574058216770]
def w14cc_1 : List ℤ := [372237286779321, 40742024832863]
def w14cc_2 : List ℤ := [196043879814333, 1442672598840, 79385260]
def w14cc_3 : List ℤ := [375086749340634, 136839422172, 2296335, 0]
def w14cc_4 : List ℤ := [336915067417712, 331304368313, 13077763, 0, 0]
def w14cc_5 : List ℤ := [355438435449961, 22772898061, 6014209, 0, 0, 0]
def w14cc_6 : List ℤ := [9761707593595, 209693552281, 7751894, 0, 0, 0, 0]
def w14cc_7 : List ℤ := [284785979921562, 148351989001399, 920061, 0, 0, 0, 0, 0]
def w14cc_8 : List ℤ := [371077130444698, 168950778144, 252630264, 0, 0, 0, 0, 0]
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
def w14Sigma : ℤ := 3956005896159076862
def w14Mu : ℤ := 1727315608592074376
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

def w15mb_0 : List ℤ := [36323798092307404270, 17843570608142714, 940003252935, 3, 0, 0, 0, 0]
def w15mb_1 : List ℤ := [34937417981995485556, 4346393631396023, 986234352698, 86, 0, 0, 0, 0]
def w15mb_2 : List ℤ := [34882807568025590179, 102932576204438748, 606408297938, 68, 0, 0, 0, 0]
def w15mb_3 : List ℤ := [20235711278636197504, 74214443036083126, 705876772520, 0, 0, 0, 0, 0]
def w15mb_4 : List ℤ := [22387078807177961922, 330495571605751, 554546851500, 141, 0, 0, 0, 0]
def w15mb_5 : List ℤ := [16880721646842167984, 121707883030012784, 399423197999, 0, 0, 0, 0, 0]
def w15mb_6 : List ℤ := [11576624842902845652, 189336601485084284, 0, 0, 0, 0, 0, 0]
def w15mb_7 : List ℤ := [29262363079992111778, 0, 0, 0, 0, 0, 0, 0]
def w15mbT : RowTree := .node (.node (.node (.leaf w15mb_0) (.leaf w15mb_4)) (.node (.leaf w15mb_2) (.leaf w15mb_6))) (.node (.node (.leaf w15mb_1) (.leaf w15mb_5)) (.node (.leaf w15mb_3) (.leaf w15mb_7)))
def w15rb_0 : List ℤ := [2176624036883202049, 27683031384850433, 58476827777, 23, 2, 2, 2, 2]
def w15rb_1 : List ℤ := [2176624036883202049, 28051185176936449, 61631028929, 25, 2, 2, 2, 0]
def w15rb_2 : List ℤ := [2176624036883202049, 28419831346757633, 64915515905, 28, 2, 2, 0, 0]
def w15rb_3 : List ℤ := [2176624036883202049, 28788948654358529, 68333911937, 32, 2, 0, 0, 0]
def w15rb_4 : List ℤ := [2176624036883202049, 29158516430209025, 71889884545, 35, 0, 0, 0, 0]
def w15rb_5 : List ℤ := [2176624036883202049, 29528514306768897, 75587144065, 0, 0, 0, 0, 0]
def w15rb_6 : List ℤ := [2176624032588234753, 29898922587586561, 0, 0, 0, 0, 0, 0]
def w15rb_7 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w15rbT : RowTree := .node (.node (.node (.leaf w15rb_0) (.leaf w15rb_4)) (.node (.leaf w15rb_2) (.leaf w15rb_6))) (.node (.node (.leaf w15rb_1) (.leaf w15rb_5)) (.node (.leaf w15rb_3) (.leaf w15rb_7)))
def w15cc_0 : List ℤ := [252785723894707]
def w15cc_1 : List ℤ := [244142837687357, 214336172544]
def w15cc_2 : List ℤ := [243798500675124, 54056912722, 11291277]
def w15cc_3 : List ℤ := [122305521735090, 1282000108616, 12265984, 0]
def w15cc_4 : List ℤ := [146585019671874, 1842504682017, 7552667, 0, 0]
def w15cc_5 : List ℤ := [68931561163676, 6845865022, 17524639, 0, 0, 0]
def w15cc_6 : List ℤ := [20393516762418, 6376225236802, 13661919, 0, 0, 0, 0]
def w15cc_7 : List ℤ := [203250808184489, 33527829403063, 17594682, 0, 0, 0, 0, 0]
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
def w15Sigma : ℤ := 192440130172340683089324933
def w15Mu : ℤ := 155084117105139864521874630
def w15C (k i : ℕ) : ℤ := w15ccT.get2 i (i - k)
def w15Wt : List ℕ := [3444, 3444, 3444, 3444, 3444, 3444, 4096, 3444]
def w15wt (i : ℕ) : ℕ := w15Wt.getD i 1
theorem w15_check : gramBandCheck 8 (64 + 2 * 12) 48 8 8 (scaleBand w15wt w15mbT.get2)
    (scaleBand w15wt w15rbT.get2) (scaleFar w15wt 4096 (fun i => w15farT.get2 i 0)) w15Sigma w15C w15Mu = true := by decide +kernel
theorem w15_wt : ∀ i < 8, 0 < w15wt i ∧ w15wt i ≤ 4096 := by decide +kernel
theorem w15_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w15farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w15Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w15wt 4096 (fun i hi => (w15_wt i hi).1) (fun i hi => (w15_wt i hi).2) (by decide)
    (by decide) (by decide) w15_check W hWs hnear hfar x

def w16mb_0 : List ℤ := [29607940970713037464, 42607299436597496, 675740423676, 422, 0, 0, 0, 0]
def w16mb_1 : List ℤ := [15351611916464014722, 204673963701854711, 1308519173269, 1, 0, 0, 0, 0]
def w16mb_2 : List ℤ := [28130147253189986492, 798899485865265, 841244561199, 827, 0, 0, 0, 0]
def w16mb_3 : List ℤ := [17400768993669952058, 335213283326207131, 637354386235, 0, 0, 0, 0, 0]
def w16mb_4 : List ℤ := [12458667497646456137, 347193453669965222, 0, 0, 0, 0, 0, 0]
def w16mb_5 : List ℤ := [5806040294661421420, 0, 0, 0, 0, 0, 0, 0]
def w16mbT : RowTree := .node (.node (.node (.leaf w16mb_0) (.leaf w16mb_4)) (.leaf w16mb_2)) (.node (.node (.leaf w16mb_1) (.leaf w16mb_5)) (.leaf w16mb_3))
def w16rb_0 : List ℤ := [2176624032588234753, 31384277870444545, 96325580545, 67, 2, 2, 0, 0]
def w16rb_1 : List ℤ := [2176624036883202049, 31756455778451457, 100950837505, 74, 2, 0, 0, 0]
def w16rb_2 : List ℤ := [2176624032588234753, 32128934199951361, 105744517761, 82, 0, 0, 0, 0]
def w16rb_3 : List ℤ := [2176624036883202049, 32501696223510529, 110710655873, 0, 0, 0, 0, 0]
def w16rb_4 : List ℤ := [2176624032588234753, 32874725340348417, 0, 0, 0, 0, 0, 0]
def w16rb_5 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w16rbT : RowTree := .node (.node (.node (.leaf w16rb_0) (.leaf w16rb_4)) (.leaf w16rb_2)) (.node (.node (.leaf w16rb_1) (.leaf w16rb_5)) (.leaf w16rb_3))
def w16cc_0 : List ℤ := [320104015906612]
def w16cc_1 : List ℤ := [202729855116522, 571679668350]
def w16cc_2 : List ℤ := [309775905145748, 4336154508440, 9066687]
def w16cc_3 : List ℤ := [223370508232564, 11076158285, 27721852, 0]
def w16cc_4 : List ℤ := [169184730065493, 6445479756185, 11663650, 0, 0]
def w16cc_5 : List ℤ := [12414062564539, 8813942306323, 12255048, 0, 0, 0]
def w16ccT : RowTree := .node (.node (.node (.leaf w16cc_0) (.leaf w16cc_4)) (.leaf w16cc_2)) (.node (.node (.leaf w16cc_1) (.leaf w16cc_5)) (.leaf w16cc_3))
def w16far_0 : List ℤ := [0]
def w16far_1 : List ℤ := [0]
def w16far_2 : List ℤ := [0]
def w16far_3 : List ℤ := [0]
def w16far_4 : List ℤ := [0]
def w16far_5 : List ℤ := [0]
def w16farT : RowTree := .node (.node (.node (.leaf w16far_0) (.leaf w16far_4)) (.leaf w16far_2)) (.node (.node (.leaf w16far_1) (.leaf w16far_5)) (.leaf w16far_3))
def w16Sigma : ℤ := 5784573116690962394
def w16Mu : ℤ := 3542572556794214607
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

def w17mb_0 : List ℤ := [31149775644331984081, 62984062356143092, 1761059453209, 575, 0, 0, 0, 0]
def w17mb_1 : List ℤ := [27642941167000178345, 138274602103662887, 1237844066644, 1, 0, 0, 0, 0]
def w17mb_2 : List ℤ := [18582721904617779649, 266487885095258, 1265074821388, 932, 0, 0, 0, 0]
def w17mb_3 : List ℤ := [18358280393423243007, 185421712588115659, 2296003337600, 9, 0, 0, 0, 0]
def w17mb_4 : List ℤ := [31738594469762674972, 1765265010627727, 380625247338, 2600, 0, 0, 0, 0]
def w17mb_5 : List ℤ := [5093056143447496018, 438034884934244255, 2839223638188, 1001, 0, 0, 0, 0]
def w17mb_6 : List ℤ := [36161574123682861384, 157893747764986735, 1508822433512, 2715, 0, 0, 0, 0]
def w17mb_7 : List ℤ := [18382479244000118398, 392970054625835140, 532715467349, 0, 0, 0, 0, 0]
def w17mb_8 : List ℤ := [6216868986615564618, 94853799651748, 817208920858, 2609, 0, 0, 0, 0]
def w17mb_9 : List ℤ := [9276714570912217353, 316752664895093112, 849926579620, 3465, 0, 0, 0, 0]
def w17mb_10 : List ℤ := [9271326029413086339, 390279908863223929, 2724144119963, 1053, 0, 0, 0, 0]
def w17mb_11 : List ℤ := [28333387247446406143, 111564101245563431, 2337230711162, 0, 0, 0, 0, 0]
def w17mb_12 : List ℤ := [23361593152001699955, 706319187834530, 0, 0, 0, 0, 0, 0]
def w17mb_13 : List ℤ := [19256373540298718845, 0, 0, 0, 0, 0, 0, 0]
def w17mbT : RowTree := .node (.node (.node (.node (.leaf w17mb_0) (.leaf w17mb_8)) (.node (.leaf w17mb_4) (.leaf w17mb_12))) (.node (.node (.leaf w17mb_2) (.leaf w17mb_10)) (.leaf w17mb_6))) (.node (.node (.node (.leaf w17mb_1) (.leaf w17mb_9)) (.node (.leaf w17mb_5) (.leaf w17mb_13))) (.node (.node (.leaf w17mb_3) (.leaf w17mb_11)) (.leaf w17mb_7)))
def w17rb_0 : List ℤ := [2176624032588234753, 34369194946461697, 138272009729, 148, 2, 2, 2, 2]
def w17rb_1 : List ℤ := [2176624036883202049, 34743324447342593, 144359671553, 163, 2, 2, 2, 2]
def w17rb_2 : List ℤ := [2176624036883202049, 35117629505011713, 150649043969, 179, 2, 2, 2, 2]
def w17rb_3 : List ℤ := [2176624036883202049, 35492095892389889, 157144442625, 196, 2, 2, 2, 2]
def w17rb_4 : List ℤ := [2176624036883202049, 35866710053486593, 163850214145, 216, 2, 2, 2, 2]
def w17rb_5 : List ℤ := [2176624032588234753, 36241458499420161, 170770737409, 236, 2, 2, 2, 2]
def w17rb_6 : List ℤ := [2176624036883202049, 36616327875526657, 177910420737, 259, 2, 2, 2, 2]
def w17rb_7 : List ℤ := [2176624036883202049, 36991305498230785, 185273703681, 283, 2, 2, 2, 0]
def w17rb_8 : List ℤ := [2176624032588234753, 37366378616848385, 192865053953, 310, 2, 2, 0, 0]
def w17rb_9 : List ℤ := [2176624032588234753, 37741535151783937, 200688968193, 339, 2, 0, 0, 0]
def w17rb_10 : List ℤ := [2176624032588234753, 38116762956333057, 208749970945, 370, 0, 0, 0, 0]
def w17rb_11 : List ℤ := [2176624036883202049, 38492050286444545, 217052613633, 0, 0, 0, 0, 0]
def w17rb_12 : List ℤ := [2176624036883202049, 38867385733611521, 0, 0, 0, 0, 0, 0]
def w17rb_13 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w17rbT : RowTree := .node (.node (.node (.node (.leaf w17rb_0) (.leaf w17rb_8)) (.node (.leaf w17rb_4) (.leaf w17rb_12))) (.node (.node (.leaf w17rb_2) (.leaf w17rb_10)) (.leaf w17rb_6))) (.node (.node (.node (.leaf w17rb_1) (.leaf w17rb_9)) (.node (.leaf w17rb_5) (.leaf w17rb_13))) (.node (.node (.leaf w17rb_3) (.leaf w17rb_11)) (.leaf w17rb_7)))
def w17cc_0 : List ℤ := [334997412941922]
def w17cc_1 : List ℤ := [311466938409843, 807512170357]
def w17cc_2 : List ℤ := [241023047883475, 1906734880762, 22578362]
def w17cc_3 : List ℤ := [239015815947478, 4748608960, 17069227, 0]
def w17cc_4 : List ℤ := [338500003957399, 3331914201034, 22543300, 0, 0]
def w17cc_5 : List ℤ := [12182758589182, 22397689611, 41257769, 0, 0, 0]
def w17cc_6 : List ℤ := [331263950862604, 154426888739478, 4829462, 0, 0, 0, 0]
def w17cc_7 : List ℤ := [239197467553962, 2046687866340, 1000953321, 0, 0, 0, 0, 0]
def w17cc_8 : List ℤ := [70112121971657, 7056067566879, 19562476, 0, 0, 0, 0, 0]
def w17cc_9 : List ℤ := [134551893860452, 5809644075, 9565300, 0, 0, 0, 0, 0]
def w17cc_10 : List ℤ := [134073170634799, 10110911837223, 50061038, 0, 0, 0, 0, 0]
def w17cc_11 : List ℤ := [315894351170622, 12502420600682, 27130104, 0, 0, 0, 0, 0]
def w17cc_12 : List ℤ := [280332543161895, 1516845975365, 87266601, 0, 0, 0, 0, 0]
def w17cc_13 : List ℤ := [247228990101381, 10821325189, 31777490, 0, 0, 0, 0, 0]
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
def w17Sigma : ℤ := 5063750546651056069
def w17Mu : ℤ := 2809766864997700484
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

def w18mb_0 : List ℤ := [22484389380288169949, 129460206922887103, 3247911967534, 0, 0, 0, 0, 0]
def w18mb_1 : List ℤ := [27016604221984256354, 147378679325389702, 0, 0, 0, 0, 0, 0]
def w18mb_2 : List ℤ := [31051844106301094411, 0, 0, 0, 0, 0, 0, 0]
def w18mbT : RowTree := .node (.node (.leaf w18mb_0) (.leaf w18mb_2)) (.leaf w18mb_1)
def w18rb_0 : List ℤ := [2176624032588234753, 40368987569127425, 262351550465, 0, 0, 0, 0, 0]
def w18rb_1 : List ℤ := [2176624036883202049, 40744399923052545, 0, 0, 0, 0, 0, 0]
def w18rb_2 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w18rbT : RowTree := .node (.node (.leaf w18rb_0) (.leaf w18rb_2)) (.leaf w18rb_1)
def w18cc_0 : List ℤ := [29771466549778]
def w18cc_1 : List ℤ := [140812810612402, 18676518804927]
def w18cc_2 : List ℤ := [194065605195762, 4495172378383, 468558566]
def w18ccT : RowTree := .node (.node (.leaf w18cc_0) (.leaf w18cc_2)) (.leaf w18cc_1)
def w18far_0 : List ℤ := [0]
def w18far_1 : List ℤ := [0]
def w18far_2 : List ℤ := [0]
def w18farT : RowTree := .node (.node (.leaf w18far_0) (.leaf w18far_2)) (.leaf w18far_1)
def w18Sigma : ℤ := 22318766358113588308
def w18Mu : ℤ := 20061028933738161232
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

def w19mb_0 : List ℤ := [11534941626452555150, 405241139849666142, 3954623703619, 39, 0, 0, 0, 0]
def w19mb_1 : List ℤ := [27312486968394712280, 1811613668118465, 3537747115428, 5046, 0, 0, 0, 0]
def w19mb_2 : List ℤ := [23715346585435015418, 217365261371361438, 4330651329142, 4126, 0, 0, 0, 0]
def w19mb_3 : List ℤ := [27887787361057261179, 167837215431351580, 3330980880345, 0, 0, 0, 0, 0]
def w19mb_4 : List ℤ := [20700498938466050946, 121982047767791057, 0, 0, 0, 0, 0, 0]
def w19mb_5 : List ℤ := [24742548355049826555, 0, 0, 0, 0, 0, 0, 0]
def w19mbT : RowTree := .node (.node (.node (.leaf w19mb_0) (.leaf w19mb_4)) (.leaf w19mb_2)) (.node (.node (.leaf w19mb_1) (.leaf w19mb_5)) (.leaf w19mb_3))
def w19rb_0 : List ℤ := [2176624032588234753, 42245796338335745, 314388658177, 922, 2, 2, 0, 0]
def w19rb_1 : List ℤ := [2176624036883202049, 42621034746085377, 325656836609, 998, 2, 0, 0, 0]
def w19rb_2 : List ℤ := [2176624032588234753, 42996210742591489, 337223147009, 1079, 0, 0, 0, 0]
def w19rb_3 : List ℤ := [2176624036883202049, 43371315469484033, 349092433921, 0, 0, 0, 0, 0]
def w19rb_4 : List ℤ := [2176624036883202049, 43746340336828417, 0, 0, 0, 0, 0, 0]
def w19rb_5 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w19rbT : RowTree := .node (.node (.node (.leaf w19rb_0) (.leaf w19rb_4)) (.leaf w19rb_2)) (.node (.node (.leaf w19rb_1) (.leaf w19rb_5)) (.leaf w19rb_3))
def w19cc_0 : List ℤ := [21432756685952]
def w19cc_1 : List ℤ := [177853196130326, 68201488054829]
def w19cc_2 : List ℤ := [159399339726640, 30602280202, 665557355]
def w19cc_3 : List ℤ := [195009771101934, 4131050165377, 60259006, 0]
def w19cc_4 : List ℤ := [127528914364285, 2607284681635, 82304494, 0, 0]
def w19cc_5 : List ℤ := [169228856028496, 2897636803433, 51745504, 0, 0, 0]
def w19ccT : RowTree := .node (.node (.node (.leaf w19cc_0) (.leaf w19cc_4)) (.leaf w19cc_2)) (.node (.node (.leaf w19cc_1) (.leaf w19cc_5)) (.leaf w19cc_3))
def w19far_0 : List ℤ := [0]
def w19far_1 : List ℤ := [0]
def w19far_2 : List ℤ := [0]
def w19far_3 : List ℤ := [0]
def w19far_4 : List ℤ := [0]
def w19far_5 : List ℤ := [0]
def w19farT : RowTree := .node (.node (.node (.leaf w19far_0) (.leaf w19far_4)) (.leaf w19far_2)) (.node (.node (.leaf w19far_1) (.leaf w19far_5)) (.leaf w19far_3))
def w19Sigma : ℤ := 748944610408379782700400
def w19Mu : ℤ := 603972151874258026661026
def w19C (k i : ℕ) : ℤ := w19ccT.get2 i (i - k)
def w19Wt : List ℕ := [256, 215, 215, 215, 215, 215]
def w19wt (i : ℕ) : ℕ := w19Wt.getD i 1
theorem w19_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w19wt w19mbT.get2)
    (scaleBand w19wt w19rbT.get2) (scaleFar w19wt 256 (fun i => w19farT.get2 i 0)) w19Sigma w19C w19Mu = true := by decide +kernel
theorem w19_wt : ∀ i < 6, 0 < w19wt i ∧ w19wt i ≤ 256 := by decide +kernel
theorem w19_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w19farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w19Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w19wt 256 (fun i hi => (w19_wt i hi).1) (fun i hi => (w19_wt i hi).2) (by decide)
    (by decide) (by decide) w19_check W hWs hnear hfar x

def w20mb_0 : List ℤ := [9787380535951266014, 102214002585924898, 5195658412392, 4024, 0, 0, 0, 0]
def w20mb_1 : List ℤ := [27309652409162353958, 109319708843217127, 5283679960073, 78, 0, 0, 0, 0]
def w20mb_2 : List ℤ := [26874130669219570710, 1973712691766979, 4662744572468, 6772, 0, 0, 0, 0]
def w20mb_3 : List ℤ := [23075270528302447373, 158148297235205315, 6952960733531, 2897, 0, 0, 0, 0]
def w20mb_4 : List ℤ := [33265975270009163604, 63513247949622551, 7801582667417, 1482, 0, 0, 0, 0]
def w20mb_5 : List ℤ := [36124005598132214604, 30333434421407771, 4722129221372, 0, 0, 0, 0, 0]
def w20mb_6 : List ℤ := [21233124345171238986, 350182029773738753, 0, 0, 0, 0, 0, 0]
def w20mb_7 : List ℤ := [23244544575815571334, 0, 0, 0, 0, 0, 0, 0]
def w20mbT : RowTree := .node (.node (.node (.leaf w20mb_0) (.leaf w20mb_4)) (.node (.leaf w20mb_2) (.leaf w20mb_6))) (.node (.node (.leaf w20mb_1) (.leaf w20mb_5)) (.node (.leaf w20mb_3) (.leaf w20mb_7)))
def w20rb_0 : List ℤ := [2176624032588234753, 45245478069075969, 413154255873, 1700, 2, 2, 2, 2]
def w20rb_1 : List ℤ := [2176624032588234753, 45619982440071169, 426944076289, 1830, 2, 2, 2, 0]
def w20rb_2 : List ℤ := [2176624036883202049, 45994359572660225, 441071246849, 1968, 2, 2, 0, 0]
def w20rb_3 : List ℤ := [2176624032588234753, 46368602286194689, 455540736001, 2115, 2, 0, 0, 0]
def w20rb_4 : List ℤ := [2176624032588234753, 46742703400026113, 470357528065, 2273, 0, 0, 0, 0]
def w20rb_5 : List ℤ := [2176624036883202049, 47116655800614913, 485526617601, 0, 0, 0, 0, 0]
def w20rb_6 : List ℤ := [2176624036883202049, 47490452978401281, 0, 0, 0, 0, 0, 0]
def w20rb_7 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w20rbT : RowTree := .node (.node (.node (.leaf w20rb_0) (.leaf w20rb_4)) (.node (.leaf w20rb_2) (.leaf w20rb_6))) (.node (.node (.leaf w20rb_1) (.leaf w20rb_5)) (.node (.leaf w20rb_3) (.leaf w20rb_7)))
def w20cc_0 : List ℤ := [18166160485789]
def w20cc_1 : List ℤ := [145648245092963, 17086209194947]
def w20cc_2 : List ℤ := [143549018641583, 1611398041763, 868512183]
def w20cc_3 : List ℤ := [111584327742093, 29519427015, 77887601, 1]
def w20cc_4 : List ℤ := [185256291080582, 3042975086520, 69739444, 0, 0]
def w20cc_5 : List ℤ := [201154834316407, 736083598983, 133783840, 0, 0, 0]
def w20cc_6 : List ℤ := [92146661173245, 323763396248, 90416321, 0, 0, 0, 0]
def w20cc_7 : List ℤ := [113332555814949, 8159270343223, 50401617, 0, 0, 0, 0, 0]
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
def w20Sigma : ℤ := 636390227182345548795965
def w20Mu : ℤ := 491646480966912609438691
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

def w21mb_0 : List ℤ := [37484667599120655234, 18955893337042972, 3034763717467, 77594, 0, 0, 0, 0]
def w21mb_1 : List ℤ := [11703227515440991939, 1109705438454696172, 901462191944, 1945, 0, 0, 0, 0]
def w21mb_2 : List ℤ := [3338391899073948164, 26591724477119239, 10134704504524, 6007, 0, 0, 0, 0]
def w21mb_3 : List ℤ := [36632012350881906379, 76797619360225447, 9451205475960, 3033, 0, 0, 0, 0]
def w21mb_4 : List ℤ := [33129982211476015931, 36627121990871194, 10667453673963, 1125, 0, 0, 0, 0]
def w21mb_5 : List ℤ := [36334888262084311657, 12511022195171345, 4375141436114, 32037, 0, 0, 0, 0]
def w21mb_6 : List ℤ := [14532024990952884929, 338406102976041002, 4850392714937, 48251, 0, 0, 0, 0]
def w21mb_7 : List ℤ := [15646759457893745306, 483733690684069567, 7785462395322, 43383, 0, 0, 0, 0]
def w21mb_8 : List ℤ := [24259246407605382859, 413972362779411954, 3948780755784, 0, 0, 0, 0, 0]
def w21mb_9 : List ℤ := [11939471539076001540, 252306375211805586, 0, 0, 0, 0, 0, 0]
def w21mb_10 : List ℤ := [19157796370053122029, 0, 0, 0, 0, 0, 0, 0]
def w21mbT : RowTree := .node (.node (.node (.node (.leaf w21mb_0) (.leaf w21mb_8)) (.leaf w21mb_4)) (.node (.node (.leaf w21mb_2) (.leaf w21mb_10)) (.leaf w21mb_6))) (.node (.node (.node (.leaf w21mb_1) (.leaf w21mb_9)) (.leaf w21mb_5)) (.node (.leaf w21mb_3) (.leaf w21mb_7)))
def w21rb_0 : List ℤ := [2176624036883202049, 48983956518862849, 566832181249, 3451, 2, 2, 2, 2]
def w21rb_1 : List ℤ := [2176624036883202049, 49356879805022209, 584220591105, 3693, 2, 2, 2, 2]
def w21rb_2 : List ℤ := [2176624032588234753, 49729609884762113, 601996570625, 3949, 2, 2, 2, 2]
def w21rb_3 : List ℤ := [2176624036883202049, 50102141188046849, 620165191681, 4221, 2, 2, 2, 2]
def w21rb_4 : List ℤ := [2176624036883202049, 50474467876405249, 638731540481, 4510, 2, 2, 2, 0]
def w21rb_5 : List ℤ := [2176624036883202049, 50846584446910465, 657700704257, 4816, 2, 2, 0, 0]
def w21rb_6 : List ℤ := [2176624036883202049, 51218485597962241, 677077782529, 5139, 2, 0, 0, 0]
def w21rb_7 : List ℤ := [2176624036883202049, 51590165826633729, 696867873793, 5482, 0, 0, 0, 0]
def w21rb_8 : List ℤ := [2176624036883202049, 51961620166868993, 717076088833, 0, 0, 0, 0, 0]
def w21rb_9 : List ℤ := [2176624032588234753, 52332843451285505, 0, 0, 0, 0, 0, 0]
def w21rb_10 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w21rbT : RowTree := .node (.node (.node (.node (.leaf w21rb_0) (.leaf w21rb_8)) (.leaf w21rb_4)) (.node (.node (.leaf w21rb_2) (.leaf w21rb_10)) (.leaf w21rb_6))) (.node (.node (.node (.leaf w21rb_1) (.leaf w21rb_9)) (.leaf w21rb_5)) (.node (.leaf w21rb_3) (.leaf w21rb_7)))
def w21cc_0 : List ℤ := [122188981496935]
def w21cc_1 : List ℤ := [104566039796950, 143019917760]
def w21cc_2 : List ℤ := [6565375637948, 27675326410381, 37710415]
def w21cc_3 : List ℤ := [119905879295529, 6149687284782, 7947695, 0]
def w21cc_4 : List ℤ := [112177526485427, 343662769530, 2343796959, 0, 0]
def w21cc_5 : List ℤ := [119598240370087, 175256326040, 42308129, 1, 0, 0]
def w21cc_6 : List ℤ := [50995536308032, 56149321809, 51042507, 0, 0, 0, 0]
def w21cc_7 : List ℤ := [56442910838658, 3561911376170, 19635610, 0, 0, 0, 0, 0]
def w21cc_8 : List ℤ := [88316107927835, 4600168267878, 51053066, 0, 0, 0, 0, 0]
def w21cc_9 : List ℤ := [34661970423360, 2515983855201, 74037560, 1, 0, 0, 0, 0]
def w21cc_10 : List ℤ := [71378488456673, 3907076118687, 23999389, 0, 0, 0, 0, 0]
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
def w21Sigma : ℤ := 52848656947515706871837982
def w21Mu : ℤ := 15533225461527370782083996
def w21C (k i : ℕ) : ℤ := w21ccT.get2 i (i - k)
def w21Wt : List ℕ := [1448, 2487, 4096, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448]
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

def w22mb_0 : List ℤ := [20723494567037848240, 1083740554992181, 6700035995351, 97424, 0, 0, 0, 0]
def w22mb_1 : List ℤ := [17740305596476777616, 660852073303310575, 5714028877592, 51267, 0, 0, 0, 0]
def w22mb_2 : List ℤ := [14627312433408204438, 331581372318639456, 6506185283869, 507, 0, 0, 0, 0]
def w22mb_3 : List ℤ := [16213338566261527155, 3129094685562319, 11853865528917, 21722, 0, 0, 0, 0]
def w22mb_4 : List ℤ := [28897432366421267108, 124034642709503434, 2431842721075, 130115, 0, 0, 0, 0]
def w22mb_5 : List ℤ := [5789514305679282213, 708990525377650517, 15774874101581, 0, 0, 0, 0, 0]
def w22mb_6 : List ℤ := [36415440012898431714, 92337413399163064, 0, 0, 0, 0, 0, 0]
def w22mb_7 : List ℤ := [35705710193122221079, 0, 0, 0, 0, 0, 0, 0]
def w22mbT : RowTree := .node (.node (.node (.leaf w22mb_0) (.leaf w22mb_4)) (.node (.leaf w22mb_2) (.leaf w22mb_6))) (.node (.node (.leaf w22mb_1) (.leaf w22mb_5)) (.node (.leaf w22mb_3) (.leaf w22mb_7)))
def w22rb_0 : List ℤ := [2176624036883202049, 53815329997979649, 824568090625, 7993, 2, 2, 2, 2]
def w22rb_1 : List ℤ := [2176624036883202049, 54185326800797697, 847392546817, 8497, 2, 2, 2, 0]
def w22rb_2 : List ℤ := [2176624036883202049, 54555064697618433, 870670993409, 9029, 2, 2, 0, 0]
def w22rb_3 : List ℤ := [2176624036883202049, 54924539393474561, 894408561665, 9590, 2, 0, 0, 0]
def w22rb_4 : List ℤ := [2176624032588234753, 55293746861834241, 918610388993, 10182, 0, 0, 0, 0]
def w22rb_5 : List ℤ := [2176624032588234753, 55662682874839041, 943281614849, 0, 0, 0, 0, 0]
def w22rb_6 : List ℤ := [2176624036883202049, 56031343473065985, 0, 0, 0, 0, 0, 0]
def w22rb_7 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w22rbT : RowTree := .node (.node (.node (.leaf w22rb_0) (.leaf w22rb_4)) (.node (.leaf w22rb_2) (.leaf w22rb_6))) (.node (.node (.leaf w22rb_1) (.leaf w22rb_5)) (.node (.leaf w22rb_3) (.leaf w22rb_7)))
def w22cc_0 : List ℤ := [114069594204683]
def w22cc_1 : List ℤ := [91721593913235, 14385419646]
def w22cc_2 : List ℤ := [59826383125668, 10909372466519, 88935335]
def w22cc_3 : List ℤ := [77641076419334, 8391963632762, 94327417, 1]
def w22cc_4 : List ℤ := [158888948029744, 61005301574, 164664805, 1, 0]
def w22cc_5 : List ℤ := [15525898388303, 1990731834956, 389342607, 0, 0, 0]
def w22cc_6 : List ℤ := [151872804597240, 116452057133945, 23174421, 0, 0, 0, 0]
def w22cc_7 : List ℤ := [188925646831196, 918600181841, 2591031221, 1, 0, 0, 0, 0]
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
def w22Sigma : ℤ := 375682953925513440070123
def w22Mu : ℤ := 228718113223692978817082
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

def w23mb_0 : List ℤ := [34411589966709787599, 70111832927586357, 15205582780160, 29301, 0, 0, 0, 0]
def w23mb_1 : List ℤ := [30864116072561448194, 116396624699301552, 16942385230546, 36055, 0, 0, 0, 0]
def w23mb_2 : List ℤ := [33515062396815271986, 137132371534603210, 18213837263505, 0, 0, 0, 0, 0]
def w23mb_3 : List ℤ := [35071686323865578414, 15224995492753158, 0, 0, 0, 0, 0, 0]
def w23mb_4 : List ℤ := [34384700476553326034, 0, 0, 0, 0, 0, 0, 0]
def w23mbT : RowTree := .node (.node (.node (.leaf w23mb_0) (.leaf w23mb_4)) (.leaf w23mb_2)) (.node (.leaf w23mb_1) (.leaf w23mb_3))
def w23rb_0 : List ℤ := [2176624036883202049, 57503156287832065, 1073858445313, 14449, 2, 0, 0, 0]
def w23rb_1 : List ℤ := [2176624036883202049, 57870383642050561, 1101453905921, 15295, 0, 0, 0, 0]
def w23rb_2 : List ℤ := [2176624036883202049, 58237313771110401, 1129554700289, 0, 0, 0, 0, 0]
def w23rb_3 : List ℤ := [2176624032588234753, 58603943185350657, 0, 0, 0, 0, 0, 0]
def w23rb_4 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w23rbT : RowTree := .node (.node (.node (.leaf w23rb_0) (.leaf w23rb_4)) (.leaf w23rb_2)) (.node (.leaf w23rb_1) (.leaf w23rb_3))
def w23cc_0 : List ℤ := [129381242864830]
def w23cc_1 : List ℤ := [35344774885091, 2327447339497]
def w23cc_2 : List ℤ := [111522130611728, 14144057311248, 504767765]
def w23cc_3 : List ℤ := [138895118188611, 5281013986025, 2058776459, 1]
def w23cc_4 : List ℤ := [128914959715476, 470766389622, 701455710, 4, 0]
def w23ccT : RowTree := .node (.node (.node (.leaf w23cc_0) (.leaf w23cc_4)) (.leaf w23cc_2)) (.node (.leaf w23cc_1) (.leaf w23cc_3))
def w23far_0 : List ℤ := [0]
def w23far_1 : List ℤ := [0]
def w23far_2 : List ℤ := [0]
def w23far_3 : List ℤ := [0]
def w23far_4 : List ℤ := [0]
def w23farT : RowTree := .node (.node (.node (.leaf w23far_0) (.leaf w23far_4)) (.leaf w23far_2)) (.node (.leaf w23far_1) (.leaf w23far_3))
def w23Sigma : ℤ := 30573458133029204945
def w23Mu : ℤ := 28279991742030536897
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

def w24mb_0 : List ℤ := [6739906050235285542, 867327932870464053, 17006017078426, 77857, 0, 0, 0, 0]
def w24mb_1 : List ℤ := [28921557416581745652, 222202275331842960, 14558310887155, 28491, 0, 0, 0, 0]
def w24mb_2 : List ℤ := [24156728024212756001, 77655760083018961, 21062765296100, 84821, 0, 0, 0, 0]
def w24mb_3 : List ℤ := [34161930379544698080, 219805929651559358, 15737236050860, 867, 0, 0, 0, 0]
def w24mb_4 : List ℤ := [24896205839035607805, 2101458900104310, 8437135954495, 264299, 0, 0, 0, 0]
def w24mb_5 : List ℤ := [13102651120822573121, 617141899891985891, 20380519126974, 2317, 0, 0, 0, 0]
def w24mb_6 : List ℤ := [30776296158107457517, 5105892857053210, 3691405200237, 398299, 0, 0, 0, 0]
def w24mb_7 : List ℤ := [5476269948508924285, 846967255216145044, 25681668063763, 493174, 0, 0, 0, 0]
def w24mb_8 : List ℤ := [37077452771833901640, 1005467070536327811, 2287381572408, 204667, 0, 0, 0, 0]
def w24mb_9 : List ℤ := [3211069740271767563, 400392192537127232, 12206436869460, 382, 0, 0, 0, 0]
def w24mb_10 : List ℤ := [16782310255778472096, 703806271946644, 7919678487804, 342237, 0, 0, 0, 0]
def w24mb_11 : List ℤ := [10708425007669907724, 604879799239430860, 11180333480445, 311654, 0, 0, 0, 0]
def w24mb_12 : List ℤ := [14772309328194449720, 527004049790147972, 27953774630244, 150375, 0, 0, 0, 0]
def w24mb_13 : List ℤ := [35995715148546944476, 245566320209173779, 19949653951847, 15423, 0, 0, 0, 0]
def w24mb_14 : List ℤ := [25088521952474312863, 24169676194123395, 29597899758524, 159989, 0, 0, 0, 0]
def w24mb_15 : List ℤ := [36485545768687819894, 238647501084670783, 22854435686731, 0, 0, 0, 0, 0]
def w24mb_16 : List ℤ := [27507704808457296114, 284915491255153111, 0, 0, 0, 0, 0, 0]
def w24mb_17 : List ℤ := [22711884993751545344, 0, 0, 0, 0, 0, 0, 0]
def w24mbT : RowTree := .node (.node (.node (.node (.node (.leaf w24mb_0) (.leaf w24mb_16)) (.leaf w24mb_8)) (.node (.leaf w24mb_4) (.leaf w24mb_12))) (.node (.node (.leaf w24mb_2) (.leaf w24mb_10)) (.node (.leaf w24mb_6) (.leaf w24mb_14)))) (.node (.node (.node (.node (.leaf w24mb_1) (.leaf w24mb_17)) (.leaf w24mb_9)) (.node (.leaf w24mb_5) (.leaf w24mb_13))) (.node (.node (.leaf w24mb_3) (.leaf w24mb_11)) (.node (.leaf w24mb_7) (.leaf w24mb_15))))
def w24rb_0 : List ℤ := [2176624032588234753, 60067389873586177, 1277818109953, 21338, 2, 2, 2, 2]
def w24rb_1 : List ℤ := [2176624036883202049, 60432468401979393, 1309058504705, 22525, 2, 2, 2, 2]
def w24rb_2 : List ℤ := [2176624036883202049, 60797227760615425, 1340840065025, 23770, 2, 2, 2, 2]
def w24rb_3 : List ℤ := [2176624036883202049, 61161665198030849, 1373167884289, 25074, 2, 2, 2, 2]
def w24rb_4 : List ℤ := [2176624036883202049, 61525777895653377, 1406047066113, 26440, 2, 2, 2, 2]
def w24rb_5 : List ℤ := [2176624032588234753, 61889563236237313, 1439482689537, 27871, 2, 2, 2, 2]
def w24rb_6 : List ℤ := [2176624032588234753, 62253018468319233, 1473479845889, 29369, 2, 2, 2, 2]
def w24rb_7 : List ℤ := [2176624032588234753, 62616141243088897, 1508043610113, 30936, 2, 2, 2, 2]
def w24rb_8 : List ℤ := [2176624036883202049, 62978928943300609, 1543179053057, 32576, 2, 2, 2, 2]
def w24rb_9 : List ℤ := [2176624032588234753, 63341379153035265, 1578891237377, 34291, 2, 2, 2, 2]
def w24rb_10 : List ℤ := [2176624036883202049, 63703489724809217, 1615185219585, 36084, 2, 2, 2, 2]
def w24rb_11 : List ℤ := [2176624032588234753, 64065258108485633, 1652066048001, 37958, 2, 2, 2, 0]
def w24rb_12 : List ℤ := [2176624036883202049, 64426682223689729, 1689538764801, 39916, 2, 2, 0, 0]
def w24rb_13 : List ℤ := [2176624036883202049, 64787759721611265, 1727608399873, 41961, 2, 0, 0, 0]
def w24rb_14 : List ℤ := [2176624036883202049, 65148488656093185, 1766279985153, 44097, 0, 0, 0, 0]
def w24rb_15 : List ℤ := [2176624036883202049, 65508867013869569, 1805558525953, 0, 0, 0, 0, 0]
def w24rb_16 : List ℤ := [2176624036883202049, 65868892647456769, 0, 0, 0, 0, 0, 0]
def w24rb_17 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w24rbT : RowTree := .node (.node (.node (.node (.node (.leaf w24rb_0) (.leaf w24rb_16)) (.leaf w24rb_8)) (.node (.leaf w24rb_4) (.leaf w24rb_12))) (.node (.node (.leaf w24rb_2) (.leaf w24rb_10)) (.node (.leaf w24rb_6) (.leaf w24rb_14)))) (.node (.node (.node (.node (.leaf w24rb_1) (.leaf w24rb_17)) (.leaf w24rb_9)) (.node (.leaf w24rb_5) (.leaf w24rb_13))) (.node (.node (.leaf w24rb_3) (.leaf w24rb_11)) (.node (.leaf w24rb_7) (.leaf w24rb_15))))
def w24cc_0 : List ℤ := [54180622899674]
def w24cc_1 : List ℤ := [189321784945929, 24238539412587]
def w24cc_2 : List ℤ := [170913262960152, 1777052047819, 475253938]
def w24cc_3 : List ℤ := [210623451750654, 687961685188, 116433380, 2]
def w24cc_4 : List ℤ := [174153589556615, 1580154736510, 186597890, 0, 0]
def w24cc_5 : List ℤ := [111685853980031, 18269689919, 113132879, 1, 0, 0]
def w24cc_6 : List ℤ := [197896605671404, 8366695622067, 73355000, 0, 0, 0, 0]
def w24cc_7 : List ℤ := [30398822172040, 39054454549, 276302096, 2, 0, 0, 0, 0]
def w24cc_8 : List ℤ := [216625830681918, 42186837453685, 28243628, 0, 0, 0, 0, 0]
def w24cc_9 : List ℤ := [9884570667816, 11836020264931, 2154417933, 5, 0, 0, 0, 0]
def w24cc_10 : List ℤ := [85461712821034, 103297828758902, 15988045, 25, 0, 0, 0, 0]
def w24cc_11 : List ℤ := [94031557386371, 8663090837, 3149158955, 1, 0, 0, 0, 0]
def w24cc_12 : List ℤ := [122062591389348, 9740080757267, 140314665, 0, 0, 0, 0, 0]
def w24cc_13 : List ℤ := [216992171147828, 6537286505633, 180031390, 6, 0, 0, 0, 0]
def w24cc_14 : List ℤ := [174954996861368, 1713520071561, 346756795, 5, 0, 0, 0, 0]
def w24cc_15 : List ℤ := [218787073791506, 209174508461, 139206145, 2, 0, 0, 0, 0]
def w24cc_16 : List ℤ := [185122310427059, 1651590109715, 256154300, 0, 0, 0, 0, 0]
def w24cc_17 : List ℤ := [164636557828928, 2330366050588, 158167026, 1, 0, 0, 0, 0]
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
def w24Sigma : ℤ := 206812185699493890786590
def w24Mu : ℤ := 59249457152328744370557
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

def w25mb_0 : List ℤ := [32887262349999149446, 569791775787893774, 15102705281211, 805713, 0, 0, 0, 0]
def w25mb_1 : List ℤ := [16303958339246918616, 926367606301130843, 4918482974606, (-6), 0, 0, 0, 0]
def w25mb_2 : List ℤ := [5190858488277969747, (-5770838607018), 4653975642263, 926583, 0, 0, 0, 0]
def w25mb_3 : List ℤ := [4847984645484554863, 974642265574319121, 34939819471344, 124189, 0, 0, 0, 0]
def w25mb_4 : List ℤ := [35520108094738731750, 125353413233787698, 36856135200058, 46105, 0, 0, 0, 0]
def w25mb_5 : List ℤ := [36669975667660359921, 44624780315266067, 36339232357673, 0, 0, 0, 0, 0]
def w25mb_6 : List ℤ := [35444318192371757557, 79093527388103027, 0, 0, 0, 0, 0, 0]
def w25mb_7 : List ℤ := [27344714174080897303, 0, 0, 0, 0, 0, 0, 0]
def w25mbT : RowTree := .node (.node (.node (.leaf w25mb_0) (.leaf w25mb_4)) (.node (.leaf w25mb_2) (.leaf w25mb_6))) (.node (.node (.leaf w25mb_1) (.leaf w25mb_5)) (.node (.leaf w25mb_3) (.leaf w25mb_7)))
def w25rb_0 : List ℤ := [2176624032588234753, 67305430358949889, 2011230547969, 59007, 2, 2, 2, 2]
def w25rb_1 : List ℤ := [2176624036883202049, 67663664387194881, 2054255656961, 61876, 2, 2, 2, 0]
def w25rb_2 : List ℤ := [2176624032588234753, 68021535020941313, 2097922572289, 64865, 2, 2, 0, 0]
def w25rb_3 : List ℤ := [2176624032588234753, 68379040179814401, 2142236229633, 67979, 2, 0, 0, 0]
def w25rb_4 : List ℤ := [2176624036883202049, 68736178655854593, 2187201552385, 71221, 0, 0, 0, 0]
def w25rb_5 : List ℤ := [2176624036883202049, 69092948838449153, 2232823459841, 0, 0, 0, 0, 0]
def w25rb_6 : List ℤ := [2176624032588234753, 69449348982767617, 0, 0, 0, 0, 0, 0]
def w25rb_7 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w25rbT : RowTree := .node (.node (.node (.leaf w25rb_0) (.leaf w25rb_4)) (.node (.leaf w25rb_2) (.leaf w25rb_6))) (.node (.node (.leaf w25rb_1) (.leaf w25rb_5)) (.node (.leaf w25rb_3) (.leaf w25rb_7)))
def w25cc_0 : List ℤ := [347800210049295]
def w25cc_1 : List ℤ := [222261364965060, 7036329972865]
def w25cc_2 : List ℤ := [37358947463104, 17901074536590, 186502548]
def w25cc_3 : List ℤ := [15505953451366, (-708985766), 95044514, 10]
def w25cc_4 : List ℤ := [243089102216428, 269964479736750, 535043799, 0, 0]
def w25cc_5 : List ℤ := [370005204160856, 2204031816615, 9677920318, 107, 0, 0]
def w25cc_6 : List ℤ := [362823963151804, 517994165104, 651184626, 34, 0, 0, 0]
def w25cc_7 : List ℤ := [311688686532033, 936277449829, 421820593, 1, 0, 0, 0, 0]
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
def w25Sigma : ℤ := 4794143817781969065
def w25Mu : ℤ := 2478975300170748752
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

def w26mb_0 : List ℤ := [14540999498207784969, 548183156082189263, 6669779756992, 1311910, 0, 0, 0, 0]
def w26mb_1 : List ℤ := [5896606758297968071, 995918825165888931, 43170420714162, 1567482, 0, 0, 0, 0]
def w26mb_2 : List ℤ := [37273739421723984795, 1147386026606525841, 3853424162749, 44840, 0, 0, 0, 0]
def w26mb_3 : List ℤ := [3248843196734882580, 31837717697355260, 44259724075460, 363487, 0, 0, 0, 0]
def w26mb_4 : List ℤ := [36747651522608878090, 246557989038055816, 35674294297624, 8974, 0, 0, 0, 0]
def w26mb_5 : List ℤ := [29003638626342614489, 5773839673520667, 18493455009716, 1000637, 0, 0, 0, 0]
def w26mb_6 : List ℤ := [14802333942221560163, 623588617143012540, 46650505338587, 50909, 0, 0, 0, 0]
def w26mb_7 : List ℤ := [36523441208246692058, 30369653198903393, 29862820078353, 656074, 0, 0, 0, 0]
def w26mb_8 : List ℤ := [22982843900490672414, 378352147808143155, 48915129769266, 0, 0, 0, 0, 0]
def w26mb_9 : List ℤ := [36865100407440282798, 195021932550716341, 0, 0, 0, 0, 0, 0]
def w26mb_10 : List ℤ := [32970773627401936606, 0, 0, 0, 0, 0, 0, 0]
def w26mbT : RowTree := .node (.node (.node (.node (.leaf w26mb_0) (.leaf w26mb_8)) (.leaf w26mb_4)) (.node (.node (.leaf w26mb_2) (.leaf w26mb_10)) (.leaf w26mb_6))) (.node (.node (.node (.leaf w26mb_1) (.leaf w26mb_9)) (.leaf w26mb_5)) (.node (.leaf w26mb_3) (.leaf w26mb_7)))
def w26rb_0 : List ℤ := [2176624032588234753, 70871222199517185, 2470952841217, 93635, 2, 2, 2, 2]
def w26rb_1 : List ℤ := [2176624032588234753, 71225751885578241, 2520616763393, 97910, 2, 2, 2, 2]
def w26rb_2 : List ℤ := [2176624036883202049, 71579903480299521, 2570971328513, 102352, 2, 2, 2, 2]
def w26rb_3 : List ℤ := [2176624032588234753, 71933675775721473, 2622021365761, 106967, 2, 2, 2, 2]
def w26rb_4 : List ℤ := [2176624036883202049, 72287067966537729, 2673771663361, 111761, 2, 2, 2, 0]
def w26rb_5 : List ℤ := [2176624032588234753, 72640078442135553, 2726227021825, 116740, 2, 2, 0, 0]
def w26rb_6 : List ℤ := [2176624036883202049, 72992706128773121, 2779392208897, 121909, 2, 0, 0, 0]
def w26rb_7 : List ℤ := [2176624036883202049, 73344949952708609, 2833272000513, 127275, 0, 0, 0, 0]
def w26rb_8 : List ℤ := [2176624036883202049, 73696809108635649, 2887871135745, 0, 0, 0, 0, 0]
def w26rb_9 : List ℤ := [2176624036883202049, 74048282657030145, 0, 0, 0, 0, 0, 0]
def w26rb_10 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w26rbT : RowTree := .node (.node (.node (.node (.leaf w26rb_0) (.leaf w26rb_8)) (.leaf w26rb_4)) (.node (.node (.leaf w26rb_2) (.leaf w26rb_10)) (.leaf w26rb_6))) (.node (.node (.node (.leaf w26rb_1) (.leaf w26rb_9)) (.leaf w26rb_5)) (.node (.leaf w26rb_3) (.leaf w26rb_7)))
def w26cc_0 : List ℤ := [120820458400290]
def w26cc_1 : List ℤ := [36792462928554, 6869930037826]
def w26cc_2 : List ℤ := [217152745408056, 40985668378575, 83586881]
def w26cc_3 : List ℤ := [6408231056952, 13473781895210, 2992201961, 28]
def w26cc_4 : List ℤ := [218804792325677, 12669670272627, 26868808, 65, 0]
def w26cc_5 : List ℤ := [190738174984845, 1705177850143, 17613027922, 0, 0, 0]
def w26cc_6 : List ℤ := [121983911672478, 45832473057, 246868485, 145, 0, 0, 0]
def w26cc_7 : List ℤ := [218421552151295, 7740387923313, 146807262, 0, 0, 0, 0, 0]
def w26cc_8 : List ℤ := [165119250105774, 210508248038, 579056450, 8, 0, 0, 0, 0]
def w26cc_9 : List ℤ := [219706724747818, 3469489436799, 207015296, 1, 0, 0, 0, 0]
def w26cc_10 : List ℤ := [206146289857165, 1344017499727, 448551805, 5, 0, 0, 0, 0]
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
def w26Sigma : ℤ := 209519455673464709576294
def w26Mu : ℤ := 61287622567401654014316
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

def w27mb_0 : List ℤ := [25181578531909285809, 498854496165497521, 44363903845011, 65357, 0, 0, 0, 0]
def w27mb_1 : List ℤ := [30410474194711507711, 30364670885684218, 53157007795948, 1586070, 0, 0, 0, 0]
def w27mb_2 : List ℤ := [35827850716110692839, 708793207771241296, 21371927514232, 87346, 0, 0, 0, 0]
def w27mb_3 : List ℤ := [14102256266596756912, 37869106136128661, 56635192544768, 493080, 0, 0, 0, 0]
def w27mb_4 : List ℤ := [36790650502705946761, 204880206627873402, 50989388465070, 51492, 0, 0, 0, 0]
def w27mb_5 : List ℤ := [32495287396277496473, 20560150749801357, 50457292741886, 438930, 0, 0, 0, 0]
def w27mb_6 : List ℤ := [31640182914442566288, 168019002398545846, 4696518048144, 3865308, 0, 0, 0, 0]
def w27mb_7 : List ℤ := [2901230139747031425, 1437608271249644156, 51968525659647, 695176, 0, 0, 0, 0]
def w27mb_8 : List ℤ := [31378969495430421464, 250989955908833086, 47950735000905, 3358282, 0, 0, 0, 0]
def w27mb_9 : List ℤ := [28441826257151525362, 1165697256875718059, 7731526802924, 34482, 0, 0, 0, 0]
def w27mb_10 : List ℤ := [4495432374808561808, 11655594318353195, 56528941927587, 495875, 0, 0, 0, 0]
def w27mb_11 : List ℤ := [32438515717144981883, 159083283196927671, 19501524870817, 2591860, 0, 0, 0, 0]
def w27mb_12 : List ℤ := [11016811385054471844, 805961038886586823, 38458457196769, 4444496, 0, 0, 0, 0]
def w27mb_13 : List ℤ := [21334298977033022280, 1340161594008466760, 16606288553963, 5058, 0, 0, 0, 0]
def w27mb_14 : List ℤ := [9013332369584931103, 1488670693927875, 35410238071664, 2639287, 0, 0, 0, 0]
def w27mb_15 : List ℤ := [18982382848423980634, 741901559152047267, 55628324211513, 4484487, 0, 0, 0, 0]
def w27mb_16 : List ℤ := [29228416532298788277, 1221803745000073293, 8381162990045, 4940, 0, 0, 0, 0]
def w27mb_17 : List ℤ := [4319568846628834946, 1315672399867793, 36258880566432, 2095364, 0, 0, 0, 0]
def w27mb_18 : List ℤ := [18473320054024648507, 530402668192002686, 31755149575398, 2574792, 0, 0, 0, 0]
def w27mb_19 : List ℤ := [15912418316751083980, 630627370862463948, 53183256468527, 2002423, 0, 0, 0, 0]
def w27mb_20 : List ℤ := [26188796626912855781, 475624109086619343, 68202311100333, 4799817, 0, 0, 0, 0]
def w27mb_21 : List ℤ := [32962571803787502161, 1106839614327799391, 13994938292362, 990618, 0, 0, 0, 0]
def w27mb_22 : List ℤ := [6638264207589517228, 221930348929315497, 64577042661316, 41461, 0, 0, 0, 0]
def w27mb_23 : List ℤ := [30191409666079974683, 8845947296954882, 11218978418874, 7281753, 0, 0, 0, 0]
def w27mb_24 : List ℤ := [5181781737879700116, 1518285693229414924, 59210140043151, 51161, 0, 0, 0, 0]
def w27mb_25 : List ℤ := [26786180314182723791, 10332401102081579, 60260984529804, 1607791, 0, 0, 0, 0]
def w27mb_26 : List ℤ := [26893888832714009189, 312692306524240516, 61879378417847, 3794382, 0, 0, 0, 0]
def w27mb_27 : List ℤ := [27174871054711576301, 718783531678316839, 53264741706039, 1377714, 0, 0, 0, 0]
def w27mb_28 : List ℤ := [22956983634740660757, 254086905819659191, 69500399444178, 0, 0, 0, 0, 0]
def w27mb_29 : List ℤ := [29496349061925119135, 1074364705581684217, 0, 0, 0, 0, 0, 0]
def w27mb_30 : List ℤ := [7803438956585894123, 0, 0, 0, 0, 0, 0, 0]
def w27mbT : RowTree := .node (.node (.node (.node (.node (.leaf w27mb_0) (.leaf w27mb_16)) (.node (.leaf w27mb_8) (.leaf w27mb_24))) (.node (.node (.leaf w27mb_4) (.leaf w27mb_20)) (.node (.leaf w27mb_12) (.leaf w27mb_28)))) (.node (.node (.node (.leaf w27mb_2) (.leaf w27mb_18)) (.node (.leaf w27mb_10) (.leaf w27mb_26))) (.node (.node (.leaf w27mb_6) (.leaf w27mb_22)) (.node (.leaf w27mb_14) (.leaf w27mb_30))))) (.node (.node (.node (.node (.leaf w27mb_1) (.leaf w27mb_17)) (.node (.leaf w27mb_9) (.leaf w27mb_25))) (.node (.node (.leaf w27mb_5) (.leaf w27mb_21)) (.node (.leaf w27mb_13) (.leaf w27mb_29)))) (.node (.node (.node (.leaf w27mb_3) (.leaf w27mb_19)) (.node (.leaf w27mb_11) (.leaf w27mb_27))) (.node (.node (.leaf w27mb_7) (.leaf w27mb_23)) (.leaf w27mb_15))))
def w27rb_0 : List ℤ := [2176624036883202049, 75450300239970305, 3171822256129, 163953, 2, 2, 2, 2]
def w27rb_1 : List ℤ := [2176624036883202049, 75799831120969729, 3230836416513, 170877, 2, 2, 2, 2]
def w27rb_2 : List ℤ := [2176624032588234753, 76148971159945217, 3290602774529, 178050, 2, 2, 2, 2]
def w27rb_3 : List ℤ := [2176624032588234753, 76497719148937217, 3351125950465, 185482, 2, 2, 2, 2]
def w27rb_4 : List ℤ := [2176624036883202049, 76846074685292545, 3412410576897, 193179, 2, 2, 2, 2]
def w27rb_5 : List ℤ := [2176624032588234753, 77194036963704833, 3474461241345, 201150, 2, 2, 2, 2]
def w27rb_6 : List ℤ := [2176624036883202049, 77541605313085441, 3537282543617, 209402, 2, 2, 2, 2]
def w27rb_7 : List ℤ := [2176624032588234753, 77888779196563457, 3600879054849, 217944, 2, 2, 2, 2]
def w27rb_8 : List ℤ := [2176624032588234753, 78235557808832513, 3665255321601, 226784, 2, 2, 2, 2]
def w27rb_9 : List ℤ := [2176624036883202049, 78581940478803969, 3730415890433, 235930, 2, 2, 2, 2]
def w27rb_10 : List ℤ := [2176624032588234753, 78927926803824641, 3796365291521, 245392, 2, 2, 2, 2]
def w27rb_11 : List ℤ := [2176624032588234753, 79273516247023617, 3863108022273, 255178, 2, 2, 2, 2]
def w27rb_12 : List ℤ := [2176624036883202049, 79618708405747713, 3930648576001, 265298, 2, 2, 2, 2]
def w27rb_13 : List ℤ := [2176624036883202049, 79963502474690561, 3998991429633, 275761, 2, 2, 2, 2]
def w27rb_14 : List ℤ := [2176624032588234753, 80307898051198977, 4068141051905, 286576, 2, 2, 2, 2]
def w27rb_15 : List ℤ := [2176624036883202049, 80651895001055233, 4138101862401, 297753, 2, 2, 2, 2]
def w27rb_16 : List ℤ := [2176624036883202049, 80995492384735233, 4208878313473, 309302, 2, 2, 2, 2]
def w27rb_17 : List ℤ := [2176624032588234753, 81338690068021249, 4280474804225, 321234, 2, 2, 2, 2]
def w27rb_18 : List ℤ := [2176624036883202049, 81681487916695553, 4352895721473, 333559, 2, 2, 2, 2]
def w27rb_19 : List ℤ := [2176624032588234753, 82023885259669505, 4426145464321, 346286, 2, 2, 2, 2]
def w27rb_20 : List ℤ := [2176624036883202049, 82365881694289921, 4500228349953, 359428, 2, 2, 2, 2]
def w27rb_21 : List ℤ := [2176624032588234753, 82707477086339073, 4575148736513, 372996, 2, 2, 2, 2]
def w27rb_22 : List ℤ := [2176624032588234753, 83048671167381505, 4650910965761, 386999, 2, 2, 2, 2]
def w27rb_23 : List ℤ := [2176624036883202049, 83389463534764033, 4727519330305, 401451, 2, 2, 2, 2]
def w27rb_24 : List ℤ := [2176624032588234753, 83729854054268929, 4804978130945, 416363, 2, 2, 2, 0]
def w27rb_25 : List ℤ := [2176624032588234753, 84069842323243009, 4883291619329, 431746, 2, 2, 0, 0]
def w27rb_26 : List ℤ := [2176624036883202049, 84409428341686273, 4962464071681, 447614, 2, 0, 0, 0]
def w27rb_27 : List ℤ := [2176624036883202049, 84748611975380993, 5042499723265, 463978, 0, 0, 0, 0]
def w27rb_28 : List ℤ := [2176624032588234753, 85087392553238529, 5123402776577, 0, 0, 0, 0, 0]
def w27rb_29 : List ℤ := [2176624032588234753, 85425770477912065, 0, 0, 0, 0, 0, 0]
def w27rb_30 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w27rbT : RowTree := .node (.node (.node (.node (.node (.leaf w27rb_0) (.leaf w27rb_16)) (.node (.leaf w27rb_8) (.leaf w27rb_24))) (.node (.node (.leaf w27rb_4) (.leaf w27rb_20)) (.node (.leaf w27rb_12) (.leaf w27rb_28)))) (.node (.node (.node (.leaf w27rb_2) (.leaf w27rb_18)) (.node (.leaf w27rb_10) (.leaf w27rb_26))) (.node (.node (.leaf w27rb_6) (.leaf w27rb_22)) (.node (.leaf w27rb_14) (.leaf w27rb_30))))) (.node (.node (.node (.node (.leaf w27rb_1) (.leaf w27rb_17)) (.node (.leaf w27rb_9) (.leaf w27rb_25))) (.node (.node (.leaf w27rb_5) (.leaf w27rb_21)) (.node (.leaf w27rb_13) (.leaf w27rb_29)))) (.node (.node (.node (.leaf w27rb_3) (.leaf w27rb_19)) (.node (.leaf w27rb_11) (.leaf w27rb_27))) (.node (.node (.leaf w27rb_7) (.leaf w27rb_23)) (.leaf w27rb_15))))
def w27cc_0 : List ℤ := [179874530965282]
def w27cc_1 : List ℤ := [200349047786525, 4199246054913]
def w27cc_2 : List ℤ := [219906675551007, 229474054300, 373445463]
def w27cc_3 : List ℤ := [124251564550558, 4880318919194, 401735629, 1]
def w27cc_4 : List ℤ := [223191600064864, 461471468752, 147154106, 12, 0]
def w27cc_5 : List ℤ := [208105540883611, 1389916845232, 690162919, 1, 0, 0]
def w27cc_6 : List ℤ := [204777177052067, 149590168088, 345914737, 6, 0, 0, 0]
def w27cc_7 : List ℤ := [18646207558523, 2092378458225, 618306462, 1, 0, 0, 0, 0]
def w27cc_8 : List ℤ := [53654777046232, 196613585810096, 34726543, 3, 0, 0, 0, 0]
def w27cc_9 : List ℤ := [192661150102518, 7056919674266, 7107442675, 29, 0, 0, 0, 0]
def w27cc_10 : List ℤ := [28720419380284, 9161284767126, 1353174698, 95, 0, 0, 0, 0]
def w27cc_11 : List ℤ := [207887497336299, 614464862794, 60762859, 95, 0, 0, 0, 0]
def w27cc_12 : List ℤ := [103825145499103, 1158670578454, 2980212184, 0, 0, 0, 0, 0]
def w27cc_13 : List ℤ := [162061610933919, 11753806792133, 142038902, 26, 0, 0, 0, 0]
def w27cc_14 : List ℤ := [87112463868503, 12521106569000, 560862516, 19, 0, 0, 0, 0]
def w27cc_15 : List ℤ := [151125417047790, 25853002358, 155152766, 65, 0, 0, 0, 0]
def w27cc_16 : List ℤ := [195695085131815, 7433200916737, 615482424, 0, 0, 0, 0, 0]
def w27cc_17 : List ℤ := [23363137469342, 9453392009157, 557346876, 46, 0, 0, 0, 0]
def w27cc_18 : List ℤ := [148542823699973, 85241295596, 64847235, 45, 0, 0, 0, 0]
def w27cc_19 : List ℤ := [134748416693872, 5406559950395, 2349905155, 0, 0, 0, 0, 0]
def w27cc_20 : List ℤ := [183562058779224, 7086233454640, 323690232, 136, 0, 0, 0, 0]
def w27cc_21 : List ℤ := [209726694307031, 3923245572912, 597610695, 26, 0, 0, 0, 0]
def w27cc_22 : List ℤ := [63851416680993, 7990933514920, 562578690, 23, 0, 0, 0, 0]
def w27cc_23 : List ℤ := [199436648952774, 5262743718384, 101037916, 40, 0, 0, 0, 0]
def w27cc_24 : List ℤ := [43971190660658, 67118940888, 1531350911, 7, 0, 0, 0, 0]
def w27cc_25 : List ℤ := [178637047565325, 52282022473137, 85175649, 1, 0, 0, 0, 0]
def w27cc_26 : List ℤ := [186565414880333, 86981637461, 2038895508, 55, 0, 0, 0, 0]
def w27cc_27 : List ℤ := [187682286793371, 2537775051158, 510777545, 2, 0, 0, 0, 0]
def w27cc_28 : List ℤ := [169734910565939, 5798844056569, 502206016, 14, 0, 0, 0, 0]
def w27cc_29 : List ℤ := [196822129197531, 2266602702580, 429718098, 31, 0, 0, 0, 0]
def w27cc_30 : List ℤ := [77190851603560, 8265031981399, 619987925, 11, 0, 0, 0, 0]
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
def w27Sigma : ℤ := 184763022828258482677104
def w27Mu : ℤ := 36067407790852764395026
def w27C (k i : ℕ) : ℤ := w27ccT.get2 i (i - k)
def w27Wt : List ℕ := [152, 152, 152, 152, 152, 152, 152, 256, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152]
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

def w28mb_0 : List ℤ := [15098846220342694802, 44409129416652352, 94733418037310, 3823400, 0, 0, 0, 0]
def w28mb_1 : List ℤ := [36649463005337276367, 564931182536121118, 56410971150360, 83761, 0, 0, 0, 0]
def w28mb_2 : List ℤ := [21453396726627748581, 12031187458680426, 79735879847922, 1904216, 0, 0, 0, 0]
def w28mb_3 : List ℤ := [29940272279082241724, 262591643318189418, 82360900228071, 1941774, 0, 0, 0, 0]
def w28mb_4 : List ℤ := [30457904530843169593, 259872363780127844, 92466058955517, 1276559, 0, 0, 0, 0]
def w28mb_5 : List ℤ := [33671689933094495789, 165506403332705629, 22094393654414, 0, 0, 0, 0, 0]
def w28mb_6 : List ℤ := [7941645454111611159, 2281125557423928668, 0, 0, 0, 0, 0, 0]
def w28mb_7 : List ℤ := [8945358358902806682, 0, 0, 0, 0, 0, 0, 0]
def w28mbT : RowTree := .node (.node (.node (.leaf w28mb_0) (.leaf w28mb_4)) (.node (.leaf w28mb_2) (.leaf w28mb_6))) (.node (.node (.leaf w28mb_1) (.leaf w28mb_5)) (.node (.leaf w28mb_3) (.leaf w28mb_7)))
def w28rb_0 : List ℤ := [2176624032588234753, 87111611982020609, 5627270979585, 593528, 2, 2, 2, 2]
def w28rb_1 : List ℤ := [2176624032588234753, 87447570229493761, 5714362621953, 614343, 2, 2, 2, 0]
def w28rb_2 : List ℤ := [2176624036883202049, 87783124884258817, 5802354810881, 635778, 2, 2, 0, 0]
def w28rb_3 : List ℤ := [2176624036883202049, 88118275946315777, 5891251576833, 657849, 2, 0, 0, 0]
def w28rb_4 : List ℤ := [2176624036883202049, 88453023549882369, 5981056991233, 680570, 0, 0, 0, 0]
def w28rb_5 : List ℤ := [2176624036883202049, 88787367426523137, 6071775068161, 0, 0, 0, 0, 0]
def w28rb_6 : List ℤ := [2176624032588234753, 89121308113108993, 0, 0, 0, 0, 0, 0]
def w28rb_7 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w28rbT : RowTree := .node (.node (.node (.leaf w28rb_0) (.leaf w28rb_4)) (.node (.leaf w28rb_2) (.leaf w28rb_6))) (.node (.node (.leaf w28rb_1) (.leaf w28rb_5)) (.node (.leaf w28rb_3) (.leaf w28rb_7)))
def w28cc_0 : List ℤ := [197543490700451]
def w28cc_1 : List ℤ := [362223836772583, 965538058541]
def w28cc_2 : List ℤ := [256695644297639, 6698507161759, 2059682811]
def w28cc_3 : List ℤ := [319977272342273, 201285363955, 668877229, 83]
def w28cc_4 : List ℤ := [323409040523425, 3524694874294, 1334120792, 1, 0]
def w28cc_5 : List ℤ := [344084508656892, 3451169470049, 1105507808, 32, 0, 0]
def w28cc_6 : List ℤ := [88821436939113, 2065888855073, 1227976492, 26, 0, 0, 0]
def w28cc_7 : List ℤ := [20464539772870, 110303992314067, 275788929, 17, 0, 0, 0, 0]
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
def w28Sigma : ℤ := 6103793146004485048
def w28Mu : ℤ := 3749254456818813241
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

def w29mb_0 : List ℤ := [25035033184262479223, 788749921354672699, 77832023917947, 1241629, 0, 0, 0, 0]
def w29mb_1 : List ℤ := [25499383711075528434, 132443094637686678, 109624551781320, 997186, 0, 0, 0, 0]
def w29mb_2 : List ℤ := [35426214699716010449, 102995568235058587, 115754651124879, 7151865, 0, 0, 0, 0]
def w29mb_3 : List ℤ := [36882683472687894120, 717828442619787155, 56873362752304, 853010, 0, 0, 0, 0]
def w29mb_4 : List ℤ := [17832561747163850084, 83502651194345762, 118727469832791, 567831, 0, 0, 0, 0]
def w29mb_5 : List ℤ := [36755701422431959633, 53270615042078677, 11888237778990, 16085349, 0, 0, 0, 0]
def w29mb_6 : List ℤ := [3639752837989395230, 1476037936841458874, 69309523032390, 17535079, 0, 0, 0, 0]
def w29mb_7 : List ℤ := [20886494426888133226, 1566060518573957706, 38145941159826, 1513554, 0, 0, 0, 0]
def w29mb_8 : List ℤ := [11293658374453682414, 132202166547516320, 122574449827514, 16756854, 0, 0, 0, 0]
def w29mb_9 : List ℤ := [35848362117393050050, 1416125902542792268, 18014956750520, 12869, 0, 0, 0, 0]
def w29mb_10 : List ℤ := [5182932061262555762, 1067591489630316, 54444709018449, 9917869, 0, 0, 0, 0]
def w29mb_11 : List ℤ := [15518029468376574128, 789131679195717642, 16883608729613, 33871570, 0, 0, 0, 0]
def w29mb_12 : List ℤ := [4750674397924919252, 2630865166162891395, 31938690821899, 30732, 0, 0, 0, 0]
def w29mb_13 : List ℤ := [8817004733708214237, 2340242519315935, 71123020543942, 10085406, 0, 0, 0, 0]
def w29mb_14 : List ℤ := [19444135904338842256, 739562763967404238, 135247233098261, 6866506, 0, 0, 0, 0]
def w29mb_15 : List ℤ := [36407873761012893983, 492704506991935233, 94287962449081, 18992610, 0, 0, 0, 0]
def w29mb_16 : List ℤ := [25015505054689372595, 1324228121427663840, 25523516942586, 5638, 0, 0, 0, 0]
def w29mb_17 : List ℤ := [6671542510627268070, 384911336189914, 36620734729987, 17456854, 0, 0, 0, 0]
def w29mb_18 : List ℤ := [9488689018089121723, 1148683227535958213, 93518304013297, 7695050, 0, 0, 0, 0]
def w29mb_19 : List ℤ := [23884385413518441253, 492032418700471628, 66892794317657, 23320286, 0, 0, 0, 0]
def w29mb_20 : List ℤ := [16865097682936648346, 1457789108966523921, 75438672726192, 20553489, 0, 0, 0, 0]
def w29mb_21 : List ℤ := [18708632238612174252, 1253731288173506376, 32982865082852, 196902, 0, 0, 0, 0]
def w29mb_22 : List ℤ := [8065639870046638955, 11769252010508294, 122632665506125, 10236615, 0, 0, 0, 0]
def w29mb_23 : List ℤ := [29690221407891417718, 591056458336269149, 129393715123930, 346663, 0, 0, 0, 0]
def w29mb_24 : List ℤ := [30867544654055501227, 19433257645227995, 102984957661588, 9214980, 0, 0, 0, 0]
def w29mb_25 : List ℤ := [24296903190571810266, 503205965761375566, 135275589322651, 5569161, 0, 0, 0, 0]
def w29mb_26 : List ℤ := [31488161652456811022, 296327916215958767, 151316368949767, 3714122, 0, 0, 0, 0]
def w29mb_27 : List ℤ := [34759017862179671609, 192507952378090573, 146086809444396, 30341419, 0, 0, 0, 0]
def w29mb_28 : List ℤ := [33134406283041531067, 1540270078688050204, 35440524655044, 25750634, 0, 0, 0, 0]
def w29mb_29 : List ℤ := [7913984074668657756, 1275628911317879799, 37870924812677, 0, 0, 0, 0, 0]
def w29mb_30 : List ℤ := [8348571382367935140, 360245902351309, 0, 0, 0, 0, 0, 0]
def w29mb_31 : List ℤ := [2321416311096946731, 0, 0, 0, 0, 0, 0, 0]
def w29mbT : RowTree := .node (.node (.node (.node (.node (.leaf w29mb_0) (.leaf w29mb_16)) (.node (.leaf w29mb_8) (.leaf w29mb_24))) (.node (.node (.leaf w29mb_4) (.leaf w29mb_20)) (.node (.leaf w29mb_12) (.leaf w29mb_28)))) (.node (.node (.node (.leaf w29mb_2) (.leaf w29mb_18)) (.node (.leaf w29mb_10) (.leaf w29mb_26))) (.node (.node (.leaf w29mb_6) (.leaf w29mb_22)) (.node (.leaf w29mb_14) (.leaf w29mb_30))))) (.node (.node (.node (.node (.leaf w29mb_1) (.leaf w29mb_17)) (.node (.leaf w29mb_9) (.leaf w29mb_25))) (.node (.node (.leaf w29mb_5) (.leaf w29mb_21)) (.node (.leaf w29mb_13) (.leaf w29mb_29)))) (.node (.node (.node (.leaf w29mb_3) (.leaf w29mb_19)) (.node (.leaf w29mb_11) (.leaf w29mb_27))) (.node (.node (.leaf w29mb_7) (.leaf w29mb_23)) (.node (.leaf w29mb_15) (.leaf w29mb_31)))))
def w29rb_0 : List ℤ := [2176624036883202049, 90784958863376385, 6635472429057, 859183, 2, 2, 2, 2]
def w29rb_1 : List ℤ := [2176624036883202049, 91116479067455489, 6732690251777, 887695, 2, 2, 2, 2]
def w29rb_2 : List ℤ := [2176624036883202049, 91447596349915137, 6830852268033, 917010, 2, 2, 2, 2]
def w29rb_3 : List ℤ := [2176624036883202049, 91778310844973057, 6929962328065, 947144, 2, 2, 2, 2]
def w29rb_4 : List ℤ := [2176624036883202049, 92108622552629249, 7030024273921, 978117, 2, 2, 2, 2]
def w29rb_5 : List ℤ := [2176624032588234753, 92438531607101441, 7131041931265, 1009948, 2, 2, 2, 2]
def w29rb_6 : List ℤ := [2176624032588234753, 92768038142607361, 7233019109377, 1042656, 2, 2, 2, 2]
def w29rb_7 : List ℤ := [2176624036883202049, 93097142561800193, 7335959584769, 1076260, 2, 2, 2, 2]
def w29rb_8 : List ℤ := [2176624036883202049, 93425844596244481, 7439867101185, 1110781, 2, 2, 2, 2]
def w29rb_9 : List ℤ := [2176624032588234753, 93754144782811137, 7544745451521, 1146239, 2, 2, 2, 2]
def w29rb_10 : List ℤ := [2176624032588234753, 94082043389935617, 7650598346753, 1182653, 2, 2, 2, 2]
def w29rb_11 : List ℤ := [2176624036883202049, 94409540551835649, 7757429465089, 1220046, 2, 2, 2, 2]
def w29rb_12 : List ℤ := [2176624032588234753, 94736636268511233, 7865242542081, 1258438, 2, 2, 2, 2]
def w29rb_13 : List ℤ := [2176624032588234753, 95063330942615553, 7974041247745, 1297852, 2, 2, 2, 2]
def w29rb_14 : List ℤ := [2176624036883202049, 95389624842584065, 8083829194753, 1338308, 2, 2, 2, 2]
def w29rb_15 : List ℤ := [2176624036883202049, 95715518236852225, 8194610069505, 1379830, 2, 2, 2, 2]
def w29rb_16 : List ℤ := [2176624032588234753, 96041011393855489, 8306387468289, 1422440, 2, 2, 2, 2]
def w29rb_17 : List ℤ := [2176624032588234753, 96366104313593857, 8419164979201, 1466161, 2, 2, 2, 2]
def w29rb_18 : List ℤ := [2176624032588234753, 96690797667155969, 8532946206721, 1511016, 2, 2, 2, 2]
def w29rb_19 : List ℤ := [2176624036883202049, 97015091722977281, 8647734689793, 1557030, 2, 2, 2, 2]
def w29rb_20 : List ℤ := [2176624036883202049, 97338986481057793, 8763534000129, 1604226, 2, 2, 2, 2]
def w29rb_21 : List ℤ := [2176624036883202049, 97662482344050689, 8880347643905, 1652629, 2, 2, 2, 2]
def w29rb_22 : List ℤ := [2176624032588234753, 97985579580391425, 8998179127297, 1702264, 3, 2, 2, 2]
def w29rb_23 : List ℤ := [2176624036883202049, 98308278995386369, 9117031890945, 1753155, 3, 2, 2, 2]
def w29rb_24 : List ℤ := [2176624032588234753, 98630580320600065, 9236909506561, 1805330, 3, 2, 2, 2]
def w29rb_25 : List ℤ := [2176624032588234753, 98952484227121153, 9357815316481, 1858813, 3, 2, 2, 0]
def w29rb_26 : List ℤ := [2176624036883202049, 99273990849167361, 9479752826881, 1913631, 3, 2, 0, 0]
def w29rb_27 : List ℤ := [2176624036883202049, 99595100589391873, 9602725445633, 1969811, 3, 0, 0, 0]
def w29rb_28 : List ℤ := [2176624032588234753, 99915814118883329, 9726736515073, 2027381, 0, 0, 0, 0]
def w29rb_29 : List ℤ := [2176624032588234753, 100236131437641729, 9851789492225, 0, 0, 0, 0, 0]
def w29rb_30 : List ℤ := [2176624032588234753, 100556052948320257, 0, 0, 0, 0, 0, 0]
def w29rb_31 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w29rbT : RowTree := .node (.node (.node (.node (.node (.leaf w29rb_0) (.leaf w29rb_16)) (.node (.leaf w29rb_8) (.leaf w29rb_24))) (.node (.node (.leaf w29rb_4) (.leaf w29rb_20)) (.node (.leaf w29rb_12) (.leaf w29rb_28)))) (.node (.node (.node (.leaf w29rb_2) (.leaf w29rb_18)) (.node (.leaf w29rb_10) (.leaf w29rb_26))) (.node (.node (.leaf w29rb_6) (.leaf w29rb_22)) (.node (.leaf w29rb_14) (.leaf w29rb_30))))) (.node (.node (.node (.node (.leaf w29rb_1) (.leaf w29rb_17)) (.node (.leaf w29rb_9) (.leaf w29rb_25))) (.node (.node (.leaf w29rb_5) (.leaf w29rb_21)) (.node (.leaf w29rb_13) (.leaf w29rb_29)))) (.node (.node (.node (.leaf w29rb_3) (.leaf w29rb_19)) (.node (.leaf w29rb_11) (.leaf w29rb_27))) (.node (.node (.leaf w29rb_7) (.leaf w29rb_23)) (.node (.leaf w29rb_15) (.leaf w29rb_31)))))
def w29cc_0 : List ℤ := [108425860992030]
def w29cc_1 : List ℤ := [109276056782735, 3904662832216]
def w29cc_2 : List ℤ := [131468660933029, 650537299631, 385303127]
def w29cc_3 : List ℤ := [134408587945055, 420504488360, 538468006, 6]
def w29cc_4 : List ℤ := [88498595990677, 2866622523910, 472599546, 5, 0]
def w29cc_5 : List ℤ := [134151858143845, 506447771003, 227121882, 29, 0, 0]
def w29cc_6 : List ℤ := [14879063610785, 213138825533, 720098524, 3, 0, 0, 0]
def w29cc_7 : List ℤ := [81505097004176, 53247473096849, 47566137, 3, 0, 0, 0, 0]
def w29cc_8 : List ℤ := [64982109340810, 10311742774896, 2500313113, 64, 0, 0, 0, 0]
def w29cc_9 : List ℤ := [132315348732495, 1091958171404, 251211745, 633, 0, 0, 0, 0]
def w29cc_10 : List ℤ := [31864234104034, 5744709845542, 1012472501, 10, 0, 0, 0, 0]
def w29cc_11 : List ℤ := [81212109562191, 17970510447, 73080259, 138, 0, 0, 0, 0]
def w29cc_12 : List ℤ := [28078605260680, 5215617795992, 917126592, 0, 0, 0, 0, 0]
def w29cc_13 : List ℤ := [21646943861753, 50292123035554, 111589049, 167, 0, 0, 0, 0]
def w29cc_14 : List ℤ := [93282971635968, 56610026508, 610546349, 224, 0, 0, 0, 0]
def w29cc_15 : List ℤ := [133374092280539, 4255490683895, 1763561829, 1, 0, 0, 0, 0]
def w29cc_16 : List ℤ := [108108979721651, 1982835605367, 778221286, 250, 0, 0, 0, 0]
def w29cc_17 : List ℤ := [42446091879134, 6574726129158, 379456382, 40, 0, 0, 0, 0]
def w29cc_18 : List ℤ := [57936773641751, 4847805216, 126723113, 76, 0, 0, 0, 0]
def w29cc_19 : List ℤ := [104738001065159, 10641995243847, 463091098, 0, 0, 0, 0, 0]
def w29cc_20 : List ℤ := [85492390128216, 2521455825168, 866401917, 221, 0, 0, 0, 0]
def w29cc_21 : List ℤ := [90668173568457, 9152586703519, 342808938, 71, 0, 0, 0, 0]
def w29cc_22 : List ℤ := [50362298699703, 7422050215431, 473634867, 120, 0, 0, 0, 0]
def w29cc_23 : List ℤ := [119156259595219, 125406707221, 195258780, 129, 0, 0, 0, 0]
def w29cc_24 : List ℤ := [121748635669332, 2662496036027, 1307006395, 1, 0, 0, 0, 0]
def w29cc_25 : List ℤ := [106313843052652, 85663137342, 582872290, 109, 0, 0, 0, 0]
def w29cc_26 : List ℤ := [123108867527344, 2540580675357, 454032332, 2, 0, 0, 0, 0]
def w29cc_27 : List ℤ := [130061085541370, 1291979378966, 682977987, 41, 0, 0, 0, 0]
def w29cc_28 : List ℤ := [126667118855568, 794465068519, 659741287, 28, 0, 0, 0, 0]
def w29cc_29 : List ℤ := [49648934684040, 6526943060429, 602893662, 16, 0, 0, 0, 0]
def w29cc_30 : List ℤ := [49514290616913, 13790845298141, 150180428, 125, 0, 0, 0, 0]
def w29cc_31 : List ℤ := [2166067791017, 10724241423, 1158149000, 309, 0, 0, 0, 0]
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
def w29Sigma : ℤ := 38928574884907824910119731
def w29Mu : ℤ := 1814426153843350858179355
def w29C (k i : ℕ) : ℤ := w29ccT.get2 i (i - k)
def w29Wt : List ℕ := [1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 4096]
def w29wt (i : ℕ) : ℕ := w29Wt.getD i 1
theorem w29_check : gramBandCheck 32 (64 + 2 * 12) 48 8 8 (scaleBand w29wt w29mbT.get2)
    (scaleBand w29wt w29rbT.get2) (scaleFar w29wt 4096 (fun i => w29farT.get2 i 0)) w29Sigma w29C w29Mu = true := by decide +kernel
theorem w29_wt : ∀ i < 32, 0 < w29wt i ∧ w29wt i ≤ 4096 := by decide +kernel
theorem w29_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 32, ∀ j < 32, near 8 i j → |W i j - (symm (bandUp 8 w29mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w29rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 32, ∑ j ∈ (range 32).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w29farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w29Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 32, x i ^ 2 ≤ qform 32 W x :=
  gramBand_scaled w29wt 4096 (fun i hi => (w29_wt i hi).1) (fun i hi => (w29_wt i hi).2) (by decide)
    (by decide) (by decide) w29_check W hWs hnear hfar x

def w30mb_0 : List ℤ := [29226020050052924695, 1885673596901435657, 26056305025371, 253456, 0, 0, 0, 0]
def w30mb_1 : List ℤ := [5325095382995830303, 10589480168744627, 140188145443858, 14911071, 0, 0, 0, 0]
def w30mb_2 : List ℤ := [28393091516211514543, 602552663511439473, 167285840417600, 638154, 0, 0, 0, 0]
def w30mb_3 : List ℤ := [33417138757353759817, 25001118120971288, 25897520178180, 41061620, 0, 0, 0, 0]
def w30mb_4 : List ℤ := [5125605562270090126, 1579391101634466605, 164768537639582, 16145835, 0, 0, 0, 0]
def w30mb_5 : List ℤ := [32155042813590647996, 606862679772908609, 159715729987708, 43742173, 0, 0, 0, 0]
def w30mb_6 : List ℤ := [30751002105791224115, 1605920717521191681, 25657115263372, 8764750, 0, 0, 0, 0]
def w30mb_7 : List ℤ := [4871806181670055210, 315194314846607173, 163250303272207, 467798, 0, 0, 0, 0]
def w30mb_8 : List ℤ := [30678885681516542624, 16231015302265348, 43513480333000, 41375677, 0, 0, 0, 0]
def w30mb_9 : List ℤ := [8102743394616586948, 1409487102669145242, 192333966204071, 5907097, 0, 0, 0, 0]
def w30mb_10 : List ℤ := [35326295457781804427, 195971396629934400, 170834785860653, 27914598, 0, 0, 0, 0]
def w30mb_11 : List ℤ := [31016838001577438227, 908756167718588523, 127696955557563, 607237, 0, 0, 0, 0]
def w30mb_12 : List ℤ := [22867763142800152243, 19356196065055345, 168660080768819, 20112269, 0, 0, 0, 0]
def w30mb_13 : List ℤ := [29906910599475533298, 623763733737813543, 190320010268590, 58784275, 0, 0, 0, 0]
def w30mb_14 : List ℤ := [33310066509805619513, 1782322786128486469, 17792509076733, 1536, 0, 0, 0, 0]
def w30mb_15 : List ℤ := [3071162153800939983, 46288231098451, 24352908826304, 58930587, 0, 0, 0, 0]
def w30mb_16 : List ℤ := [4176130179614205533, 1703040598874942137, 133549960901421, 26238945, 0, 0, 0, 0]
def w30mb_17 : List ℤ := [22605106245649147497, 739806960529609456, 220811345934699, 5088592, 0, 0, 0, 0]
def w30mb_18 : List ℤ := [36906231180891920506, 140269950861079931, 222367938991091, 72784077, 0, 0, 0, 0]
def w30mb_19 : List ℤ := [36754114704812510127, 1964154627518395509, 17925966216197, 7798619, 0, 0, 0, 0]
def w30mb_20 : List ℤ := [2920218104913520770, 206693020625961301, 214349749592045, 1575421, 0, 0, 0, 0]
def w30mb_21 : List ℤ := [34598082043680682732, 40416606224605570, 137753802191254, 27137532, 0, 0, 0, 0]
def w30mb_22 : List ℤ := [22018113560375054174, 681795114920453320, 195294620350587, 25056900, 0, 0, 0, 0]
def w30mb_23 : List ℤ := [30848109287721870498, 617123340821568975, 208589515435607, 0, 0, 0, 0, 0]
def w30mb_24 : List ℤ := [32536706848712845350, 24299808094506954, 0, 0, 0, 0, 0, 0]
def w30mb_25 : List ℤ := [2648868083717349736, 0, 0, 0, 0, 0, 0, 0]
def w30mbT : RowTree := .node (.node (.node (.node (.node (.leaf w30mb_0) (.leaf w30mb_16)) (.node (.leaf w30mb_8) (.leaf w30mb_24))) (.node (.node (.leaf w30mb_4) (.leaf w30mb_20)) (.leaf w30mb_12))) (.node (.node (.node (.leaf w30mb_2) (.leaf w30mb_18)) (.leaf w30mb_10)) (.node (.node (.leaf w30mb_6) (.leaf w30mb_22)) (.leaf w30mb_14)))) (.node (.node (.node (.node (.leaf w30mb_1) (.leaf w30mb_17)) (.node (.leaf w30mb_9) (.leaf w30mb_25))) (.node (.node (.leaf w30mb_5) (.leaf w30mb_21)) (.leaf w30mb_13))) (.node (.node (.node (.leaf w30mb_3) (.leaf w30mb_19)) (.leaf w30mb_11)) (.node (.node (.leaf w30mb_7) (.leaf w30mb_23)) (.leaf w30mb_15))))
def w30rb_0 : List ℤ := [2176624032588234753, 102149738949771265, 10624173113345, 2471638, 4, 2, 2, 2]
def w30rb_1 : List ℤ := [2176624032588234753, 102467294604558337, 10756612112385, 2541351, 4, 2, 2, 2]
def w30rb_2 : List ℤ := [2176624032588234753, 102784457269837825, 10890119299073, 2612716, 4, 2, 2, 2]
def w30rb_3 : List ℤ := [2176624032588234753, 103101227482480641, 11024697933825, 2685765, 4, 2, 2, 2]
def w30rb_4 : List ℤ := [2176624032588234753, 103417605645139969, 11160351162369, 2760531, 4, 2, 2, 2]
def w30rb_5 : List ℤ := [2176624032588234753, 103733592294686721, 11297082195969, 2837045, 4, 2, 2, 2]
def w30rb_6 : List ℤ := [2176624036883202049, 104049187833774081, 11434894180353, 2915340, 4, 2, 2, 2]
def w30rb_7 : List ℤ := [2176624032588234753, 104364392530837505, 11573790228481, 2995449, 4, 2, 2, 2]
def w30rb_8 : List ℤ := [2176624032588234753, 104679206922747905, 11713773502465, 3077407, 4, 2, 2, 2]
def w30rb_9 : List ℤ := [2176624032588234753, 104993631814811649, 11854847066113, 3161246, 5, 2, 2, 2]
def w30rb_10 : List ℤ := [2176624032588234753, 105307667072811009, 11997014016001, 3247002, 5, 2, 2, 2]
def w30rb_11 : List ℤ := [2176624036883202049, 105621313770487809, 12140277432321, 3334709, 5, 2, 2, 2]
def w30rb_12 : List ℤ := [2176624036883202049, 105934571773624321, 12284640346113, 3424404, 5, 2, 2, 2]
def w30rb_13 : List ℤ := [2176624032588234753, 106247442021744641, 12430105772033, 3516122, 5, 2, 2, 2]
def w30rb_14 : List ℤ := [2176624036883202049, 106559925051719681, 12576676741121, 3609899, 5, 2, 2, 2]
def w30rb_15 : List ℤ := [2176624032588234753, 106872020863549441, 12724356251649, 3705772, 6, 2, 2, 2]
def w30rb_16 : List ℤ := [2176624032588234753, 107183730530975745, 12873147285505, 3803780, 6, 2, 2, 2]
def w30rb_17 : List ℤ := [2176624036883202049, 107495053919780865, 13023052759041, 3903959, 6, 2, 2, 2]
def w30rb_18 : List ℤ := [2176624036883202049, 107805991969488897, 13174075670529, 4006348, 6, 2, 2, 2]
def w30rb_19 : List ℤ := [2176624032588234753, 108116545216970753, 13326218870785, 4110986, 6, 2, 2, 0]
def w30rb_20 : List ℤ := [2176624032588234753, 108426713796444161, 13479485341697, 4217912, 7, 2, 0, 0]
def w30rb_21 : List ℤ := [2176624036883202049, 108736498647433217, 13633877901313, 4327166, 7, 0, 0, 0]
def w30rb_22 : List ℤ := [2176624032588234753, 109045900172591105, 13789399465985, 4438789, 0, 0, 0, 0]
def w30rb_23 : List ℤ := [2176624032588234753, 109354918640353281, 13946052853761, 0, 0, 0, 0, 0]
def w30rb_24 : List ℤ := [2176624032588234753, 109663554856026113, 0, 0, 0, 0, 0, 0]
def w30rb_25 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w30rbT : RowTree := .node (.node (.node (.node (.node (.leaf w30rb_0) (.leaf w30rb_16)) (.node (.leaf w30rb_8) (.leaf w30rb_24))) (.node (.node (.leaf w30rb_4) (.leaf w30rb_20)) (.leaf w30rb_12))) (.node (.node (.node (.leaf w30rb_2) (.leaf w30rb_18)) (.leaf w30rb_10)) (.node (.node (.leaf w30rb_6) (.leaf w30rb_22)) (.leaf w30rb_14)))) (.node (.node (.node (.node (.leaf w30rb_1) (.leaf w30rb_17)) (.node (.leaf w30rb_9) (.leaf w30rb_25))) (.node (.node (.leaf w30rb_5) (.leaf w30rb_21)) (.leaf w30rb_13))) (.node (.node (.node (.leaf w30rb_3) (.leaf w30rb_19)) (.leaf w30rb_11)) (.node (.node (.leaf w30rb_7) (.leaf w30rb_23)) (.leaf w30rb_15))))
def w30cc_0 : List ℤ := [337928899058345]
def w30cc_1 : List ℤ := [102604936996547, 23966303125274]
def w30cc_2 : List ℤ := [331926915211354, 443190508013, 331167231]
def w30cc_3 : List ℤ := [362891553085999, 7796720496538, 5868172795, 3]
def w30cc_4 : List ℤ := [101178309528111, 295851769050, 2164594615, 624, 0]
def w30cc_5 : List ℤ := [349041582231598, 67044340531781, 306507554, 8, 0, 0]
def w30cc_6 : List ℤ := [346750924992725, 7466120269180, 6994339832, 486, 0, 0, 0]
def w30cc_7 : List ℤ := [93505446397062, 19891402708299, 1965306788, 685, 0, 0, 0, 0]
def w30cc_8 : List ℤ := [346073963524379, 14477690924773, 317797182, 538, 0, 0, 0, 0]
def w30cc_9 : List ℤ := [151691313861671, 201122088445, 7498544079, 109, 0, 0, 0, 0]
def w30cc_10 : List ℤ := [371939793555975, 39908026025848, 540026105, 21, 0, 0, 0, 0]
def w30cc_11 : List ℤ := [348446647531916, 2262391457452, 5445717844, 513, 0, 0, 0, 0]
def w30cc_12 : List ℤ := [293755017920062, 11201352014693, 1972711241, 167, 0, 0, 0, 0]
def w30cc_13 : List ℤ := [341537140703169, 282945288083, 1573997773, 322, 0, 0, 0, 0]
def w30cc_14 : List ℤ := [362215302223613, 7844078490515, 2465964790, 7, 0, 0, 0, 0]
def w30cc_15 : List ℤ := [30610890004726, 21133837407508, 2393350890, 294, 0, 0, 0, 0]
def w30cc_16 : List ℤ := [78273793041559, 6348973690, 210974628, 739, 0, 0, 0, 0]
def w30cc_17 : List ℤ := [276664945021268, 93447670925448, 3416919500, 0, 0, 0, 0, 0]
def w30cc_18 : List ℤ := [382837177877261, 11482343428925, 7328030138, 8268, 0, 0, 0, 0]
def w30cc_19 : List ℤ := [382148749948965, 1573555354980, 3427891361, 1440, 0, 0, 0, 0]
def w30cc_20 : List ℤ := [15319463987940, 22075110712936, 2494697694, 79, 0, 0, 0, 0]
def w30cc_21 : List ℤ := [365262547457357, 57948196955872, 201469813, 817, 0, 0, 0, 0]
def w30cc_22 : List ℤ := [287647853628100, 465707745759, 60095128863, 88, 0, 0, 0, 0]
def w30cc_23 : List ℤ := [347217164006234, 10180110610503, 1619788434, 442, 0, 0, 0, 0]
def w30cc_24 : List ℤ := [357568175977084, 7633536460413, 2916009964, 319, 0, 0, 0, 0]
def w30cc_25 : List ℤ := [3946045279324, 291824586542, 2580186800, 374, 0, 0, 0, 0]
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
def w30Sigma : ℤ := 2754577546330741554
def w30Mu : ℤ := 358921250842098469
def w30C (k i : ℕ) : ℤ := w30ccT.get2 i (i - k)
theorem w30_check : gramBandCheck 26 64 48 8 8 w30mbT.get2 w30rbT.get2 (fun i => w30farT.get2 i 0) w30Sigma w30C w30Mu = true := by
  decide +kernel
theorem w30_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 26, ∀ j < 26, near 8 i j → |W i j - (symm (bandUp 8 w30mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w30rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 26, ∑ j ∈ (range 26).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w30farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w30Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 26, x i ^ 2 ≤ qform 26 W x :=
  (gramBand_blocks (by decide) (by decide) w30_check W hWs hnear hfar).2 x

def w31mb_0 : List ℤ := [25129965613964465555, 0, 0, 0, 0, 0, 0, 0]
def w31mbT : RowTree := .leaf w31mb_0
def w31rb_0 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w31rbT : RowTree := .leaf w31rb_0
def w31cc_0 : List ℤ := [31398065451152]
def w31ccT : RowTree := .leaf w31cc_0
def w31far_0 : List ℤ := [0]
def w31farT : RowTree := .leaf w31far_0
def w31Sigma : ℤ := 24900432198193651508
def w31Mu : ℤ := 22723808161310447623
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

def w32mb_0 : List ℤ := [36761111648793635957, 357079528658934180, 236363989178612, 18460430, 0, 0, 0, 0]
def w32mb_1 : List ℤ := [33013883762686396737, 357833275229124075, 228462035653361, 1877167, 0, 0, 0, 0]
def w32mb_2 : List ℤ := [31564097286846884611, 35441514536275684, 209109913788058, 24530623, 0, 0, 0, 0]
def w32mb_3 : List ℤ := [28621228069766848041, 452366781491010782, 210792037966873, 24977639, 0, 0, 0, 0]
def w32mb_4 : List ℤ := [28543700094238735000, 450797597831472672, 179765419823844, 45552422, 0, 0, 0, 0]
def w32mb_5 : List ℤ := [24089036744674476452, 806502176436730361, 269402190398176, 0, 0, 0, 0, 0]
def w32mb_6 : List ℤ := [35672082217233948297, 169510696338331333, 0, 0, 0, 0, 0, 0]
def w32mb_7 : List ℤ := [46599170438369345957, 0, 0, 0, 0, 0, 0, 0]
def w32mbT : RowTree := .node (.node (.node (.leaf w32mb_0) (.leaf w32mb_4)) (.node (.leaf w32mb_2) (.leaf w32mb_6))) (.node (.node (.leaf w32mb_1) (.leaf w32mb_5)) (.node (.leaf w32mb_3) (.leaf w32mb_7)))
def w32rb_0 : List ℤ := [2176624032588234753, 112424162399617025, 15575452401665, 5835009, 11, 2, 2, 2]
def w32rb_1 : List ℤ := [2176624036883202049, 112729004548554753, 15744739131393, 5978388, 11, 2, 2, 0]
def w32rb_2 : List ℤ := [2176624032588234753, 113033470350983169, 15915190566913, 6124708, 12, 2, 0, 0]
def w32rb_3 : List ℤ := [2176624032588234753, 113337560209555457, 16086809264129, 6274016, 12, 0, 0, 0]
def w32rb_4 : List ℤ := [2176624032588234753, 113641274929577985, 16259597910017, 6426360, 0, 0, 0, 0]
def w32rb_5 : List ℤ := [2176624036883202049, 113944615047921665, 16433559044097, 0, 0, 0, 0, 0]
def w32rb_6 : List ℤ := [2176624036883202049, 114247580698804225, 0, 0, 0, 0, 0, 0]
def w32rb_7 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w32rbT : RowTree := .node (.node (.node (.leaf w32rb_0) (.leaf w32rb_4)) (.node (.leaf w32rb_2) (.leaf w32rb_6))) (.node (.node (.leaf w32rb_1) (.leaf w32rb_5)) (.node (.leaf w32rb_3) (.leaf w32rb_7)))
def w32cc_0 : List ℤ := [237234966571027]
def w32cc_1 : List ℤ := [199148808930655, 6464666317231]
def w32cc_2 : List ℤ := [182792275649230, 7717116457734, 4279198881]
def w32cc_3 : List ℤ := [144325100234860, 832541319854, 4927154597, 334]
def w32cc_4 : List ℤ := [142525828002260, 13461944170363, 4913338036, 40, 0]
def w32cc_5 : List ℤ := [34279254027869, 13584039614183, 6272955344, 576, 0, 0]
def w32cc_6 : List ℤ := [202225861352542, 101047323902830, 5417169645, 743, 0, 0, 0]
def w32cc_7 : List ℤ := [313869230525785, 3583281122262, 33754339509, 1373, 0, 0, 0, 0]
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
def w32Sigma : ℤ := 23773071776655527473
def w32Mu : ℤ := 21368239284421302962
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

def w33mb_0 : List ℤ := [35291074127388747406, 323056964907178171, 296337636895786, 28293101, 0, 0, 0, 0]
def w33mb_1 : List ℤ := [36851719821676934950, 433954325794956238, 257951371768483, 9596607, 0, 0, 0, 0]
def w33mb_2 : List ℤ := [31730591700636006267, 144343589004690240, 302695202819927, 64022723, 0, 0, 0, 0]
def w33mb_3 : List ℤ := [36871879911208023041, 942227325773270001, 163741327201833, 14596331, 0, 0, 0, 0]
def w33mb_4 : List ℤ := [19719312327658242711, 210940378745015171, 296249011391431, 3622198, 0, 0, 0, 0]
def w33mb_5 : List ℤ := [35344663520590256525, 50779049770839384, 55709591017025, 123916390, 0, 0, 0, 0]
def w33mb_6 : List ℤ := [6594006935703589193, 1709864502100266221, 202541053113348, 54741759, 0, 0, 0, 0]
def w33mb_7 : List ℤ := [23706850594858690034, 739178355283156343, 312367113243996, 165610499, 0, 0, 0, 0]
def w33mb_8 : List ℤ := [36175104634371073107, 2196766152338688964, 27193528858597, 24717519, 0, 0, 0, 0]
def w33mb_9 : List ℤ := [3109117438853332963, 322647176377220024, 287077576921114, 27252500, 0, 0, 0, 0]
def w33mb_10 : List ℤ := [32552676049187288403, 348380294605146162, 290998099076519, 2403459, 0, 0, 0, 0]
def w33mb_11 : List ℤ := [32668774188422797984, 29843279332853407, 21592323501161, 185938310, 0, 0, 0, 0]
def w33mb_12 : List ℤ := [2407032485321691705, 2277560317003743776, 326756072932404, 30550517, 0, 0, 0, 0]
def w33mb_13 : List ℤ := [35960363030751089962, 367781986191495361, 299081866700183, 2941802, 0, 0, 0, 0]
def w33mb_14 : List ℤ := [32589995306283458086, 34477277121660223, 190423286030104, 0, 0, 0, 0, 0]
def w33mb_15 : List ℤ := [20579355727303397943, 918384704802698563, 0, 0, 0, 0, 0, 0]
def w33mb_16 : List ℤ := [39496358144460959880, 0, 0, 0, 0, 0, 0, 0]
def w33mbT : RowTree := .node (.node (.node (.node (.node (.leaf w33mb_0) (.leaf w33mb_16)) (.leaf w33mb_8)) (.node (.leaf w33mb_4) (.leaf w33mb_12))) (.node (.node (.leaf w33mb_2) (.leaf w33mb_10)) (.node (.leaf w33mb_6) (.leaf w33mb_14)))) (.node (.node (.node (.leaf w33mb_1) (.leaf w33mb_9)) (.node (.leaf w33mb_5) (.leaf w33mb_13))) (.node (.node (.leaf w33mb_3) (.leaf w33mb_11)) (.node (.leaf w33mb_7) (.leaf w33mb_15))))
def w33rb_0 : List ℤ := [2176624036883202049, 115756817711104001, 17502091345921, 7581968, 16, 2, 2, 2]
def w33rb_1 : List ℤ := [2176624036883202049, 116057550784299009, 17684331167745, 7760411, 17, 2, 2, 2]
def w33rb_2 : List ℤ := [2176624032588234753, 116357913685000193, 17867763580929, 7942351, 18, 2, 2, 2]
def w33rb_3 : List ℤ := [2176624036883202049, 116657907218513921, 18052391010305, 8127842, 18, 2, 2, 2]
def w33rb_4 : List ℤ := [2176624036883202049, 116957531519057921, 18238215946241, 8316939, 19, 2, 2, 2]
def w33rb_5 : List ℤ := [2176624032588234753, 117256787794591745, 18425240780801, 8509697, 20, 2, 2, 2]
def w33rb_6 : List ℤ := [2176624032588234753, 117555676045115393, 18613467873281, 8706172, 20, 2, 2, 2]
def w33rb_7 : List ℤ := [2176624036883202049, 117854197344370689, 18802899615745, 8906419, 21, 2, 2, 2]
def w33rb_8 : List ℤ := [2176624032588234753, 118152351960793089, 18993538334721, 9110498, 22, 2, 2, 2]
def w33rb_9 : List ℤ := [2176624032588234753, 118450140565471233, 19185386455041, 9318464, 23, 2, 2, 2]
def w33rb_10 : List ℤ := [2176624032588234753, 118747563963711489, 19378446204929, 9530376, 24, 2, 2, 0]
def w33rb_11 : List ℤ := [2176624036883202049, 119044622423949313, 19572719976449, 9746294, 25, 2, 0, 0]
def w33rb_12 : List ℤ := [2176624032588234753, 119341316617273345, 19768209997825, 9966276, 26, 0, 0, 0]
def w33rb_13 : List ℤ := [2176624036883202049, 119637647214772225, 19964918530049, 10190383, 0, 0, 0, 0]
def w33rb_14 : List ℤ := [2176624032588234753, 119933615021752321, 20162847965185, 0, 0, 0, 0, 0]
def w33rb_15 : List ℤ := [2176624036883202049, 120229220440866817, 0, 0, 0, 0, 0, 0]
def w33rb_16 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w33rbT : RowTree := .node (.node (.node (.node (.node (.leaf w33rb_0) (.leaf w33rb_16)) (.leaf w33rb_8)) (.node (.leaf w33rb_4) (.leaf w33rb_12))) (.node (.node (.leaf w33rb_2) (.leaf w33rb_10)) (.node (.leaf w33rb_6) (.leaf w33rb_14)))) (.node (.node (.node (.leaf w33rb_1) (.leaf w33rb_9)) (.node (.leaf w33rb_5) (.leaf w33rb_13))) (.node (.node (.leaf w33rb_3) (.leaf w33rb_11)) (.node (.leaf w33rb_7) (.leaf w33rb_15))))
def w33cc_0 : List ℤ := [93813239226355]
def w33cc_1 : List ℤ := [95853262786882, 924389184341]
def w33cc_2 : List ℤ := [88387596004027, 1215273639302, 847934997]
def w33cc_3 : List ℤ := [95883234415891, 438365347483, 722388493, 81]
def w33cc_4 : List ℤ := [67692762737203, 2637862817249, 919293299, 27, 0]
def w33cc_5 : List ℤ := [93716627054179, 836465601949, 458411505, 194, 0, 0]
def w33cc_6 : List ℤ := [32643964734684, 145437529608, 1174774601, 41, 0, 0, 0]
def w33cc_7 : List ℤ := [73901876651038, 14060431624724, 159570718, 14, 0, 0, 0, 0]
def w33cc_8 : List ℤ := [94861673641183, 2684617359073, 1665520728, 355, 0, 0, 0, 0]
def w33cc_9 : List ℤ := [9542469029344, 6216281614887, 1134618036, 450, 0, 0, 0, 0]
def w33cc_10 : List ℤ := [89167498913137, 9076211125463, 76951053, 602, 0, 0, 0, 0]
def w33cc_11 : List ℤ := [89259596471855, 1047963977081, 8075666748, 70, 0, 0, 0, 0]
def w33cc_12 : List ℤ := [26007118199392, 358956417264, 3504155726, 3067, 0, 0, 0, 0]
def w33cc_13 : List ℤ := [3050084329134, 94032400167952, 64935821, 7, 0, 0, 0, 0]
def w33cc_14 : List ℤ := [83795295459263, 31952287556385, 13490601260, 559, 0, 0, 0, 0]
def w33cc_15 : List ℤ := [69414484040826, 100409911813, 26321914413, 1261, 0, 0, 0, 0]
def w33cc_16 : List ℤ := [99578896483298, 3551520394802, 610014596, 259, 0, 0, 0, 0]
def w33ccT : RowTree := .node (.node (.node (.node (.node (.leaf w33cc_0) (.leaf w33cc_16)) (.leaf w33cc_8)) (.node (.leaf w33cc_4) (.leaf w33cc_12))) (.node (.node (.leaf w33cc_2) (.leaf w33cc_10)) (.node (.leaf w33cc_6) (.leaf w33cc_14)))) (.node (.node (.node (.leaf w33cc_1) (.leaf w33cc_9)) (.node (.leaf w33cc_5) (.leaf w33cc_13))) (.node (.node (.leaf w33cc_3) (.leaf w33cc_11)) (.node (.leaf w33cc_7) (.leaf w33cc_15))))
def w33far_0 : List ℤ := [18]
def w33far_1 : List ℤ := [16]
def w33far_2 : List ℤ := [14]
def w33far_3 : List ℤ := [12]
def w33far_4 : List ℤ := [10]
def w33far_5 : List ℤ := [8]
def w33far_6 : List ℤ := [6]
def w33far_7 : List ℤ := [4]
def w33far_8 : List ℤ := [4]
def w33far_9 : List ℤ := [4]
def w33far_10 : List ℤ := [6]
def w33far_11 : List ℤ := [8]
def w33far_12 : List ℤ := [10]
def w33far_13 : List ℤ := [12]
def w33far_14 : List ℤ := [14]
def w33far_15 : List ℤ := [16]
def w33far_16 : List ℤ := [18]
def w33farT : RowTree := .node (.node (.node (.node (.node (.leaf w33far_0) (.leaf w33far_16)) (.leaf w33far_8)) (.node (.leaf w33far_4) (.leaf w33far_12))) (.node (.node (.leaf w33far_2) (.leaf w33far_10)) (.node (.leaf w33far_6) (.leaf w33far_14)))) (.node (.node (.node (.leaf w33far_1) (.leaf w33far_9)) (.node (.leaf w33far_5) (.leaf w33far_13))) (.node (.node (.leaf w33far_3) (.leaf w33far_11)) (.node (.leaf w33far_7) (.leaf w33far_15))))
def w33Sigma : ℤ := 147424724515388529170186
def w33Mu : ℤ := 871135311300442719379
def w33C (k i : ℕ) : ℤ := w33ccT.get2 i (i - k)
def w33Wt : List ℕ := [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 256, 64, 64, 64, 64]
def w33wt (i : ℕ) : ℕ := w33Wt.getD i 1
theorem w33_check : gramBandCheck 17 (64 + 2 * 8) 48 8 8 (scaleBand w33wt w33mbT.get2)
    (scaleBand w33wt w33rbT.get2) (scaleFar w33wt 256 (fun i => w33farT.get2 i 0)) w33Sigma w33C w33Mu = true := by decide +kernel
theorem w33_wt : ∀ i < 17, 0 < w33wt i ∧ w33wt i ≤ 256 := by decide +kernel
theorem w33_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 17, ∀ j < 17, near 8 i j → |W i j - (symm (bandUp 8 w33mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w33rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 17, ∑ j ∈ (range 17).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w33farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w33Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 17, x i ^ 2 ≤ qform 17 W x :=
  gramBand_scaled w33wt 256 (fun i hi => (w33_wt i hi).1) (fun i hi => (w33_wt i hi).2) (by decide)
    (by decide) (by decide) w33_check W hWs hnear hfar x

def w34mb_0 : List ℤ := [38566910452210618180, 218121429397307782, 326770834936141, 96402472, 0, 0, 0, 0]
def w34mb_1 : List ℤ := [33288607587263886159, 990781428065894278, 243638675359393, 130488541, 0, 0, 0, 0]
def w34mb_2 : List ℤ := [24549279475527770352, 1316973571652146245, 131087258125393, 7123317, 0, 0, 0, 0]
def w34mb_3 : List ℤ := [13075357476301176760, 70748517044362105, 364800575787325, 23260592, 0, 0, 0, 0]
def w34mb_4 : List ℤ := [36100738678237164026, 224919743357219428, 338819180557973, 61769540, 0, 0, 0, 0]
def w34mb_5 : List ℤ := [33220373241879119412, 587527805830229896, 354870275011859, 4909099, 0, 0, 0, 0]
def w34mb_6 : List ℤ := [34437663976199886975, 45582689997194845, 60212503556880, 228765815, 0, 0, 0, 0]
def w34mb_7 : List ℤ := [5801364240474690456, 2094977128425565383, 380314233097443, 27339300, 0, 0, 0, 0]
def w34mb_8 : List ℤ := [36219783835053055924, 246281173307875797, 384153629164432, 65422445, 0, 0, 0, 0]
def w34mb_9 : List ℤ := [36248300832187355173, 578575987937526139, 325195958607933, 243739223, 0, 0, 0, 0]
def w34mb_10 : List ℤ := [30389378194047461722, 2111466130016565737, 31139696221852, 18733, 0, 0, 0, 0]
def w34mb_11 : List ℤ := [2878216034425326468, 160747604640528, 60813678282099, 230526758, 0, 0, 0, 0]
def w34mb_12 : List ℤ := [5591782217101022413, 1922214730393492502, 172910711143249, 159663673, 0, 0, 0, 0]
def w34mb_13 : List ℤ := [15740800773942926898, 1306024627172070311, 406129732880123, 168032889, 0, 0, 0, 0]
def w34mb_14 : List ℤ := [36597220763552444363, 1353279745521826475, 178752882144652, 5749620, 0, 0, 0, 0]
def w34mb_15 : List ℤ := [15938323671633414122, 45620379214569641, 383965055490230, 81426465, 0, 0, 0, 0]
def w34mb_16 : List ℤ := [33979510429721755066, 631500812052889924, 381800635898317, 182785459, 0, 0, 0, 0]
def w34mb_17 : List ℤ := [33454414831165637394, 1394121421053101482, 153799471198969, 543507, 0, 0, 0, 0]
def w34mb_18 : List ℤ := [13341922628872992073, 4071684681127186, 189358701436343, 178687924, 0, 0, 0, 0]
def w34mb_19 : List ℤ := [16320432263067655356, 1310434720482148653, 432995574098616, 15797852, 0, 0, 0, 0]
def w34mb_20 : List ℤ := [36937222074659122172, 113426767988176208, 58653953878986, 302662664, 0, 0, 0, 0]
def w34mb_21 : List ℤ := [4968375780452144383, 2143344374801191195, 454335061746915, 268434519, 0, 0, 0, 0]
def w34mb_22 : List ℤ := [38068984761241868404, 1869601294778162841, 106058288524434, 251690799, 0, 0, 0, 0]
def w34mb_23 : List ℤ := [8795314173152174851, 1722740751766119125, 106595645274237, 2016424, 0, 0, 0, 0]
def w34mb_24 : List ℤ := [8760265263785506700, 13614404051752369, 322126487941243, 100354480, 0, 0, 0, 0]
def w34mb_25 : List ℤ := [26301079902811607074, 660271098605328202, 282433790791006, 130186728, 0, 0, 0, 0]
def w34mb_26 : List ℤ := [22860531939359082951, 841872466305339962, 349352036660286, 160617546, 0, 0, 0, 0]
def w34mb_27 : List ℤ := [28022833996556802737, 1022740861375562056, 391164282523624, 8671083, 0, 0, 0, 0]
def w34mb_28 : List ℤ := [31064432933590370191, 54267302675717709, 393006257138754, 182944759, 0, 0, 0, 0]
def w34mb_29 : List ℤ := [30972600525114237155, 1125596592425410268, 333855047160639, 21881613, 0, 0, 0, 0]
def w34mb_30 : List ℤ := [26048353654464780939, 132709589874204098, 491948957011051, 386886747, 0, 0, 0, 0]
def w34mb_31 : List ℤ := [38084705098741322523, 2298520108666781443, 49483930195635, 41960, 0, 0, 0, 0]
def w34mb_32 : List ℤ := [3790009174523237124, 244702680775559, 57570450930759, 0, 0, 0, 0, 0]
def w34mb_33 : List ℤ := [4388206296570617048, 2121784682592708290, 0, 0, 0, 0, 0, 0]
def w34mb_34 : List ℤ := [4716538886485605849, 0, 0, 0, 0, 0, 0, 0]
def w34mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w34mb_0) (.leaf w34mb_32)) (.leaf w34mb_16)) (.node (.leaf w34mb_8) (.leaf w34mb_24))) (.node (.node (.leaf w34mb_4) (.leaf w34mb_20)) (.node (.leaf w34mb_12) (.leaf w34mb_28)))) (.node (.node (.node (.node (.leaf w34mb_2) (.leaf w34mb_34)) (.leaf w34mb_18)) (.node (.leaf w34mb_10) (.leaf w34mb_26))) (.node (.node (.leaf w34mb_6) (.leaf w34mb_22)) (.node (.leaf w34mb_14) (.leaf w34mb_30))))) (.node (.node (.node (.node (.node (.leaf w34mb_1) (.leaf w34mb_33)) (.leaf w34mb_17)) (.node (.leaf w34mb_9) (.leaf w34mb_25))) (.node (.node (.leaf w34mb_5) (.leaf w34mb_21)) (.node (.leaf w34mb_13) (.leaf w34mb_29)))) (.node (.node (.node (.leaf w34mb_3) (.leaf w34mb_19)) (.node (.leaf w34mb_11) (.leaf w34mb_27))) (.node (.node (.leaf w34mb_7) (.leaf w34mb_23)) (.node (.leaf w34mb_15) (.leaf w34mb_31)))))
def w34rb_0 : List ℤ := [2176624036883202049, 121701832119549953, 21376185729025, 11879817, 35, 2, 2, 2]
def w34rb_1 : List ℤ := [2176624036883202049, 121995275962155009, 21582722695169, 12139165, 36, 2, 2, 2]
def w34rb_2 : List ℤ := [2176624036883202049, 122288361174990849, 21790497964033, 12403208, 37, 2, 2, 2]
def w34rb_3 : List ℤ := [2176624032588234753, 122581089234452481, 21999513731073, 12672013, 39, 2, 2, 2]
def w34rb_4 : List ℤ := [2176624036883202049, 122873460140539905, 22209771962369, 12945647, 40, 2, 2, 2]
def w34rb_5 : List ℤ := [2176624036883202049, 123165474966994945, 22421274820609, 13224177, 41, 2, 2, 2]
def w34rb_6 : List ℤ := [2176624032588234753, 123457133982253057, 22634024402945, 13507673, 43, 2, 2, 2]
def w34rb_7 : List ℤ := [2176624032588234753, 123748437857402881, 22848022740993, 13796203, 45, 2, 2, 2]
def w34rb_8 : List ℤ := [2176624036883202049, 124039387397750785, 23063271833601, 14089837, 46, 2, 2, 2]
def w34rb_9 : List ℤ := [2176624036883202049, 124329983005949953, 23279773810689, 14388647, 48, 2, 2, 2]
def w34rb_10 : List ℤ := [2176624032588234753, 124620225353089025, 23497530507265, 14692703, 50, 2, 2, 2]
def w34rb_11 : List ℤ := [2176624032588234753, 124910114976038913, 23716544086017, 15002077, 52, 2, 2, 2]
def w34rb_12 : List ℤ := [2176624032588234753, 125199652680105985, 23936816447489, 15316842, 53, 2, 2, 2]
def w34rb_13 : List ℤ := [2176624036883202049, 125488839002161153, 24158349623297, 15637072, 55, 2, 2, 2]
def w34rb_14 : List ℤ := [2176624032588234753, 125777674613293057, 24381145448449, 15962840, 57, 2, 2, 2]
def w34rb_15 : List ℤ := [2176624036883202049, 126066159781937153, 24605205954561, 16294221, 59, 2, 2, 2]
def w34rb_16 : List ℤ := [2176624032588234753, 126354295716052993, 24830533009409, 16631290, 62, 2, 2, 2]
def w34rb_17 : List ℤ := [2176624032588234753, 126642082549858305, 25057128579073, 16974124, 64, 2, 2, 2]
def w34rb_18 : List ℤ := [2176624036883202049, 126929520820224001, 25284994498561, 17322799, 66, 2, 2, 2]
def w34rb_19 : List ℤ := [2176624036883202049, 127216611735109633, 25514132668417, 17677394, 68, 2, 2, 2]
def w34rb_20 : List ℤ := [2176624036883202049, 127503355562950657, 25744544890881, 18037985, 71, 2, 2, 2]
def w34rb_21 : List ℤ := [2176624032588234753, 127789752974835713, 25976233132033, 18404653, 73, 2, 2, 2]
def w34rb_22 : List ℤ := [2176624036883202049, 128075804239200257, 26209199128577, 18777477, 76, 2, 2, 2]
def w34rb_23 : List ℤ := [2176624032588234753, 128361510698221569, 26443444715521, 19156537, 79, 2, 2, 2]
def w34rb_24 : List ℤ := [2176624032588234753, 128646872351899649, 26678971727873, 19541914, 82, 2, 2, 2]
def w34rb_25 : List ℤ := [2176624036883202049, 128931890005540865, 26915781935105, 19933691, 84, 2, 2, 2]
def w34rb_26 : List ℤ := [2176624036883202049, 129216564330233857, 27153877073921, 20331949, 87, 2, 2, 2]
def w34rb_27 : List ℤ := [2176624036883202049, 129500895862849537, 27393258979329, 20736773, 90, 2, 2, 2]
def w34rb_28 : List ℤ := [2176624036883202049, 129784885408694273, 27633929355265, 21148246, 94, 2, 2, 0]
def w34rb_29 : List ℤ := [2176624032588234753, 130068533504638977, 27875889905665, 21566452, 97, 2, 0, 0]
def w34rb_30 : List ℤ := [2176624036883202049, 130351840419119105, 28119142432769, 21991479, 100, 0, 0, 0]
def w34rb_31 : List ℤ := [2176624036883202049, 130634807225876481, 28363688542209, 22423411, 0, 0, 0, 0]
def w34rb_32 : List ℤ := [2176624032588234753, 130917434461782017, 28609529970689, 0, 0, 0, 0, 0]
def w34rb_33 : List ℤ := [2176624032588234753, 131199722797924353, 0, 0, 0, 0, 0, 0]
def w34rb_34 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w34rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w34rb_0) (.leaf w34rb_32)) (.leaf w34rb_16)) (.node (.leaf w34rb_8) (.leaf w34rb_24))) (.node (.node (.leaf w34rb_4) (.leaf w34rb_20)) (.node (.leaf w34rb_12) (.leaf w34rb_28)))) (.node (.node (.node (.node (.leaf w34rb_2) (.leaf w34rb_34)) (.leaf w34rb_18)) (.node (.leaf w34rb_10) (.leaf w34rb_26))) (.node (.node (.leaf w34rb_6) (.leaf w34rb_22)) (.node (.leaf w34rb_14) (.leaf w34rb_30))))) (.node (.node (.node (.node (.node (.leaf w34rb_1) (.leaf w34rb_33)) (.leaf w34rb_17)) (.node (.leaf w34rb_9) (.leaf w34rb_25))) (.node (.node (.leaf w34rb_5) (.leaf w34rb_21)) (.node (.leaf w34rb_13) (.leaf w34rb_29)))) (.node (.node (.node (.leaf w34rb_3) (.leaf w34rb_19)) (.node (.leaf w34rb_11) (.leaf w34rb_27))) (.node (.node (.leaf w34rb_7) (.leaf w34rb_23)) (.node (.leaf w34rb_15) (.leaf w34rb_31)))))
def w34cc_0 : List ℤ := [196555075271293]
def w34cc_1 : List ℤ := [181201411735229, 1191554586577]
def w34cc_2 : List ℤ := [153024400672502, 5871043280199, 1785084979]
def w34cc_3 : List ℤ := [105094638194420, 9240886568405, 1443725148, 527]
def w34cc_4 : List ℤ := [189347407447079, 722749924752, 919813222, 773, 0]
def w34cc_5 : List ℤ := [180991545442744, 1275449423667, 3727132439, 50, 0, 0]
def w34cc_6 : List ℤ := [184536842448551, 3485525944008, 1921358891, 238, 0, 0, 0]
def w34cc_7 : List ℤ := [57596056010247, 265186626261, 2105286493, 350, 0, 0, 0, 0]
def w34cc_8 : List ℤ := [185614972900472, 39055876843465, 350351087, 29, 0, 0, 0, 0]
def w34cc_9 : List ℤ := [189753126878316, 1423190617322, 7090056616, 1331, 0, 0, 0, 0]
def w34cc_10 : List ℤ := [172354175063946, 3273927993460, 2222244209, 510, 0, 0, 0, 0]
def w34cc_11 : List ℤ := [1772341189975, 13154096605777, 1840162041, 378, 0, 0, 0, 0]
def w34cc_12 : List ℤ := [55580654236058, 95946303905, 193995821, 1379, 0, 0, 0, 0]
def w34cc_13 : List ℤ := [112281124967826, 37134482207179, 36842900346, 0, 0, 0, 0, 0]
def w34cc_14 : List ℤ := [190325646874386, 12488378806798, 3340396969, 139661, 0, 0, 0, 0]
def w34cc_15 : List ℤ := [118905781938450, 7634412827340, 3883808305, 3084, 0, 0, 0, 0]
def w34cc_16 : List ℤ := [183214783113718, 411895951956, 1008452769, 1607, 0, 0, 0, 0]
def w34cc_17 : List ℤ := [181630651158140, 3700942653807, 3467277470, 32, 0, 0, 0, 0]
def w34cc_18 : List ℤ := [106485797508103, 8241550569069, 2237566772, 735, 0, 0, 0, 0]
def w34cc_19 : List ℤ := [120849822230314, 40986168248, 909212843, 1071, 0, 0, 0, 0]
def w34cc_20 : List ℤ := [191325931114371, 11643115916741, 1909384746, 3, 0, 0, 0, 0]
def w34cc_21 : List ℤ := [49131109411669, 636329176155, 3847133979, 1802, 0, 0, 0, 0]
def w34cc_22 : List ℤ := [189105772375964, 46841976836180, 329172326, 140, 0, 0, 0, 0]
def w34cc_23 : List ℤ := [80059643151599, 10613129203656, 9929321008, 1699, 0, 0, 0, 0]
def w34cc_24 : List ℤ := [77136892239039, 23104929438447, 602197088, 5867, 0, 0, 0, 0]
def w34cc_25 : List ℤ := [159115038600330, 189083627374, 1429636492, 1429, 0, 0, 0, 0]
def w34cc_26 : List ℤ := [146979270749929, 4455643238623, 4483985186, 27, 0, 0, 0, 0]
def w34cc_27 : List ℤ := [164703681065019, 6150154241629, 1905922759, 1397, 0, 0, 0, 0]
def w34cc_28 : List ℤ := [174315673667345, 6667391613378, 2552155057, 879, 0, 0, 0, 0]
def w34cc_29 : List ℤ := [174158210306966, 334175744928, 2550091414, 1173, 0, 0, 0, 0]
def w34cc_30 : List ℤ := [158098247495989, 6939663235679, 2420822214, 57, 0, 0, 0, 0]
def w34cc_31 : List ℤ := [194847883060231, 901221583863, 2058324591, 1127, 0, 0, 0, 0]
def w34cc_32 : List ℤ := [29004285013994, 12666363750653, 3341126027, 135, 0, 0, 0, 0]
def w34cc_33 : List ℤ := [91578475943086, 17879669768, 545378911, 5255, 0, 0, 0, 0]
def w34cc_34 : List ℤ := [5638088237781, 92124710581499, 3946169297, 0, 0, 0, 0, 0]
def w34ccT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w34cc_0) (.leaf w34cc_32)) (.leaf w34cc_16)) (.node (.leaf w34cc_8) (.leaf w34cc_24))) (.node (.node (.leaf w34cc_4) (.leaf w34cc_20)) (.node (.leaf w34cc_12) (.leaf w34cc_28)))) (.node (.node (.node (.node (.leaf w34cc_2) (.leaf w34cc_34)) (.leaf w34cc_18)) (.node (.leaf w34cc_10) (.leaf w34cc_26))) (.node (.node (.leaf w34cc_6) (.leaf w34cc_22)) (.node (.leaf w34cc_14) (.leaf w34cc_30))))) (.node (.node (.node (.node (.node (.leaf w34cc_1) (.leaf w34cc_33)) (.leaf w34cc_17)) (.node (.leaf w34cc_9) (.leaf w34cc_25))) (.node (.node (.leaf w34cc_5) (.leaf w34cc_21)) (.node (.leaf w34cc_13) (.leaf w34cc_29)))) (.node (.node (.node (.leaf w34cc_3) (.leaf w34cc_19)) (.node (.leaf w34cc_11) (.leaf w34cc_27))) (.node (.node (.leaf w34cc_7) (.leaf w34cc_23)) (.node (.leaf w34cc_15) (.leaf w34cc_31)))))
def w34far_0 : List ℤ := [54]
def w34far_1 : List ℤ := [52]
def w34far_2 : List ℤ := [50]
def w34far_3 : List ℤ := [48]
def w34far_4 : List ℤ := [46]
def w34far_5 : List ℤ := [44]
def w34far_6 : List ℤ := [42]
def w34far_7 : List ℤ := [40]
def w34far_8 : List ℤ := [40]
def w34far_9 : List ℤ := [40]
def w34far_10 : List ℤ := [40]
def w34far_11 : List ℤ := [40]
def w34far_12 : List ℤ := [40]
def w34far_13 : List ℤ := [40]
def w34far_14 : List ℤ := [40]
def w34far_15 : List ℤ := [40]
def w34far_16 : List ℤ := [40]
def w34far_17 : List ℤ := [40]
def w34far_18 : List ℤ := [40]
def w34far_19 : List ℤ := [40]
def w34far_20 : List ℤ := [40]
def w34far_21 : List ℤ := [40]
def w34far_22 : List ℤ := [40]
def w34far_23 : List ℤ := [40]
def w34far_24 : List ℤ := [40]
def w34far_25 : List ℤ := [40]
def w34far_26 : List ℤ := [40]
def w34far_27 : List ℤ := [40]
def w34far_28 : List ℤ := [42]
def w34far_29 : List ℤ := [44]
def w34far_30 : List ℤ := [46]
def w34far_31 : List ℤ := [48]
def w34far_32 : List ℤ := [50]
def w34far_33 : List ℤ := [52]
def w34far_34 : List ℤ := [54]
def w34farT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w34far_0) (.leaf w34far_32)) (.leaf w34far_16)) (.node (.leaf w34far_8) (.leaf w34far_24))) (.node (.node (.leaf w34far_4) (.leaf w34far_20)) (.node (.leaf w34far_12) (.leaf w34far_28)))) (.node (.node (.node (.node (.leaf w34far_2) (.leaf w34far_34)) (.leaf w34far_18)) (.node (.leaf w34far_10) (.leaf w34far_26))) (.node (.node (.leaf w34far_6) (.leaf w34far_22)) (.node (.leaf w34far_14) (.leaf w34far_30))))) (.node (.node (.node (.node (.node (.leaf w34far_1) (.leaf w34far_33)) (.leaf w34far_17)) (.node (.leaf w34far_9) (.leaf w34far_25))) (.node (.node (.leaf w34far_5) (.leaf w34far_21)) (.node (.leaf w34far_13) (.leaf w34far_29)))) (.node (.node (.node (.leaf w34far_3) (.leaf w34far_19)) (.node (.leaf w34far_11) (.leaf w34far_27))) (.node (.node (.leaf w34far_7) (.leaf w34far_23)) (.node (.leaf w34far_15) (.leaf w34far_31)))))
def w34Sigma : ℤ := 159615859311425969958799
def w34Mu : ℤ := 4717645215609305262311
def w34C (k i : ℕ) : ℤ := w34ccT.get2 i (i - k)
def w34Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 256, 237]
def w34wt (i : ℕ) : ℕ := w34Wt.getD i 1
theorem w34_check : gramBandCheck 35 (64 + 2 * 8) 48 8 8 (scaleBand w34wt w34mbT.get2)
    (scaleBand w34wt w34rbT.get2) (scaleFar w34wt 256 (fun i => w34farT.get2 i 0)) w34Sigma w34C w34Mu = true := by decide +kernel
theorem w34_wt : ∀ i < 35, 0 < w34wt i ∧ w34wt i ≤ 256 := by decide +kernel
theorem w34_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 35, ∀ j < 35, near 8 i j → |W i j - (symm (bandUp 8 w34mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w34rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 35, ∑ j ∈ (range 35).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w34farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w34Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 35, x i ^ 2 ≤ qform 35 W x :=
  gramBand_scaled w34wt 256 (fun i hi => (w34_wt i hi).1) (fun i hi => (w34_wt i hi).2) (by decide)
    (by decide) (by decide) w34_check W hWs hnear hfar x

def w35mb_0 : List ℤ := [23117526171095890805, 10734825128578094, 199713292144526, 284194575, 0, 0, 0, 0]
def w35mb_1 : List ℤ := [14453844814807486339, 1470477596186935497, 511633971802914, 62750526, 0, 0, 0, 0]
def w35mb_2 : List ℤ := [36676837436159775555, 319497822047383171, 518919532543457, 32718230, 0, 0, 0, 0]
def w35mb_3 : List ℤ := [36884510614394364128, 163398810802560386, 387669266283086, 133698159, 0, 0, 0, 0]
def w35mb_4 : List ℤ := [27343598932889955904, 656989642110280196, 382088359940128, 472589064, 0, 0, 0, 0]
def w35mb_5 : List ℤ := [26727214539127158164, 2290374129096635010, 179613903648230, 448440183, 0, 0, 0, 0]
def w35mb_6 : List ℤ := [12437493004867060664, 2138400513798637663, 71943833212990, 2151965, 0, 0, 0, 0]
def w35mb_7 : List ℤ := [4937245036391574020, 10142234308267532, 348183875704008, 181595742, 0, 0, 0, 0]
def w35mb_8 : List ℤ := [23759113722785409494, 835200723650137827, 199666993636174, 328456848, 0, 0, 0, 0]
def w35mb_9 : List ℤ := [13518409013298137297, 1487322745452117474, 388404656937712, 176926277, 0, 0, 0, 0]
def w35mb_10 : List ℤ := [26068247373406651502, 787730530466577637, 556499640033482, 592679492, 0, 0, 0, 0]
def w35mb_11 : List ℤ := [37034051428416305929, 2600422830880038631, 36684937950977, 234306, 0, 0, 0, 0]
def w35mb_12 : List ℤ := [2415622118534851823, 1017636494666121, 169362977947135, 919318729, 0, 0, 0, 0]
def w35mb_13 : List ℤ := [11100466745148503320, 3905004251629038012, 83064669806309, 21808434, 0, 0, 0, 0]
def w35mb_14 : List ℤ := [5382894062911576687, 91566804772431778, 562668011054471, 61097774, 0, 0, 0, 0]
def w35mb_15 : List ℤ := [36239185138277452058, 250638209226197926, 474341609759187, 130581774, 0, 0, 0, 0]
def w35mb_16 : List ℤ := [30316634026634860904, 527048408590949447, 230493639661779, 396293786, 0, 0, 0, 0]
def w35mb_17 : List ℤ := [14622811575200977791, 1576829750701452272, 589072655875958, 68565660, 0, 0, 0, 0]
def w35mb_18 : List ℤ := [37029953260464450570, 268734790603295601, 598205564674135, 555917513, 0, 0, 0, 0]
def w35mb_19 : List ℤ := [37309326622023673424, 2146201385072219438, 129098372109507, 0, 0, 0, 0, 0]
def w35mb_20 : List ℤ := [7976214523065388331, 1647171976487617189, 0, 0, 0, 0, 0, 0]
def w35mb_21 : List ℤ := [11814179828525712967, 0, 0, 0, 0, 0, 0, 0]
def w35mbT : RowTree := .node (.node (.node (.node (.node (.leaf w35mb_0) (.leaf w35mb_16)) (.leaf w35mb_8)) (.node (.node (.leaf w35mb_4) (.leaf w35mb_20)) (.leaf w35mb_12))) (.node (.node (.node (.leaf w35mb_2) (.leaf w35mb_18)) (.leaf w35mb_10)) (.node (.leaf w35mb_6) (.leaf w35mb_14)))) (.node (.node (.node (.node (.leaf w35mb_1) (.leaf w35mb_17)) (.leaf w35mb_9)) (.node (.node (.leaf w35mb_5) (.leaf w35mb_21)) (.leaf w35mb_13))) (.node (.node (.node (.leaf w35mb_3) (.leaf w35mb_19)) (.leaf w35mb_11)) (.node (.leaf w35mb_7) (.leaf w35mb_15))))
def w35rb_0 : List ℤ := [2176624036883202049, 132606099906887681, 30111873171457, 25647703, 131, 2, 2, 2]
def w35rb_1 : List ℤ := [2176624036883202049, 132886367326699521, 30366828003329, 26138078, 136, 2, 2, 2]
def w35rb_2 : List ℤ := [2176624036883202049, 133166299470626817, 30623091163137, 26636169, 140, 2, 2, 2]
def w35rb_3 : List ℤ := [2176624036883202049, 133445897815064577, 30880664289281, 27142070, 145, 2, 2, 2]
def w35rb_4 : List ℤ := [2176624036883202049, 133725162762665985, 31139548790785, 27655876, 150, 2, 2, 2]
def w35rb_5 : List ℤ := [2176624036883202049, 134004094716084225, 31399746338817, 28177682, 155, 2, 2, 2]
def w35rb_6 : List ℤ := [2176624036883202049, 134282694749061121, 31661258375169, 28707585, 160, 2, 2, 2]
def w35rb_7 : List ℤ := [2176624032588234753, 134560962861596673, 31924086538241, 29245681, 166, 2, 2, 2]
def w35rb_8 : List ℤ := [2176624032588234753, 134838900127432705, 32188232171521, 29792068, 171, 2, 2, 2]
def w35rb_9 : List ℤ := [2176624036883202049, 135116507083440129, 32453696847873, 30346845, 177, 2, 2, 2]
def w35rb_10 : List ℤ := [2176624036883202049, 135393784266489857, 32720482009089, 30910112, 183, 2, 2, 2]
def w35rb_11 : List ℤ := [2176624036883202049, 135670732347670529, 32988589096961, 31481967, 189, 2, 2, 2]
def w35rb_12 : List ℤ := [2176624032588234753, 135947351729635329, 33258019684353, 32062513, 195, 2, 2, 2]
def w35rb_13 : List ℤ := [2176624032588234753, 136223643620343809, 33528775114753, 32651851, 201, 2, 2, 2]
def w35rb_14 : List ℤ := [2176624032588234753, 136499607885578241, 33800856797185, 33250083, 208, 2, 2, 2]
def w35rb_15 : List ℤ := [2176624032588234753, 136775245464862721, 34074266107905, 33857314, 214, 2, 2, 0]
def w35rb_16 : List ℤ := [2176624036883202049, 137050557163503617, 34349004488705, 34473647, 221, 2, 0, 0]
def w35rb_17 : List ℤ := [2176624036883202049, 137325543249936385, 34625073446913, 35099186, 228, 0, 0, 0]
def w35rb_18 : List ℤ := [2176624036883202049, 137600204529467393, 34902474162177, 35734039, 0, 0, 0, 0]
def w35rb_19 : List ℤ := [2176624036883202049, 137874541538967553, 35181208010753, 0, 0, 0, 0, 0]
def w35rb_20 : List ℤ := [2176624032588234753, 138148555083743233, 0, 0, 0, 0, 0, 0]
def w35rb_21 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w35rbT : RowTree := .node (.node (.node (.node (.node (.leaf w35rb_0) (.leaf w35rb_16)) (.leaf w35rb_8)) (.node (.node (.leaf w35rb_4) (.leaf w35rb_20)) (.leaf w35rb_12))) (.node (.node (.node (.leaf w35rb_2) (.leaf w35rb_18)) (.leaf w35rb_10)) (.node (.leaf w35rb_6) (.leaf w35rb_14)))) (.node (.node (.node (.node (.leaf w35rb_1) (.leaf w35rb_17)) (.leaf w35rb_9)) (.node (.node (.leaf w35rb_5) (.leaf w35rb_21)) (.leaf w35rb_13))) (.node (.node (.node (.leaf w35rb_3) (.leaf w35rb_19)) (.leaf w35rb_11)) (.node (.leaf w35rb_7) (.leaf w35rb_15))))
def w35cc_0 : List ℤ := [12596184431928]
def w35cc_1 : List ℤ := [9213501727838, 7147482131]
def w35cc_2 : List ℤ := [16415607747771, 1338538206777, 132973492]
def w35cc_3 : List ℤ := [16521932368512, 163195057605, 465727376, 189]
def w35cc_4 : List ℤ := [13891416073794, 82941417760, 265118577, 57, 0]
def w35cc_5 : List ℤ := [13698423267654, 396650340842, 196787563, 17, 0, 0]
def w35cc_6 : List ℤ := [8123289459392, 1402267583380, 230682369, 68, 0, 0, 0]
def w35cc_7 : List ℤ := [414895125957, 2207753094185, 109968032, 285, 0, 0, 0, 0]
def w35cc_8 : List ℤ := [12761478025347, 204622953671, 74277706, 275, 0, 0, 0, 0]
def w35cc_9 : List ℤ := [8758068953025, 548779270065, 7038294528, 2, 0, 0, 0, 0]
def w35cc_10 : List ℤ := [13324445447964, 1424267182004, 131220661, 3671, 0, 0, 0, 0]
def w35cc_11 : List ℤ := [56477966688274, 1665389527210, 1249390421, 725, 0, 0, 0, 0]
def w35cc_12 : List ℤ := [3742611458282, 29353841968197, 7926732643, 3834, 0, 0, 0, 0]
def w35cc_13 : List ℤ := [13962252303130, 96669003119, 34374068, 701, 0, 0, 0, 0]
def w35cc_14 : List ℤ := [3790649773359, 9883370685325, 19265029807, 0, 0, 0, 0, 0]
def w35cc_15 : List ℤ := [16306535513530, 454187699566, 93725297, 46620, 0, 0, 0, 0]
def w35cc_16 : List ℤ := [14759396833113, 128831059903, 2792435356, 25, 0, 0, 0, 0]
def w35cc_17 : List ℤ := [9281230508097, 299485585063, 243964493, 303, 0, 0, 0, 0]
def w35cc_18 : List ℤ := [16496079487182, 1424869444400, 130974711, 67, 0, 0, 0, 0]
def w35cc_19 : List ℤ := [16627407506783, 136582196906, 532304839, 225, 0, 0, 0, 0]
def w35cc_20 : List ℤ := [5413107491027, 1082535240009, 304135290, 62, 0, 0, 0, 0]
def w35cc_21 : List ℤ := [7570029763192, 2552038328960, 65116841, 283, 0, 0, 0, 0]
def w35ccT : RowTree := .node (.node (.node (.node (.node (.leaf w35cc_0) (.leaf w35cc_16)) (.leaf w35cc_8)) (.node (.node (.leaf w35cc_4) (.leaf w35cc_20)) (.leaf w35cc_12))) (.node (.node (.node (.leaf w35cc_2) (.leaf w35cc_18)) (.leaf w35cc_10)) (.node (.leaf w35cc_6) (.leaf w35cc_14)))) (.node (.node (.node (.node (.leaf w35cc_1) (.leaf w35cc_17)) (.leaf w35cc_9)) (.node (.node (.leaf w35cc_5) (.leaf w35cc_21)) (.leaf w35cc_13))) (.node (.node (.node (.leaf w35cc_3) (.leaf w35cc_19)) (.leaf w35cc_11)) (.node (.leaf w35cc_7) (.leaf w35cc_15))))
def w35far_0 : List ℤ := [28]
def w35far_1 : List ℤ := [26]
def w35far_2 : List ℤ := [24]
def w35far_3 : List ℤ := [22]
def w35far_4 : List ℤ := [20]
def w35far_5 : List ℤ := [18]
def w35far_6 : List ℤ := [16]
def w35far_7 : List ℤ := [14]
def w35far_8 : List ℤ := [14]
def w35far_9 : List ℤ := [14]
def w35far_10 : List ℤ := [14]
def w35far_11 : List ℤ := [14]
def w35far_12 : List ℤ := [14]
def w35far_13 : List ℤ := [14]
def w35far_14 : List ℤ := [14]
def w35far_15 : List ℤ := [16]
def w35far_16 : List ℤ := [18]
def w35far_17 : List ℤ := [20]
def w35far_18 : List ℤ := [22]
def w35far_19 : List ℤ := [24]
def w35far_20 : List ℤ := [26]
def w35far_21 : List ℤ := [28]
def w35farT : RowTree := .node (.node (.node (.node (.node (.leaf w35far_0) (.leaf w35far_16)) (.leaf w35far_8)) (.node (.node (.leaf w35far_4) (.leaf w35far_20)) (.leaf w35far_12))) (.node (.node (.node (.leaf w35far_2) (.leaf w35far_18)) (.leaf w35far_10)) (.node (.leaf w35far_6) (.leaf w35far_14)))) (.node (.node (.node (.node (.leaf w35far_1) (.leaf w35far_17)) (.leaf w35far_9)) (.node (.node (.leaf w35far_5) (.leaf w35far_21)) (.leaf w35far_13))) (.node (.node (.node (.leaf w35far_3) (.leaf w35far_19)) (.leaf w35far_11)) (.node (.leaf w35far_7) (.leaf w35far_15))))
def w35Sigma : ℤ := 37106885769323407035850915
def w35Mu : ℤ := 61918887996509206238690
def w35C (k i : ℕ) : ℤ := w35ccT.get2 i (i - k)
def w35Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 608, 4096, 340, 406, 181, 181, 181, 181, 181, 181, 181]
def w35wt (i : ℕ) : ℕ := w35Wt.getD i 1
theorem w35_check : gramBandCheck 22 (64 + 2 * 12) 48 8 8 (scaleBand w35wt w35mbT.get2)
    (scaleBand w35wt w35rbT.get2) (scaleFar w35wt 4096 (fun i => w35farT.get2 i 0)) w35Sigma w35C w35Mu = true := by decide +kernel
theorem w35_wt : ∀ i < 22, 0 < w35wt i ∧ w35wt i ≤ 4096 := by decide +kernel
theorem w35_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 22, ∀ j < 22, near 8 i j → |W i j - (symm (bandUp 8 w35mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w35rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 22, ∑ j ∈ (range 22).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w35farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w35Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 22, x i ^ 2 ≤ qform 22 W x :=
  gramBand_scaled w35wt 4096 (fun i hi => (w35_wt i hi).1) (fun i hi => (w35_wt i hi).2) (by decide)
    (by decide) (by decide) w35_check W hWs hnear hfar x

def w36mb_0 : List ℤ := [32054995644470633404, 648905786048573804, 622557722604649, 304605276, 0, 0, 0, 0]
def w36mb_1 : List ℤ := [36738051918127636140, 1054335240285747261, 390228387138712, 156236086, 0, 0, 0, 0]
def w36mb_2 : List ℤ := [22832858068371752073, 533073496691612702, 529472104720081, 106625423, 0, 0, 0, 0]
def w36mb_3 : List ℤ := [30750424436420231040, 358158005215037775, 602101403728285, 19628587, 0, 0, 0, 0]
def w36mb_4 : List ℤ := [34706502714911518147, 64474768564213199, 140114461898252, 618262270, 0, 0, 0, 0]
def w36mb_5 : List ℤ := [8028325736393479864, 2006584392553682629, 320710375232449, 461858912, 0, 0, 0, 0]
def w36mb_6 : List ℤ := [18225709153810198426, 1475978927558185188, 653666357617078, 524229315, 0, 0, 0, 0]
def w36mb_7 : List ℤ := [36826879657334190002, 1653538788934965455, 251826624173822, 504760742, 0, 0, 0, 0]
def w36mb_8 : List ℤ := [14065788163929821734, 1568566736089030193, 245269301900146, 12143304, 0, 0, 0, 0]
def w36mb_9 : List ℤ := [13594820844409027188, 37263271698992215, 568783139275190, 203669727, 0, 0, 0, 0]
def w36mb_10 : List ℤ := [31338680511366313478, 612032744405302059, 665185994775970, 78823471, 0, 0, 0, 0]
def w36mb_11 : List ℤ := [36362116655249820998, 232895342775374092, 110083595571625, 1147342343, 0, 0, 0, 0]
def w36mb_12 : List ℤ := [5980916363054818857, 3351692830788536842, 387808333598748, 29239544, 0, 0, 0, 0]
def w36mb_13 : List ℤ := [20859832760356618938, 84414661482641343, 662048238287135, 112370304, 0, 0, 0, 0]
def w36mb_14 : List ℤ := [35386392420588696490, 317589900012662202, 497891372048267, 765820738, 0, 0, 0, 0]
def w36mb_15 : List ℤ := [26425480470142069563, 2138869646740678035, 363704464189446, 0, 0, 0, 0, 0]
def w36mb_16 : List ℤ := [19134843493277296881, 2440964165041801281, 0, 0, 0, 0, 0, 0]
def w36mb_17 : List ℤ := [2593239623759023314, 0, 0, 0, 0, 0, 0, 0]
def w36mbT : RowTree := .node (.node (.node (.node (.node (.leaf w36mb_0) (.leaf w36mb_16)) (.leaf w36mb_8)) (.node (.leaf w36mb_4) (.leaf w36mb_12))) (.node (.node (.leaf w36mb_2) (.leaf w36mb_10)) (.node (.leaf w36mb_6) (.leaf w36mb_14)))) (.node (.node (.node (.node (.leaf w36mb_1) (.leaf w36mb_17)) (.leaf w36mb_9)) (.node (.leaf w36mb_5) (.leaf w36mb_13))) (.node (.node (.leaf w36mb_3) (.leaf w36mb_11)) (.node (.leaf w36mb_7) (.leaf w36mb_15))))
def w36rb_0 : List ℤ := [2176624036883202049, 139513789358800897, 36881682923521, 40447829, 294, 2, 2, 2]
def w36rb_1 : List ℤ := [2176624036883202049, 139785874194825217, 37169786257409, 41161092, 303, 2, 2, 2]
def w36rb_2 : List ℤ := [2176624036883202049, 140057639324221441, 37459233013761, 41884658, 312, 2, 2, 2]
def w36rb_3 : List ℤ := [2176624036883202049, 140329085552295937, 37750024699905, 42618640, 322, 2, 2, 2]
def w36rb_4 : List ℤ := [2176624036883202049, 140600213952790529, 38042162429953, 43363153, 332, 2, 2, 2]
def w36rb_5 : List ℤ := [2176624032588234753, 140871025062576129, 38335647580161, 44118313, 342, 2, 2, 2]
def w36rb_6 : List ℤ := [2176624036883202049, 141141518881652737, 38630481133569, 44884236, 353, 2, 2, 2]
def w36rb_7 : List ℤ := [2176624032588234753, 141411695946891265, 38926664531969, 45661040, 364, 2, 2, 2]
def w36rb_8 : List ℤ := [2176624036883202049, 141681558137339905, 39224198823937, 46448844, 375, 2, 2, 2]
def w36rb_9 : List ℤ := [2176624032588234753, 141951104647692289, 39523085189121, 47247766, 387, 2, 2, 2]
def w36rb_10 : List ℤ := [2176624032588234753, 142220336820125697, 39823324807169, 48057927, 399, 2, 2, 2]
def w36rb_11 : List ℤ := [2176624032588234753, 142489254923075585, 40124918792193, 48879447, 411, 2, 2, 0]
def w36rb_12 : List ℤ := [2176624032588234753, 142757860030283777, 40427868389377, 49712448, 423, 2, 0, 0]
def w36rb_13 : List ℤ := [2176624036883202049, 143026151873314817, 40732174647297, 50557053, 436, 0, 0, 0]
def w36rb_14 : List ℤ := [2176624036883202049, 143294131794345985, 41037838745601, 51413385, 0, 0, 0, 0]
def w36rb_15 : List ℤ := [2176624036883202049, 143561800598683649, 41344861732865, 0, 0, 0, 0, 0]
def w36rb_16 : List ℤ := [2176624036883202049, 143829158017892353, 0, 0, 0, 0, 0, 0]
def w36rb_17 : List ℤ := [2176624032588234753, 0, 0, 0, 0, 0, 0, 0]
def w36rbT : RowTree := .node (.node (.node (.node (.node (.leaf w36rb_0) (.leaf w36rb_16)) (.leaf w36rb_8)) (.node (.leaf w36rb_4) (.leaf w36rb_12))) (.node (.node (.leaf w36rb_2) (.leaf w36rb_10)) (.node (.leaf w36rb_6) (.leaf w36rb_14)))) (.node (.node (.node (.node (.leaf w36rb_1) (.leaf w36rb_17)) (.leaf w36rb_9)) (.node (.leaf w36rb_5) (.leaf w36rb_13))) (.node (.node (.leaf w36rb_3) (.leaf w36rb_11)) (.node (.leaf w36rb_7) (.leaf w36rb_15))))
def w36cc_0 : List ℤ := [21527131300430]
def w36cc_1 : List ℤ := [23224664628892, 505726117626]
def w36cc_2 : List ℤ := [17486009816001, 761628422680, 485191698]
def w36cc_3 : List ℤ := [20950050855605, 511453132635, 281896248, 237]
def w36cc_4 : List ℤ := [22482144548669, 286807627997, 508009996, 113, 0]
def w36cc_5 : List ℤ := [7611315796657, 48107902919, 482174737, 102, 0, 0]
def w36cc_6 : List ℤ := [14472251870188, 4423005909272, 104559891, 16, 0, 0, 0]
def w36cc_7 : List ℤ := [23198035694269, 1710838836209, 706924711, 461, 0, 0, 0, 0]
def w36cc_8 : List ℤ := [12560614845957, 1195811635202, 757774068, 1018, 0, 0, 0, 0]
def w36cc_9 : List ℤ := [12120186196905, 2095117593923, 182125275, 608, 0, 0, 0, 0]
def w36cc_10 : List ℤ := [21188895520855, 51524586706, 327606225, 365, 0, 0, 0, 0]
def w36cc_11 : List ℤ := [23086951808659, 484601237235, 787330937, 16, 0, 0, 0, 0]
def w36cc_12 : List ℤ := [4846911874035, 169233265142, 526689515, 282, 0, 0, 0, 0]
def w36cc_13 : List ℤ := [11770354061078, 11601626460510, 79997405, 62, 0, 0, 0, 0]
def w36cc_14 : List ℤ := [22733894398402, 118999763200, 1342368957, 834, 0, 0, 0, 0]
def w36cc_15 : List ℤ := [19043852523438, 234370845668, 943669584, 101, 0, 0, 0, 0]
def w36cc_16 : List ℤ := [41282913383850, 4828499997104, 941552479, 410, 0, 0, 0, 0]
def w36cc_17 : List ℤ := [854056959254, 40671333808477, 5126650264, 9043, 0, 0, 0, 0]
def w36ccT : RowTree := .node (.node (.node (.node (.node (.leaf w36cc_0) (.leaf w36cc_16)) (.leaf w36cc_8)) (.node (.leaf w36cc_4) (.leaf w36cc_12))) (.node (.node (.leaf w36cc_2) (.leaf w36cc_10)) (.node (.leaf w36cc_6) (.leaf w36cc_14)))) (.node (.node (.node (.node (.leaf w36cc_1) (.leaf w36cc_17)) (.leaf w36cc_9)) (.node (.leaf w36cc_5) (.leaf w36cc_13))) (.node (.node (.leaf w36cc_3) (.leaf w36cc_11)) (.node (.leaf w36cc_7) (.leaf w36cc_15))))
def w36far_0 : List ℤ := [20]
def w36far_1 : List ℤ := [18]
def w36far_2 : List ℤ := [16]
def w36far_3 : List ℤ := [14]
def w36far_4 : List ℤ := [12]
def w36far_5 : List ℤ := [10]
def w36far_6 : List ℤ := [8]
def w36far_7 : List ℤ := [6]
def w36far_8 : List ℤ := [6]
def w36far_9 : List ℤ := [6]
def w36far_10 : List ℤ := [6]
def w36far_11 : List ℤ := [8]
def w36far_12 : List ℤ := [10]
def w36far_13 : List ℤ := [12]
def w36far_14 : List ℤ := [14]
def w36far_15 : List ℤ := [16]
def w36far_16 : List ℤ := [18]
def w36far_17 : List ℤ := [20]
def w36farT : RowTree := .node (.node (.node (.node (.node (.leaf w36far_0) (.leaf w36far_16)) (.leaf w36far_8)) (.node (.leaf w36far_4) (.leaf w36far_12))) (.node (.node (.leaf w36far_2) (.leaf w36far_10)) (.node (.leaf w36far_6) (.leaf w36far_14)))) (.node (.node (.node (.node (.leaf w36far_1) (.leaf w36far_17)) (.leaf w36far_9)) (.node (.leaf w36far_5) (.leaf w36far_13))) (.node (.node (.leaf w36far_3) (.leaf w36far_11)) (.node (.leaf w36far_7) (.leaf w36far_15))))
def w36Sigma : ℤ := 144698982870537765346355
def w36Mu : ℤ := 541950079514392404089
def w36C (k i : ℕ) : ℤ := w36ccT.get2 i (i - k)
def w36Wt : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 41, 256]
def w36wt (i : ℕ) : ℕ := w36Wt.getD i 1
theorem w36_check : gramBandCheck 18 (64 + 2 * 8) 48 8 8 (scaleBand w36wt w36mbT.get2)
    (scaleBand w36wt w36rbT.get2) (scaleFar w36wt 256 (fun i => w36farT.get2 i 0)) w36Sigma w36C w36Mu = true := by decide +kernel
theorem w36_wt : ∀ i < 18, 0 < w36wt i ∧ w36wt i ≤ 256 := by decide +kernel
theorem w36_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 18, ∀ j < 18, near 8 i j → |W i j - (symm (bandUp 8 w36mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w36rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w36farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w36Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 18, x i ^ 2 ≤ qform 18 W x :=
  gramBand_scaled w36wt 256 (fun i hi => (w36_wt i hi).1) (fun i hi => (w36_wt i hi).2) (by decide)
    (by decide) (by decide) w36_check W hWs hnear hfar x

def w37mb_0 : List ℤ := [12084050561025306723, 419993680536058447, 664971377099819, 466266594, 0, 0, 0, 0]
def w37mb_1 : List ℤ := [33480879410310683670, 1176204257888257135, 415516742009750, 42343756, 0, 0, 0, 0]
def w37mb_2 : List ℤ := [20758551548441164819, 105441531484574719, 726057579478807, 118879971, 0, 0, 0, 0]
def w37mb_3 : List ℤ := [36046007216660816321, 290019495904620969, 568127233761738, 0, 0, 0, 0, 0]
def w37mb_4 : List ℤ := [28012971039188869423, 1189462813465828890, 0, 0, 0, 0, 0, 0]
def w37mb_5 : List ℤ := [32385234770463871648, 0, 0, 0, 0, 0, 0, 0]
def w37mbT : RowTree := .node (.node (.node (.leaf w37mb_0) (.leaf w37mb_4)) (.leaf w37mb_2)) (.node (.node (.leaf w37mb_1) (.leaf w37mb_5)) (.leaf w37mb_3))
def w37rb_0 : List ℤ := [2176624032588234753, 145161302791159809, 43215597207553, 57746620, 552, 2, 0, 0]
def w37rb_1 : List ℤ := [2176624036883202049, 145426807200415745, 43532162564097, 58701318, 568, 0, 0, 0]
def w37rb_2 : List ℤ := [2176624036883202049, 145692004787945473, 43850095263745, 59668893, 0, 0, 0, 0]
def w37rb_3 : List ℤ := [2176624032588234753, 145956896090619905, 44169396420609, 0, 0, 0, 0, 0]
def w37rb_4 : List ℤ := [2176624036883202049, 146221481913745409, 0, 0, 0, 0, 0, 0]
def w37rb_5 : List ℤ := [2176624036883202049, 0, 0, 0, 0, 0, 0, 0]
def w37rbT : RowTree := .node (.node (.node (.leaf w37rb_0) (.leaf w37rb_4)) (.leaf w37rb_2)) (.node (.node (.leaf w37rb_1) (.leaf w37rb_5)) (.leaf w37rb_3))
def w37cc_0 : List ℤ := [21560394535523]
def w37cc_1 : List ℤ := [217642171401440, 70265866765863]
def w37cc_2 : List ℤ := [116531489099422, 16335886917890, 111251174367]
def w37cc_3 : List ℤ := [245253363197628, 2740291623608, 5783629127, 78007]
def w37cc_4 : List ℤ := [189227707894562, 3582147827639, 18874898110, 589, 0]
def w37cc_5 : List ℤ := [221686380353698, 19042324468921, 7017581818, 3090, 0, 0]
def w37ccT : RowTree := .node (.node (.node (.leaf w37cc_0) (.leaf w37cc_4)) (.leaf w37cc_2)) (.node (.node (.leaf w37cc_1) (.leaf w37cc_5)) (.leaf w37cc_3))
def w37far_0 : List ℤ := [0]
def w37far_1 : List ℤ := [0]
def w37far_2 : List ℤ := [0]
def w37far_3 : List ℤ := [0]
def w37far_4 : List ℤ := [0]
def w37far_5 : List ℤ := [0]
def w37farT : RowTree := .node (.node (.node (.leaf w37far_0) (.leaf w37far_4)) (.leaf w37far_2)) (.node (.node (.leaf w37far_1) (.leaf w37far_5)) (.leaf w37far_3))
def w37Sigma : ℤ := 784847280125224792437800
def w37Mu : ℤ := 634207990830241115044228
def w37C (k i : ℕ) : ℤ := w37ccT.get2 i (i - k)
def w37Wt : List ℕ := [256, 215, 215, 215, 215, 215]
def w37wt (i : ℕ) : ℕ := w37Wt.getD i 1
theorem w37_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w37wt w37mbT.get2)
    (scaleBand w37wt w37rbT.get2) (scaleFar w37wt 256 (fun i => w37farT.get2 i 0)) w37Sigma w37C w37Mu = true := by decide +kernel
theorem w37_wt : ∀ i < 6, 0 < w37wt i ∧ w37wt i ≤ 256 := by decide +kernel
theorem w37_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w37mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w37rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w37farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w37Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w37wt 256 (fun i hi => (w37_wt i hi).1) (fun i hi => (w37_wt i hi).2) (by decide)
    (by decide) (by decide) w37_check W hWs hnear hfar x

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
def ctrNums_33 : List ℤ := [755885618266235207680, 757443893137110466560, 759001478855525924864, 760558377746461097984, 762114592120893341696, 763670124275919093760, 765224976494873411584, 766779151047447805952, 768332650189807419392, 769885476164706762752, 771437631201603223552, 772989117516771229696, 774539937313413136384, 776090092781769719808, 777639586099230539776, 779188419430440894464, 780736594927409168384]
def ctrNums_34 : List ℤ := [786922761176636588032, 788467679347574702080, 790011952336792453120, 791555582210739011584, 793098571024041508864, 794640920819601768448, 796182633628693168128, 797723711471054225408, 799264156354984148992, 800803970277434195968, 802343155224100470784, 803881713169515020288, 805419646077135224832, 806956955899433582592, 808493644577985134592, 810029714043555545088, 811565166216186691584, 813100003005282123776, 814634226309692391424, 816167838017797750784, 817700840007591526400, 819233234146762031104, 820765022292773306368, 822296206292945731584, 823826787984535584768, 825356769194813423616, 826886151741142073344, 828414937431053697024, 829943128062325686272, 831470725423057338368, 832997731291742863360, 834524147437347274752, 836049975619377692672, 837575217587957923840, 839099875083898585088]
def ctrNums_35 : List ℤ := [845192694835504218112, 846714455759407677440, 848235642463905382400, 849756256626572001280, 851276299916219514880, 852795773992961835008, 854314680508281126912, 855833021105091248128, 857350797417801842688, 858868011072381911040, 860384663686421676032, 861900756869194842112, 863416292221720199168, 864931271336822177792, 866445695799190749184, 867959567185441456128, 869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800, 875520682598644449280, 877031268192307642368]
def ctrNums_36 : List ℤ := [883068203060107149312, 884576092414355963904, 886083447002998767616, 887590268302856552448, 889096557783453532160, 890602316907068522496, 892107547128787107840, 893612249896551317504, 895116426651211137024, 896620078826573529088, 898123207849451978752, 899625815139715645440, 901127902110337859584, 902629470167444226048, 904130520710360203264, 905631055131658027008, 907131074817204027392, 908630581146204504064]
def ctrNums_37 : List ℤ := [914623500250348519424, 916120460254817812480, 917616915040668352512, 919112865941751332864, 920608314285614825472, 922103261393545592832]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12, ctrNums_13, ctrNums_14, ctrNums_15, ctrNums_16, ctrNums_17, ctrNums_18, ctrNums_19, ctrNums_20, ctrNums_21, ctrNums_22, ctrNums_23, ctrNums_24, ctrNums_25, ctrNums_26, ctrNums_27, ctrNums_28, ctrNums_29, ctrNums_30, ctrNums_31, ctrNums_32, ctrNums_33, ctrNums_34, ctrNums_35, ctrNums_36, ctrNums_37]
def sizes : List ℕ := [3, 4, 4, 4, 5, 2, 5, 6, 13, 6, 5, 6, 25, 7, 9, 8, 6, 14, 3, 6, 8, 11, 8, 5, 18, 8, 11, 31, 8, 32, 26, 1, 8, 17, 35, 22, 18, 6]
def nw (w : Fin 38) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (454863562364420096 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 2, 4, 3443, 757651, 5363209, 112029207, 112029207, 2, 2, 2, 8, 1356, 5236, 22277, 70979, 164052, 721666, 1095995, 2058564, 4266986, 10112012, 18563123, 27682111, 78422619, 125742480, 222859517, 222859517, 2, 3, 8, 16, 14, 30, 115, 259, 491, 491]
noncomputable def r (w : Fin 38) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 38 → ℝ := ![(w0Mu : ℝ) / 2 ^ 64, (w1Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w2Mu : ℝ) / 2 ^ 64, (w3Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w4Mu : ℝ) / 2 ^ 64, (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w10Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w11Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w12Mu : ℝ) / 2 ^ 64, (w13Mu : ℝ) / 2 ^ 64, (w14Mu : ℝ) / 2 ^ 64, (w15Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w16Mu : ℝ) / 2 ^ 64, (w17Mu : ℝ) / 2 ^ 64, (w18Mu : ℝ) / 2 ^ 64, (w19Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w20Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w21Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w22Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w23Mu : ℝ) / 2 ^ 64, (w24Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w25Mu : ℝ) / 2 ^ 64, (w26Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w27Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w28Mu : ℝ) / 2 ^ 64, (w29Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w30Mu : ℝ) / 2 ^ 64, (w31Mu : ℝ) / 2 ^ 64, (w32Mu : ℝ) / 2 ^ 64, (w33Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w34Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w35Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w36Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w37Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 3690653323918870

noncomputable def mbT : Fin 38 → RowTree := ![w0mbT, w1mbT, w2mbT, w3mbT, w4mbT, w5mbT, w6mbT, w7mbT, w8mbT, w9mbT, w10mbT, w11mbT, w12mbT, w13mbT, w14mbT, w15mbT, w16mbT, w17mbT, w18mbT, w19mbT, w20mbT, w21mbT, w22mbT, w23mbT, w24mbT, w25mbT, w26mbT, w27mbT, w28mbT, w29mbT, w30mbT, w31mbT, w32mbT, w33mbT, w34mbT, w35mbT, w36mbT, w37mbT]
noncomputable def rbT : Fin 38 → RowTree := ![w0rbT, w1rbT, w2rbT, w3rbT, w4rbT, w5rbT, w6rbT, w7rbT, w8rbT, w9rbT, w10rbT, w11rbT, w12rbT, w13rbT, w14rbT, w15rbT, w16rbT, w17rbT, w18rbT, w19rbT, w20rbT, w21rbT, w22rbT, w23rbT, w24rbT, w25rbT, w26rbT, w27rbT, w28rbT, w29rbT, w30rbT, w31rbT, w32rbT, w33rbT, w34rbT, w35rbT, w36rbT, w37rbT]
noncomputable def farT : Fin 38 → RowTree := ![w0farT, w1farT, w2farT, w3farT, w4farT, w5farT, w6farT, w7farT, w8farT, w9farT, w10farT, w11farT, w12farT, w13farT, w14farT, w15farT, w16farT, w17farT, w18farT, w19farT, w20farT, w21farT, w22farT, w23farT, w24farT, w25farT, w26farT, w27farT, w28farT, w29farT, w30farT, w31farT, w32farT, w33farT, w34farT, w35farT, w36farT, w37farT]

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
    (hW : ∀ i < 17, ∀ j < 17, near 8 i j → |wheelForm Z S0 (ctrW 33 i) (ctrW 33 j) - (symm (bandUp 8 w33mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w33rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 17, ∑ j ∈ (range 17).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 33 i) (ctrW 33 j)| ≤
      (w33farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 17 → ℝ) :
    μw 33 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 17, ∑ j : Fin 17, wheelForm Z S0 (ctrW 33 i) (ctrW 33 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 33 i) (ctrW 33 j)) (fun _ _ => rfl) _
    (w33_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc34 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 35, ∀ j < 35, near 8 i j → |wheelForm Z S0 (ctrW 34 i) (ctrW 34 j) - (symm (bandUp 8 w34mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w34rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 35, ∑ j ∈ (range 35).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 34 i) (ctrW 34 j)| ≤
      (w34farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 35 → ℝ) :
    μw 34 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 35, ∑ j : Fin 35, wheelForm Z S0 (ctrW 34 i) (ctrW 34 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 34 i) (ctrW 34 j)) (fun _ _ => rfl) _
    (w34_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc35 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 22, ∀ j < 22, near 8 i j → |wheelForm Z S0 (ctrW 35 i) (ctrW 35 j) - (symm (bandUp 8 w35mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w35rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 22, ∑ j ∈ (range 22).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 35 i) (ctrW 35 j)| ≤
      (w35farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 22 → ℝ) :
    μw 35 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 22, ∑ j : Fin 22, wheelForm Z S0 (ctrW 35 i) (ctrW 35 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 35 i) (ctrW 35 j)) (fun _ _ => rfl) _
    (w35_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc36 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 18, ∀ j < 18, near 8 i j → |wheelForm Z S0 (ctrW 36 i) (ctrW 36 j) - (symm (bandUp 8 w36mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w36rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 36 i) (ctrW 36 j)| ≤
      (w36farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 18 → ℝ) :
    μw 36 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 18, ∑ j : Fin 18, wheelForm Z S0 (ctrW 36 i) (ctrW 36 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 36 i) (ctrW 36 j)) (fun _ _ => rfl) _
    (w36_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc37 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 37 i) (ctrW 37 j) - (symm (bandUp 8 w37mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w37rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 37 i) (ctrW 37 j)| ≤
      (w37farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 37 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 37 i) (ctrW 37 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 37 i) (ctrW 37 j)) (fun _ _ => rfl) _
    (w37_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem gap : ∀ w : Fin 38, (mucNum : ℝ) / 2 ^ 64 ≤ μw w - r w := by
  intro w; fin_cases w <;> norm_num [μw, r, rNums, mucNum, w0Mu, w1Mu, w2Mu, w3Mu, w4Mu, w5Mu, w6Mu, w7Mu, w8Mu, w9Mu, w10Mu, w11Mu, w12Mu, w13Mu, w14Mu, w15Mu, w16Mu, w17Mu, w18Mu, w19Mu, w20Mu, w21Mu, w22Mu, w23Mu, w24Mu, w25Mu, w26Mu, w27Mu, w28Mu, w29Mu, w30Mu, w31Mu, w32Mu, w33Mu, w34Mu, w35Mu, w36Mu, w37Mu]

theorem mbT_0 : mbT (⟨0, by decide⟩ : Fin 38) = w0mbT := rfl
theorem rbT_0 : rbT (⟨0, by decide⟩ : Fin 38) = w0rbT := rfl
theorem farT_0 : farT (⟨0, by decide⟩ : Fin 38) = w0farT := rfl
theorem mbT_1 : mbT (⟨1, by decide⟩ : Fin 38) = w1mbT := rfl
theorem rbT_1 : rbT (⟨1, by decide⟩ : Fin 38) = w1rbT := rfl
theorem farT_1 : farT (⟨1, by decide⟩ : Fin 38) = w1farT := rfl
theorem mbT_2 : mbT (⟨2, by decide⟩ : Fin 38) = w2mbT := rfl
theorem rbT_2 : rbT (⟨2, by decide⟩ : Fin 38) = w2rbT := rfl
theorem farT_2 : farT (⟨2, by decide⟩ : Fin 38) = w2farT := rfl
theorem mbT_3 : mbT (⟨3, by decide⟩ : Fin 38) = w3mbT := rfl
theorem rbT_3 : rbT (⟨3, by decide⟩ : Fin 38) = w3rbT := rfl
theorem farT_3 : farT (⟨3, by decide⟩ : Fin 38) = w3farT := rfl
theorem mbT_4 : mbT (⟨4, by decide⟩ : Fin 38) = w4mbT := rfl
theorem rbT_4 : rbT (⟨4, by decide⟩ : Fin 38) = w4rbT := rfl
theorem farT_4 : farT (⟨4, by decide⟩ : Fin 38) = w4farT := rfl
theorem mbT_5 : mbT (⟨5, by decide⟩ : Fin 38) = w5mbT := rfl
theorem rbT_5 : rbT (⟨5, by decide⟩ : Fin 38) = w5rbT := rfl
theorem farT_5 : farT (⟨5, by decide⟩ : Fin 38) = w5farT := rfl
theorem mbT_6 : mbT (⟨6, by decide⟩ : Fin 38) = w6mbT := rfl
theorem rbT_6 : rbT (⟨6, by decide⟩ : Fin 38) = w6rbT := rfl
theorem farT_6 : farT (⟨6, by decide⟩ : Fin 38) = w6farT := rfl
theorem mbT_7 : mbT (⟨7, by decide⟩ : Fin 38) = w7mbT := rfl
theorem rbT_7 : rbT (⟨7, by decide⟩ : Fin 38) = w7rbT := rfl
theorem farT_7 : farT (⟨7, by decide⟩ : Fin 38) = w7farT := rfl
theorem mbT_8 : mbT (⟨8, by decide⟩ : Fin 38) = w8mbT := rfl
theorem rbT_8 : rbT (⟨8, by decide⟩ : Fin 38) = w8rbT := rfl
theorem farT_8 : farT (⟨8, by decide⟩ : Fin 38) = w8farT := rfl
theorem mbT_9 : mbT (⟨9, by decide⟩ : Fin 38) = w9mbT := rfl
theorem rbT_9 : rbT (⟨9, by decide⟩ : Fin 38) = w9rbT := rfl
theorem farT_9 : farT (⟨9, by decide⟩ : Fin 38) = w9farT := rfl
theorem mbT_10 : mbT (⟨10, by decide⟩ : Fin 38) = w10mbT := rfl
theorem rbT_10 : rbT (⟨10, by decide⟩ : Fin 38) = w10rbT := rfl
theorem farT_10 : farT (⟨10, by decide⟩ : Fin 38) = w10farT := rfl
theorem mbT_11 : mbT (⟨11, by decide⟩ : Fin 38) = w11mbT := rfl
theorem rbT_11 : rbT (⟨11, by decide⟩ : Fin 38) = w11rbT := rfl
theorem farT_11 : farT (⟨11, by decide⟩ : Fin 38) = w11farT := rfl
theorem mbT_12 : mbT (⟨12, by decide⟩ : Fin 38) = w12mbT := rfl
theorem rbT_12 : rbT (⟨12, by decide⟩ : Fin 38) = w12rbT := rfl
theorem farT_12 : farT (⟨12, by decide⟩ : Fin 38) = w12farT := rfl
theorem mbT_13 : mbT (⟨13, by decide⟩ : Fin 38) = w13mbT := rfl
theorem rbT_13 : rbT (⟨13, by decide⟩ : Fin 38) = w13rbT := rfl
theorem farT_13 : farT (⟨13, by decide⟩ : Fin 38) = w13farT := rfl
theorem mbT_14 : mbT (⟨14, by decide⟩ : Fin 38) = w14mbT := rfl
theorem rbT_14 : rbT (⟨14, by decide⟩ : Fin 38) = w14rbT := rfl
theorem farT_14 : farT (⟨14, by decide⟩ : Fin 38) = w14farT := rfl
theorem mbT_15 : mbT (⟨15, by decide⟩ : Fin 38) = w15mbT := rfl
theorem rbT_15 : rbT (⟨15, by decide⟩ : Fin 38) = w15rbT := rfl
theorem farT_15 : farT (⟨15, by decide⟩ : Fin 38) = w15farT := rfl
theorem mbT_16 : mbT (⟨16, by decide⟩ : Fin 38) = w16mbT := rfl
theorem rbT_16 : rbT (⟨16, by decide⟩ : Fin 38) = w16rbT := rfl
theorem farT_16 : farT (⟨16, by decide⟩ : Fin 38) = w16farT := rfl
theorem mbT_17 : mbT (⟨17, by decide⟩ : Fin 38) = w17mbT := rfl
theorem rbT_17 : rbT (⟨17, by decide⟩ : Fin 38) = w17rbT := rfl
theorem farT_17 : farT (⟨17, by decide⟩ : Fin 38) = w17farT := rfl
theorem mbT_18 : mbT (⟨18, by decide⟩ : Fin 38) = w18mbT := rfl
theorem rbT_18 : rbT (⟨18, by decide⟩ : Fin 38) = w18rbT := rfl
theorem farT_18 : farT (⟨18, by decide⟩ : Fin 38) = w18farT := rfl
theorem mbT_19 : mbT (⟨19, by decide⟩ : Fin 38) = w19mbT := rfl
theorem rbT_19 : rbT (⟨19, by decide⟩ : Fin 38) = w19rbT := rfl
theorem farT_19 : farT (⟨19, by decide⟩ : Fin 38) = w19farT := rfl
theorem mbT_20 : mbT (⟨20, by decide⟩ : Fin 38) = w20mbT := rfl
theorem rbT_20 : rbT (⟨20, by decide⟩ : Fin 38) = w20rbT := rfl
theorem farT_20 : farT (⟨20, by decide⟩ : Fin 38) = w20farT := rfl
theorem mbT_21 : mbT (⟨21, by decide⟩ : Fin 38) = w21mbT := rfl
theorem rbT_21 : rbT (⟨21, by decide⟩ : Fin 38) = w21rbT := rfl
theorem farT_21 : farT (⟨21, by decide⟩ : Fin 38) = w21farT := rfl
theorem mbT_22 : mbT (⟨22, by decide⟩ : Fin 38) = w22mbT := rfl
theorem rbT_22 : rbT (⟨22, by decide⟩ : Fin 38) = w22rbT := rfl
theorem farT_22 : farT (⟨22, by decide⟩ : Fin 38) = w22farT := rfl
theorem mbT_23 : mbT (⟨23, by decide⟩ : Fin 38) = w23mbT := rfl
theorem rbT_23 : rbT (⟨23, by decide⟩ : Fin 38) = w23rbT := rfl
theorem farT_23 : farT (⟨23, by decide⟩ : Fin 38) = w23farT := rfl
theorem mbT_24 : mbT (⟨24, by decide⟩ : Fin 38) = w24mbT := rfl
theorem rbT_24 : rbT (⟨24, by decide⟩ : Fin 38) = w24rbT := rfl
theorem farT_24 : farT (⟨24, by decide⟩ : Fin 38) = w24farT := rfl
theorem mbT_25 : mbT (⟨25, by decide⟩ : Fin 38) = w25mbT := rfl
theorem rbT_25 : rbT (⟨25, by decide⟩ : Fin 38) = w25rbT := rfl
theorem farT_25 : farT (⟨25, by decide⟩ : Fin 38) = w25farT := rfl
theorem mbT_26 : mbT (⟨26, by decide⟩ : Fin 38) = w26mbT := rfl
theorem rbT_26 : rbT (⟨26, by decide⟩ : Fin 38) = w26rbT := rfl
theorem farT_26 : farT (⟨26, by decide⟩ : Fin 38) = w26farT := rfl
theorem mbT_27 : mbT (⟨27, by decide⟩ : Fin 38) = w27mbT := rfl
theorem rbT_27 : rbT (⟨27, by decide⟩ : Fin 38) = w27rbT := rfl
theorem farT_27 : farT (⟨27, by decide⟩ : Fin 38) = w27farT := rfl
theorem mbT_28 : mbT (⟨28, by decide⟩ : Fin 38) = w28mbT := rfl
theorem rbT_28 : rbT (⟨28, by decide⟩ : Fin 38) = w28rbT := rfl
theorem farT_28 : farT (⟨28, by decide⟩ : Fin 38) = w28farT := rfl
theorem mbT_29 : mbT (⟨29, by decide⟩ : Fin 38) = w29mbT := rfl
theorem rbT_29 : rbT (⟨29, by decide⟩ : Fin 38) = w29rbT := rfl
theorem farT_29 : farT (⟨29, by decide⟩ : Fin 38) = w29farT := rfl
theorem mbT_30 : mbT (⟨30, by decide⟩ : Fin 38) = w30mbT := rfl
theorem rbT_30 : rbT (⟨30, by decide⟩ : Fin 38) = w30rbT := rfl
theorem farT_30 : farT (⟨30, by decide⟩ : Fin 38) = w30farT := rfl
theorem mbT_31 : mbT (⟨31, by decide⟩ : Fin 38) = w31mbT := rfl
theorem rbT_31 : rbT (⟨31, by decide⟩ : Fin 38) = w31rbT := rfl
theorem farT_31 : farT (⟨31, by decide⟩ : Fin 38) = w31farT := rfl
theorem mbT_32 : mbT (⟨32, by decide⟩ : Fin 38) = w32mbT := rfl
theorem rbT_32 : rbT (⟨32, by decide⟩ : Fin 38) = w32rbT := rfl
theorem farT_32 : farT (⟨32, by decide⟩ : Fin 38) = w32farT := rfl
theorem mbT_33 : mbT (⟨33, by decide⟩ : Fin 38) = w33mbT := rfl
theorem rbT_33 : rbT (⟨33, by decide⟩ : Fin 38) = w33rbT := rfl
theorem farT_33 : farT (⟨33, by decide⟩ : Fin 38) = w33farT := rfl
theorem mbT_34 : mbT (⟨34, by decide⟩ : Fin 38) = w34mbT := rfl
theorem rbT_34 : rbT (⟨34, by decide⟩ : Fin 38) = w34rbT := rfl
theorem farT_34 : farT (⟨34, by decide⟩ : Fin 38) = w34farT := rfl
theorem mbT_35 : mbT (⟨35, by decide⟩ : Fin 38) = w35mbT := rfl
theorem rbT_35 : rbT (⟨35, by decide⟩ : Fin 38) = w35rbT := rfl
theorem farT_35 : farT (⟨35, by decide⟩ : Fin 38) = w35farT := rfl
theorem mbT_36 : mbT (⟨36, by decide⟩ : Fin 38) = w36mbT := rfl
theorem rbT_36 : rbT (⟨36, by decide⟩ : Fin 38) = w36rbT := rfl
theorem farT_36 : farT (⟨36, by decide⟩ : Fin 38) = w36farT := rfl
theorem mbT_37 : mbT (⟨37, by decide⟩ : Fin 38) = w37mbT := rfl
theorem rbT_37 : rbT (⟨37, by decide⟩ : Fin 38) = w37rbT := rfl
theorem farT_37 : farT (⟨37, by decide⟩ : Fin 38) = w37farT := rfl

attribute [local irreducible] Topimatic.GramCertificate.wheelForm Topimatic.GramCertificate.RowTree.get2
  Topimatic.GramCertificate.symm Topimatic.GramCertificate.bandUp Topimatic.GramCertificate.near ctrW S0

/-- **§ 7.4, S = 0.39453125, X = 10000000: `W ⪰ μ_c I` on the 414 wheels**, under the boxes of the windows
and the cross row sums. Each window is certified by T12; the gluing is `windows_by_margin` (T12_15). -/
theorem margin_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ w : Fin 38, ∀ i < nw w, ∀ j < nw w, near 8 i j →
      |wheelForm Z S0 (ctrW w i) (ctrW w j) - (symm (bandUp 8 (mbT w).get2) i j : ℝ) / 2 ^ 64| ≤
        |(symm (bandUp 8 (rbT w).get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ w : Fin 38, ∀ i < nw w, ∑ j ∈ (range (nw w)).filter (fun j => ¬ near 8 i j),
      |wheelForm Z S0 (ctrW w i) (ctrW w j)| ≤ ((farT w).get2 i 0 : ℝ) / 2 ^ 64)
    (hr : ∀ p : (Σ w, Fin (nw w)), ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1),
      |wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2)| ≤ r p.1)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    (mucNum : ℝ) / 2 ^ 64 * ∑ p, x p ^ 2 ≤
      ∑ p : (Σ w, Fin (nw w)), ∑ q : (Σ w, Fin (nw w)), wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2) * x p * x q := by
  refine gram_windows_by_margin nw (fun p q => wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2))
    (fun p q => wheelForm_symm Z _ _ _) μw r _ ?_ hr gap x
  intro w; fin_cases w
  · have hWw := hW (⟨0, by decide⟩ : Fin 38)
    have hFw := hF (⟨0, by decide⟩ : Fin 38)
    simp only [mbT_0, rbT_0] at hWw
    simp only [farT_0] at hFw
    exact loc0 Z hWw hFw
  · have hWw := hW (⟨1, by decide⟩ : Fin 38)
    have hFw := hF (⟨1, by decide⟩ : Fin 38)
    simp only [mbT_1, rbT_1] at hWw
    simp only [farT_1] at hFw
    exact loc1 Z hWw hFw
  · have hWw := hW (⟨2, by decide⟩ : Fin 38)
    have hFw := hF (⟨2, by decide⟩ : Fin 38)
    simp only [mbT_2, rbT_2] at hWw
    simp only [farT_2] at hFw
    exact loc2 Z hWw hFw
  · have hWw := hW (⟨3, by decide⟩ : Fin 38)
    have hFw := hF (⟨3, by decide⟩ : Fin 38)
    simp only [mbT_3, rbT_3] at hWw
    simp only [farT_3] at hFw
    exact loc3 Z hWw hFw
  · have hWw := hW (⟨4, by decide⟩ : Fin 38)
    have hFw := hF (⟨4, by decide⟩ : Fin 38)
    simp only [mbT_4, rbT_4] at hWw
    simp only [farT_4] at hFw
    exact loc4 Z hWw hFw
  · have hWw := hW (⟨5, by decide⟩ : Fin 38)
    have hFw := hF (⟨5, by decide⟩ : Fin 38)
    simp only [mbT_5, rbT_5] at hWw
    simp only [farT_5] at hFw
    exact loc5 Z hWw hFw
  · have hWw := hW (⟨6, by decide⟩ : Fin 38)
    have hFw := hF (⟨6, by decide⟩ : Fin 38)
    simp only [mbT_6, rbT_6] at hWw
    simp only [farT_6] at hFw
    exact loc6 Z hWw hFw
  · have hWw := hW (⟨7, by decide⟩ : Fin 38)
    have hFw := hF (⟨7, by decide⟩ : Fin 38)
    simp only [mbT_7, rbT_7] at hWw
    simp only [farT_7] at hFw
    exact loc7 Z hWw hFw
  · have hWw := hW (⟨8, by decide⟩ : Fin 38)
    have hFw := hF (⟨8, by decide⟩ : Fin 38)
    simp only [mbT_8, rbT_8] at hWw
    simp only [farT_8] at hFw
    exact loc8 Z hWw hFw
  · have hWw := hW (⟨9, by decide⟩ : Fin 38)
    have hFw := hF (⟨9, by decide⟩ : Fin 38)
    simp only [mbT_9, rbT_9] at hWw
    simp only [farT_9] at hFw
    exact loc9 Z hWw hFw
  · have hWw := hW (⟨10, by decide⟩ : Fin 38)
    have hFw := hF (⟨10, by decide⟩ : Fin 38)
    simp only [mbT_10, rbT_10] at hWw
    simp only [farT_10] at hFw
    exact loc10 Z hWw hFw
  · have hWw := hW (⟨11, by decide⟩ : Fin 38)
    have hFw := hF (⟨11, by decide⟩ : Fin 38)
    simp only [mbT_11, rbT_11] at hWw
    simp only [farT_11] at hFw
    exact loc11 Z hWw hFw
  · have hWw := hW (⟨12, by decide⟩ : Fin 38)
    have hFw := hF (⟨12, by decide⟩ : Fin 38)
    simp only [mbT_12, rbT_12] at hWw
    simp only [farT_12] at hFw
    exact loc12 Z hWw hFw
  · have hWw := hW (⟨13, by decide⟩ : Fin 38)
    have hFw := hF (⟨13, by decide⟩ : Fin 38)
    simp only [mbT_13, rbT_13] at hWw
    simp only [farT_13] at hFw
    exact loc13 Z hWw hFw
  · have hWw := hW (⟨14, by decide⟩ : Fin 38)
    have hFw := hF (⟨14, by decide⟩ : Fin 38)
    simp only [mbT_14, rbT_14] at hWw
    simp only [farT_14] at hFw
    exact loc14 Z hWw hFw
  · have hWw := hW (⟨15, by decide⟩ : Fin 38)
    have hFw := hF (⟨15, by decide⟩ : Fin 38)
    simp only [mbT_15, rbT_15] at hWw
    simp only [farT_15] at hFw
    exact loc15 Z hWw hFw
  · have hWw := hW (⟨16, by decide⟩ : Fin 38)
    have hFw := hF (⟨16, by decide⟩ : Fin 38)
    simp only [mbT_16, rbT_16] at hWw
    simp only [farT_16] at hFw
    exact loc16 Z hWw hFw
  · have hWw := hW (⟨17, by decide⟩ : Fin 38)
    have hFw := hF (⟨17, by decide⟩ : Fin 38)
    simp only [mbT_17, rbT_17] at hWw
    simp only [farT_17] at hFw
    exact loc17 Z hWw hFw
  · have hWw := hW (⟨18, by decide⟩ : Fin 38)
    have hFw := hF (⟨18, by decide⟩ : Fin 38)
    simp only [mbT_18, rbT_18] at hWw
    simp only [farT_18] at hFw
    exact loc18 Z hWw hFw
  · have hWw := hW (⟨19, by decide⟩ : Fin 38)
    have hFw := hF (⟨19, by decide⟩ : Fin 38)
    simp only [mbT_19, rbT_19] at hWw
    simp only [farT_19] at hFw
    exact loc19 Z hWw hFw
  · have hWw := hW (⟨20, by decide⟩ : Fin 38)
    have hFw := hF (⟨20, by decide⟩ : Fin 38)
    simp only [mbT_20, rbT_20] at hWw
    simp only [farT_20] at hFw
    exact loc20 Z hWw hFw
  · have hWw := hW (⟨21, by decide⟩ : Fin 38)
    have hFw := hF (⟨21, by decide⟩ : Fin 38)
    simp only [mbT_21, rbT_21] at hWw
    simp only [farT_21] at hFw
    exact loc21 Z hWw hFw
  · have hWw := hW (⟨22, by decide⟩ : Fin 38)
    have hFw := hF (⟨22, by decide⟩ : Fin 38)
    simp only [mbT_22, rbT_22] at hWw
    simp only [farT_22] at hFw
    exact loc22 Z hWw hFw
  · have hWw := hW (⟨23, by decide⟩ : Fin 38)
    have hFw := hF (⟨23, by decide⟩ : Fin 38)
    simp only [mbT_23, rbT_23] at hWw
    simp only [farT_23] at hFw
    exact loc23 Z hWw hFw
  · have hWw := hW (⟨24, by decide⟩ : Fin 38)
    have hFw := hF (⟨24, by decide⟩ : Fin 38)
    simp only [mbT_24, rbT_24] at hWw
    simp only [farT_24] at hFw
    exact loc24 Z hWw hFw
  · have hWw := hW (⟨25, by decide⟩ : Fin 38)
    have hFw := hF (⟨25, by decide⟩ : Fin 38)
    simp only [mbT_25, rbT_25] at hWw
    simp only [farT_25] at hFw
    exact loc25 Z hWw hFw
  · have hWw := hW (⟨26, by decide⟩ : Fin 38)
    have hFw := hF (⟨26, by decide⟩ : Fin 38)
    simp only [mbT_26, rbT_26] at hWw
    simp only [farT_26] at hFw
    exact loc26 Z hWw hFw
  · have hWw := hW (⟨27, by decide⟩ : Fin 38)
    have hFw := hF (⟨27, by decide⟩ : Fin 38)
    simp only [mbT_27, rbT_27] at hWw
    simp only [farT_27] at hFw
    exact loc27 Z hWw hFw
  · have hWw := hW (⟨28, by decide⟩ : Fin 38)
    have hFw := hF (⟨28, by decide⟩ : Fin 38)
    simp only [mbT_28, rbT_28] at hWw
    simp only [farT_28] at hFw
    exact loc28 Z hWw hFw
  · have hWw := hW (⟨29, by decide⟩ : Fin 38)
    have hFw := hF (⟨29, by decide⟩ : Fin 38)
    simp only [mbT_29, rbT_29] at hWw
    simp only [farT_29] at hFw
    exact loc29 Z hWw hFw
  · have hWw := hW (⟨30, by decide⟩ : Fin 38)
    have hFw := hF (⟨30, by decide⟩ : Fin 38)
    simp only [mbT_30, rbT_30] at hWw
    simp only [farT_30] at hFw
    exact loc30 Z hWw hFw
  · have hWw := hW (⟨31, by decide⟩ : Fin 38)
    have hFw := hF (⟨31, by decide⟩ : Fin 38)
    simp only [mbT_31, rbT_31] at hWw
    simp only [farT_31] at hFw
    exact loc31 Z hWw hFw
  · have hWw := hW (⟨32, by decide⟩ : Fin 38)
    have hFw := hF (⟨32, by decide⟩ : Fin 38)
    simp only [mbT_32, rbT_32] at hWw
    simp only [farT_32] at hFw
    exact loc32 Z hWw hFw
  · have hWw := hW (⟨33, by decide⟩ : Fin 38)
    have hFw := hF (⟨33, by decide⟩ : Fin 38)
    simp only [mbT_33, rbT_33] at hWw
    simp only [farT_33] at hFw
    exact loc33 Z hWw hFw
  · have hWw := hW (⟨34, by decide⟩ : Fin 38)
    have hFw := hF (⟨34, by decide⟩ : Fin 38)
    simp only [mbT_34, rbT_34] at hWw
    simp only [farT_34] at hFw
    exact loc34 Z hWw hFw
  · have hWw := hW (⟨35, by decide⟩ : Fin 38)
    have hFw := hF (⟨35, by decide⟩ : Fin 38)
    simp only [mbT_35, rbT_35] at hWw
    simp only [farT_35] at hFw
    exact loc35 Z hWw hFw
  · have hWw := hW (⟨36, by decide⟩ : Fin 38)
    have hFw := hF (⟨36, by decide⟩ : Fin 38)
    simp only [mbT_36, rbT_36] at hWw
    simp only [farT_36] at hFw
    exact loc36 Z hWw hFw
  · have hWw := hW (⟨37, by decide⟩ : Fin 38)
    have hFw := hF (⟨37, by decide⟩ : Fin 38)
    simp only [mbT_37, rbT_37] at hWw
    simp only [farT_37] at hFw
    exact loc37 Z hWw hFw

end Topimatic.WindowsByMargin_n1_0_39453125_10000000
