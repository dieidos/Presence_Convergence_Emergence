/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.375, X = 100000000, 28 windows, 438 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_375_100000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [13288471988741615820, 0, 0, 0, 0, 0, 0, 0]
def w0mb_1 : List ℤ := [5615810386045377512, 0, 0, 0, 0, 0, 0, 0]
def w0mb_2 : List ℤ := [11206914297682331998, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .node (.node (.leaf w0mb_0) (.leaf w0mb_2)) (.leaf w0mb_1)
def w0rb_0 : List ℤ := [1022862345405202433, 2, 2, 0, 0, 0, 0, 0]
def w0rb_1 : List ℤ := [1022862347552686081, 780, 0, 0, 0, 0, 0, 0]
def w0rb_2 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .node (.node (.leaf w0rb_0) (.leaf w0rb_2)) (.leaf w0rb_1)
def w0cc_0 : List ℤ := [82494080196600]
def w0cc_1 : List ℤ := [14045127844756, 0]
def w0cc_2 : List ℤ := [48333395056708, 0, 0]
def w0ccT : RowTree := .node (.node (.leaf w0cc_0) (.leaf w0cc_2)) (.leaf w0cc_1)
def w0far_0 : List ℤ := [0]
def w0far_1 : List ℤ := [0]
def w0far_2 : List ℤ := [0]
def w0farT : RowTree := .node (.node (.leaf w0far_0) (.leaf w0far_2)) (.leaf w0far_1)
def w0Sigma : ℤ := 365027715033363295008092
def w0Mu : ℤ := 297993408224149898379786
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

def w1mb_0 : List ℤ := [1703318865525452977, 776437, 0, 0, 0, 0, 0, 0]
def w1mb_1 : List ℤ := [15199557440187975538, (-8449637), 0, 0, 0, 0, 0, 0]
def w1mb_2 : List ℤ := [24703806111845081009, 98560261, 0, 0, 0, 0, 0, 0]
def w1mb_3 : List ℤ := [1813125913561606037, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .node (.node (.leaf w1mb_0) (.leaf w1mb_2)) (.node (.leaf w1mb_1) (.leaf w1mb_3))
def w1rb_0 : List ℤ := [1022862345405202433, 59788983, 2, 2, 0, 0, 0, 0]
def w1rb_1 : List ℤ := [1022862345405202433, 675807399, 2, 0, 0, 0, 0, 0]
def w1rb_2 : List ℤ := [1022862347552686081, 4145881961, 0, 0, 0, 0, 0, 0]
def w1rb_3 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .node (.node (.leaf w1rb_0) (.leaf w1rb_2)) (.node (.leaf w1rb_1) (.leaf w1rb_3))
def w1cc_0 : List ℤ := [5406050776685]
def w1cc_1 : List ℤ := [240821777834329, 617]
def w1cc_2 : List ℤ := [314349432750136, (-150), 0]
def w1cc_3 : List ℤ := [22379522953719, 1347, 0, 0]
def w1ccT : RowTree := .node (.node (.leaf w1cc_0) (.leaf w1cc_2)) (.node (.leaf w1cc_1) (.leaf w1cc_3))
def w1far_0 : List ℤ := [0]
def w1far_1 : List ℤ := [0]
def w1far_2 : List ℤ := [0]
def w1far_3 : List ℤ := [0]
def w1farT : RowTree := .node (.node (.leaf w1far_0) (.leaf w1far_2)) (.node (.leaf w1far_1) (.leaf w1far_3))
def w1Sigma : ℤ := 1696514307234232522
def w1Mu : ℤ := 673651954859758385
def w1C (k i : ℕ) : ℤ := w1ccT.get2 i (i - k)
theorem w1_check : gramBandCheck 4 64 48 8 8 w1mbT.get2 w1rbT.get2 (fun i => w1farT.get2 i 0) w1Sigma w1C w1Mu = true := by
  decide +kernel
theorem w1_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w1mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w1rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w1farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w1Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  (gramBand_blocks (by decide) (by decide) w1_check W hWs hnear hfar).2 x

def w2mb_0 : List ℤ := [8816379833456051128, 910093675, 0, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [24977650253882505946, (-2846352397), 0, 0, 0, 0, 0, 0]
def w2mb_2 : List ℤ := [16526907929164504674, 9851551164, 0, 0, 0, 0, 0, 0]
def w2mb_3 : List ℤ := [11930823817836936455, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.node (.leaf w2mb_0) (.leaf w2mb_2)) (.node (.leaf w2mb_1) (.leaf w2mb_3))
def w2rb_0 : List ℤ := [1022862347552686081, 139052516609, 2, 2, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [1022862347552686081, 309924768257, 2, 0, 0, 0, 0, 0]
def w2rb_2 : List ℤ := [1022862345405202433, 616658851841, 0, 0, 0, 0, 0, 0]
def w2rb_3 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.node (.leaf w2rb_0) (.leaf w2rb_2)) (.node (.leaf w2rb_1) (.leaf w2rb_3))
def w2cc_0 : List ℤ := [18295601144956]
def w2cc_1 : List ℤ := [264096299875031, 213648]
def w2cc_2 : List ℤ := [182896669335489, (-46289), 0]
def w2cc_3 : List ℤ := [117094671219879, 231344, 0, 0]
def w2ccT : RowTree := .node (.node (.leaf w2cc_0) (.leaf w2cc_2)) (.node (.leaf w2cc_1) (.leaf w2cc_3))
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2far_2 : List ℤ := [0]
def w2far_3 : List ℤ := [0]
def w2farT : RowTree := .node (.node (.leaf w2far_0) (.leaf w2far_2)) (.node (.leaf w2far_1) (.leaf w2far_3))
def w2Sigma : ℤ := 8738445445371162813
def w2Mu : ℤ := 7715582173382244620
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

def w3mb_0 : List ℤ := [1650144743571952444, 4227617226456, 0, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [36315879717568194926, 57130032478, 0, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [26778755725114234467, 119743477657, 0, 0, 0, 0, 0, 0]
def w3mb_3 : List ℤ := [20927017782972658855, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.leaf w3mb_0) (.leaf w3mb_2)) (.node (.leaf w3mb_1) (.leaf w3mb_3))
def w3rb_0 : List ℤ := [1022862345405202433, 3031411523585, 2, 2, 0, 0, 0, 0]
def w3rb_1 : List ℤ := [1022862347552686081, 4607543066625, 5, 0, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [1022862347552686081, 6721386274817, 0, 0, 0, 0, 0, 0]
def w3rb_3 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.leaf w3rb_0) (.leaf w3rb_2)) (.node (.leaf w3rb_1) (.leaf w3rb_3))
def w3cc_0 : List ℤ := [5190524184348]
def w3cc_1 : List ℤ := [82502606804688, 874549327]
def w3cc_2 : List ℤ := [65165783607548, 185882, 0]
def w3cc_3 : List ℤ := [51727813090469, 493256, 0, 0]
def w3ccT : RowTree := .node (.node (.leaf w3cc_0) (.leaf w3cc_2)) (.node (.leaf w3cc_1) (.leaf w3cc_3))
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3far_3 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.leaf w3far_0) (.leaf w3far_2)) (.node (.leaf w3far_1) (.leaf w3far_3))
def w3Sigma : ℤ := 107732790618889457553244
def w3Mu : ℤ := 40698434283766697626368
def w3C (k i : ℕ) : ℤ := w3ccT.get2 i (i - k)
def w3Wt : List ℕ := [256, 64, 64, 64]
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

def w4mb_0 : List ℤ := [21415284627771525228, 24969624846948, 0, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [3641736702774281623, 103408280127, 0, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [4417252511413718719, 43482433188578, 35, 0, 0, 0, 0, 0]
def w4mb_3 : List ℤ := [36062454831712161149, (-114005774214), 0, 0, 0, 0, 0, 0]
def w4mb_4 : List ℤ := [25214302151073661605, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.node (.leaf w4mb_0) (.leaf w4mb_4)) (.leaf w4mb_2)) (.node (.leaf w4mb_1) (.leaf w4mb_3))
def w4rb_0 : List ℤ := [1022862347552686081, 17249175044097, 496, 2, 2, 0, 0, 0]
def w4rb_1 : List ℤ := [1022862345405202433, 22469489459201, 1373, 2, 0, 0, 0, 0]
def w4rb_2 : List ℤ := [1022862345405202433, 28696258510849, 2, 0, 0, 0, 0, 0]
def w4rb_3 : List ℤ := [1022862347552686081, 36013840990209, 0, 0, 0, 0, 0, 0]
def w4rb_4 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.node (.leaf w4rb_0) (.leaf w4rb_4)) (.leaf w4rb_2)) (.node (.leaf w4rb_1) (.leaf w4rb_3))
def w4cc_0 : List ℤ := [276494813079140]
def w4cc_1 : List ℤ := [10605568879954, 387868839]
def w4cc_2 : List ℤ := [58679161226149, 41877544, 0]
def w4cc_3 : List ℤ := [373307239162719, 3182656749, 0, 0]
def w4cc_4 : List ℤ := [304575043438486, (-1311656), 0, 0, 0]
def w4ccT : RowTree := .node (.node (.node (.leaf w4cc_0) (.leaf w4cc_4)) (.leaf w4cc_2)) (.node (.leaf w4cc_1) (.leaf w4cc_3))
def w4far_0 : List ℤ := [0]
def w4far_1 : List ℤ := [0]
def w4far_2 : List ℤ := [0]
def w4far_3 : List ℤ := [0]
def w4far_4 : List ℤ := [0]
def w4farT : RowTree := .node (.node (.node (.leaf w4far_0) (.leaf w4far_4)) (.leaf w4far_2)) (.node (.leaf w4far_1) (.leaf w4far_3))
def w4Sigma : ℤ := 3615573349934975171
def w4Mu : ℤ := 2592646292282636293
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

def w5mb_0 : List ℤ := [3718927816394236477, 186197275249685, 266, 0, 0, 0, 0, 0]
def w5mb_1 : List ℤ := [12056734267296816434, 666132956365842, 61, 0, 0, 0, 0, 0]
def w5mb_2 : List ℤ := [1196845255804732161, 311168779283, 3224, 0, 0, 0, 0, 0]
def w5mb_3 : List ℤ := [36755883610440095423, (-134576821237), 4415, 0, 0, 0, 0, 0]
def w5mb_4 : List ℤ := [28336404548493877312, 9677677862587, 4225, 0, 0, 0, 0, 0]
def w5mb_5 : List ℤ := [15605405152210203409, 83543678599539, 15014, 0, 0, 0, 0, 0]
def w5mb_6 : List ℤ := [30317622853802536960, 1417246053373535, 0, 0, 0, 0, 0, 0]
def w5mb_7 : List ℤ := [1621215015435842838, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .node (.node (.node (.leaf w5mb_0) (.leaf w5mb_4)) (.node (.leaf w5mb_2) (.leaf w5mb_6))) (.node (.node (.leaf w5mb_1) (.leaf w5mb_5)) (.node (.leaf w5mb_3) (.leaf w5mb_7)))
def w5rb_0 : List ℤ := [1022862345405202433, 65276857548801, 26, 2, 2, 2, 2, 2]
def w5rb_1 : List ℤ := [1022862347552686081, 77694946115585, 49, 2, 2, 2, 2, 0]
def w5rb_2 : List ℤ := [1022862345405202433, 91543936434177, 91, 2, 2, 2, 0, 0]
def w5rb_3 : List ℤ := [1022862347552686081, 106874612875265, 165, 2, 2, 0, 0, 0]
def w5rb_4 : List ℤ := [1022862345405202433, 123732178108417, 291, 2, 0, 0, 0, 0]
def w5rb_5 : List ℤ := [1022862347552686081, 142156448137217, 498, 0, 0, 0, 0, 0]
def w5rb_6 : List ℤ := [1022862345405202433, 162182080233473, 0, 0, 0, 0, 0, 0]
def w5rb_7 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .node (.node (.node (.leaf w5rb_0) (.leaf w5rb_4)) (.node (.leaf w5rb_2) (.leaf w5rb_6))) (.node (.node (.leaf w5rb_1) (.leaf w5rb_5)) (.node (.leaf w5rb_3) (.leaf w5rb_7)))
def w5cc_0 : List ℤ := [57816787113494]
def w5cc_1 : List ℤ := [126361466391740, 4876255730]
def w5cc_2 : List ℤ := [2732799216130, 13443419387, 0]
def w5cc_3 : List ℤ := [231009056901683, 290370021, 0, 0]
def w5cc_4 : List ℤ := [201536420842033, (-882080), 3, 0, 0]
def w5cc_5 : List ℤ := [146083237950284, 72708423, 0, 0, 0, 0]
def w5cc_6 : List ℤ := [208846035603024, 865925072, 0, 0, 0, 0, 0]
def w5cc_7 : List ℤ := [12899431143769, 10275101652, 0, 0, 0, 0, 0, 0]
def w5ccT : RowTree := .node (.node (.node (.leaf w5cc_0) (.leaf w5cc_4)) (.node (.leaf w5cc_2) (.leaf w5cc_6))) (.node (.node (.leaf w5cc_1) (.leaf w5cc_5)) (.node (.leaf w5cc_3) (.leaf w5cc_7)))
def w5far_0 : List ℤ := [0]
def w5far_1 : List ℤ := [0]
def w5far_2 : List ℤ := [0]
def w5far_3 : List ℤ := [0]
def w5far_4 : List ℤ := [0]
def w5far_5 : List ℤ := [0]
def w5far_6 : List ℤ := [0]
def w5far_7 : List ℤ := [0]
def w5farT : RowTree := .node (.node (.node (.leaf w5far_0) (.leaf w5far_4)) (.node (.leaf w5far_2) (.leaf w5far_6))) (.node (.node (.leaf w5far_1) (.leaf w5far_5)) (.node (.leaf w5far_3) (.leaf w5far_7)))
def w5Sigma : ℤ := 78322492367139786972119
def w5Mu : ℤ := 11281600275261272693208
def w5C (k i : ℕ) : ℤ := w5ccT.get2 i (i - k)
def w5Wt : List ℕ := [152, 152, 256, 152, 152, 152, 152, 152]
def w5wt (i : ℕ) : ℕ := w5Wt.getD i 1
theorem w5_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w5wt w5mbT.get2)
    (scaleBand w5wt w5rbT.get2) (scaleFar w5wt 256 (fun i => w5farT.get2 i 0)) w5Sigma w5C w5Mu = true := by decide +kernel
theorem w5_wt : ∀ i < 8, 0 < w5wt i ∧ w5wt i ≤ 256 := by decide +kernel
theorem w5_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w5farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w5wt 256 (fun i hi => (w5_wt i hi).1) (fun i hi => (w5_wt i hi).2) (by decide)
    (by decide) (by decide) w5_check W hWs hnear hfar x

def w6mb_0 : List ℤ := [15724095326733826908, 4723271282764, 117970, 0, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [35508056458474504065, 164837909644024, 90628, 0, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [17396048973806889782, 1681700961022, 260574, 0, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [34641032465145772034, 13018732190000, 48812, 0, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [4570421366436297537, 1875700294069848, 0, 0, 0, 0, 0, 0]
def w6mb_5 : List ℤ := [36892251906003617394, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.leaf w6mb_0) (.leaf w6mb_4)) (.leaf w6mb_2)) (.node (.node (.leaf w6mb_1) (.leaf w6mb_5)) (.leaf w6mb_3))
def w6rb_0 : List ℤ := [1022862347552686081, 232141771505665, 3376, 2, 2, 2, 0, 0]
def w6rb_1 : List ℤ := [1022862345405202433, 258825392226305, 5167, 2, 2, 0, 0, 0]
def w6rb_2 : List ℤ := [1022862345405202433, 287215531851777, 7766, 2, 0, 0, 0, 0]
def w6rb_3 : List ℤ := [1022862345405202433, 317321512484865, 11475, 0, 0, 0, 0, 0]
def w6rb_4 : List ℤ := [1022862345405202433, 349149382836225, 0, 0, 0, 0, 0, 0]
def w6rb_5 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.leaf w6rb_0) (.leaf w6rb_4)) (.leaf w6rb_2)) (.node (.node (.leaf w6rb_1) (.leaf w6rb_5)) (.leaf w6rb_3))
def w6cc_0 : List ℤ := [26499313022199]
def w6cc_1 : List ℤ := [148137781112076, 191385109]
def w6cc_2 : List ℤ := [49971222753999, 1194788773, 5]
def w6cc_3 : List ℤ := [144959924126241, 36135050, 1, 0]
def w6cc_4 : List ℤ := [12343130779275, 192863750, 11, 0, 0]
def w6cc_5 : List ℤ := [153071034548918, 326338250975, 0, 0, 0, 0]
def w6ccT : RowTree := .node (.node (.node (.leaf w6cc_0) (.leaf w6cc_4)) (.leaf w6cc_2)) (.node (.node (.leaf w6cc_1) (.leaf w6cc_5)) (.leaf w6cc_3))
def w6far_0 : List ℤ := [0]
def w6far_1 : List ℤ := [0]
def w6far_2 : List ℤ := [0]
def w6far_3 : List ℤ := [0]
def w6far_4 : List ℤ := [0]
def w6far_5 : List ℤ := [0]
def w6farT : RowTree := .node (.node (.node (.leaf w6far_0) (.leaf w6far_4)) (.leaf w6far_2)) (.node (.node (.leaf w6far_1) (.leaf w6far_5)) (.leaf w6far_3))
def w6Sigma : ℤ := 297202414250366966481551
def w6Mu : ℤ := 230146268663591187383656
def w6C (k i : ℕ) : ℤ := w6ccT.get2 i (i - k)
def w6Wt : List ℕ := [128, 128, 128, 128, 256, 128]
def w6wt (i : ℕ) : ℕ := w6Wt.getD i 1
theorem w6_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w6wt w6mbT.get2)
    (scaleBand w6wt w6rbT.get2) (scaleFar w6wt 256 (fun i => w6farT.get2 i 0)) w6Sigma w6C w6Mu = true := by decide +kernel
theorem w6_wt : ∀ i < 6, 0 < w6wt i ∧ w6wt i ≤ 256 := by decide +kernel
theorem w6_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w6farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w6wt 256 (fun i hi => (w6_wt i hi).1) (fun i hi => (w6_wt i hi).2) (by decide)
    (by decide) (by decide) w6_check W hWs hnear hfar x

def w7mb_0 : List ℤ := [15750989090778290816, 753850320627176, 1702038, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [26352227768277809409, 1931983654922, 2800803, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [32673875042014826662, 8181681501667624, 200045, 0, 0, 0, 0, 0]
def w7mb_3 : List ℤ := [1635156717070737182, (-99107475519), 256696, 0, 0, 0, 0, 0]
def w7mb_4 : List ℤ := [1726214816010131301, 9573202775854037, 4872672, 0, 0, 0, 0, 0]
def w7mb_5 : List ℤ := [24093476214680804320, 2048862971712951, 3459594, 0, 0, 0, 0, 0]
def w7mb_6 : List ℤ := [12526569607924300354, 2276069238504808, 3902784, 0, 0, 0, 0, 0]
def w7mb_7 : List ℤ := [10877650072952446669, 2810007499850, 3333662, 0, 0, 0, 0, 0]
def w7mb_8 : List ℤ := [7631026480352638215, 4439164887934430, 19795936, 0, 0, 0, 0, 0]
def w7mb_9 : List ℤ := [34236338582784363932, 4980648124761, 3230787, 0, 0, 0, 0, 0]
def w7mb_10 : List ℤ := [4577991070555861632, 18206348635927939, 3612264, 0, 0, 0, 0, 0]
def w7mb_11 : List ℤ := [3810925881510768413, 4342515347867926, 11249504, 0, 0, 0, 0, 0]
def w7mb_12 : List ℤ := [9565790258756074102, 3479394128443, 1716529, 0, 0, 0, 0, 0]
def w7mb_13 : List ℤ := [1249824257005768665, 23042195561627675, 45503200, 0, 0, 0, 0, 0]
def w7mb_14 : List ℤ := [26131280705563671001, 8191043622762494, 16499166, 0, 0, 0, 0, 0]
def w7mb_15 : List ℤ := [7437864035605359515, 156531600955333, 94023784, 0, 0, 0, 0, 0]
def w7mb_16 : List ℤ := [35437118248028581829, 532665159098782, 98144813, 0, 0, 0, 0, 0]
def w7mb_17 : List ℤ := [30311216571665210794, 1654208440196, 41355362, 0, 0, 0, 0, 0]
def w7mb_18 : List ℤ := [10870710067581814285, 6430605555309839, 147938797, 0, 0, 0, 0, 0]
def w7mb_19 : List ℤ := [31897286290656806643, 516221169360734, 0, 0, 0, 0, 0, 0]
def w7mb_20 : List ℤ := [32074944222742438661, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.node (.node (.node (.leaf w7mb_0) (.leaf w7mb_16)) (.leaf w7mb_8)) (.node (.node (.leaf w7mb_4) (.leaf w7mb_20)) (.leaf w7mb_12))) (.node (.node (.node (.leaf w7mb_2) (.leaf w7mb_18)) (.leaf w7mb_10)) (.node (.leaf w7mb_6) (.leaf w7mb_14)))) (.node (.node (.node (.node (.leaf w7mb_1) (.leaf w7mb_17)) (.leaf w7mb_9)) (.node (.leaf w7mb_5) (.leaf w7mb_13))) (.node (.node (.node (.leaf w7mb_3) (.leaf w7mb_19)) (.leaf w7mb_11)) (.node (.leaf w7mb_7) (.leaf w7mb_15))))
def w7rb_0 : List ℤ := [1022862347552686081, 493699884122113, 64993, 2, 2, 2, 2, 2]
def w7rb_1 : List ℤ := [1022862345405202433, 534130299240449, 88547, 2, 2, 2, 2, 2]
def w7rb_2 : List ℤ := [1022862347552686081, 576263432437761, 119339, 2, 2, 2, 2, 2]
def w7rb_3 : List ℤ := [1022862345405202433, 620088810012673, 159204, 2, 2, 2, 2, 2]
def w7rb_4 : List ℤ := [1022862345405202433, 665594378584065, 210346, 2, 2, 2, 2, 2]
def w7rb_5 : List ℤ := [1022862347552686081, 712766655561729, 275394, 2, 2, 2, 2, 2]
def w7rb_6 : List ℤ := [1022862347552686081, 761590869655553, 357456, 2, 2, 2, 2, 2]
def w7rb_7 : List ℤ := [1022862347552686081, 812051103481857, 460187, 2, 2, 2, 2, 2]
def w7rb_8 : List ℤ := [1022862345405202433, 864130421489665, 587855, 2, 2, 2, 2, 2]
def w7rb_9 : List ℤ := [1022862347552686081, 917810976915457, 745420, 2, 2, 2, 2, 2]
def w7rb_10 : List ℤ := [1022862345405202433, 973074132369409, 938603, 2, 2, 2, 2, 2]
def w7rb_11 : List ℤ := [1022862345405202433, 1029900546867201, 1173981, 2, 2, 2, 2, 2]
def w7rb_12 : List ℤ := [1022862347552686081, 1088270276493313, 1459067, 2, 2, 2, 2, 2]
def w7rb_13 : List ℤ := [1022862345405202433, 1148162859335681, 1802404, 2, 2, 2, 2, 2]
def w7rb_14 : List ℤ := [1022862347552686081, 1209557372108801, 2213669, 2, 2, 2, 2, 0]
def w7rb_15 : List ℤ := [1022862345405202433, 1272432541302785, 2703766, 2, 2, 2, 0, 0]
def w7rb_16 : List ℤ := [1022862345405202433, 1336766768349185, 3284938, 2, 2, 0, 0, 0]
def w7rb_17 : List ℤ := [1022862347552686081, 1402538215604225, 3970875, 2, 0, 0, 0, 0]
def w7rb_18 : List ℤ := [1022862347552686081, 1469724852486145, 4776831, 0, 0, 0, 0, 0]
def w7rb_19 : List ℤ := [1022862347552686081, 1538304499515393, 0, 0, 0, 0, 0, 0]
def w7rb_20 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.node (.node (.node (.leaf w7rb_0) (.leaf w7rb_16)) (.leaf w7rb_8)) (.node (.node (.leaf w7rb_4) (.leaf w7rb_20)) (.leaf w7rb_12))) (.node (.node (.node (.leaf w7rb_2) (.leaf w7rb_18)) (.leaf w7rb_10)) (.node (.leaf w7rb_6) (.leaf w7rb_14)))) (.node (.node (.node (.node (.leaf w7rb_1) (.leaf w7rb_17)) (.leaf w7rb_9)) (.node (.leaf w7rb_5) (.leaf w7rb_13))) (.node (.node (.node (.leaf w7rb_3) (.leaf w7rb_19)) (.leaf w7rb_11)) (.node (.leaf w7rb_7) (.leaf w7rb_15))))
def w7cc_0 : List ℤ := [175106720981201]
def w7cc_1 : List ℤ := [231132732926219, 9243136969]
def w7cc_2 : List ℤ := [258833724860609, 17946472, 21]
def w7cc_3 : List ℤ := [18809757713659, 67867021134, 26, 0]
def w7cc_4 : List ℤ := [23433390723896, (-11312543), 2, 0, 0]
def w7cc_5 : List ℤ := [220388798609825, 877120385026, 29, 0, 0, 0]
def w7cc_6 : List ℤ := [154069299126013, 19959997224, 446, 0, 0, 0, 0]
def w7cc_7 : List ℤ := [142115670727336, 31718047319, 34, 0, 0, 0, 0, 0]
def w7cc_8 : List ℤ := [115004621823213, 42452433, 54, 0, 0, 0, 0, 0]
def w7cc_9 : List ℤ := [265232155947446, 82874908684, 50, 0, 0, 0, 0, 0]
def w7cc_10 : List ℤ := [81674102588000, 40317794, 370, 0, 0, 0, 0, 0]
def w7cc_11 : List ℤ := [70875110269655, 478603162422, 26, 0, 0, 0, 0, 0]
def w7cc_12 : List ℤ := [131826077042074, 131548134848, 95, 0, 0, 0, 0, 0]
def w7cc_13 : List ℤ := [3125954939652, 80149491, 482, 0, 0, 0, 0, 0]
def w7cc_14 : List ℤ := [229004447145179, 22384098879286, 28, 0, 0, 0, 0, 0]
def w7cc_15 : List ℤ := [113179514377471, 76794899890, 44204, 0, 0, 0, 0, 0]
def w7cc_16 : List ℤ := [270045238997327, 2969417620, 155, 0, 0, 0, 0, 0]
def w7cc_17 : List ℤ := [248834710676928, 4235013963, 1784, 0, 0, 0, 0, 0]
def w7cc_18 : List ℤ := [142053427752268, 14273036, 780, 0, 0, 0, 0, 0]
def w7cc_19 : List ℤ := [255584541834190, 97193502769, 357, 0, 0, 0, 0, 0]
def w7cc_20 : List ℤ := [256335832437393, 4336489579, 2236, 0, 0, 0, 0, 0]
def w7ccT : RowTree := .node (.node (.node (.node (.node (.leaf w7cc_0) (.leaf w7cc_16)) (.leaf w7cc_8)) (.node (.node (.leaf w7cc_4) (.leaf w7cc_20)) (.leaf w7cc_12))) (.node (.node (.node (.leaf w7cc_2) (.leaf w7cc_18)) (.leaf w7cc_10)) (.node (.leaf w7cc_6) (.leaf w7cc_14)))) (.node (.node (.node (.node (.leaf w7cc_1) (.leaf w7cc_17)) (.leaf w7cc_9)) (.node (.leaf w7cc_5) (.leaf w7cc_13))) (.node (.node (.node (.leaf w7cc_3) (.leaf w7cc_19)) (.leaf w7cc_11)) (.node (.leaf w7cc_7) (.leaf w7cc_15))))
def w7far_0 : List ℤ := [26]
def w7far_1 : List ℤ := [24]
def w7far_2 : List ℤ := [22]
def w7far_3 : List ℤ := [20]
def w7far_4 : List ℤ := [18]
def w7far_5 : List ℤ := [16]
def w7far_6 : List ℤ := [14]
def w7far_7 : List ℤ := [12]
def w7far_8 : List ℤ := [12]
def w7far_9 : List ℤ := [12]
def w7far_10 : List ℤ := [12]
def w7far_11 : List ℤ := [12]
def w7far_12 : List ℤ := [12]
def w7far_13 : List ℤ := [12]
def w7far_14 : List ℤ := [14]
def w7far_15 : List ℤ := [16]
def w7far_16 : List ℤ := [18]
def w7far_17 : List ℤ := [20]
def w7far_18 : List ℤ := [22]
def w7far_19 : List ℤ := [24]
def w7far_20 : List ℤ := [26]
def w7farT : RowTree := .node (.node (.node (.node (.node (.leaf w7far_0) (.leaf w7far_16)) (.leaf w7far_8)) (.node (.node (.leaf w7far_4) (.leaf w7far_20)) (.leaf w7far_12))) (.node (.node (.node (.leaf w7far_2) (.leaf w7far_18)) (.leaf w7far_10)) (.node (.leaf w7far_6) (.leaf w7far_14)))) (.node (.node (.node (.node (.leaf w7far_1) (.leaf w7far_17)) (.leaf w7far_9)) (.node (.leaf w7far_5) (.leaf w7far_13))) (.node (.node (.node (.leaf w7far_3) (.leaf w7far_19)) (.leaf w7far_11)) (.node (.leaf w7far_7) (.leaf w7far_15))))
def w7Sigma : ℤ := 81759379811036971873187
def w7Mu : ℤ := 14621445776634417530684
def w7C (k i : ℕ) : ℤ := w7ccT.get2 i (i - k)
def w7Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181]
def w7wt (i : ℕ) : ℕ := w7Wt.getD i 1
theorem w7_check : gramBandCheck 21 (64 + 2 * 8) 48 8 8 (scaleBand w7wt w7mbT.get2)
    (scaleBand w7wt w7rbT.get2) (scaleFar w7wt 256 (fun i => w7farT.get2 i 0)) w7Sigma w7C w7Mu = true := by decide +kernel
theorem w7_wt : ∀ i < 21, 0 < w7wt i ∧ w7wt i ≤ 256 := by decide +kernel
theorem w7_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 21, ∀ j < 21, near 8 i j → |W i j - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 21, ∑ j ∈ (range 21).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w7farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w7Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 21, x i ^ 2 ≤ qform 21 W x :=
  gramBand_scaled w7wt 256 (fun i hi => (w7_wt i hi).1) (fun i hi => (w7_wt i hi).2) (by decide)
    (by decide) (by decide) w7_check W hWs hnear hfar x

def w8mb_0 : List ℤ := [34199174804239547390, 840948047933667, 382012752, 0, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [34545948857211353793, 245607737669135, 471760805, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [36456558770363988978, 7703793662622748, 206420371, 0, 0, 0, 0, 0]
def w8mb_3 : List ℤ := [13461774623796715015, 75618177252528, 0, 0, 0, 0, 0, 0]
def w8mb_4 : List ℤ := [36363232580174861593, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.node (.leaf w8mb_0) (.leaf w8mb_4)) (.leaf w8mb_2)) (.node (.leaf w8mb_1) (.leaf w8mb_3))
def w8rb_0 : List ℤ := [1022862345405202433, 1826107076640769, 11265179, 2, 2, 0, 0, 0]
def w8rb_1 : List ℤ := [1022862347552686081, 1901317077336065, 13214272, 2, 0, 0, 0, 0]
def w8rb_2 : List ℤ := [1022862347552686081, 1977786300366849, 15444183, 0, 0, 0, 0, 0]
def w8rb_3 : List ℤ := [1022862347552686081, 2055492637556737, 0, 0, 0, 0, 0, 0]
def w8rb_4 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.node (.leaf w8rb_0) (.leaf w8rb_4)) (.leaf w8rb_2)) (.node (.leaf w8rb_1) (.leaf w8rb_3))
def w8cc_0 : List ℤ := [135455243905804]
def w8cc_1 : List ℤ := [138161402964788, 13329394589]
def w8cc_2 : List ℤ := [152278085368003, 3816738366, 6055]
def w8cc_3 : List ℤ := [23111145662128, 153626347529, 10369, 0]
def w8cc_4 : List ℤ := [151631420726559, 9935808211, 2910, 0, 0]
def w8ccT : RowTree := .node (.node (.node (.leaf w8cc_0) (.leaf w8cc_4)) (.leaf w8cc_2)) (.node (.leaf w8cc_1) (.leaf w8cc_3))
def w8far_0 : List ℤ := [0]
def w8far_1 : List ℤ := [0]
def w8far_2 : List ℤ := [0]
def w8far_3 : List ℤ := [0]
def w8far_4 : List ℤ := [0]
def w8farT : RowTree := .node (.node (.node (.leaf w8far_0) (.leaf w8far_4)) (.leaf w8far_2)) (.node (.leaf w8far_1) (.leaf w8far_3))
def w8Sigma : ℤ := 874080400092450680903966
def w8Mu : ℤ := 806859207269754927941278
def w8C (k i : ℕ) : ℤ := w8ccT.get2 i (i - k)
def w8Wt : List ℕ := [181, 181, 181, 256, 181]
def w8wt (i : ℕ) : ℕ := w8Wt.getD i 1
theorem w8_check : gramBandCheck 5 (64 + 2 * 8) 48 8 8 (scaleBand w8wt w8mbT.get2)
    (scaleBand w8wt w8rbT.get2) (scaleFar w8wt 256 (fun i => w8farT.get2 i 0)) w8Sigma w8C w8Mu = true := by decide +kernel
theorem w8_wt : ∀ i < 5, 0 < w8wt i ∧ w8wt i ≤ 256 := by decide +kernel
theorem w8_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 5, ∀ j < 5, near 8 i j → |W i j - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w8farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 5, x i ^ 2 ≤ qform 5 W x :=
  gramBand_scaled w8wt 256 (fun i hi => (w8_wt i hi).1) (fun i hi => (w8_wt i hi).2) (by decide)
    (by decide) (by decide) w8_check W hWs hnear hfar x

def w9mb_0 : List ℤ := [5957379673823832236, 1446821520321576, 955772205, 0, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [30331645988961308023, 20307150075671, 97615723, 0, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [2779877560582448819, 47206683940478264, 1209123599, 0, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [29266527545466915623, 32387629517863, 1384257160, 0, 0, 0, 0, 0]
def w9mb_4 : List ℤ := [29762274333133564344, 2456687076583752, 0, 0, 0, 0, 0, 0]
def w9mb_5 : List ℤ := [36449297096003397511, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.node (.leaf w9mb_0) (.leaf w9mb_4)) (.leaf w9mb_2)) (.node (.node (.leaf w9mb_1) (.leaf w9mb_5)) (.leaf w9mb_3))
def w9rb_0 : List ℤ := [1022862345405202433, 2378251615862785, 32032949, 2, 2, 2, 0, 0]
def w9rb_1 : List ℤ := [1022862345405202433, 2461816835801089, 36725222, 2, 2, 0, 0, 0]
def w9rb_2 : List ℤ := [1022862345405202433, 2546489750454273, 41986175, 2, 0, 0, 0, 0]
def w9rb_3 : List ℤ := [1022862345405202433, 2632249455411201, 47870088, 0, 0, 0, 0, 0]
def w9rb_4 : List ℤ := [1022862345405202433, 2719075314696193, 0, 0, 0, 0, 0, 0]
def w9rb_5 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.node (.leaf w9rb_0) (.leaf w9rb_4)) (.leaf w9rb_2)) (.node (.node (.leaf w9rb_1) (.leaf w9rb_5)) (.leaf w9rb_3))
def w9cc_0 : List ℤ := [55982188309717]
def w9cc_1 : List ℤ := [235496673413867, 55488395827]
def w9cc_2 : List ℤ := [8700247248633, 261856074, 51845]
def w9cc_3 : List ℤ := [229999056902005, 16476705155248, 890, 0]
def w9cc_4 : List ℤ := [232889080091658, 302305993, 422024, 0, 0]
def w9cc_5 : List ℤ := [261916358720884, 22648414056, 12922, 0, 0, 0]
def w9ccT : RowTree := .node (.node (.node (.leaf w9cc_0) (.leaf w9cc_4)) (.leaf w9cc_2)) (.node (.node (.leaf w9cc_1) (.leaf w9cc_5)) (.leaf w9cc_3))
def w9far_0 : List ℤ := [0]
def w9far_1 : List ℤ := [0]
def w9far_2 : List ℤ := [0]
def w9far_3 : List ℤ := [0]
def w9far_4 : List ℤ := [0]
def w9far_5 : List ℤ := [0]
def w9farT : RowTree := .node (.node (.node (.leaf w9far_0) (.leaf w9far_4)) (.leaf w9far_2)) (.node (.node (.leaf w9far_1) (.leaf w9far_5)) (.leaf w9far_3))
def w9Sigma : ℤ := 181027052418975296892026
def w9Mu : ℤ := 113760680853084447983464
def w9C (k i : ℕ) : ℤ := w9ccT.get2 i (i - k)
def w9Wt : List ℕ := [181, 181, 256, 181, 181, 181]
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

def w10mb_0 : List ℤ := [32983770359802662546, 1778276941581607, 3196821536, 0, 0, 0, 0, 0]
def w10mb_1 : List ℤ := [36841347240734052530, 56072329575992971, 326559476, 0, 0, 0, 0, 0]
def w10mb_2 : List ℤ := [3285628786544602043, 63412602478021, 3562259213, 0, 0, 0, 0, 0]
def w10mb_3 : List ℤ := [32704381581701528168, 2223310108640901, 4512121804, 0, 0, 0, 0, 0]
def w10mb_4 : List ℤ := [36880351967287637989, 458201678750992, 2282500374, 0, 0, 0, 0, 0]
def w10mb_5 : List ℤ := [16875190539080065243, 13672995469963840, 4157134173, 0, 0, 0, 0, 0]
def w10mb_6 : List ℤ := [27469882389215499491, 24896247656063012, 2287004397, 0, 0, 0, 0, 0]
def w10mb_7 : List ℤ := [13353719576602899077, 54730893216425316, 939761338, 0, 0, 0, 0, 0]
def w10mb_8 : List ℤ := [4921337914794637937, 4913060986648, 618247167, 0, 0, 0, 0, 0]
def w10mb_9 : List ℤ := [3018494755658687775, 77757555465297125, 1720688512, 0, 0, 0, 0, 0]
def w10mb_10 : List ℤ := [7566074019279737196, 118907881742700353, 897713547, 0, 0, 0, 0, 0]
def w10mb_11 : List ℤ := [3470594014404365355, 17567979933485, 6849911095, 0, 0, 0, 0, 0]
def w10mb_12 : List ℤ := [24570830773788781350, 76502923807491861, 1438771324, 0, 0, 0, 0, 0]
def w10mb_13 : List ℤ := [4589943628276324391, 104970082716657, 10767546746, 0, 0, 0, 0, 0]
def w10mb_14 : List ℤ := [31840857367541415514, 3610228567540519, 6861054194, 0, 0, 0, 0, 0]
def w10mb_15 : List ℤ := [18569870879664335364, 17346536330456521, 2929566237, 0, 0, 0, 0, 0]
def w10mb_16 : List ℤ := [7267272565673592455, 128191778191595580, 2324034675, 0, 0, 0, 0, 0]
def w10mb_17 : List ℤ := [5134391305118027757, 86449596488826268, 1983866759, 0, 0, 0, 0, 0]
def w10mb_18 : List ℤ := [4008890563605694222, (-9283890104756), 2485610279, 0, 0, 0, 0, 0]
def w10mb_19 : List ℤ := [4731968785021364210, 83757924838615814, 20969474034, 0, 0, 0, 0, 0]
def w10mb_20 : List ℤ := [36195402950319001044, 1898602573814395, 21314657415, 0, 0, 0, 0, 0]
def w10mb_21 : List ℤ := [33856135863315264661, 7091389048486307, 22888135014, 0, 0, 0, 0, 0]
def w10mb_22 : List ℤ := [33265321375521508479, 2387005930177406, 26644509488, 0, 0, 0, 0, 0]
def w10mb_23 : List ℤ := [35721549605583091266, 93817747679520203, 0, 0, 0, 0, 0, 0]
def w10mb_24 : List ℤ := [4733922239622907582, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .node (.node (.node (.node (.node (.leaf w10mb_0) (.leaf w10mb_16)) (.node (.leaf w10mb_8) (.leaf w10mb_24))) (.node (.node (.leaf w10mb_4) (.leaf w10mb_20)) (.leaf w10mb_12))) (.node (.node (.node (.leaf w10mb_2) (.leaf w10mb_18)) (.leaf w10mb_10)) (.node (.node (.leaf w10mb_6) (.leaf w10mb_22)) (.leaf w10mb_14)))) (.node (.node (.node (.node (.leaf w10mb_1) (.leaf w10mb_17)) (.leaf w10mb_9)) (.node (.node (.leaf w10mb_5) (.leaf w10mb_21)) (.leaf w10mb_13))) (.node (.node (.node (.leaf w10mb_3) (.leaf w10mb_19)) (.leaf w10mb_11)) (.node (.node (.leaf w10mb_7) (.leaf w10mb_23)) (.leaf w10mb_15))))
def w10rb_0 : List ℤ := [1022862347552686081, 3076635548975105, 88801781, 2, 2, 2, 2, 2]
def w10rb_1 : List ℤ := [1022862347552686081, 3168490856906753, 99781227, 2, 2, 2, 2, 2]
def w10rb_2 : List ℤ := [1022862345405202433, 3261293586808833, 111875480, 2, 2, 2, 2, 2]
def w10rb_3 : List ℤ := [1022862347552686081, 3355024872701953, 125172455, 2, 2, 2, 2, 2]
def w10rb_4 : List ℤ := [1022862347552686081, 3449666121236481, 139764882, 2, 2, 2, 2, 2]
def w10rb_5 : List ℤ := [1022862347552686081, 3545199003303937, 155750439, 2, 2, 2, 2, 2]
def w10rb_6 : List ℤ := [1022862347552686081, 3641605466619905, 173231884, 2, 2, 2, 2, 2]
def w10rb_7 : List ℤ := [1022862347552686081, 3738867744112641, 192317173, 2, 2, 2, 2, 2]
def w10rb_8 : List ℤ := [1022862345405202433, 3836968311980033, 213119590, 2, 2, 2, 2, 2]
def w10rb_9 : List ℤ := [1022862345405202433, 3935889965187073, 235757866, 2, 2, 2, 2, 2]
def w10rb_10 : List ℤ := [1022862345405202433, 4035615746162689, 260356294, 3, 2, 2, 2, 2]
def w10rb_11 : List ℤ := [1022862345405202433, 4136128961576961, 287044850, 3, 2, 2, 2, 2]
def w10rb_12 : List ℤ := [1022862345405202433, 4237413224284161, 315959298, 3, 2, 2, 2, 2]
def w10rb_13 : List ℤ := [1022862345405202433, 4339452369436673, 347241305, 4, 2, 2, 2, 2]
def w10rb_14 : List ℤ := [1022862345405202433, 4442230550953985, 381038545, 4, 2, 2, 2, 2]
def w10rb_15 : List ℤ := [1022862347552686081, 4545732166025217, 417504798, 5, 2, 2, 2, 2]
def w10rb_16 : List ℤ := [1022862345405202433, 4649941863497729, 456800058, 5, 2, 2, 2, 2]
def w10rb_17 : List ℤ := [1022862345405202433, 4754844560654337, 499090618, 6, 2, 2, 2, 2]
def w10rb_18 : List ℤ := [1022862345405202433, 4860425434824705, 544549173, 7, 2, 2, 2, 0]
def w10rb_19 : List ℤ := [1022862345405202433, 4966669956939777, 593354897, 8, 2, 2, 0, 0]
def w10rb_20 : List ℤ := [1022862347552686081, 5073563782479873, 645693540, 10, 2, 0, 0, 0]
def w10rb_21 : List ℤ := [1022862347552686081, 5181092868915201, 701757506, 12, 0, 0, 0, 0]
def w10rb_22 : List ℤ := [1022862347552686081, 5289243408596993, 761745929, 0, 0, 0, 0, 0]
def w10rb_23 : List ℤ := [1022862347552686081, 5398001828757505, 0, 0, 0, 0, 0, 0]
def w10rb_24 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .node (.node (.node (.node (.node (.leaf w10rb_0) (.leaf w10rb_16)) (.node (.leaf w10rb_8) (.leaf w10rb_24))) (.node (.node (.leaf w10rb_4) (.leaf w10rb_20)) (.leaf w10rb_12))) (.node (.node (.node (.leaf w10rb_2) (.leaf w10rb_18)) (.leaf w10rb_10)) (.node (.node (.leaf w10rb_6) (.leaf w10rb_22)) (.leaf w10rb_14)))) (.node (.node (.node (.node (.leaf w10rb_1) (.leaf w10rb_17)) (.leaf w10rb_9)) (.node (.node (.leaf w10rb_5) (.leaf w10rb_21)) (.leaf w10rb_13))) (.node (.node (.node (.leaf w10rb_3) (.leaf w10rb_19)) (.leaf w10rb_11)) (.node (.node (.leaf w10rb_7) (.leaf w10rb_23)) (.leaf w10rb_15))))
def w10cc_0 : List ℤ := [358902657654064]
def w10cc_1 : List ℤ := [381268508008516, 21280537061]
def w10cc_2 : List ℤ := [35267126652498, 631651491482, 38256]
def w10cc_3 : List ℤ := [357205751806677, 7722632302, 3679, 0]
def w10cc_4 : List ℤ := [381484987450289, 26732616017, 433826, 0, 0]
def w10cc_5 : List ℤ := [244148449638368, 5158685895, 54253, 0, 0, 0]
def w10cc_6 : List ℤ := [324208942299326, 240530171167, 25698, 0, 0, 0, 0]
def w10cc_7 : List ℤ := [210907794825737, 329813757449, 73131, 0, 0, 0, 0, 0]
def w10cc_8 : List ℤ := [90902815905978, 1114550539157, 30297, 0, 0, 0, 0, 0]
def w10cc_9 : List ℤ := [9542998501784, 232131587, 19137, 0, 0, 0, 0, 0]
def w10cc_10 : List ℤ := [135636294422379, 34995935258494, 29211, 0, 0, 0, 0, 0]
def w10cc_11 : List ℤ := [44910243713341, 3765256477957, 774421, 0, 0, 0, 0, 0]
def w10cc_12 : List ℤ := [304392948751327, 1680102044, 28426, 0, 0, 0, 0, 0]
def w10cc_13 : List ℤ := [82678727210837, 1079451929318, 655088, 0, 0, 0, 0, 0]
def w10cc_14 : List ℤ := [351962839987702, 5452951026, 20301, 0, 0, 0, 0, 0]
def w10cc_15 : List ℤ := [258608777684543, 44055257726, 559349, 0, 0, 0, 0, 0]
def w10cc_16 : List ℤ := [135400282929016, 288090786792, 83725, 0, 0, 0, 0, 0]
def w10cc_17 : List ℤ := [95682973128689, 4066309781816, 48654, 0, 0, 0, 0, 0]
def w10cc_18 : List ℤ := [65740512710724, 3880504307415, 73720, 0, 0, 0, 0, 0]
def w10cc_19 : List ℤ := [86264481999663, (-606541510), 89051, 0, 0, 0, 0, 0]
def w10cc_20 : List ℤ := [377568107585646, 4170169919576, 162390, 0, 0, 0, 0, 0]
def w10cc_21 : List ℤ := [364042674890442, 21597246815, 1044036, 0, 0, 0, 0, 0]
def w10cc_22 : List ℤ := [360539328461759, 83664048591, 242462, 0, 0, 0, 0, 0]
def w10cc_23 : List ℤ := [374882784166625, 28435489761, 270034, 0, 0, 0, 0, 0]
def w10cc_24 : List ℤ := [86416539976755, 1074853727825, 317406, 0, 0, 0, 0, 0]
def w10ccT : RowTree := .node (.node (.node (.node (.node (.leaf w10cc_0) (.leaf w10cc_16)) (.node (.leaf w10cc_8) (.leaf w10cc_24))) (.node (.node (.leaf w10cc_4) (.leaf w10cc_20)) (.leaf w10cc_12))) (.node (.node (.node (.leaf w10cc_2) (.leaf w10cc_18)) (.leaf w10cc_10)) (.node (.node (.leaf w10cc_6) (.leaf w10cc_22)) (.leaf w10cc_14)))) (.node (.node (.node (.node (.leaf w10cc_1) (.leaf w10cc_17)) (.leaf w10cc_9)) (.node (.node (.leaf w10cc_5) (.leaf w10cc_21)) (.leaf w10cc_13))) (.node (.node (.node (.leaf w10cc_3) (.leaf w10cc_19)) (.leaf w10cc_11)) (.node (.node (.leaf w10cc_7) (.leaf w10cc_23)) (.leaf w10cc_15))))
def w10far_0 : List ℤ := [34]
def w10far_1 : List ℤ := [32]
def w10far_2 : List ℤ := [30]
def w10far_3 : List ℤ := [28]
def w10far_4 : List ℤ := [26]
def w10far_5 : List ℤ := [24]
def w10far_6 : List ℤ := [22]
def w10far_7 : List ℤ := [20]
def w10far_8 : List ℤ := [20]
def w10far_9 : List ℤ := [20]
def w10far_10 : List ℤ := [20]
def w10far_11 : List ℤ := [20]
def w10far_12 : List ℤ := [20]
def w10far_13 : List ℤ := [20]
def w10far_14 : List ℤ := [20]
def w10far_15 : List ℤ := [20]
def w10far_16 : List ℤ := [20]
def w10far_17 : List ℤ := [20]
def w10far_18 : List ℤ := [22]
def w10far_19 : List ℤ := [24]
def w10far_20 : List ℤ := [26]
def w10far_21 : List ℤ := [28]
def w10far_22 : List ℤ := [30]
def w10far_23 : List ℤ := [32]
def w10far_24 : List ℤ := [34]
def w10farT : RowTree := .node (.node (.node (.node (.node (.leaf w10far_0) (.leaf w10far_16)) (.node (.leaf w10far_8) (.leaf w10far_24))) (.node (.node (.leaf w10far_4) (.leaf w10far_20)) (.leaf w10far_12))) (.node (.node (.node (.leaf w10far_2) (.leaf w10far_18)) (.leaf w10far_10)) (.node (.node (.leaf w10far_6) (.leaf w10far_22)) (.leaf w10far_14)))) (.node (.node (.node (.node (.leaf w10far_1) (.leaf w10far_17)) (.leaf w10far_9)) (.node (.node (.leaf w10far_5) (.leaf w10far_21)) (.leaf w10far_13))) (.node (.node (.node (.leaf w10far_3) (.leaf w10far_19)) (.leaf w10far_11)) (.node (.node (.leaf w10far_7) (.leaf w10far_23)) (.leaf w10far_15))))
def w10Sigma : ℤ := 3000205532955786574
def w10Mu : ℤ := 1966655939463838808
def w10C (k i : ℕ) : ℤ := w10ccT.get2 i (i - k)
theorem w10_check : gramBandCheck 25 64 48 8 8 w10mbT.get2 w10rbT.get2 (fun i => w10farT.get2 i 0) w10Sigma w10C w10Mu = true := by
  decide +kernel
theorem w10_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 25, ∀ j < 25, near 8 i j → |W i j - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 25, ∑ j ∈ (range 25).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w10farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w10Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 25, x i ^ 2 ≤ qform 25 W x :=
  (gramBand_blocks (by decide) (by decide) w10_check W hWs hnear hfar).2 x

def w11mb_0 : List ℤ := [30213985536936128257, 59722487103463389, 10964063242, 0, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [9847409794865590695, 3064927847548206, 42102366044, 0, 0, 0, 0, 0]
def w11mb_2 : List ℤ := [35352498258621507625, 498179339952835, 10355249571, 0, 0, 0, 0, 0]
def w11mb_3 : List ℤ := [8168521657446057138, 84434557652911230, 42464590604, 0, 0, 0, 0, 0]
def w11mb_4 : List ℤ := [30719342466202833097, 180476150277794, 19733260025, 0, 0, 0, 0, 0]
def w11mb_5 : List ℤ := [13434272378461018516, 51263600805837962, 0, 0, 0, 0, 0, 0]
def w11mb_6 : List ℤ := [36426907563175481622, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.node (.node (.leaf w11mb_0) (.leaf w11mb_4)) (.node (.leaf w11mb_2) (.leaf w11mb_6))) (.node (.node (.leaf w11mb_1) (.leaf w11mb_5)) (.leaf w11mb_3))
def w11rb_0 : List ℤ := [1022862345405202433, 5838851331325953, 1128004943, 31, 2, 2, 2, 0]
def w11rb_1 : List ℤ := [1022862347552686081, 5950453959360513, 1216107869, 36, 2, 2, 0, 0]
def w11rb_2 : List ℤ := [1022862347552686081, 6062588005711873, 1309723503, 42, 2, 0, 0, 0]
def w11rb_3 : List ℤ := [1022862345405202433, 6175241533390849, 1409107223, 50, 0, 0, 0, 0]
def w11rb_4 : List ℤ := [1022862347552686081, 6288402781569025, 1514521675, 0, 0, 0, 0, 0]
def w11rb_5 : List ℤ := [1022862347552686081, 6402060249464833, 0, 0, 0, 0, 0, 0]
def w11rb_6 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.node (.node (.leaf w11rb_0) (.leaf w11rb_4)) (.node (.leaf w11rb_2) (.leaf w11rb_6))) (.node (.node (.leaf w11rb_1) (.leaf w11rb_5)) (.leaf w11rb_3))
def w11cc_0 : List ℤ := [308252740746796]
def w11cc_1 : List ℤ := [86716353592222, 832129272634]
def w11cc_2 : List ℤ := [342144640849323, 151802563154, 152765]
def w11cc_3 : List ℤ := [17542016494201, 6253681632, 2085285, 0]
def w11cc_4 : List ℤ := [311021579967957, 20672860722172, 129990, 0, 0]
def w11cc_5 : List ℤ := [151400150135943, 2491544889, 10396982, 0, 0, 0]
def w11cc_6 : List ℤ := [348854576063439, 1454262025090, 272501, 0, 0, 0, 0]
def w11ccT : RowTree := .node (.node (.node (.leaf w11cc_0) (.leaf w11cc_4)) (.node (.leaf w11cc_2) (.leaf w11cc_6))) (.node (.node (.leaf w11cc_1) (.leaf w11cc_5)) (.leaf w11cc_3))
def w11far_0 : List ℤ := [0]
def w11far_1 : List ℤ := [0]
def w11far_2 : List ℤ := [0]
def w11far_3 : List ℤ := [0]
def w11far_4 : List ℤ := [0]
def w11far_5 : List ℤ := [0]
def w11far_6 : List ℤ := [0]
def w11farT : RowTree := .node (.node (.node (.leaf w11far_0) (.leaf w11far_4)) (.node (.leaf w11far_2) (.leaf w11far_6))) (.node (.node (.leaf w11far_1) (.leaf w11far_5)) (.leaf w11far_3))
def w11Sigma : ℤ := 8097327091650177003
def w11Mu : ℤ := 7061774279657199430
def w11C (k i : ℕ) : ℤ := w11ccT.get2 i (i - k)
theorem w11_check : gramBandCheck 7 64 48 8 8 w11mbT.get2 w11rbT.get2 (fun i => w11farT.get2 i 0) w11Sigma w11C w11Mu = true := by
  decide +kernel
theorem w11_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 7, ∀ j < 7, near 8 i j → |W i j - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w11farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w11Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 7, x i ^ 2 ≤ qform 7 W x :=
  (gramBand_blocks (by decide) (by decide) w11_check W hWs hnear hfar).2 x

def w12mb_0 : List ℤ := [3255397852363181794, 158640527387744054, 76604936556, 0, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [36558779952539975401, 67382097017732241, 26024981673, 0, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [11535655365725678365, 2458711858226255, 87741653666, 0, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [36688650100360464905, 12957433400901992, 76148832598, 0, 0, 0, 0, 0]
def w12mb_4 : List ℤ := [29755710562669168894, 587453194431079, 89569282917, 0, 0, 0, 0, 0]
def w12mb_5 : List ℤ := [33015812376403426058, 7686363481187434, 8979233678, 0, 0, 0, 0, 0]
def w12mb_6 : List ℤ := [3134070138576521163, 197269054587703084, 83992299625, 0, 0, 0, 0, 0]
def w12mb_7 : List ℤ := [27128183240325286960, 4629719192453732, 0, 0, 0, 0, 0, 0]
def w12mb_8 : List ℤ := [35798499588181430101, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.node (.node (.leaf w12mb_0) (.leaf w12mb_8)) (.leaf w12mb_4)) (.node (.leaf w12mb_2) (.leaf w12mb_6))) (.node (.node (.leaf w12mb_1) (.leaf w12mb_5)) (.node (.leaf w12mb_3) (.leaf w12mb_7)))
def w12rb_0 : List ℤ := [1022862345405202433, 6861429172862977, 2141761985, 125, 2, 2, 2, 2]
def w12rb_1 : List ℤ := [1022862347552686081, 6977402139836417, 2289288777, 145, 2, 2, 2, 2]
def w12rb_2 : List ℤ := [1022862347552686081, 7093806516142081, 2444891669, 167, 2, 2, 2, 0]
def w12rb_3 : List ℤ := [1022862347552686081, 7210632151564289, 2608892737, 193, 2, 2, 0, 0]
def w12rb_4 : List ℤ := [1022862345405202433, 7327869130768385, 2781621605, 223, 2, 0, 0, 0]
def w12rb_5 : List ℤ := [1022862345405202433, 7445507689414657, 2963415433, 257, 0, 0, 0, 0]
def w12rb_6 : List ℤ := [1022862345405202433, 7563538264489985, 3154618941, 0, 0, 0, 0, 0]
def w12rb_7 : List ℤ := [1022862345405202433, 7681951460753409, 0, 0, 0, 0, 0, 0]
def w12rb_8 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.node (.node (.leaf w12rb_0) (.leaf w12rb_8)) (.leaf w12rb_4)) (.node (.leaf w12rb_2) (.leaf w12rb_6))) (.node (.node (.leaf w12rb_1) (.leaf w12rb_5)) (.node (.leaf w12rb_3) (.leaf w12rb_7)))
def w12cc_0 : List ℤ := [25554403925677]
def w12cc_1 : List ℤ := [378086079784885, 26662953240162]
def w12cc_2 : List ℤ := [190223319000768, 765443572806, 12875107]
def w12cc_3 : List ℤ := [379757530509687, 55514154892, 295638, 0]
def w12cc_4 : List ℤ := [338286874888852, 146545487886, 1981080, 0, 0]
def w12cc_5 : List ℤ := [358383946389061, 7458439328, 861225, 0, 0, 0]
def w12cc_6 : List ℤ := [9845138293896, 92115397749, 1137192, 0, 0, 0, 0]
def w12cc_7 : List ℤ := [309424748788407, 86059140325375, 107609, 0, 0, 0, 0, 0]
def w12cc_8 : List ℤ := [374727977294698, 64252582355, 36641860, 0, 0, 0, 0, 0]
def w12ccT : RowTree := .node (.node (.node (.node (.leaf w12cc_0) (.leaf w12cc_8)) (.leaf w12cc_4)) (.node (.leaf w12cc_2) (.leaf w12cc_6))) (.node (.node (.leaf w12cc_1) (.leaf w12cc_5)) (.node (.leaf w12cc_3) (.leaf w12cc_7)))
def w12far_0 : List ℤ := [2]
def w12far_1 : List ℤ := [0]
def w12far_2 : List ℤ := [0]
def w12far_3 : List ℤ := [0]
def w12far_4 : List ℤ := [0]
def w12far_5 : List ℤ := [0]
def w12far_6 : List ℤ := [0]
def w12far_7 : List ℤ := [0]
def w12far_8 : List ℤ := [2]
def w12farT : RowTree := .node (.node (.node (.node (.leaf w12far_0) (.leaf w12far_8)) (.leaf w12far_4)) (.node (.leaf w12far_2) (.leaf w12far_6))) (.node (.node (.leaf w12far_1) (.leaf w12far_5)) (.node (.leaf w12far_3) (.leaf w12far_7)))
def w12Sigma : ℤ := 3111737086619475051
def w12Mu : ℤ := 2073629248525477362
def w12C (k i : ℕ) : ℤ := w12ccT.get2 i (i - k)
theorem w12_check : gramBandCheck 9 64 48 8 8 w12mbT.get2 w12rbT.get2 (fun i => w12farT.get2 i 0) w12Sigma w12C w12Mu = true := by
  decide +kernel
theorem w12_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 9, ∀ j < 9, near 8 i j → |W i j - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w12farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w12Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 9, x i ^ 2 ≤ qform 9 W x :=
  (gramBand_blocks (by decide) (by decide) w12_check W hWs hnear hfar).2 x

def w13mb_0 : List ℤ := [36015594302334869585, 7533682508209159, 145029879411, 0, 0, 0, 0, 0]
def w13mb_1 : List ℤ := [34730720258999365435, 1550594835269309, 152967615049, 0, 0, 0, 0, 0]
def w13mb_2 : List ℤ := [34675595038211156742, 52568877137313414, 89304253572, 0, 0, 0, 0, 0]
def w13mb_3 : List ℤ := [18980814844740887135, 38175219428235696, 105636983410, 0, 0, 0, 0, 0]
def w13mb_4 : List ℤ := [21223332173087842844, 64323327096443, 80861837393, 0, 0, 0, 0, 0]
def w13mb_5 : List ℤ := [15524734272827716035, 66049407949664093, 56229916140, 0, 0, 0, 0, 0]
def w13mb_6 : List ℤ := [10225179021541798299, 107581943611165286, 0, 0, 0, 0, 0, 0]
def w13mb_7 : List ℤ := [28296125802172003496, 0, 0, 0, 0, 0, 0, 0]
def w13mbT : RowTree := .node (.node (.node (.leaf w13mb_0) (.leaf w13mb_4)) (.node (.leaf w13mb_2) (.leaf w13mb_6))) (.node (.node (.leaf w13mb_1) (.leaf w13mb_5)) (.node (.leaf w13mb_3) (.leaf w13mb_7)))
def w13rb_0 : List ℤ := [1022862347552686081, 8159248676552705, 4264376177, 579, 2, 2, 2, 2]
def w13rb_1 : List ℤ := [1022862347552686081, 8279440064774145, 4519700329, 659, 2, 2, 2, 0]
def w13rb_2 : List ℤ := [1022862347552686081, 8399961276284929, 4787058857, 750, 2, 2, 0, 0]
def w13rb_3 : List ℤ := [1022862347552686081, 8520804039917569, 5066856905, 851, 2, 0, 0, 0]
def w13rb_4 : List ℤ := [1022862347552686081, 8641960285831169, 5359507129, 965, 0, 0, 0, 0]
def w13rb_5 : List ℤ := [1022862347552686081, 8763422078402561, 5665429649, 0, 0, 0, 0, 0]
def w13rb_6 : List ℤ := [1022862347552686081, 8885181633003521, 0, 0, 0, 0, 0, 0]
def w13rb_7 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w13rbT : RowTree := .node (.node (.node (.leaf w13rb_0) (.leaf w13rb_4)) (.node (.leaf w13rb_2) (.leaf w13rb_6))) (.node (.node (.leaf w13rb_1) (.leaf w13rb_5)) (.node (.leaf w13rb_3) (.leaf w13rb_7)))
def w13cc_0 : List ℤ := [259190072499404]
def w13cc_1 : List ℤ := [251501270259361, 88258227558]
def w13cc_2 : List ℤ := [251166837846368, 18720799295, 1699047]
def w13cc_3 : List ℤ := [124206343941413, 635525020795, 1846824, 0]
def w13cc_4 : List ℤ := [149115081518754, 933262922161, 1079633, 0, 0]
def w13cc_5 : List ℤ := [70191822635105, 1309808551, 2582489, 0, 0, 0]
def w13cc_6 : List ℤ := [19973146748039, 3398172847851, 1958326, 0, 0, 0, 0]
def w13cc_7 : List ℤ := [208216304801315, 19451627313881, 2432468, 0, 0, 0, 0, 0]
def w13ccT : RowTree := .node (.node (.node (.leaf w13cc_0) (.leaf w13cc_4)) (.node (.leaf w13cc_2) (.leaf w13cc_6))) (.node (.node (.leaf w13cc_1) (.leaf w13cc_5)) (.node (.leaf w13cc_3) (.leaf w13cc_7)))
def w13far_0 : List ℤ := [0]
def w13far_1 : List ℤ := [0]
def w13far_2 : List ℤ := [0]
def w13far_3 : List ℤ := [0]
def w13far_4 : List ℤ := [0]
def w13far_5 : List ℤ := [0]
def w13far_6 : List ℤ := [0]
def w13far_7 : List ℤ := [0]
def w13farT : RowTree := .node (.node (.node (.leaf w13far_0) (.leaf w13far_4)) (.node (.leaf w13far_2) (.leaf w13far_6))) (.node (.node (.leaf w13far_1) (.leaf w13far_5)) (.node (.leaf w13far_3) (.leaf w13far_7)))
def w13Sigma : ℤ := 169946622357596616572034088
def w13Mu : ℤ := 152536877522151095374357515
def w13C (k i : ℕ) : ℤ := w13ccT.get2 i (i - k)
def w13Wt : List ℕ := [3444, 3444, 3444, 3444, 3444, 3444, 4096, 3444]
def w13wt (i : ℕ) : ℕ := w13Wt.getD i 1
theorem w13_check : gramBandCheck 8 (64 + 2 * 12) 48 8 8 (scaleBand w13wt w13mbT.get2)
    (scaleBand w13wt w13rbT.get2) (scaleFar w13wt 4096 (fun i => w13farT.get2 i 0)) w13Sigma w13C w13Mu = true := by decide +kernel
theorem w13_wt : ∀ i < 8, 0 < w13wt i ∧ w13wt i ≤ 4096 := by decide +kernel
theorem w13_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w13farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w13Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w13wt 4096 (fun i hi => (w13_wt i hi).1) (fun i hi => (w13_wt i hi).2) (by decide)
    (by decide) (by decide) w13_check W hWs hnear hfar x

def w14mb_0 : List ℤ := [28915929408754206848, 20641002892119569, 100622591712, 0, 0, 0, 0, 0]
def w14mb_1 : List ℤ := [13973853958716256281, 110778764672714742, 209165851206, 0, 0, 0, 0, 0]
def w14mb_2 : List ℤ := [27325287303711922788, 245126693673653, 128302045276, 0, 0, 0, 0, 0]
def w14mb_3 : List ℤ := [16060925093976914752, 188767205638433309, 94276687266, 0, 0, 0, 0, 0]
def w14mb_4 : List ℤ := [11085485837155671591, 210872331098858932, 0, 0, 0, 0, 0, 0]
def w14mb_5 : List ℤ := [4763459703079674688, 0, 0, 0, 0, 0, 0, 0]
def w14mbT : RowTree := .node (.node (.node (.leaf w14mb_0) (.leaf w14mb_4)) (.leaf w14mb_2)) (.node (.node (.leaf w14mb_1) (.leaf w14mb_5)) (.leaf w14mb_3))
def w14rb_0 : List ℤ := [1022862345405202433, 9375046459981825, 7409352761, 1994, 2, 2, 0, 0]
def w14rb_1 : List ℤ := [1022862347552686081, 9498182853591041, 7804148273, 2240, 2, 0, 0, 0]
def w14rb_2 : List ℤ := [1022862347552686081, 9621573153587201, 8215364657, 2514, 0, 0, 0, 0]
def w14rb_3 : List ℤ := [1022862347552686081, 9745210565197825, 8643480993, 0, 0, 0, 0, 0]
def w14rb_4 : List ℤ := [1022862347552686081, 9869088394313729, 0, 0, 0, 0, 0, 0]
def w14rb_5 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w14rbT : RowTree := .node (.node (.node (.leaf w14rb_0) (.leaf w14rb_4)) (.leaf w14rb_2)) (.node (.node (.leaf w14rb_1) (.leaf w14rb_5)) (.leaf w14rb_3))
def w14cc_0 : List ℤ := [322376112731071]
def w14cc_1 : List ℤ := [199273085609613, 274996902305]
def w14cc_2 : List ℤ := [311523752208274, 2387633882099, 1340579]
def w14cc_3 : List ℤ := [220616456080385, 3379518773, 4508188, 0]
def w14cc_4 : List ℤ := [165189901942732, 3674925203553, 1768896, 0, 0]
def w14cc_5 : List ℤ := [12653396890255, 5482718666847, 1835381, 0, 0, 0]
def w14ccT : RowTree := .node (.node (.node (.leaf w14cc_0) (.leaf w14cc_4)) (.leaf w14cc_2)) (.node (.node (.leaf w14cc_1) (.leaf w14cc_5)) (.leaf w14cc_3))
def w14far_0 : List ℤ := [0]
def w14far_1 : List ℤ := [0]
def w14far_2 : List ℤ := [0]
def w14far_3 : List ℤ := [0]
def w14far_4 : List ℤ := [0]
def w14far_5 : List ℤ := [0]
def w14farT : RowTree := .node (.node (.node (.leaf w14far_0) (.leaf w14far_4)) (.leaf w14far_2)) (.node (.node (.leaf w14far_1) (.leaf w14far_5)) (.leaf w14far_3))
def w14Sigma : ℤ := 4728927824588899010
def w14Mu : ℤ := 3686451169861238892
def w14C (k i : ℕ) : ℤ := w14ccT.get2 i (i - k)
theorem w14_check : gramBandCheck 6 64 48 8 8 w14mbT.get2 w14rbT.get2 (fun i => w14farT.get2 i 0) w14Sigma w14C w14Mu = true := by
  decide +kernel
theorem w14_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w14mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w14rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w14farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w14Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  (gramBand_blocks (by decide) (by decide) w14_check W hWs hnear hfar).2 x

def w15mb_0 : List ℤ := [30587598984915753694, 31551958187724604, 290572180124, 9, 0, 0, 0, 0]
def w15mb_1 : List ℤ := [26800832054634965275, 75891054023693626, 196755121813, 0, 0, 0, 0, 0]
def w15mb_2 : List ℤ := [17273657412848563443, 72440643481527, 201555443104, 14, 0, 0, 0, 0]
def w15mb_3 : List ℤ := [17043153382830635397, 99745289927222433, 389769899475, 0, 0, 0, 0, 0]
def w15mb_4 : List ℤ := [31232540451907524461, 627763500220776, 53343394562, 48, 0, 0, 0, 0]
def w15mb_5 : List ℤ := [4123124385514709950, 268292726439861336, 492733465876, 16, 0, 0, 0, 0]
def w15mb_6 : List ℤ := [36061609666540608784, 86856382396488682, 244639905063, 51, 0, 0, 0, 0]
def w15mb_7 : List ℤ := [17045436362605355477, 241745032030373718, 77318514608, (-1), 0, 0, 0, 0]
def w15mb_8 : List ℤ := [5136641189729179111, (-10815480097658), 124192872425, 49, 0, 0, 0, 0]
def w15mb_9 : List ℤ := [8002040164305552990, 190455456213632251, 129582728526, 64, 0, 0, 0, 0]
def w15mb_10 : List ℤ := [7989284766772085131, 228787161628314500, 470827362675, 17, 0, 0, 0, 0]
def w15mb_11 : List ℤ := [27536660806007570716, 59690661333164077, 397536249107, 0, 0, 0, 0, 0]
def w15mb_12 : List ℤ := [22249149029966782175, 224003259038249, 330369623122, 178, 0, 0, 0, 0]
def w15mb_13 : List ℤ := [17858193852600418571, 495624226984439044, 23491319148, 0, 0, 0, 0, 0]
def w15mb_14 : List ℤ := [1200677540235647571, 22450176342948, 299920416938, 50, 0, 0, 0, 0]
def w15mb_15 : List ℤ := [14906635523912920621, 117618863882047711, 447768429960, 33, 0, 0, 0, 0]
def w15mb_16 : List ℤ := [21325863133920810718, 70500559425469938, 572262049696, 0, 0, 0, 0, 0]
def w15mb_17 : List ℤ := [26135398752087358692, 76027182413377472, 0, 0, 0, 0, 0, 0]
def w15mb_18 : List ℤ := [30305115215273698549, 0, 0, 0, 0, 0, 0, 0]
def w15mbT : RowTree := .node (.node (.node (.node (.node (.leaf w15mb_0) (.leaf w15mb_16)) (.leaf w15mb_8)) (.node (.leaf w15mb_4) (.leaf w15mb_12))) (.node (.node (.node (.leaf w15mb_2) (.leaf w15mb_18)) (.leaf w15mb_10)) (.node (.leaf w15mb_6) (.leaf w15mb_14)))) (.node (.node (.node (.node (.leaf w15mb_1) (.leaf w15mb_17)) (.leaf w15mb_9)) (.node (.leaf w15mb_5) (.leaf w15mb_13))) (.node (.node (.leaf w15mb_3) (.leaf w15mb_11)) (.node (.leaf w15mb_7) (.leaf w15mb_15))))
def w15rb_0 : List ℤ := [1022862345405202433, 10366873744965633, 11054832849, 3, 2, 2, 2, 2]
def w15rb_1 : List ℤ := [1022862345405202433, 10491857192615937, 11594811025, 3, 2, 2, 2, 2]
def w15rb_2 : List ℤ := [1022862347552686081, 10617043275481089, 12155242529, 3, 2, 2, 2, 2]
def w15rb_3 : List ℤ := [1022862347552686081, 10742426155089921, 12736662945, 3, 2, 2, 2, 2]
def w15rb_4 : List ℤ := [1022862345405202433, 10868000009748481, 13339614753, 3, 2, 2, 2, 2]
def w15rb_5 : List ℤ := [1022862345405202433, 10993759219089409, 13964647249, 4, 2, 2, 2, 2]
def w15rb_6 : List ℤ := [1022862347552686081, 11119698145968129, 14612316337, 4, 2, 2, 2, 2]
def w15rb_7 : List ℤ := [1022862347552686081, 11245811388121089, 15283184737, 4, 2, 2, 2, 2]
def w15rb_8 : List ℤ := [1022862345405202433, 11372093543284737, 15977821793, 4, 2, 2, 2, 2]
def w15rb_9 : List ℤ := [1022862345405202433, 11498539360190465, 16696803329, 5, 2, 2, 2, 2]
def w15rb_10 : List ℤ := [1022862345405202433, 11625143637901313, 17440711841, 5, 2, 2, 2, 2]
def w15rb_11 : List ℤ := [1022862345405202433, 11751901343252481, 18210136001, 5, 2, 2, 2, 2]
def w15rb_12 : List ℤ := [1022862345405202433, 11878807443079169, 19005671073, 6, 2, 2, 2, 0]
def w15rb_13 : List ℤ := [1022862347552686081, 12005857105543169, 19827918625, 6, 2, 2, 0, 0]
def w15rb_14 : List ℤ := [1022862345405202433, 12133045482029057, 20677486529, 7, 2, 0, 0, 0]
def w15rb_15 : List ℤ := [1022862347552686081, 12260367858139137, 21554988673, 7, 0, 0, 0, 0]
def w15rb_16 : List ℤ := [1022862345405202433, 12387819636916225, 22461045249, 0, 0, 0, 0, 0]
def w15rb_17 : List ℤ := [1022862347552686081, 12515396254957569, 0, 0, 0, 0, 0, 0]
def w15rb_18 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w15rbT : RowTree := .node (.node (.node (.node (.node (.leaf w15rb_0) (.leaf w15rb_16)) (.leaf w15rb_8)) (.node (.leaf w15rb_4) (.leaf w15rb_12))) (.node (.node (.node (.leaf w15rb_2) (.leaf w15rb_18)) (.leaf w15rb_10)) (.node (.leaf w15rb_6) (.leaf w15rb_14)))) (.node (.node (.node (.node (.leaf w15rb_1) (.leaf w15rb_17)) (.leaf w15rb_9)) (.node (.leaf w15rb_5) (.leaf w15rb_13))) (.node (.node (.leaf w15rb_3) (.leaf w15rb_11)) (.node (.leaf w15rb_7) (.leaf w15rb_15))))
def w15cc_0 : List ℤ := [85299817004686]
def w15cc_1 : List ℤ := [79099494484144, 99292877537]
def w15cc_2 : List ℤ := [60820842881044, 257547152927, 914420]
def w15cc_3 : List ℤ := [60310020252790, 319717128, 667717, 0]
def w15cc_4 : List ℤ := [86290026458941, 443958935397, 889574, 0, 0]
def w15cc_5 : List ℤ := [12998839613675, 1952870084, 1734837, 0, 0, 0]
def w15cc_6 : List ℤ := [93336100537207, 5540439185608, 165943, 0, 0, 0, 0]
def w15cc_7 : List ℤ := [60312344656417, 249799124940, 10175303, 0, 0, 0, 0, 0]
def w15cc_8 : List ℤ := [20968381899334, 1075947852844, 703587, 0, 0, 0, 0, 0]
def w15cc_9 : List ℤ := [34784156480789, (-138476521), 344126, 0, 0, 0, 0, 0]
def w15cc_10 : List ℤ := [34702814943280, 1469778267150, 1589907, 0, 0, 0, 0, 0]
def w15cc_11 : List ℤ := [80314721319892, 1769729190247, 1000013, 0, 0, 0, 0, 0]
def w15cc_12 : List ℤ := [70951552890623, 199503692291, 3641974, 0, 0, 0, 0, 0]
def w15cc_13 : List ℤ := [62014014977861, 847481830, 1328683, 0, 0, 0, 0, 0]
def w15cc_14 : List ℤ := [2601460194170, 8581486970108, 4999632, 0, 0, 0, 0, 0]
def w15cc_15 : List ℤ := [55255733367162, 9265881039, 101685, 0, 0, 0, 0, 0]
def w15cc_16 : List ℤ := [69178901129064, 571399025755, 123790899, 0, 0, 0, 0, 0]
def w15cc_17 : List ℤ := [77954816856345, 273563879533, 2175284, 0, 0, 0, 0, 0]
def w15cc_18 : List ℤ := [84850367358108, 261797687366, 2220553, 0, 0, 0, 0, 0]
def w15ccT : RowTree := .node (.node (.node (.node (.node (.leaf w15cc_0) (.leaf w15cc_16)) (.leaf w15cc_8)) (.node (.leaf w15cc_4) (.leaf w15cc_12))) (.node (.node (.node (.leaf w15cc_2) (.leaf w15cc_18)) (.leaf w15cc_10)) (.node (.leaf w15cc_6) (.leaf w15cc_14)))) (.node (.node (.node (.node (.leaf w15cc_1) (.leaf w15cc_17)) (.leaf w15cc_9)) (.node (.leaf w15cc_5) (.leaf w15cc_13))) (.node (.node (.leaf w15cc_3) (.leaf w15cc_11)) (.node (.leaf w15cc_7) (.leaf w15cc_15))))
def w15far_0 : List ℤ := [22]
def w15far_1 : List ℤ := [20]
def w15far_2 : List ℤ := [18]
def w15far_3 : List ℤ := [16]
def w15far_4 : List ℤ := [14]
def w15far_5 : List ℤ := [12]
def w15far_6 : List ℤ := [10]
def w15far_7 : List ℤ := [8]
def w15far_8 : List ℤ := [8]
def w15far_9 : List ℤ := [8]
def w15far_10 : List ℤ := [8]
def w15far_11 : List ℤ := [8]
def w15far_12 : List ℤ := [10]
def w15far_13 : List ℤ := [12]
def w15far_14 : List ℤ := [14]
def w15far_15 : List ℤ := [16]
def w15far_16 : List ℤ := [18]
def w15far_17 : List ℤ := [20]
def w15far_18 : List ℤ := [22]
def w15farT : RowTree := .node (.node (.node (.node (.node (.leaf w15far_0) (.leaf w15far_16)) (.leaf w15far_8)) (.node (.leaf w15far_4) (.leaf w15far_12))) (.node (.node (.node (.leaf w15far_2) (.leaf w15far_18)) (.leaf w15far_10)) (.node (.leaf w15far_6) (.leaf w15far_14)))) (.node (.node (.node (.node (.leaf w15far_1) (.leaf w15far_17)) (.leaf w15far_9)) (.node (.leaf w15far_5) (.leaf w15far_13))) (.node (.node (.leaf w15far_3) (.leaf w15far_11)) (.node (.leaf w15far_7) (.leaf w15far_15))))
def w15Sigma : ℤ := 77460651467801079865671
def w15Mu : ℤ := 10030852369159579469109
def w15C (k i : ℕ) : ℤ := w15ccT.get2 i (i - k)
def w15Wt : List ℕ := [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 256, 64, 64, 64, 64]
def w15wt (i : ℕ) : ℕ := w15Wt.getD i 1
theorem w15_check : gramBandCheck 19 (64 + 2 * 8) 48 8 8 (scaleBand w15wt w15mbT.get2)
    (scaleBand w15wt w15rbT.get2) (scaleFar w15wt 256 (fun i => w15farT.get2 i 0)) w15Sigma w15C w15Mu = true := by decide +kernel
theorem w15_wt : ∀ i < 19, 0 < w15wt i ∧ w15wt i ≤ 256 := by decide +kernel
theorem w15_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 19, ∀ j < 19, near 8 i j → |W i j - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 19, ∑ j ∈ (range 19).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w15farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w15Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 19, x i ^ 2 ≤ qform 19 W x :=
  gramBand_scaled w15wt 256 (fun i hi => (w15_wt i hi).1) (fun i hi => (w15_wt i hi).2) (by decide)
    (by decide) (by decide) w15_check W hWs hnear hfar x

def w16mb_0 : List ℤ := [10186595801660388930, 236749525111991187, 711429700718, 0, 0, 0, 0, 0]
def w16mb_1 : List ℤ := [26446222507826277850, 590261359395907, 628953587953, 94, 0, 0, 0, 0]
def w16mb_2 : List ℤ := [22620978929654165485, 116863763320758047, 786752702299, 81, 0, 0, 0, 0]
def w16mb_3 : List ℤ := [27066033788818918230, 93915525261056660, 588421035359, 0, 0, 0, 0, 0]
def w16mb_4 : List ℤ := [19461288552054003758, 66154232376012318, 0, 0, 0, 0, 0, 0]
def w16mb_5 : List ℤ := [23709073902821502751, 0, 0, 0, 0, 0, 0, 0]
def w16mbT : RowTree := .node (.node (.node (.leaf w16mb_0) (.leaf w16mb_4)) (.leaf w16mb_2)) (.node (.node (.leaf w16mb_1) (.leaf w16mb_5)) (.leaf w16mb_3))
def w16rb_0 : List ℤ := [1022862345405202433, 13026863106490369, 27441770017, 11, 2, 2, 0, 0]
def w16rb_1 : List ℤ := [1022862347552686081, 13154998607151105, 28532510849, 12, 2, 0, 0, 0]
def w16rb_2 : List ℤ := [1022862345405202433, 13283233378598913, 29656313057, 13, 0, 0, 0, 0]
def w16rb_3 : List ℤ := [1022862347552686081, 13411563427856385, 30813843393, 0, 0, 0, 0, 0]
def w16rb_4 : List ℤ := [1022862347552686081, 13539984829054977, 0, 0, 0, 0, 0, 0]
def w16rb_5 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w16rbT : RowTree := .node (.node (.node (.leaf w16rb_0) (.leaf w16rb_4)) (.leaf w16rb_2)) (.node (.node (.leaf w16rb_1) (.leaf w16rb_5)) (.leaf w16rb_3))
def w16cc_0 : List ℤ := [20304957565617]
def w16cc_1 : List ℤ := [190429049608587, 42057687153055]
def w16cc_2 : List ℤ := [162636471162097, 9362139539, 126382884]
def w16cc_3 : List ℤ := [199777282099849, 2176801236295, 10005580, 0]
def w16cc_4 : List ℤ := [129904071044021, 1424124943536, 14654707, 0, 0]
def w16cc_5 : List ℤ := [172579235473664, 1542736290625, 8922754, 0, 0, 0]
def w16ccT : RowTree := .node (.node (.node (.leaf w16cc_0) (.leaf w16cc_4)) (.leaf w16cc_2)) (.node (.node (.leaf w16cc_1) (.leaf w16cc_5)) (.leaf w16cc_3))
def w16far_0 : List ℤ := [0]
def w16far_1 : List ℤ := [0]
def w16far_2 : List ℤ := [0]
def w16far_3 : List ℤ := [0]
def w16far_4 : List ℤ := [0]
def w16far_5 : List ℤ := [0]
def w16farT : RowTree := .node (.node (.node (.leaf w16far_0) (.leaf w16far_4)) (.leaf w16far_2)) (.node (.node (.leaf w16far_1) (.leaf w16far_5)) (.leaf w16far_3))
def w16Sigma : ℤ := 661297676452038090560133
def w16Mu : ℤ := 593546369727779433072892
def w16C (k i : ℕ) : ℤ := w16ccT.get2 i (i - k)
def w16Wt : List ℕ := [256, 215, 215, 215, 215, 215]
def w16wt (i : ℕ) : ℕ := w16Wt.getD i 1
theorem w16_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w16wt w16mbT.get2)
    (scaleBand w16wt w16rbT.get2) (scaleFar w16wt 256 (fun i => w16farT.get2 i 0)) w16Sigma w16C w16Mu = true := by decide +kernel
theorem w16_wt : ∀ i < 6, 0 < w16wt i ∧ w16wt i ≤ 256 := by decide +kernel
theorem w16_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w16farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w16wt 256 (fun i hi => (w16_wt i hi).1) (fun i hi => (w16_wt i hi).2) (by decide)
    (by decide) (by decide) w16_check W hWs hnear hfar x

def w17mb_0 : List ℤ := [8494716782724658863, 54466219983750692, 962436339749, 78, 0, 0, 0, 0]
def w17mb_1 : List ℤ := [26445296012625937866, 58349828598406562, 980624873897, 0, 0, 0, 0, 0]
def w17mb_2 : List ℤ := [25982183645385309396, 643674525030168, 853848950089, 139, 0, 0, 0, 0]
def w17mb_3 : List ℤ := [21947768339912400323, 87335937944341347, 1328797770308, 52, 0, 0, 0, 0]
def w17mb_4 : List ℤ := [32902198023428221039, 30831597282916947, 1509465283121, 26, 0, 0, 0, 0]
def w17mb_5 : List ℤ := [36045649263251819433, 14135298946845739, 865934907656, 0, 0, 0, 0, 0]
def w17mb_6 : List ℤ := [20017761864956276111, 197726443788775441, 0, 0, 0, 0, 0, 0]
def w17mb_7 : List ℤ := [21895540818119525436, 0, 0, 0, 0, 0, 0, 0]
def w17mbT : RowTree := .node (.node (.node (.leaf w17mb_0) (.leaf w17mb_4)) (.node (.leaf w17mb_2) (.leaf w17mb_6))) (.node (.node (.leaf w17mb_1) (.leaf w17mb_5)) (.node (.leaf w17mb_3) (.leaf w17mb_7)))
def w17rb_0 : List ℤ := [1022862345405202433, 14054507918917633, 37131134593, 21, 2, 2, 2, 2]
def w17rb_1 : List ℤ := [1022862347552686081, 14183329674821633, 38505338753, 23, 2, 2, 2, 0]
def w17rb_2 : List ℤ := [1022862347552686081, 14312220703850497, 39918088641, 24, 2, 2, 0, 0]
def w17rb_3 : List ℤ := [1022862345405202433, 14441177566674945, 41370092801, 26, 2, 0, 0, 0]
def w17rb_4 : List ℤ := [1022862347552686081, 14570196823965697, 42862065153, 28, 0, 0, 0, 0]
def w17rb_5 : List ℤ := [1022862347552686081, 14699275204165633, 44394724161, 0, 0, 0, 0, 0]
def w17rb_6 : List ℤ := [1022862345405202433, 14828409435717633, 0, 0, 0, 0, 0, 0]
def w17rb_7 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w17rbT : RowTree := .node (.node (.node (.leaf w17rb_0) (.leaf w17rb_4)) (.node (.leaf w17rb_2) (.leaf w17rb_6))) (.node (.node (.leaf w17rb_1) (.leaf w17rb_5)) (.node (.leaf w17rb_3) (.leaf w17rb_7)))
def w17cc_0 : List ℤ := [17935792422182]
def w17cc_1 : List ℤ := [150656665321923, 9221575739223]
def w17cc_2 : List ℤ := [147646243442002, 831539924039, 162948330]
def w17cc_3 : List ℤ := [114619199515945, 9360032312, 13974994, 0]
def w17cc_4 : List ℤ := [191451727544950, 1635960063913, 12416401, 0, 0]
def w17cc_5 : List ℤ := [208338269933206, 345759043694, 24890785, 0, 0, 0]
def w17cc_6 : List ℤ := [94826712910690, 145670946140, 16927816, 0, 0, 0, 0]
def w17cc_7 : List ℤ := [114172161706722, 4476835514819, 8923871, 0, 0, 0, 0, 0]
def w17ccT : RowTree := .node (.node (.node (.leaf w17cc_0) (.leaf w17cc_4)) (.node (.leaf w17cc_2) (.leaf w17cc_6))) (.node (.node (.leaf w17cc_1) (.leaf w17cc_5)) (.node (.leaf w17cc_3) (.leaf w17cc_7)))
def w17far_0 : List ℤ := [0]
def w17far_1 : List ℤ := [0]
def w17far_2 : List ℤ := [0]
def w17far_3 : List ℤ := [0]
def w17far_4 : List ℤ := [0]
def w17far_5 : List ℤ := [0]
def w17far_6 : List ℤ := [0]
def w17far_7 : List ℤ := [0]
def w17farT : RowTree := .node (.node (.node (.leaf w17far_0) (.leaf w17far_4)) (.node (.leaf w17far_2) (.leaf w17far_6))) (.node (.node (.leaf w17far_1) (.leaf w17far_5)) (.node (.leaf w17far_3) (.leaf w17far_7)))
def w17Sigma : ℤ := 551801118786211326400788
def w17Mu : ℤ := 484115580718292815168958
def w17C (k i : ℕ) : ℤ := w17ccT.get2 i (i - k)
def w17Wt : List ℕ := [256, 181, 181, 181, 181, 181, 181, 181]
def w17wt (i : ℕ) : ℕ := w17Wt.getD i 1
theorem w17_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w17wt w17mbT.get2)
    (scaleBand w17wt w17rbT.get2) (scaleFar w17wt 256 (fun i => w17farT.get2 i 0)) w17Sigma w17C w17Mu = true := by decide +kernel
theorem w17_wt : ∀ i < 8, 0 < w17wt i ∧ w17wt i ≤ 256 := by decide +kernel
theorem w17_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w17farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w17Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w17wt 256 (fun i hi => (w17_wt i hi).1) (fun i hi => (w17_wt i hi).2) (by decide)
    (by decide) (by decide) w17_check W hWs hnear hfar x

def w18mb_0 : List ℤ := [37273904032960724584, 8408249544267231, 527496357310, 1954, 0, 0, 0, 0]
def w18mb_1 : List ℤ := [10287678757142455534, 712179258964866304, 138111749314, 35, 0, 0, 0, 0]
def w18mb_2 : List ℤ := [2575560310021356498, 12241189626174426, 2016265392612, 117, 0, 0, 0, 0]
def w18mb_3 : List ℤ := [36603099575843188521, 37797667254207672, 1866192257069, 55, 0, 0, 0, 0]
def w18mb_4 : List ℤ := [32748172553960203441, 16750803663066609, 2133839244240, 19, 0, 0, 0, 0]
def w18mb_5 : List ℤ := [36273449971721520549, 5285735901513008, 795567518114, 786, 0, 0, 0, 0]
def w18mb_6 : List ℤ := [13152429310579478148, 204823027799774685, 891518565916, 1156, 0, 0, 0, 0]
def w18mb_7 : List ℤ := [14269846244457581472, 284287157792664073, 1505086130194, 1098, 0, 0, 0, 0]
def w18mb_8 : List ℤ := [23183706162968892695, 255786761189937303, 710318214115, 0, 0, 0, 0, 0]
def w18mb_9 : List ℤ := [10582975210427618221, 148110202073873745, 0, 0, 0, 0, 0, 0]
def w18mb_10 : List ℤ := [17865547140377430090, 0, 0, 0, 0, 0, 0, 0]
def w18mbT : RowTree := .node (.node (.node (.node (.leaf w18mb_0) (.leaf w18mb_8)) (.leaf w18mb_4)) (.node (.node (.leaf w18mb_2) (.leaf w18mb_10)) (.leaf w18mb_6))) (.node (.node (.node (.leaf w18mb_1) (.leaf w18mb_9)) (.leaf w18mb_5)) (.node (.leaf w18mb_3) (.leaf w18mb_7)))
def w18rb_0 : List ℤ := [1022862347552686081, 15345441306574849, 52693802177, 44, 2, 2, 2, 2]
def w18rb_1 : List ℤ := [1022862347552686081, 15474807751573505, 54485934913, 47, 2, 2, 2, 2]
def w18rb_2 : List ℤ := [1022862345405202433, 15604211592986625, 56323914369, 51, 2, 2, 2, 2]
def w18rb_3 : List ℤ := [1022862347552686081, 15733650012241921, 58208495169, 55, 2, 2, 2, 2]
def w18rb_4 : List ℤ := [1022862345405202433, 15863120173989889, 60140436545, 59, 2, 2, 2, 0]
def w18rb_5 : List ℤ := [1022862347552686081, 15992619326767105, 62120501377, 63, 2, 2, 0, 0]
def w18rb_6 : List ℤ := [1022862345405202433, 16122144735887361, 64149456897, 67, 2, 0, 0, 0]
def w18rb_7 : List ℤ := [1022862347552686081, 16251693666664449, 66228074241, 72, 0, 0, 0, 0]
def w18rb_8 : List ℤ := [1022862345405202433, 16381263568961537, 68357128193, 0, 0, 0, 0, 0]
def w18rb_9 : List ℤ := [1022862345405202433, 16510851825532929, 0, 0, 0, 0, 0, 0]
def w18rb_10 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w18rbT : RowTree := .node (.node (.node (.node (.leaf w18rb_0) (.leaf w18rb_8)) (.leaf w18rb_4)) (.node (.node (.leaf w18rb_2) (.leaf w18rb_10)) (.leaf w18rb_6))) (.node (.node (.node (.leaf w18rb_1) (.leaf w18rb_9)) (.leaf w18rb_5)) (.node (.leaf w18rb_3) (.leaf w18rb_7)))
def w18cc_0 : List ℤ := [386572742229714]
def w18cc_1 : List ℤ := [182940038003990, 93418787370]
def w18cc_2 : List ℤ := [7943195077714, 16720159561405, 5860681]
def w18cc_3 : List ℤ := [382681204674286, 6618930339597, 3242513, 0]
def w18cc_4 : List ℤ := [360458925824459, 424197809244, 1090215441, 0, 0]
def w18cc_5 : List ℤ := [380881367676622, 199590410656, 20944940, 0, 0, 0]
def w18cc_6 : List ℤ := [213928755494326, 59604012389, 25425282, 0, 0, 0, 0]
def w18cc_7 : List ℤ := [224826071899216, 4112155017685, 8971131, 0, 0, 0, 0, 0]
def w18cc_8 : List ℤ := [298023156576369, 5430882466058, 17898683, 0, 0, 0, 0, 0]
def w18cc_9 : List ℤ := [186313895271218, 3686276028111, 28752429, 0, 0, 0, 0, 0]
def w18cc_10 : List ℤ := [257028333290148, 3414283381546, 10236767, 0, 0, 0, 0, 0]
def w18ccT : RowTree := .node (.node (.node (.node (.leaf w18cc_0) (.leaf w18cc_8)) (.leaf w18cc_4)) (.node (.node (.leaf w18cc_2) (.leaf w18cc_10)) (.leaf w18cc_6))) (.node (.node (.node (.leaf w18cc_1) (.leaf w18cc_9)) (.leaf w18cc_5)) (.node (.leaf w18cc_3) (.leaf w18cc_7)))
def w18far_0 : List ℤ := [6]
def w18far_1 : List ℤ := [4]
def w18far_2 : List ℤ := [2]
def w18far_3 : List ℤ := [0]
def w18far_4 : List ℤ := [0]
def w18far_5 : List ℤ := [0]
def w18far_6 : List ℤ := [0]
def w18far_7 : List ℤ := [0]
def w18far_8 : List ℤ := [2]
def w18far_9 : List ℤ := [4]
def w18far_10 : List ℤ := [6]
def w18farT : RowTree := .node (.node (.node (.node (.leaf w18far_0) (.leaf w18far_8)) (.leaf w18far_4)) (.node (.node (.leaf w18far_2) (.leaf w18far_10)) (.leaf w18far_6))) (.node (.node (.node (.leaf w18far_1) (.leaf w18far_9)) (.leaf w18far_5)) (.node (.leaf w18far_3) (.leaf w18far_7)))
def w18Sigma : ℤ := 2497592061076947078
def w18Mu : ℤ := 1441837534048965968
def w18C (k i : ℕ) : ℤ := w18ccT.get2 i (i - k)
theorem w18_check : gramBandCheck 11 64 48 8 8 w18mbT.get2 w18rbT.get2 (fun i => w18farT.get2 i 0) w18Sigma w18C w18Mu = true := by
  decide +kernel
theorem w18_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 11, ∀ j < 11, near 8 i j → |W i j - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w18farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w18Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 11, x i ^ 2 ≤ qform 11 W x :=
  (gramBand_blocks (by decide) (by decide) w18_check W hWs hnear hfar).2 x

def w19mb_0 : List ℤ := [19484338049231801559, 336309313933034, 1274913477910, 2503, 0, 0, 0, 0]
def w19mb_1 : List ℤ := [16399779652989896252, 399482465823359384, 1068438168953, 1323, 0, 0, 0, 0]
def w19mb_2 : List ℤ := [13239660456303281157, 200250704606816505, 1234424053751, 7, 0, 0, 0, 0]
def w19mb_3 : List ℤ := [14848031682439886298, 1109040611829521, 2398019389953, 511, 0, 0, 0, 0]
def w19mb_4 : List ℤ := [28150726501621842536, 67446709111719243, 415404383874, 3678, 0, 0, 0, 0]
def w19mb_5 : List ℤ := [4750239080855018451, 460473782846267442, 3286272829558, 381, 0, 0, 0, 0]
def w19mb_6 : List ℤ := [36319096471275521924, 45292286247043571, 3295542702921, 5681, 0, 0, 0, 0]
def w19mb_7 : List ℤ := [35333615263213366822, 636124653093984875, 113362810774, 5, 0, 0, 0, 0]
def w19mb_8 : List ℤ := [1173850421720253225, 551731251484122, 2380542061002, 1088, 0, 0, 0, 0]
def w19mb_9 : List ℤ := [24168405384837581135, 107632933946991196, 3465860320826, 376, 0, 0, 0, 0]
def w19mb_10 : List ℤ := [34153171310568430475, 35068407704043046, 3158931590094, 696, 0, 0, 0, 0]
def w19mb_11 : List ℤ := [30277977069483818040, 61436407137223146, 3560881519022, 834, 0, 0, 0, 0]
def w19mb_12 : List ℤ := [33171382171639230538, 70133258947437990, 3858290021282, 0, 0, 0, 0, 0]
def w19mb_13 : List ℤ := [34885012891084037167, 6229854199755517, 0, 0, 0, 0, 0, 0]
def w19mb_14 : List ℤ := [33013501829592197507, 0, 0, 0, 0, 0, 0, 0]
def w19mbT : RowTree := .node (.node (.node (.node (.leaf w19mb_0) (.leaf w19mb_8)) (.node (.leaf w19mb_4) (.leaf w19mb_12))) (.node (.node (.leaf w19mb_2) (.leaf w19mb_10)) (.node (.leaf w19mb_6) (.leaf w19mb_14)))) (.node (.node (.node (.leaf w19mb_1) (.leaf w19mb_9)) (.node (.leaf w19mb_5) (.leaf w19mb_13))) (.node (.node (.leaf w19mb_3) (.leaf w19mb_11)) (.leaf w19mb_7)))
def w19rb_0 : List ℤ := [1022862347552686081, 17029338599784449, 79786337793, 109, 2, 2, 2, 2]
def w19rb_1 : List ℤ := [1022862347552686081, 17158981650743297, 82234496001, 117, 2, 2, 2, 2]
def w19rb_2 : List ℤ := [1022862345405202433, 17288628526907393, 84738618625, 125, 2, 2, 2, 2]
def w19rb_3 : List ℤ := [1022862347552686081, 17418276946575361, 87299509377, 133, 2, 2, 2, 2]
def w19rb_4 : List ℤ := [1022862345405202433, 17547924762263553, 89917974913, 142, 2, 2, 2, 2]
def w19rb_5 : List ℤ := [1022862345405202433, 17677569725825025, 92594825345, 152, 2, 2, 2, 2]
def w19rb_6 : List ℤ := [1022862347552686081, 17807209689776129, 95330873601, 162, 2, 2, 2, 2]
def w19rb_7 : List ℤ := [1022862347552686081, 17936842573742081, 98126935425, 173, 2, 2, 2, 2]
def w19rb_8 : List ℤ := [1022862345405202433, 18066466297348097, 100983830401, 184, 2, 2, 2, 0]
def w19rb_9 : List ℤ := [1022862347552686081, 18196078746664961, 103902379905, 196, 2, 2, 0, 0]
def w19rb_10 : List ℤ := [1022862345405202433, 18325678009090049, 106883409025, 209, 2, 0, 0, 0]
def w19rb_11 : List ℤ := [1022862347552686081, 18455262104911873, 109927745153, 222, 0, 0, 0, 0]
def w19rb_12 : List ℤ := [1022862345405202433, 18584829054418945, 113036218113, 0, 0, 0, 0, 0]
def w19rb_13 : List ℤ := [1022862347552686081, 18714377045671937, 0, 0, 0, 0, 0, 0]
def w19rb_14 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w19rbT : RowTree := .node (.node (.node (.node (.leaf w19rb_0) (.leaf w19rb_8)) (.node (.leaf w19rb_4) (.leaf w19rb_12))) (.node (.node (.leaf w19rb_2) (.leaf w19rb_10)) (.node (.leaf w19rb_6) (.leaf w19rb_14)))) (.node (.node (.node (.leaf w19rb_1) (.leaf w19rb_9)) (.node (.leaf w19rb_5) (.leaf w19rb_13))) (.node (.node (.leaf w19rb_3) (.leaf w19rb_11)) (.leaf w19rb_7)))
def w19cc_0 : List ℤ := [66339490268674]
def w19cc_1 : List ℤ := [59735391920374, 1360838675]
def w19cc_2 : List ℤ := [52122324854467, 1795171244766, 5158797]
def w19cc_3 : List ℤ := [56129938901314, 1031312028702, 4801286, 0]
def w19cc_4 : List ℤ := [81990724854402, 5303751825, 6357414, 0, 0]
def w19cc_5 : List ℤ := [20996192825591, 220818733917, 11468272, 0, 0, 0]
def w19cc_6 : List ℤ := [94235669607790, 5887138235052, 1360023, 0, 0, 0, 0]
def w19cc_7 : List ℤ := [92929817090307, 129014928374, 42014862, 0, 0, 0, 0, 0]
def w19cc_8 : List ℤ := [2364864140360, 7349994456529, 37550134, 0, 0, 0, 0, 0]
def w19cc_9 : List ℤ := [75090099340146, 250506785317, 327458, 0, 0, 0, 0, 0]
def w19cc_10 : List ℤ := [91286265649169, 384767435331, 1080860220, 0, 0, 0, 0, 0]
def w19cc_11 : List ℤ := [85399125763511, 103121747604, 12389913, 0, 0, 0, 0, 0]
def w19cc_12 : List ℤ := [89830991167379, 193113323579, 9289122, 0, 0, 0, 0, 0]
def w19cc_13 : List ℤ := [92355454968606, 209574122919, 11192935, 0, 0, 0, 0, 0]
def w19cc_14 : List ℤ := [89622444496336, 18107336889, 11529449, 0, 0, 0, 0, 0]
def w19ccT : RowTree := .node (.node (.node (.node (.leaf w19cc_0) (.leaf w19cc_8)) (.node (.leaf w19cc_4) (.leaf w19cc_12))) (.node (.node (.leaf w19cc_2) (.leaf w19cc_10)) (.node (.leaf w19cc_6) (.leaf w19cc_14)))) (.node (.node (.node (.leaf w19cc_1) (.leaf w19cc_9)) (.node (.leaf w19cc_5) (.leaf w19cc_13))) (.node (.node (.leaf w19cc_3) (.leaf w19cc_11)) (.leaf w19cc_7)))
def w19far_0 : List ℤ := [14]
def w19far_1 : List ℤ := [12]
def w19far_2 : List ℤ := [10]
def w19far_3 : List ℤ := [8]
def w19far_4 : List ℤ := [6]
def w19far_5 : List ℤ := [4]
def w19far_6 : List ℤ := [2]
def w19far_7 : List ℤ := [0]
def w19far_8 : List ℤ := [2]
def w19far_9 : List ℤ := [4]
def w19far_10 : List ℤ := [6]
def w19far_11 : List ℤ := [8]
def w19far_12 : List ℤ := [10]
def w19far_13 : List ℤ := [12]
def w19far_14 : List ℤ := [14]
def w19farT : RowTree := .node (.node (.node (.node (.leaf w19far_0) (.leaf w19far_8)) (.node (.leaf w19far_4) (.leaf w19far_12))) (.node (.node (.leaf w19far_2) (.leaf w19far_10)) (.node (.leaf w19far_6) (.leaf w19far_14)))) (.node (.node (.node (.leaf w19far_1) (.leaf w19far_9)) (.node (.leaf w19far_5) (.leaf w19far_13))) (.node (.node (.leaf w19far_3) (.leaf w19far_11)) (.leaf w19far_7)))
def w19Sigma : ℤ := 76019808513939271496499
def w19Mu : ℤ := 8395620416498327578094
def w19C (k i : ℕ) : ℤ := w19ccT.get2 i (i - k)
def w19Wt : List ℕ := [64, 64, 64, 64, 64, 64, 64, 64, 256, 64, 64, 64, 64, 64, 64]
def w19wt (i : ℕ) : ℕ := w19Wt.getD i 1
theorem w19_check : gramBandCheck 15 (64 + 2 * 8) 48 8 8 (scaleBand w19wt w19mbT.get2)
    (scaleBand w19wt w19rbT.get2) (scaleFar w19wt 256 (fun i => w19farT.get2 i 0)) w19Sigma w19C w19Mu = true := by decide +kernel
theorem w19_wt : ∀ i < 15, 0 < w19wt i ∧ w19wt i ≤ 256 := by decide +kernel
theorem w19_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 15, ∀ j < 15, near 8 i j → |W i j - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 15, ∑ j ∈ (range 15).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w19farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w19Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 15, x i ^ 2 ≤ qform 15 W x :=
  gramBand_scaled w19wt 256 (fun i hi => (w19_wt i hi).1) (fun i hi => (w19_wt i hi).2) (by decide)
    (by decide) (by decide) w19_check W hWs hnear hfar x

def w20mb_0 : List ℤ := [5576243193724990028, 554707822639818727, 3569966819329, 2087, 0, 0, 0, 0]
def w20mb_1 : List ℤ := [28132670755145208052, 127745985431782712, 3010727809909, 684, 0, 0, 0, 0]
def w20mb_2 : List ℤ := [23087652419296173137, 39828343666606385, 4531468561650, 2273, 0, 0, 0, 0]
def w20mb_3 : List ℤ := [33883607874639752832, 125050553574884821, 3281923363691, 13, 0, 0, 0, 0]
def w20mb_4 : List ℤ := [23872632700111789918, 693983889004679, 1645573677046, 7723, 0, 0, 0, 0]
def w20mb_5 : List ℤ := [11727084190986968577, 378320246192419227, 4367163466584, 42, 0, 0, 0, 0]
def w20mb_6 : List ℤ := [30172357263206164188, 1970846236287259, 659205130994, 12663, 0, 0, 0, 0]
def w20mb_7 : List ℤ := [4465750237911600058, 559399195153789205, 5610372116497, 15960, 0, 0, 0, 0]
def w20mb_8 : List ℤ := [36880426738031102530, 673145187881615646, 387925448458, 6129, 0, 0, 0, 0]
def w20mb_9 : List ℤ := [2472158618703516400, 246925212954231657, 2477052249832, 4, 0, 0, 0, 0]
def w20mb_10 : List ℤ := [15425942950630397337, 168574328238369, 1534236841190, 10823, 0, 0, 0, 0]
def w20mb_11 : List ℤ := [9379735431892279217, 389648524303121054, 2244878921400, 9436, 0, 0, 0, 0]
def w20mb_12 : List ℤ := [13378247299423127933, 323392422840473710, 6196755156394, 4247, 0, 0, 0, 0]
def w20mb_13 : List ℤ := [35891172312555720641, 140160107985399141, 4267285064884, 340, 0, 0, 0, 0]
def w20mb_14 : List ℤ := [24077240901874493775, 10736703794888376, 6603074705225, 4424, 0, 0, 0, 0]
def w20mb_15 : List ℤ := [36441264685054596122, 132069066490525292, 4958750584441, 0, 0, 0, 0, 0]
def w20mb_16 : List ℤ := [26652232611307139542, 168405413896927950, 0, 0, 0, 0, 0, 0]
def w20mb_17 : List ℤ := [21563444942801295800, 0, 0, 0, 0, 0, 0, 0]
def w20mbT : RowTree := .node (.node (.node (.node (.node (.leaf w20mb_0) (.leaf w20mb_16)) (.leaf w20mb_8)) (.node (.leaf w20mb_4) (.leaf w20mb_12))) (.node (.node (.leaf w20mb_2) (.leaf w20mb_10)) (.node (.leaf w20mb_6) (.leaf w20mb_14)))) (.node (.node (.node (.node (.leaf w20mb_1) (.leaf w20mb_17)) (.leaf w20mb_9)) (.node (.leaf w20mb_5) (.leaf w20mb_13))) (.node (.node (.leaf w20mb_3) (.leaf w20mb_11)) (.node (.leaf w20mb_7) (.leaf w20mb_15))))
def w20rb_0 : List ℤ := [1022862345405202433, 19232342316941313, 129569874433, 321, 2, 2, 2, 2]
def w20rb_1 : List ℤ := [1022862345405202433, 19361768102952961, 133080744705, 340, 2, 2, 2, 2]
def w20rb_2 : List ℤ := [1022862347552686081, 19491164226846721, 136661632769, 361, 2, 2, 2, 2]
def w20rb_3 : List ℤ := [1022862345405202433, 19620529010900993, 140313387777, 383, 2, 2, 2, 2]
def w20rb_4 : List ℤ := [1022862345405202433, 19749860844503041, 144036860417, 406, 2, 2, 2, 2]
def w20rb_5 : List ℤ := [1022862347552686081, 19879158117040129, 147832904193, 430, 2, 2, 2, 2]
def w20rb_6 : List ℤ := [1022862345405202433, 20008419184345089, 151702374401, 456, 2, 2, 2, 2]
def w20rb_7 : List ℤ := [1022862345405202433, 20137642637131777, 155646128129, 483, 2, 2, 2, 2]
def w20rb_8 : List ℤ := [1022862347552686081, 20266826831233025, 159665024769, 511, 2, 2, 2, 2]
def w20rb_9 : List ℤ := [1022862345405202433, 20395970323808257, 163759924481, 541, 2, 2, 2, 2]
def w20rb_10 : List ℤ := [1022862347552686081, 20525071604908033, 167931689473, 572, 2, 2, 2, 2]
def w20rb_11 : List ℤ := [1022862345405202433, 20654129332355073, 172181185025, 605, 2, 2, 2, 0]
def w20rb_12 : List ℤ := [1022862345405202433, 20783141996199937, 176509275649, 640, 2, 2, 0, 0]
def w20rb_13 : List ℤ := [1022862347552686081, 20912108220710913, 180916828417, 676, 2, 0, 0, 0]
def w20rb_14 : List ℤ := [1022862347552686081, 21041026697265153, 185404712961, 714, 0, 0, 0, 0]
def w20rb_15 : List ℤ := [1022862347552686081, 21169896050130945, 189973798657, 0, 0, 0, 0, 0]
def w20rb_16 : List ℤ := [1022862347552686081, 21298714970685441, 0, 0, 0, 0, 0, 0]
def w20rb_17 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w20rbT : RowTree := .node (.node (.node (.node (.node (.leaf w20rb_0) (.leaf w20rb_16)) (.leaf w20rb_8)) (.node (.leaf w20rb_4) (.leaf w20rb_12))) (.node (.node (.leaf w20rb_2) (.leaf w20rb_10)) (.node (.leaf w20rb_6) (.leaf w20rb_14)))) (.node (.node (.node (.node (.leaf w20rb_1) (.leaf w20rb_17)) (.leaf w20rb_9)) (.node (.leaf w20rb_5) (.leaf w20rb_13))) (.node (.node (.leaf w20rb_3) (.leaf w20rb_11)) (.node (.leaf w20rb_7) (.leaf w20rb_15))))
def w20cc_0 : List ℤ := [61453229040390]
def w20cc_1 : List ℤ := [227570980780951, 19380128982822]
def w20cc_2 : List ℤ := [203298677320729, 1205212514097, 124725873]
def w20cc_3 : List ℤ := [253988695367392, 420624532888, 28404797, 0]
def w20cc_4 : List ℤ := [207400454441189, 1057081029791, 47856562, 0, 0]
def w20cc_5 : List ℤ := [130148820750357, 7184031321, 27742854, 0, 0, 0]
def w20cc_6 : List ℤ := [237700800308938, 6241032246244, 17035101, 0, 0, 0, 0]
def w20cc_7 : List ℤ := [36706133430114, 17799714190, 72043747, 0, 0, 0, 0, 0]
def w20cc_8 : List ℤ := [264297635367454, 32720526147988, 5954249, 0, 0, 0, 0, 0]
def w20cc_9 : List ℤ := [9107839270835, 7734116543809, 464142673, 0, 0, 0, 0, 0]
def w20cc_10 : List ℤ := [134467126719329, 82328183997087, 3151317, 1, 0, 0, 0, 0]
def w20cc_11 : List ℤ := [109066818237711, 2185960820, 825882532, 0, 0, 0, 0, 0]
def w20cc_12 : List ℤ := [142902367113164, 7670390461850, 24497026, 0, 0, 0, 0, 0]
def w20cc_13 : List ℤ := [262281471405213, 4858780565205, 44191359, 0, 0, 0, 0, 0]
def w20cc_14 : List ℤ := [208443045058151, 1147342918633, 93102640, 0, 0, 0, 0, 0]
def w20cc_15 : List ℤ := [264565909707926, 110591026260, 34931813, 0, 0, 0, 0, 0]
def w20cc_16 : List ℤ := [221305525619625, 1071776656856, 68013619, 0, 0, 0, 0, 0]
def w20cc_17 : List ℤ := [195177646051374, 1633807254091, 40241621, 0, 0, 0, 0, 0]
def w20ccT : RowTree := .node (.node (.node (.node (.node (.leaf w20cc_0) (.leaf w20cc_16)) (.leaf w20cc_8)) (.node (.leaf w20cc_4) (.leaf w20cc_12))) (.node (.node (.leaf w20cc_2) (.leaf w20cc_10)) (.node (.leaf w20cc_6) (.leaf w20cc_14)))) (.node (.node (.node (.node (.leaf w20cc_1) (.leaf w20cc_17)) (.leaf w20cc_9)) (.node (.leaf w20cc_5) (.leaf w20cc_13))) (.node (.node (.leaf w20cc_3) (.leaf w20cc_11)) (.node (.leaf w20cc_7) (.leaf w20cc_15))))
def w20far_0 : List ℤ := [20]
def w20far_1 : List ℤ := [18]
def w20far_2 : List ℤ := [16]
def w20far_3 : List ℤ := [14]
def w20far_4 : List ℤ := [12]
def w20far_5 : List ℤ := [10]
def w20far_6 : List ℤ := [8]
def w20far_7 : List ℤ := [6]
def w20far_8 : List ℤ := [6]
def w20far_9 : List ℤ := [6]
def w20far_10 : List ℤ := [6]
def w20far_11 : List ℤ := [8]
def w20far_12 : List ℤ := [10]
def w20far_13 : List ℤ := [12]
def w20far_14 : List ℤ := [14]
def w20far_15 : List ℤ := [16]
def w20far_16 : List ℤ := [18]
def w20far_17 : List ℤ := [20]
def w20farT : RowTree := .node (.node (.node (.node (.node (.leaf w20far_0) (.leaf w20far_16)) (.leaf w20far_8)) (.node (.leaf w20far_4) (.leaf w20far_12))) (.node (.node (.leaf w20far_2) (.leaf w20far_10)) (.node (.leaf w20far_6) (.leaf w20far_14)))) (.node (.node (.node (.node (.leaf w20far_1) (.leaf w20far_17)) (.leaf w20far_9)) (.node (.leaf w20far_5) (.leaf w20far_13))) (.node (.node (.leaf w20far_3) (.leaf w20far_11)) (.node (.leaf w20far_7) (.leaf w20far_15))))
def w20Sigma : ℤ := 159836900676637685480867
def w20Mu : ℤ := 90918427839180397231069
def w20C (k i : ℕ) : ℤ := w20ccT.get2 i (i - k)
def w20Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181]
def w20wt (i : ℕ) : ℕ := w20Wt.getD i 1
theorem w20_check : gramBandCheck 18 (64 + 2 * 8) 48 8 8 (scaleBand w20wt w20mbT.get2)
    (scaleBand w20wt w20rbT.get2) (scaleFar w20wt 256 (fun i => w20farT.get2 i 0)) w20Sigma w20C w20Mu = true := by decide +kernel
theorem w20_wt : ∀ i < 18, 0 < w20wt i ∧ w20wt i ≤ 256 := by decide +kernel
theorem w20_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 18, ∀ j < 18, near 8 i j → |W i j - (symm (bandUp 8 w20mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w20rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w20farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w20Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 18, x i ^ 2 ≤ qform 18 W x :=
  gramBand_scaled w20wt 256 (fun i hi => (w20_wt i hi).1) (fun i hi => (w20_wt i hi).2) (by decide)
    (by decide) (by decide) w20_check W hWs hnear hfar x

def w21mb_0 : List ℤ := [32474480858793206077, 346645099908116139, 3119862529934, 27923, 0, 0, 0, 0]
def w21mb_1 : List ℤ := [14865683225482842993, 624605213170553493, 905977147737, (-1), 0, 0, 0, 0]
def w21mb_2 : List ℤ := [4210183276108563012, (-10567195867703), 852092865640, 32362, 0, 0, 0, 0]
def w21mb_3 : List ℤ := [3902988890789470864, 655944821604296424, 7911619573090, 3283, 0, 0, 0, 0]
def w21mb_4 : List ℤ := [35275049646706316950, 63572475888199913, 8417229951503, 1096, 0, 0, 0, 0]
def w21mb_5 : List ℤ := [36644670116127180253, 20262113441294922, 8287000051042, 2300, 0, 0, 0, 0]
def w21mb_6 : List ℤ := [35292841164697314338, 40356096629903848, 6291586007488, 54642, 0, 0, 0, 0]
def w21mb_7 : List ℤ := [26224152883732015543, 924614043175857649, 393187883141, 4567, 0, 0, 0, 0]
def w21mb_8 : List ℤ := [1591246423749574285, 74561718747627176, 7913876775074, 225, 0, 0, 0, 0]
def w21mb_9 : List ℤ := [31441764463620185857, 3441362654926217, 3374320767999, 23748, 0, 0, 0, 0]
def w21mb_10 : List ℤ := [13163686512394664780, 349612170363283218, 1267183594492, 47018, 0, 0, 0, 0]
def w21mb_11 : List ℤ := [4840562006422345052, 664160440456677857, 9954356071143, 57664, 0, 0, 0, 0]
def w21mb_12 : List ℤ := [37041030071849499747, 782584684619574338, 690617308687, 1138, 0, 0, 0, 0]
def w21mb_13 : List ℤ := [2503053904565276457, 14942658126014593, 10308200254664, 10977, 0, 0, 0, 0]
def w21mb_14 : List ℤ := [36732119947354140803, 136981801326322745, 8120147220944, 188, 0, 0, 0, 0]
def w21mb_15 : List ℤ := [28270177366321951507, 2219307832943724, 3923107914482, 34405, 0, 0, 0, 0]
def w21mb_16 : List ℤ := [13424084858698274078, 390590389528831773, 10921308830636, 1282, 0, 0, 0, 0]
def w21mb_17 : List ℤ := [36467610628713241217, 13870813861284593, 6669434786382, 21437, 0, 0, 0, 0]
def w21mb_18 : List ℤ := [21851578516202864012, 223339809578045656, 11514231643536, 0, 0, 0, 0, 0]
def w21mb_19 : List ℤ := [36860045548481590213, 105799781374943832, 0, 0, 0, 0, 0, 0]
def w21mb_20 : List ℤ := [32021393052521729098, 0, 0, 0, 0, 0, 0, 0]
def w21mbT : RowTree := .node (.node (.node (.node (.node (.leaf w21mb_0) (.leaf w21mb_16)) (.leaf w21mb_8)) (.node (.node (.leaf w21mb_4) (.leaf w21mb_20)) (.leaf w21mb_12))) (.node (.node (.node (.leaf w21mb_2) (.leaf w21mb_18)) (.leaf w21mb_10)) (.node (.leaf w21mb_6) (.leaf w21mb_14)))) (.node (.node (.node (.node (.leaf w21mb_1) (.leaf w21mb_17)) (.leaf w21mb_9)) (.node (.leaf w21mb_5) (.leaf w21mb_13))) (.node (.node (.node (.leaf w21mb_3) (.leaf w21mb_19)) (.leaf w21mb_11)) (.node (.leaf w21mb_7) (.leaf w21mb_15))))
def w21rb_0 : List ℤ := [1022862345405202433, 21813460962639873, 214067787521, 985, 2, 2, 2, 2]
def w21rb_1 : List ℤ := [1022862347552686081, 21942008864047105, 219142422529, 1038, 2, 2, 2, 2]
def w21rb_2 : List ℤ := [1022862345405202433, 22070498951168001, 224304383489, 1094, 2, 2, 2, 2]
def w21rb_3 : List ℤ := [1022862345405202433, 22198930083151873, 229554550273, 1152, 2, 2, 2, 2]
def w21rb_4 : List ℤ := [1022862347552686081, 22327301052039169, 234893801729, 1213, 2, 2, 2, 2]
def w21rb_5 : List ℤ := [1022862347552686081, 22455610851196929, 240323019521, 1277, 2, 2, 2, 2]
def w21rb_6 : List ℤ := [1022862347552686081, 22583858339774465, 245843085313, 1343, 2, 2, 2, 2]
def w21rb_7 : List ℤ := [1022862347552686081, 22712042444029953, 251454880769, 1413, 2, 2, 2, 2]
def w21rb_8 : List ℤ := [1022862345405202433, 22840162123776001, 257159290369, 1486, 2, 2, 2, 2]
def w21rb_9 : List ℤ := [1022862345405202433, 22968216372379649, 262957196801, 1562, 2, 2, 2, 2]
def w21rb_10 : List ℤ := [1022862347552686081, 23096204116099073, 268849485313, 1642, 2, 2, 2, 2]
def w21rb_11 : List ℤ := [1022862345405202433, 23224124381855745, 274837040641, 1725, 2, 2, 2, 2]
def w21rb_12 : List ℤ := [1022862347552686081, 23351976263680001, 280920748033, 1811, 2, 2, 2, 2]
def w21rb_13 : List ℤ := [1022862345405202433, 23479758687830017, 287101492225, 1902, 2, 2, 2, 2]
def w21rb_14 : List ℤ := [1022862347552686081, 23607470815444993, 293380160513, 1997, 2, 2, 2, 0]
def w21rb_15 : List ℤ := [1022862345405202433, 23735111673446401, 299757638657, 2095, 2, 2, 0, 0]
def w21rb_16 : List ℤ := [1022862347552686081, 23862680422973441, 306234814465, 2198, 2, 0, 0, 0]
def w21rb_17 : List ℤ := [1022862347552686081, 23990176057393153, 312812573697, 2305, 0, 0, 0, 0]
def w21rb_18 : List ℤ := [1022862345405202433, 24117597804953601, 319491804673, 0, 0, 0, 0, 0]
def w21rb_19 : List ℤ := [1022862347552686081, 24244944793239553, 0, 0, 0, 0, 0, 0]
def w21rb_20 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w21rbT : RowTree := .node (.node (.node (.node (.node (.leaf w21rb_0) (.leaf w21rb_16)) (.leaf w21rb_8)) (.node (.node (.leaf w21rb_4) (.leaf w21rb_20)) (.leaf w21rb_12))) (.node (.node (.node (.leaf w21rb_2) (.leaf w21rb_18)) (.leaf w21rb_10)) (.node (.leaf w21rb_6) (.leaf w21rb_14)))) (.node (.node (.node (.node (.leaf w21rb_1) (.leaf w21rb_17)) (.leaf w21rb_9)) (.node (.leaf w21rb_5) (.leaf w21rb_13))) (.node (.node (.node (.leaf w21rb_3) (.leaf w21rb_19)) (.leaf w21rb_11)) (.node (.leaf w21rb_7) (.leaf w21rb_15))))
def w21cc_0 : List ℤ := [255640561629848]
def w21cc_1 : List ℤ := [165801037116578, 2911336349889]
def w21cc_2 : List ℤ := [67489730627139, 8088265850963, 26202503]
def w21cc_3 : List ℤ := [62929946391788, (-337576143), 11731866, 0]
def w21cc_4 : List ℤ := [266111608089862, 22379327222494, 27107303, 0, 0]
def w21cc_5 : List ℤ := [272499573055006, 512888741097, 269926246, 1, 0, 0]
def w21cc_6 : List ℤ := [267120372477948, 159645120487, 67911364, 0, 0, 0, 0]
def w21cc_7 : List ℤ := [227731767623760, 324368871390, 65293297, 0, 0, 0, 0, 0]
def w21cc_8 : List ℤ := [4730329460815, 12329212428442, 71523967, 0, 0, 0, 0, 0]
def w21cc_9 : List ℤ := [246519535805979, 47865533504542, 3706923, 0, 0, 0, 0, 0]
def w21cc_10 : List ℤ := [154399712901946, 28985597755, 5080381954, 0, 0, 0, 0, 0]
def w21cc_11 : List ℤ := [77104685483000, 4861576610181, 29388140, 0, 0, 0, 0, 0]
def w21cc_12 : List ℤ := [273425308447010, 18493933358271, 17620983, 0, 0, 0, 0, 0]
def w21cc_13 : List ℤ := [30186406730837, 6145091997561, 277184845, 1, 0, 0, 0, 0]
def w21cc_14 : List ℤ := [272833209363642, 1062803730517, 5422953, 2, 0, 0, 0, 0]
def w21cc_15 : List ℤ := [237211673467640, 1077957332283, 733176452, 0, 0, 0, 0, 0]
def w21cc_16 : List ℤ := [156189184717809, 20086871011, 63900426, 1, 0, 0, 0, 0]
def w21cc_17 : List ℤ := [271736470929406, 5369176433430, 35508414, 0, 0, 0, 0, 0]
def w21cc_18 : List ℤ := [206126159219031, 109592122559, 150127693, 0, 0, 0, 0, 0]
def w21cc_19 : List ℤ := [273323251453978, 2326323487876, 52696064, 0, 0, 0, 0, 0]
def w21cc_20 : List ℤ := [253719125339339, 831083650556, 119933065, 0, 0, 0, 0, 0]
def w21ccT : RowTree := .node (.node (.node (.node (.node (.leaf w21cc_0) (.leaf w21cc_16)) (.leaf w21cc_8)) (.node (.node (.leaf w21cc_4) (.leaf w21cc_20)) (.leaf w21cc_12))) (.node (.node (.node (.leaf w21cc_2) (.leaf w21cc_18)) (.leaf w21cc_10)) (.node (.leaf w21cc_6) (.leaf w21cc_14)))) (.node (.node (.node (.node (.leaf w21cc_1) (.leaf w21cc_17)) (.leaf w21cc_9)) (.node (.leaf w21cc_5) (.leaf w21cc_13))) (.node (.node (.node (.leaf w21cc_3) (.leaf w21cc_19)) (.leaf w21cc_11)) (.node (.leaf w21cc_7) (.leaf w21cc_15))))
def w21far_0 : List ℤ := [26]
def w21far_1 : List ℤ := [24]
def w21far_2 : List ℤ := [22]
def w21far_3 : List ℤ := [20]
def w21far_4 : List ℤ := [18]
def w21far_5 : List ℤ := [16]
def w21far_6 : List ℤ := [14]
def w21far_7 : List ℤ := [12]
def w21far_8 : List ℤ := [12]
def w21far_9 : List ℤ := [12]
def w21far_10 : List ℤ := [12]
def w21far_11 : List ℤ := [12]
def w21far_12 : List ℤ := [12]
def w21far_13 : List ℤ := [12]
def w21far_14 : List ℤ := [14]
def w21far_15 : List ℤ := [16]
def w21far_16 : List ℤ := [18]
def w21far_17 : List ℤ := [20]
def w21far_18 : List ℤ := [22]
def w21far_19 : List ℤ := [24]
def w21far_20 : List ℤ := [26]
def w21farT : RowTree := .node (.node (.node (.node (.node (.leaf w21far_0) (.leaf w21far_16)) (.leaf w21far_8)) (.node (.node (.leaf w21far_4) (.leaf w21far_20)) (.leaf w21far_12))) (.node (.node (.node (.leaf w21far_2) (.leaf w21far_18)) (.leaf w21far_10)) (.node (.leaf w21far_6) (.leaf w21far_14)))) (.node (.node (.node (.node (.leaf w21far_1) (.leaf w21far_17)) (.leaf w21far_9)) (.node (.leaf w21far_5) (.leaf w21far_13))) (.node (.node (.node (.leaf w21far_3) (.leaf w21far_19)) (.leaf w21far_11)) (.node (.leaf w21far_7) (.leaf w21far_15))))
def w21Sigma : ℤ := 101623014129070549213378
def w21Mu : ℤ := 32477977202615639896949
def w21C (k i : ℕ) : ℤ := w21ccT.get2 i (i - k)
def w21Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181]
def w21wt (i : ℕ) : ℕ := w21Wt.getD i 1
theorem w21_check : gramBandCheck 21 (64 + 2 * 8) 48 8 8 (scaleBand w21wt w21mbT.get2)
    (scaleBand w21wt w21rbT.get2) (scaleFar w21wt 256 (fun i => w21farT.get2 i 0)) w21Sigma w21C w21Mu = true := by decide +kernel
theorem w21_wt : ∀ i < 21, 0 < w21wt i ∧ w21wt i ≤ 256 := by decide +kernel
theorem w21_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 21, ∀ j < 21, near 8 i j → |W i j - (symm (bandUp 8 w21mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w21rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 21, ∑ j ∈ (range 21).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w21farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w21Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 21, x i ^ 2 ≤ qform 21 W x :=
  gramBand_scaled w21wt 256 (fun i hi => (w21_wt i hi).1) (fun i hi => (w21_wt i hi).2) (by decide)
    (by decide) (by decide) w21_check W hWs hnear hfar x

def w22mb_0 : List ℤ := [23788529724351600964, 293636487010817725, 10333300940602, 1631, 0, 0, 0, 0]
def w22mb_1 : List ℤ := [29783761327845138769, 13393808968929764, 12619246213894, 57002, 0, 0, 0, 0]
def w22mb_2 : List ℤ := [35698963012145373327, 448108456668863342, 4605315573656, 2373, 0, 0, 0, 0]
def w22mb_3 : List ℤ := [12725760256884265627, 18042117410043845, 13542059371321, 15246, 0, 0, 0, 0]
def w22mb_4 : List ℤ := [36778000392473189401, 110583888495615101, 12056744716284, 1238, 0, 0, 0, 0]
def w22mb_5 : List ℤ := [32057851023402554096, 8590010050650786, 11917625211434, 14255, 0, 0, 0, 0]
def w22mb_6 : List ℤ := [31125622311007353282, 94393221837773139, 859417650548, 152442, 0, 0, 0, 0]
def w22mb_7 : List ℤ := [2207666306903952732, 977514012935125219, 12214944629837, 23400, 0, 0, 0, 0]
def w22mb_8 : List ℤ := [30595635918855218617, 145255589155430605, 11207054262838, 135272, 0, 0, 0, 0]
def w22mb_9 : List ℤ := [27521541053306949437, 803764605053908972, 1493700270246, 841, 0, 0, 0, 0]
def w22mb_10 : List ℤ := [3588196945448802791, 4854200101250837, 13513461116986, 16305, 0, 0, 0, 0]
def w22mb_11 : List ℤ := [31992803496883702908, 88791012186475540, 4161644977899, 101683, 0, 0, 0, 0]
def w22mb_12 : List ℤ := [9683251304231606228, 534907181151396603, 8788902420286, 173045, 0, 0, 0, 0]
def w22mb_13 : List ℤ := [20042267080795469072, 879963532025333340, 3480282550836, 98, 0, 0, 0, 0]
def w22mb_14 : List ℤ := [7747090807526436114, 488649756126780, 8052961528744, 97216, 0, 0, 0, 0]
def w22mb_15 : List ℤ := [17681224470332608640, 457254179858118825, 13197123096317, 186219, 0, 0, 0, 0]
def w22mb_16 : List ℤ := [28338756490923065504, 846302349631399420, 1632910248834, 100, 0, 0, 0, 0]
def w22mb_17 : List ℤ := [3432472680600838543, 445154068174339, 8268147241427, 80407, 0, 0, 0, 0]
def w22mb_18 : List ℤ := [17159816832863971129, 336835279299285472, 7134374935160, 100694, 0, 0, 0, 0]
def w22mb_19 : List ℤ := [14537313260888154397, 406692301678811362, 12622667967343, 71480, 0, 0, 0, 0]
def w22mb_20 : List ℤ := [25228243739033434158, 279016937307018132, 16586453426058, 200178, 0, 0, 0, 0]
def w22mb_21 : List ℤ := [32470929780504924433, 756412064925689960, 2881543365661, 35091, 0, 0, 0, 0]
def w22mb_22 : List ℤ := [5525424923725983916, 128420316980419594, 15659076506924, 1050, 0, 0, 0, 0]
def w22mb_23 : List ℤ := [29549924962555824109, 3640825612168060, 2256723995041, 303099, 0, 0, 0, 0]
def w22mb_24 : List ℤ := [4201675709781223173, 1024243512307271753, 14152075666164, 1210, 0, 0, 0, 0]
def w22mb_25 : List ℤ := [25751334638259646119, 3950007586890331, 14503897535284, 59527, 0, 0, 0, 0]
def w22mb_26 : List ℤ := [25997362000494676727, 186254583959639011, 14934034649909, 144370, 0, 0, 0, 0]
def w22mb_27 : List ℤ := [26295304710976455687, 438838769146518419, 12650832105112, 50279, 0, 0, 0, 0]
def w22mb_28 : List ℤ := [21817426419684100837, 148365428676367452, 16941099441241, 0, 0, 0, 0, 0]
def w22mb_29 : List ℤ := [28721660615004935589, 733422790892436776, 0, 0, 0, 0, 0, 0]
def w22mb_30 : List ℤ := [6612289443566382934, 0, 0, 0, 0, 0, 0, 0]
def w22mbT : RowTree := .node (.node (.node (.node (.node (.leaf w22mb_0) (.leaf w22mb_16)) (.node (.leaf w22mb_8) (.leaf w22mb_24))) (.node (.node (.leaf w22mb_4) (.leaf w22mb_20)) (.node (.leaf w22mb_12) (.leaf w22mb_28)))) (.node (.node (.node (.leaf w22mb_2) (.leaf w22mb_18)) (.node (.leaf w22mb_10) (.leaf w22mb_26))) (.node (.node (.leaf w22mb_6) (.leaf w22mb_22)) (.node (.leaf w22mb_14) (.leaf w22mb_30))))) (.node (.node (.node (.node (.leaf w22mb_1) (.leaf w22mb_17)) (.node (.leaf w22mb_9) (.leaf w22mb_25))) (.node (.node (.leaf w22mb_5) (.leaf w22mb_21)) (.node (.leaf w22mb_13) (.leaf w22mb_29)))) (.node (.node (.node (.leaf w22mb_3) (.leaf w22mb_19)) (.node (.leaf w22mb_11) (.leaf w22mb_27))) (.node (.node (.leaf w22mb_7) (.leaf w22mb_23)) (.leaf w22mb_15))))
def w22rb_0 : List ℤ := [1022862347552686081, 24753568644857857, 354441088001, 3051, 2, 2, 2, 2]
def w22rb_1 : List ℤ := [1022862345405202433, 24880529555849217, 361747783169, 3193, 2, 2, 2, 2]
def w22rb_2 : List ℤ := [1022862347552686081, 25007410942836737, 369162161153, 3342, 2, 2, 2, 2]
def w22rb_3 : List ℤ := [1022862347552686081, 25134212000514049, 376685109249, 3497, 2, 2, 2, 2]
def w22rb_4 : List ℤ := [1022862347552686081, 25260932024238081, 384317514753, 3658, 2, 2, 2, 2]
def w22rb_5 : List ℤ := [1022862345405202433, 25387570342920193, 392060264449, 3825, 2, 2, 2, 2]
def w22rb_6 : List ℤ := [1022862345405202433, 25514126218362881, 399914243073, 3999, 2, 2, 2, 2]
def w22rb_7 : List ℤ := [1022862345405202433, 25640598979477505, 407880339457, 4180, 2, 2, 2, 2]
def w22rb_8 : List ℤ := [1022862345405202433, 25766987854512129, 415959437313, 4368, 2, 2, 2, 2]
def w22rb_9 : List ℤ := [1022862347552686081, 25893292306595841, 424152421889, 4563, 2, 2, 2, 2]
def w22rb_10 : List ℤ := [1022862345405202433, 26019511631085569, 432460178433, 4766, 2, 2, 2, 2]
def w22rb_11 : List ℤ := [1022862347552686081, 26145645224001537, 440883592193, 4977, 2, 2, 2, 2]
def w22rb_12 : List ℤ := [1022862347552686081, 26271692447809537, 449423544833, 5196, 2, 2, 2, 2]
def w22rb_13 : List ℤ := [1022862347552686081, 26397652631420929, 458080920577, 5423, 2, 2, 2, 2]
def w22rb_14 : List ℤ := [1022862345405202433, 26523525237964801, 466856602625, 5659, 2, 2, 2, 2]
def w22rb_15 : List ℤ := [1022862347552686081, 26649309697015809, 475751472129, 5904, 2, 2, 2, 2]
def w22rb_16 : List ℤ := [1022862347552686081, 26775005371039745, 484766410241, 6157, 2, 2, 2, 2]
def w22rb_17 : List ℤ := [1022862345405202433, 26900611723165697, 493902300161, 6421, 2, 2, 2, 2]
def w22rb_18 : List ℤ := [1022862347552686081, 27026128216522753, 503160016897, 6694, 2, 2, 2, 2]
def w22rb_19 : List ℤ := [1022862347552686081, 27151554381348865, 512540442625, 6977, 2, 2, 2, 2]
def w22rb_20 : List ℤ := [1022862347552686081, 27276889546555393, 522044454913, 7271, 2, 2, 2, 2]
def w22rb_21 : List ℤ := [1022862345405202433, 27402133242380289, 531672932353, 7575, 2, 2, 2, 2]
def w22rb_22 : List ℤ := [1022862345405202433, 27527284999061505, 541426749441, 7891, 2, 2, 2, 2]
def w22rb_23 : List ℤ := [1022862347552686081, 27652344246173697, 551306784769, 8217, 2, 2, 2, 2]
def w22rb_24 : List ℤ := [1022862345405202433, 27777310648172545, 561313909761, 8556, 2, 2, 2, 0]
def w22rb_25 : List ℤ := [1022862347552686081, 27902183567523841, 571448997889, 8906, 2, 2, 0, 0]
def w22rb_26 : List ℤ := [1022862345405202433, 28026962601574401, 581712924673, 9269, 2, 0, 0, 0]
def w22rb_27 : List ℤ := [1022862345405202433, 28151647314116609, 592106559489, 9645, 0, 0, 0, 0]
def w22rb_28 : List ℤ := [1022862347552686081, 28276237201833985, 602630772737, 0, 0, 0, 0, 0]
def w22rb_29 : List ℤ := [1022862347552686081, 28400731929182209, 0, 0, 0, 0, 0, 0]
def w22rb_30 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w22rbT : RowTree := .node (.node (.node (.node (.node (.leaf w22rb_0) (.leaf w22rb_16)) (.node (.leaf w22rb_8) (.leaf w22rb_24))) (.node (.node (.leaf w22rb_4) (.leaf w22rb_20)) (.node (.leaf w22rb_12) (.leaf w22rb_28)))) (.node (.node (.node (.leaf w22rb_2) (.leaf w22rb_18)) (.node (.leaf w22rb_10) (.leaf w22rb_26))) (.node (.node (.leaf w22rb_6) (.leaf w22rb_22)) (.node (.leaf w22rb_14) (.leaf w22rb_30))))) (.node (.node (.node (.node (.leaf w22rb_1) (.leaf w22rb_17)) (.node (.leaf w22rb_9) (.leaf w22rb_25))) (.node (.node (.leaf w22rb_5) (.leaf w22rb_21)) (.node (.leaf w22rb_13) (.leaf w22rb_29)))) (.node (.node (.node (.leaf w22rb_3) (.leaf w22rb_19)) (.node (.leaf w22rb_11) (.leaf w22rb_27))) (.node (.node (.leaf w22rb_7) (.leaf w22rb_23)) (.leaf w22rb_15))))
def w22cc_0 : List ℤ := [209979931278745]
def w22cc_1 : List ℤ := [238539408662534, 3002405249620]
def w22cc_2 : List ℤ := [263836291823609, 120552508471, 105657023]
def w22cc_3 : List ℤ := [142378800822723, 3646579446041, 113582221, 0]
def w22cc_4 : List ℤ := [268188665814945, 272068161623, 37476752, 1, 0]
def w22cc_5 : List ℤ := [248575196252729, 885295824923, 204209745, 0, 0, 0]
def w22cc_6 : List ℤ := [244470133574700, 74194369603, 96522092, 0, 0, 0, 0]
def w22cc_7 : List ℤ := [14079806222995, 1172501627851, 145589617, 0, 0, 0, 0, 0]
def w22cc_8 : List ℤ := [119074896217176, 210826298368188, 7547716, 0, 0, 0, 0, 0]
def w22cc_9 : List ℤ := [228126793311209, 2614421347257, 2634470232, 1, 0, 0, 0, 0]
def w22cc_10 : List ℤ := [24605231846201, 7564662020722, 202073016, 5, 0, 0, 0, 0]
def w22cc_11 : List ℤ := [248288778874211, 423567726917, 14058023, 2, 0, 0, 0, 0]
def w22cc_12 : List ℤ := [117248463341819, 767799556273, 1179169440, 0, 0, 0, 0, 0]
def w22cc_13 : List ℤ := [189452821550964, 9795087923688, 35986948, 1, 0, 0, 0, 0]
def w22cc_14 : List ℤ := [97418047660613, 9972414340099, 160940210, 1, 0, 0, 0, 0]
def w22cc_15 : List ℤ := [175835198068706, 10765457661, 39441235, 3, 0, 0, 0, 0]
def w22cc_16 : List ℤ := [231879905666593, 5583274093172, 177481579, 0, 0, 0, 0, 0]
def w22cc_17 : List ℤ := [16220614511864, 7836087863132, 161142662, 2, 0, 0, 0, 0]
def w22cc_18 : List ℤ := [172617842580680, 58915054594, 15119460, 2, 0, 0, 0, 0]
def w22cc_19 : List ℤ := [155397076271105, 4189564967432, 1094404775, 0, 0, 0, 0, 0]
def w22cc_20 : List ℤ := [216996280922121, 5619012570230, 88737528, 11, 0, 0, 0, 0]
def w22cc_21 : List ℤ := [250321847112530, 2760670958529, 174399564, 1, 0, 0, 0, 0]
def w22cc_22 : List ℤ := [69089432210084, 6487788024523, 164111239, 1, 0, 0, 0, 0]
def w22cc_23 : List ℤ := [237445103273285, 3990790610698, 24715163, 2, 0, 0, 0, 0]
def w22cc_24 : List ℤ := [44409946293996, 32912875935, 486621847, 0, 0, 0, 0, 0]
def w22cc_25 : List ℤ := [213979821932997, 49517653213553, 20405738, 0, 0, 0, 0, 0]
def w22cc_26 : List ℤ := [220832632188824, 39475147934, 684190397, 3, 0, 0, 0, 0]
def w22cc_27 : List ℤ := [222267695839714, 1810842985690, 145528811, 0, 0, 0, 0, 0]
def w22cc_28 : List ℤ := [199433164352992, 4239021312580, 145194774, 1, 0, 0, 0, 0]
def w22cc_29 : List ℤ := [233692178597772, 1597245634088, 122202425, 1, 0, 0, 0, 0]
def w22cc_30 : List ℤ := [84619861284464, 6738251615780, 182381714, 0, 0, 0, 0, 0]
def w22ccT : RowTree := .node (.node (.node (.node (.node (.leaf w22cc_0) (.leaf w22cc_16)) (.node (.leaf w22cc_8) (.leaf w22cc_24))) (.node (.node (.leaf w22cc_4) (.leaf w22cc_20)) (.node (.leaf w22cc_12) (.leaf w22cc_28)))) (.node (.node (.node (.leaf w22cc_2) (.leaf w22cc_18)) (.node (.leaf w22cc_10) (.leaf w22cc_26))) (.node (.node (.leaf w22cc_6) (.leaf w22cc_22)) (.node (.leaf w22cc_14) (.leaf w22cc_30))))) (.node (.node (.node (.node (.leaf w22cc_1) (.leaf w22cc_17)) (.node (.leaf w22cc_9) (.leaf w22cc_25))) (.node (.node (.leaf w22cc_5) (.leaf w22cc_21)) (.node (.leaf w22cc_13) (.leaf w22cc_29)))) (.node (.node (.node (.leaf w22cc_3) (.leaf w22cc_19)) (.node (.leaf w22cc_11) (.leaf w22cc_27))) (.node (.node (.leaf w22cc_7) (.leaf w22cc_23)) (.leaf w22cc_15))))
def w22far_0 : List ℤ := [46]
def w22far_1 : List ℤ := [44]
def w22far_2 : List ℤ := [42]
def w22far_3 : List ℤ := [40]
def w22far_4 : List ℤ := [38]
def w22far_5 : List ℤ := [36]
def w22far_6 : List ℤ := [34]
def w22far_7 : List ℤ := [32]
def w22far_8 : List ℤ := [32]
def w22far_9 : List ℤ := [32]
def w22far_10 : List ℤ := [32]
def w22far_11 : List ℤ := [32]
def w22far_12 : List ℤ := [32]
def w22far_13 : List ℤ := [32]
def w22far_14 : List ℤ := [32]
def w22far_15 : List ℤ := [32]
def w22far_16 : List ℤ := [32]
def w22far_17 : List ℤ := [32]
def w22far_18 : List ℤ := [32]
def w22far_19 : List ℤ := [32]
def w22far_20 : List ℤ := [32]
def w22far_21 : List ℤ := [32]
def w22far_22 : List ℤ := [32]
def w22far_23 : List ℤ := [32]
def w22far_24 : List ℤ := [34]
def w22far_25 : List ℤ := [36]
def w22far_26 : List ℤ := [38]
def w22far_27 : List ℤ := [40]
def w22far_28 : List ℤ := [42]
def w22far_29 : List ℤ := [44]
def w22far_30 : List ℤ := [46]
def w22farT : RowTree := .node (.node (.node (.node (.node (.leaf w22far_0) (.leaf w22far_16)) (.node (.leaf w22far_8) (.leaf w22far_24))) (.node (.node (.leaf w22far_4) (.leaf w22far_20)) (.node (.leaf w22far_12) (.leaf w22far_28)))) (.node (.node (.node (.leaf w22far_2) (.leaf w22far_18)) (.node (.leaf w22far_10) (.leaf w22far_26))) (.node (.node (.leaf w22far_6) (.leaf w22far_22)) (.node (.leaf w22far_14) (.leaf w22far_30))))) (.node (.node (.node (.node (.leaf w22far_1) (.leaf w22far_17)) (.node (.leaf w22far_9) (.leaf w22far_25))) (.node (.node (.leaf w22far_5) (.leaf w22far_21)) (.node (.leaf w22far_13) (.leaf w22far_29)))) (.node (.node (.node (.leaf w22far_3) (.leaf w22far_19)) (.node (.leaf w22far_11) (.leaf w22far_27))) (.node (.node (.leaf w22far_7) (.leaf w22far_23)) (.leaf w22far_15))))
def w22Sigma : ℤ := 141635725178039206656839
def w22Mu : ℤ := 72231076096741058790273
def w22C (k i : ℕ) : ℤ := w22ccT.get2 i (i - k)
def w22Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181]
def w22wt (i : ℕ) : ℕ := w22Wt.getD i 1
theorem w22_check : gramBandCheck 31 (64 + 2 * 8) 48 8 8 (scaleBand w22wt w22mbT.get2)
    (scaleBand w22wt w22rbT.get2) (scaleFar w22wt 256 (fun i => w22farT.get2 i 0)) w22Sigma w22C w22Mu = true := by decide +kernel
theorem w22_wt : ∀ i < 31, 0 < w22wt i ∧ w22wt i ≤ 256 := by decide +kernel
theorem w22_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 31, ∀ j < 31, near 8 i j → |W i j - (symm (bandUp 8 w22mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w22rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 31, ∑ j ∈ (range 31).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w22farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w22Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 31, x i ^ 2 ≤ qform 31 W x :=
  gramBand_scaled w22wt 256 (fun i hi => (w22_wt i hi).1) (fun i hi => (w22_wt i hi).2) (by decide)
    (by decide) (by decide) w22_check W hWs hnear hfar x

def w23mb_0 : List ℤ := [13721803437537903028, 21458154177034221, 23929637573093, 150214, 0, 0, 0, 0]
def w23mb_1 : List ℤ := [36618045476187151080, 346877062024582195, 13484200308913, 2156, 0, 0, 0, 0]
def w23mb_2 : List ℤ := [20246920673130145364, 4827873430802288, 19775399050253, 71253, 0, 0, 0, 0]
def w23mb_3 : List ℤ := [29277692074309671540, 152361181848470049, 20498583038318, 72123, 0, 0, 0, 0]
def w23mb_4 : List ℤ := [29840400750873802251, 149183898434596109, 23297680496690, 46423, 0, 0, 0, 0]
def w23mb_5 : List ℤ := [33341239892252566441, 92732797400888711, 4728950058783, 0, 0, 0, 0, 0]
def w23mb_6 : List ℤ := [6670637101782270931, 1573207326158359770, 0, 0, 0, 0, 0, 0]
def w23mb_7 : List ℤ := [7300062882709451279, 0, 0, 0, 0, 0, 0, 0]
def w23mbT : RowTree := .node (.node (.node (.leaf w23mb_0) (.leaf w23mb_4)) (.node (.leaf w23mb_2) (.leaf w23mb_6))) (.node (.node (.leaf w23mb_1) (.leaf w23mb_5)) (.node (.leaf w23mb_3) (.leaf w23mb_7)))
def w23rb_0 : List ℤ := [1022862347552686081, 29021762188476417, 668566830081, 12666, 2, 2, 2, 2]
def w23rb_1 : List ℤ := [1022862347552686081, 29145676826804225, 680029379585, 13159, 2, 2, 2, 0]
def w23rb_2 : List ℤ := [1022862347552686081, 29269493419081729, 691629427713, 13668, 2, 2, 0, 0]
def w23rb_3 : List ℤ := [1022862345405202433, 29393211663319041, 703367838721, 14194, 2, 0, 0, 0]
def w23rb_4 : List ℤ := [1022862345405202433, 29516831089754113, 715245469697, 14738, 0, 0, 0, 0]
def w23rb_5 : List ℤ := [1022862345405202433, 29640351429951489, 727263174657, 0, 0, 0, 0, 0]
def w23rb_6 : List ℤ := [1022862345405202433, 29763772348366849, 0, 0, 0, 0, 0, 0]
def w23rb_7 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w23rbT : RowTree := .node (.node (.node (.leaf w23rb_0) (.leaf w23rb_4)) (.node (.leaf w23rb_2) (.leaf w23rb_6))) (.node (.node (.leaf w23rb_1) (.leaf w23rb_5)) (.node (.leaf w23rb_3) (.leaf w23rb_7)))
def w23cc_0 : List ℤ := [189971383038556]
def w23cc_1 : List ℤ := [366472812082070, 485136597675]
def w23cc_2 : List ℤ := [252925914182797, 4065309418722, 541013121]
def w23cc_3 : List ℤ := [320583597001867, 81980196118, 158031367, 3]
def w23cc_4 : List ℤ := [324323042203954, 2041234398170, 335808580, 0, 0]
def w23cc_5 : List ℤ := [346728463391218, 1975620973259, 274626477, 1, 0, 0]
def w23cc_6 : List ℤ := [75317903794710, 1148690588230, 308528112, 1, 0, 0, 0]
def w23cc_7 : List ℤ := [21369132039677, 89711391421707, 58578075, 1, 0, 0, 0, 0]
def w23ccT : RowTree := .node (.node (.node (.leaf w23cc_0) (.leaf w23cc_4)) (.node (.leaf w23cc_2) (.leaf w23cc_6))) (.node (.node (.leaf w23cc_1) (.leaf w23cc_5)) (.node (.leaf w23cc_3) (.leaf w23cc_7)))
def w23far_0 : List ℤ := [0]
def w23far_1 : List ℤ := [0]
def w23far_2 : List ℤ := [0]
def w23far_3 : List ℤ := [0]
def w23far_4 : List ℤ := [0]
def w23far_5 : List ℤ := [0]
def w23far_6 : List ℤ := [0]
def w23far_7 : List ℤ := [0]
def w23farT : RowTree := .node (.node (.node (.leaf w23far_0) (.leaf w23far_4)) (.node (.leaf w23far_2) (.leaf w23far_6))) (.node (.node (.leaf w23far_1) (.leaf w23far_5)) (.node (.leaf w23far_3) (.leaf w23far_7)))
def w23Sigma : ℤ := 5349531321191980468
def w23Mu : ℤ := 4267264136762822989
def w23C (k i : ℕ) : ℤ := w23ccT.get2 i (i - k)
theorem w23_check : gramBandCheck 8 64 48 8 8 w23mbT.get2 w23rbT.get2 (fun i => w23farT.get2 i 0) w23Sigma w23C w23Mu = true := by
  decide +kernel
theorem w23_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w23mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w23rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w23farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w23Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w23_check W hWs hnear hfar).2 x

def w24mb_0 : List ℤ := [24007518010078891993, 485636448851122033, 19251774804006, 44360, 0, 0, 0, 0]
def w24mb_1 : List ℤ := [24508779658952055343, 71414848938163256, 28128283454550, 33132, 0, 0, 0, 0]
def w24mb_2 : List ℤ := [35269797059164649854, 51476018389322289, 29864936729646, 304448, 0, 0, 0, 0]
def w24mb_3 : List ℤ := [36866505545831272699, 458197834189385938, 13605438180775, 29471, 0, 0, 0, 0]
def w24mb_4 : List ℤ := [16499063693877390087, 43141966150335143, 30726714532723, 18988, 0, 0, 0, 0]
def w24mb_5 : List ℤ := [36740057217815067548, 26513287758488404, 2407788707921, 767262, 0, 0, 0, 0]
def w24mb_6 : List ℤ := [2843858120747905984, 1045417579435866922, 16691335555219, 787643, 0, 0, 0, 0]
def w24mb_7 : List ℤ := [19372430564759052155, 1041590751357439869, 8737985843254, 56076, 0, 0, 0, 0]
def w24mb_8 : List ℤ := [9944350859977315219, 72347345326908155, 31670175252583, 795315, 0, 0, 0, 0]
def w24mb_9 : List ℤ := [35556666055992304837, 989334584709578429, 3810121170011, 281, 0, 0, 0, 0]
def w24mb_10 : List ℤ := [4200751835126033907, 343107924195404, 12965050659731, 449601, 0, 0, 0, 0]
def w24mb_11 : List ℤ := [14147160032425934358, 523145562962325562, 3478819028220, 1627027, 0, 0, 0, 0]
def w24mb_12 : List ℤ := [3742345879022318711, 1843289018481904655, 7043696763832, 738, 0, 0, 0, 0]
def w24mb_13 : List ℤ := [7419018453369633799, 819445065722370, 17425007934953, 439379, 0, 0, 0, 0]
def w24mb_14 : List ℤ := [18156456405940875398, 466969670697469431, 35475993605052, 290208, 0, 0, 0, 0]
def w24mb_15 : List ℤ := [36338231791477800302, 301253245142341698, 23688353993511, 920967, 0, 0, 0, 0]
def w24mb_16 : List ℤ := [23876183094065704136, 925902271470673176, 5604238864887, 153, 0, 0, 0, 0]
def w24mb_17 : List ℤ := [5556451138419199155, 149779349741094, 8361009501219, 838982, 0, 0, 0, 0]
def w24mb_18 : List ℤ := [8209687379135357663, 791085784935366842, 23518683170260, 338950, 0, 0, 0, 0]
def w24mb_19 : List ℤ := [22727779772470153268, 309614676807858450, 16263204996157, 1076010, 0, 0, 0, 0]
def w24mb_20 : List ℤ := [15492995518518865622, 958591885710826492, 18483664699792, 1006248, 0, 0, 0, 0]
def w24mb_21 : List ℤ := [17289467827830860302, 872481952781979718, 7442903703186, 5845, 0, 0, 0, 0]
def w24mb_22 : List ℤ := [6854803345681044655, 4956156822818009, 31846526081352, 432431, 0, 0, 0, 0]
def w24mb_23 : List ℤ := [29007382107021661699, 352821433755746557, 33791352382029, 10333, 0, 0, 0, 0]
def w24mb_24 : List ℤ := [30279426581981055871, 8156648487554734, 26252932536539, 409102, 0, 0, 0, 0]
def w24mb_25 : List ℤ := [23237741187350472702, 313775973340390225, 35491395975077, 229671, 0, 0, 0, 0]
def w24mb_26 : List ℤ := [30950331736545295171, 171142563654099020, 40190771385448, 146564, 0, 0, 0, 0]
def w24mb_27 : List ℤ := [34538827518657182294, 106088161337141445, 38517821816107, 1485270, 0, 0, 0, 0]
def w24mb_28 : List ℤ := [32638920866230881700, 1051100549494646889, 7975306919360, 1292830, 0, 0, 0, 0]
def w24mb_29 : List ℤ := [6642082882009118592, 890320564426065211, 8675287514220, 148, 0, 0, 0, 0]
def w24mb_30 : List ℤ := [7123280890946442868, 98642265429513, 2121572479219, 1880659, 0, 0, 0, 0]
def w24mb_31 : List ℤ := [1727630597518073263, 1221151810467926735, 21438441120690, 1157272, 0, 0, 0, 0]
def w24mb_32 : List ℤ := [17182220897840209264, 730239792604685810, 35431670013574, 312883, 0, 0, 0, 0]
def w24mb_33 : List ℤ := [27935535099473604203, 193133160407172935, 38050424402915, 17785, 0, 0, 0, 0]
def w24mb_34 : List ℤ := [29589753694346395810, 10614991940792436, 36837338342673, 2243970, 0, 0, 0, 0]
def w24mb_35 : List ℤ := [28306512163253226187, 1304676010286930852, 5733490194040, 7734, 0, 0, 0, 0]
def w24mb_36 : List ℤ := [4329200206220531966, 4411685358708263, 36927277555481, 658351, 0, 0, 0, 0]
def w24mb_37 : List ℤ := [27606031059255153471, 361824454848998778, 44907662223729, 21563, 0, 0, 0, 0]
def w24mb_38 : List ℤ := [33063255682958218999, 11452845202846317, 5693567495181, 2154741, 0, 0, 0, 0]
def w24mb_39 : List ℤ := [4149131649703448241, 1121382991597762306, 43853159852369, 716349, 0, 0, 0, 0]
def w24mb_40 : List ℤ := [31464308984133481465, 363432812614014784, 42331744602928, 2313260, 0, 0, 0, 0]
def w24mb_41 : List ℤ := [29920627382989899887, 1143469497501122525, 5634250790001, 392143, 0, 0, 0, 0]
def w24mb_42 : List ℤ := [3921719686819479182, 189446195334557099, 43711405094055, 15044, 0, 0, 0, 0]
def w24mb_43 : List ℤ := [30078804864945954020, 6984498829043787, 10114854579056, 2160788, 0, 0, 0, 0]
def w24mb_44 : List ℤ := [6890051726238343408, 983063031093523866, 52229796977372, 245973, 0, 0, 0, 0]
def w24mb_45 : List ℤ := [35041567342935731556, 108656754019023851, 45947877703677, 1320357, 0, 0, 0, 0]
def w24mb_46 : List ℤ := [30434544107986497332, 571411150190441024, 33304357360529, 19101, 0, 0, 0, 0]
def w24mb_47 : List ℤ := [21726331858569573924, 8078373520334061, 45313464846000, 914134, 0, 0, 0, 0]
def w24mb_48 : List ℤ := [29239524447933098541, 374861961001852746, 51148162147018, 3204283, 0, 0, 0, 0]
def w24mb_49 : List ℤ := [32529892970903872195, 1281601489229882090, 3757082895656, 11, 0, 0, 0, 0]
def w24mb_50 : List ℤ := [2353150838468420548, 4866531176519, 5321636331310, 3227524, 0, 0, 0, 0]
def w24mb_51 : List ℤ := [3309023219393763655, 1224055778993566917, 34551295813655, 1273384, 0, 0, 0, 0]
def w24mb_52 : List ℤ := [21177399783350956649, 469838195727503938, 61047040436783, 200871, 0, 0, 0, 0]
def w24mb_53 : List ℤ := [36896303614175527767, 72285496834831670, 60767920089052, 3967205, 0, 0, 0, 0]
def w24mb_54 : List ℤ := [36275825266767290239, 1394906465827134527, 3790350976274, 344453, 0, 0, 0, 0]
def w24mb_55 : List ℤ := [2226700084441668495, 118707781779628736, 59087404894667, 56708, 0, 0, 0, 0]
def w24mb_56 : List ℤ := [34359272605178067985, 18844800334223887, 36225745595988, 1354847, 0, 0, 0, 0]
def w24mb_57 : List ℤ := [20838166609892588594, 440036006997048074, 53275749626044, 1165471, 0, 0, 0, 0]
def w24mb_58 : List ℤ := [30247188511301871777, 370301492596090398, 57333876486973, 36001, 0, 0, 0, 0]
def w24mb_59 : List ℤ := [32101533497365631263, 11077916870506188, 3553349163757, 6849829, 0, 0, 0, 0]
def w24mb_60 : List ℤ := [1972022373522332194, 2072909201641295798, 25017960634074, 1916415, 0, 0, 0, 0]
def w24mb_61 : List ℤ := [13647244886436655657, 567154766220253743, 31519174019281, 2387690, 0, 0, 0, 0]
def w24mb_62 : List ℤ := [16988818548563013749, 689150738113403448, 26042325883876, 0, 0, 0, 0, 0]
def w24mb_63 : List ℤ := [13862544817122862823, 3624210509314080, 0, 0, 0, 0, 0, 0]
def w24mb_64 : List ℤ := [24117512170814457957, 0, 0, 0, 0, 0, 0, 0]
def w24mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w24mb_0) (.leaf w24mb_64)) (.leaf w24mb_32)) (.node (.leaf w24mb_16) (.leaf w24mb_48))) (.node (.node (.leaf w24mb_8) (.leaf w24mb_40)) (.node (.leaf w24mb_24) (.leaf w24mb_56)))) (.node (.node (.node (.leaf w24mb_4) (.leaf w24mb_36)) (.node (.leaf w24mb_20) (.leaf w24mb_52))) (.node (.node (.leaf w24mb_12) (.leaf w24mb_44)) (.node (.leaf w24mb_28) (.leaf w24mb_60))))) (.node (.node (.node (.node (.leaf w24mb_2) (.leaf w24mb_34)) (.node (.leaf w24mb_18) (.leaf w24mb_50))) (.node (.node (.leaf w24mb_10) (.leaf w24mb_42)) (.node (.leaf w24mb_26) (.leaf w24mb_58)))) (.node (.node (.node (.leaf w24mb_6) (.leaf w24mb_38)) (.node (.leaf w24mb_22) (.leaf w24mb_54))) (.node (.node (.leaf w24mb_14) (.leaf w24mb_46)) (.node (.leaf w24mb_30) (.leaf w24mb_62)))))) (.node (.node (.node (.node (.node (.leaf w24mb_1) (.leaf w24mb_33)) (.node (.leaf w24mb_17) (.leaf w24mb_49))) (.node (.node (.leaf w24mb_9) (.leaf w24mb_41)) (.node (.leaf w24mb_25) (.leaf w24mb_57)))) (.node (.node (.node (.leaf w24mb_5) (.leaf w24mb_37)) (.node (.leaf w24mb_21) (.leaf w24mb_53))) (.node (.node (.leaf w24mb_13) (.leaf w24mb_45)) (.node (.leaf w24mb_29) (.leaf w24mb_61))))) (.node (.node (.node (.node (.leaf w24mb_3) (.leaf w24mb_35)) (.node (.leaf w24mb_19) (.leaf w24mb_51))) (.node (.node (.leaf w24mb_11) (.leaf w24mb_43)) (.node (.leaf w24mb_27) (.leaf w24mb_59)))) (.node (.node (.node (.leaf w24mb_7) (.leaf w24mb_39)) (.node (.leaf w24mb_23) (.leaf w24mb_55))) (.node (.node (.leaf w24mb_15) (.leaf w24mb_47)) (.node (.leaf w24mb_31) (.leaf w24mb_63))))))
def w24rb_0 : List ℤ := [1022862347552686081, 30379373634781185, 802358817793, 19075, 2, 2, 2, 2]
def w24rb_1 : List ℤ := [1022862347552686081, 30502191043182593, 815380929537, 19776, 2, 2, 2, 2]
def w24rb_2 : List ℤ := [1022862347552686081, 30624906882318337, 828549918721, 20500, 2, 2, 2, 2]
def w24rb_3 : List ℤ := [1022862347552686081, 30747520816644097, 841866630145, 21247, 2, 2, 2, 2]
def w24rb_4 : List ℤ := [1022862347552686081, 30870032510615553, 855331904513, 22018, 2, 2, 2, 2]
def w24rb_5 : List ℤ := [1022862347552686081, 30992441762906113, 868946582529, 22812, 2, 2, 2, 2]
def w24rb_6 : List ℤ := [1022862345405202433, 31114748338634753, 882711502849, 23631, 2, 2, 2, 2]
def w24rb_7 : List ℤ := [1022862347552686081, 31236951969366017, 896627503105, 24476, 2, 2, 2, 2]
def w24rb_8 : List ℤ := [1022862347552686081, 31359052286001153, 910695414785, 25346, 2, 2, 2, 2]
def w24rb_9 : List ℤ := [1022862345405202433, 31481049254985729, 924916074497, 26243, 2, 2, 2, 2]
def w24rb_10 : List ℤ := [1022862345405202433, 31602942473666561, 939290312705, 27167, 2, 2, 2, 2]
def w24rb_11 : List ℤ := [1022862347552686081, 31724731774271489, 953818960897, 28120, 2, 2, 2, 2]
def w24rb_12 : List ℤ := [1022862345405202433, 31846416921919489, 968502844417, 29101, 2, 2, 2, 2]
def w24rb_13 : List ℤ := [1022862345405202433, 31967997715283969, 983342792705, 30111, 2, 2, 2, 2]
def w24rb_14 : List ℤ := [1022862347552686081, 32089473953038337, 998339627009, 31152, 2, 2, 2, 2]
def w24rb_15 : List ℤ := [1022862347552686081, 32210845366747137, 1013494169601, 32223, 2, 2, 2, 2]
def w24rb_16 : List ℤ := [1022862347552686081, 32332111822192641, 1028807245825, 33326, 2, 2, 2, 2]
def w24rb_17 : List ℤ := [1022862345405202433, 32453273050939393, 1044279668737, 34462, 2, 2, 2, 2]
def w24rb_18 : List ℤ := [1022862345405202433, 32574328985878529, 1059912259585, 35631, 2, 2, 2, 2]
def w24rb_19 : List ℤ := [1022862347552686081, 32695279291465729, 1075705833473, 36834, 2, 2, 2, 2]
def w24rb_20 : List ℤ := [1022862347552686081, 32816124034809857, 1091661199361, 38072, 2, 2, 2, 2]
def w24rb_21 : List ℤ := [1022862347552686081, 32936862746148865, 1107779176449, 39345, 2, 2, 2, 2]
def w24rb_22 : List ℤ := [1022862345405202433, 33057495358373889, 1124060565505, 40655, 2, 2, 2, 2]
def w24rb_23 : List ℤ := [1022862347552686081, 33178021804376065, 1140506173441, 42002, 2, 2, 2, 2]
def w24rb_24 : List ℤ := [1022862345405202433, 33298441882828801, 1157116813313, 43388, 2, 2, 2, 2]
def w24rb_25 : List ℤ := [1022862347552686081, 33418755459514369, 1173893279745, 44813, 2, 2, 2, 2]
def w24rb_26 : List ℤ := [1022862345405202433, 33538962265997313, 1190836381697, 46278, 2, 2, 2, 2]
def w24rb_27 : List ℤ := [1022862345405202433, 33659062235168769, 1207946913793, 47784, 2, 2, 2, 2]
def w24rb_28 : List ℤ := [1022862347552686081, 33779055299919873, 1225225676801, 49332, 2, 2, 2, 2]
def w24rb_29 : List ℤ := [1022862345405202433, 33898941258924033, 1242673463297, 50924, 2, 2, 2, 2]
def w24rb_30 : List ℤ := [1022862345405202433, 34018719910854657, 1260291065857, 52559, 2, 2, 2, 2]
def w24rb_31 : List ℤ := [1022862345405202433, 34138391389929473, 1278079279105, 54239, 2, 2, 2, 2]
def w24rb_32 : List ℤ := [1022862347552686081, 34257955226386433, 1296038887425, 55965, 2, 2, 2, 2]
def w24rb_33 : List ℤ := [1022862345405202433, 34377411554443265, 1314170681345, 57738, 2, 2, 2, 2]
def w24rb_34 : List ℤ := [1022862347552686081, 34496760172773377, 1332475439105, 59559, 2, 2, 2, 2]
def w24rb_35 : List ℤ := [1022862345405202433, 34616001014267905, 1350953951233, 61429, 2, 2, 2, 2]
def w24rb_36 : List ℤ := [1022862345405202433, 34735133877600257, 1369606995969, 63350, 2, 2, 2, 2]
def w24rb_37 : List ℤ := [1022862347552686081, 34854158829879297, 1388435349505, 65322, 2, 2, 2, 2]
def w24rb_38 : List ℤ := [1022862347552686081, 34973075669778433, 1407439785985, 67347, 2, 2, 2, 2]
def w24rb_39 : List ℤ := [1022862345405202433, 35091884263079937, 1426621085697, 69425, 2, 2, 2, 2]
def w24rb_40 : List ℤ := [1022862345405202433, 35210584609783809, 1445980016641, 71558, 2, 2, 2, 2]
def w24rb_41 : List ℤ := [1022862347552686081, 35329176642781185, 1465517348865, 73747, 2, 2, 2, 2]
def w24rb_42 : List ℤ := [1022862345405202433, 35447660160745473, 1485233850369, 75993, 2, 2, 2, 2]
def w24rb_43 : List ℤ := [1022862345405202433, 35566035230785537, 1505130280961, 78298, 2, 2, 2, 2]
def w24rb_44 : List ℤ := [1022862345405202433, 35684301718683649, 1525207412737, 80662, 2, 2, 2, 2]
def w24rb_45 : List ℤ := [1022862345405202433, 35802459490222081, 1545465997313, 83088, 2, 2, 2, 2]
def w24rb_46 : List ℤ := [1022862347552686081, 35920508679618561, 1565906800641, 85575, 2, 2, 2, 2]
def w24rb_47 : List ℤ := [1022862345405202433, 36038449085546497, 1586530572289, 88127, 2, 2, 2, 2]
def w24rb_48 : List ℤ := [1022862345405202433, 36156280640897025, 1607338070017, 90743, 2, 2, 2, 2]
def w24rb_49 : List ℤ := [1022862345405202433, 36274003211452417, 1628330045441, 93426, 2, 2, 2, 2]
def w24rb_50 : List ℤ := [1022862345405202433, 36391616864321537, 1649507246081, 96176, 2, 2, 2, 2]
def w24rb_51 : List ℤ := [1022862345405202433, 36509121599504385, 1670870421505, 98995, 2, 2, 2, 2]
def w24rb_52 : List ℤ := [1022862347552686081, 36626517349892097, 1692420313089, 101885, 2, 2, 2, 2]
def w24rb_53 : List ℤ := [1022862347552686081, 36743803914158081, 1714157664257, 104847, 2, 2, 2, 2]
def w24rb_54 : List ℤ := [1022862345405202433, 36860981426520065, 1736083214337, 107882, 2, 2, 2, 2]
def w24rb_55 : List ℤ := [1022862345405202433, 36978049752760321, 1758197706753, 110992, 2, 2, 2, 2]
def w24rb_56 : List ℤ := [1022862347552686081, 37095008959987713, 1780501868545, 114179, 2, 2, 2, 2]
def w24rb_57 : List ℤ := [1022862345405202433, 37211858981093377, 1802996436993, 117443, 2, 2, 2, 2]
def w24rb_58 : List ℤ := [1022862347552686081, 37328599748968449, 1825682145281, 120787, 2, 2, 2, 0]
def w24rb_59 : List ℤ := [1022862347552686081, 37445231263612929, 1848559712257, 124213, 2, 2, 0, 0]
def w24rb_60 : List ℤ := [1022862345405202433, 37561753525026817, 1871629877249, 127721, 2, 0, 0, 0]
def w24rb_61 : List ℤ := [1022862347552686081, 37678166466101249, 1894893355009, 131313, 0, 0, 0, 0]
def w24rb_62 : List ℤ := [1022862347552686081, 37794470153945089, 1918350868481, 0, 0, 0, 0, 0]
def w24rb_63 : List ℤ := [1022862345405202433, 37910664454340609, 0, 0, 0, 0, 0, 0]
def w24rb_64 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w24rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w24rb_0) (.leaf w24rb_64)) (.leaf w24rb_32)) (.node (.leaf w24rb_16) (.leaf w24rb_48))) (.node (.node (.leaf w24rb_8) (.leaf w24rb_40)) (.node (.leaf w24rb_24) (.leaf w24rb_56)))) (.node (.node (.node (.leaf w24rb_4) (.leaf w24rb_36)) (.node (.leaf w24rb_20) (.leaf w24rb_52))) (.node (.node (.leaf w24rb_12) (.leaf w24rb_44)) (.node (.leaf w24rb_28) (.leaf w24rb_60))))) (.node (.node (.node (.node (.leaf w24rb_2) (.leaf w24rb_34)) (.node (.leaf w24rb_18) (.leaf w24rb_50))) (.node (.node (.leaf w24rb_10) (.leaf w24rb_42)) (.node (.leaf w24rb_26) (.leaf w24rb_58)))) (.node (.node (.node (.leaf w24rb_6) (.leaf w24rb_38)) (.node (.leaf w24rb_22) (.leaf w24rb_54))) (.node (.node (.leaf w24rb_14) (.leaf w24rb_46)) (.node (.leaf w24rb_30) (.leaf w24rb_62)))))) (.node (.node (.node (.node (.node (.leaf w24rb_1) (.leaf w24rb_33)) (.node (.leaf w24rb_17) (.leaf w24rb_49))) (.node (.node (.leaf w24rb_9) (.leaf w24rb_41)) (.node (.leaf w24rb_25) (.leaf w24rb_57)))) (.node (.node (.node (.leaf w24rb_5) (.leaf w24rb_37)) (.node (.leaf w24rb_21) (.leaf w24rb_53))) (.node (.node (.leaf w24rb_13) (.leaf w24rb_45)) (.node (.leaf w24rb_29) (.leaf w24rb_61))))) (.node (.node (.node (.node (.leaf w24rb_3) (.leaf w24rb_35)) (.node (.leaf w24rb_19) (.leaf w24rb_51))) (.node (.node (.leaf w24rb_11) (.leaf w24rb_43)) (.node (.leaf w24rb_27) (.leaf w24rb_59)))) (.node (.node (.node (.leaf w24rb_7) (.leaf w24rb_39)) (.node (.leaf w24rb_23) (.leaf w24rb_55))) (.node (.node (.leaf w24rb_15) (.leaf w24rb_47)) (.node (.leaf w24rb_31) (.leaf w24rb_63))))))
def w24cc_0 : List ℤ := [310470692125746]
def w24cc_1 : List ℤ := [313638029226176, 6718162836176]
def w24cc_2 : List ℤ := [380302708964900, 977951086442, 266323828]
def w24cc_3 : List ℤ := [389213984597394, 581345947852, 385189442, 1]
def w24cc_4 : List ℤ := [252950091940406, 5056201973061, 337281128, 0, 0]
def w24cc_5 : List ℤ := [388512716364880, 732526219552, 150135695, 3, 0, 0]
def w24cc_6 : List ℤ := [73201528186478, 293100629294, 521724396, 0, 0, 0, 0]
def w24cc_7 : List ℤ := [269415717663148, 61337985937953, 26617851, 0, 0, 0, 0, 0]
def w24cc_8 : List ℤ := [188618985164239, 16604592268513, 979333931, 8, 0, 0, 0, 0]
def w24cc_9 : List ℤ := [381907224111656, 1647380134383, 139299076, 46, 0, 0, 0, 0]
def w24cc_10 : List ℤ := [105158816342762, 11126153761576, 721148864, 1, 0, 0, 0, 0]
def w24cc_11 : List ℤ := [232165068292634, 14008911663, 42849008, 18, 0, 0, 0, 0]
def w24cc_12 : List ℤ := [95485984023718, 9677998042843, 529527343, 0, 0, 0, 0, 0]
def w24cc_13 : List ℤ := [134636917258169, 82911282839623, 64356856, 18, 0, 0, 0, 0]
def w24cc_14 : List ℤ := [266678233885055, 25945493816, 316826048, 30, 0, 0, 0, 0]
def w24cc_15 : List ℤ := [386199180452945, 7520746707479, 555864177, 0, 0, 0, 0, 0]
def w24cc_16 : List ℤ := [309305691037050, 3350262258864, 571356087, 14, 0, 0, 0, 0]
def w24cc_17 : List ℤ := [129739135822713, 12856921834606, 263441019, 5, 0, 0, 0, 0]
def w24cc_18 : List ℤ := [168499454638198, 4950679570, 77819527, 10, 0, 0, 0, 0]
def w24cc_19 : List ℤ := [300564729076830, 20164383205590, 276788204, 0, 0, 0, 0, 0]
def w24cc_20 : List ℤ := [244237557195685, 4424247739249, 599479537, 28, 0, 0, 0, 0]
def w24cc_21 : List ℤ := [259040828726630, 16857029764118, 232395643, 9, 0, 0, 0, 0]
def w24cc_22 : List ℤ := [149530821918466, 14465966592127, 325039016, 15, 0, 0, 0, 0]
def w24cc_23 : List ℤ := [343092226688590, 142343538388, 123405364, 18, 0, 0, 0, 0]
def w24cc_24 : List ℤ := [350934670453341, 4416761066635, 914726384, 0, 0, 0, 0, 0]
def w24cc_25 : List ℤ := [304843891471000, 99821058155, 423013820, 12, 0, 0, 0, 0]
def w24cc_26 : List ℤ := [355013458290751, 4420811928335, 321300505, 0, 0, 0, 0, 0]
def w24cc_27 : List ℤ := [376113349954988, 2070483487585, 500040805, 5, 0, 0, 0, 0]
def w24cc_28 : List ℤ := [365106837800804, 1211454410645, 486229591, 3, 0, 0, 0, 0]
def w24cc_29 : List ℤ := [146611681332474, 12364714885165, 439848213, 2, 0, 0, 0, 0]
def w24cc_30 : List ℤ := [151767292909560, 26081799979218, 93818244, 17, 0, 0, 0, 0]
def w24cc_31 : List ℤ := [23203477043297, 2747870340, 254141250, 15, 0, 0, 0, 0]
def w24cc_32 : List ℤ := [125786859377279, 226035394585872, 60039843, 0, 0, 0, 0, 0]
def w24cc_33 : List ℤ := [335376051958132, 24926761635030, 3968258866, 53, 0, 0, 0, 0]
def w24cc_34 : List ℤ := [346693108726298, 2473254862146, 1209806941, 214, 0, 0, 0, 0]
def w24cc_35 : List ℤ := [338658686654082, 131499118078, 487289797, 11, 0, 0, 0, 0]
def w24cc_36 : List ℤ := [106925905931023, 16546277880571, 456355086, 0, 0, 0, 0, 0]
def w24cc_37 : List ℤ := [334184232858883, 177195984720, 72713779, 28, 0, 0, 0, 0]
def w24cc_38 : List ℤ := [367552836593334, 4650201250799, 1483283663, 0, 0, 0, 0, 0]
def w24cc_39 : List ℤ := [104548820464544, 133822696485, 577157513, 26, 0, 0, 0, 0]
def w24cc_40 : List ℤ := [355140862008907, 46067504586846, 66531077, 0, 0, 0, 0, 0]
def w24cc_41 : List ℤ := [348707397921680, 4395013977348, 1801530486, 25, 0, 0, 0, 0]
def w24cc_42 : List ℤ := [98753898457500, 14083904944362, 511947446, 29, 0, 0, 0, 0]
def w24cc_43 : List ℤ := [349607795246773, 8239312560365, 69396069, 28, 0, 0, 0, 0]
def w24cc_44 : List ℤ := [150657016118989, 85760474639, 1901079939, 5, 0, 0, 0, 0]
def w24cc_45 : List ℤ := [377916583339747, 28025402776209, 124262016, 1, 0, 0, 0, 0]
def w24cc_46 : List ℤ := [351876134064699, 1234757870681, 1488979907, 27, 0, 0, 0, 0]
def w24cc_47 : List ℤ := [293882957831870, 6974589408803, 522190982, 7, 0, 0, 0, 0]
def w24cc_48 : List ℤ := [344505047154712, 118052149370, 406509882, 15, 0, 0, 0, 0]
def w24cc_49 : List ℤ := [364407620443040, 4673428729524, 662235915, 0, 0, 0, 0, 0]
def w24cc_50 : List ℤ := [54566084451830, 15105154760379, 637667533, 13, 0, 0, 0, 0]
def w24cc_51 : List ℤ := [85498853094816, 370792814, 44281588, 40, 0, 0, 0, 0]
def w24cc_52 : List ℤ := [283323458806287, 61489474405834, 418872899, 0, 0, 0, 0, 0]
def w24cc_53 : List ℤ := [389247459163143, 7122011600890, 1735657031, 254, 0, 0, 0, 0]
def w24cc_54 : List ℤ := [385872686224720, 797583251153, 925426505, 64, 0, 0, 0, 0]
def w24cc_55 : List ℤ := [49157121803710, 15526046104818, 670514921, 3, 0, 0, 0, 0]
def w24cc_56 : List ℤ := [374909656189384, 10371750151234, 42188613, 44, 0, 0, 0, 0]
def w24cc_57 : List ℤ := [287386611540182, 215743325413, 5162598262, 4, 0, 0, 0, 0]
def w24cc_58 : List ℤ := [350654104849284, 6576298594608, 415002361, 5, 0, 0, 0, 0]
def w24cc_59 : List ℤ := [361862302280341, 4535602299554, 796201330, 16, 0, 0, 0, 0]
def w24cc_60 : List ℤ := [39479282131395, 131475716692, 702250796, 17, 0, 0, 0, 0]
def w24cc_61 : List ℤ := [29092566934540, 225512642135958, 42174933, 0, 0, 0, 0, 0]
def w24cc_62 : List ℤ := [242994142229710, 83708577424813, 2721714199, 81, 0, 0, 0, 0]
def w24cc_63 : List ℤ := [229077957675750, 12179266304965, 4653208323, 208, 0, 0, 0, 0]
def w24cc_64 : List ℤ := [311178591707614, 67925607586, 460302901, 352, 0, 0, 0, 0]
def w24ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w24cc_0) (.leaf w24cc_64)) (.leaf w24cc_32)) (.node (.leaf w24cc_16) (.leaf w24cc_48))) (.node (.node (.leaf w24cc_8) (.leaf w24cc_40)) (.node (.leaf w24cc_24) (.leaf w24cc_56)))) (.node (.node (.node (.leaf w24cc_4) (.leaf w24cc_36)) (.node (.leaf w24cc_20) (.leaf w24cc_52))) (.node (.node (.leaf w24cc_12) (.leaf w24cc_44)) (.node (.leaf w24cc_28) (.leaf w24cc_60))))) (.node (.node (.node (.node (.leaf w24cc_2) (.leaf w24cc_34)) (.node (.leaf w24cc_18) (.leaf w24cc_50))) (.node (.node (.leaf w24cc_10) (.leaf w24cc_42)) (.node (.leaf w24cc_26) (.leaf w24cc_58)))) (.node (.node (.node (.leaf w24cc_6) (.leaf w24cc_38)) (.node (.leaf w24cc_22) (.leaf w24cc_54))) (.node (.node (.leaf w24cc_14) (.leaf w24cc_46)) (.node (.leaf w24cc_30) (.leaf w24cc_62)))))) (.node (.node (.node (.node (.node (.leaf w24cc_1) (.leaf w24cc_33)) (.node (.leaf w24cc_17) (.leaf w24cc_49))) (.node (.node (.leaf w24cc_9) (.leaf w24cc_41)) (.node (.leaf w24cc_25) (.leaf w24cc_57)))) (.node (.node (.node (.leaf w24cc_5) (.leaf w24cc_37)) (.node (.leaf w24cc_21) (.leaf w24cc_53))) (.node (.node (.leaf w24cc_13) (.leaf w24cc_45)) (.node (.leaf w24cc_29) (.leaf w24cc_61))))) (.node (.node (.node (.node (.leaf w24cc_3) (.leaf w24cc_35)) (.node (.leaf w24cc_19) (.leaf w24cc_51))) (.node (.node (.leaf w24cc_11) (.leaf w24cc_43)) (.node (.leaf w24cc_27) (.leaf w24cc_59)))) (.node (.node (.node (.leaf w24cc_7) (.leaf w24cc_39)) (.node (.leaf w24cc_23) (.leaf w24cc_55))) (.node (.node (.leaf w24cc_15) (.leaf w24cc_47)) (.node (.leaf w24cc_31) (.leaf w24cc_63))))))
def w24far_0 : List ℤ := [114]
def w24far_1 : List ℤ := [112]
def w24far_2 : List ℤ := [110]
def w24far_3 : List ℤ := [108]
def w24far_4 : List ℤ := [106]
def w24far_5 : List ℤ := [104]
def w24far_6 : List ℤ := [102]
def w24far_7 : List ℤ := [100]
def w24far_8 : List ℤ := [100]
def w24far_9 : List ℤ := [100]
def w24far_10 : List ℤ := [100]
def w24far_11 : List ℤ := [100]
def w24far_12 : List ℤ := [100]
def w24far_13 : List ℤ := [100]
def w24far_14 : List ℤ := [100]
def w24far_15 : List ℤ := [100]
def w24far_16 : List ℤ := [100]
def w24far_17 : List ℤ := [100]
def w24far_18 : List ℤ := [100]
def w24far_19 : List ℤ := [100]
def w24far_20 : List ℤ := [100]
def w24far_21 : List ℤ := [100]
def w24far_22 : List ℤ := [100]
def w24far_23 : List ℤ := [100]
def w24far_24 : List ℤ := [100]
def w24far_25 : List ℤ := [100]
def w24far_26 : List ℤ := [100]
def w24far_27 : List ℤ := [100]
def w24far_28 : List ℤ := [100]
def w24far_29 : List ℤ := [100]
def w24far_30 : List ℤ := [100]
def w24far_31 : List ℤ := [100]
def w24far_32 : List ℤ := [100]
def w24far_33 : List ℤ := [100]
def w24far_34 : List ℤ := [100]
def w24far_35 : List ℤ := [100]
def w24far_36 : List ℤ := [100]
def w24far_37 : List ℤ := [100]
def w24far_38 : List ℤ := [100]
def w24far_39 : List ℤ := [100]
def w24far_40 : List ℤ := [100]
def w24far_41 : List ℤ := [100]
def w24far_42 : List ℤ := [100]
def w24far_43 : List ℤ := [100]
def w24far_44 : List ℤ := [100]
def w24far_45 : List ℤ := [100]
def w24far_46 : List ℤ := [100]
def w24far_47 : List ℤ := [100]
def w24far_48 : List ℤ := [100]
def w24far_49 : List ℤ := [100]
def w24far_50 : List ℤ := [100]
def w24far_51 : List ℤ := [100]
def w24far_52 : List ℤ := [100]
def w24far_53 : List ℤ := [100]
def w24far_54 : List ℤ := [100]
def w24far_55 : List ℤ := [100]
def w24far_56 : List ℤ := [100]
def w24far_57 : List ℤ := [100]
def w24far_58 : List ℤ := [102]
def w24far_59 : List ℤ := [104]
def w24far_60 : List ℤ := [106]
def w24far_61 : List ℤ := [108]
def w24far_62 : List ℤ := [110]
def w24far_63 : List ℤ := [112]
def w24far_64 : List ℤ := [114]
def w24farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w24far_0) (.leaf w24far_64)) (.leaf w24far_32)) (.node (.leaf w24far_16) (.leaf w24far_48))) (.node (.node (.leaf w24far_8) (.leaf w24far_40)) (.node (.leaf w24far_24) (.leaf w24far_56)))) (.node (.node (.node (.leaf w24far_4) (.leaf w24far_36)) (.node (.leaf w24far_20) (.leaf w24far_52))) (.node (.node (.leaf w24far_12) (.leaf w24far_44)) (.node (.leaf w24far_28) (.leaf w24far_60))))) (.node (.node (.node (.node (.leaf w24far_2) (.leaf w24far_34)) (.node (.leaf w24far_18) (.leaf w24far_50))) (.node (.node (.leaf w24far_10) (.leaf w24far_42)) (.node (.leaf w24far_26) (.leaf w24far_58)))) (.node (.node (.node (.leaf w24far_6) (.leaf w24far_38)) (.node (.leaf w24far_22) (.leaf w24far_54))) (.node (.node (.leaf w24far_14) (.leaf w24far_46)) (.node (.leaf w24far_30) (.leaf w24far_62)))))) (.node (.node (.node (.node (.node (.leaf w24far_1) (.leaf w24far_33)) (.node (.leaf w24far_17) (.leaf w24far_49))) (.node (.node (.leaf w24far_9) (.leaf w24far_41)) (.node (.leaf w24far_25) (.leaf w24far_57)))) (.node (.node (.node (.leaf w24far_5) (.leaf w24far_37)) (.node (.leaf w24far_21) (.leaf w24far_53))) (.node (.node (.leaf w24far_13) (.leaf w24far_45)) (.node (.leaf w24far_29) (.leaf w24far_61))))) (.node (.node (.node (.node (.leaf w24far_3) (.leaf w24far_35)) (.node (.leaf w24far_19) (.leaf w24far_51))) (.node (.node (.leaf w24far_11) (.leaf w24far_43)) (.node (.leaf w24far_27) (.leaf w24far_59)))) (.node (.node (.node (.leaf w24far_7) (.leaf w24far_39)) (.node (.leaf w24far_23) (.leaf w24far_55))) (.node (.node (.leaf w24far_15) (.leaf w24far_47)) (.node (.leaf w24far_31) (.leaf w24far_63))))))
def w24Sigma : ℤ := 1609821661050553539
def w24Mu : ℤ := 511252286143361099
def w24C (k i : ℕ) : ℤ := w24ccT.get2 i (i - k)
theorem w24_check : gramBandCheck 65 64 48 8 8 w24mbT.get2 w24rbT.get2 (fun i => w24farT.get2 i 0) w24Sigma w24C w24Mu = true := by
  decide +kernel
theorem w24_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 65, ∀ j < 65, near 8 i j → |W i j - (symm (bandUp 8 w24mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w24rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 65, ∑ j ∈ (range 65).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w24farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w24Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 65, x i ^ 2 ≤ qform 65 W x :=
  (gramBand_blocks (by decide) (by decide) w24_check W hWs hnear hfar).2 x

def w25mb_0 : List ℤ := [36743589657280272492, 205858206903073902, 65840121116120, 870087, 0, 0, 0, 0]
def w25mb_1 : List ℤ := [32622140633000668137, 212131626961009794, 63408861006920, 66440, 0, 0, 0, 0]
def w25mb_2 : List ℤ := [31040561357728654873, 15727544300961067, 57494534256165, 1209660, 0, 0, 0, 0]
def w25mb_3 : List ℤ := [27855194307708382643, 278996598417443559, 57993937407868, 1241189, 0, 0, 0, 0]
def w25mb_4 : List ℤ := [27765593161675933113, 279537315103611139, 48621595952804, 2298441, 0, 0, 0, 0]
def w25mb_5 : List ℤ := [23010474393522028336, 506700574708011082, 76079202864374, 0, 0, 0, 0, 0]
def w25mb_6 : List ℤ := [35532180158075068571, 89221841923720191, 0, 0, 0, 0, 0, 0]
def w25mb_7 : List ℤ := [45298240942840093774, 0, 0, 0, 0, 0, 0, 0]
def w25mbT : RowTree := .node (.node (.node (.leaf w25mb_0) (.leaf w25mb_4)) (.node (.leaf w25mb_2) (.leaf w25mb_6))) (.node (.node (.leaf w25mb_1) (.leaf w25mb_5)) (.node (.leaf w25mb_3) (.leaf w25mb_7)))
def w25rb_0 : List ℤ := [1022862347552686081, 38489996419661825, 2063210803201, 158964, 2, 2, 2, 2]
def w25rb_1 : List ℤ := [1022862345405202433, 38605534798020609, 2088046563329, 163293, 2, 2, 2, 0]
def w25rb_2 : List ℤ := [1022862347552686081, 38720963923148801, 2113082048513, 167723, 2, 2, 0, 0]
def w25rb_3 : List ℤ := [1022862345405202433, 38836283660828673, 2138317950977, 172254, 2, 0, 0, 0]
def w25rb_4 : List ℤ := [1022862345405202433, 38951494145277953, 2163754971137, 176890, 0, 0, 0, 0]
def w25rb_5 : List ℤ := [1022862347552686081, 39066595376496641, 2189393801217, 0, 0, 0, 0, 0]
def w25rb_6 : List ℤ := [1022862347552686081, 39181587220267009, 0, 0, 0, 0, 0, 0]
def w25rb_7 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w25rbT : RowTree := .node (.node (.node (.leaf w25rb_0) (.leaf w25rb_4)) (.node (.leaf w25rb_2) (.leaf w25rb_6))) (.node (.node (.leaf w25rb_1) (.leaf w25rb_5)) (.node (.leaf w25rb_3) (.leaf w25rb_7)))
def w25cc_0 : List ℤ := [245459908393086]
def w25cc_1 : List ℤ := [205840456715370, 3602031272846]
def w25cc_2 : List ℤ := [188599694125998, 4426215648161, 1152046250]
def w25cc_3 : List ℤ := [148011044117552, 358131186741, 1323058589, 15]
def w25cc_4 : List ℤ := [146478768809910, 8095887736854, 1309318901, 1, 0]
def w25cc_5 : List ℤ := [32098661801526, 8196341434868, 1682861343, 28, 0, 0]
def w25cc_6 : List ℤ := [224232390144865, 67798798764194, 1425654830, 36, 0, 0, 0]
def w25cc_7 : List ℤ := [311426770009809, 1705885199111, 10179791596, 67, 0, 0, 0, 0]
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
def w25Sigma : ℤ := 22755169735414301190
def w25Mu : ℤ := 21654057041509613782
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

def w26mb_0 : List ℤ := [35121031239218774425, 181540879316789110, 84565580591385, 1359267, 0, 0, 0, 0]
def w26mb_1 : List ℤ := [36845076525228009227, 255750732567135036, 72525243549060, 413761, 0, 0, 0, 0]
def w26mb_2 : List ℤ := [31220435138396094621, 76188510850285719, 86532555395466, 3430939, 0, 0, 0, 0]
def w26mb_3 : List ℤ := [36848799552881881230, 616649886114531526, 43851918351325, 683987, 0, 0, 0, 0]
def w26mb_4 : List ℤ := [18439422271665474430, 120470797359170152, 84547866780278, 147217, 0, 0, 0, 0]
def w26mb_5 : List ℤ := [35185228115240388253, 25068964361984455, 13296013938773, 7343390, 0, 0, 0, 0]
def w26mb_6 : List ℤ := [5484828709183352981, 1228743025762951674, 55034616392712, 2912973, 0, 0, 0, 0]
def w26mb_7 : List ℤ := [22423963735149035098, 475814753338910538, 88360754510917, 9810189, 0, 0, 0, 0]
def w26mb_8 : List ℤ := [35579732783682078324, 1571539175315127843, 6008186148521, 1235279, 0, 0, 0, 0]
def w26mb_9 : List ℤ := [2385223413299969134, 194379738230584994, 81646984037080, 1338384, 0, 0, 0, 0]
def w26mb_10 : List ℤ := [32118727887020431329, 205828399338494916, 82884801767532, 93496, 0, 0, 0, 0]
def w26mb_11 : List ℤ := [32246629078150226214, 13920042735475347, 4658028481350, 11128808, 0, 0, 0, 0]
def w26mb_12 : List ℤ := [1798138576585398223, 1631988757106566076, 92521447132944, 1507774, 0, 0, 0, 0]
def w26mb_13 : List ℤ := [35212646723094277344, 216973733049481871, 85440594502401, 112406, 0, 0, 0, 0]
def w26mb_14 : List ℤ := [32161864282482409748, 15694562710419314, 51829850619134, 0, 0, 0, 0, 0]
def w26mb_15 : List ℤ := [19332655473696573643, 602245988825367547, 0, 0, 0, 0, 0, 0]
def w26mb_16 : List ℤ := [38691923713968923746, 0, 0, 0, 0, 0, 0, 0]
def w26mbT : RowTree := .node (.node (.node (.node (.node (.leaf w26mb_0) (.leaf w26mb_16)) (.leaf w26mb_8)) (.node (.leaf w26mb_4) (.leaf w26mb_12))) (.node (.node (.leaf w26mb_2) (.leaf w26mb_10)) (.node (.leaf w26mb_6) (.leaf w26mb_14)))) (.node (.node (.node (.leaf w26mb_1) (.leaf w26mb_9)) (.node (.leaf w26mb_5) (.leaf w26mb_13))) (.node (.node (.leaf w26mb_3) (.leaf w26mb_11)) (.node (.leaf w26mb_7) (.leaf w26mb_15))))
def w26rb_0 : List ℤ := [1022862345405202433, 39754908513075201, 2347503464449, 212420, 2, 2, 2, 2]
def w26rb_1 : List ℤ := [1022862347552686081, 39869245240115201, 2374574227457, 217960, 2, 2, 2, 2]
def w26rb_2 : List ℤ := [1022862345405202433, 39983472915251201, 2401852280833, 223624, 2, 2, 2, 2]
def w26rb_3 : List ℤ := [1022862347552686081, 40097591538483201, 2429338288129, 229412, 2, 2, 2, 2]
def w26rb_4 : List ℤ := [1022862347552686081, 40211601042702337, 2457032916993, 235327, 2, 2, 2, 2]
def w26rb_5 : List ℤ := [1022862345405202433, 40325501562126337, 2484936847361, 241371, 2, 2, 2, 2]
def w26rb_6 : List ℤ := [1022862345405202433, 40439293230972929, 2513050738689, 247547, 2, 2, 2, 2]
def w26rb_7 : List ℤ := [1022862347552686081, 40552975847915521, 2541375246337, 253857, 2, 2, 2, 2]
def w26rb_8 : List ℤ := [1022862345405202433, 40666549748498433, 2569911042049, 260303, 2, 2, 2, 2]
def w26rb_9 : List ℤ := [1022862345405202433, 40780014664286209, 2598658777089, 266888, 2, 2, 2, 2]
def w26rb_10 : List ℤ := [1022862345405202433, 40893370863714305, 2627619115009, 273614, 2, 2, 2, 0]
def w26rb_11 : List ℤ := [1022862347552686081, 41006618279673857, 2656792694785, 280484, 2, 2, 0, 0]
def w26rb_12 : List ℤ := [1022862345405202433, 41119757113491457, 2686180179969, 287500, 2, 0, 0, 0]
def w26rb_13 : List ℤ := [1022862345405202433, 41232787230949377, 2715782213633, 294664, 0, 0, 0, 0]
def w26rb_14 : List ℤ := [1022862345405202433, 41345708766265345, 2745599447041, 0, 0, 0, 0, 0]
def w26rb_15 : List ℤ := [1022862347552686081, 41458521786548225, 0, 0, 0, 0, 0, 0]
def w26rb_16 : List ℤ := [1022862347552686081, 0, 0, 0, 0, 0, 0, 0]
def w26rbT : RowTree := .node (.node (.node (.node (.node (.leaf w26rb_0) (.leaf w26rb_16)) (.leaf w26rb_8)) (.node (.leaf w26rb_4) (.leaf w26rb_12))) (.node (.node (.leaf w26rb_2) (.leaf w26rb_10)) (.node (.leaf w26rb_6) (.leaf w26rb_14)))) (.node (.node (.node (.leaf w26rb_1) (.leaf w26rb_9)) (.node (.leaf w26rb_5) (.leaf w26rb_13))) (.node (.node (.leaf w26rb_3) (.leaf w26rb_11)) (.node (.leaf w26rb_7) (.leaf w26rb_15))))
def w26cc_0 : List ℤ := [317040125575507]
def w26cc_1 : List ℤ := [324982272818718, 1734670743236]
def w26cc_2 : List ℤ := [297608477484553, 2384038581630, 808046315]
def w26cc_3 : List ℤ := [325001188157684, 775528932727, 676061765, 13]
def w26cc_4 : List ℤ := [223211216034399, 5747915812607, 880827939, 4, 0]
def w26cc_5 : List ℤ := [317147745811656, 1635007788952, 408752572, 35, 0, 0]
def w26cc_6 : List ℤ := [103005733643049, 239453332460, 1147475684, 6, 0, 0, 0]
def w26cc_7 : List ℤ := [246209428394969, 36137367563663, 127003791, 2, 0, 0, 0, 0]
def w26cc_8 : List ℤ := [318973570567466, 5854265994678, 1618569657, 70, 0, 0, 0, 0]
def w26cc_9 : List ℤ := [31550832023793, 14925427579794, 1087205351, 86, 0, 0, 0, 0]
def w26cc_10 : List ℤ := [301569111572645, 18663642146977, 57061806, 121, 0, 0, 0, 0]
def w26cc_11 : List ℤ := [302739288520762, 2067156567009, 7839460580, 12, 0, 0, 0, 0]
def w26cc_12 : List ℤ := [19270073509014, 165848830108, 991394256, 153, 0, 0, 0, 0]
def w26cc_13 : List ℤ := [85540148909825, 305486587030342, 46611191, 1, 0, 0, 0, 0]
def w26cc_14 : List ℤ := [302261635187601, 7622267743069, 17318784228, 111, 0, 0, 0, 0]
def w26cc_15 : List ℤ := [229248055355816, 157221637898, 3025874876, 282, 0, 0, 0, 0]
def w26cc_16 : List ℤ := [333562004021253, 7958387597394, 519461996, 4, 0, 0, 0, 0]
def w26ccT : RowTree := .node (.node (.node (.node (.node (.leaf w26cc_0) (.leaf w26cc_16)) (.leaf w26cc_8)) (.node (.leaf w26cc_4) (.leaf w26cc_12))) (.node (.node (.leaf w26cc_2) (.leaf w26cc_10)) (.node (.leaf w26cc_6) (.leaf w26cc_14)))) (.node (.node (.node (.leaf w26cc_1) (.leaf w26cc_9)) (.node (.leaf w26cc_5) (.leaf w26cc_13))) (.node (.node (.leaf w26cc_3) (.leaf w26cc_11)) (.node (.leaf w26cc_7) (.leaf w26cc_15))))
def w26far_0 : List ℤ := [18]
def w26far_1 : List ℤ := [16]
def w26far_2 : List ℤ := [14]
def w26far_3 : List ℤ := [12]
def w26far_4 : List ℤ := [10]
def w26far_5 : List ℤ := [8]
def w26far_6 : List ℤ := [6]
def w26far_7 : List ℤ := [4]
def w26far_8 : List ℤ := [4]
def w26far_9 : List ℤ := [4]
def w26far_10 : List ℤ := [6]
def w26far_11 : List ℤ := [8]
def w26far_12 : List ℤ := [10]
def w26far_13 : List ℤ := [12]
def w26far_14 : List ℤ := [14]
def w26far_15 : List ℤ := [16]
def w26far_16 : List ℤ := [18]
def w26farT : RowTree := .node (.node (.node (.node (.node (.leaf w26far_0) (.leaf w26far_16)) (.leaf w26far_8)) (.node (.leaf w26far_4) (.leaf w26far_12))) (.node (.node (.leaf w26far_2) (.leaf w26far_10)) (.node (.leaf w26far_6) (.leaf w26far_14)))) (.node (.node (.node (.leaf w26far_1) (.leaf w26far_9)) (.node (.leaf w26far_5) (.leaf w26far_13))) (.node (.node (.leaf w26far_3) (.leaf w26far_11)) (.node (.leaf w26far_7) (.leaf w26far_15))))
def w26Sigma : ℤ := 112176256412508585552424
def w26Mu : ℤ := 40621421570839810620925
def w26C (k i : ℕ) : ℤ := w26ccT.get2 i (i - k)
def w26Wt : List ℕ := [215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 256, 215, 215, 215, 215]
def w26wt (i : ℕ) : ℕ := w26Wt.getD i 1
theorem w26_check : gramBandCheck 17 (64 + 2 * 8) 48 8 8 (scaleBand w26wt w26mbT.get2)
    (scaleBand w26wt w26rbT.get2) (scaleFar w26wt 256 (fun i => w26farT.get2 i 0)) w26Sigma w26C w26Mu = true := by decide +kernel
theorem w26_wt : ∀ i < 17, 0 < w26wt i ∧ w26wt i ≤ 256 := by decide +kernel
theorem w26_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 17, ∀ j < 17, near 8 i j → |W i j - (symm (bandUp 8 w26mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w26rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 17, ∑ j ∈ (range 17).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w26farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w26Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 17, x i ^ 2 ≤ qform 17 W x :=
  gramBand_scaled w26wt 256 (fun i hi => (w26_wt i hi).1) (fun i hi => (w26_wt i hi).2) (by decide)
    (by decide) (by decide) w26_check W hWs hnear hfar x

def w27mb_0 : List ℤ := [37878490439951090879, 120446644660729361, 94202068883175, 5218164, 0, 0, 0, 0]
def w27mb_1 : List ℤ := [32913154991639472138, 630275072185955619, 67887774873909, 7765157, 0, 0, 0, 0]
def w27mb_2 : List ℤ := [23433012254243100405, 919151664434716608, 34293468804049, 309283, 0, 0, 0, 0]
def w27mb_3 : List ℤ := [11705309957119683945, 35967454613315342, 106446261982838, 1105929, 0, 0, 0, 0]
def w27mb_4 : List ℤ := [36016580485773856938, 124813278426995378, 98085570651630, 3163204, 0, 0, 0, 0]
def w27mb_5 : List ℤ := [32849076577123263563, 350617353947104811, 103239086188090, 206629, 0, 0, 0, 0]
def w27mb_6 : List ℤ := [34183118050998173885, 22301980783335893, 14489117717365, 14030976, 0, 0, 0, 0]
def w27mb_7 : List ℤ := [4759444143024181951, 1491205126471674332, 110607794878517, 1302674, 0, 0, 0, 0]
def w27mb_8 : List ℤ := [35869664551663764500, 135995773124947723, 112690657834864, 3488644, 0, 0, 0, 0]
def w27mb_9 : List ℤ := [36171949194819370976, 356833189482489885, 91964071003196, 15493102, 0, 0, 0, 0]
def w27mb_10 : List ℤ := [29202980522190678814, 1548594497756268262, 6979921502677, 342, 0, 0, 0, 0]
def w27mb_11 : List ℤ := [2189779590637246007, 33685863549540, 14652821213731, 14618703, 0, 0, 0, 0]
def w27mb_12 : List ℤ := [4570579672605512141, 1400701902247673136, 45818637307281, 9524237, 0, 0, 0, 0]
def w27mb_13 : List ℤ := [14135321135989226050, 893291420499633784, 119520105887120, 9907095, 0, 0, 0, 0]
def w27mb_14 : List ℤ := [36457653755579346328, 913589550658251549, 48335507029678, 241614, 0, 0, 0, 0]
def w27mb_15 : List ℤ := [14572323738585278676, 21916959014535616, 112642911530781, 4293922, 0, 0, 0, 0]
def w27mb_16 : List ℤ := [33678547125889802113, 379721542628907884, 111697889683722, 11182164, 0, 0, 0, 0]
def w27mb_17 : List ℤ := [33031049233994496555, 970811528235162330, 40919132131370, 17148, 0, 0, 0, 0]
def w27mb_18 : List ℤ := [11967081875419159950, 1459963579818267, 51511322664117, 10665626, 0, 0, 0, 0]
def w27mb_19 : List ℤ := [14957072585156674555, 886427760887744877, 128512671529116, 752219, 0, 0, 0, 0]
def w27mb_20 : List ℤ := [36893371850869309095, 61076911616188110, 14068247380048, 19348572, 0, 0, 0, 0]
def w27mb_21 : List ℤ := [4007286754635487057, 1547110716493031784, 133799722175795, 16895281, 0, 0, 0, 0]
def w27mb_22 : List ℤ := [37656667095268817305, 1326549299515638025, 26698482662140, 16120565, 0, 0, 0, 0]
def w27mb_23 : List ℤ := [7428097400599423634, 1241450172570975104, 27276071515502, 75696, 0, 0, 0, 0]
def w27mb_24 : List ℤ := [7513600618943960081, 5742860833314247, 92756911686711, 5794866, 0, 0, 0, 0]
def w27mb_25 : List ℤ := [25367575570826535334, 427141025810901797, 80151771744314, 7703069, 0, 0, 0, 0]
def w27mb_26 : List ℤ := [21710293525074647644, 557025729632952086, 101392094991931, 9116151, 0, 0, 0, 0]
def w27mb_27 : List ℤ := [27190468050570379531, 648045239634957811, 114958882433925, 360082, 0, 0, 0, 0]
def w27mb_28 : List ℤ := [30489171231612405674, 25113237249367591, 115551986081601, 10540162, 0, 0, 0, 0]
def w27mb_29 : List ℤ := [30387734419051596140, 721420847452935374, 96478952513575, 1045861, 0, 0, 0, 0]
def w27mb_30 : List ℤ := [25091837917513642329, 70464811847636145, 146248076650441, 25354714, 0, 0, 0, 0]
def w27mb_31 : List ℤ := [37707254390979157940, 1669480527797058922, 11665904545421, 1055, 0, 0, 0, 0]
def w27mb_32 : List ℤ := [2972432973480169809, 68000454100997, 13789525059783, 24694146, 0, 0, 0, 0]
def w27mb_33 : List ℤ := [3494864932411475238, 1563706607541006116, 14158419606645, 40220504, 0, 0, 0, 0]
def w27mb_34 : List ℤ := [3551348464958679778, 2501666717850949016, 61089367332363, 1610777, 0, 0, 0, 0]
def w27mb_35 : List ℤ := [15138624460861691886, 98694743340995139, 149325316233496, 14873130, 0, 0, 0, 0]
def w27mb_36 : List ℤ := [36703390560033901576, 891894705927607908, 63527640777475, 9565435, 0, 0, 0, 0]
def w27mb_37 : List ℤ := [15450658651386129637, 563472820235017908, 91239106591079, 74495, 0, 0, 0, 0]
def w27mb_38 : List ℤ := [21989164398671069491, 4276537636606969, 54638308338379, 18006950, 0, 0, 0, 0]
def w27mb_39 : List ℤ := [13075612998205075997, 1017290479096258798, 154484238123380, 3225071, 0, 0, 0, 0]
def w27mb_40 : List ℤ := [36581744116877737873, 178983770176431625, 157224362477086, 1632472, 0, 0, 0, 0]
def w27mb_41 : List ℤ := [36882050376542837437, 88670521732393634, 113862678506319, 7926174, 0, 0, 0, 0]
def w27mb_42 : List ℤ := [26483110332615144841, 422942758891804760, 111530258728448, 30360726, 0, 0, 0, 0]
def w27mb_43 : List ℤ := [25703233829148185842, 1595674356513589006, 47298957620486, 30543557, 0, 0, 0, 0]
def w27mb_44 : List ℤ := [10778387599156602292, 1576611003733186474, 17650697857548, 81125, 0, 0, 0, 0]
def w27mb_45 : List ℤ := [3982669308064193198, 4134531923806550, 101086575516277, 11220746, 0, 0, 0, 0]
def w27mb_46 : List ℤ := [22665849065224030195, 556472297802312079, 54558443983955, 21546914, 0, 0, 0, 0]
def w27mb_47 : List ℤ := [12127661523188713067, 1050312201889146541, 113730379256542, 10630277, 0, 0, 0, 0]
def w27mb_48 : List ℤ := [25037810376812027782, 508516909041096810, 166165136469133, 40130242, 0, 0, 0, 0]
def w27mb_49 : List ℤ := [36237493950178343255, 1889231054647091352, 8372364427594, 6461, 0, 0, 0, 0]
def w27mb_50 : List ℤ := [1804654004714452650, 301237514375284, 44264269429165, 62848094, 0, 0, 0, 0]
def w27mb_51 : List ℤ := [9491933087353169532, 2854326835275429592, 20258185682918, 1073581, 0, 0, 0, 0]
def w27mb_52 : List ℤ := [4290093876591761516, 48135128463847574, 171974966442504, 3249525, 0, 0, 0, 0]
def w27mb_53 : List ℤ := [36171480130376899264, 141968218816029750, 142339846560168, 7781400, 0, 0, 0, 0]
def w27mb_54 : List ℤ := [29684823016739332449, 333961362059516776, 64011696449878, 25828011, 0, 0, 0, 0]
def w27mb_55 : List ℤ := [13240562976799481760, 1090998051128781000, 180549406417369, 3551148, 0, 0, 0, 0]
def w27mb_56 : List ℤ := [36968409649004469173, 147533153747811659, 182847302954471, 37696548, 0, 0, 0, 0]
def w27mb_57 : List ℤ := [37113571540342202666, 1540345108237056276, 33300842290930, 29394743, 0, 0, 0, 0]
def w27mb_58 : List ℤ := [6688975042331706595, 1181152160279019975, 52528402993268, 11512, 0, 0, 0, 0]
def w27mb_59 : List ℤ := [10460518579600747350, 450341947896095, 6497015953411, 44973055, 0, 0, 0, 0]
def w27mb_60 : List ℤ := [1287297940031471974, 1742643070744508754, 123917818981387, 37360950, 0, 0, 0, 0]
def w27mb_61 : List ℤ := [24298793527941405956, 1422563080816560491, 90335395609537, 534958, 0, 0, 0, 0]
def w27mb_62 : List ℤ := [17530656113678970884, 20099327154722667, 163863264212250, 10759355, 0, 0, 0, 0]
def w27mb_63 : List ℤ := [31574587873726462974, 395157493527853151, 192197289107946, 19219374, 0, 0, 0, 0]
def w27mb_64 : List ℤ := [36694221490468872744, 695969733518717019, 114651585488953, 9434243, 0, 0, 0, 0]
def w27mb_65 : List ℤ := [21684057158040879082, 336216205525202107, 160757369320937, 6050052, 0, 0, 0, 0]
def w27mb_66 : List ℤ := [30154550747740296244, 211932673155039630, 185368015537739, 954042, 0, 0, 0, 0]
def w27mb_67 : List ℤ := [34482667499122859902, 32596744955140330, 36907746055984, 43544481, 0, 0, 0, 0]
def w27mb_68 : List ℤ := [6820349494208039373, 1468162925118857324, 91222158354652, 30285538, 0, 0, 0, 0]
def w27mb_69 : List ℤ := [16705184970587227371, 1003670242924041536, 202207783621513, 35442572, 0, 0, 0, 0]
def w27mb_70 : List ℤ := [36674886783677953280, 1157967138401459770, 70185910116706, 34800947, 0, 0, 0, 0]
def w27mb_71 : List ℤ := [12608589559382595349, 1118289478609874205, 68596886770080, 550352, 0, 0, 0, 0]
def w27mb_72 : List ℤ := [12219164087665011041, 17442618263206131, 174042787013375, 12175676, 0, 0, 0, 0]
def w27mb_73 : List ℤ := [30797767200674595274, 376923022943363372, 206936193657272, 4458073, 0, 0, 0, 0]
def w27mb_74 : List ℤ := [36299917342960756984, 135472681018895900, 28104489007504, 80761844, 0, 0, 0, 0]
def w27mb_75 : List ℤ := [4896633775712762055, 2423434009800709842, 112110665711203, 1447454, 0, 0, 0, 0]
def w27mb_76 : List ℤ := [19317953000392824269, 42880696125634591, 205880280696830, 6475812, 0, 0, 0, 0]
def w27mb_77 : List ℤ := [35227448128128850482, 187324474206615909, 149841425290248, 51529269, 0, 0, 0, 0]
def w27mb_78 : List ℤ := [25439669040416983836, 1471385683396027140, 102191146280576, 64966514, 0, 0, 0, 0]
def w27mb_79 : List ℤ := [17180945227428626547, 1824290125491482258, 11717383790565, 304, 0, 0, 0, 0]
def w27mb_80 : List ℤ := [1951440714814077757, 8633722453762, 11277231179832, 68366335, 0, 0, 0, 0]
def w27mb_81 : List ℤ := [1870394143137362147, 1857833605599281622, 213598749829279, 9411141, 0, 0, 0, 0]
def w27mb_82 : List ℤ := [35075392954493287829, 250760207375037464, 66609880611110, 95821586, 0, 0, 0, 0]
def w27mb_83 : List ℤ := [10860954908803704590, 2520237483650833526, 65865223836109, 10004668, 0, 0, 0, 0]
def w27mb_84 : List ℤ := [10624316260723202846, 259745704717536646, 206680251553846, 31345275, 0, 0, 0, 0]
def w27mb_85 : List ℤ := [33100727051651632986, 799689098261506850, 122933232205531, 2185098, 0, 0, 0, 0]
def w27mb_86 : List ℤ := [19519198032782679603, 54957572556297152, 228030878602679, 6841387, 0, 0, 0, 0]
def w27mb_87 : List ℤ := [35956136040575735017, 168153611831899607, 173781896589145, 0, 0, 0, 0, 0]
def w27mb_88 : List ℤ := [27195272137008634327, 766889627993629589, 0, 0, 0, 0, 0, 0]
def w27mb_89 : List ℤ := [31925263275732852384, 0, 0, 0, 0, 0, 0, 0]
def w27mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w27mb_0) (.leaf w27mb_64)) (.leaf w27mb_32)) (.node (.node (.leaf w27mb_16) (.leaf w27mb_80)) (.leaf w27mb_48))) (.node (.node (.node (.leaf w27mb_8) (.leaf w27mb_72)) (.leaf w27mb_40)) (.node (.node (.leaf w27mb_24) (.leaf w27mb_88)) (.leaf w27mb_56)))) (.node (.node (.node (.node (.leaf w27mb_4) (.leaf w27mb_68)) (.leaf w27mb_36)) (.node (.node (.leaf w27mb_20) (.leaf w27mb_84)) (.leaf w27mb_52))) (.node (.node (.node (.leaf w27mb_12) (.leaf w27mb_76)) (.leaf w27mb_44)) (.node (.leaf w27mb_28) (.leaf w27mb_60))))) (.node (.node (.node (.node (.node (.leaf w27mb_2) (.leaf w27mb_66)) (.leaf w27mb_34)) (.node (.node (.leaf w27mb_18) (.leaf w27mb_82)) (.leaf w27mb_50))) (.node (.node (.node (.leaf w27mb_10) (.leaf w27mb_74)) (.leaf w27mb_42)) (.node (.leaf w27mb_26) (.leaf w27mb_58)))) (.node (.node (.node (.node (.leaf w27mb_6) (.leaf w27mb_70)) (.leaf w27mb_38)) (.node (.node (.leaf w27mb_22) (.leaf w27mb_86)) (.leaf w27mb_54))) (.node (.node (.node (.leaf w27mb_14) (.leaf w27mb_78)) (.leaf w27mb_46)) (.node (.leaf w27mb_30) (.leaf w27mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w27mb_1) (.leaf w27mb_65)) (.leaf w27mb_33)) (.node (.node (.leaf w27mb_17) (.leaf w27mb_81)) (.leaf w27mb_49))) (.node (.node (.node (.leaf w27mb_9) (.leaf w27mb_73)) (.leaf w27mb_41)) (.node (.node (.leaf w27mb_25) (.leaf w27mb_89)) (.leaf w27mb_57)))) (.node (.node (.node (.node (.leaf w27mb_5) (.leaf w27mb_69)) (.leaf w27mb_37)) (.node (.node (.leaf w27mb_21) (.leaf w27mb_85)) (.leaf w27mb_53))) (.node (.node (.node (.leaf w27mb_13) (.leaf w27mb_77)) (.leaf w27mb_45)) (.node (.leaf w27mb_29) (.leaf w27mb_61))))) (.node (.node (.node (.node (.node (.leaf w27mb_3) (.leaf w27mb_67)) (.leaf w27mb_35)) (.node (.node (.leaf w27mb_19) (.leaf w27mb_83)) (.leaf w27mb_51))) (.node (.node (.node (.leaf w27mb_11) (.leaf w27mb_75)) (.leaf w27mb_43)) (.node (.leaf w27mb_27) (.leaf w27mb_59)))) (.node (.node (.node (.node (.leaf w27mb_7) (.leaf w27mb_71)) (.leaf w27mb_39)) (.node (.node (.leaf w27mb_23) (.leaf w27mb_87)) (.leaf w27mb_55))) (.node (.node (.node (.leaf w27mb_15) (.leaf w27mb_79)) (.leaf w27mb_47)) (.node (.leaf w27mb_31) (.leaf w27mb_63))))))
def w27rb_0 : List ℤ := [1022862347552686081, 42020960840187905, 2929057771521, 349193, 2, 2, 2, 2]
def w27rb_1 : List ℤ := [1022862345405202433, 42133123844014081, 2960399249409, 357641, 2, 2, 2, 2]
def w27rb_2 : List ℤ := [1022862347552686081, 42245178802569217, 2991960985601, 366262, 2, 2, 2, 2]
def w27rb_3 : List ℤ := [1022862345405202433, 42357125648744449, 3023743623169, 375058, 2, 2, 2, 2]
def w27rb_4 : List ℤ := [1022862345405202433, 42468964583866369, 3055747776513, 384033, 2, 2, 2, 2]
def w27rb_5 : List ℤ := [1022862347552686081, 42580695607934977, 3087974064129, 393189, 2, 2, 2, 2]
def w27rb_6 : List ℤ := [1022862347552686081, 42692318788059137, 3120423108609, 402529, 2, 2, 2, 2]
def w27rb_7 : List ℤ := [1022862345405202433, 42803834191347713, 3153095512065, 412057, 2, 2, 2, 2]
def w27rb_8 : List ℤ := [1022862347552686081, 42915241884909569, 3185991892993, 421776, 2, 2, 2, 2]
def w27rb_9 : List ℤ := [1022862345405202433, 43026542002962433, 3219112861697, 431687, 2, 2, 2, 2]
def w27rb_10 : List ℤ := [1022862345405202433, 43137734612615169, 3252459020289, 441796, 2, 2, 2, 2]
def w27rb_11 : List ℤ := [1022862345405202433, 43248819646758913, 3286030966785, 452104, 2, 2, 2, 2]
def w27rb_12 : List ℤ := [1022862345405202433, 43359797440937985, 3319829319681, 462616, 2, 2, 2, 2]
def w27rb_13 : List ℤ := [1022862347552686081, 43470667860934657, 3353854656513, 473333, 2, 2, 2, 2]
def w27rb_14 : List ℤ := [1022862345405202433, 43581431040966657, 3388107595777, 484260, 2, 2, 2, 2]
def w27rb_15 : List ℤ := [1022862347552686081, 43692087048142849, 3422588710913, 495400, 2, 2, 2, 2]
def w27rb_16 : List ℤ := [1022862347552686081, 43802636016680961, 3457298599937, 506756, 2, 2, 2, 2]
def w27rb_17 : List ℤ := [1022862345405202433, 43913078080798721, 3492237860865, 518331, 2, 2, 2, 2]
def w27rb_18 : List ℤ := [1022862345405202433, 44023413106278401, 3527407071233, 530129, 2, 2, 2, 2]
def w27rb_19 : List ℤ := [1022862345405202433, 44133641495773185, 3562806812673, 542153, 2, 2, 2, 2]
def w27rb_20 : List ℤ := [1022862347552686081, 44243763047956481, 3598437670913, 554408, 2, 2, 2, 2]
def w27rb_21 : List ℤ := [1022862345405202433, 44353777964154881, 3634300227585, 566895, 2, 2, 2, 2]
def w27rb_22 : List ℤ := [1022862345405202433, 44463686512803841, 3670395056129, 579620, 2, 2, 2, 2]
def w27rb_23 : List ℤ := [1022862345405202433, 44573488358359041, 3706722734081, 592585, 2, 2, 2, 2]
def w27rb_24 : List ℤ := [1022862345405202433, 44683184037691393, 3743283826689, 605795, 2, 2, 2, 2]
def w27rb_25 : List ℤ := [1022862347552686081, 44792773416583169, 3780078907393, 619252, 2, 2, 2, 2]
def w27rb_26 : List ℤ := [1022862345405202433, 44902256562143233, 3817108545537, 632961, 2, 2, 2, 2]
def w27rb_27 : List ℤ := [1022862347552686081, 45011633675698177, 3854373298177, 646925, 2, 2, 2, 2]
def w27rb_28 : List ℤ := [1022862347552686081, 45120904757248001, 3891873734657, 661149, 2, 2, 2, 2]
def w27rb_29 : List ℤ := [1022862345405202433, 45230070008119297, 3929610412033, 675636, 2, 2, 2, 2]
def w27rb_30 : List ℤ := [1022862347552686081, 45339129428312065, 3967583879169, 690390, 2, 2, 2, 2]
def w27rb_31 : List ℤ := [1022862347552686081, 45448083219152897, 4005794701313, 705414, 2, 2, 2, 2]
def w27rb_32 : List ℤ := [1022862345405202433, 45556931313532929, 4044243427329, 720714, 3, 2, 2, 2]
def w27rb_33 : List ℤ := [1022862345405202433, 45665673979887617, 4082930597889, 736293, 3, 2, 2, 2]
def w27rb_34 : List ℤ := [1022862345405202433, 45774311285325825, 4121856786433, 752155, 3, 2, 2, 2]
def w27rb_35 : List ℤ := [1022862347552686081, 45882843229847553, 4161022509057, 768304, 3, 2, 2, 2]
def w27rb_36 : List ℤ := [1022862345405202433, 45991270081888257, 4200428322817, 784744, 3, 2, 2, 2]
def w27rb_37 : List ℤ := [1022862347552686081, 46099591774339073, 4240074768385, 801480, 3, 2, 2, 2]
def w27rb_38 : List ℤ := [1022862347552686081, 46207808441417729, 4279962378241, 818516, 3, 2, 2, 2]
def w27rb_39 : List ℤ := [1022862345405202433, 46315920351559681, 4320091676673, 835856, 3, 2, 2, 2]
def w27rb_40 : List ℤ := [1022862347552686081, 46423927370547201, 4360463220737, 853504, 3, 2, 2, 2]
def w27rb_41 : List ℤ := [1022862347552686081, 46531829766815745, 4401077542913, 871465, 3, 2, 2, 2]
def w27rb_42 : List ℤ := [1022862345405202433, 46639627607474177, 4441935142913, 889744, 3, 2, 2, 2]
def w27rb_43 : List ℤ := [1022862345405202433, 46747321026740225, 4483036553217, 908344, 3, 2, 2, 2]
def w27rb_44 : List ℤ := [1022862345405202433, 46854910024613889, 4524382298113, 927271, 3, 2, 2, 2]
def w27rb_45 : List ℤ := [1022862345405202433, 46962394869530625, 4565972926465, 946529, 3, 2, 2, 2]
def w27rb_46 : List ℤ := [1022862347552686081, 47069775561490433, 4607808913409, 966122, 3, 2, 2, 2]
def w27rb_47 : List ℤ := [1022862345405202433, 47177052234711041, 4649890807809, 986055, 3, 2, 2, 2]
def w27rb_48 : List ℤ := [1022862345405202433, 47284224956301313, 4692219101185, 1006333, 3, 2, 2, 2]
def w27rb_49 : List ℤ := [1022862345405202433, 47391293927587841, 4734794326017, 1026961, 3, 2, 2, 2]
def w27rb_50 : List ℤ := [1022862345405202433, 47498259148570625, 4777616982017, 1047943, 4, 2, 2, 2]
def w27rb_51 : List ℤ := [1022862347552686081, 47605120820576257, 4820687568897, 1069285, 4, 2, 2, 2]
def w27rb_52 : List ℤ := [1022862345405202433, 47711879077822465, 4864006594561, 1090991, 4, 2, 2, 2]
def w27rb_53 : List ℤ := [1022862345405202433, 47818533920309249, 4907574566913, 1113066, 4, 2, 2, 2]
def w27rb_54 : List ℤ := [1022862345405202433, 47925085616472065, 4951391977473, 1135515, 4, 2, 2, 2]
def w27rb_55 : List ℤ := [1022862347552686081, 48031534166310913, 4995459325953, 1158344, 4, 2, 2, 2]
def w27rb_56 : List ℤ := [1022862347552686081, 48137879704043521, 5039777112065, 1181557, 4, 2, 2, 2]
def w27rb_57 : List ℤ := [1022862345405202433, 48244122363887617, 5084345810945, 1205159, 4, 2, 2, 2]
def w27rb_58 : List ℤ := [1022862345405202433, 48350262212952065, 5129165938689, 1229157, 4, 2, 2, 2]
def w27rb_59 : List ℤ := [1022862345405202433, 48456299452563457, 5174237962241, 1253554, 4, 2, 2, 2]
def w27rb_60 : List ℤ := [1022862345405202433, 48562234216939521, 5219562373121, 1278356, 4, 2, 2, 2]
def w27rb_61 : List ℤ := [1022862347552686081, 48668066371862529, 5265139671041, 1303569, 4, 2, 2, 2]
def w27rb_62 : List ℤ := [1022862347552686081, 48773796387094529, 5310970306561, 1329199, 5, 2, 2, 2]
def w27rb_63 : List ℤ := [1022862347552686081, 48879424195526657, 5357054779393, 1355249, 5, 2, 2, 2]
def w27rb_64 : List ℤ := [1022862347552686081, 48984949931376641, 5403393564673, 1381727, 5, 2, 2, 2]
def w27rb_65 : List ℤ := [1022862347552686081, 49090373661753345, 5449987112961, 1408637, 5, 2, 2, 2]
def w27rb_66 : List ℤ := [1022862347552686081, 49195695655092225, 5496835923969, 1435986, 5, 2, 2, 2]
def w27rb_67 : List ℤ := [1022862345405202433, 49300915911393281, 5543940456449, 1463778, 5, 2, 2, 2]
def w27rb_68 : List ℤ := [1022862345405202433, 49406034699091969, 5591301169153, 1492020, 5, 2, 2, 2]
def w27rb_69 : List ℤ := [1022862347552686081, 49511051883970561, 5638918545409, 1520718, 5, 2, 2, 2]
def w27rb_70 : List ℤ := [1022862347552686081, 49615967734464513, 5686793035777, 1549876, 6, 2, 2, 2]
def w27rb_71 : List ℤ := [1022862347552686081, 49720782384791553, 5734925099009, 1579502, 6, 2, 2, 2]
def w27rb_72 : List ℤ := [1022862347552686081, 49825495969169409, 5783315185665, 1609600, 6, 2, 2, 2]
def w27rb_73 : List ℤ := [1022862345405202433, 49930108554706945, 5831963770881, 1640178, 6, 2, 2, 2]
def w27rb_74 : List ℤ := [1022862347552686081, 50034620275621889, 5880871288833, 1671241, 6, 2, 2, 2]
def w27rb_75 : List ℤ := [1022862345405202433, 50139031333240833, 5930038206465, 1702794, 6, 2, 2, 2]
def w27rb_76 : List ℤ := [1022862347552686081, 50243341794672641, 5979464957953, 1734845, 6, 2, 2, 2]
def w27rb_77 : List ℤ := [1022862347552686081, 50347551727026177, 6029152002049, 1767400, 7, 2, 2, 2]
def w27rb_78 : List ℤ := [1022862345405202433, 50451661398736897, 6079099781121, 1800464, 7, 2, 2, 2]
def w27rb_79 : List ℤ := [1022862347552686081, 50555670742695937, 6129308721153, 1834045, 7, 2, 2, 2]
def w27rb_80 : List ℤ := [1022862345405202433, 50659579960229889, 6179779280897, 1868148, 7, 2, 2, 2]
def w27rb_81 : List ℤ := [1022862345405202433, 50763389252665345, 6230511886337, 1902779, 7, 2, 2, 2]
def w27rb_82 : List ℤ := [1022862347552686081, 50867098687111169, 6281506988033, 1937947, 7, 2, 2, 2]
def w27rb_83 : List ℤ := [1022862345405202433, 50970708397785089, 6332764995585, 1973656, 8, 2, 2, 0]
def w27rb_84 : List ℤ := [1022862347552686081, 51074218586013697, 6384286359553, 2009913, 8, 2, 0, 0]
def w27rb_85 : List ℤ := [1022862347552686081, 51177629251796993, 6436071497729, 2046726, 8, 0, 0, 0]
def w27rb_86 : List ℤ := [1022862347552686081, 51280940529352705, 6488120827905, 2084101, 0, 0, 0, 0]
def w27rb_87 : List ℤ := [1022862347552686081, 51384152552898561, 6540434800641, 0, 0, 0, 0, 0]
def w27rb_88 : List ℤ := [1022862345405202433, 51487265590870017, 0, 0, 0, 0, 0, 0]
def w27rb_89 : List ℤ := [1022862345405202433, 0, 0, 0, 0, 0, 0, 0]
def w27rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w27rb_0) (.leaf w27rb_64)) (.leaf w27rb_32)) (.node (.node (.leaf w27rb_16) (.leaf w27rb_80)) (.leaf w27rb_48))) (.node (.node (.node (.leaf w27rb_8) (.leaf w27rb_72)) (.leaf w27rb_40)) (.node (.node (.leaf w27rb_24) (.leaf w27rb_88)) (.leaf w27rb_56)))) (.node (.node (.node (.node (.leaf w27rb_4) (.leaf w27rb_68)) (.leaf w27rb_36)) (.node (.node (.leaf w27rb_20) (.leaf w27rb_84)) (.leaf w27rb_52))) (.node (.node (.node (.leaf w27rb_12) (.leaf w27rb_76)) (.leaf w27rb_44)) (.node (.leaf w27rb_28) (.leaf w27rb_60))))) (.node (.node (.node (.node (.node (.leaf w27rb_2) (.leaf w27rb_66)) (.leaf w27rb_34)) (.node (.node (.leaf w27rb_18) (.leaf w27rb_82)) (.leaf w27rb_50))) (.node (.node (.node (.leaf w27rb_10) (.leaf w27rb_74)) (.leaf w27rb_42)) (.node (.leaf w27rb_26) (.leaf w27rb_58)))) (.node (.node (.node (.node (.leaf w27rb_6) (.leaf w27rb_70)) (.leaf w27rb_38)) (.node (.node (.leaf w27rb_22) (.leaf w27rb_86)) (.leaf w27rb_54))) (.node (.node (.node (.leaf w27rb_14) (.leaf w27rb_78)) (.leaf w27rb_46)) (.node (.leaf w27rb_30) (.leaf w27rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w27rb_1) (.leaf w27rb_65)) (.leaf w27rb_33)) (.node (.node (.leaf w27rb_17) (.leaf w27rb_81)) (.leaf w27rb_49))) (.node (.node (.node (.leaf w27rb_9) (.leaf w27rb_73)) (.leaf w27rb_41)) (.node (.node (.leaf w27rb_25) (.leaf w27rb_89)) (.leaf w27rb_57)))) (.node (.node (.node (.node (.leaf w27rb_5) (.leaf w27rb_69)) (.leaf w27rb_37)) (.node (.node (.leaf w27rb_21) (.leaf w27rb_85)) (.leaf w27rb_53))) (.node (.node (.node (.leaf w27rb_13) (.leaf w27rb_77)) (.leaf w27rb_45)) (.node (.leaf w27rb_29) (.leaf w27rb_61))))) (.node (.node (.node (.node (.node (.leaf w27rb_3) (.leaf w27rb_67)) (.leaf w27rb_35)) (.node (.node (.leaf w27rb_19) (.leaf w27rb_83)) (.leaf w27rb_51))) (.node (.node (.node (.leaf w27rb_11) (.leaf w27rb_75)) (.leaf w27rb_43)) (.node (.leaf w27rb_27) (.leaf w27rb_59)))) (.node (.node (.node (.node (.leaf w27rb_7) (.leaf w27rb_71)) (.leaf w27rb_39)) (.node (.node (.leaf w27rb_23) (.leaf w27rb_87)) (.leaf w27rb_55))) (.node (.node (.node (.leaf w27rb_15) (.leaf w27rb_79)) (.leaf w27rb_47)) (.node (.leaf w27rb_31) (.leaf w27rb_63))))))
def w27cc_0 : List ℤ := [197938446363184]
def w27cc_1 : List ℤ := [183854489138552, 653377867256]
def w27cc_2 : List ℤ := [153655072387719, 3680912959582, 511010888]
def w27cc_3 : List ℤ := [104830387387388, 6423023398914, 396476276, 28]
def w27cc_4 : List ℤ := [192702665380614, 368387659841, 239642799, 45, 0]
def w27cc_5 : List ℤ := [183664497761056, 695459169299, 1090292675, 2, 0, 0]
def w27cc_6 : List ℤ := [187512948961948, 2049781757772, 546534109, 11, 0, 0, 0]
def w27cc_7 : List ℤ := [59763051922276, 127699620192, 603557716, 18, 0, 0, 0, 0]
def w27cc_8 : List ℤ := [190415164652215, 26791960088371, 82967986, 1, 0, 0, 0, 0]
def w27cc_9 : List ℤ := [193130766191738, 766593918057, 1987251514, 80, 0, 0, 0, 0]
def w27cc_10 : List ℤ := [172664509024451, 1983869479504, 635457119, 23, 0, 0, 0, 0]
def w27cc_11 : List ℤ := [26810179749343, 9630176321242, 511289171, 20, 0, 0, 0, 0]
def w27cc_12 : List ℤ := [58031475468071, 1333520171, 43405756, 86, 0, 0, 0, 0]
def w27cc_13 : List ℤ := [113867442390643, 25916835691083, 586842279, 0, 0, 0, 0, 0]
def w27cc_14 : List ℤ := [193738763576256, 8423324240350, 847770745, 585, 0, 0, 0, 0]
def w27cc_15 : List ℤ := [118661671580584, 5063260438635, 1127045003, 176, 0, 0, 0, 0]
def w27cc_16 : List ℤ := [186067469326192, 198310025976, 267885754, 93, 0, 0, 0, 0]
def w27cc_17 : List ℤ := [184176159988840, 2191262670136, 1019279466, 1, 0, 0, 0, 0]
def w27cc_18 : List ℤ := [106189106706535, 5659796190313, 644576380, 39, 0, 0, 0, 0]
def w27cc_19 : List ℤ := [120492326036040, 14749853535, 238557387, 65, 0, 0, 0, 0]
def w27cc_20 : List ℤ := [194960736027428, 7899213040775, 520861916, 0, 0, 0, 0, 0]
def w27cc_21 : List ℤ := [52541141960330, 336333302460, 1145213433, 108, 0, 0, 0, 0]
def w27cc_22 : List ℤ := [194657534701655, 31617079389940, 77480553, 7, 0, 0, 0, 0]
def w27cc_23 : List ℤ := [79873295256806, 7316875836413, 2734359253, 107, 0, 0, 0, 0]
def w27cc_24 : List ℤ := [79033751371005, 16688880693571, 147270264, 345, 0, 0, 0, 0]
def w27cc_25 : List ℤ := [160297132267788, 77944300772, 366673968, 89, 0, 0, 0, 0]
def w27cc_26 : List ℤ := [147511959964340, 2861180854871, 1260182818, 1, 0, 0, 0, 0]
def w27cc_27 : List ℤ := [166239533541021, 4054588434385, 536892385, 79, 0, 0, 0, 0]
def w27cc_28 : List ℤ := [176567898439274, 4185708840682, 738034617, 52, 0, 0, 0, 0]
def w27cc_29 : List ℤ := [176308162118737, 152700606605, 742519888, 66, 0, 0, 0, 0]
def w27cc_30 : List ℤ := [159306710627651, 4393555125329, 702692853, 2, 0, 0, 0, 0]
def w27cc_31 : List ℤ := [197340244119498, 474923082520, 587570565, 64, 0, 0, 0, 0]
def w27cc_32 : List ℤ := [39552729767294, 9083755859854, 985725434, 6, 0, 0, 0, 0]
def w27cc_33 : List ℤ := [46985703951408, 1831437192, 63474988, 171, 0, 0, 0, 0]
def w27cc_34 : List ℤ := [31481854604024, 35734639328438, 374345586, 0, 0, 0, 0, 0]
def w27cc_35 : List ℤ := [86194735943405, 85323201453946, 323555593, 670, 0, 0, 0, 0]
def w27cc_36 : List ℤ := [194583742785619, 1227393958488, 2083555009, 919, 0, 0, 0, 0]
def w27cc_37 : List ℤ := [122555854258250, 4921594946669, 1860169661, 55, 0, 0, 0, 0]
def w27cc_38 : List ℤ := [148459499230172, 4936709161273, 350554901, 185, 0, 0, 0, 0]
def w27cc_39 : List ℤ := [111774360879462, 30903721878, 799368134, 53, 0, 0, 0, 0]
def w27cc_40 : List ℤ := [194003330486202, 9772431832808, 395174692, 1, 0, 0, 0, 0]
def w27cc_41 : List ℤ := [195074424175829, 990538960438, 1484027163, 130, 0, 0, 0, 0]
def w27cc_42 : List ℤ := [163977941779738, 488061857377, 870182862, 31, 0, 0, 0, 0]
def w27cc_43 : List ℤ := [161380656135093, 2769464103329, 626730647, 9, 0, 0, 0, 0]
def w27cc_44 : List ℤ := [99564087788657, 10616763573398, 730309834, 44, 0, 0, 0, 0]
def w27cc_45 : List ℤ := [49391796173590, 17002815687521, 314702330, 199, 0, 0, 0, 0]
def w27cc_46 : List ℤ := [150961312635087, 89816197456, 190352674, 203, 0, 0, 0, 0]
def w27cc_47 : List ℤ := [107042686775060, 3958016608643, 2197548831, 1, 0, 0, 0, 0]
def w27cc_48 : List ℤ := [158822981732480, 10535634310613, 388057590, 244, 0, 0, 0, 0]
def w27cc_49 : List ℤ := [193259564027990, 3437813899278, 1140825851, 153, 0, 0, 0, 0]
def w27cc_50 : List ℤ := [16694057824267, 10496466484377, 1123379335, 107, 0, 0, 0, 0]
def w27cc_51 : List ℤ := [92966608935328, 19345989019, 46516492, 271, 0, 0, 0, 0]
def w27cc_52 : List ℤ := [44388288538002, 32966783261443, 2847024845, 0, 0, 0, 0, 0]
def w27cc_53 : List ℤ := [193100808338831, 1164203191059, 233977139, 4042, 0, 0, 0, 0]
def w27cc_54 : List ℤ := [174136240710752, 789392713630, 4160032293, 12, 0, 0, 0, 0]
def w27cc_55 : List ℤ := [112528638395888, 2059236238177, 791484239, 79, 0, 0, 0, 0]
def w27cc_56 : List ℤ := [195027984485764, 10410233708615, 394702650, 43, 0, 0, 0, 0]
def w27cc_57 : List ℤ := [195701982929625, 812163358786, 1722792095, 159, 0, 0, 0, 0]
def w27cc_58 : List ℤ := [74566119813426, 8451279459514, 1006680127, 34, 0, 0, 0, 0]
def w27cc_59 : List ℤ := [96641898277125, 17008407223660, 182708966, 208, 0, 0, 0, 0]
def w27cc_60 : List ℤ := [24056105660981, 9740822652, 1512803456, 323, 0, 0, 0, 0]
def w27cc_61 : List ℤ := [16926813155952, 155565391620775, 72185231, 0, 0, 0, 0, 0]
def w27cc_62 : List ℤ := [95639818852965, 90137734747059, 11062118437, 500, 0, 0, 0, 0]
def w27cc_63 : List ℤ := [179864040931271, 220253119435, 5730338766, 3335, 0, 0, 0, 0]
def w27cc_64 : List ℤ := [194531475246030, 2358985823266, 1839681832, 34, 0, 0, 0, 0]
def w27cc_65 : List ℤ := [147363614444748, 3841481711620, 1147368127, 121, 0, 0, 0, 0]
def w27cc_66 : List ℤ := [175555368252161, 2449770061067, 632834363, 115, 0, 0, 0, 0]
def w27cc_67 : List ℤ := [188337628532065, 1296218439840, 1171333313, 52, 0, 0, 0, 0]
def w27cc_68 : List ℤ := [75962452754664, 185831259843, 1133758500, 44, 0, 0, 0, 0]
def w27cc_69 : List ℤ := [126305932970364, 20752725075053, 210416744, 6, 0, 0, 0, 0]
def w27cc_70 : List ℤ := [194301687983719, 8532108766299, 1289440284, 248, 0, 0, 0, 0]
def w27cc_71 : List ℤ := [109287602315688, 6399033861162, 1718992453, 428, 0, 0, 0, 0]
def w27cc_72 : List ℤ := [106984317619787, 10987080667530, 387858414, 301, 0, 0, 0, 0]
def w27cc_73 : List ℤ := [177523879704992, 174992600090, 673958835, 192, 0, 0, 0, 0]
def w27cc_74 : List ℤ := [193435325383829, 2279793057495, 1746770215, 5, 0, 0, 0, 0]
def w27cc_75 : List ℤ := [60849105817299, 751981727484, 1251640322, 122, 0, 0, 0, 0]
def w27cc_76 : List ℤ := [131753486679183, 42763854978030, 156005451, 27, 0, 0, 0, 0]
def w27cc_77 : List ℤ := [190447035103914, 348819588832, 1978302043, 448, 0, 0, 0, 0]
def w27cc_78 : List ℤ := [160497065023648, 1056133728932, 1677847567, 26, 0, 0, 0, 0]
def w27cc_79 : List ℤ := [129597699899848, 9843715553522, 844807089, 53, 0, 0, 0, 0]
def w27cc_80 : List ℤ := [17641821491278, 15114541990472, 683669246, 291, 0, 0, 0, 0]
def w27cc_81 : List ℤ := [21270566688175, 442304552, 97080741, 435, 0, 0, 0, 0]
def w27cc_82 : List ℤ := [165258637007550, 93783756366494, 686371007, 0, 0, 0, 0, 0]
def w27cc_83 : List ℤ := [100513171897129, 1623155702137, 10782501219, 4161, 0, 0, 0, 0]
def w27cc_84 : List ℤ := [95532144347885, 26922677287485, 432786881, 475, 0, 0, 0, 0]
def w27cc_85 : List ℤ := [184326718751719, 2919236091185, 703611708, 623, 0, 0, 0, 0]
def w27cc_86 : List ℤ := [139211649713351, 4658320049464, 2323000587, 107, 0, 0, 0, 0]
def w27cc_87 : List ℤ := [192484310109041, 423864730017, 716111874, 352, 0, 0, 0, 0]
def w27cc_88 : List ℤ := [166260003818801, 938013182905, 1758806048, 13, 0, 0, 0, 0]
def w27cc_89 : List ℤ := [180977075336709, 4952727894457, 969413510, 53, 0, 0, 0, 0]
def w27ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w27cc_0) (.leaf w27cc_64)) (.leaf w27cc_32)) (.node (.node (.leaf w27cc_16) (.leaf w27cc_80)) (.leaf w27cc_48))) (.node (.node (.node (.leaf w27cc_8) (.leaf w27cc_72)) (.leaf w27cc_40)) (.node (.node (.leaf w27cc_24) (.leaf w27cc_88)) (.leaf w27cc_56)))) (.node (.node (.node (.node (.leaf w27cc_4) (.leaf w27cc_68)) (.leaf w27cc_36)) (.node (.node (.leaf w27cc_20) (.leaf w27cc_84)) (.leaf w27cc_52))) (.node (.node (.node (.leaf w27cc_12) (.leaf w27cc_76)) (.leaf w27cc_44)) (.node (.leaf w27cc_28) (.leaf w27cc_60))))) (.node (.node (.node (.node (.node (.leaf w27cc_2) (.leaf w27cc_66)) (.leaf w27cc_34)) (.node (.node (.leaf w27cc_18) (.leaf w27cc_82)) (.leaf w27cc_50))) (.node (.node (.node (.leaf w27cc_10) (.leaf w27cc_74)) (.leaf w27cc_42)) (.node (.leaf w27cc_26) (.leaf w27cc_58)))) (.node (.node (.node (.node (.leaf w27cc_6) (.leaf w27cc_70)) (.leaf w27cc_38)) (.node (.node (.leaf w27cc_22) (.leaf w27cc_86)) (.leaf w27cc_54))) (.node (.node (.node (.leaf w27cc_14) (.leaf w27cc_78)) (.leaf w27cc_46)) (.node (.leaf w27cc_30) (.leaf w27cc_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w27cc_1) (.leaf w27cc_65)) (.leaf w27cc_33)) (.node (.node (.leaf w27cc_17) (.leaf w27cc_81)) (.leaf w27cc_49))) (.node (.node (.node (.leaf w27cc_9) (.leaf w27cc_73)) (.leaf w27cc_41)) (.node (.node (.leaf w27cc_25) (.leaf w27cc_89)) (.leaf w27cc_57)))) (.node (.node (.node (.node (.leaf w27cc_5) (.leaf w27cc_69)) (.leaf w27cc_37)) (.node (.node (.leaf w27cc_21) (.leaf w27cc_85)) (.leaf w27cc_53))) (.node (.node (.node (.leaf w27cc_13) (.leaf w27cc_77)) (.leaf w27cc_45)) (.node (.leaf w27cc_29) (.leaf w27cc_61))))) (.node (.node (.node (.node (.node (.leaf w27cc_3) (.leaf w27cc_67)) (.leaf w27cc_35)) (.node (.node (.leaf w27cc_19) (.leaf w27cc_83)) (.leaf w27cc_51))) (.node (.node (.node (.leaf w27cc_11) (.leaf w27cc_75)) (.leaf w27cc_43)) (.node (.leaf w27cc_27) (.leaf w27cc_59)))) (.node (.node (.node (.node (.leaf w27cc_7) (.leaf w27cc_71)) (.leaf w27cc_39)) (.node (.node (.leaf w27cc_23) (.leaf w27cc_87)) (.leaf w27cc_55))) (.node (.node (.node (.leaf w27cc_15) (.leaf w27cc_79)) (.leaf w27cc_47)) (.node (.leaf w27cc_31) (.leaf w27cc_63))))))
def w27far_0 : List ℤ := [164]
def w27far_1 : List ℤ := [162]
def w27far_2 : List ℤ := [160]
def w27far_3 : List ℤ := [158]
def w27far_4 : List ℤ := [156]
def w27far_5 : List ℤ := [154]
def w27far_6 : List ℤ := [152]
def w27far_7 : List ℤ := [150]
def w27far_8 : List ℤ := [150]
def w27far_9 : List ℤ := [150]
def w27far_10 : List ℤ := [150]
def w27far_11 : List ℤ := [150]
def w27far_12 : List ℤ := [150]
def w27far_13 : List ℤ := [150]
def w27far_14 : List ℤ := [150]
def w27far_15 : List ℤ := [150]
def w27far_16 : List ℤ := [150]
def w27far_17 : List ℤ := [150]
def w27far_18 : List ℤ := [150]
def w27far_19 : List ℤ := [150]
def w27far_20 : List ℤ := [150]
def w27far_21 : List ℤ := [150]
def w27far_22 : List ℤ := [150]
def w27far_23 : List ℤ := [150]
def w27far_24 : List ℤ := [150]
def w27far_25 : List ℤ := [150]
def w27far_26 : List ℤ := [150]
def w27far_27 : List ℤ := [150]
def w27far_28 : List ℤ := [150]
def w27far_29 : List ℤ := [150]
def w27far_30 : List ℤ := [150]
def w27far_31 : List ℤ := [150]
def w27far_32 : List ℤ := [150]
def w27far_33 : List ℤ := [150]
def w27far_34 : List ℤ := [150]
def w27far_35 : List ℤ := [150]
def w27far_36 : List ℤ := [150]
def w27far_37 : List ℤ := [150]
def w27far_38 : List ℤ := [150]
def w27far_39 : List ℤ := [150]
def w27far_40 : List ℤ := [150]
def w27far_41 : List ℤ := [150]
def w27far_42 : List ℤ := [150]
def w27far_43 : List ℤ := [150]
def w27far_44 : List ℤ := [150]
def w27far_45 : List ℤ := [150]
def w27far_46 : List ℤ := [150]
def w27far_47 : List ℤ := [150]
def w27far_48 : List ℤ := [150]
def w27far_49 : List ℤ := [150]
def w27far_50 : List ℤ := [150]
def w27far_51 : List ℤ := [150]
def w27far_52 : List ℤ := [150]
def w27far_53 : List ℤ := [150]
def w27far_54 : List ℤ := [150]
def w27far_55 : List ℤ := [150]
def w27far_56 : List ℤ := [150]
def w27far_57 : List ℤ := [150]
def w27far_58 : List ℤ := [150]
def w27far_59 : List ℤ := [150]
def w27far_60 : List ℤ := [150]
def w27far_61 : List ℤ := [150]
def w27far_62 : List ℤ := [150]
def w27far_63 : List ℤ := [150]
def w27far_64 : List ℤ := [150]
def w27far_65 : List ℤ := [150]
def w27far_66 : List ℤ := [150]
def w27far_67 : List ℤ := [150]
def w27far_68 : List ℤ := [150]
def w27far_69 : List ℤ := [150]
def w27far_70 : List ℤ := [150]
def w27far_71 : List ℤ := [150]
def w27far_72 : List ℤ := [150]
def w27far_73 : List ℤ := [150]
def w27far_74 : List ℤ := [150]
def w27far_75 : List ℤ := [150]
def w27far_76 : List ℤ := [150]
def w27far_77 : List ℤ := [150]
def w27far_78 : List ℤ := [150]
def w27far_79 : List ℤ := [150]
def w27far_80 : List ℤ := [150]
def w27far_81 : List ℤ := [150]
def w27far_82 : List ℤ := [150]
def w27far_83 : List ℤ := [152]
def w27far_84 : List ℤ := [154]
def w27far_85 : List ℤ := [156]
def w27far_86 : List ℤ := [158]
def w27far_87 : List ℤ := [160]
def w27far_88 : List ℤ := [162]
def w27far_89 : List ℤ := [164]
def w27farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w27far_0) (.leaf w27far_64)) (.leaf w27far_32)) (.node (.node (.leaf w27far_16) (.leaf w27far_80)) (.leaf w27far_48))) (.node (.node (.node (.leaf w27far_8) (.leaf w27far_72)) (.leaf w27far_40)) (.node (.node (.leaf w27far_24) (.leaf w27far_88)) (.leaf w27far_56)))) (.node (.node (.node (.node (.leaf w27far_4) (.leaf w27far_68)) (.leaf w27far_36)) (.node (.node (.leaf w27far_20) (.leaf w27far_84)) (.leaf w27far_52))) (.node (.node (.node (.leaf w27far_12) (.leaf w27far_76)) (.leaf w27far_44)) (.node (.leaf w27far_28) (.leaf w27far_60))))) (.node (.node (.node (.node (.node (.leaf w27far_2) (.leaf w27far_66)) (.leaf w27far_34)) (.node (.node (.leaf w27far_18) (.leaf w27far_82)) (.leaf w27far_50))) (.node (.node (.node (.leaf w27far_10) (.leaf w27far_74)) (.leaf w27far_42)) (.node (.leaf w27far_26) (.leaf w27far_58)))) (.node (.node (.node (.node (.leaf w27far_6) (.leaf w27far_70)) (.leaf w27far_38)) (.node (.node (.leaf w27far_22) (.leaf w27far_86)) (.leaf w27far_54))) (.node (.node (.node (.leaf w27far_14) (.leaf w27far_78)) (.leaf w27far_46)) (.node (.leaf w27far_30) (.leaf w27far_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w27far_1) (.leaf w27far_65)) (.leaf w27far_33)) (.node (.node (.leaf w27far_17) (.leaf w27far_81)) (.leaf w27far_49))) (.node (.node (.node (.leaf w27far_9) (.leaf w27far_73)) (.leaf w27far_41)) (.node (.node (.leaf w27far_25) (.leaf w27far_89)) (.leaf w27far_57)))) (.node (.node (.node (.node (.leaf w27far_5) (.leaf w27far_69)) (.leaf w27far_37)) (.node (.node (.leaf w27far_21) (.leaf w27far_85)) (.leaf w27far_53))) (.node (.node (.node (.leaf w27far_13) (.leaf w27far_77)) (.leaf w27far_45)) (.node (.leaf w27far_29) (.leaf w27far_61))))) (.node (.node (.node (.node (.node (.leaf w27far_3) (.leaf w27far_67)) (.leaf w27far_35)) (.node (.node (.leaf w27far_19) (.leaf w27far_83)) (.leaf w27far_51))) (.node (.node (.node (.leaf w27far_11) (.leaf w27far_75)) (.leaf w27far_43)) (.node (.leaf w27far_27) (.leaf w27far_59)))) (.node (.node (.node (.node (.leaf w27far_7) (.leaf w27far_71)) (.leaf w27far_39)) (.node (.node (.leaf w27far_23) (.leaf w27far_87)) (.leaf w27far_55))) (.node (.node (.node (.leaf w27far_15) (.leaf w27far_79)) (.leaf w27far_47)) (.node (.leaf w27far_31) (.leaf w27far_63))))))
def w27Sigma : ℤ := 75534152769453032945745
def w27Mu : ℤ := 5320403682477567728958
def w27C (k i : ℕ) : ℤ := w27ccT.get2 i (i - k)
def w27Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 256, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]
def w27wt (i : ℕ) : ℕ := w27Wt.getD i 1
theorem w27_check : gramBandCheck 90 (64 + 2 * 8) 48 8 8 (scaleBand w27wt w27mbT.get2)
    (scaleBand w27wt w27rbT.get2) (scaleFar w27wt 256 (fun i => w27farT.get2 i 0)) w27Sigma w27C w27Mu = true := by decide +kernel
theorem w27_wt : ∀ i < 90, 0 < w27wt i ∧ w27wt i ≤ 256 := by decide +kernel
theorem w27_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 90, ∀ j < 90, near 8 i j → |W i j - (symm (bandUp 8 w27mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w27rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 90, ∑ j ∈ (range 90).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w27farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w27Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 90, x i ^ 2 ≤ qform 90 W x :=
  gramBand_scaled w27wt 256 (fun i hi => (w27_wt i hi).1) (fun i hi => (w27_wt i hi).2) (by decide)
    (by decide) (by decide) w27_check W hWs hnear hfar x

/-- The centres of the wheels, window by window (`N / 2^60`, the published doubles). -/
def ctrNums_0 : List ℤ := [15859880826855706624, 23644046333414318080, 29307532654698663936]
def ctrNums_1 : List ℤ := [38729610328258756608, 42926953657092194304, 46902438044351004672, 50703515915718672384]
def ctrNums_2 : List ℤ := [57902380884411555840, 61340658458709901312, 64690657721807921152, 67962980141427425280]
def ctrNums_3 : List ℤ := [74307379478949478400, 77392411191055155200, 80426284569242435584, 83413266305989492736]
def ctrNums_4 : List ℤ := [89260819259489288192, 92127417221417205760, 94959324510637735936, 97758754357575319552, 100527685477282430976]
def ctrNums_5 : List ℤ := [105980990611689275392, 108668424751843065856, 111331522561219198976, 113971493603948675072, 116589446375279067136, 119186399903918587904, 121763293685002567680, 124320996229283184640]
def ctrNums_6 : List ℤ := [129381990129101930496, 131886725446183518208, 134375167974106202112, 136847924963756949504, 139305565170798624768, 141748622239253577728]
def ctrNums_7 : List ℤ := [148995165303801151488, 151384622745572409344, 153761733308448571392, 156126873081351962624, 158480398533514100736, 160822647941241405440, 163153942682951286784, 165474588417111982080, 167784876155830861824, 170085083245223510016, 172375474262314909696, 174656301837037469696, 176927807406868168704, 179190221910762455040, 181443766428276588544, 183688652769104396288, 185925084017672650752, 188153255036933472256, 190373352935046709248, 192585557498256457728, 194790041592921849856]
def ctrNums_8 : List ℤ := [201358803603239993344, 203534008647241662464, 205702265981596991488, 207863713972283113472, 210018486209051623424]
def ctrNums_9 : List ℤ := [216444017420104499200, 218573334835623428096, 220696580436927512576, 222813863558056312832, 224925290112373293056, 227030962743362093056]
def ctrNums_10 : List ℤ := [233314437415792181248, 235398060207457304576, 237476397957938839552, 239549536419443343360, 241617558920979873792, 243680546465006649344, 245738577819130429440, 247791729603166339072, 249840076371843481600, 251883690693421301760, 253922643224461934592, 255957002780987817984, 257986836406236577792, 260012209435211005952, 262033185556209270784, 264049826869506211840, 266062193943347101696, 268070345867403132928, 270074340303828746240, 272074233536052133888, 274070080515420815360, 276061934905817563136, 278049849126354157568, 280033874392243470336, 282014060753945034752]
def ctrNums_11 : List ℤ := [287932070224074276864, 289897379459218997248, 291859083831148347392, 293817227137706557440, 295771852244484620288, 297723001112942739456, 299670714827439472640]
def ctrNums_12 : List ℤ := [305493643273097838592, 307428010562408808448, 309359135838873976832, 311287055436853936128, 313211804976228925440, 315133419382329835520, 317051932905153232896, 318967379137890353152, 320879791034801192960]
def ctrNums_13 : List ℤ := [326599141027215048704, 328499732936005779456, 330397446279455834112, 332292310520275795968, 334184354591215976448, 336073606908603400192, 337960095385434652672, 339843847444038680576]
def ctrNums_14 : List ℤ := [345478952228320968704, 347352023444612513792, 349222488409650757632, 351090371845772541952, 352955698062642905088, 354818490967045963776]
def ctrNums_15 : List ℤ := [360391903027383631872, 362244794018343813120, 364095265509852446720, 365943339180984238080, 367789036368668065792, 369632378075366883328, 371473384976535126016, 373312077427860963328, 375148475472301981696, 376982598846920065024, 378814466989523861504, 380644099045124669440, 382471513872212295680, 384296730048857243648, 386119765878644736000, 387940639396446863360, 389759368374037184512, 391575970325554528256, 393390462512819077120]
def ctrNums_16 : List ℤ := [398821449430242689024, 400627670310604832768, 402431864127452610560, 404234046732719226880, 406034233759512199168, 407832440626415927296]
def ctrNums_17 : List ℤ := [413215331323095810048, 415005767590365888512, 416794297715926237184, 418580935915673878528, 420365696218216857600, 422148592468390969344, 423929638330689388544, 425708847292610772992]
def ctrNums_18 : List ℤ := [431035585064244871168, 432807577872478175232, 434577798674574213120, 436346259962020954112, 438112974070620618752, 439877953183255756800, 441641209332591624192, 443402754403717218304, 445162600136725757952, 446920758129237426176, 448677239838864375808]
def ctrNums_19 : List ℤ := [453936739796682801152, 455686628233978249216, 457434895658842587136, 459181552737627275264, 460926610012469329920, 462670077903355183104, 464411966710139584512, 466152286614521511936, 467891047681977810944, 469628259863656398848, 471363932998228639744, 473098076813703708672, 474830700929204486144, 476561814856706949120, 478291428002743189504]
def ctrNums_20 : List ℤ := [483471355270509887488, 485195057304798167040, 486917304065829371904, 488638104361336766464, 490357466904597889024, 492075400315880800256, 493791913123861495808, 495507013767013138432, 497220710594968027136, 498933011869853220864, 500643925767599816704, 502353460379226931200, 504061623712100974592, 505768423691170676736, 507473868160178388992, 509177964882848579584, 510880721544053456896, 512582145750956834816]
def ctrNums_21 : List ℤ := [517678498575290728448, 519374667521299316736, 521069540921753468928, 522763125940415365120, 524455429670770180096, 526146459137010696192, 527836221295004286976, 529524723033242730496, 531211971173774262272, 532897972473119440896, 534582733623170433024, 536266261252074373120, 537948561925100863488, 539629642145494728704, 541309508355312844800, 542988166936247402496, 544665624210433769472, 546341886441245179904, 548016959834073268224, 549690850537095102464, 551363564642027241472]
def ctrNums_22 : List ℤ := [556374707454018453504, 558042774980222713856, 559709695545514917888, 561375474917979324416, 563040118814171398144, 564703632899775987712, 566366022790254559232, 568027294051481550848, 569687452200370831360, 571346502705490952192, 573004450987671420928, 574661302420598292480, 576317062331400585216, 577971736001226866688, 579625328665813188608, 581277845516041191424, 582929291698487689216, 584579672315965603840, 586228992428056117248, 587877257051632566272, 589524471161375817728, 591170639690282303488, 592815767530163142656, 594459859532135923712, 596102920507109539840, 597744955226260242432, 599385968421501665280, 601025964785946066944, 602664948974360985600, 604302925603615932416, 605939899253124497408]
def ctrNums_23 : List ℤ := [612477854355176554496, 614109880516270620672, 615740930411420188672, 617371008369661706240, 619000118685877010432, 620628265621178810368, 622255453403290796032, 623881686226921586688]
def ctrNums_24 : List ℤ := [630377150695804108800, 631998670517673394176, 633619259876296097792, 635238922745314803712, 636857663068165111808, 638475484758402662400, 640092391700028719104, 641708387747808411648, 643323476727586750464, 644937662436598743040, 646550948643775578112, 648163339090046877696, 649774837488638230528, 651385447525365579776, 652995172858923974656, 654604017121173831680, 656211983917422608384, 657819076826702807040, 659425299402046177280, 661030655170753855488, 662635147634663489536, 664238780270412300288, 665841556529696866304, 667443479839529500672, 669044553602490302464, 670644781196977504256, 672244165977452838912, 673842711274685202432, 675440420395989073920, 677037296625462542336, 678633343224219435008, 680228563430620528640, 681822960460500566016, 683416537507392651264, 685009297742749761536, 686601244316163375104, 688192380355580002304, 689782708967512997888, 691372233237253718016, 692960956229079269376, 694548880986457374720, 696136010532248485888, 697722347868906061824, 699307895978673700864, 700892657823780175872, 702476636346631847936, 704059834470002458624, 705642255097221349376, 707223901112357879808, 708804775380405452800, 710384880747461738496, 711964220040907325440, 713542796069582012416, 715120611623959265280, 716697669476317921280, 718273972380912713728, 719849523074141519872, 721424324274711560192, 722998378683803631616, 724571688985233326080, 726144257845611724800, 727716087914502553600, 729287181824579600384, 730857542191779676160, 732427171615455838208]
def ctrNums_25 : List ℤ := [738698431289938804736, 740264444416306053120, 741829741855321489408, 743394326094372143104, 744958199605418131456, 746521364845129629696, 748083824255022923776, 749645580261593448448]
def ctrNums_26 : List ℤ := [755885618266235207680, 757443893137110466560, 759001478855525924864, 760558377746461097984, 762114592120893341696, 763670124275919093760, 765224976494873411584, 766779151047447805952, 768332650189807419392, 769885476164706762752, 771437631201603223552, 772989117516771229696, 774539937313413136384, 776090092781769719808, 777639586099230539776, 779188419430440894464, 780736594927409168384]
def ctrNums_27 : List ℤ := [786922761176636588032, 788467679347574702080, 790011952336792453120, 791555582210739011584, 793098571024041508864, 794640920819601768448, 796182633628693168128, 797723711471054225408, 799264156354984148992, 800803970277434195968, 802343155224100470784, 803881713169515020288, 805419646077135224832, 806956955899433582592, 808493644577985134592, 810029714043555545088, 811565166216186691584, 813100003005282123776, 814634226309692391424, 816167838017797750784, 817700840007591526400, 819233234146762031104, 820765022292773306368, 822296206292945731584, 823826787984535584768, 825356769194813423616, 826886151741142073344, 828414937431053697024, 829943128062325686272, 831470725423057338368, 832997731291742863360, 834524147437347274752, 836049975619377692672, 837575217587957923840, 839099875083898585088, 840623949838768930816, 842147443574967631872, 843670358005791064064, 845192694835504218112, 846714455759407677440, 848235642463905382400, 849756256626572001280, 851276299916219514880, 852795773992961835008, 854314680508281126912, 855833021105091248128, 857350797417801842688, 858868011072381911040, 860384663686421676032, 861900756869194842112, 863416292221720199168, 864931271336822177792, 866445695799190749184, 867959567185441456128, 869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800, 875520682598644449280, 877031268192307642368, 878541311524963483648, 880050814110709972992, 881559777456082386944, 883068203060107149312, 884576092414355963904, 886083447002998767616, 887590268302856552448, 889096557783453532160, 890602316907068522496, 892107547128787107840, 893612249896551317504, 895116426651211137024, 896620078826573529088, 898123207849451978752, 899625815139715645440, 901127902110337859584, 902629470167444226048, 904130520710360203264, 905631055131658027008, 907131074817204027392, 908630581146204504064, 910129575491252256768, 911628059218371149824, 913126033687062511616, 914623500250348519424, 916120460254817812480, 917616915040668352512, 919112865941751332864, 920608314285614825472, 922103261393545592832]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12, ctrNums_13, ctrNums_14, ctrNums_15, ctrNums_16, ctrNums_17, ctrNums_18, ctrNums_19, ctrNums_20, ctrNums_21, ctrNums_22, ctrNums_23, ctrNums_24, ctrNums_25, ctrNums_26, ctrNums_27]
def sizes : List ℕ := [3, 4, 4, 4, 5, 8, 6, 21, 5, 6, 25, 7, 9, 8, 6, 19, 6, 8, 11, 15, 18, 21, 31, 8, 65, 8, 17, 90]
def nw (w : Fin 28) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (432345564227567616 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 2, 2, 51, 19310, 4863636, 4863636, 2, 2, 2, 19, 79, 388, 1396, 3525, 28823, 57896, 129697, 336951, 1026875, 3250333, 10323390, 10323390, 2, 2, 2, 2, 2]
noncomputable def r (w : Fin 28) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 28 → ℝ := ![(w0Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w1Mu : ℝ) / 2 ^ 64, (w2Mu : ℝ) / 2 ^ 64, (w3Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w4Mu : ℝ) / 2 ^ 64, (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w10Mu : ℝ) / 2 ^ 64, (w11Mu : ℝ) / 2 ^ 64, (w12Mu : ℝ) / 2 ^ 64, (w13Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w14Mu : ℝ) / 2 ^ 64, (w15Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w17Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w18Mu : ℝ) / 2 ^ 64, (w19Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w20Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w21Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w22Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w23Mu : ℝ) / 2 ^ 64, (w24Mu : ℝ) / 2 ^ 64, (w25Mu : ℝ) / 2 ^ 64, (w26Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w27Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 81182917518273431

noncomputable def mbT : Fin 28 → RowTree := ![w0mbT, w1mbT, w2mbT, w3mbT, w4mbT, w5mbT, w6mbT, w7mbT, w8mbT, w9mbT, w10mbT, w11mbT, w12mbT, w13mbT, w14mbT, w15mbT, w16mbT, w17mbT, w18mbT, w19mbT, w20mbT, w21mbT, w22mbT, w23mbT, w24mbT, w25mbT, w26mbT, w27mbT]
noncomputable def rbT : Fin 28 → RowTree := ![w0rbT, w1rbT, w2rbT, w3rbT, w4rbT, w5rbT, w6rbT, w7rbT, w8rbT, w9rbT, w10rbT, w11rbT, w12rbT, w13rbT, w14rbT, w15rbT, w16rbT, w17rbT, w18rbT, w19rbT, w20rbT, w21rbT, w22rbT, w23rbT, w24rbT, w25rbT, w26rbT, w27rbT]
noncomputable def farT : Fin 28 → RowTree := ![w0farT, w1farT, w2farT, w3farT, w4farT, w5farT, w6farT, w7farT, w8farT, w9farT, w10farT, w11farT, w12farT, w13farT, w14farT, w15farT, w16farT, w17farT, w18farT, w19farT, w20farT, w21farT, w22farT, w23farT, w24farT, w25farT, w26farT, w27farT]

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
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)| ≤
      (w5farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 5 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)) (fun _ _ => rfl) _
    (w5_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc6 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)| ≤
      (w6farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 6 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)) (fun _ _ => rfl) _
    (w6_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc7 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 21, ∀ j < 21, near 8 i j → |wheelForm Z S0 (ctrW 7 i) (ctrW 7 j) - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 21, ∑ j ∈ (range 21).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 7 i) (ctrW 7 j)| ≤
      (w7farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 21 → ℝ) :
    μw 7 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 21, ∑ j : Fin 21, wheelForm Z S0 (ctrW 7 i) (ctrW 7 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 7 i) (ctrW 7 j)) (fun _ _ => rfl) _
    (w7_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc8 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 5, ∀ j < 5, near 8 i j → |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)| ≤
      (w8farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 5 → ℝ) :
    μw 8 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) * x i * x j :=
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
    (hW : ∀ i < 25, ∀ j < 25, near 8 i j → |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 25, ∑ j ∈ (range 25).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)| ≤
      (w10farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 25 → ℝ) :
    μw 10 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 25, ∑ j : Fin 25, wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)) (fun _ _ => rfl) _
    (w10_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc11 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 7, ∀ j < 7, near 8 i j → |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 7, ∑ j ∈ (range 7).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)| ≤
      (w11farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 7 → ℝ) :
    μw 11 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 7, ∑ j : Fin 7, wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)) (fun _ _ => rfl) _
    (w11_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc12 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 9, ∀ j < 9, near 8 i j → |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)| ≤
      (w12farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 9 → ℝ) :
    μw 12 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 9, ∑ j : Fin 9, wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)) (fun _ _ => rfl) _
    (w12_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc13 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 13 i) (ctrW 13 j) - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 13 i) (ctrW 13 j)| ≤
      (w13farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 13 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 13 i) (ctrW 13 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 13 i) (ctrW 13 j)) (fun _ _ => rfl) _
    (w13_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc14 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 14 i) (ctrW 14 j) - (symm (bandUp 8 w14mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w14rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 14 i) (ctrW 14 j)| ≤
      (w14farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 14 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 14 i) (ctrW 14 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 14 i) (ctrW 14 j)) (fun _ _ => rfl) _
    (w14_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc15 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 19, ∀ j < 19, near 8 i j → |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 19, ∑ j ∈ (range 19).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)| ≤
      (w15farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 19 → ℝ) :
    μw 15 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 19, ∑ j : Fin 19, wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) * x i * x j :=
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
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)| ≤
      (w17farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 17 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)) (fun _ _ => rfl) _
    (w17_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc18 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 11, ∀ j < 11, near 8 i j → |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)| ≤
      (w18farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 11 → ℝ) :
    μw 18 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 11, ∑ j : Fin 11, wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)) (fun _ _ => rfl) _
    (w18_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc19 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 15, ∀ j < 15, near 8 i j → |wheelForm Z S0 (ctrW 19 i) (ctrW 19 j) - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 15, ∑ j ∈ (range 15).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 19 i) (ctrW 19 j)| ≤
      (w19farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 15 → ℝ) :
    μw 19 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 15, ∑ j : Fin 15, wheelForm Z S0 (ctrW 19 i) (ctrW 19 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 19 i) (ctrW 19 j)) (fun _ _ => rfl) _
    (w19_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc20 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 18, ∀ j < 18, near 8 i j → |wheelForm Z S0 (ctrW 20 i) (ctrW 20 j) - (symm (bandUp 8 w20mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w20rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 20 i) (ctrW 20 j)| ≤
      (w20farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 18 → ℝ) :
    μw 20 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 18, ∑ j : Fin 18, wheelForm Z S0 (ctrW 20 i) (ctrW 20 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 20 i) (ctrW 20 j)) (fun _ _ => rfl) _
    (w20_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc21 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 21, ∀ j < 21, near 8 i j → |wheelForm Z S0 (ctrW 21 i) (ctrW 21 j) - (symm (bandUp 8 w21mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w21rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 21, ∑ j ∈ (range 21).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 21 i) (ctrW 21 j)| ≤
      (w21farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 21 → ℝ) :
    μw 21 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 21, ∑ j : Fin 21, wheelForm Z S0 (ctrW 21 i) (ctrW 21 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 21 i) (ctrW 21 j)) (fun _ _ => rfl) _
    (w21_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc22 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 31, ∀ j < 31, near 8 i j → |wheelForm Z S0 (ctrW 22 i) (ctrW 22 j) - (symm (bandUp 8 w22mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w22rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 31, ∑ j ∈ (range 31).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 22 i) (ctrW 22 j)| ≤
      (w22farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 31 → ℝ) :
    μw 22 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 31, ∑ j : Fin 31, wheelForm Z S0 (ctrW 22 i) (ctrW 22 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 22 i) (ctrW 22 j)) (fun _ _ => rfl) _
    (w22_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc23 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 23 i) (ctrW 23 j) - (symm (bandUp 8 w23mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w23rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 23 i) (ctrW 23 j)| ≤
      (w23farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 23 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 23 i) (ctrW 23 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 23 i) (ctrW 23 j)) (fun _ _ => rfl) _
    (w23_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc24 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 65, ∀ j < 65, near 8 i j → |wheelForm Z S0 (ctrW 24 i) (ctrW 24 j) - (symm (bandUp 8 w24mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w24rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 65, ∑ j ∈ (range 65).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 24 i) (ctrW 24 j)| ≤
      (w24farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 65 → ℝ) :
    μw 24 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 65, ∑ j : Fin 65, wheelForm Z S0 (ctrW 24 i) (ctrW 24 j) * x i * x j :=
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
    (hW : ∀ i < 17, ∀ j < 17, near 8 i j → |wheelForm Z S0 (ctrW 26 i) (ctrW 26 j) - (symm (bandUp 8 w26mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w26rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 17, ∑ j ∈ (range 17).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 26 i) (ctrW 26 j)| ≤
      (w26farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 17 → ℝ) :
    μw 26 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 17, ∑ j : Fin 17, wheelForm Z S0 (ctrW 26 i) (ctrW 26 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 26 i) (ctrW 26 j)) (fun _ _ => rfl) _
    (w26_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc27 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 90, ∀ j < 90, near 8 i j → |wheelForm Z S0 (ctrW 27 i) (ctrW 27 j) - (symm (bandUp 8 w27mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w27rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 90, ∑ j ∈ (range 90).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 27 i) (ctrW 27 j)| ≤
      (w27farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 90 → ℝ) :
    μw 27 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 90, ∑ j : Fin 90, wheelForm Z S0 (ctrW 27 i) (ctrW 27 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 27 i) (ctrW 27 j)) (fun _ _ => rfl) _
    (w27_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem gap : ∀ w : Fin 28, (mucNum : ℝ) / 2 ^ 64 ≤ μw w - r w := by
  intro w; fin_cases w <;> norm_num [μw, r, rNums, mucNum, w0Mu, w1Mu, w2Mu, w3Mu, w4Mu, w5Mu, w6Mu, w7Mu, w8Mu, w9Mu, w10Mu, w11Mu, w12Mu, w13Mu, w14Mu, w15Mu, w16Mu, w17Mu, w18Mu, w19Mu, w20Mu, w21Mu, w22Mu, w23Mu, w24Mu, w25Mu, w26Mu, w27Mu]

theorem mbT_0 : mbT (⟨0, by decide⟩ : Fin 28) = w0mbT := rfl
theorem rbT_0 : rbT (⟨0, by decide⟩ : Fin 28) = w0rbT := rfl
theorem farT_0 : farT (⟨0, by decide⟩ : Fin 28) = w0farT := rfl
theorem mbT_1 : mbT (⟨1, by decide⟩ : Fin 28) = w1mbT := rfl
theorem rbT_1 : rbT (⟨1, by decide⟩ : Fin 28) = w1rbT := rfl
theorem farT_1 : farT (⟨1, by decide⟩ : Fin 28) = w1farT := rfl
theorem mbT_2 : mbT (⟨2, by decide⟩ : Fin 28) = w2mbT := rfl
theorem rbT_2 : rbT (⟨2, by decide⟩ : Fin 28) = w2rbT := rfl
theorem farT_2 : farT (⟨2, by decide⟩ : Fin 28) = w2farT := rfl
theorem mbT_3 : mbT (⟨3, by decide⟩ : Fin 28) = w3mbT := rfl
theorem rbT_3 : rbT (⟨3, by decide⟩ : Fin 28) = w3rbT := rfl
theorem farT_3 : farT (⟨3, by decide⟩ : Fin 28) = w3farT := rfl
theorem mbT_4 : mbT (⟨4, by decide⟩ : Fin 28) = w4mbT := rfl
theorem rbT_4 : rbT (⟨4, by decide⟩ : Fin 28) = w4rbT := rfl
theorem farT_4 : farT (⟨4, by decide⟩ : Fin 28) = w4farT := rfl
theorem mbT_5 : mbT (⟨5, by decide⟩ : Fin 28) = w5mbT := rfl
theorem rbT_5 : rbT (⟨5, by decide⟩ : Fin 28) = w5rbT := rfl
theorem farT_5 : farT (⟨5, by decide⟩ : Fin 28) = w5farT := rfl
theorem mbT_6 : mbT (⟨6, by decide⟩ : Fin 28) = w6mbT := rfl
theorem rbT_6 : rbT (⟨6, by decide⟩ : Fin 28) = w6rbT := rfl
theorem farT_6 : farT (⟨6, by decide⟩ : Fin 28) = w6farT := rfl
theorem mbT_7 : mbT (⟨7, by decide⟩ : Fin 28) = w7mbT := rfl
theorem rbT_7 : rbT (⟨7, by decide⟩ : Fin 28) = w7rbT := rfl
theorem farT_7 : farT (⟨7, by decide⟩ : Fin 28) = w7farT := rfl
theorem mbT_8 : mbT (⟨8, by decide⟩ : Fin 28) = w8mbT := rfl
theorem rbT_8 : rbT (⟨8, by decide⟩ : Fin 28) = w8rbT := rfl
theorem farT_8 : farT (⟨8, by decide⟩ : Fin 28) = w8farT := rfl
theorem mbT_9 : mbT (⟨9, by decide⟩ : Fin 28) = w9mbT := rfl
theorem rbT_9 : rbT (⟨9, by decide⟩ : Fin 28) = w9rbT := rfl
theorem farT_9 : farT (⟨9, by decide⟩ : Fin 28) = w9farT := rfl
theorem mbT_10 : mbT (⟨10, by decide⟩ : Fin 28) = w10mbT := rfl
theorem rbT_10 : rbT (⟨10, by decide⟩ : Fin 28) = w10rbT := rfl
theorem farT_10 : farT (⟨10, by decide⟩ : Fin 28) = w10farT := rfl
theorem mbT_11 : mbT (⟨11, by decide⟩ : Fin 28) = w11mbT := rfl
theorem rbT_11 : rbT (⟨11, by decide⟩ : Fin 28) = w11rbT := rfl
theorem farT_11 : farT (⟨11, by decide⟩ : Fin 28) = w11farT := rfl
theorem mbT_12 : mbT (⟨12, by decide⟩ : Fin 28) = w12mbT := rfl
theorem rbT_12 : rbT (⟨12, by decide⟩ : Fin 28) = w12rbT := rfl
theorem farT_12 : farT (⟨12, by decide⟩ : Fin 28) = w12farT := rfl
theorem mbT_13 : mbT (⟨13, by decide⟩ : Fin 28) = w13mbT := rfl
theorem rbT_13 : rbT (⟨13, by decide⟩ : Fin 28) = w13rbT := rfl
theorem farT_13 : farT (⟨13, by decide⟩ : Fin 28) = w13farT := rfl
theorem mbT_14 : mbT (⟨14, by decide⟩ : Fin 28) = w14mbT := rfl
theorem rbT_14 : rbT (⟨14, by decide⟩ : Fin 28) = w14rbT := rfl
theorem farT_14 : farT (⟨14, by decide⟩ : Fin 28) = w14farT := rfl
theorem mbT_15 : mbT (⟨15, by decide⟩ : Fin 28) = w15mbT := rfl
theorem rbT_15 : rbT (⟨15, by decide⟩ : Fin 28) = w15rbT := rfl
theorem farT_15 : farT (⟨15, by decide⟩ : Fin 28) = w15farT := rfl
theorem mbT_16 : mbT (⟨16, by decide⟩ : Fin 28) = w16mbT := rfl
theorem rbT_16 : rbT (⟨16, by decide⟩ : Fin 28) = w16rbT := rfl
theorem farT_16 : farT (⟨16, by decide⟩ : Fin 28) = w16farT := rfl
theorem mbT_17 : mbT (⟨17, by decide⟩ : Fin 28) = w17mbT := rfl
theorem rbT_17 : rbT (⟨17, by decide⟩ : Fin 28) = w17rbT := rfl
theorem farT_17 : farT (⟨17, by decide⟩ : Fin 28) = w17farT := rfl
theorem mbT_18 : mbT (⟨18, by decide⟩ : Fin 28) = w18mbT := rfl
theorem rbT_18 : rbT (⟨18, by decide⟩ : Fin 28) = w18rbT := rfl
theorem farT_18 : farT (⟨18, by decide⟩ : Fin 28) = w18farT := rfl
theorem mbT_19 : mbT (⟨19, by decide⟩ : Fin 28) = w19mbT := rfl
theorem rbT_19 : rbT (⟨19, by decide⟩ : Fin 28) = w19rbT := rfl
theorem farT_19 : farT (⟨19, by decide⟩ : Fin 28) = w19farT := rfl
theorem mbT_20 : mbT (⟨20, by decide⟩ : Fin 28) = w20mbT := rfl
theorem rbT_20 : rbT (⟨20, by decide⟩ : Fin 28) = w20rbT := rfl
theorem farT_20 : farT (⟨20, by decide⟩ : Fin 28) = w20farT := rfl
theorem mbT_21 : mbT (⟨21, by decide⟩ : Fin 28) = w21mbT := rfl
theorem rbT_21 : rbT (⟨21, by decide⟩ : Fin 28) = w21rbT := rfl
theorem farT_21 : farT (⟨21, by decide⟩ : Fin 28) = w21farT := rfl
theorem mbT_22 : mbT (⟨22, by decide⟩ : Fin 28) = w22mbT := rfl
theorem rbT_22 : rbT (⟨22, by decide⟩ : Fin 28) = w22rbT := rfl
theorem farT_22 : farT (⟨22, by decide⟩ : Fin 28) = w22farT := rfl
theorem mbT_23 : mbT (⟨23, by decide⟩ : Fin 28) = w23mbT := rfl
theorem rbT_23 : rbT (⟨23, by decide⟩ : Fin 28) = w23rbT := rfl
theorem farT_23 : farT (⟨23, by decide⟩ : Fin 28) = w23farT := rfl
theorem mbT_24 : mbT (⟨24, by decide⟩ : Fin 28) = w24mbT := rfl
theorem rbT_24 : rbT (⟨24, by decide⟩ : Fin 28) = w24rbT := rfl
theorem farT_24 : farT (⟨24, by decide⟩ : Fin 28) = w24farT := rfl
theorem mbT_25 : mbT (⟨25, by decide⟩ : Fin 28) = w25mbT := rfl
theorem rbT_25 : rbT (⟨25, by decide⟩ : Fin 28) = w25rbT := rfl
theorem farT_25 : farT (⟨25, by decide⟩ : Fin 28) = w25farT := rfl
theorem mbT_26 : mbT (⟨26, by decide⟩ : Fin 28) = w26mbT := rfl
theorem rbT_26 : rbT (⟨26, by decide⟩ : Fin 28) = w26rbT := rfl
theorem farT_26 : farT (⟨26, by decide⟩ : Fin 28) = w26farT := rfl
theorem mbT_27 : mbT (⟨27, by decide⟩ : Fin 28) = w27mbT := rfl
theorem rbT_27 : rbT (⟨27, by decide⟩ : Fin 28) = w27rbT := rfl
theorem farT_27 : farT (⟨27, by decide⟩ : Fin 28) = w27farT := rfl

attribute [local irreducible] Topimatic.GramCertificate.wheelForm Topimatic.GramCertificate.RowTree.get2
  Topimatic.GramCertificate.symm Topimatic.GramCertificate.bandUp Topimatic.GramCertificate.near ctrW S0

/-- **§ 7.4, S = 0.375, X = 100000000: `W ⪰ μ_c I` on the 438 wheels**, under the boxes of the windows
and the cross row sums. Each window is certified by T12; the gluing is `windows_by_margin` (T12_15). -/
theorem margin_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ w : Fin 28, ∀ i < nw w, ∀ j < nw w, near 8 i j →
      |wheelForm Z S0 (ctrW w i) (ctrW w j) - (symm (bandUp 8 (mbT w).get2) i j : ℝ) / 2 ^ 64| ≤
        |(symm (bandUp 8 (rbT w).get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ w : Fin 28, ∀ i < nw w, ∑ j ∈ (range (nw w)).filter (fun j => ¬ near 8 i j),
      |wheelForm Z S0 (ctrW w i) (ctrW w j)| ≤ ((farT w).get2 i 0 : ℝ) / 2 ^ 64)
    (hr : ∀ p : (Σ w, Fin (nw w)), ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1),
      |wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2)| ≤ r p.1)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    (mucNum : ℝ) / 2 ^ 64 * ∑ p, x p ^ 2 ≤
      ∑ p : (Σ w, Fin (nw w)), ∑ q : (Σ w, Fin (nw w)), wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2) * x p * x q := by
  refine gram_windows_by_margin nw (fun p q => wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2))
    (fun p q => wheelForm_symm Z _ _ _) μw r _ ?_ hr gap x
  intro w; fin_cases w
  · have hWw := hW (⟨0, by decide⟩ : Fin 28)
    have hFw := hF (⟨0, by decide⟩ : Fin 28)
    simp only [mbT_0, rbT_0] at hWw
    simp only [farT_0] at hFw
    exact loc0 Z hWw hFw
  · have hWw := hW (⟨1, by decide⟩ : Fin 28)
    have hFw := hF (⟨1, by decide⟩ : Fin 28)
    simp only [mbT_1, rbT_1] at hWw
    simp only [farT_1] at hFw
    exact loc1 Z hWw hFw
  · have hWw := hW (⟨2, by decide⟩ : Fin 28)
    have hFw := hF (⟨2, by decide⟩ : Fin 28)
    simp only [mbT_2, rbT_2] at hWw
    simp only [farT_2] at hFw
    exact loc2 Z hWw hFw
  · have hWw := hW (⟨3, by decide⟩ : Fin 28)
    have hFw := hF (⟨3, by decide⟩ : Fin 28)
    simp only [mbT_3, rbT_3] at hWw
    simp only [farT_3] at hFw
    exact loc3 Z hWw hFw
  · have hWw := hW (⟨4, by decide⟩ : Fin 28)
    have hFw := hF (⟨4, by decide⟩ : Fin 28)
    simp only [mbT_4, rbT_4] at hWw
    simp only [farT_4] at hFw
    exact loc4 Z hWw hFw
  · have hWw := hW (⟨5, by decide⟩ : Fin 28)
    have hFw := hF (⟨5, by decide⟩ : Fin 28)
    simp only [mbT_5, rbT_5] at hWw
    simp only [farT_5] at hFw
    exact loc5 Z hWw hFw
  · have hWw := hW (⟨6, by decide⟩ : Fin 28)
    have hFw := hF (⟨6, by decide⟩ : Fin 28)
    simp only [mbT_6, rbT_6] at hWw
    simp only [farT_6] at hFw
    exact loc6 Z hWw hFw
  · have hWw := hW (⟨7, by decide⟩ : Fin 28)
    have hFw := hF (⟨7, by decide⟩ : Fin 28)
    simp only [mbT_7, rbT_7] at hWw
    simp only [farT_7] at hFw
    exact loc7 Z hWw hFw
  · have hWw := hW (⟨8, by decide⟩ : Fin 28)
    have hFw := hF (⟨8, by decide⟩ : Fin 28)
    simp only [mbT_8, rbT_8] at hWw
    simp only [farT_8] at hFw
    exact loc8 Z hWw hFw
  · have hWw := hW (⟨9, by decide⟩ : Fin 28)
    have hFw := hF (⟨9, by decide⟩ : Fin 28)
    simp only [mbT_9, rbT_9] at hWw
    simp only [farT_9] at hFw
    exact loc9 Z hWw hFw
  · have hWw := hW (⟨10, by decide⟩ : Fin 28)
    have hFw := hF (⟨10, by decide⟩ : Fin 28)
    simp only [mbT_10, rbT_10] at hWw
    simp only [farT_10] at hFw
    exact loc10 Z hWw hFw
  · have hWw := hW (⟨11, by decide⟩ : Fin 28)
    have hFw := hF (⟨11, by decide⟩ : Fin 28)
    simp only [mbT_11, rbT_11] at hWw
    simp only [farT_11] at hFw
    exact loc11 Z hWw hFw
  · have hWw := hW (⟨12, by decide⟩ : Fin 28)
    have hFw := hF (⟨12, by decide⟩ : Fin 28)
    simp only [mbT_12, rbT_12] at hWw
    simp only [farT_12] at hFw
    exact loc12 Z hWw hFw
  · have hWw := hW (⟨13, by decide⟩ : Fin 28)
    have hFw := hF (⟨13, by decide⟩ : Fin 28)
    simp only [mbT_13, rbT_13] at hWw
    simp only [farT_13] at hFw
    exact loc13 Z hWw hFw
  · have hWw := hW (⟨14, by decide⟩ : Fin 28)
    have hFw := hF (⟨14, by decide⟩ : Fin 28)
    simp only [mbT_14, rbT_14] at hWw
    simp only [farT_14] at hFw
    exact loc14 Z hWw hFw
  · have hWw := hW (⟨15, by decide⟩ : Fin 28)
    have hFw := hF (⟨15, by decide⟩ : Fin 28)
    simp only [mbT_15, rbT_15] at hWw
    simp only [farT_15] at hFw
    exact loc15 Z hWw hFw
  · have hWw := hW (⟨16, by decide⟩ : Fin 28)
    have hFw := hF (⟨16, by decide⟩ : Fin 28)
    simp only [mbT_16, rbT_16] at hWw
    simp only [farT_16] at hFw
    exact loc16 Z hWw hFw
  · have hWw := hW (⟨17, by decide⟩ : Fin 28)
    have hFw := hF (⟨17, by decide⟩ : Fin 28)
    simp only [mbT_17, rbT_17] at hWw
    simp only [farT_17] at hFw
    exact loc17 Z hWw hFw
  · have hWw := hW (⟨18, by decide⟩ : Fin 28)
    have hFw := hF (⟨18, by decide⟩ : Fin 28)
    simp only [mbT_18, rbT_18] at hWw
    simp only [farT_18] at hFw
    exact loc18 Z hWw hFw
  · have hWw := hW (⟨19, by decide⟩ : Fin 28)
    have hFw := hF (⟨19, by decide⟩ : Fin 28)
    simp only [mbT_19, rbT_19] at hWw
    simp only [farT_19] at hFw
    exact loc19 Z hWw hFw
  · have hWw := hW (⟨20, by decide⟩ : Fin 28)
    have hFw := hF (⟨20, by decide⟩ : Fin 28)
    simp only [mbT_20, rbT_20] at hWw
    simp only [farT_20] at hFw
    exact loc20 Z hWw hFw
  · have hWw := hW (⟨21, by decide⟩ : Fin 28)
    have hFw := hF (⟨21, by decide⟩ : Fin 28)
    simp only [mbT_21, rbT_21] at hWw
    simp only [farT_21] at hFw
    exact loc21 Z hWw hFw
  · have hWw := hW (⟨22, by decide⟩ : Fin 28)
    have hFw := hF (⟨22, by decide⟩ : Fin 28)
    simp only [mbT_22, rbT_22] at hWw
    simp only [farT_22] at hFw
    exact loc22 Z hWw hFw
  · have hWw := hW (⟨23, by decide⟩ : Fin 28)
    have hFw := hF (⟨23, by decide⟩ : Fin 28)
    simp only [mbT_23, rbT_23] at hWw
    simp only [farT_23] at hFw
    exact loc23 Z hWw hFw
  · have hWw := hW (⟨24, by decide⟩ : Fin 28)
    have hFw := hF (⟨24, by decide⟩ : Fin 28)
    simp only [mbT_24, rbT_24] at hWw
    simp only [farT_24] at hFw
    exact loc24 Z hWw hFw
  · have hWw := hW (⟨25, by decide⟩ : Fin 28)
    have hFw := hF (⟨25, by decide⟩ : Fin 28)
    simp only [mbT_25, rbT_25] at hWw
    simp only [farT_25] at hFw
    exact loc25 Z hWw hFw
  · have hWw := hW (⟨26, by decide⟩ : Fin 28)
    have hFw := hF (⟨26, by decide⟩ : Fin 28)
    simp only [mbT_26, rbT_26] at hWw
    simp only [farT_26] at hFw
    exact loc26 Z hWw hFw
  · have hWw := hW (⟨27, by decide⟩ : Fin 28)
    have hFw := hF (⟨27, by decide⟩ : Fin 28)
    simp only [mbT_27, rbT_27] at hWw
    simp only [farT_27] at hFw
    exact loc27 Z hWw hFw

end Topimatic.WindowsByMargin_n1_0_375_100000000
