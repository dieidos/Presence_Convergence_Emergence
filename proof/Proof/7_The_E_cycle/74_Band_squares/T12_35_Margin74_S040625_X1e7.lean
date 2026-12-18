/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.40625, X = 10000000, 19 windows, 467 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_40625_10000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [15446373192735898380, 0, 0, 0, 0, 0, 0, 0]
def w0mb_1 : List ℤ := [7455390785003039379, 1, 0, 0, 0, 0, 0, 0]
def w0mb_2 : List ℤ := [13341962132186330852, 19068, 0, 0, 0, 0, 0, 0]
def w0mb_3 : List ℤ := [1433297408301634442, (-1021121), 0, 0, 0, 0, 0, 0]
def w0mb_4 : List ℤ := [2671678198104228956, 27069344, 0, 0, 0, 0, 0, 0]
def w0mb_5 : List ℤ := [17342111093108557758, 101491180, 0, 0, 0, 0, 0, 0]
def w0mb_6 : List ℤ := [26213777836522281732, 6820009104, 0, 0, 0, 0, 0, 0]
def w0mb_7 : List ℤ := [2837236874407681290, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .node (.node (.node (.leaf w0mb_0) (.leaf w0mb_4)) (.node (.leaf w0mb_2) (.leaf w0mb_6))) (.node (.node (.leaf w0mb_1) (.leaf w0mb_5)) (.node (.leaf w0mb_3) (.leaf w0mb_7)))
def w0rb_0 : List ℤ := [1138704380099297281, 2, 2, 2, 2, 2, 2, 2]
def w0rb_1 : List ℤ := [1138704377951813633, 153, 2, 2, 2, 2, 2, 0]
def w0rb_2 : List ℤ := [1138704380099297281, 1096405, 2, 2, 2, 2, 0, 0]
def w0rb_3 : List ℤ := [1138704377951813633, 114276349, 2, 2, 2, 0, 0, 0]
def w0rb_4 : List ℤ := [1138704377951813633, 2172707953, 2, 2, 0, 0, 0, 0]
def w0rb_5 : List ℤ := [1138704377951813633, 17155526689, 2, 0, 0, 0, 0, 0]
def w0rb_6 : List ℤ := [1138704380099297281, 80474905601, 0, 0, 0, 0, 0, 0]
def w0rb_7 : List ℤ := [1138704377951813633, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .node (.node (.node (.leaf w0rb_0) (.leaf w0rb_4)) (.node (.leaf w0rb_2) (.leaf w0rb_6))) (.node (.node (.leaf w0rb_1) (.leaf w0rb_5)) (.node (.leaf w0rb_3) (.leaf w0rb_7)))
def w0cc_0 : List ℤ := [118786058321848]
def w0cc_1 : List ℤ := [74363133526743, 0]
def w0cc_2 : List ℤ := [108860155617374, 0, 0]
def w0cc_3 : List ℤ := [3557059784055, 0, 0, 0]
def w0cc_4 : List ℤ := [19834398069754, (-615), 0, 0, 0]
def w0cc_5 : List ℤ := [127065576393317, 1465, 0, 0, 0, 0]
def w0cc_6 : List ℤ := [160223407306101, 858, 0, 0, 0, 0, 0]
def w0cc_7 : List ℤ := [23899174421549, 45704, 0, 0, 0, 0, 0, 0]
def w0ccT : RowTree := .node (.node (.node (.leaf w0cc_0) (.leaf w0cc_4)) (.node (.leaf w0cc_2) (.leaf w0cc_6))) (.node (.node (.leaf w0cc_1) (.leaf w0cc_5)) (.node (.leaf w0cc_3) (.leaf w0cc_7)))
def w0far_0 : List ℤ := [0]
def w0far_1 : List ℤ := [0]
def w0far_2 : List ℤ := [0]
def w0far_3 : List ℤ := [0]
def w0far_4 : List ℤ := [0]
def w0far_5 : List ℤ := [0]
def w0far_6 : List ℤ := [0]
def w0far_7 : List ℤ := [0]
def w0farT : RowTree := .node (.node (.node (.leaf w0far_0) (.leaf w0far_4)) (.node (.leaf w0far_2) (.leaf w0far_6))) (.node (.node (.leaf w0far_1) (.leaf w0far_5)) (.node (.leaf w0far_3) (.leaf w0far_7)))
def w0Sigma : ℤ := 93739514462123693039943
def w0Mu : ℤ := 19113384344891104908251
def w0C (k i : ℕ) : ℤ := w0ccT.get2 i (i - k)
def w0Wt : List ℕ := [128, 128, 128, 256, 128, 128, 128, 128]
def w0wt (i : ℕ) : ℕ := w0Wt.getD i 1
theorem w0_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w0wt w0mbT.get2)
    (scaleBand w0wt w0rbT.get2) (scaleFar w0wt 256 (fun i => w0farT.get2 i 0)) w0Sigma w0C w0Mu = true := by decide +kernel
theorem w0_wt : ∀ i < 8, 0 < w0wt i ∧ w0wt i ≤ 256 := by decide +kernel
theorem w0_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w0farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w0Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w0wt 256 (fun i hi => (w0_wt i hi).1) (fun i hi => (w0_wt i hi).2) (by decide)
    (by decide) (by decide) w0_check W hWs hnear hfar x

def w1mb_0 : List ℤ := [10916512195368462867, 17076012057, 0, 0, 0, 0, 0, 0]
def w1mb_1 : List ℤ := [26458920833856156686, (-28967295551), 0, 0, 0, 0, 0, 0]
def w1mb_2 : List ℤ := [18615831435301260231, 174505088538, 0, 0, 0, 0, 0, 0]
def w1mb_3 : List ℤ := [14081353162264509366, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .node (.node (.leaf w1mb_0) (.leaf w1mb_2)) (.node (.leaf w1mb_1) (.leaf w1mb_3))
def w1rb_0 : List ℤ := [1138704377951813633, 1605268019201, 2, 2, 0, 0, 0, 0]
def w1rb_1 : List ℤ := [1138704380099297281, 3177856208897, 2, 0, 0, 0, 0, 0]
def w1rb_2 : List ℤ := [1138704377951813633, 5711148048385, 0, 0, 0, 0, 0, 0]
def w1rb_3 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .node (.node (.leaf w1rb_0) (.leaf w1rb_2)) (.node (.leaf w1rb_1) (.leaf w1rb_3))
def w1cc_0 : List ℤ := [20492768946095]
def w1cc_1 : List ℤ := [259179622510024, 3578868]
def w1cc_2 : List ℤ := [182997941607670, (-480027), 0]
def w1cc_3 : List ℤ := [118375776175254, 4095640, 0, 0]
def w1ccT : RowTree := .node (.node (.leaf w1cc_0) (.leaf w1cc_2)) (.node (.leaf w1cc_1) (.leaf w1cc_3))
def w1far_0 : List ℤ := [0]
def w1far_1 : List ℤ := [0]
def w1far_2 : List ℤ := [0]
def w1far_3 : List ℤ := [0]
def w1farT : RowTree := .node (.node (.leaf w1far_0) (.leaf w1far_2)) (.node (.leaf w1far_1) (.leaf w1far_3))
def w1Sigma : ℤ := 10818741416983214125
def w1Mu : ℤ := 9680028150027012365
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

def w2mb_0 : List ℤ := [2601989625151732677, 45011774268525, 0, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [36386205411467826698, 760894094683, 33, 0, 0, 0, 0, 0]
def w2mb_2 : List ℤ := [28080835781574258273, 2507565304696, 0, 0, 0, 0, 0, 0]
def w2mb_3 : List ℤ := [22766692282241303583, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.node (.leaf w2mb_0) (.leaf w2mb_2)) (.node (.leaf w2mb_1) (.leaf w2mb_3))
def w2rb_0 : List ℤ := [1138704377951813633, 22182764281857, 810, 2, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [1138704377951813633, 31691518705665, 3, 0, 0, 0, 0, 0]
def w2rb_2 : List ℤ := [1138704380099297281, 43719351533569, 0, 0, 0, 0, 0, 0]
def w2rb_3 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.node (.leaf w2rb_0) (.leaf w2rb_2)) (.node (.leaf w2rb_1) (.leaf w2rb_3))
def w2cc_0 : List ℤ := [7927628041922]
def w2cc_1 : List ℤ := [112682667168358, 8620874884]
def w2cc_2 : List ℤ := [90771333173953, 3624467, 0]
def w2cc_3 : List ℤ := [73396541724714, 14827933, 0, 0]
def w2ccT : RowTree := .node (.node (.leaf w2cc_0) (.leaf w2cc_2)) (.node (.leaf w2cc_1) (.leaf w2cc_3))
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2far_2 : List ℤ := [0]
def w2far_3 : List ℤ := [0]
def w2farT : RowTree := .node (.node (.leaf w2far_0) (.leaf w2far_2)) (.node (.leaf w2far_1) (.leaf w2far_3))
def w2Sigma : ℤ := 43408644758542676519615201
def w2Mu : ℤ := 24304223883346503482780008
def w2C (k i : ℕ) : ℤ := w2ccT.get2 i (i - k)
def w2Wt : List ℕ := [4096, 1448, 1448, 1448]
def w2wt (i : ℕ) : ℕ := w2Wt.getD i 1
theorem w2_check : gramBandCheck 4 (64 + 2 * 12) 48 8 8 (scaleBand w2wt w2mbT.get2)
    (scaleBand w2wt w2rbT.get2) (scaleFar w2wt 4096 (fun i => w2farT.get2 i 0)) w2Sigma w2C w2Mu = true := by decide +kernel
theorem w2_wt : ∀ i < 4, 0 < w2wt i ∧ w2wt i ≤ 4096 := by decide +kernel
theorem w2_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w2mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w2rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w2farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w2Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  gramBand_scaled w2wt 4096 (fun i hi => (w2_wt i hi).1) (fun i hi => (w2_wt i hi).2) (by decide)
    (by decide) (by decide) w2_check W hWs hnear hfar x

def w3mb_0 : List ℤ := [23213456600333469787, 204275577759248, 482, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [5137999307817791760, (-570126905110), 1109, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [6041184765039699987, 328178782517201, 16445, 0, 0, 0, 0, 0]
def w3mb_3 : List ℤ := [36181912593456572203, 1045901604881, 0, 0, 0, 0, 0, 0]
def w3mb_4 : List ℤ := [26677059998528057144, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.node (.leaf w3mb_0) (.leaf w3mb_4)) (.leaf w3mb_2)) (.node (.leaf w3mb_1) (.leaf w3mb_3))
def w3rb_0 : List ℤ := [1138704382246780929, 97596545826817, 98, 2, 2, 0, 0, 0]
def w3rb_1 : List ℤ := [1138704380099297281, 122256903766017, 231, 2, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [1138704380099297281, 150588103065601, 515, 0, 0, 0, 0, 0]
def w3rb_3 : List ℤ := [1138704382246780929, 182743734157313, 0, 0, 0, 0, 0, 0]
def w3rb_4 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.node (.leaf w3rb_0) (.leaf w3rb_4)) (.leaf w3rb_2)) (.node (.leaf w3rb_1) (.leaf w3rb_3))
def w3cc_0 : List ℤ := [278936878143030]
def w3cc_1 : List ℤ := [13105684511181, 3145360096]
def w3cc_2 : List ℤ := [63644979223428, (-186840786), 0]
def w3cc_3 : List ℤ := [365381804955339, 22146556655, 0, 0]
def w3cc_4 : List ℤ := [304436330970161, 12294299, 1, 0, 0]
def w3ccT : RowTree := .node (.node (.node (.leaf w3cc_0) (.leaf w3cc_4)) (.leaf w3cc_2)) (.node (.leaf w3cc_1) (.leaf w3cc_3))
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3far_3 : List ℤ := [0]
def w3far_4 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.node (.leaf w3far_0) (.leaf w3far_4)) (.leaf w3far_2)) (.node (.leaf w3far_1) (.leaf w3far_3))
def w3Sigma : ℤ := 5098122035324386842
def w3Mu : ℤ := 3959084321240348781
def w3C (k i : ℕ) : ℤ := w3ccT.get2 i (i - k)
theorem w3_check : gramBandCheck 5 64 48 8 8 w3mbT.get2 w3rbT.get2 (fun i => w3farT.get2 i 0) w3Sigma w3C w3Mu = true := by
  decide +kernel
theorem w3_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 5, ∀ j < 5, near 8 i j → |W i j - (symm (bandUp 8 w3mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w3rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w3farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w3Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 5, x i ^ 2 ≤ qform 5 W x :=
  (gramBand_blocks (by decide) (by decide) w3_check W hWs hnear hfar).2 x

def w4mb_0 : List ℤ := [5228223462341158341, 1131905479766662, 91695, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [14236829077257564299, 3498913765123791, 26197, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [1997788706707776652, 8099370959653, 765487, 0, 0, 0, 0, 0]
def w4mb_3 : List ℤ := [36775117639645304375, 4707223096744, 1000541, 0, 0, 0, 0, 0]
def w4mb_4 : List ℤ := [29462189358926229139, 83707327288441, 963606, 0, 0, 0, 0, 0]
def w4mb_5 : List ℤ := [17720554867165152699, 604634679427258, 2839239, 0, 0, 0, 0, 0]
def w4mb_6 : List ℤ := [31210395933691047212, 6379228025463648, 0, 0, 0, 0, 0, 0]
def w4mb_7 : List ℤ := [2582354034803593760, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.node (.leaf w4mb_0) (.leaf w4mb_4)) (.node (.leaf w4mb_2) (.leaf w4mb_6))) (.node (.node (.leaf w4mb_1) (.leaf w4mb_5)) (.node (.leaf w4mb_3) (.leaf w4mb_7)))
def w4rb_0 : List ℤ := [1138704380099297281, 303335852212225, 7722, 2, 2, 2, 2, 2]
def w4rb_1 : List ℤ := [1138704382246780929, 351859175849985, 13739, 2, 2, 2, 2, 0]
def w4rb_2 : List ℤ := [1138704380099297281, 404638967791617, 23654, 2, 2, 2, 0, 0]
def w4rb_3 : List ℤ := [1138704380099297281, 461705655615489, 39524, 2, 2, 0, 0, 0]
def w4rb_4 : List ℤ := [1138704380099297281, 523074821160961, 64263, 2, 0, 0, 0, 0]
def w4rb_5 : List ℤ := [1138704382246780929, 588748731449345, 101909, 0, 0, 0, 0, 0]
def w4rb_6 : List ℤ := [1138704382246780929, 658717768941569, 0, 0, 0, 0, 0, 0]
def w4rb_7 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.node (.leaf w4rb_0) (.leaf w4rb_4)) (.node (.leaf w4rb_2) (.leaf w4rb_6))) (.node (.node (.leaf w4rb_1) (.leaf w4rb_5)) (.node (.leaf w4rb_3) (.leaf w4rb_7)))
def w4cc_0 : List ℤ := [93475883991226]
def w4cc_1 : List ℤ := [189808204795351, 36683218441]
def w4cc_2 : List ℤ := [6072072421862, 66493104944, 4]
def w4cc_3 : List ℤ := [322961318459360, 4811413735, 0, 0]
def w4cc_4 : List ℤ := [286618372718783, 44154109, 455, 0, 0]
def w4cc_5 : List ℤ := [215823030263740, 884741298, 9, 0, 0, 0]
def w4cc_6 : List ℤ := [295711541057656, 8486959260, 10, 0, 0, 0, 0]
def w4cc_7 : List ℤ := [26856264546271, 65351671829, 40, 0, 0, 0, 0, 0]
def w4ccT : RowTree := .node (.node (.node (.leaf w4cc_0) (.leaf w4cc_4)) (.node (.leaf w4cc_2) (.leaf w4cc_6))) (.node (.node (.leaf w4cc_1) (.leaf w4cc_5)) (.node (.leaf w4cc_3) (.leaf w4cc_7)))
def w4far_0 : List ℤ := [0]
def w4far_1 : List ℤ := [0]
def w4far_2 : List ℤ := [0]
def w4far_3 : List ℤ := [0]
def w4far_4 : List ℤ := [0]
def w4far_5 : List ℤ := [0]
def w4far_6 : List ℤ := [0]
def w4far_7 : List ℤ := [0]
def w4farT : RowTree := .node (.node (.node (.leaf w4far_0) (.leaf w4far_4)) (.node (.leaf w4far_2) (.leaf w4far_6))) (.node (.node (.leaf w4far_1) (.leaf w4far_5)) (.node (.leaf w4far_3) (.leaf w4far_7)))
def w4Sigma : ℤ := 130364420697001514537861
def w4Mu : ℤ := 55696652784978380888237
def w4C (k i : ℕ) : ℤ := w4ccT.get2 i (i - k)
def w4Wt : List ℕ := [215, 215, 256, 215, 215, 215, 215, 215]
def w4wt (i : ℕ) : ℕ := w4Wt.getD i 1
theorem w4_check : gramBandCheck 8 (64 + 2 * 8) 48 8 8 (scaleBand w4wt w4mbT.get2)
    (scaleBand w4wt w4rbT.get2) (scaleFar w4wt 256 (fun i => w4farT.get2 i 0)) w4Sigma w4C w4Mu = true := by decide +kernel
theorem w4_wt : ∀ i < 8, 0 < w4wt i ∧ w4wt i ≤ 256 := by decide +kernel
theorem w4_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w4mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w4rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w4farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w4Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w4wt 256 (fun i hi => (w4_wt i hi).1) (fun i hi => (w4_wt i hi).2) (by decide)
    (by decide) (by decide) w4_check W hWs hnear hfar x

def w5mb_0 : List ℤ := [17847431338078633233, 61257126032883, 16445200, 0, 0, 0, 0, 0]
def w5mb_1 : List ℤ := [35710715656592081326, 1020257513141966, 13134119, 0, 0, 0, 0, 0]
def w5mb_2 : List ℤ := [19438777960319882073, 13906788320886, 32304046, 0, 0, 0, 0, 0]
def w5mb_3 : List ℤ := [34964632448184748864, 119137802312605, 7762071, 0, 0, 0, 0, 0]
def w5mb_4 : List ℤ := [6231250871037669562, 8136318071464306, 0, 0, 0, 0, 0, 0]
def w5mb_5 : List ℤ := [36891447268789972685, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .node (.node (.node (.leaf w5mb_0) (.leaf w5mb_4)) (.leaf w5mb_2)) (.node (.node (.leaf w5mb_1) (.leaf w5mb_5)) (.leaf w5mb_3))
def w5rb_0 : List ℤ := [1138704382246780929, 894148806705153, 521274, 2, 2, 2, 0, 0]
def w5rb_1 : List ℤ := [1138704380099297281, 981009497587713, 749224, 2, 2, 0, 0, 0]
def w5rb_2 : List ℤ := [1138704382246780929, 1071982527381505, 1060246, 2, 0, 0, 0, 0]
def w5rb_3 : List ℤ := [1138704380099297281, 1167011728064513, 1478821, 0, 0, 0, 0, 0]
def w5rb_4 : List ℤ := [1138704380099297281, 1266036395474945, 0, 0, 0, 0, 0, 0]
def w5rb_5 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .node (.node (.node (.leaf w5rb_0) (.leaf w5rb_4)) (.leaf w5rb_2)) (.node (.node (.leaf w5rb_1) (.leaf w5rb_5)) (.leaf w5rb_3))
def w5cc_0 : List ℤ := [60420351430108]
def w5cc_1 : List ℤ := [175204776409233, 1535113450]
def w5cc_2 : List ℤ := [77835670913694, 8817205572, 412]
def w5cc_3 : List ℤ := [171945562723683, 270529903, 114, 0]
def w5cc_4 : List ℤ := [14787642461349, 1766941193, 1058, 0, 0]
def w5cc_5 : List ℤ := [180228058391873, 1403112392333, 68, 0, 0, 0]
def w5ccT : RowTree := .node (.node (.node (.leaf w5cc_0) (.leaf w5cc_4)) (.leaf w5cc_2)) (.node (.node (.leaf w5cc_1) (.leaf w5cc_5)) (.leaf w5cc_3))
def w5far_0 : List ℤ := [0]
def w5far_1 : List ℤ := [0]
def w5far_2 : List ℤ := [0]
def w5far_3 : List ℤ := [0]
def w5far_4 : List ℤ := [0]
def w5far_5 : List ℤ := [0]
def w5farT : RowTree := .node (.node (.node (.leaf w5far_0) (.leaf w5far_4)) (.leaf w5far_2)) (.node (.node (.leaf w5far_1) (.leaf w5far_5)) (.leaf w5far_3))
def w5Sigma : ℤ := 405034550958122637398179
def w5Mu : ℤ := 330313745935305677782260
def w5C (k i : ℕ) : ℤ := w5ccT.get2 i (i - k)
def w5Wt : List ℕ := [152, 152, 152, 152, 256, 152]
def w5wt (i : ℕ) : ℕ := w5Wt.getD i 1
theorem w5_check : gramBandCheck 6 (64 + 2 * 8) 48 8 8 (scaleBand w5wt w5mbT.get2)
    (scaleBand w5wt w5rbT.get2) (scaleFar w5wt 256 (fun i => w5farT.get2 i 0)) w5Sigma w5C w5Mu = true := by decide +kernel
theorem w5_wt : ∀ i < 6, 0 < w5wt i ∧ w5wt i ≤ 256 := by decide +kernel
theorem w5_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w5farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w5wt 256 (fun i hi => (w5_wt i hi).1) (fun i hi => (w5_wt i hi).2) (by decide)
    (by decide) (by decide) w5_check W hWs hnear hfar x

def w6mb_0 : List ℤ := [16268115449420933329, 3277133275138327, 75567195, 0, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [17862003677677426452, 4014790095809197, 159878943, 0, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [27700086665523997043, 20135533022237, 244356905, 0, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [33263486539936587429, 28696140414334979, 25758778, 0, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [2590192187729127804, 255721578564, 31921904, 0, 0, 0, 0, 0]
def w6mb_5 : List ℤ := [2718192742117484865, 32466818958223557, 391766459, 0, 0, 0, 0, 0]
def w6mb_6 : List ℤ := [25664340868940777891, 9412333355048580, 292514912, 0, 0, 0, 0, 0]
def w6mb_7 : List ℤ := [14693927079365969393, 9546182445533413, 324040602, 0, 0, 0, 0, 0]
def w6mb_8 : List ℤ := [13024204439424910127, 9861014252388, 283267954, 0, 0, 0, 0, 0]
def w6mb_9 : List ℤ := [9627461080501967453, 17225612323384931, 1293302875, 0, 0, 0, 0, 0]
def w6mb_10 : List ℤ := [34615438063508552221, 65094725163326, 276210072, 0, 0, 0, 0, 0]
def w6mb_11 : List ℤ := [6238292930386630340, 62201618949850197, 303822675, 0, 0, 0, 0, 0]
def w6mb_12 : List ℤ := [5337378483677390615, 16550493943809118, 799130089, 0, 0, 0, 0, 0]
def w6mb_13 : List ℤ := [11681156059723836567, (-9238994316428), 160997573, 0, 0, 0, 0, 0]
def w6mb_14 : List ℤ := [2061767907632776204, 68638577790900304, 2629289980, 0, 0, 0, 0, 0]
def w6mb_15 : List ℤ := [27506693622950537277, 29931150030241005, 1108027482, 0, 0, 0, 0, 0]
def w6mb_16 : List ℤ := [9431740883223410609, 956148658149430, 4878567412, 0, 0, 0, 0, 0]
def w6mb_17 : List ℤ := [35649698619928661014, 2830360279770492, 5060727495, 0, 0, 0, 0, 0]
def w6mb_18 : List ℤ := [31209283857994220152, 51328100987638, 2423594788, 0, 0, 0, 0, 0]
def w6mb_19 : List ℤ := [13028270043206924496, 23183017520862625, 7177543396, 0, 0, 0, 0, 0]
def w6mb_20 : List ℤ := [32589003180190498042, 2747978214588494, 0, 0, 0, 0, 0, 0]
def w6mb_21 : List ℤ := [32840940599099183975, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.node (.node (.leaf w6mb_0) (.leaf w6mb_16)) (.leaf w6mb_8)) (.node (.node (.leaf w6mb_4) (.leaf w6mb_20)) (.leaf w6mb_12))) (.node (.node (.node (.leaf w6mb_2) (.leaf w6mb_18)) (.leaf w6mb_10)) (.node (.leaf w6mb_6) (.leaf w6mb_14)))) (.node (.node (.node (.node (.leaf w6mb_1) (.leaf w6mb_17)) (.leaf w6mb_9)) (.node (.node (.leaf w6mb_5) (.leaf w6mb_21)) (.leaf w6mb_13))) (.node (.node (.node (.leaf w6mb_3) (.leaf w6mb_19)) (.leaf w6mb_11)) (.node (.leaf w6mb_7) (.leaf w6mb_15))))
def w6rb_0 : List ℤ := [1138704380099297281, 1586422712631297, 4931385, 2, 2, 2, 2, 2]
def w6rb_1 : List ℤ := [1138704380099297281, 1700755020972033, 6481333, 2, 2, 2, 2, 2]
def w6rb_2 : List ℤ := [1138704382246780929, 1818733718798337, 8435418, 2, 2, 2, 2, 2]
def w6rb_3 : List ℤ := [1138704380099297281, 1940283434467329, 10877829, 2, 2, 2, 2, 2]
def w6rb_4 : List ℤ := [1138704380099297281, 2065327886172161, 13905871, 2, 2, 2, 2, 2]
def w6rb_5 : List ℤ := [1138704380099297281, 2193790209097729, 17631292, 2, 2, 2, 2, 2]
def w6rb_6 : List ℤ := [1138704380099297281, 2325593215467521, 22181646, 2, 2, 2, 2, 2]
def w6rb_7 : List ℤ := [1138704382246780929, 2460659631521793, 27701705, 2, 2, 2, 2, 2]
def w6rb_8 : List ℤ := [1138704382246780929, 2598912355467265, 34354907, 2, 2, 2, 2, 2]
def w6rb_9 : List ℤ := [1138704382246780929, 2740274602180609, 42324828, 2, 2, 2, 2, 2]
def w6rb_10 : List ℤ := [1138704380099297281, 2884670098243585, 51816687, 2, 2, 2, 2, 2]
def w6rb_11 : List ℤ := [1138704380099297281, 3032023195189249, 63058862, 2, 2, 2, 2, 2]
def w6rb_12 : List ℤ := [1138704380099297281, 3182259007913985, 76304423, 2, 2, 2, 2, 2]
def w6rb_13 : List ℤ := [1138704382246780929, 3335303544700929, 91832674, 2, 2, 2, 2, 2]
def w6rb_14 : List ℤ := [1138704380099297281, 3491083740774401, 109950691, 2, 2, 2, 2, 2]
def w6rb_15 : List ℤ := [1138704382246780929, 3649527588323329, 130994864, 2, 2, 2, 2, 0]
def w6rb_16 : List ℤ := [1138704382246780929, 3810564170055681, 155332427, 2, 2, 2, 0, 0]
def w6rb_17 : List ℤ := [1138704382246780929, 3974123738890241, 183362968, 2, 2, 0, 0, 0]
def w6rb_18 : List ℤ := [1138704382246780929, 4140137722150913, 215519939, 2, 0, 0, 0, 0]
def w6rb_19 : List ℤ := [1138704382246780929, 4308538801258497, 252272122, 0, 0, 0, 0, 0]
def w6rb_20 : List ℤ := [1138704382246780929, 4479260894953473, 0, 0, 0, 0, 0, 0]
def w6rb_21 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.node (.node (.leaf w6rb_0) (.leaf w6rb_16)) (.leaf w6rb_8)) (.node (.node (.leaf w6rb_4) (.leaf w6rb_20)) (.leaf w6rb_12))) (.node (.node (.node (.leaf w6rb_2) (.leaf w6rb_18)) (.leaf w6rb_10)) (.node (.leaf w6rb_6) (.leaf w6rb_14)))) (.node (.node (.node (.node (.leaf w6rb_1) (.leaf w6rb_17)) (.leaf w6rb_9)) (.node (.node (.leaf w6rb_5) (.leaf w6rb_21)) (.leaf w6rb_13))) (.node (.node (.node (.leaf w6rb_3) (.leaf w6rb_19)) (.leaf w6rb_11)) (.node (.leaf w6rb_7) (.leaf w6rb_15))))
def w6cc_0 : List ℤ := [204764621999288]
def w6cc_1 : List ℤ := [216221930781210, 48483730686]
def w6cc_2 : List ℤ := [276685241948060, 56249666701, 1118]
def w6cc_3 : List ℤ := [305626852772384, 220462123, 2240, 0]
def w6cc_4 : List ℤ := [22027669180931, 284438794878, 2675, 0, 0]
def w6cc_5 : List ℤ := [29534661423299, 35168645, 255, 0, 0, 0]
def w6cc_6 : List ℤ := [265280070277919, 3330156113500, 4390, 0, 0, 0, 0]
def w6cc_7 : List ℤ := [192743343660151, 107485411783, 40184, 0, 0, 0, 0, 0]
def w6cc_8 : List ℤ := [179139323254068, 150040047168, 3340, 0, 0, 0, 0, 0]
def w6cc_9 : List ℤ := [147648138544048, 166758314, 5093, 0, 0, 0, 0, 0]
def w6cc_10 : List ℤ := [312246056319829, 353430107877, 4790, 0, 0, 0, 0, 0]
def w6cc_11 : List ℤ := [107382828731152, 631546984, 26536, 0, 0, 0, 0, 0]
def w6cc_12 : List ℤ := [93796905367899, 1754784132583, 2680, 0, 0, 0, 0, 0]
def w6cc_13 : List ℤ := [167378784086299, 534538880813, 8571, 0, 0, 0, 0, 0]
def w6cc_14 : List ℤ := [6340222735631, (-199105318), 30732, 0, 0, 0, 0, 0]
def w6cc_15 : List ℤ := [272820388487245, 39050096993864, 2914, 0, 0, 0, 0, 0]
def w6cc_16 : List ℤ := [145603991028368, 332355715350, 1495865, 0, 0, 0, 0, 0]
def w6cc_17 : List ℤ := [317213448725125, 19893398871, 12304, 0, 0, 0, 0, 0]
def w6cc_18 : List ℤ := [295248325519258, 27030058128, 101502, 0, 0, 0, 0, 0]
def w6cc_19 : List ℤ := [179145106085576, 526653046, 48330, 0, 0, 0, 0, 0]
def w6cc_20 : List ℤ := [302240143376241, 392032313386, 24867, 0, 0, 0, 0, 0]
def w6cc_21 : List ℤ := [303521875839211, 27543427751, 121375, 0, 0, 0, 0, 0]
def w6ccT : RowTree := .node (.node (.node (.node (.node (.leaf w6cc_0) (.leaf w6cc_16)) (.leaf w6cc_8)) (.node (.node (.leaf w6cc_4) (.leaf w6cc_20)) (.leaf w6cc_12))) (.node (.node (.node (.leaf w6cc_2) (.leaf w6cc_18)) (.leaf w6cc_10)) (.node (.leaf w6cc_6) (.leaf w6cc_14)))) (.node (.node (.node (.node (.leaf w6cc_1) (.leaf w6cc_17)) (.leaf w6cc_9)) (.node (.node (.leaf w6cc_5) (.leaf w6cc_21)) (.leaf w6cc_13))) (.node (.node (.node (.leaf w6cc_3) (.leaf w6cc_19)) (.leaf w6cc_11)) (.node (.leaf w6cc_7) (.leaf w6cc_15))))
def w6far_0 : List ℤ := [28]
def w6far_1 : List ℤ := [26]
def w6far_2 : List ℤ := [24]
def w6far_3 : List ℤ := [22]
def w6far_4 : List ℤ := [20]
def w6far_5 : List ℤ := [18]
def w6far_6 : List ℤ := [16]
def w6far_7 : List ℤ := [14]
def w6far_8 : List ℤ := [14]
def w6far_9 : List ℤ := [14]
def w6far_10 : List ℤ := [14]
def w6far_11 : List ℤ := [14]
def w6far_12 : List ℤ := [14]
def w6far_13 : List ℤ := [14]
def w6far_14 : List ℤ := [14]
def w6far_15 : List ℤ := [16]
def w6far_16 : List ℤ := [18]
def w6far_17 : List ℤ := [20]
def w6far_18 : List ℤ := [22]
def w6far_19 : List ℤ := [24]
def w6far_20 : List ℤ := [26]
def w6far_21 : List ℤ := [28]
def w6farT : RowTree := .node (.node (.node (.node (.node (.leaf w6far_0) (.leaf w6far_16)) (.leaf w6far_8)) (.node (.node (.leaf w6far_4) (.leaf w6far_20)) (.leaf w6far_12))) (.node (.node (.node (.leaf w6far_2) (.leaf w6far_18)) (.leaf w6far_10)) (.node (.leaf w6far_6) (.leaf w6far_14)))) (.node (.node (.node (.node (.leaf w6far_1) (.leaf w6far_17)) (.leaf w6far_9)) (.node (.node (.leaf w6far_5) (.leaf w6far_21)) (.leaf w6far_13))) (.node (.node (.node (.leaf w6far_3) (.leaf w6far_19)) (.leaf w6far_11)) (.node (.leaf w6far_7) (.leaf w6far_15))))
def w6Sigma : ℤ := 134506642316407181210746
def w6Mu : ℤ := 59504787695769603279974
def w6C (k i : ℕ) : ℤ := w6ccT.get2 i (i - k)
def w6Wt : List ℕ := [215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 256, 215, 215, 215, 215, 215, 215, 215]
def w6wt (i : ℕ) : ℕ := w6Wt.getD i 1
theorem w6_check : gramBandCheck 22 (64 + 2 * 8) 48 8 8 (scaleBand w6wt w6mbT.get2)
    (scaleBand w6wt w6rbT.get2) (scaleFar w6wt 256 (fun i => w6farT.get2 i 0)) w6Sigma w6C w6Mu = true := by decide +kernel
theorem w6_wt : ∀ i < 22, 0 < w6wt i ∧ w6wt i ≤ 256 := by decide +kernel
theorem w6_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 22, ∀ j < 22, near 8 i j → |W i j - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 22, ∑ j ∈ (range 22).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w6farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 22, x i ^ 2 ≤ qform 22 W x :=
  gramBand_scaled w6wt 256 (fun i hi => (w6_wt i hi).1) (fun i hi => (w6_wt i hi).2) (by decide)
    (by decide) (by decide) w6_check W hWs hnear hfar x

def w7mb_0 : List ℤ := [2772461271506553197, 96608899495803744, 13794767159, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [34587847167511577479, 4499445513754006, 16109439839, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [34885077359703953462, 1535709198411437, 19283763915, 0, 0, 0, 0, 0]
def w7mb_3 : List ℤ := [36524913422123455475, 27271673032592473, 9533064129, 0, 0, 0, 0, 0]
def w7mb_4 : List ℤ := [15625221623880387506, 572221158089106, 0, 0, 0, 0, 0, 0]
def w7mb_5 : List ℤ := [36438522696221872166, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.node (.leaf w7mb_0) (.leaf w7mb_4)) (.leaf w7mb_2)) (.node (.node (.leaf w7mb_1) (.leaf w7mb_5)) (.leaf w7mb_3))
def w7rb_0 : List ℤ := [1138704380099297281, 5004711891566593, 455925604, 4, 2, 2, 0, 0]
def w7rb_1 : List ℤ := [1138704382246780929, 5184083130843137, 524021935, 5, 2, 0, 0, 0]
def w7rb_2 : List ℤ := [1138704382246780929, 5365464439980033, 600347037, 6, 0, 0, 0, 0]
def w7rb_3 : List ℤ := [1138704382246780929, 5548797543317505, 685655672, 0, 0, 0, 0, 0]
def w7rb_4 : List ℤ := [1138704380099297281, 5734025473818625, 0, 0, 0, 0, 0, 0]
def w7rb_5 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.node (.leaf w7rb_0) (.leaf w7rb_4)) (.leaf w7rb_2)) (.node (.node (.leaf w7rb_1) (.leaf w7rb_5)) (.leaf w7rb_3))
def w7cc_0 : List ℤ := [8487702896365]
def w7cc_1 : List ℤ := [103477979137516, 17282057309370]
def w7cc_2 : List ℤ := [105691154688849, 23338905120, 2467702]
def w7cc_3 : List ℤ := [109775302840928, 7799152833, 83562, 0]
def w7cc_4 : List ℤ := [28850683090771, 133347299980, 97933, 0, 0]
def w7cc_5 : List ℤ := [109576579732869, 10645961516, 46613, 0, 0, 0]
def w7ccT : RowTree := .node (.node (.node (.leaf w7cc_0) (.leaf w7cc_4)) (.leaf w7cc_2)) (.node (.node (.leaf w7cc_1) (.leaf w7cc_5)) (.leaf w7cc_3))
def w7far_0 : List ℤ := [0]
def w7far_1 : List ℤ := [0]
def w7far_2 : List ℤ := [0]
def w7far_3 : List ℤ := [0]
def w7far_4 : List ℤ := [0]
def w7far_5 : List ℤ := [0]
def w7farT : RowTree := .node (.node (.node (.leaf w7far_0) (.leaf w7far_4)) (.leaf w7far_2)) (.node (.node (.leaf w7far_1) (.leaf w7far_5)) (.leaf w7far_3))
def w7Sigma : ℤ := 46232771055040085403811184
def w7Mu : ℤ := 27098798720997080940521639
def w7C (k i : ℕ) : ℤ := w7ccT.get2 i (i - k)
def w7Wt : List ℕ := [4096, 1448, 1448, 1448, 1448, 1448]
def w7wt (i : ℕ) : ℕ := w7Wt.getD i 1
theorem w7_check : gramBandCheck 6 (64 + 2 * 12) 48 8 8 (scaleBand w7wt w7mbT.get2)
    (scaleBand w7wt w7rbT.get2) (scaleFar w7wt 4096 (fun i => w7farT.get2 i 0)) w7Sigma w7C w7Mu = true := by decide +kernel
theorem w7_wt : ∀ i < 6, 0 < w7wt i ∧ w7wt i ≤ 4096 := by decide +kernel
theorem w7_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 6, ∀ j < 6, near 8 i j → |W i j - (symm (bandUp 8 w7mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w7rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w7farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w7Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 6, x i ^ 2 ≤ qform 6 W x :=
  gramBand_scaled w7wt 4096 (fun i hi => (w7_wt i hi).1) (fun i hi => (w7_wt i hi).2) (by decide)
    (by decide) (by decide) w7_check W hWs hnear hfar x

def w8mb_0 : List ℤ := [22695066628859758599, 70185939393049158, 7898130891, 0, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [7805712506089374656, 6508715423103064, 35184331915, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [31218315135852687635, 185900067113891, 5039862081, 0, 0, 0, 0, 0]
def w8mb_3 : List ℤ := [4077422392635307247, 130297927137925144, 43003518096, 0, 0, 0, 0, 0]
def w8mb_4 : List ℤ := [30291578474313414789, 316840615682957, 48246365226, 0, 0, 0, 0, 0]
def w8mb_5 : List ℤ := [30721923996516830649, 10967632624566590, 64427641093, 0, 0, 0, 0, 0]
def w8mb_6 : List ℤ := [36533180915720511482, 197182581212685267, 3086401275, 0, 0, 0, 0, 0]
def w8mb_7 : List ℤ := [1540972804975446266, (-15303789178546), 3755434805, 0, 0, 0, 0, 0]
def w8mb_8 : List ℤ := [1759348084717103061, 202125237669683450, 80759101323, 0, 0, 0, 0, 0]
def w8mb_9 : List ℤ := [33552378157153677022, 8267684254871508, 98464065340, 0, 0, 0, 0, 0]
def w8mb_10 : List ℤ := [36854482877125154082, 147781298145010540, 14081365735, 0, 0, 0, 0, 0]
def w8mb_11 : List ℤ := [4694897932903815322, 468434044741146, 107967220228, 0, 0, 0, 0, 0]
def w8mb_12 : List ℤ := [33294520058673686236, 9989750066766203, 132059481293, 0, 0, 0, 0, 0]
def w8mb_13 : List ℤ := [36885064857627866595, 2476518682324744, 73866386676, 0, 0, 0, 0, 0]
def w8mb_14 : List ℤ := [18940705844553480434, 44151539078023528, 123151536210, 0, 0, 0, 0, 0]
def w8mb_15 : List ℤ := [28696661256616809959, 78980426781231201, 74014102517, 0, 0, 0, 0, 0]
def w8mb_16 : List ℤ := [15521418443975817838, 143456298282887214, 34710061203, 0, 0, 0, 0, 0]
def w8mb_17 : List ℤ := [6634164621799497967, (-20120334370269), 24271869295, 0, 0, 0, 0, 0]
def w8mb_18 : List ℤ := [4370207672591406567, 193518392152076887, 58135359383, 0, 0, 0, 0, 0]
def w8mb_19 : List ℤ := [9573992147288846999, 306518840982108135, 33355963734, 0, 0, 0, 0, 0]
def w8mb_20 : List ℤ := [4922821316213029804, 194179004201809, 188488759137, 0, 0, 0, 0, 0]
def w8mb_21 : List ℤ := [26097521758497386731, 201791053229800813, 49884129846, 0, 0, 0, 0, 0]
def w8mb_22 : List ℤ := [6250275460256744308, 666355076249682, 277087078687, 0, 0, 0, 0, 0]
def w8mb_23 : List ℤ := [32543687126107098988, 14144336514417201, 188730318623, 5, 0, 0, 0, 0]
def w8mb_24 : List ℤ := [20555677255388860062, 53920805357935855, 91421496286, 35, 0, 0, 0, 0]
def w8mb_25 : List ℤ := [9244485134436163358, 327870149548773821, 75081240804, 26, 0, 0, 0, 0]
def w8mb_26 : List ℤ := [6878662194734783971, 211808901716519489, 65547465388, (-1), 0, 0, 0, 0]
def w8mb_27 : List ℤ := [5565529370881702548, (-18069237271161), 79402456501, 35, 0, 0, 0, 0]
def w8mb_28 : List ℤ := [6408103141664252726, 207614016659522005, 489019940236, 1, 0, 0, 0, 0]
def w8mb_29 : List ℤ := [36304569550124083074, 8670258018816619, 495740653924, 6, 0, 0, 0, 0]
def w8mb_30 : List ℤ := [34286696885160459773, 27839785028182842, 526839665889, 2, 0, 0, 0, 0]
def w8mb_31 : List ℤ := [33781522311661379142, 10440315031808353, 599719914506, 0, 0, 0, 0, 0]
def w8mb_32 : List ℤ := [35898560796488115165, 228440402882257629, 0, 0, 0, 0, 0, 0]
def w8mb_33 : List ℤ := [6415671030343975747, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8mb_0) (.leaf w8mb_32)) (.leaf w8mb_16)) (.node (.leaf w8mb_8) (.leaf w8mb_24))) (.node (.node (.leaf w8mb_4) (.leaf w8mb_20)) (.node (.leaf w8mb_12) (.leaf w8mb_28)))) (.node (.node (.node (.leaf w8mb_2) (.leaf w8mb_18)) (.node (.leaf w8mb_10) (.leaf w8mb_26))) (.node (.node (.leaf w8mb_6) (.leaf w8mb_22)) (.node (.leaf w8mb_14) (.leaf w8mb_30))))) (.node (.node (.node (.node (.node (.leaf w8mb_1) (.leaf w8mb_33)) (.leaf w8mb_17)) (.node (.leaf w8mb_9) (.leaf w8mb_25))) (.node (.node (.leaf w8mb_5) (.leaf w8mb_21)) (.node (.leaf w8mb_13) (.leaf w8mb_29)))) (.node (.node (.node (.leaf w8mb_3) (.leaf w8mb_19)) (.node (.leaf w8mb_11) (.leaf w8mb_27))) (.node (.node (.leaf w8mb_7) (.leaf w8mb_23)) (.node (.leaf w8mb_15) (.leaf w8mb_31)))))
def w8rb_0 : List ℤ := [1138704380099297281, 6300527583297537, 1133450531, 20, 2, 2, 2, 2]
def w8rb_1 : List ℤ := [1138704380099297281, 6492790519234561, 1276642949, 26, 2, 2, 2, 2]
def w8rb_2 : List ℤ := [1138704380099297281, 6686682447347713, 1434348801, 33, 2, 2, 2, 2]
def w8rb_3 : List ℤ := [1138704380099297281, 6882153891627009, 1607665865, 42, 2, 2, 2, 2]
def w8rb_4 : List ℤ := [1138704382246780929, 7079156558856193, 1797744549, 53, 2, 2, 2, 2]
def w8rb_5 : List ℤ := [1138704380099297281, 7277643363778561, 2005788647, 68, 2, 2, 2, 2]
def w8rb_6 : List ℤ := [1138704382246780929, 7477568361988097, 2233056025, 86, 2, 2, 2, 2]
def w8rb_7 : List ℤ := [1138704380099297281, 7678886724763649, 2480859205, 108, 2, 2, 2, 2]
def w8rb_8 : List ℤ := [1138704380099297281, 7881554755846145, 2750566029, 136, 2, 2, 2, 2]
def w8rb_9 : List ℤ := [1138704382246780929, 8085529824329729, 3043600093, 170, 2, 2, 2, 2]
def w8rb_10 : List ℤ := [1138704382246780929, 8290770373050369, 3361441253, 211, 2, 2, 2, 2]
def w8rb_11 : List ℤ := [1138704380099297281, 8497235885031425, 3705626029, 262, 2, 2, 2, 2]
def w8rb_12 : List ℤ := [1138704382246780929, 8704886858317825, 4077747953, 325, 2, 2, 2, 2]
def w8rb_13 : List ℤ := [1138704382246780929, 8913684814364673, 4479457881, 400, 2, 2, 2, 2]
def w8rb_14 : List ℤ := [1138704382246780929, 9123592214151169, 4912464177, 491, 2, 2, 2, 2]
def w8rb_15 : List ℤ := [1138704382246780929, 9334572449792001, 5378533025, 602, 2, 2, 2, 2]
def w8rb_16 : List ℤ := [1138704382246780929, 9546589903257601, 5879488497, 734, 2, 2, 2, 2]
def w8rb_17 : List ℤ := [1138704380099297281, 9759609812156417, 6417212689, 892, 2, 2, 2, 2]
def w8rb_18 : List ℤ := [1138704380099297281, 9973598370398209, 6993645721, 1081, 2, 2, 2, 2]
def w8rb_19 : List ℤ := [1138704380099297281, 10188522526867457, 7610785801, 1306, 2, 2, 2, 2]
def w8rb_20 : List ℤ := [1138704380099297281, 10404350186749953, 8270689145, 1572, 2, 2, 2, 2]
def w8rb_21 : List ℤ := [1138704380099297281, 10621050026983425, 8975469905, 1887, 2, 2, 2, 2]
def w8rb_22 : List ℤ := [1138704380099297281, 10838591513034753, 9727300033, 2259, 2, 2, 2, 2]
def w8rb_23 : List ℤ := [1138704382246780929, 11056944932454401, 10528409089, 3, 2, 2, 2, 2]
def w8rb_24 : List ℤ := [1138704380099297281, 11276081294213121, 11381084081, 3, 2, 2, 2, 2]
def w8rb_25 : List ℤ := [1138704382246780929, 11495972362256385, 12287669233, 3, 2, 2, 2, 2]
def w8rb_26 : List ℤ := [1138704380099297281, 11716590655504385, 13250565601, 3, 2, 2, 2, 2]
def w8rb_27 : List ℤ := [1138704380099297281, 11937909397520385, 14272230817, 4, 2, 2, 2, 0]
def w8rb_28 : List ℤ := [1138704380099297281, 12159902449401857, 15355178753, 4, 2, 2, 0, 0]
def w8rb_29 : List ℤ := [1138704382246780929, 12382544360112129, 16501979041, 4, 2, 0, 0, 0]
def w8rb_30 : List ℤ := [1138704382246780929, 12605810400034817, 17715256865, 5, 0, 0, 0, 0]
def w8rb_31 : List ℤ := [1138704382246780929, 12829676376424449, 18997692033, 0, 0, 0, 0, 0]
def w8rb_32 : List ℤ := [1138704382246780929, 13054118817955841, 0, 0, 0, 0, 0, 0]
def w8rb_33 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8rb_0) (.leaf w8rb_32)) (.leaf w8rb_16)) (.node (.leaf w8rb_8) (.leaf w8rb_24))) (.node (.node (.leaf w8rb_4) (.leaf w8rb_20)) (.node (.leaf w8rb_12) (.leaf w8rb_28)))) (.node (.node (.node (.leaf w8rb_2) (.leaf w8rb_18)) (.node (.leaf w8rb_10) (.leaf w8rb_26))) (.node (.node (.leaf w8rb_6) (.leaf w8rb_22)) (.node (.leaf w8rb_14) (.leaf w8rb_30))))) (.node (.node (.node (.node (.node (.leaf w8rb_1) (.leaf w8rb_33)) (.leaf w8rb_17)) (.node (.leaf w8rb_9) (.leaf w8rb_25))) (.node (.node (.leaf w8rb_5) (.leaf w8rb_21)) (.node (.leaf w8rb_13) (.leaf w8rb_29)))) (.node (.node (.node (.leaf w8rb_3) (.leaf w8rb_19)) (.node (.leaf w8rb_11) (.leaf w8rb_27))) (.node (.node (.leaf w8rb_7) (.leaf w8rb_23)) (.node (.leaf w8rb_15) (.leaf w8rb_31)))))
def w8cc_0 : List ℤ := [252254256860772]
def w8cc_1 : List ℤ := [136036749358016, 842885268779]
def w8cc_2 : List ℤ := [299051321127035, 144942546259, 94851]
def w8cc_3 : List ℤ := [84910954722622, 1883174584, 783520, 0]
def w8cc_4 : List ℤ := [294279250575489, 4648690504513, 51054, 0, 0]
def w8cc_5 : List ℤ := [296520452841466, 3261631032, 1534253, 0, 0, 0]
def w8cc_6 : List ℤ := [324843763479603, 112050833260, 496663, 0, 0, 0, 0]
def w8cc_7 : List ℤ := [4084533928788, 2189537410011, 783747, 0, 0, 0, 0, 0]
def w8cc_8 : List ℤ := [13304982738735, (-13514977220), 28783, 0, 0, 0, 0, 0]
def w8cc_9 : List ℤ := [307206904435662, 46021744670069, 3316470, 0, 0, 0, 0, 0]
def w8cc_10 : List ℤ := [326337613695110, 81525803299, 18387980, 0, 0, 0, 0, 0]
def w8cc_11 : List ℤ := [95230338969396, 1371858107015, 970965, 0, 0, 0, 0, 0]
def w8cc_12 : List ℤ := [309369012226986, 14901497576, 130718, 0, 0, 0, 0, 0]
def w8cc_13 : List ℤ := [326473761495171, 97821577432, 3434578, 0, 0, 0, 0, 0]
def w8cc_14 : List ℤ := [228523932338585, 22980007636, 1293152, 0, 0, 0, 0, 0]
def w8cc_15 : List ℤ := [285965518043461, 585289872010, 685418, 0, 0, 0, 0, 0]
def w8cc_16 : List ℤ := [204600921162225, 836686296800, 1632544, 0, 0, 0, 0, 0]
def w8cc_17 : List ℤ := [122202196199029, 2124070294618, 784075, 0, 0, 0, 0, 0]
def w8cc_18 : List ℤ := [89878585005407, (-498793529), 513931, 0, 0, 0, 0, 0]
def w8cc_19 : List ℤ := [154268172275089, 6522631912596, 601701, 0, 0, 0, 0, 0]
def w8cc_20 : List ℤ := [98556652924456, 6019184909150, 1959481, 0, 0, 0, 0, 0]
def w8cc_21 : List ℤ := [271836357912053, 5968569608, 655019, 0, 0, 0, 0, 0]
def w8cc_22 : List ℤ := [117317318504327, 2248801978443, 5793705, 0, 0, 0, 0, 0]
def w8cc_23 : List ℤ := [305647497770723, 17206802114, 555919, 0, 0, 0, 0, 0]
def w8cc_24 : List ℤ := [238961402578814, 140190500027, 7155022, 0, 0, 0, 0, 0]
def w8cc_25 : List ℤ := [151111319203290, 683573882642, 1870586, 0, 0, 0, 0, 0]
def w8cc_26 : List ℤ := [124994127206486, 6572971237891, 1158984, 0, 0, 0, 0, 0]
def w8cc_27 : List ℤ := [107986284935457, 5133474909591, 1505190, 0, 0, 0, 0, 0]
def w8cc_28 : List ℤ := [119325360473888, (-506982266), 1588631, 0, 0, 0, 0, 0]
def w8cc_29 : List ℤ := [323694015947148, 5270851324095, 2227523, 0, 0, 0, 0, 0]
def w8cc_30 : List ℤ := [314151704958562, 81143384747, 12415113, 0, 0, 0, 0, 0]
def w8cc_31 : List ℤ := [311704181925062, 268462298948, 4639559, 0, 0, 0, 0, 0]
def w8cc_32 : List ℤ := [321825357184169, 101467697683, 5080376, 0, 0, 0, 0, 0]
def w8cc_33 : List ℤ := [119542041242094, 2150351754317, 5828579, 0, 0, 0, 0, 0]
def w8ccT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8cc_0) (.leaf w8cc_32)) (.leaf w8cc_16)) (.node (.leaf w8cc_8) (.leaf w8cc_24))) (.node (.node (.leaf w8cc_4) (.leaf w8cc_20)) (.node (.leaf w8cc_12) (.leaf w8cc_28)))) (.node (.node (.node (.leaf w8cc_2) (.leaf w8cc_18)) (.node (.leaf w8cc_10) (.leaf w8cc_26))) (.node (.node (.leaf w8cc_6) (.leaf w8cc_22)) (.node (.leaf w8cc_14) (.leaf w8cc_30))))) (.node (.node (.node (.node (.node (.leaf w8cc_1) (.leaf w8cc_33)) (.leaf w8cc_17)) (.node (.leaf w8cc_9) (.leaf w8cc_25))) (.node (.node (.leaf w8cc_5) (.leaf w8cc_21)) (.node (.leaf w8cc_13) (.leaf w8cc_29)))) (.node (.node (.node (.leaf w8cc_3) (.leaf w8cc_19)) (.node (.leaf w8cc_11) (.leaf w8cc_27))) (.node (.node (.leaf w8cc_7) (.leaf w8cc_23)) (.node (.leaf w8cc_15) (.leaf w8cc_31)))))
def w8far_0 : List ℤ := [52]
def w8far_1 : List ℤ := [50]
def w8far_2 : List ℤ := [48]
def w8far_3 : List ℤ := [46]
def w8far_4 : List ℤ := [44]
def w8far_5 : List ℤ := [42]
def w8far_6 : List ℤ := [40]
def w8far_7 : List ℤ := [38]
def w8far_8 : List ℤ := [38]
def w8far_9 : List ℤ := [38]
def w8far_10 : List ℤ := [38]
def w8far_11 : List ℤ := [38]
def w8far_12 : List ℤ := [38]
def w8far_13 : List ℤ := [38]
def w8far_14 : List ℤ := [38]
def w8far_15 : List ℤ := [38]
def w8far_16 : List ℤ := [38]
def w8far_17 : List ℤ := [38]
def w8far_18 : List ℤ := [38]
def w8far_19 : List ℤ := [38]
def w8far_20 : List ℤ := [38]
def w8far_21 : List ℤ := [38]
def w8far_22 : List ℤ := [38]
def w8far_23 : List ℤ := [38]
def w8far_24 : List ℤ := [38]
def w8far_25 : List ℤ := [38]
def w8far_26 : List ℤ := [38]
def w8far_27 : List ℤ := [40]
def w8far_28 : List ℤ := [42]
def w8far_29 : List ℤ := [44]
def w8far_30 : List ℤ := [46]
def w8far_31 : List ℤ := [48]
def w8far_32 : List ℤ := [50]
def w8far_33 : List ℤ := [52]
def w8farT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8far_0) (.leaf w8far_32)) (.leaf w8far_16)) (.node (.leaf w8far_8) (.leaf w8far_24))) (.node (.node (.leaf w8far_4) (.leaf w8far_20)) (.node (.leaf w8far_12) (.leaf w8far_28)))) (.node (.node (.node (.leaf w8far_2) (.leaf w8far_18)) (.node (.leaf w8far_10) (.leaf w8far_26))) (.node (.node (.leaf w8far_6) (.leaf w8far_22)) (.node (.leaf w8far_14) (.leaf w8far_30))))) (.node (.node (.node (.node (.node (.leaf w8far_1) (.leaf w8far_33)) (.leaf w8far_17)) (.node (.leaf w8far_9) (.leaf w8far_25))) (.node (.node (.leaf w8far_5) (.leaf w8far_21)) (.node (.leaf w8far_13) (.leaf w8far_29)))) (.node (.node (.node (.leaf w8far_3) (.leaf w8far_19)) (.node (.leaf w8far_11) (.leaf w8far_27))) (.node (.node (.leaf w8far_7) (.leaf w8far_23)) (.node (.leaf w8far_15) (.leaf w8far_31)))))
def w8Sigma : ℤ := 100661473234705671072327
def w8Mu : ℤ := 25201131445591605604348
def w8C (k i : ℕ) : ℤ := w8ccT.get2 i (i - k)
def w8Wt : List ℕ := [215, 215, 215, 215, 215, 215, 215, 256, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215]
def w8wt (i : ℕ) : ℕ := w8Wt.getD i 1
theorem w8_check : gramBandCheck 34 (64 + 2 * 8) 48 8 8 (scaleBand w8wt w8mbT.get2)
    (scaleBand w8wt w8rbT.get2) (scaleFar w8wt 256 (fun i => w8farT.get2 i 0)) w8Sigma w8C w8Mu = true := by decide +kernel
theorem w8_wt : ∀ i < 34, 0 < w8wt i ∧ w8wt i ≤ 256 := by decide +kernel
theorem w8_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 34, ∀ j < 34, near 8 i j → |W i j - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 34, ∑ j ∈ (range 34).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w8farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 34, x i ^ 2 ≤ qform 34 W x :=
  gramBand_scaled w8wt 256 (fun i hi => (w8_wt i hi).1) (fun i hi => (w8_wt i hi).2) (by decide)
    (by decide) (by decide) w8_check W hWs hnear hfar x

def w9mb_0 : List ℤ := [36139313541165814070, 36215057547016577, 682098975593, 77, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [31125478489090612213, 155062635342973952, 281407668693, 6, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [11973624967844482423, 12255691421152715, 885489081607, 1, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [35576446675823574514, 2598581531802192, 268107404949, 164, 0, 0, 0, 0]
def w9mb_4 : List ℤ := [10213389884119267644, 218316142065722437, 892059023363, 0, 0, 0, 0, 0]
def w9mb_5 : List ℤ := [31565875803340532605, 1066187764408913, 464253420398, 0, 0, 0, 0, 0]
def w9mb_6 : List ℤ := [15599620453014955998, 140413335759594113, 0, 0, 0, 0, 0, 0]
def w9mb_7 : List ℤ := [36705082923720622236, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.node (.leaf w9mb_0) (.leaf w9mb_4)) (.node (.leaf w9mb_2) (.leaf w9mb_6))) (.node (.node (.leaf w9mb_1) (.leaf w9mb_5)) (.node (.leaf w9mb_3) (.leaf w9mb_7)))
def w9rb_0 : List ℤ := [1138704382246780929, 13730678440984577, 24874503041, 9, 2, 2, 2, 2]
def w9rb_1 : List ℤ := [1138704382246780929, 13957203237011457, 26544813697, 10, 2, 2, 2, 0]
def w9rb_2 : List ℤ := [1138704382246780929, 14184195580493825, 28301487009, 11, 2, 2, 0, 0]
def w9rb_3 : List ℤ := [1138704382246780929, 14411635405881345, 30147572673, 12, 2, 0, 0, 0]
def w9rb_4 : List ℤ := [1138704382246780929, 14639503067054081, 32086170849, 14, 0, 0, 0, 0]
def w9rb_5 : List ℤ := [1138704380099297281, 14867779421208577, 34120431489, 0, 0, 0, 0, 0]
def w9rb_6 : List ℤ := [1138704382246780929, 15096445929521153, 0, 0, 0, 0, 0, 0]
def w9rb_7 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.node (.leaf w9rb_0) (.leaf w9rb_4)) (.node (.leaf w9rb_2) (.leaf w9rb_6))) (.node (.node (.leaf w9rb_1) (.leaf w9rb_5)) (.node (.leaf w9rb_3) (.leaf w9rb_7)))
def w9cc_0 : List ℤ := [334387191394958]
def w9cc_1 : List ℤ := [300367065576945, 465156835518]
def w9cc_2 : List ℤ := [89202812558974, 2217250224405, 8761080]
def w9cc_3 : List ℤ := [330655568987091, 590091090312, 4023866, 0]
def w9cc_4 : List ℤ := [19949871597885, 33753544726, 42634829, 0, 0]
def w9cc_5 : List ℤ := [299825264595840, 47000838358431, 3482514, 0, 0, 0]
def w9cc_6 : List ℤ := [153387616413744, 15242928560, 192049573, 0, 0, 0, 0]
def w9cc_7 : List ℤ := [337969570682771, 3931677791261, 6650384, 0, 0, 0, 0, 0]
def w9ccT : RowTree := .node (.node (.node (.leaf w9cc_0) (.leaf w9cc_4)) (.node (.leaf w9cc_2) (.leaf w9cc_6))) (.node (.node (.leaf w9cc_1) (.leaf w9cc_5)) (.node (.leaf w9cc_3) (.leaf w9cc_7)))
def w9far_0 : List ℤ := [0]
def w9far_1 : List ℤ := [0]
def w9far_2 : List ℤ := [0]
def w9far_3 : List ℤ := [0]
def w9far_4 : List ℤ := [0]
def w9far_5 : List ℤ := [0]
def w9far_6 : List ℤ := [0]
def w9far_7 : List ℤ := [0]
def w9farT : RowTree := .node (.node (.node (.leaf w9far_0) (.leaf w9far_4)) (.node (.leaf w9far_2) (.leaf w9far_6))) (.node (.node (.leaf w9far_1) (.leaf w9far_5)) (.node (.leaf w9far_3) (.leaf w9far_7)))
def w9Sigma : ℤ := 10121636692024387737
def w9Mu : ℤ := 8952968052340571347
def w9C (k i : ℕ) : ℤ := w9ccT.get2 i (i - k)
theorem w9_check : gramBandCheck 8 64 48 8 8 w9mbT.get2 w9rbT.get2 (fun i => w9farT.get2 i 0) w9Sigma w9C w9Mu = true := by
  decide +kernel
theorem w9_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w9mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w9rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w9farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w9Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w9_check W hWs hnear hfar).2 x

def w10mb_0 : List ℤ := [22860735219518564895, 76869341825279224, 175431922739, 556, 0, 0, 0, 0]
def w10mb_1 : List ℤ := [4662520874318570277, 360887093611381019, 1475416491223, 294, 0, 0, 0, 0]
def w10mb_2 : List ℤ := [36627631094311618265, 174010583671439833, 587575553045, 19, 0, 0, 0, 0]
def w10mb_3 : List ℤ := [13696956765960561887, 10254496176951084, 1655450445814, 93, 0, 0, 0, 0]
def w10mb_4 : List ℤ := [36719605124549240690, 44373238755195346, 1467220160127, 7, 0, 0, 0, 0]
def w10mb_5 : List ℤ := [30719148493804513630, 3270193743059846, 1684721605521, 73, 0, 0, 0, 0]
def w10mb_6 : List ℤ := [33561967859169657846, 26863268757961497, 237433009644, 1341, 0, 0, 0, 0]
def w10mb_7 : List ℤ := [4515192192255355133, 449300519649445574, 1596562454738, 57, 0, 0, 0, 0]
def w10mb_8 : List ℤ := [28418966058074136934, 17921459274029188, 2133473193625, 0, 0, 0, 0, 0]
def w10mb_9 : List ℤ := [36114489671563331056, 559962499576379391, 0, 0, 0, 0, 0, 0]
def w10mb_10 : List ℤ := [1267086180440000919, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .node (.node (.node (.node (.leaf w10mb_0) (.leaf w10mb_8)) (.leaf w10mb_4)) (.node (.node (.leaf w10mb_2) (.leaf w10mb_10)) (.leaf w10mb_6))) (.node (.node (.node (.leaf w10mb_1) (.leaf w10mb_9)) (.leaf w10mb_5)) (.node (.leaf w10mb_3) (.leaf w10mb_7)))
def w10rb_0 : List ℤ := [1138704382246780929, 15784607014191105, 43278797441, 26, 2, 2, 2, 2]
def w10rb_1 : List ℤ := [1138704380099297281, 16014657156284417, 45840310273, 29, 2, 2, 2, 2]
def w10rb_2 : List ℤ := [1138704382246780929, 16245011217645569, 48517389825, 33, 2, 2, 2, 2]
def w10rb_3 : List ℤ := [1138704382246780929, 16475653276696577, 51313514305, 37, 2, 2, 2, 2]
def w10rb_4 : List ℤ := [1138704382246780929, 16706567764180993, 54232205569, 42, 2, 2, 2, 0]
def w10rb_5 : List ℤ := [1138704380099297281, 16937739614158849, 57277028801, 47, 2, 2, 0, 0]
def w10rb_6 : List ℤ := [1138704382246780929, 17169154029125633, 60451591169, 53, 2, 0, 0, 0]
def w10rb_7 : List ℤ := [1138704380099297281, 17400796647784449, 63759541761, 60, 0, 0, 0, 0]
def w10rb_8 : List ℤ := [1138704380099297281, 17632653427605505, 67204569857, 0, 0, 0, 0, 0]
def w10rb_9 : List ℤ := [1138704382246780929, 17864710779043841, 0, 0, 0, 0, 0, 0]
def w10rb_10 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .node (.node (.node (.node (.leaf w10rb_0) (.leaf w10rb_8)) (.leaf w10rb_4)) (.node (.node (.leaf w10rb_2) (.leaf w10rb_10)) (.leaf w10rb_6))) (.node (.node (.node (.leaf w10rb_1) (.leaf w10rb_9)) (.leaf w10rb_5)) (.node (.leaf w10rb_3) (.leaf w10rb_7)))
def w10cc_0 : List ℤ := [73076454418545]
def w10cc_1 : List ℤ := [21230722800132, 282368062182]
def w10cc_2 : List ℤ := [94923380023502, 4562957760228, 644423]
def w10cc_3 : List ℤ := [53623658402847, 492086620222, 18654763, 0]
def w10cc_4 : List ℤ := [95161480996671, 51333117166, 1661615, 0, 0]
def w10cc_5 : List ℤ := [86283457741574, 125169869461, 8287044, 0, 0, 0]
def w10cc_6 : List ℤ := [90597130085512, 10173855494, 4138796, 0, 0, 0, 0]
def w10cc_7 : List ℤ := [20261415902782, 79594725998, 5241318, 0, 0, 0, 0, 0]
def w10cc_8 : List ℤ := [82411126523800, 5952604220546, 703504, 0, 0, 0, 0, 0]
def w10cc_9 : List ℤ := [94224541543831, 58373539891, 21152222, 0, 0, 0, 0, 0]
def w10cc_10 : List ℤ := [2221998908017, 6381088665360, 27797210, 0, 0, 0, 0, 0]
def w10ccT : RowTree := .node (.node (.node (.node (.leaf w10cc_0) (.leaf w10cc_8)) (.leaf w10cc_4)) (.node (.node (.leaf w10cc_2) (.leaf w10cc_10)) (.leaf w10cc_6))) (.node (.node (.node (.leaf w10cc_1) (.leaf w10cc_9)) (.leaf w10cc_5)) (.node (.leaf w10cc_3) (.leaf w10cc_7)))
def w10far_0 : List ℤ := [6]
def w10far_1 : List ℤ := [4]
def w10far_2 : List ℤ := [2]
def w10far_3 : List ℤ := [0]
def w10far_4 : List ℤ := [0]
def w10far_5 : List ℤ := [0]
def w10far_6 : List ℤ := [0]
def w10far_7 : List ℤ := [0]
def w10far_8 : List ℤ := [2]
def w10far_9 : List ℤ := [4]
def w10far_10 : List ℤ := [6]
def w10farT : RowTree := .node (.node (.node (.node (.leaf w10far_0) (.leaf w10far_8)) (.leaf w10far_4)) (.node (.node (.leaf w10far_2) (.leaf w10far_10)) (.leaf w10far_6))) (.node (.node (.node (.leaf w10far_1) (.leaf w10far_9)) (.leaf w10far_5)) (.node (.leaf w10far_3) (.leaf w10far_7)))
def w10Sigma : ℤ := 82343111183169019865989
def w10Mu : ℤ := 7424284406495521018407
def w10C (k i : ℕ) : ℤ := w10ccT.get2 i (i - k)
def w10Wt : List ℕ := [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 256]
def w10wt (i : ℕ) : ℕ := w10Wt.getD i 1
theorem w10_check : gramBandCheck 11 (64 + 2 * 8) 48 8 8 (scaleBand w10wt w10mbT.get2)
    (scaleBand w10wt w10rbT.get2) (scaleFar w10wt 256 (fun i => w10farT.get2 i 0)) w10Sigma w10C w10Mu = true := by decide +kernel
theorem w10_wt : ∀ i < 11, 0 < w10wt i ∧ w10wt i ≤ 256 := by decide +kernel
theorem w10_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 11, ∀ j < 11, near 8 i j → |W i j - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w10farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w10Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 11, x i ^ 2 ≤ qform 11 W x :=
  gramBand_scaled w10wt 256 (fun i hi => (w10_wt i hi).1) (fun i hi => (w10_wt i hi).2) (by decide)
    (by decide) (by decide) w10_check W hWs hnear hfar x

def w11mb_0 : List ℤ := [36526315039888764802, 28216402392172092, 2540418392475, 41, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [35044995505217567511, 7564641731113297, 2658262347923, 888, 0, 0, 0, 0]
def w11mb_2 : List ℤ := [34995542519024024505, 147502656972844832, 1680382285713, 697, 0, 0, 0, 0]
def w11mb_3 : List ℤ := [20940250982623842624, 105740813189617077, 1939002302764, 4, 0, 0, 0, 0]
def w11mb_4 : List ℤ := [23031521429019702148, 614139523068209, 1544254128336, 1384, 0, 0, 0, 0]
def w11mb_5 : List ℤ := [17646602397411257282, 168431476976447529, 1133347614735, 0, 0, 0, 0, 0]
def w11mb_6 : List ℤ := [12365540746109961097, 255929008055978122, 0, 0, 0, 0, 0, 0]
def w11mb_7 : List ℤ := [29831356446291929737, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.node (.node (.leaf w11mb_0) (.leaf w11mb_4)) (.node (.leaf w11mb_2) (.leaf w11mb_6))) (.node (.node (.leaf w11mb_1) (.leaf w11mb_5)) (.node (.leaf w11mb_3) (.leaf w11mb_7)))
def w11rb_0 : List ℤ := [1138704382246780929, 18561954662580225, 82430628609, 105, 2, 2, 2, 2]
def w11rb_1 : List ℤ := [1138704382246780929, 18794684411281409, 86617755265, 117, 2, 2, 2, 0]
def w11rb_2 : List ℤ := [1138704382246780929, 19027551498272769, 90964905473, 130, 2, 2, 0, 0]
def w11rb_3 : List ℤ := [1138704380099297281, 19260544145948673, 95476030721, 145, 2, 0, 0, 0]
def w11rb_4 : List ℤ := [1138704382246780929, 19493651012911105, 100155116673, 161, 0, 0, 0, 0]
def w11rb_5 : List ℤ := [1138704382246780929, 19726860959088641, 105006181889, 0, 0, 0, 0, 0]
def w11rb_6 : List ℤ := [1138704382246780929, 19960163213508609, 0, 0, 0, 0, 0, 0]
def w11rb_7 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.node (.node (.leaf w11rb_0) (.leaf w11rb_4)) (.node (.leaf w11rb_2) (.leaf w11rb_6))) (.node (.node (.leaf w11rb_1) (.leaf w11rb_5)) (.node (.leaf w11rb_3) (.leaf w11rb_7)))
def w11cc_0 : List ℤ := [323078428279550]
def w11cc_1 : List ℤ := [312948220295580, 375105593185]
def w11cc_2 : List ℤ := [312605693258733, 103818696084, 33772029]
def w11cc_3 : List ℤ := [193259423734552, 2026575643520, 36482552, 0]
def w11cc_4 : List ℤ := [215238764561299, 2349967100894, 23087190, 0, 0]
def w11cc_5 : List ℤ := [152325946499737, 12254334888, 43092085, 0, 0, 0]
def w11cc_6 : List ℤ := [22285647587237, 4749077235207, 30814714, 0, 0, 0, 0]
def w11cc_7 : List ℤ := [270529532035030, 49323519257629, 31955757, 0, 0, 0, 0, 0]
def w11ccT : RowTree := .node (.node (.node (.leaf w11cc_0) (.leaf w11cc_4)) (.node (.leaf w11cc_2) (.leaf w11cc_6))) (.node (.node (.leaf w11cc_1) (.leaf w11cc_5)) (.node (.leaf w11cc_3) (.leaf w11cc_7)))
def w11far_0 : List ℤ := [0]
def w11far_1 : List ℤ := [0]
def w11far_2 : List ℤ := [0]
def w11far_3 : List ℤ := [0]
def w11far_4 : List ℤ := [0]
def w11far_5 : List ℤ := [0]
def w11far_6 : List ℤ := [0]
def w11far_7 : List ℤ := [0]
def w11farT : RowTree := .node (.node (.node (.leaf w11far_0) (.leaf w11far_4)) (.node (.leaf w11far_2) (.leaf w11far_6))) (.node (.node (.leaf w11far_1) (.leaf w11far_5)) (.node (.leaf w11far_3) (.leaf w11far_7)))
def w11Sigma : ℤ := 12244654185820441616
def w11Mu : ℤ := 11066262679245851671
def w11C (k i : ℕ) : ℤ := w11ccT.get2 i (i - k)
theorem w11_check : gramBandCheck 8 64 48 8 8 w11mbT.get2 w11rbT.get2 (fun i => w11farT.get2 i 0) w11Sigma w11C w11Mu = true := by
  decide +kernel
theorem w11_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w11farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w11Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w11_check W hWs hnear hfar).2 x

def w12mb_0 : List ℤ := [36360030446615616148, 8997643894497165, 3314305768737, 818, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [29979135971776660280, 62604673117307812, 1860762193768, 4006, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [16135434330202688963, 284012179321339972, 3470709529788, 24, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [28568603539777071767, 1537960334325207, 2288439970439, 7604, 0, 0, 0, 0]
def w12mb_4 : List ℤ := [18164241501364373408, 455127184478070255, 1762753057898, 8194, 0, 0, 0, 0]
def w12mb_5 : List ℤ := [13265233262092588631, 452733616353125439, 896066047116, 0, 0, 0, 0, 0]
def w12mb_6 : List ℤ := [6449900343202424566, 23856008291733, 190759272801, 15265, 0, 0, 0, 0]
def w12mb_7 : List ℤ := [1338360198280489152, 705645682452083006, 4553470125971, 3075, 0, 0, 0, 0]
def w12mb_8 : List ℤ := [30407521812893366038, 130863283880168349, 4930255096720, 2290, 0, 0, 0, 0]
def w12mb_9 : List ℤ := [31450091558688081704, 91089406275124028, 4592708562503, 5206, 0, 0, 0, 0]
def w12mb_10 : List ℤ := [28101177011731289317, 190421532473004551, 3293690601962, 18, 0, 0, 0, 0]
def w12mb_11 : List ℤ := [19322919250195303383, 617487636436358, 3362081213220, 8438, 0, 0, 0, 0]
def w12mb_12 : List ℤ := [19103246057304466957, 258298290068873682, 5898382769476, 112, 0, 0, 0, 0]
def w12mb_13 : List ℤ := [32013335531850982469, 3138916067591643, 1083041295908, 21771, 0, 0, 0, 0]
def w12mb_14 : List ℤ := [5700468941338345240, 569529631910871988, 7209849810730, 8847, 0, 0, 0, 0]
def w12mb_15 : List ℤ := [36222380496315594866, 217330672378290687, 3972048683382, 22450, 0, 0, 0, 0]
def w12mb_16 : List ℤ := [19137552191401532675, 508886293430988110, 1486614738795, 5, 0, 0, 0, 0]
def w12mb_17 : List ℤ := [6877620070897122819, 117815550892230, 2225911218111, 21617, 0, 0, 0, 0]
def w12mb_18 : List ℤ := [10032692087299076821, 415149500077232093, 2311449904610, 29017, 0, 0, 0, 0]
def w12mb_19 : List ℤ := [10033976181153680661, 519318040776365071, 6931816052592, 9224, 0, 0, 0, 0]
def w12mb_20 : List ℤ := [28768872536585258271, 155708102585993041, 5997872667796, 89, 0, 0, 0, 0]
def w12mb_21 : List ℤ := [23976644925306206962, 1379643968358744, 5170154707533, 70064, 0, 0, 0, 0]
def w12mb_22 : List ℤ := [20065588805625482030, 1009719431154382825, 538239292444, 18, 0, 0, 0, 0]
def w12mb_23 : List ℤ := [1991467887690815889, 254013201270678, 4717363968353, 22278, 0, 0, 0, 0]
def w12mb_24 : List ℤ := [17043370397883546987, 275797800172396840, 6638890356615, 15544, 0, 0, 0, 0]
def w12mb_25 : List ℤ := [23129746970343605484, 179082087952135756, 8180913094906, 19340, 0, 0, 0, 0]
def w12mb_26 : List ℤ := [27501342403497466596, 209685441779794567, 9739168897759, 84728, 0, 0, 0, 0]
def w12mb_27 : List ℤ := [31490799409328429683, 859801346526217452, 474447474691, 61, 0, 0, 0, 0]
def w12mb_28 : List ℤ := [1472896629506387344, 600600506178213, 6851458229835, 25650, 0, 0, 0, 0]
def w12mb_29 : List ℤ := [20789644618531948942, 224498807605176354, 4196518724866, 65528, 0, 0, 0, 0]
def w12mb_30 : List ℤ := [12325467375099583489, 540085303490388028, 9851666785555, 433, 0, 0, 0, 0]
def w12mb_31 : List ℤ := [27789663262937994282, 3333479321727173, 8867433626975, 41852, 0, 0, 0, 0]
def w12mb_32 : List ℤ := [24319541248207533906, 302483577806180182, 10731197611058, 33418, 0, 0, 0, 0]
def w12mb_33 : List ℤ := [28337121536344265333, 228763719968078600, 8377935455648, 26324, 0, 0, 0, 0]
def w12mb_34 : List ℤ := [21392965736897804113, 169055673868088719, 10232760897412, 260, 0, 0, 0, 0]
def w12mb_35 : List ℤ := [25311581074576101845, 1518926506378830, 651276645920, 165447, 0, 0, 0, 0]
def w12mb_36 : List ℤ := [1575819293141271706, 923500761477919087, 9449172111364, 141098, 0, 0, 0, 0]
def w12mb_37 : List ℤ := [22045341889376076985, 741118740015122096, 4704005289140, 28685, 0, 0, 0, 0]
def w12mb_38 : List ℤ := [10556433532377421063, 142918813080776402, 12741531196586, 32678, 0, 0, 0, 0]
def w12mb_39 : List ℤ := [27781654694613212997, 152886891330103371, 12944917568469, 837, 0, 0, 0, 0]
def w12mb_40 : List ℤ := [27363390218452427470, 3623884730769871, 11505255785058, 53554, 0, 0, 0, 0]
def w12mb_41 : List ℤ := [23700106359706903605, 217308007089122249, 16771246130845, 24461, 0, 0, 0, 0]
def w12mb_42 : List ℤ := [33464092512221892398, 93510620945052925, 18695021029387, 12768, 0, 0, 0, 0]
def w12mb_43 : List ℤ := [36168538421333548112, 45730861244198701, 11644183559090, 138906, 0, 0, 0, 0]
def w12mb_44 : List ℤ := [21912970981577218351, 474695209902957668, 13224054966603, 310469, 0, 0, 0, 0]
def w12mb_45 : List ℤ := [24033687802034500347, 1001114606122388761, 799861467059, (-13), 0, 0, 0, 0]
def w12mb_46 : List ℤ := [1404933010232429267, (-37329418793012), 795271286224, 364292, 0, 0, 0, 0]
def w12mb_47 : List ℤ := [1375736700569001679, 1044243363813460159, 22558836098569, 10954, 0, 0, 0, 0]
def w12mb_48 : List ℤ := [37642335998296998491, 29230744568065361, 7706988428259, 550203, 0, 0, 0, 0]
def w12mb_49 : List ℤ := [12548205083628418476, 1405566753298940175, 2446148638586, 16389, 0, 0, 0, 0]
def w12mb_50 : List ℤ := [3833363809325503352, 40113640137047102, 23926216100884, 48801, 0, 0, 0, 0]
def w12mb_51 : List ℤ := [36646436997496678940, 112116013079506895, 22401041244849, 25495, 0, 0, 0, 0]
def w12mb_52 : List ℤ := [33332455140971731611, 55509140225500393, 25110328497613, 9812, 0, 0, 0, 0]
def w12mb_53 : List ℤ := [36365502720794033282, 19759804947612961, 10833791746377, 230253, 0, 0, 0, 0]
def w12mb_54 : List ℤ := [15321806344523963616, 442026645125134926, 11945084925725, 351327, 0, 0, 0, 0]
def w12mb_55 : List ℤ := [16434328727856576233, 642124298116704286, 18667733157593, 306758, 0, 0, 0, 0]
def w12mb_56 : List ℤ := [24857548010549203861, 535058101054353784, 9838195391821, 0, 0, 0, 0, 0]
def w12mb_57 : List ℤ := [12733695177875412341, 335117472657210644, 0, 0, 0, 0, 0, 0]
def w12mb_58 : List ℤ := [19886424856572846519, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12mb_0) (.leaf w12mb_32)) (.node (.leaf w12mb_16) (.leaf w12mb_48))) (.node (.node (.leaf w12mb_8) (.leaf w12mb_40)) (.node (.leaf w12mb_24) (.leaf w12mb_56)))) (.node (.node (.node (.leaf w12mb_4) (.leaf w12mb_36)) (.node (.leaf w12mb_20) (.leaf w12mb_52))) (.node (.node (.leaf w12mb_12) (.leaf w12mb_44)) (.leaf w12mb_28)))) (.node (.node (.node (.node (.leaf w12mb_2) (.leaf w12mb_34)) (.node (.leaf w12mb_18) (.leaf w12mb_50))) (.node (.node (.leaf w12mb_10) (.leaf w12mb_42)) (.node (.leaf w12mb_26) (.leaf w12mb_58)))) (.node (.node (.node (.leaf w12mb_6) (.leaf w12mb_38)) (.node (.leaf w12mb_22) (.leaf w12mb_54))) (.node (.node (.leaf w12mb_14) (.leaf w12mb_46)) (.leaf w12mb_30))))) (.node (.node (.node (.node (.node (.leaf w12mb_1) (.leaf w12mb_33)) (.node (.leaf w12mb_17) (.leaf w12mb_49))) (.node (.node (.leaf w12mb_9) (.leaf w12mb_41)) (.node (.leaf w12mb_25) (.leaf w12mb_57)))) (.node (.node (.node (.leaf w12mb_5) (.leaf w12mb_37)) (.node (.leaf w12mb_21) (.leaf w12mb_53))) (.node (.node (.leaf w12mb_13) (.leaf w12mb_45)) (.leaf w12mb_29)))) (.node (.node (.node (.node (.leaf w12mb_3) (.leaf w12mb_35)) (.node (.leaf w12mb_19) (.leaf w12mb_51))) (.node (.node (.leaf w12mb_11) (.leaf w12mb_43)) (.leaf w12mb_27))) (.node (.node (.node (.leaf w12mb_7) (.leaf w12mb_39)) (.node (.leaf w12mb_23) (.leaf w12mb_55))) (.node (.node (.leaf w12mb_15) (.leaf w12mb_47)) (.leaf w12mb_31)))))
def w12rb_0 : List ℤ := [1138704382246780929, 20660519069286401, 126211729153, 270, 2, 2, 2, 2]
def w12rb_1 : List ℤ := [1138704380099297281, 20894087376797697, 131984078721, 298, 2, 2, 2, 2]
def w12rb_2 : List ℤ := [1138704382246780929, 21127697761566721, 137953172481, 329, 2, 2, 2, 2]
def w12rb_3 : List ℤ := [1138704382246780929, 21361340929015809, 144123238401, 363, 2, 2, 2, 2]
def w12rb_4 : List ℤ := [1138704382246780929, 21595007819448321, 150498530817, 399, 2, 2, 2, 2]
def w12rb_5 : List ℤ := [1138704382246780929, 21828689675157505, 157083332097, 439, 2, 2, 2, 2]
def w12rb_6 : List ℤ := [1138704380099297281, 22062377805545473, 163881946881, 483, 2, 2, 2, 2]
def w12rb_7 : List ℤ := [1138704380099297281, 22296063922667521, 170898705921, 530, 2, 2, 2, 2]
def w12rb_8 : List ℤ := [1138704380099297281, 22529739738578945, 178137963009, 582, 2, 2, 2, 2]
def w12rb_9 : List ℤ := [1138704382246780929, 22763397401542657, 185604093185, 638, 2, 2, 2, 2]
def w12rb_10 : List ℤ := [1138704382246780929, 22997029126930433, 193301495553, 698, 2, 2, 2, 2]
def w12rb_11 : List ℤ := [1138704382246780929, 23230627364995073, 201234588673, 764, 2, 2, 2, 2]
def w12rb_12 : List ℤ := [1138704380099297281, 23464184733761537, 209407812097, 835, 2, 2, 2, 2]
def w12rb_13 : List ℤ := [1138704380099297281, 23697694019026945, 217825624065, 912, 2, 2, 2, 2]
def w12rb_14 : List ℤ := [1138704380099297281, 23931148275023873, 226492503553, 995, 2, 2, 2, 2]
def w12rb_15 : List ℤ := [1138704382246780929, 24164540623093761, 235412944897, 1085, 2, 2, 2, 2]
def w12rb_16 : List ℤ := [1138704382246780929, 24397864453013505, 244591461121, 1182, 2, 2, 2, 2]
def w12rb_17 : List ℤ := [1138704380099297281, 24631113288777729, 254032582401, 1286, 2, 2, 2, 2]
def w12rb_18 : List ℤ := [1138704382246780929, 24864280788598785, 263740853249, 1399, 2, 2, 2, 2]
def w12rb_19 : List ℤ := [1138704380099297281, 25097360845570049, 273720834561, 1520, 2, 2, 2, 2]
def w12rb_20 : List ℤ := [1138704382246780929, 25330347386339329, 283977100801, 1650, 2, 2, 2, 2]
def w12rb_21 : List ℤ := [1138704380099297281, 25563234673098753, 294514239489, 1790, 2, 2, 2, 2]
def w12rb_22 : List ℤ := [1138704382246780929, 25796016968040449, 305336850945, 1941, 2, 2, 2, 2]
def w12rb_23 : List ℤ := [1138704380099297281, 26028688667574273, 316449549825, 2103, 2, 2, 2, 2]
def w12rb_24 : List ℤ := [1138704382246780929, 26261244470099969, 327856960513, 2276, 2, 2, 2, 2]
def w12rb_25 : List ℤ := [1138704382246780929, 26493679074017281, 339563719681, 2462, 2, 2, 2, 2]
def w12rb_26 : List ℤ := [1138704380099297281, 26725987311943681, 351574471681, 2661, 2, 2, 2, 2]
def w12rb_27 : List ℤ := [1138704380099297281, 26958164217823233, 363893873153, 2874, 2, 2, 2, 2]
def w12rb_28 : List ℤ := [1138704380099297281, 27190204892708865, 376526588417, 3103, 2, 2, 2, 2]
def w12rb_29 : List ℤ := [1138704382246780929, 27422104638980097, 389477288961, 3347, 2, 2, 2, 2]
def w12rb_30 : List ℤ := [1138704380099297281, 27653858826125313, 402750656001, 3608, 2, 2, 2, 2]
def w12rb_31 : List ℤ := [1138704382246780929, 27885462924296193, 416351375873, 3886, 2, 2, 2, 2]
def w12rb_32 : List ℤ := [1138704382246780929, 28116912638525441, 430284143105, 4183, 2, 2, 2, 2]
def w12rb_33 : List ℤ := [1138704382246780929, 28348203573182465, 444553656321, 4500, 2, 2, 2, 2]
def w12rb_34 : List ℤ := [1138704382246780929, 28579331668180993, 459164619265, 4838, 2, 2, 2, 2]
def w12rb_35 : List ℤ := [1138704382246780929, 28810292863434753, 474121741825, 5198, 2, 2, 2, 2]
def w12rb_36 : List ℤ := [1138704380099297281, 29041083199520769, 489429736961, 5582, 2, 2, 2, 2]
def w12rb_37 : List ℤ := [1138704382246780929, 29271698784124929, 505093320193, 5990, 2, 2, 2, 2]
def w12rb_38 : List ℤ := [1138704380099297281, 29502135993368577, 521117211649, 6424, 2, 2, 2, 2]
def w12rb_39 : List ℤ := [1138704382246780929, 29732391136264193, 537506131457, 6885, 2, 2, 2, 2]
def w12rb_40 : List ℤ := [1138704382246780929, 29962460656041985, 554264807425, 7376, 2, 2, 2, 2]
def w12rb_41 : List ℤ := [1138704382246780929, 30192341130149889, 571397956609, 7896, 2, 2, 2, 2]
def w12rb_42 : List ℤ := [1138704382246780929, 30422029236699137, 588910307329, 8449, 2, 2, 2, 2]
def w12rb_43 : List ℤ := [1138704382246780929, 30651521620246529, 606806585345, 9035, 2, 2, 2, 2]
def w12rb_44 : List ℤ := [1138704382246780929, 30880815227338753, 625091516417, 9656, 2, 2, 2, 2]
def w12rb_45 : List ℤ := [1138704380099297281, 31109906870304769, 643769821185, 10314, 2, 2, 2, 2]
def w12rb_46 : List ℤ := [1138704380099297281, 31338793529245697, 662846224385, 11012, 2, 2, 2, 2]
def w12rb_47 : List ℤ := [1138704380099297281, 31567472385589249, 682325447681, 11750, 2, 2, 2, 2]
def w12rb_48 : List ℤ := [1138704382246780929, 31795940486545409, 702212207617, 12531, 2, 2, 2, 2]
def w12rb_49 : List ℤ := [1138704382246780929, 32024195147759617, 722511220737, 13358, 2, 2, 2, 2]
def w12rb_50 : List ℤ := [1138704380099297281, 32252233584214017, 743227199489, 14231, 2, 2, 2, 2]
def w12rb_51 : List ℤ := [1138704382246780929, 32480053279326209, 764364852225, 15154, 2, 2, 2, 2]
def w12rb_52 : List ℤ := [1138704382246780929, 32707651682959361, 785928882177, 16129, 2, 2, 2, 0]
def w12rb_53 : List ℤ := [1138704382246780929, 32935026211422209, 807923990529, 17158, 2, 2, 0, 0]
def w12rb_54 : List ℤ := [1138704382246780929, 33162174650122241, 830354872321, 18244, 2, 0, 0, 0]
def w12rb_55 : List ℤ := [1138704382246780929, 33389094482477057, 853226216449, 19390, 0, 0, 0, 0]
def w12rb_56 : List ℤ := [1138704382246780929, 33615783527448577, 876542706689, 0, 0, 0, 0, 0]
def w12rb_57 : List ℤ := [1138704380099297281, 33842239536889857, 0, 0, 0, 0, 0, 0]
def w12rb_58 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12rb_0) (.leaf w12rb_32)) (.node (.leaf w12rb_16) (.leaf w12rb_48))) (.node (.node (.leaf w12rb_8) (.leaf w12rb_40)) (.node (.leaf w12rb_24) (.leaf w12rb_56)))) (.node (.node (.node (.leaf w12rb_4) (.leaf w12rb_36)) (.node (.leaf w12rb_20) (.leaf w12rb_52))) (.node (.node (.leaf w12rb_12) (.leaf w12rb_44)) (.leaf w12rb_28)))) (.node (.node (.node (.node (.leaf w12rb_2) (.leaf w12rb_34)) (.node (.leaf w12rb_18) (.leaf w12rb_50))) (.node (.node (.leaf w12rb_10) (.leaf w12rb_42)) (.node (.leaf w12rb_26) (.leaf w12rb_58)))) (.node (.node (.node (.leaf w12rb_6) (.leaf w12rb_38)) (.node (.leaf w12rb_22) (.leaf w12rb_54))) (.node (.node (.leaf w12rb_14) (.leaf w12rb_46)) (.leaf w12rb_30))))) (.node (.node (.node (.node (.node (.leaf w12rb_1) (.leaf w12rb_33)) (.node (.leaf w12rb_17) (.leaf w12rb_49))) (.node (.node (.leaf w12rb_9) (.leaf w12rb_41)) (.node (.leaf w12rb_25) (.leaf w12rb_57)))) (.node (.node (.node (.leaf w12rb_5) (.leaf w12rb_37)) (.node (.leaf w12rb_21) (.leaf w12rb_53))) (.node (.node (.leaf w12rb_13) (.leaf w12rb_45)) (.leaf w12rb_29)))) (.node (.node (.node (.node (.leaf w12rb_3) (.leaf w12rb_35)) (.node (.leaf w12rb_19) (.leaf w12rb_51))) (.node (.node (.leaf w12rb_11) (.leaf w12rb_43)) (.leaf w12rb_27))) (.node (.node (.node (.leaf w12rb_7) (.leaf w12rb_39)) (.node (.leaf w12rb_23) (.leaf w12rb_55))) (.node (.node (.leaf w12rb_15) (.leaf w12rb_47)) (.leaf w12rb_31)))))
def w12cc_0 : List ℤ := [388069806865563]
def w12cc_1 : List ℤ := [350859932961861, 99581532972]
def w12cc_2 : List ℤ := [252273387947564, 766360004954, 36681119]
def w12cc_3 : List ℤ := [342077648331972, 4835321768653, 22778072, 0]
def w12cc_4 : List ℤ := [268983448611498, 19309076920, 59089007, 0, 0]
def w12cc_5 : List ℤ := [226398313463081, 7267199459259, 28732584, 0, 0, 0]
def w12cc_6 : List ℤ := [148194475999441, 8588738324708, 28146590, 0, 0, 0, 0]
def w12cc_7 : List ℤ := [8914256678261, 690408827, 16999130, 0, 0, 0, 0, 0]
def w12cc_8 : List ℤ := [96632666027643, 339986298137710, 5528579, 0, 0, 0, 0, 0]
def w12cc_9 : List ℤ := [359681261783703, 5808673722643, 2193901969, 0, 0, 0, 0, 0]
def w12cc_10 : List ℤ := [339142569095249, 1087698442112, 219131736, 1, 0, 0, 0, 0]
def w12cc_11 : List ℤ := [278044444206196, 2411535057237, 54841703, 0, 0, 0, 0, 0]
def w12cc_12 : List ℤ := [276349475678939, 9538002538, 41711937, 0, 0, 0, 0, 0]
def w12cc_13 : List ℤ := [363041765105505, 4014419442040, 51934247, 0, 0, 0, 0, 0]
def w12cc_14 : List ℤ := [137115025652599, 37133947505, 91671464, 0, 0, 0, 0, 0]
def w12cc_15 : List ℤ := [386743944033455, 17839847464142, 12812925, 0, 0, 0, 0, 0]
def w12cc_16 : List ℤ := [276590906877779, 2413545488508, 225840086, 0, 0, 0, 0, 0]
def w12cc_17 : List ℤ := [154233265679486, 7902103167006, 44111406, 0, 0, 0, 0, 0]
def w12cc_18 : List ℤ := [193388911935479, 3279652543, 23084496, 0, 0, 0, 0, 0]
def w12cc_19 : List ℤ := [193178090578504, 9220040113644, 61985434, 0, 0, 0, 0, 0]
def w12cc_20 : List ℤ := [343122772053425, 11546099877931, 51334907, 1, 0, 0, 0, 0]
def w12cc_21 : List ℤ := [311894675357673, 1949038313263, 154116459, 1, 0, 0, 0, 0]
def w12cc_22 : List ℤ := [283693899553160, 18998013959, 75077112, 0, 0, 0, 0, 0]
def w12cc_23 : List ℤ := [51174131876875, 15286588609843, 71195975, 0, 0, 0, 0, 0]
def w12cc_24 : List ℤ := [259803583294266, 21316508698, 8148642, 1, 0, 0, 0, 0]
def w12cc_25 : List ℤ := [305967164153206, 4559377159428, 395921205, 0, 0, 0, 0, 0]
def w12cc_26 : List ℤ := [335267411717618, 2513835799290, 109751438, 2, 0, 0, 0, 0]
def w12cc_27 : List ℤ := [359911007657408, 2686189575041, 114838317, 0, 0, 0, 0, 0]
def w12cc_28 : List ℤ := [22582500240978, 10260365064359, 124764324, 0, 0, 0, 0, 0]
def w12cc_29 : List ℤ := [289098667434048, 114225679732, 5661778, 1, 0, 0, 0, 0]
def w12cc_30 : List ℤ := [217282242187585, 3335245009492, 1303079319, 0, 0, 0, 0, 0]
def w12cc_31 : List ℤ := [336934638458307, 10675739003109, 62345188, 5, 0, 0, 0, 0]
def w12cc_32 : List ℤ := [314217871399680, 42486298790, 194735595, 1, 0, 0, 0, 0]
def w12cc_33 : List ℤ := [340542458703910, 4134574089198, 113034794, 0, 0, 0, 0, 0]
def w12cc_34 : List ℤ := [293514954077227, 2885197026666, 146682118, 1, 0, 0, 0, 0]
def w12cc_35 : List ℤ := [320907421277949, 2473769310627, 105663649, 0, 0, 0, 0, 0]
def w12cc_36 : List ℤ := [32270547387950, 20327885329, 149734699, 0, 0, 0, 0, 0]
def w12cc_37 : List ℤ := [271750290797522, 122911009860423, 8716570, 0, 0, 0, 0, 0]
def w12cc_38 : List ℤ := [198674819381614, 11712687286907, 1257613783, 2, 0, 0, 0, 0]
def w12cc_39 : List ℤ := [337014996505048, 3089625344995, 74345998, 19, 0, 0, 0, 0]
def w12cc_40 : List ℤ := [334344803887540, 1948409875021, 275447387, 0, 0, 0, 0, 0]
def w12cc_41 : List ℤ := [309926736564047, 46551179469, 164971880, 1, 0, 0, 0, 0]
def w12cc_42 : List ℤ := [371455976611696, 3011456149521, 147795619, 0, 0, 0, 0, 0]
def w12cc_43 : List ℤ := [386782854864551, 1081216575219, 232416069, 1, 0, 0, 0, 0]
def w12cc_44 : List ℤ := [297275497495010, 507810305638, 216161561, 0, 0, 0, 0, 0]
def w12cc_45 : List ℤ := [312141608389422, 6858285844682, 129300942, 0, 0, 0, 0, 0]
def w12cc_46 : List ℤ := [9896463121898, 13775008095519, 191058073, 2, 0, 0, 0, 0]
def w12cc_47 : List ℤ := [12662068529964, (-16215918391), 11005834, 4, 0, 0, 0, 0]
def w12cc_48 : List ℤ := [174527210205163, 354206825814207, 345139887, 0, 0, 0, 0, 0]
def w12cc_49 : List ℤ := [219411243472985, 703814152230, 7651945893, 158, 0, 0, 0, 0]
def w12cc_50 : List ℤ := [99763997832812, 27513918652122, 189662471, 4, 0, 0, 0, 0]
def w12cc_51 : List ℤ := [389404682607934, 1726930143120, 47883273, 14, 0, 0, 0, 0]
def w12cc_52 : List ℤ := [370677838688932, 1236587160375, 1030054107, 0, 0, 0, 0, 0]
def w12cc_53 : List ℤ := [387850565884607, 643172079595, 247073915, 2, 0, 0, 0, 0]
def w12cc_54 : List ℤ := [245039766515617, 218815018877, 290948172, 0, 0, 0, 0, 0]
def w12cc_55 : List ℤ := [254481444006585, 7747681062211, 119970899, 0, 0, 0, 0, 0]
def w12cc_56 : List ℤ := [317614368284495, 10837337272348, 209369074, 3, 0, 0, 0, 0]
def w12cc_57 : List ℤ := [221066710362470, 7235357907367, 315061492, 6, 0, 0, 0, 0]
def w12cc_58 : List ℤ := [282392579848812, 6510784099716, 133037833, 5, 0, 0, 0, 0]
def w12ccT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12cc_0) (.leaf w12cc_32)) (.node (.leaf w12cc_16) (.leaf w12cc_48))) (.node (.node (.leaf w12cc_8) (.leaf w12cc_40)) (.node (.leaf w12cc_24) (.leaf w12cc_56)))) (.node (.node (.node (.leaf w12cc_4) (.leaf w12cc_36)) (.node (.leaf w12cc_20) (.leaf w12cc_52))) (.node (.node (.leaf w12cc_12) (.leaf w12cc_44)) (.leaf w12cc_28)))) (.node (.node (.node (.node (.leaf w12cc_2) (.leaf w12cc_34)) (.node (.leaf w12cc_18) (.leaf w12cc_50))) (.node (.node (.leaf w12cc_10) (.leaf w12cc_42)) (.node (.leaf w12cc_26) (.leaf w12cc_58)))) (.node (.node (.node (.leaf w12cc_6) (.leaf w12cc_38)) (.node (.leaf w12cc_22) (.leaf w12cc_54))) (.node (.node (.leaf w12cc_14) (.leaf w12cc_46)) (.leaf w12cc_30))))) (.node (.node (.node (.node (.node (.leaf w12cc_1) (.leaf w12cc_33)) (.node (.leaf w12cc_17) (.leaf w12cc_49))) (.node (.node (.leaf w12cc_9) (.leaf w12cc_41)) (.node (.leaf w12cc_25) (.leaf w12cc_57)))) (.node (.node (.node (.leaf w12cc_5) (.leaf w12cc_37)) (.node (.leaf w12cc_21) (.leaf w12cc_53))) (.node (.node (.leaf w12cc_13) (.leaf w12cc_45)) (.leaf w12cc_29)))) (.node (.node (.node (.node (.leaf w12cc_3) (.leaf w12cc_35)) (.node (.leaf w12cc_19) (.leaf w12cc_51))) (.node (.node (.leaf w12cc_11) (.leaf w12cc_43)) (.leaf w12cc_27))) (.node (.node (.node (.leaf w12cc_7) (.leaf w12cc_39)) (.node (.leaf w12cc_23) (.leaf w12cc_55))) (.node (.node (.leaf w12cc_15) (.leaf w12cc_47)) (.leaf w12cc_31)))))
def w12far_0 : List ℤ := [102]
def w12far_1 : List ℤ := [100]
def w12far_2 : List ℤ := [98]
def w12far_3 : List ℤ := [96]
def w12far_4 : List ℤ := [94]
def w12far_5 : List ℤ := [92]
def w12far_6 : List ℤ := [90]
def w12far_7 : List ℤ := [88]
def w12far_8 : List ℤ := [88]
def w12far_9 : List ℤ := [88]
def w12far_10 : List ℤ := [88]
def w12far_11 : List ℤ := [88]
def w12far_12 : List ℤ := [88]
def w12far_13 : List ℤ := [88]
def w12far_14 : List ℤ := [88]
def w12far_15 : List ℤ := [88]
def w12far_16 : List ℤ := [88]
def w12far_17 : List ℤ := [88]
def w12far_18 : List ℤ := [88]
def w12far_19 : List ℤ := [88]
def w12far_20 : List ℤ := [88]
def w12far_21 : List ℤ := [88]
def w12far_22 : List ℤ := [88]
def w12far_23 : List ℤ := [88]
def w12far_24 : List ℤ := [88]
def w12far_25 : List ℤ := [88]
def w12far_26 : List ℤ := [88]
def w12far_27 : List ℤ := [88]
def w12far_28 : List ℤ := [88]
def w12far_29 : List ℤ := [88]
def w12far_30 : List ℤ := [88]
def w12far_31 : List ℤ := [88]
def w12far_32 : List ℤ := [88]
def w12far_33 : List ℤ := [88]
def w12far_34 : List ℤ := [88]
def w12far_35 : List ℤ := [88]
def w12far_36 : List ℤ := [88]
def w12far_37 : List ℤ := [88]
def w12far_38 : List ℤ := [88]
def w12far_39 : List ℤ := [88]
def w12far_40 : List ℤ := [88]
def w12far_41 : List ℤ := [88]
def w12far_42 : List ℤ := [88]
def w12far_43 : List ℤ := [88]
def w12far_44 : List ℤ := [88]
def w12far_45 : List ℤ := [88]
def w12far_46 : List ℤ := [88]
def w12far_47 : List ℤ := [88]
def w12far_48 : List ℤ := [88]
def w12far_49 : List ℤ := [88]
def w12far_50 : List ℤ := [88]
def w12far_51 : List ℤ := [88]
def w12far_52 : List ℤ := [90]
def w12far_53 : List ℤ := [92]
def w12far_54 : List ℤ := [94]
def w12far_55 : List ℤ := [96]
def w12far_56 : List ℤ := [98]
def w12far_57 : List ℤ := [100]
def w12far_58 : List ℤ := [102]
def w12farT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12far_0) (.leaf w12far_32)) (.node (.leaf w12far_16) (.leaf w12far_48))) (.node (.node (.leaf w12far_8) (.leaf w12far_40)) (.node (.leaf w12far_24) (.leaf w12far_56)))) (.node (.node (.node (.leaf w12far_4) (.leaf w12far_36)) (.node (.leaf w12far_20) (.leaf w12far_52))) (.node (.node (.leaf w12far_12) (.leaf w12far_44)) (.leaf w12far_28)))) (.node (.node (.node (.node (.leaf w12far_2) (.leaf w12far_34)) (.node (.leaf w12far_18) (.leaf w12far_50))) (.node (.node (.leaf w12far_10) (.leaf w12far_42)) (.node (.leaf w12far_26) (.leaf w12far_58)))) (.node (.node (.node (.leaf w12far_6) (.leaf w12far_38)) (.node (.leaf w12far_22) (.leaf w12far_54))) (.node (.node (.leaf w12far_14) (.leaf w12far_46)) (.leaf w12far_30))))) (.node (.node (.node (.node (.node (.leaf w12far_1) (.leaf w12far_33)) (.node (.leaf w12far_17) (.leaf w12far_49))) (.node (.node (.leaf w12far_9) (.leaf w12far_41)) (.node (.leaf w12far_25) (.leaf w12far_57)))) (.node (.node (.node (.leaf w12far_5) (.leaf w12far_37)) (.node (.leaf w12far_21) (.leaf w12far_53))) (.node (.node (.leaf w12far_13) (.leaf w12far_45)) (.leaf w12far_29)))) (.node (.node (.node (.node (.leaf w12far_3) (.leaf w12far_35)) (.node (.leaf w12far_19) (.leaf w12far_51))) (.node (.node (.leaf w12far_11) (.leaf w12far_43)) (.leaf w12far_27))) (.node (.node (.node (.leaf w12far_7) (.leaf w12far_39)) (.node (.leaf w12far_23) (.leaf w12far_55))) (.node (.node (.leaf w12far_15) (.leaf w12far_47)) (.leaf w12far_31)))))
def w12Sigma : ℤ := 1342958656972387651
def w12Mu : ℤ := 136795400582312336
def w12C (k i : ℕ) : ℤ := w12ccT.get2 i (i - k)
theorem w12_check : gramBandCheck 59 64 48 8 8 w12mbT.get2 w12rbT.get2 (fun i => w12farT.get2 i 0) w12Sigma w12C w12Mu = true := by
  decide +kernel
theorem w12_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 59, ∀ j < 59, near 8 i j → |W i j - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 59, ∑ j ∈ (range 59).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w12farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w12Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 59, x i ^ 2 ≤ qform 59 W x :=
  (gramBand_blocks (by decide) (by decide) w12_check W hWs hnear hfar).2 x

def w13mb_0 : List ℤ := [21414837657184354243, 2038288301134781, 16199020063643, 683250, 0, 0, 0, 0]
def w13mb_1 : List ℤ := [18499812714847500586, 863777487891578201, 13942712738355, 358726, 0, 0, 0, 0]
def w13mb_2 : List ℤ := [15424015297641879286, 433594822665092933, 15751208618104, 4669, 0, 0, 0, 0]
def w13mb_3 : List ℤ := [16988333240335778835, 5391915982101643, 27736458266347, 159564, 0, 0, 0, 0]
def w13mb_4 : List ℤ := [29301106514221005587, 171481147701511188, 6227337674685, 868588, 0, 0, 0, 0]
def w13mb_5 : List ℤ := [6433196592854671141, 893250788091241171, 36357133518670, 137327, 0, 0, 0, 0]
def w13mb_6 : List ℤ := [36482628814077758538, 134978902150691457, 36759205031288, 1250941, 0, 0, 0, 0]
def w13mb_7 : List ℤ := [35948205887789668757, 1169475275672267877, 2056857472328, 3167, 0, 0, 0, 0]
def w13mb_8 : List ℤ := [1952532427032159976, 2861889405864415, 27564846499758, 311513, 0, 0, 0, 0]
def w13mb_9 : List ℤ := [25730739950542729378, 262041030174798858, 37963353042524, 126796, 0, 0, 0, 0]
def w13mb_10 : List ℤ := [34548159590558470112, 101463519402512918, 35078459886930, 214486, 0, 0, 0, 0]
def w13mb_11 : List ℤ := [31178000835271948298, 163742887698066830, 38846944222235, 267505, 0, 0, 0, 0]
def w13mb_12 : List ℤ := [33698861068309318136, 195983602290905267, 41591366856979, 0, 0, 0, 0, 0]
def w13mb_13 : List ℤ := [35173628769811125333, 24601887162390021, 0, 0, 0, 0, 0, 0]
def w13mb_14 : List ℤ := [35207511480655830788, 0, 0, 0, 0, 0, 0, 0]
def w13mbT : RowTree := .node (.node (.node (.node (.leaf w13mb_0) (.leaf w13mb_8)) (.node (.leaf w13mb_4) (.leaf w13mb_12))) (.node (.node (.leaf w13mb_2) (.leaf w13mb_10)) (.node (.leaf w13mb_6) (.leaf w13mb_14)))) (.node (.node (.node (.leaf w13mb_1) (.leaf w13mb_9)) (.node (.leaf w13mb_5) (.leaf w13mb_13))) (.node (.node (.leaf w13mb_3) (.leaf w13mb_11)) (.leaf w13mb_7)))
def w13rb_0 : List ℤ := [1138704382246780929, 34745691611856897, 999965806593, 27672, 2, 2, 2, 2]
def w13rb_1 : List ℤ := [1138704382246780929, 34970951774896129, 1026051148801, 29317, 2, 2, 2, 2]
def w13rb_2 : List ℤ := [1138704382246780929, 35195966856364033, 1052614223873, 31045, 2, 2, 2, 2]
def w13rb_3 : List ℤ := [1138704382246780929, 35420735245647873, 1079659654145, 32862, 2, 2, 2, 2]
def w13rb_4 : List ℤ := [1138704382246780929, 35645255097253889, 1107192059905, 34770, 2, 2, 2, 2]
def w13rb_5 : List ℤ := [1138704380099297281, 35869524867678209, 1135216035841, 36774, 2, 2, 2, 2]
def w13rb_6 : List ℤ := [1138704382246780929, 36093542912753665, 1163736178689, 38878, 2, 2, 2, 2]
def w13rb_7 : List ℤ := [1138704382246780929, 36317307487649793, 1192757073921, 41085, 2, 2, 2, 2]
def w13rb_8 : List ℤ := [1138704380099297281, 36540817115971585, 1222283294721, 43400, 2, 2, 2, 0]
def w13rb_9 : List ℤ := [1138704382246780929, 36764070321324033, 1252319401985, 45827, 2, 2, 0, 0]
def w13rb_10 : List ℤ := [1138704382246780929, 36987065694420993, 1282869952513, 48372, 2, 0, 0, 0]
def w13rb_11 : List ℤ := [1138704382246780929, 37209801825976321, 1313939478529, 51038, 0, 0, 0, 0]
def w13rb_12 : List ℤ := [1138704380099297281, 37432277373812737, 1345532514305, 0, 0, 0, 0, 0]
def w13rb_13 : List ℤ := [1138704380099297281, 37654491062861825, 0, 0, 0, 0, 0, 0]
def w13rb_14 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w13rbT : RowTree := .node (.node (.node (.node (.leaf w13rb_0) (.leaf w13rb_8)) (.node (.leaf w13rb_4) (.leaf w13rb_12))) (.node (.node (.leaf w13rb_2) (.leaf w13rb_10)) (.node (.leaf w13rb_6) (.leaf w13rb_14)))) (.node (.node (.node (.leaf w13rb_1) (.leaf w13rb_9)) (.node (.leaf w13rb_5) (.leaf w13rb_13))) (.node (.node (.leaf w13rb_3) (.leaf w13rb_11)) (.leaf w13rb_7)))
def w13cc_0 : List ℤ := [136424348620466]
def w13cc_1 : List ℤ := [124274167223159, 16042557069]
def w13cc_2 : List ℤ := [109933041924021, 7463127969854, 127496048]
def w13cc_3 : List ℤ := [117482880595352, 4235014228300, 120466499, 5]
def w13cc_4 : List ℤ := [164439707207476, 49274193254, 153845751, 3, 0]
def w13cc_5 : List ℤ := [49844284626534, 1119720236374, 253499022, 0, 0, 0]
def w13cc_6 : List ℤ := [185419223195852, 19242340263284, 40662642, 1, 0, 0, 0]
def w13cc_7 : List ℤ := [184761029085002, 781566330866, 783202631, 6, 0, 0, 0, 0]
def w13cc_8 : List ℤ := [5631350062579, 13592848616087, 425736826, 6, 0, 0, 0, 0]
def w13cc_9 : List ℤ := [152197033825065, 1091336562563, 11953462, 7, 0, 0, 0, 0]
def w13cc_10 : List ℤ := [180743181807224, 1848609889629, 10511699053, 0, 0, 0, 0, 0]
def w13cc_11 : List ℤ := [170446455386563, 602762041651, 267829397, 119, 0, 0, 0, 0]
def w13cc_12 : List ℤ := [178206533039725, 1031511396909, 208390763, 1, 0, 0, 0, 0]
def w13cc_13 : List ℤ := [182593213767992, 1180851984366, 244719602, 1, 0, 0, 0, 0]
def w13cc_14 : List ℤ := [182806534471255, 144670104272, 250599062, 2, 0, 0, 0, 0]
def w13ccT : RowTree := .node (.node (.node (.node (.leaf w13cc_0) (.leaf w13cc_8)) (.node (.leaf w13cc_4) (.leaf w13cc_12))) (.node (.node (.leaf w13cc_2) (.leaf w13cc_10)) (.node (.leaf w13cc_6) (.leaf w13cc_14)))) (.node (.node (.node (.leaf w13cc_1) (.leaf w13cc_9)) (.node (.leaf w13cc_5) (.leaf w13cc_13))) (.node (.node (.leaf w13cc_3) (.leaf w13cc_11)) (.leaf w13cc_7)))
def w13far_0 : List ℤ := [14]
def w13far_1 : List ℤ := [12]
def w13far_2 : List ℤ := [10]
def w13far_3 : List ℤ := [8]
def w13far_4 : List ℤ := [6]
def w13far_5 : List ℤ := [4]
def w13far_6 : List ℤ := [2]
def w13far_7 : List ℤ := [0]
def w13far_8 : List ℤ := [2]
def w13far_9 : List ℤ := [4]
def w13far_10 : List ℤ := [6]
def w13far_11 : List ℤ := [8]
def w13far_12 : List ℤ := [10]
def w13far_13 : List ℤ := [12]
def w13far_14 : List ℤ := [14]
def w13farT : RowTree := .node (.node (.node (.node (.leaf w13far_0) (.leaf w13far_8)) (.node (.leaf w13far_4) (.leaf w13far_12))) (.node (.node (.leaf w13far_2) (.leaf w13far_10)) (.node (.leaf w13far_6) (.leaf w13far_14)))) (.node (.node (.node (.leaf w13far_1) (.leaf w13far_9)) (.node (.leaf w13far_5) (.leaf w13far_13))) (.node (.node (.leaf w13far_3) (.leaf w13far_11)) (.leaf w13far_7)))
def w13Sigma : ℤ := 124657978535067909711462
def w13Mu : ℤ := 47644355068773925815601
def w13C (k i : ℕ) : ℤ := w13ccT.get2 i (i - k)
def w13Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 256, 128, 128, 128, 128, 128, 128]
def w13wt (i : ℕ) : ℕ := w13Wt.getD i 1
theorem w13_check : gramBandCheck 15 (64 + 2 * 8) 48 8 8 (scaleBand w13wt w13mbT.get2)
    (scaleBand w13wt w13rbT.get2) (scaleFar w13wt 256 (fun i => w13farT.get2 i 0)) w13Sigma w13C w13Mu = true := by decide +kernel
theorem w13_wt : ∀ i < 15, 0 < w13wt i ∧ w13wt i ≤ 256 := by decide +kernel
theorem w13_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 15, ∀ j < 15, near 8 i j → |W i j - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 15, ∑ j ∈ (range 15).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w13farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w13Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 15, x i ^ 2 ≤ qform 15 W x :=
  gramBand_scaled w13wt 256 (fun i hi => (w13_wt i hi).1) (fun i hi => (w13_wt i hi).2) (by decide)
    (by decide) (by decide) w13_check W hWs hnear hfar x

def w14mb_0 : List ℤ := [7459905930143979948, 1101900049535772331, 39034140502512, 534498, 0, 0, 0, 0]
def w14mb_1 : List ℤ := [29362070502736835667, 298630450432857080, 33670164256563, 207447, 0, 0, 0, 0]
def w14mb_2 : List ℤ := [24746052651259813293, 110976033392387216, 47703127297515, 582956, 0, 0, 0, 0]
def w14mb_3 : List ℤ := [34313944031939615414, 297346000533088574, 36235463836477, 7769, 0, 0, 0, 0]
def w14mb_4 : List ℤ := [25459545018339375744, 3722824955290512, 20127080299421, 1733429, 0, 0, 0, 0]
def w14mb_5 : List ℤ := [13896788503453658610, 801693986054039788, 46256367955164, 19282, 0, 0, 0, 0]
def w14mb_6 : List ℤ := [31105154437078781184, 8439471925812268, 9229741797337, 2498131, 0, 0, 0, 0]
def w14mb_7 : List ℤ := [6103528514994626729, 1057682221883168082, 57762122471978, 3065130, 0, 0, 0, 0]
def w14mb_8 : List ℤ := [37230824572392827624, 1246988922047385156, 5886507607426, 1323302, 0, 0, 0, 0]
def w14mb_9 : List ℤ := [3695212952763773122, 517848310153025654, 28513898335650, 3483, 0, 0, 0, 0]
def w14mb_10 : List ℤ := [17550793538000138181, 1287288324759435, 18959574992784, 2149596, 0, 0, 0, 0]
def w14mb_11 : List ℤ := [11487772807449381574, 764388176935210074, 26276728397969, 2007230, 0, 0, 0, 0]
def w14mb_12 : List ℤ := [15578280960514235289, 684732625932662477, 62315450573326, 1005111, 0, 0, 0, 0]
def w14mb_13 : List ℤ := [36057895601582756988, 331657624794669959, 45320317224640, 117694, 0, 0, 0, 0]
def w14mb_14 : List ℤ := [25645531521812980597, 37351312543816287, 65746387113015, 1080374, 0, 0, 0, 0]
def w14mb_15 : List ℤ := [36509383746501833174, 327301302231211858, 51520845045644, 0, 0, 0, 0, 0]
def w14mb_16 : List ℤ := [27972390744654276023, 377157877041971930, 0, 0, 0, 0, 0, 0]
def w14mb_17 : List ℤ := [23347003072208401300, 0, 0, 0, 0, 0, 0, 0]
def w14mbT : RowTree := .node (.node (.node (.node (.node (.leaf w14mb_0) (.leaf w14mb_16)) (.leaf w14mb_8)) (.node (.leaf w14mb_4) (.leaf w14mb_12))) (.node (.node (.leaf w14mb_2) (.leaf w14mb_10)) (.node (.leaf w14mb_6) (.leaf w14mb_14)))) (.node (.node (.node (.node (.leaf w14mb_1) (.leaf w14mb_17)) (.leaf w14mb_9)) (.node (.leaf w14mb_5) (.leaf w14mb_13))) (.node (.node (.leaf w14mb_3) (.leaf w14mb_11)) (.node (.leaf w14mb_7) (.leaf w14mb_15))))
def w14rb_0 : List ℤ := [1138704380099297281, 38540702065360897, 1511507949569, 69870, 2, 2, 2, 2]
def w14rb_1 : List ℤ := [1138704380099297281, 38761588139753473, 1546336436225, 73532, 2, 2, 2, 2]
def w14rb_2 : List ℤ := [1138704382246780929, 38982205308928001, 1581719777281, 77358, 2, 2, 2, 2]
def w14rb_3 : List ℤ := [1138704382246780929, 39202552700469249, 1617662404609, 81355, 2, 2, 2, 2]
def w14rb_4 : List ℤ := [1138704380099297281, 39422629106417665, 1654168721409, 85530, 2, 2, 2, 2]
def w14rb_5 : List ℤ := [1138704382246780929, 39642433788575745, 1691243126785, 89889, 2, 2, 2, 2]
def w14rb_6 : List ℤ := [1138704380099297281, 39861965606092801, 1728890001409, 94438, 2, 2, 2, 2]
def w14rb_7 : List ℤ := [1138704380099297281, 40081223887880193, 1767113719809, 99184, 2, 2, 2, 2]
def w14rb_8 : List ℤ := [1138704382246780929, 40300207627304961, 1805918625793, 104135, 2, 2, 2, 2]
def w14rb_9 : List ℤ := [1138704380099297281, 40518916153278465, 1845309065217, 109298, 2, 2, 2, 2]
def w14rb_10 : List ℤ := [1138704382246780929, 40737348459167745, 1885289355265, 114680, 2, 2, 2, 2]
def w14rb_11 : List ℤ := [1138704382246780929, 40955504008101889, 1925863804929, 120289, 2, 2, 2, 0]
def w14rb_12 : List ℤ := [1138704380099297281, 41173382061883393, 1967036708865, 126133, 2, 2, 0, 0]
def w14rb_13 : List ℤ := [1138704380099297281, 41390981680988161, 2008812337153, 132220, 2, 0, 0, 0]
def w14rb_14 : List ℤ := [1138704380099297281, 41608302462763009, 2051194951681, 138559, 0, 0, 0, 0]
def w14rb_15 : List ℤ := [1138704382246780929, 41825343669010433, 2094188795905, 0, 0, 0, 0, 0]
def w14rb_16 : List ℤ := [1138704380099297281, 42042104695750657, 0, 0, 0, 0, 0, 0]
def w14rb_17 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w14rbT : RowTree := .node (.node (.node (.node (.node (.leaf w14rb_0) (.leaf w14rb_16)) (.leaf w14rb_8)) (.node (.leaf w14rb_4) (.leaf w14rb_12))) (.node (.node (.leaf w14rb_2) (.leaf w14rb_10)) (.node (.leaf w14rb_6) (.leaf w14rb_14)))) (.node (.node (.node (.node (.leaf w14rb_1) (.leaf w14rb_17)) (.leaf w14rb_9)) (.node (.leaf w14rb_5) (.leaf w14rb_13))) (.node (.node (.leaf w14rb_3) (.leaf w14rb_11)) (.node (.leaf w14rb_7) (.leaf w14rb_15))))
def w14cc_0 : List ℤ := [93527002815372]
def w14cc_1 : List ℤ := [271489338975715, 35691272815546]
def w14cc_2 : List ℤ := [246949612817524, 3332088257312, 1264341678]
def w14cc_3 : List ℤ := [299961681121080, 1361369703706, 375707014, 17]
def w14cc_4 : List ℤ := [251286650250675, 3002982413436, 585187920, 2, 0]
def w14cc_5 : List ℤ := [167703400660569, 44876370931, 365952650, 7, 0, 0]
def w14cc_6 : List ℤ := [282921242045109, 14481835333137, 242643249, 0, 0, 0, 0]
def w14cc_7 : List ℤ := [67177738162427, 90323543333, 835577064, 21, 0, 0, 0, 0]
def w14cc_8 : List ℤ := [310661183687075, 47696518132104, 98828191, 0, 0, 0, 0, 0]
def w14cc_9 : List ℤ := [13912717256471, 14478370135497, 3101530966, 32, 0, 0, 0, 0]
def w14cc_10 : List ℤ := [145388824985727, 134260656615987, 57402051, 138, 0, 0, 0, 0]
def w14cc_11 : List ℤ := [144286496431214, 19995792389, 7392698469, 13, 0, 0, 0, 0]
def w14cc_12 : List ℤ := [181525475737451, 16048894495357, 395052142, 1, 0, 0, 0, 0]
def w14cc_13 : List ℤ := [308412294127997, 11427163322290, 551699328, 45, 0, 0, 0, 0]
def w14cc_14 : List ℤ := [252375831783456, 3257691974627, 1039956096, 42, 0, 0, 0, 0]
def w14cc_15 : List ℤ := [310827326995535, 448341962786, 445162025, 17, 0, 0, 0, 0]
def w14cc_16 : List ℤ := [265970607727002, 3189959983309, 789188921, 1, 0, 0, 0, 0]
def w14cc_17 : List ℤ := [238425323290686, 4295817060903, 502135163, 13, 0, 0, 0, 0]
def w14ccT : RowTree := .node (.node (.node (.node (.node (.leaf w14cc_0) (.leaf w14cc_16)) (.leaf w14cc_8)) (.node (.leaf w14cc_4) (.leaf w14cc_12))) (.node (.node (.leaf w14cc_2) (.leaf w14cc_10)) (.node (.leaf w14cc_6) (.leaf w14cc_14)))) (.node (.node (.node (.node (.leaf w14cc_1) (.leaf w14cc_17)) (.leaf w14cc_9)) (.node (.leaf w14cc_5) (.leaf w14cc_13))) (.node (.node (.leaf w14cc_3) (.leaf w14cc_11)) (.node (.leaf w14cc_7) (.leaf w14cc_15))))
def w14far_0 : List ℤ := [20]
def w14far_1 : List ℤ := [18]
def w14far_2 : List ℤ := [16]
def w14far_3 : List ℤ := [14]
def w14far_4 : List ℤ := [12]
def w14far_5 : List ℤ := [10]
def w14far_6 : List ℤ := [8]
def w14far_7 : List ℤ := [6]
def w14far_8 : List ℤ := [6]
def w14far_9 : List ℤ := [6]
def w14far_10 : List ℤ := [6]
def w14far_11 : List ℤ := [8]
def w14far_12 : List ℤ := [10]
def w14far_13 : List ℤ := [12]
def w14far_14 : List ℤ := [14]
def w14far_15 : List ℤ := [16]
def w14far_16 : List ℤ := [18]
def w14far_17 : List ℤ := [20]
def w14farT : RowTree := .node (.node (.node (.node (.node (.leaf w14far_0) (.leaf w14far_16)) (.leaf w14far_8)) (.node (.leaf w14far_4) (.leaf w14far_12))) (.node (.node (.leaf w14far_2) (.leaf w14far_10)) (.node (.leaf w14far_6) (.leaf w14far_14)))) (.node (.node (.node (.node (.leaf w14far_1) (.leaf w14far_17)) (.leaf w14far_9)) (.node (.leaf w14far_5) (.leaf w14far_13))) (.node (.node (.leaf w14far_3) (.leaf w14far_11)) (.node (.leaf w14far_7) (.leaf w14far_15))))
def w14Sigma : ℤ := 236017332016258654999879
def w14Mu : ℤ := 156942718361416025115920
def w14C (k i : ℕ) : ℤ := w14ccT.get2 i (i - k)
def w14Wt : List ℕ := [215, 215, 215, 215, 215, 215, 215, 215, 215, 256, 215, 215, 215, 215, 215, 215, 215, 215]
def w14wt (i : ℕ) : ℕ := w14Wt.getD i 1
theorem w14_check : gramBandCheck 18 (64 + 2 * 8) 48 8 8 (scaleBand w14wt w14mbT.get2)
    (scaleBand w14wt w14rbT.get2) (scaleFar w14wt 256 (fun i => w14farT.get2 i 0)) w14Sigma w14C w14Mu = true := by decide +kernel
theorem w14_wt : ∀ i < 18, 0 < w14wt i ∧ w14wt i ≤ 256 := by decide +kernel
theorem w14_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 18, ∀ j < 18, near 8 i j → |W i j - (symm (bandUp 8 w14mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w14rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w14farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w14Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 18, x i ^ 2 ≤ qform 18 W x :=
  gramBand_scaled w14wt 256 (fun i hi => (w14_wt i hi).1) (fun i hi => (w14_wt i hi).2) (by decide)
    (by decide) (by decide) w14_check W hWs hnear hfar x

def w15mb_0 : List ℤ := [33110342701465443301, 743222083982479074, 34979313703394, 4820372, 0, 0, 0, 0]
def w15mb_1 : List ℤ := [17139942785846362273, 1142647455972350258, 12100185341343, 332, 0, 0, 0, 0]
def w15mb_2 : List ℤ := [5803733625343702015, 75466167757446, 11486035517063, 5526442, 0, 0, 0, 0]
def w15mb_3 : List ℤ := [5441738265294694028, 1204646111192511963, 77047800048818, 857880, 0, 0, 0, 0]
def w15mb_4 : List ℤ := [35673085092125996406, 179875793387263367, 80852030121161, 336873, 0, 0, 0, 0]
def w15mb_5 : List ℤ := [36682211262886998005, 67893123211866869, 79784005978746, 588203, 0, 0, 0, 0]
def w15mb_6 : List ℤ := [35525577297546844092, 113405755508190912, 64045953087322, 9110392, 0, 0, 0, 0]
def w15mb_7 : List ℤ := [28000909211046653853, 1702091587639069618, 5948032224796, 1030158, 0, 0, 0, 0]
def w15mb_8 : List ℤ := [2535841409825096054, 186722141795122866, 76715920842137, 82060, 0, 0, 0, 0]
def w15mb_9 : List ℤ := [32196041704821860942, 14069717923324159, 37105075030781, 4196474, 0, 0, 0, 0]
def w15mb_10 : List ℤ := [15331910303254019889, 696491219915823197, 16153130895659, 7723389, 0, 0, 0, 0]
def w15mb_11 : List ℤ := [6555754215043144938, 1237808960551617359, 94359746118079, 9096629, 0, 0, 0, 0]
def w15mb_12 : List ℤ := [37451787275160440795, 1408446992317077938, 9609111595762, 316028, 0, 0, 0, 0]
def w15mb_13 : List ℤ := [3729214945668862759, 47546765519924649, 96093224635180, 2343451, 0, 0, 0, 0]
def w15mb_14 : List ℤ := [36757465493451028839, 337645464574631682, 78407468243203, 70522, 0, 0, 0, 0]
def w15mb_15 : List ℤ := [29403921318721863341, 9671755384245921, 42190889743807, 6022011, 0, 0, 0, 0]
def w15mb_16 : List ℤ := [15590767527844493636, 801279467147500501, 101010668361734, 361626, 0, 0, 0, 0]
def w15mb_17 : List ℤ := [36556428625332989990, 46176438124876018, 66302569715385, 4058125, 0, 0, 0, 0]
def w15mb_18 : List ℤ := [23610680219221622518, 501901564466534141, 105607035208141, 2249547, 0, 0, 0, 0]
def w15mb_19 : List ℤ := [36871235840705573886, 270372526874542233, 97873611335779, 13329364, 0, 0, 0, 0]
def w15mb_20 : List ℤ := [33544524666400285566, 1539866379072885480, 4009301800590, (-284), 0, 0, 0, 0]
def w15mb_21 : List ℤ := [1344727167356784235, (-30955639779661), 5694527899112, 14314342, 0, 0, 0, 0]
def w15mb_22 : List ℤ := [1893017047196678020, 1540712405747657287, 79841863004408, 6369916, 0, 0, 0, 0]
def w15mb_23 : List ℤ := [26000723926281990535, 661460164080811002, 96309705742615, 465620, 0, 0, 0, 0]
def w15mb_24 : List ℤ := [30748744231115727187, 46945684335209310, 114261368374269, 9324695, 0, 0, 0, 0]
def w15mb_25 : List ℤ := [35903911588955144461, 906432142683400121, 48362448152603, 595109, 0, 0, 0, 0]
def w15mb_26 : List ℤ := [14895619437224215859, 56224485484368470, 121244589125774, 3136302, 0, 0, 0, 0]
def w15mb_27 : List ℤ := [36796369886042002439, 284636553269882169, 109812871264863, 375043, 0, 0, 0, 0]
def w15mb_28 : List ℤ := [32730883943542606153, 32789055835325191, 108733053267230, 2717469, 0, 0, 0, 0]
def w15mb_29 : List ℤ := [31918327491416304492, 228306922889631929, 11585127835568, 21624689, 0, 0, 0, 0]
def w15mb_30 : List ℤ := [3353058860468837739, 1768271866012789211, 112415948199173, 4231566, 0, 0, 0, 0]
def w15mb_31 : List ℤ := [31843156241161242894, 336393521749808165, 104014491395438, 18555847, 0, 0, 0, 0]
def w15mb_32 : List ℤ := [28973510307456919440, 1421500633703836182, 18533969253838, 246086, 0, 0, 0, 0]
def w15mb_33 : List ℤ := [5066454133939315431, 18386465960134820, 121028282440103, 3051349, 0, 0, 0, 0]
def w15mb_34 : List ℤ := [32676154104959819581, 217020624410447280, 44363933395512, 14520914, 0, 0, 0, 0]
def w15mb_35 : List ℤ := [11802060203937499864, 1002825285691601091, 84421491279793, 25003099, 0, 0, 0, 0]
def w15mb_36 : List ℤ := [22076428347720045651, 1677182089708804766, 38136090157881, 41424, 0, 0, 0, 0]
def w15mb_37 : List ℤ := [9769594973598437113, 2713572010625982, 77867908756729, 15294272, 0, 0, 0, 0]
def w15mb_38 : List ℤ := [19715858092017852242, 960385910458654637, 119722060698597, 24379239, 0, 0, 0, 0]
def w15mb_39 : List ℤ := [29745558242326835306, 1486231907928137808, 19996185222701, 39404, 0, 0, 0, 0]
def w15mb_40 : List ℤ := [4878533364136901320, 2349628000502167, 79620129659671, 11878798, 0, 0, 0, 0]
def w15mb_41 : List ℤ := [19215188192987878130, 675658053663636363, 70293496709481, 14452547, 0, 0, 0, 0]
def w15mb_42 : List ℤ := [16700788237238129467, 796905167912741647, 114320701027321, 11795387, 0, 0, 0, 0]
def w15mb_43 : List ℤ := [26717540170961651535, 631884001049865244, 144802805372132, 26046957, 0, 0, 0, 0]
def w15mb_44 : List ℤ := [33250433378989499325, 1356767153876677521, 32444894736849, 5856053, 0, 0, 0, 0]
def w15mb_45 : List ℤ := [7319605386475841233, 296847433270376974, 137215668142700, 294049, 0, 0, 0, 0]
def w15mb_46 : List ℤ := [30536734620504250378, 14234032778786589, 26348147147939, 39570053, 0, 0, 0, 0]
def w15mb_47 : List ℤ := [5796820198732999955, 1874629961433626586, 126904814935675, 370534, 0, 0, 0, 0]
def w15mb_48 : List ℤ := [27378810367833066817, 17032085163572033, 128548970150873, 9296484, 0, 0, 0, 0]
def w15mb_49 : List ℤ := [27380887044998896866, 412426130916222134, 131846739739577, 21601654, 0, 0, 0, 0]
def w15mb_50 : List ℤ := [27659882587115974120, 934731698482466696, 114446501850902, 8023195, 0, 0, 0, 0]
def w15mb_51 : List ℤ := [23588495462475562157, 338509740462675051, 147357852901707, 0, 0, 0, 0, 0]
def w15mb_52 : List ℤ := [29933795308039031535, 1317385145661518985, 0, 0, 0, 0, 0, 0]
def w15mb_53 : List ℤ := [8524969871922506507, 0, 0, 0, 0, 0, 0, 0]
def w15mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w15mb_0) (.leaf w15mb_32)) (.node (.leaf w15mb_16) (.leaf w15mb_48))) (.node (.node (.leaf w15mb_8) (.leaf w15mb_40)) (.leaf w15mb_24))) (.node (.node (.node (.leaf w15mb_4) (.leaf w15mb_36)) (.node (.leaf w15mb_20) (.leaf w15mb_52))) (.node (.node (.leaf w15mb_12) (.leaf w15mb_44)) (.leaf w15mb_28)))) (.node (.node (.node (.node (.leaf w15mb_2) (.leaf w15mb_34)) (.node (.leaf w15mb_18) (.leaf w15mb_50))) (.node (.node (.leaf w15mb_10) (.leaf w15mb_42)) (.leaf w15mb_26))) (.node (.node (.node (.leaf w15mb_6) (.leaf w15mb_38)) (.leaf w15mb_22)) (.node (.node (.leaf w15mb_14) (.leaf w15mb_46)) (.leaf w15mb_30))))) (.node (.node (.node (.node (.node (.leaf w15mb_1) (.leaf w15mb_33)) (.node (.leaf w15mb_17) (.leaf w15mb_49))) (.node (.node (.leaf w15mb_9) (.leaf w15mb_41)) (.leaf w15mb_25))) (.node (.node (.node (.leaf w15mb_5) (.leaf w15mb_37)) (.node (.leaf w15mb_21) (.leaf w15mb_53))) (.node (.node (.leaf w15mb_13) (.leaf w15mb_45)) (.leaf w15mb_29)))) (.node (.node (.node (.node (.leaf w15mb_3) (.leaf w15mb_35)) (.node (.leaf w15mb_19) (.leaf w15mb_51))) (.node (.node (.leaf w15mb_11) (.leaf w15mb_43)) (.leaf w15mb_27))) (.node (.node (.node (.leaf w15mb_7) (.leaf w15mb_39)) (.leaf w15mb_23)) (.node (.node (.leaf w15mb_15) (.leaf w15mb_47)) (.leaf w15mb_31)))))
def w15rb_0 : List ℤ := [1138704380099297281, 42906335733350401, 2318473859073, 182365, 2, 2, 2, 2]
def w15rb_1 : List ℤ := [1138704382246780929, 43121687608164353, 2365223272449, 190716, 2, 2, 2, 2]
def w15rb_2 : List ℤ := [1138704380099297281, 43336756216463361, 2412613152769, 199394, 2, 2, 2, 2]
def w15rb_3 : List ℤ := [1138704380099297281, 43551541155594241, 2460647612417, 208409, 2, 2, 2, 2]
def w15rb_4 : List ℤ := [1138704382246780929, 43766041888686081, 2509330747393, 217771, 2, 2, 2, 2]
def w15rb_5 : List ℤ := [1138704382246780929, 43980258147303425, 2558666612737, 227493, 2, 2, 2, 2]
def w15rb_6 : List ℤ := [1138704380099297281, 44194189528793089, 2608659283969, 237584, 2, 2, 2, 2]
def w15rb_7 : List ℤ := [1138704382246780929, 44407835697610753, 2659312787457, 248057, 2, 2, 2, 2]
def w15rb_8 : List ℤ := [1138704380099297281, 44621196251103233, 2710631145473, 258924, 2, 2, 2, 2]
def w15rb_9 : List ℤ := [1138704380099297281, 44834270920835073, 2762618359809, 270196, 2, 2, 2, 2]
def w15rb_10 : List ℤ := [1138704380099297281, 45047059572588545, 2815278419969, 281887, 2, 2, 2, 2]
def w15rb_11 : List ℤ := [1138704380099297281, 45259561870819329, 2868615282689, 294008, 2, 2, 2, 2]
def w15rb_12 : List ℤ := [1138704382246780929, 45471777412874241, 2922632900609, 306573, 2, 2, 2, 2]
def w15rb_13 : List ℤ := [1138704380099297281, 45683706131644417, 2977335201793, 319595, 2, 2, 2, 2]
def w15rb_14 : List ℤ := [1138704382246780929, 45895347825803265, 3032726089729, 333088, 2, 2, 2, 2]
def w15rb_15 : List ℤ := [1138704382246780929, 46106702226915329, 3088809467905, 347066, 2, 2, 2, 2]
def w15rb_16 : List ℤ := [1138704382246780929, 46317769402089473, 3145589194753, 361542, 2, 2, 2, 2]
def w15rb_17 : List ℤ := [1138704382246780929, 46528548747345921, 3203069140993, 376532, 2, 2, 2, 2]
def w15rb_18 : List ℤ := [1138704382246780929, 46739040598228993, 3261253128193, 392050, 2, 2, 2, 2]
def w15rb_19 : List ℤ := [1138704382246780929, 46949244484976641, 3320144977921, 408111, 2, 2, 2, 2]
def w15rb_20 : List ℤ := [1138704380099297281, 47159160608915457, 3379748478977, 424732, 2, 2, 2, 2]
def w15rb_21 : List ℤ := [1138704380099297281, 47368788634501121, 3440067424257, 441927, 2, 2, 2, 2]
def w15rb_22 : List ℤ := [1138704380099297281, 47578128628842497, 3501105565697, 459714, 2, 2, 2, 2]
def w15rb_23 : List ℤ := [1138704382246780929, 47787180524830721, 3562866634753, 478108, 2, 2, 2, 2]
def w15rb_24 : List ℤ := [1138704382246780929, 47995944255356929, 3625354362881, 497126, 2, 2, 2, 2]
def w15rb_25 : List ℤ := [1138704380099297281, 48204419753312257, 3688572448769, 516787, 2, 2, 2, 2]
def w15rb_26 : List ℤ := [1138704382246780929, 48412607018696705, 3752524570625, 537107, 2, 2, 2, 2]
def w15rb_27 : List ℤ := [1138704382246780929, 48620506185728001, 3817214398465, 558105, 2, 2, 2, 2]
def w15rb_28 : List ℤ := [1138704380099297281, 48828117120188417, 3882645561345, 579798, 2, 2, 2, 2]
def w15rb_29 : List ℤ := [1138704380099297281, 49035439889186817, 3948821692417, 602206, 2, 2, 2, 2]
def w15rb_30 : List ℤ := [1138704380099297281, 49242474626940929, 4015746404353, 625348, 2, 2, 2, 2]
def w15rb_31 : List ℤ := [1138704380099297281, 49449221199233025, 4083423264769, 649243, 2, 2, 2, 2]
def w15rb_32 : List ℤ := [1138704382246780929, 49655679807389697, 4151855841281, 673911, 2, 2, 2, 2]
def w15rb_33 : List ℤ := [1138704380099297281, 49861850585628673, 4221047689217, 699372, 2, 2, 2, 2]
def w15rb_34 : List ℤ := [1138704380099297281, 50067733466841089, 4291002327041, 725648, 2, 2, 2, 2]
def w15rb_35 : List ℤ := [1138704380099297281, 50273328719462401, 4361723265025, 752759, 2, 2, 2, 2]
def w15rb_36 : List ℤ := [1138704382246780929, 50478636276383745, 4433213997057, 780727, 2, 2, 2, 2]
def w15rb_37 : List ℤ := [1138704382246780929, 50683656338931713, 4505477963777, 809573, 2, 2, 2, 2]
def w15rb_38 : List ℤ := [1138704382246780929, 50888389108432897, 4578518622209, 839321, 2, 2, 2, 2]
def w15rb_39 : List ℤ := [1138704382246780929, 51092834584887297, 4652339412993, 869992, 2, 2, 2, 2]
def w15rb_40 : List ℤ := [1138704380099297281, 51296993103839233, 4726943735809, 901611, 2, 2, 2, 2]
def w15rb_41 : List ℤ := [1138704382246780929, 51500864732397569, 4802334965761, 934200, 3, 2, 2, 2]
def w15rb_42 : List ℤ := [1138704380099297281, 51704449671888897, 4878516486145, 967784, 3, 2, 2, 2]
def w15rb_43 : List ℤ := [1138704380099297281, 51907747989422081, 4955491639297, 1002388, 3, 2, 2, 2]
def w15rb_44 : List ℤ := [1138704382246780929, 52110760020541441, 5033263751169, 1038035, 3, 2, 2, 2]
def w15rb_45 : List ℤ := [1138704380099297281, 52313485899464705, 5111836147713, 1074753, 3, 2, 2, 2]
def w15rb_46 : List ℤ := [1138704382246780929, 52515925961736193, 5191212081153, 1112566, 3, 2, 2, 2]
def w15rb_47 : List ℤ := [1138704380099297281, 52718080341573633, 5271394861057, 1151502, 3, 2, 2, 0]
def w15rb_48 : List ℤ := [1138704382246780929, 52919949106085889, 5352387715073, 1191586, 3, 2, 0, 0]
def w15rb_49 : List ℤ := [1138704382246780929, 53121532725035009, 5434193862657, 1232846, 3, 0, 0, 0]
def w15rb_50 : List ℤ := [1138704382246780929, 53322831399747585, 5516816539649, 1275311, 0, 0, 0, 0]
def w15rb_51 : List ℤ := [1138704382246780929, 53523845264441345, 5600258908161, 0, 0, 0, 0, 0]
def w15rb_52 : List ℤ := [1138704380099297281, 53724574721769473, 0, 0, 0, 0, 0, 0]
def w15rb_53 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w15rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w15rb_0) (.leaf w15rb_32)) (.node (.leaf w15rb_16) (.leaf w15rb_48))) (.node (.node (.leaf w15rb_8) (.leaf w15rb_40)) (.leaf w15rb_24))) (.node (.node (.node (.leaf w15rb_4) (.leaf w15rb_36)) (.node (.leaf w15rb_20) (.leaf w15rb_52))) (.node (.node (.leaf w15rb_12) (.leaf w15rb_44)) (.leaf w15rb_28)))) (.node (.node (.node (.node (.leaf w15rb_2) (.leaf w15rb_34)) (.node (.leaf w15rb_18) (.leaf w15rb_50))) (.node (.node (.leaf w15rb_10) (.leaf w15rb_42)) (.leaf w15rb_26))) (.node (.node (.node (.leaf w15rb_6) (.leaf w15rb_38)) (.leaf w15rb_22)) (.node (.node (.leaf w15rb_14) (.leaf w15rb_46)) (.leaf w15rb_30))))) (.node (.node (.node (.node (.node (.leaf w15rb_1) (.leaf w15rb_33)) (.node (.leaf w15rb_17) (.leaf w15rb_49))) (.node (.node (.leaf w15rb_9) (.leaf w15rb_41)) (.leaf w15rb_25))) (.node (.node (.node (.leaf w15rb_5) (.leaf w15rb_37)) (.node (.leaf w15rb_21) (.leaf w15rb_53))) (.node (.node (.leaf w15rb_13) (.leaf w15rb_45)) (.leaf w15rb_29)))) (.node (.node (.node (.node (.leaf w15rb_3) (.leaf w15rb_35)) (.node (.leaf w15rb_19) (.leaf w15rb_51))) (.node (.node (.leaf w15rb_11) (.leaf w15rb_43)) (.leaf w15rb_27))) (.node (.node (.node (.leaf w15rb_7) (.leaf w15rb_39)) (.leaf w15rb_23)) (.node (.node (.leaf w15rb_15) (.leaf w15rb_47)) (.leaf w15rb_31)))))
def w15cc_0 : List ℤ := [184184686786356]
def w15cc_1 : List ℤ := [129270406752961, 4332763217271]
def w15cc_2 : List ℤ := [66834907925712, 9491015854671, 203918973]
def w15cc_3 : List ℤ := [64558756852217, 1198135486, 100506181, 28]
def w15cc_4 : List ℤ := [190332879064620, 20035684941180, 184529868, 0, 0]
def w15cc_5 : List ℤ := [194190845869064, 1014614440297, 1281459703, 89, 0, 0]
def w15cc_6 : List ℤ := [190967502604079, 375399895112, 456117758, 14, 0, 0, 0]
def w15cc_7 : List ℤ := [168488312172130, 637639051164, 441150682, 2, 0, 0, 0, 0]
def w15cc_8 : List ℤ := [30458032821271, 10847082938554, 360107440, 3, 0, 0, 0, 0]
def w15cc_9 : List ℤ := [181242822819475, 6582531548362, 37905602, 51, 0, 0, 0, 0]
def w15cc_10 : List ℤ := [121589896850779, 83255392058, 2704478427, 7, 0, 0, 0, 0]
def w15cc_11 : List ℤ := [72955447845541, 6150607525301, 219822613, 3, 0, 0, 0, 0]
def w15cc_12 : List ℤ := [195454205725701, 18217781028794, 142645834, 25, 0, 0, 0, 0]
def w15cc_13 : List ℤ := [47587569605120, 7737276037105, 1388765452, 68, 0, 0, 0, 0]
def w15cc_14 : List ℤ := [194387886346324, 1072812558413, 52788337, 134, 0, 0, 0, 0]
def w15cc_15 : List ℤ := [172881637697533, 1865042815892, 2168198862, 2, 0, 0, 0, 0]
def w15cc_16 : List ℤ := [122716424310737, 60065144315, 433099919, 53, 0, 0, 0, 0]
def w15cc_17 : List ℤ := [193704476249700, 7011019638827, 262041264, 0, 0, 0, 0, 0]
def w15cc_18 : List ℤ := [153849501287924, 255933044863, 883821215, 37, 0, 0, 0, 0]
def w15cc_19 : List ℤ := [194667466009009, 3502855730599, 367528121, 3, 0, 0, 0, 0]
def w15cc_20 : List ℤ := [185154948612755, 1491300597576, 737049452, 22, 0, 0, 0, 0]
def w15cc_21 : List ℤ := [1913690054829, 17859831907202, 1079697518, 31, 0, 0, 0, 0]
def w15cc_22 : List ℤ := [17259911329298, (-34954448885), 23250553, 74, 0, 0, 0, 0]
def w15cc_23 : List ℤ := [130563904246131, 95847976308282, 6390222657, 0, 0, 0, 0, 0]
def w15cc_24 : List ℤ := [176923483915957, 5436122431225, 4966975006, 16063, 0, 0, 0, 0]
def w15cc_25 : List ℤ := [192005885623582, 284887217851, 792039130, 396, 0, 0, 0, 0]
def w15cc_26 : List ℤ := [119510322822015, 5068979534152, 693447853, 4, 0, 0, 0, 0]
def w15cc_27 : List ℤ := [194482548002750, 505138043690, 270454122, 57, 0, 0, 0, 0]
def w15cc_28 : List ℤ := [182908497643000, 1571480961994, 1089323359, 3, 0, 0, 0, 0]
def w15cc_29 : List ℤ := [180513239115377, 192478907857, 606278938, 28, 0, 0, 0, 0]
def w15cc_30 : List ℤ := [43715599023222, 1358030968568, 638304007, 2, 0, 0, 0, 0]
def w15cc_31 : List ℤ := [174977430327182, 43432262340679, 68911490, 16, 0, 0, 0, 0]
def w15cc_32 : List ℤ := [171515309767922, 2063579683292, 2761158666, 129, 0, 0, 0, 0]
def w15cc_33 : List ℤ := [60597998752807, 8899050284040, 638280634, 104, 0, 0, 0, 0]
def w15cc_34 : List ℤ := [182746960136919, 325774536421, 116028696, 114, 0, 0, 0, 0]
def w15cc_35 : List ℤ := [104790753475148, 1275115177282, 2144511888, 2, 0, 0, 0, 0]
def w15cc_36 : List ℤ := [148015944800451, 10275478354028, 260663218, 54, 0, 0, 0, 0]
def w15cc_37 : List ℤ := [93013314189250, 12166605902089, 865027523, 85, 0, 0, 0, 0]
def w15cc_38 : List ℤ := [139566401816902, 31289175304, 276647982, 256, 0, 0, 0, 0]
def w15cc_39 : List ℤ := [173761498772256, 7388644241661, 898903895, 0, 0, 0, 0, 0]
def w15cc_40 : List ℤ := [58839624779086, 9183982444410, 921071133, 177, 0, 0, 0, 0]
def w15cc_41 : List ℤ := [137622210293708, 42858176798, 123564421, 188, 0, 0, 0, 0]
def w15cc_42 : List ℤ := [127325689916349, 5271549171618, 1452957315, 0, 0, 0, 0, 0]
def w15cc_43 : List ℤ := [164162804805510, 6720305368076, 548436675, 217, 0, 0, 0, 0]
def w15cc_44 : List ℤ := [184368414005334, 4132932559240, 964070311, 113, 0, 0, 0, 0]
def w15cc_45 : List ℤ := [78121103771679, 7901644823760, 947113616, 99, 0, 0, 0, 0]
def w15cc_46 : List ℤ := [176288013557702, 4080024423633, 188955575, 170, 0, 0, 0, 0]
def w15cc_47 : List ℤ := [67300723444050, 86653546088, 1885971836, 34, 0, 0, 0, 0]
def w15cc_48 : List ℤ := [163731254395416, 29908572704747, 160482310, 4, 0, 0, 0, 0]
def w15cc_49 : List ℤ := [166445878372305, 111325761909, 2024688599, 241, 0, 0, 0, 0]
def w15cc_50 : List ℤ := [167320951062264, 2660559075155, 843018067, 6, 0, 0, 0, 0]
def w15cc_51 : List ℤ := [153607772013272, 5998401572473, 850542892, 61, 0, 0, 0, 0]
def w15cc_52 : List ℤ := [174466380431821, 2366206188525, 734432804, 139, 0, 0, 0, 0]
def w15cc_53 : List ℤ := [86303538257323, 8107745964535, 1030053931, 51, 0, 0, 0, 0]
def w15ccT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w15cc_0) (.leaf w15cc_32)) (.node (.leaf w15cc_16) (.leaf w15cc_48))) (.node (.node (.leaf w15cc_8) (.leaf w15cc_40)) (.leaf w15cc_24))) (.node (.node (.node (.leaf w15cc_4) (.leaf w15cc_36)) (.node (.leaf w15cc_20) (.leaf w15cc_52))) (.node (.node (.leaf w15cc_12) (.leaf w15cc_44)) (.leaf w15cc_28)))) (.node (.node (.node (.node (.leaf w15cc_2) (.leaf w15cc_34)) (.node (.leaf w15cc_18) (.leaf w15cc_50))) (.node (.node (.leaf w15cc_10) (.leaf w15cc_42)) (.leaf w15cc_26))) (.node (.node (.node (.leaf w15cc_6) (.leaf w15cc_38)) (.leaf w15cc_22)) (.node (.node (.leaf w15cc_14) (.leaf w15cc_46)) (.leaf w15cc_30))))) (.node (.node (.node (.node (.node (.leaf w15cc_1) (.leaf w15cc_33)) (.node (.leaf w15cc_17) (.leaf w15cc_49))) (.node (.node (.leaf w15cc_9) (.leaf w15cc_41)) (.leaf w15cc_25))) (.node (.node (.node (.leaf w15cc_5) (.leaf w15cc_37)) (.node (.leaf w15cc_21) (.leaf w15cc_53))) (.node (.node (.leaf w15cc_13) (.leaf w15cc_45)) (.leaf w15cc_29)))) (.node (.node (.node (.node (.leaf w15cc_3) (.leaf w15cc_35)) (.node (.leaf w15cc_19) (.leaf w15cc_51))) (.node (.node (.leaf w15cc_11) (.leaf w15cc_43)) (.leaf w15cc_27))) (.node (.node (.node (.leaf w15cc_7) (.leaf w15cc_39)) (.leaf w15cc_23)) (.node (.node (.leaf w15cc_15) (.leaf w15cc_47)) (.leaf w15cc_31)))))
def w15far_0 : List ℤ := [92]
def w15far_1 : List ℤ := [90]
def w15far_2 : List ℤ := [88]
def w15far_3 : List ℤ := [86]
def w15far_4 : List ℤ := [84]
def w15far_5 : List ℤ := [82]
def w15far_6 : List ℤ := [80]
def w15far_7 : List ℤ := [78]
def w15far_8 : List ℤ := [78]
def w15far_9 : List ℤ := [78]
def w15far_10 : List ℤ := [78]
def w15far_11 : List ℤ := [78]
def w15far_12 : List ℤ := [78]
def w15far_13 : List ℤ := [78]
def w15far_14 : List ℤ := [78]
def w15far_15 : List ℤ := [78]
def w15far_16 : List ℤ := [78]
def w15far_17 : List ℤ := [78]
def w15far_18 : List ℤ := [78]
def w15far_19 : List ℤ := [78]
def w15far_20 : List ℤ := [78]
def w15far_21 : List ℤ := [78]
def w15far_22 : List ℤ := [78]
def w15far_23 : List ℤ := [78]
def w15far_24 : List ℤ := [78]
def w15far_25 : List ℤ := [78]
def w15far_26 : List ℤ := [78]
def w15far_27 : List ℤ := [78]
def w15far_28 : List ℤ := [78]
def w15far_29 : List ℤ := [78]
def w15far_30 : List ℤ := [78]
def w15far_31 : List ℤ := [78]
def w15far_32 : List ℤ := [78]
def w15far_33 : List ℤ := [78]
def w15far_34 : List ℤ := [78]
def w15far_35 : List ℤ := [78]
def w15far_36 : List ℤ := [78]
def w15far_37 : List ℤ := [78]
def w15far_38 : List ℤ := [78]
def w15far_39 : List ℤ := [78]
def w15far_40 : List ℤ := [78]
def w15far_41 : List ℤ := [78]
def w15far_42 : List ℤ := [78]
def w15far_43 : List ℤ := [78]
def w15far_44 : List ℤ := [78]
def w15far_45 : List ℤ := [78]
def w15far_46 : List ℤ := [78]
def w15far_47 : List ℤ := [80]
def w15far_48 : List ℤ := [82]
def w15far_49 : List ℤ := [84]
def w15far_50 : List ℤ := [86]
def w15far_51 : List ℤ := [88]
def w15far_52 : List ℤ := [90]
def w15far_53 : List ℤ := [92]
def w15farT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w15far_0) (.leaf w15far_32)) (.node (.leaf w15far_16) (.leaf w15far_48))) (.node (.node (.leaf w15far_8) (.leaf w15far_40)) (.leaf w15far_24))) (.node (.node (.node (.leaf w15far_4) (.leaf w15far_36)) (.node (.leaf w15far_20) (.leaf w15far_52))) (.node (.node (.leaf w15far_12) (.leaf w15far_44)) (.leaf w15far_28)))) (.node (.node (.node (.node (.leaf w15far_2) (.leaf w15far_34)) (.node (.leaf w15far_18) (.leaf w15far_50))) (.node (.node (.leaf w15far_10) (.leaf w15far_42)) (.leaf w15far_26))) (.node (.node (.node (.leaf w15far_6) (.leaf w15far_38)) (.leaf w15far_22)) (.node (.node (.leaf w15far_14) (.leaf w15far_46)) (.leaf w15far_30))))) (.node (.node (.node (.node (.node (.leaf w15far_1) (.leaf w15far_33)) (.node (.leaf w15far_17) (.leaf w15far_49))) (.node (.node (.leaf w15far_9) (.leaf w15far_41)) (.leaf w15far_25))) (.node (.node (.node (.leaf w15far_5) (.leaf w15far_37)) (.node (.leaf w15far_21) (.leaf w15far_53))) (.node (.node (.leaf w15far_13) (.leaf w15far_45)) (.leaf w15far_29)))) (.node (.node (.node (.node (.leaf w15far_3) (.leaf w15far_35)) (.node (.leaf w15far_19) (.leaf w15far_51))) (.node (.node (.leaf w15far_11) (.leaf w15far_43)) (.leaf w15far_27))) (.node (.node (.node (.leaf w15far_7) (.leaf w15far_39)) (.leaf w15far_23)) (.node (.node (.leaf w15far_15) (.leaf w15far_47)) (.leaf w15far_31)))))
def w15Sigma : ℤ := 83205007923811243895029
def w15Mu : ℤ := 5481164310139813953450
def w15C (k i : ℕ) : ℤ := w15ccT.get2 i (i - k)
def w15Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 256, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]
def w15wt (i : ℕ) : ℕ := w15Wt.getD i 1
theorem w15_check : gramBandCheck 54 (64 + 2 * 8) 48 8 8 (scaleBand w15wt w15mbT.get2)
    (scaleBand w15wt w15rbT.get2) (scaleFar w15wt 256 (fun i => w15farT.get2 i 0)) w15Sigma w15C w15Mu = true := by decide +kernel
theorem w15_wt : ∀ i < 54, 0 < w15wt i ∧ w15wt i ≤ 256 := by decide +kernel
theorem w15_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 54, ∀ j < 54, near 8 i j → |W i j - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 54, ∑ j ∈ (range 54).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w15farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w15Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 54, x i ^ 2 ≤ qform 54 W x :=
  gramBand_scaled w15wt 256 (fun i hi => (w15_wt i hi).1) (fun i hi => (w15_wt i hi).2) (by decide)
    (by decide) (by decide) w15_check W hWs hnear hfar x

def w16mb_0 : List ℤ := [36876741600329772203, 966860438253261824, 84279528669643, 1848352, 0, 0, 0, 0]
def w16mb_1 : List ℤ := [15885117959146076814, 65433170488829980, 197000233921370, 21437372, 0, 0, 0, 0]
def w16mb_2 : List ℤ := [36670890835986605404, 733756472687683189, 120794404969193, 585112, 0, 0, 0, 0]
def w16mb_3 : List ℤ := [22125441117807448145, 19499190052602959, 167406264436177, 10954358, 0, 0, 0, 0]
def w16mb_4 : List ℤ := [30297069229923653707, 351397758078548441, 172617532829740, 11218825, 0, 0, 0, 0]
def w16mb_5 : List ℤ := [30794078536046248661, 349874683420340649, 192517412724754, 7439506, 0, 0, 0, 0]
def w16mb_6 : List ℤ := [33848298714666829906, 225136590265330109, 50234975885677, 93941660, 0, 0, 0, 0]
def w16mb_7 : List ℤ := [8724583921223072818, 2779721803382092347, 58607430699793, 63146662, 0, 0, 0, 0]
def w16mb_8 : List ℤ := [9995072436613659341, 1816810728151501976, 11942585629371, 56980, 0, 0, 0, 0]
def w16mb_9 : List ℤ := [2004472081201922139, 1611059516755206, 94916912885703, 35114718, 0, 0, 0, 0]
def w16mb_10 : List ℤ := [15793300054846608050, 952166792100606058, 140675688833998, 23685911, 0, 0, 0, 0]
def w16mb_11 : List ℤ := [23072171247405880284, 624160119995260301, 158310761643982, 39673428, 0, 0, 0, 0]
def w16mb_12 : List ℤ := [25603338190246047307, 1020988076518398594, 163672052789151, 7318475, 0, 0, 0, 0]
def w16mb_13 : List ℤ := [26045969805355349001, 184227197192955559, 226031858912058, 6100609, 0, 0, 0, 0]
def w16mb_14 : List ℤ := [35507492325821024570, 148966588841004616, 238031555023235, 38428391, 0, 0, 0, 0]
def w16mb_15 : List ℤ := [36897882573982255454, 913377779648138025, 121728332298189, 5112514, 0, 0, 0, 0]
def w16mb_16 : List ℤ := [18585559063467266064, 118689835345429632, 243694091488661, 3466847, 0, 0, 0, 0]
def w16mb_17 : List ℤ := [36763084275105779129, 77324666634793935, 27819206383985, 81206424, 0, 0, 0, 0]
def w16mb_18 : List ℤ := [4153043337657421621, 1773867499897962834, 148110989132315, 91400284, 0, 0, 0, 0]
def w16mb_19 : List ℤ := [21782455221986398391, 1946070340613221700, 83589693569382, 8748969, 0, 0, 0, 0]
def w16mb_20 : List ℤ := [12090213941644741075, 182417676008528544, 252048417754108, 84910112, 0, 0, 0, 0]
def w16mb_21 : List ℤ := [36037717543522080944, 1716098826670408194, 41158730264079, 102598, 0, 0, 0, 0]
def w16mb_22 : List ℤ := [5794381493304661844, 2035584971336556, 116823414428168, 51427849, 0, 0, 0, 0]
def w16mb_23 : List ℤ := [16302160541985648732, 982001607370953073, 39194290159433, 170318630, 0, 0, 0, 0]
def w16mb_24 : List ℤ := [5403336650684276963, 3179118361206976531, 71523399587255, 228493, 0, 0, 0, 0]
def w16mb_25 : List ℤ := [9684323210295861759, 4185040720994201, 150301143772152, 53507907, 0, 0, 0, 0]
def w16mb_26 : List ℤ := [20165291312015772223, 946130222179950562, 275690630300808, 37040714, 0, 0, 0, 0]
def w16mb_27 : List ℤ := [36453048744746164611, 641518013029387640, 196806403528238, 95065568, 0, 0, 0, 0]
def w16mb_28 : List ℤ := [25668674359341426864, 1602648521764160634, 57167823389700, 49891, 0, 0, 0, 0]
def w16mb_29 : List ℤ := [7352059477291351493, 822580788988571, 80373629398641, 87798047, 0, 0, 0, 0]
def w16mb_30 : List ℤ := [10251352727343384806, 1401519264044993347, 195016366075142, 40532055, 0, 0, 0, 0]
def w16mb_31 : List ℤ := [24537394476107334988, 629749788825342663, 142022249842106, 119806734, 0, 0, 0, 0]
def w16mb_32 : List ℤ := [17653432443904461125, 1822156219529200074, 159609558090784, 102326004, 0, 0, 0, 0]
def w16mb_33 : List ℤ := [19533665627664170362, 1520708890158670236, 72812792553626, 1288632, 0, 0, 0, 0]
def w16mb_34 : List ℤ := [8793769378003266968, 18785126336795929, 251269490080480, 55103881, 0, 0, 0, 0]
def w16mb_35 : List ℤ := [30061554951485568704, 777610779133999619, 264308339714172, 2250349, 0, 0, 0, 0]
def w16mb_36 : List ℤ := [31183779353536629575, 30887740169790929, 213108622902199, 48393967, 0, 0, 0, 0]
def w16mb_37 : List ℤ := [24881750164354508165, 647967173069615385, 275658952344956, 30426688, 0, 0, 0, 0]
def w16mb_38 : List ℤ := [31778611297457512380, 397571821710163938, 306356701818396, 20782020, 0, 0, 0, 0]
def w16mb_39 : List ℤ := [34879554621169227517, 264919175061599420, 297107718364039, 151294533, 0, 0, 0, 0]
def w16mb_40 : List ℤ := [33424189222709747486, 1890716273193020833, 78488673646123, 126488535, 0, 0, 0, 0]
def w16mb_41 : List ℤ := [8701155894233178740, 1544794537071785180, 82950481340264, 49691, 0, 0, 0, 0]
def w16mb_42 : List ℤ := [9084560309093065765, 586729906182814, 24979766476586, 174244411, 0, 0, 0, 0]
def w16mb_43 : List ℤ := [2716471850561210582, 2024033000454783334, 185701694128533, 126153537, 0, 0, 0, 0]
def w16mb_44 : List ℤ := [19920304378364076693, 1430368669658191449, 275532847744782, 38541340, 0, 0, 0, 0]
def w16mb_45 : List ℤ := [29149749629630308031, 428708798896454416, 292368836191256, 3627452, 0, 0, 0, 0]
def w16mb_46 : List ℤ := [30570004150181104055, 39222959040982561, 287518019625616, 217327186, 0, 0, 0, 0]
def w16mb_47 : List ℤ := [29759355672856457091, 2297246833193780946, 58335009894077, 1624747, 0, 0, 0, 0]
def w16mb_48 : List ℤ := [5948291231388848018, 16898373264186964, 285045385012423, 78433057, 0, 0, 0, 0]
def w16mb_49 : List ℤ := [28819519907647410840, 790542524483814196, 336779213285114, 3877425, 0, 0, 0, 0]
def w16mb_50 : List ℤ := [33609886047143521262, 37955436161796659, 57958161000409, 197164822, 0, 0, 0, 0]
def w16mb_51 : List ℤ := [5733801111492862632, 1896820601561067425, 333597814209857, 84697615, 0, 0, 0, 0]
def w16mb_52 : List ℤ := [32567119135841275778, 797251088999913030, 324088453589208, 209144945, 0, 0, 0, 0]
def w16mb_53 : List ℤ := [31239519518608602913, 1925498567346356624, 57480170136608, 45779516, 0, 0, 0, 0]
def w16mb_54 : List ℤ := [5468464682940801702, 413334626054747249, 329069035837696, 2892459, 0, 0, 0, 0]
def w16mb_55 : List ℤ := [31002216055137657416, 25249357345067063, 94561404543040, 199300280, 0, 0, 0, 0]
def w16mb_56 : List ℤ := [8832185763914641736, 1709915146895446227, 385081350276370, 32090797, 0, 0, 0, 0]
def w16mb_57 : List ℤ := [35503925578781452619, 268559566970825900, 343579117028254, 141588905, 0, 0, 0, 0]
def w16mb_58 : List ℤ := [31334247960143445661, 1163772150341608172, 261054721678663, 3805326, 0, 0, 0, 0]
def w16mb_59 : List ℤ := [23500954786836040693, 30659140279482823, 339359552171340, 104161896, 0, 0, 0, 0]
def w16mb_60 : List ℤ := [30267312218841509060, 817953368975695555, 383515457348015, 276627220, 0, 0, 0, 0]
def w16mb_61 : List ℤ := [33787845442931064875, 2126260117141969715, 40676184189686, 22029, 0, 0, 0, 0]
def w16mb_62 : List ℤ := [3536915049642020817, 166478880123733, 54703129110772, 276438634, 0, 0, 0, 0]
def w16mb_63 : List ℤ := [4727336071289276571, 2030854372230845054, 274589311025935, 131479952, 0, 0, 0, 0]
def w16mb_64 : List ℤ := [23438904664724464368, 943798242200490345, 437666502553580, 28409022, 0, 0, 0, 0]
def w16mb_65 : List ℤ := [36917799037014175693, 199631175264803212, 444082241225009, 342861678, 0, 0, 0, 0]
def w16mb_66 : List ℤ := [37067609138665442250, 2361108517588367242, 40996527005686, 40992893, 0, 0, 0, 0]
def w16mb_67 : List ℤ := [3375432419862211171, 277552817007121200, 425426617635190, 9263428, 0, 0, 0, 0]
def w16mb_68 : List ℤ := [34723999988296907177, 60832651190511422, 280380813312680, 133870906, 0, 0, 0, 0]
def w16mb_69 : List ℤ := [22674759167766100763, 861873562704971822, 389832783888324, 128179058, 0, 0, 0, 0]
def w16mb_70 : List ℤ := [31176405888990779406, 809862635305902317, 414685618892274, 5993273, 0, 0, 0, 0]
def w16mb_71 : List ℤ := [32773310087310156758, 36843950176980721, 39544944350619, 576886670, 0, 0, 0, 0]
def w16mb_72 : List ℤ := [3101901698680286461, 3496682413925721998, 213856278969564, 177137406, 0, 0, 0, 0]
def w16mb_73 : List ℤ := [16529730957881208239, 1053392636629173996, 249874828575828, 213835587, 0, 0, 0, 0]
def w16mb_74 : List ℤ := [19118304328608983976, 1244773275659686472, 211646255936174, 2662819, 0, 0, 0, 0]
def w16mb_75 : List ℤ := [16021677511505579846, 15209396058720414, 342037388021225, 0, 0, 0, 0, 0]
def w16mb_76 : List ℤ := [25683955404859072390, 705812159742769982, 0, 0, 0, 0, 0, 0]
def w16mb_77 : List ℤ := [1164668309354861782, 0, 0, 0, 0, 0, 0, 0]
def w16mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16mb_0) (.leaf w16mb_64)) (.leaf w16mb_32)) (.node (.leaf w16mb_16) (.leaf w16mb_48))) (.node (.node (.node (.leaf w16mb_8) (.leaf w16mb_72)) (.leaf w16mb_40)) (.node (.leaf w16mb_24) (.leaf w16mb_56)))) (.node (.node (.node (.node (.leaf w16mb_4) (.leaf w16mb_68)) (.leaf w16mb_36)) (.node (.leaf w16mb_20) (.leaf w16mb_52))) (.node (.node (.node (.leaf w16mb_12) (.leaf w16mb_76)) (.leaf w16mb_44)) (.node (.leaf w16mb_28) (.leaf w16mb_60))))) (.node (.node (.node (.node (.node (.leaf w16mb_2) (.leaf w16mb_66)) (.leaf w16mb_34)) (.node (.leaf w16mb_18) (.leaf w16mb_50))) (.node (.node (.node (.leaf w16mb_10) (.leaf w16mb_74)) (.leaf w16mb_42)) (.node (.leaf w16mb_26) (.leaf w16mb_58)))) (.node (.node (.node (.node (.leaf w16mb_6) (.leaf w16mb_70)) (.leaf w16mb_38)) (.node (.leaf w16mb_22) (.leaf w16mb_54))) (.node (.node (.leaf w16mb_14) (.leaf w16mb_46)) (.node (.leaf w16mb_30) (.leaf w16mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16mb_1) (.leaf w16mb_65)) (.leaf w16mb_33)) (.node (.leaf w16mb_17) (.leaf w16mb_49))) (.node (.node (.node (.leaf w16mb_9) (.leaf w16mb_73)) (.leaf w16mb_41)) (.node (.leaf w16mb_25) (.leaf w16mb_57)))) (.node (.node (.node (.node (.leaf w16mb_5) (.leaf w16mb_69)) (.leaf w16mb_37)) (.node (.leaf w16mb_21) (.leaf w16mb_53))) (.node (.node (.node (.leaf w16mb_13) (.leaf w16mb_77)) (.leaf w16mb_45)) (.node (.leaf w16mb_29) (.leaf w16mb_61))))) (.node (.node (.node (.node (.node (.leaf w16mb_3) (.leaf w16mb_67)) (.leaf w16mb_35)) (.node (.leaf w16mb_19) (.leaf w16mb_51))) (.node (.node (.node (.leaf w16mb_11) (.leaf w16mb_75)) (.leaf w16mb_43)) (.node (.leaf w16mb_27) (.leaf w16mb_59)))) (.node (.node (.node (.node (.leaf w16mb_7) (.leaf w16mb_71)) (.leaf w16mb_39)) (.node (.leaf w16mb_23) (.leaf w16mb_55))) (.node (.node (.leaf w16mb_15) (.leaf w16mb_47)) (.node (.leaf w16mb_31) (.leaf w16mb_63))))))
def w16rb_0 : List ℤ := [1138704380099297281, 54524653175046145, 6029876617217, 1557002, 4, 2, 2, 2]
def w16rb_1 : List ℤ := [1138704380099297281, 54723964420751361, 6118303088641, 1608716, 4, 2, 2, 2]
def w16rb_2 : List ℤ := [1138704382246780929, 54922992936812545, 6207571058689, 1661873, 4, 2, 2, 2]
def w16rb_3 : List ℤ := [1138704382246780929, 55121738924556289, 6297683533825, 1716507, 5, 2, 2, 2]
def w16rb_4 : List ℤ := [1138704382246780929, 55320202853744641, 6388643528705, 1772652, 5, 2, 2, 2]
def w16rb_5 : List ℤ := [1138704382246780929, 55518384925704193, 6480454049793, 1830339, 5, 2, 2, 2]
def w16rb_6 : List ℤ := [1138704380099297281, 55716285543088129, 6573118054401, 1889604, 5, 2, 2, 2]
def w16rb_7 : List ℤ := [1138704380099297281, 55913904974331905, 6666638508033, 1950480, 5, 2, 2, 2]
def w16rb_8 : List ℤ := [1138704382246780929, 56111243554979841, 6761018335233, 2013003, 6, 2, 2, 2]
def w16rb_9 : List ℤ := [1138704380099297281, 56308301821902849, 6856260468737, 2077209, 6, 2, 2, 2]
def w16rb_10 : List ℤ := [1138704382246780929, 56505079909318657, 6952367775745, 2143134, 6, 2, 2, 2]
def w16rb_11 : List ℤ := [1138704382246780929, 56701578219880449, 7049343156225, 2210814, 6, 2, 2, 2]
def w16rb_12 : List ℤ := [1138704382246780929, 56897797089132545, 7147189452801, 2280287, 7, 2, 2, 2]
def w16rb_13 : List ℤ := [1138704380099297281, 57093736919728129, 7245909499905, 2351591, 7, 2, 2, 2]
def w16rb_14 : List ℤ := [1138704380099297281, 57289398114320385, 7345506148353, 2424764, 7, 2, 2, 2]
def w16rb_15 : List ℤ := [1138704382246780929, 57484781142671361, 7445982158849, 2499846, 7, 2, 2, 2]
def w16rb_16 : List ℤ := [1138704382246780929, 57679886004781057, 7547340308481, 2576876, 8, 2, 2, 2]
def w16rb_17 : List ℤ := [1138704380099297281, 57874713505955841, 7649583390721, 2655895, 8, 2, 2, 2]
def w16rb_18 : List ℤ := [1138704380099297281, 58069263914631169, 7752714133505, 2736943, 8, 2, 2, 2]
def w16rb_19 : List ℤ := [1138704382246780929, 58263537566351361, 7856735232001, 2820062, 9, 2, 2, 2]
def w16rb_20 : List ℤ := [1138704380099297281, 58457534796660737, 7961649430529, 2905295, 9, 2, 2, 2]
def w16rb_21 : List ℤ := [1138704380099297281, 58651256075321345, 8067459383297, 2992684, 10, 2, 2, 2]
def w16rb_22 : List ℤ := [1138704380099297281, 58844701872095233, 8174167777281, 3082272, 10, 2, 2, 2]
def w16rb_23 : List ℤ := [1138704382246780929, 59037872522526721, 8281777225729, 3174103, 11, 2, 2, 2]
def w16rb_24 : List ℤ := [1138704380099297281, 59230768429268993, 8390290391041, 3268223, 11, 2, 2, 2]
def w16rb_25 : List ℤ := [1138704380099297281, 59423390062084097, 8499709870081, 3364677, 12, 2, 2, 2]
def w16rb_26 : List ℤ := [1138704382246780929, 59615737823625217, 8610038235137, 3463510, 12, 2, 2, 2]
def w16rb_27 : List ℤ := [1138704382246780929, 59807812116545537, 8721278074881, 3564769, 13, 2, 2, 2]
def w16rb_28 : List ℤ := [1138704380099297281, 59999613410607105, 8833431977985, 3668501, 13, 2, 2, 2]
def w16rb_29 : List ℤ := [1138704380099297281, 60191142041354241, 8946502418433, 3774755, 14, 2, 2, 2]
def w16rb_30 : List ℤ := [1138704380099297281, 60382398545657857, 9060491886593, 3883579, 15, 2, 2, 2]
def w16rb_31 : List ℤ := [1138704382246780929, 60573383326171137, 9175402954753, 3995022, 15, 2, 2, 2]
def w16rb_32 : List ℤ := [1138704382246780929, 60764096718438401, 9291238047745, 4109135, 16, 2, 2, 2]
def w16rb_33 : List ℤ := [1138704382246780929, 60954539326439425, 9407999639553, 4225967, 17, 2, 2, 2]
def w16rb_34 : List ℤ := [1138704380099297281, 61144711552827393, 9525690187777, 4345571, 17, 2, 2, 2]
def w16rb_35 : List ℤ := [1138704382246780929, 61334613867364353, 9644312084481, 4467998, 18, 2, 2, 2]
def w16rb_36 : List ℤ := [1138704382246780929, 61524246471376897, 9763867787265, 4593302, 19, 2, 2, 2]
def w16rb_37 : List ℤ := [1138704382246780929, 61713610237280257, 9884359622657, 4721534, 20, 2, 2, 2]
def w16rb_38 : List ℤ := [1138704380099297281, 61902705299292161, 10005789982721, 4852751, 21, 2, 2, 2]
def w16rb_39 : List ℤ := [1138704380099297281, 62091532194283521, 10128161210369, 4987006, 22, 2, 2, 2]
def w16rb_40 : List ℤ := [1138704382246780929, 62280091526234113, 10251475648513, 5124356, 23, 2, 2, 2]
def w16rb_41 : List ℤ := [1138704380099297281, 62468383563579393, 10375735607297, 5264855, 24, 2, 2, 2]
def w16rb_42 : List ℤ := [1138704380099297281, 62656408776081409, 10500943380481, 5408563, 25, 2, 2, 2]
def w16rb_43 : List ℤ := [1138704380099297281, 62844167767719937, 10627101261825, 5555536, 26, 2, 2, 2]
def w16rb_44 : List ℤ := [1138704382246780929, 63031660941148161, 10754211463169, 5705832, 27, 2, 2, 2]
def w16rb_45 : List ℤ := [1138704382246780929, 63218888766128129, 10882276294657, 5859512, 29, 2, 2, 2]
def w16rb_46 : List ℤ := [1138704382246780929, 63405851645313025, 11011297918977, 6016635, 30, 2, 2, 2]
def w16rb_47 : List ℤ := [1138704382246780929, 63592550182682625, 11141278580737, 6177262, 31, 2, 2, 2]
def w16rb_48 : List ℤ := [1138704380099297281, 63778984780890113, 11272220442625, 6341454, 33, 2, 2, 2]
def w16rb_49 : List ℤ := [1138704380099297281, 63965155976806401, 11404125732865, 6509274, 34, 2, 2, 2]
def w16rb_50 : List ℤ := [1138704380099297281, 64151064105975809, 11536996515841, 6680785, 36, 2, 2, 2]
def w16rb_51 : List ℤ := [1138704380099297281, 64336709772378113, 11670835003393, 6856051, 37, 2, 2, 2]
def w16rb_52 : List ℤ := [1138704380099297281, 64522093445775361, 11805643292673, 7035136, 39, 2, 2, 2]
def w16rb_53 : List ℤ := [1138704382246780929, 64707215595929601, 11941423464449, 7218106, 41, 2, 2, 2]
def w16rb_54 : List ℤ := [1138704380099297281, 64892076558385153, 12078177648641, 7405027, 43, 2, 2, 2]
def w16rb_55 : List ℤ := [1138704380099297281, 65076677138448385, 12215907860481, 7595965, 44, 2, 2, 2]
def w16rb_56 : List ℤ := [1138704380099297281, 65261017604554753, 12354616180737, 7790990, 46, 2, 2, 2]
def w16rb_57 : List ℤ := [1138704382246780929, 65445098493575169, 12494304673793, 7990168, 49, 2, 2, 2]
def w16rb_58 : List ℤ := [1138704382246780929, 65628920275271681, 12634975289345, 8193571, 51, 2, 2, 2]
def w16rb_59 : List ℤ := [1138704382246780929, 65812483419406337, 12776630075393, 8401267, 53, 2, 2, 2]
def w16rb_60 : List ℤ := [1138704382246780929, 65995788462850049, 12919270981633, 8613328, 55, 2, 2, 2]
def w16rb_61 : List ℤ := [1138704382246780929, 66178835942473729, 13062900023297, 8829826, 58, 2, 2, 2]
def w16rb_62 : List ℤ := [1138704380099297281, 66361626260930561, 13207519100929, 9050834, 60, 2, 2, 2]
def w16rb_63 : List ℤ := [1138704380099297281, 66544160022200321, 13353130196993, 9276424, 63, 2, 2, 2]
def w16rb_64 : List ℤ := [1138704380099297281, 66726437628936193, 13499735162881, 9506672, 66, 2, 2, 2]
def w16rb_65 : List ℤ := [1138704382246780929, 66908459550900225, 13647335948289, 9741653, 68, 2, 2, 2]
def w16rb_66 : List ℤ := [1138704382246780929, 67090226392072193, 13795934420993, 9981442, 71, 2, 2, 2]
def w16rb_67 : List ℤ := [1138704380099297281, 67271738555105281, 13945532481537, 10226116, 74, 2, 2, 2]
def w16rb_68 : List ℤ := [1138704380099297281, 67452996643979265, 14096131932161, 10475754, 78, 2, 2, 2]
def w16rb_69 : List ℤ := [1138704382246780929, 67634001061347329, 14247734607873, 10730434, 81, 2, 2, 2]
def w16rb_70 : List ℤ := [1138704382246780929, 67814752344080385, 14400342376449, 10990235, 84, 2, 2, 2]
def w16rb_71 : List ℤ := [1138704380099297281, 67995250961940481, 14553956990977, 11255238, 88, 2, 2, 0]
def w16rb_72 : List ℤ := [1138704380099297281, 68175497518907393, 14708580270081, 11525523, 92, 2, 0, 0]
def w16rb_73 : List ℤ := [1138704382246780929, 68355492417634305, 14864213983233, 11801174, 96, 0, 0, 0]
def w16rb_74 : List ℤ := [1138704382246780929, 68535236194992129, 15020859850753, 12082273, 0, 0, 0, 0]
def w16rb_75 : List ℤ := [1138704382246780929, 68714729253634049, 15178519658497, 0, 0, 0, 0, 0]
def w16rb_76 : List ℤ := [1138704382246780929, 68893972197539841, 0, 0, 0, 0, 0, 0]
def w16rb_77 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w16rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16rb_0) (.leaf w16rb_64)) (.leaf w16rb_32)) (.node (.leaf w16rb_16) (.leaf w16rb_48))) (.node (.node (.node (.leaf w16rb_8) (.leaf w16rb_72)) (.leaf w16rb_40)) (.node (.leaf w16rb_24) (.leaf w16rb_56)))) (.node (.node (.node (.node (.leaf w16rb_4) (.leaf w16rb_68)) (.leaf w16rb_36)) (.node (.leaf w16rb_20) (.leaf w16rb_52))) (.node (.node (.node (.leaf w16rb_12) (.leaf w16rb_76)) (.leaf w16rb_44)) (.node (.leaf w16rb_28) (.leaf w16rb_60))))) (.node (.node (.node (.node (.node (.leaf w16rb_2) (.leaf w16rb_66)) (.leaf w16rb_34)) (.node (.leaf w16rb_18) (.leaf w16rb_50))) (.node (.node (.node (.leaf w16rb_10) (.leaf w16rb_74)) (.leaf w16rb_42)) (.node (.leaf w16rb_26) (.leaf w16rb_58)))) (.node (.node (.node (.node (.leaf w16rb_6) (.leaf w16rb_70)) (.leaf w16rb_38)) (.node (.leaf w16rb_22) (.leaf w16rb_54))) (.node (.node (.leaf w16rb_14) (.leaf w16rb_46)) (.node (.leaf w16rb_30) (.leaf w16rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16rb_1) (.leaf w16rb_65)) (.leaf w16rb_33)) (.node (.leaf w16rb_17) (.leaf w16rb_49))) (.node (.node (.node (.leaf w16rb_9) (.leaf w16rb_73)) (.leaf w16rb_41)) (.node (.leaf w16rb_25) (.leaf w16rb_57)))) (.node (.node (.node (.node (.leaf w16rb_5) (.leaf w16rb_69)) (.leaf w16rb_37)) (.node (.leaf w16rb_21) (.leaf w16rb_53))) (.node (.node (.node (.leaf w16rb_13) (.leaf w16rb_77)) (.leaf w16rb_45)) (.node (.leaf w16rb_29) (.leaf w16rb_61))))) (.node (.node (.node (.node (.node (.leaf w16rb_3) (.leaf w16rb_67)) (.leaf w16rb_35)) (.node (.leaf w16rb_19) (.leaf w16rb_51))) (.node (.node (.node (.leaf w16rb_11) (.leaf w16rb_75)) (.leaf w16rb_43)) (.node (.leaf w16rb_27) (.leaf w16rb_59)))) (.node (.node (.node (.node (.leaf w16rb_7) (.leaf w16rb_71)) (.leaf w16rb_39)) (.node (.leaf w16rb_23) (.leaf w16rb_55))) (.node (.node (.leaf w16rb_15) (.leaf w16rb_47)) (.node (.leaf w16rb_31) (.leaf w16rb_63))))))
def w16cc_0 : List ℤ := [24443480961095]
def w16cc_1 : List ℤ := [15618714619036, 663621782849]
def w16cc_2 : List ℤ := [24353650976969, 70284147785, 57846747]
def w16cc_3 : List ℤ := [18676480224497, 505483796755, 211612515, 1]
def w16cc_4 : List ℤ := [22048959693157, 17514009892, 83215195, 23, 0]
def w16cc_5 : List ℤ := [22235494428447, 267381025565, 150382247, 0, 0, 0]
def w16cc_6 : List ℤ := [23359231135523, 263987294555, 131345953, 10, 0, 0, 0]
def w16cc_7 : List ℤ := [11143814151177, 161697396457, 145259024, 9, 0, 0, 0, 0]
def w16cc_8 : List ℤ := [11313964947581, 4184921486354, 36080085, 6, 0, 0, 0, 0]
def w16cc_9 : List ℤ := [2048093939495, 2694073819730, 88234558, 67, 0, 0, 0, 0]
def w16cc_10 : List ℤ := [15581530206569, 13173899249, 17709348, 95, 0, 0, 0, 0]
def w16cc_11 : List ℤ := [19074741070673, 1025232918994, 777523686, 0, 0, 0, 0, 0]
def w16cc_12 : List ℤ := [20175599656119, 548972791826, 151470772, 288, 0, 0, 0, 0]
def w16cc_13 : List ℤ := [20348339498801, 849008770238, 139242457, 26, 0, 0, 0, 0]
def w16cc_14 : List ℤ := [23947528045424, 151889736647, 136103085, 35, 0, 0, 0, 0]
def w16cc_15 : List ℤ := [24429829962631, 104362184120, 186363379, 6, 0, 0, 0, 0]
def w16cc_16 : List ℤ := [17005812636422, 627262609633, 166760711, 5, 0, 0, 0, 0]
def w16cc_17 : List ℤ := [24383173151445, 117091291657, 83597083, 27, 0, 0, 0, 0]
def w16cc_18 : List ℤ := [6887508691900, 53203267488, 240418291, 4, 0, 0, 0, 0]
def w16cc_19 : List ℤ := [18014881389102, 4320946588101, 19141431, 3, 0, 0, 0, 0]
def w16cc_20 : List ℤ := [13315660477868, 1812284123897, 360782130, 56, 0, 0, 0, 0]
def w16cc_21 : List ℤ := [24130982136580, 229828604982, 77846829, 223, 0, 0, 0, 0]
def w16cc_22 : List ℤ := [8574852251693, 1193125399641, 317571234, 8, 0, 0, 0, 0]
def w16cc_23 : List ℤ := [15850438872247, 3978763183, 28615863, 107, 0, 0, 0, 0]
def w16cc_24 : List ℤ := [8203513421791, 1039419305835, 228572062, 0, 0, 0, 0, 0]
def w16cc_25 : List ℤ := [9895584831171, 6501691357330, 41485985, 101, 0, 0, 0, 0]
def w16cc_26 : List ℤ := [17777219803901, 6999313618, 146274319, 180, 0, 0, 0, 0]
def w16cc_27 : List ℤ := [24258793845121, 892908423991, 254824227, 0, 0, 0, 0, 0]
def w16cc_28 : List ℤ := [20202754951209, 443659895956, 260182487, 91, 0, 0, 0, 0]
def w16cc_29 : List ℤ := [9963362787922, 1330903636664, 136109962, 35, 0, 0, 0, 0]
def w16cc_30 : List ℤ := [12234195678080, 1378794670, 47474560, 66, 0, 0, 0, 0]
def w16cc_31 : List ℤ := [19638106339362, 1921956445128, 135340424, 0, 0, 0, 0, 0]
def w16cc_32 : List ℤ := [16539636863846, 537981313233, 267433331, 148, 0, 0, 0, 0]
def w16cc_33 : List ℤ := [17377323776670, 1848326142702, 121332363, 56, 0, 0, 0, 0]
def w16cc_34 : List ℤ := [11092348845491, 1468175571975, 161902223, 102, 0, 0, 0, 0]
def w16cc_35 : List ℤ := [21954561884180, 28403263937, 70298268, 104, 0, 0, 0, 0]
def w16cc_36 : List ℤ := [22371229526174, 594233366156, 380045973, 1, 0, 0, 0, 0]
def w16cc_37 : List ℤ := [19876811115473, 23158774773, 201978893, 83, 0, 0, 0, 0]
def w16cc_38 : List ℤ := [22594087885028, 546922816699, 159819977, 2, 0, 0, 0, 0]
def w16cc_39 : List ℤ := [23721796597456, 295210902441, 232672623, 36, 0, 0, 0, 0]
def w16cc_40 : List ℤ := [23202421508802, 187360980366, 227484843, 26, 0, 0, 0, 0]
def w16cc_41 : List ℤ := [11033059607915, 1367138163921, 210129125, 15, 0, 0, 0, 0]
def w16cc_42 : List ℤ := [11158205426283, 2349055924201, 56753620, 107, 0, 0, 0, 0]
def w16cc_43 : List ℤ := [4814406187201, 855638602, 126137089, 91, 0, 0, 0, 0]
def w16cc_44 : List ℤ := [16188113891347, 7053338976236, 37558991, 0, 0, 0, 0, 0]
def w16cc_45 : List ℤ := [21551009031373, 1482139293590, 647132235, 262, 0, 0, 0, 0]
def w16cc_46 : List ℤ := [22143915408309, 333725296604, 285559580, 440, 0, 0, 0, 0]
def w16cc_47 : List ℤ := [21837050656675, 29713629502, 227605819, 40, 0, 0, 0, 0]
def w16cc_48 : List ℤ := [8617015972539, 1764954455574, 217836450, 3, 0, 0, 0, 0]
def w16cc_49 : List ℤ := [21472685781853, 32891729223, 44818280, 165, 0, 0, 0, 0]
def w16cc_50 : List ℤ := [23260665460509, 617672356917, 554979590, 1, 0, 0, 0, 0]
def w16cc_51 : List ℤ := [8587781534226, 27369123238, 263135113, 153, 0, 0, 0, 0]
def w16cc_52 : List ℤ := [22587629234863, 3705656422987, 41803472, 3, 0, 0, 0, 0]
def w16cc_53 : List ℤ := [22389790128376, 592060305713, 651721584, 142, 0, 0, 0, 0]
def w16cc_54 : List ℤ := [8197484518790, 1442816688584, 240720322, 165, 0, 0, 0, 0]
def w16cc_55 : List ℤ := [22292239115067, 845935377094, 43071290, 155, 0, 0, 0, 0]
def w16cc_56 : List ℤ := [11211672020369, 18977196377, 673482485, 34, 0, 0, 0, 0]
def w16cc_57 : List ℤ := [23803911809693, 2558727579478, 71167239, 6, 0, 0, 0, 0]
def w16cc_58 : List ℤ := [22431579081947, 189221312175, 576238136, 150, 0, 0, 0, 0]
def w16cc_59 : List ℤ := [19262058578083, 870416248822, 242157717, 48, 0, 0, 0, 0]
def w16cc_60 : List ℤ := [22029486895679, 26695229265, 195250250, 100, 0, 0, 0, 0]
def w16cc_61 : List ℤ := [23323154818927, 622936545168, 295581518, 3, 0, 0, 0, 0]
def w16cc_62 : List ℤ := [5872454647027, 1529490482251, 292077691, 91, 0, 0, 0, 0]
def w16cc_63 : List ℤ := [7535972480018, 467998404, 29259892, 211, 0, 0, 0, 0]
def w16cc_64 : List ℤ := [18715528372486, 4521258866678, 156283236, 0, 0, 0, 0, 0]
def w16cc_65 : List ℤ := [24415762025047, 845904146902, 611313828, 790, 0, 0, 0, 0]
def w16cc_66 : List ℤ := [24481288036296, 137162356984, 392338596, 293, 0, 0, 0, 0]
def w16cc_67 : List ℤ := [5609550327699, 1618084215391, 305149749, 25, 0, 0, 0, 0]
def w16cc_68 : List ℤ := [23650196079341, 830105414847, 28095236, 236, 0, 0, 0, 0]
def w16cc_69 : List ℤ := [18917192995335, 43109423564, 1272379031, 28, 0, 0, 0, 0]
def w16cc_70 : List ℤ := [22358570407426, 764375050533, 198899385, 28, 0, 0, 0, 0]
def w16cc_71 : List ℤ := [22954437460089, 607685368302, 345733578, 95, 0, 0, 0, 0]
def w16cc_72 : List ℤ := [5428173808883, 26920712794, 311167932, 114, 0, 0, 0, 0]
def w16cc_73 : List ℤ := [11744822157578, 10807427586004, 28903086, 4, 0, 0, 0, 0]
def w16cc_74 : List ℤ := [17201799790979, 1504139617418, 660979751, 422, 0, 0, 0, 0]
def w16cc_75 : List ℤ := [15643780994531, 1214017921541, 356940105, 547, 0, 0, 0, 0]
def w16cc_76 : List ℤ := [19772908197271, 16295339513, 206422266, 305, 0, 0, 0, 0]
def w16cc_77 : List ℤ := [121634409144, 9582045869106, 5869103013, 42, 0, 0, 0, 0]
def w16ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16cc_0) (.leaf w16cc_64)) (.leaf w16cc_32)) (.node (.leaf w16cc_16) (.leaf w16cc_48))) (.node (.node (.node (.leaf w16cc_8) (.leaf w16cc_72)) (.leaf w16cc_40)) (.node (.leaf w16cc_24) (.leaf w16cc_56)))) (.node (.node (.node (.node (.leaf w16cc_4) (.leaf w16cc_68)) (.leaf w16cc_36)) (.node (.leaf w16cc_20) (.leaf w16cc_52))) (.node (.node (.node (.leaf w16cc_12) (.leaf w16cc_76)) (.leaf w16cc_44)) (.node (.leaf w16cc_28) (.leaf w16cc_60))))) (.node (.node (.node (.node (.node (.leaf w16cc_2) (.leaf w16cc_66)) (.leaf w16cc_34)) (.node (.leaf w16cc_18) (.leaf w16cc_50))) (.node (.node (.node (.leaf w16cc_10) (.leaf w16cc_74)) (.leaf w16cc_42)) (.node (.leaf w16cc_26) (.leaf w16cc_58)))) (.node (.node (.node (.node (.leaf w16cc_6) (.leaf w16cc_70)) (.leaf w16cc_38)) (.node (.leaf w16cc_22) (.leaf w16cc_54))) (.node (.node (.leaf w16cc_14) (.leaf w16cc_46)) (.node (.leaf w16cc_30) (.leaf w16cc_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16cc_1) (.leaf w16cc_65)) (.leaf w16cc_33)) (.node (.leaf w16cc_17) (.leaf w16cc_49))) (.node (.node (.node (.leaf w16cc_9) (.leaf w16cc_73)) (.leaf w16cc_41)) (.node (.leaf w16cc_25) (.leaf w16cc_57)))) (.node (.node (.node (.node (.leaf w16cc_5) (.leaf w16cc_69)) (.leaf w16cc_37)) (.node (.leaf w16cc_21) (.leaf w16cc_53))) (.node (.node (.node (.leaf w16cc_13) (.leaf w16cc_77)) (.leaf w16cc_45)) (.node (.leaf w16cc_29) (.leaf w16cc_61))))) (.node (.node (.node (.node (.node (.leaf w16cc_3) (.leaf w16cc_67)) (.leaf w16cc_35)) (.node (.leaf w16cc_19) (.leaf w16cc_51))) (.node (.node (.node (.leaf w16cc_11) (.leaf w16cc_75)) (.leaf w16cc_43)) (.node (.leaf w16cc_27) (.leaf w16cc_59)))) (.node (.node (.node (.node (.leaf w16cc_7) (.leaf w16cc_71)) (.leaf w16cc_39)) (.node (.leaf w16cc_23) (.leaf w16cc_55))) (.node (.node (.leaf w16cc_15) (.leaf w16cc_47)) (.node (.leaf w16cc_31) (.leaf w16cc_63))))))
def w16far_0 : List ℤ := [140]
def w16far_1 : List ℤ := [138]
def w16far_2 : List ℤ := [136]
def w16far_3 : List ℤ := [134]
def w16far_4 : List ℤ := [132]
def w16far_5 : List ℤ := [130]
def w16far_6 : List ℤ := [128]
def w16far_7 : List ℤ := [126]
def w16far_8 : List ℤ := [126]
def w16far_9 : List ℤ := [126]
def w16far_10 : List ℤ := [126]
def w16far_11 : List ℤ := [126]
def w16far_12 : List ℤ := [126]
def w16far_13 : List ℤ := [126]
def w16far_14 : List ℤ := [126]
def w16far_15 : List ℤ := [126]
def w16far_16 : List ℤ := [126]
def w16far_17 : List ℤ := [126]
def w16far_18 : List ℤ := [126]
def w16far_19 : List ℤ := [126]
def w16far_20 : List ℤ := [126]
def w16far_21 : List ℤ := [126]
def w16far_22 : List ℤ := [126]
def w16far_23 : List ℤ := [126]
def w16far_24 : List ℤ := [126]
def w16far_25 : List ℤ := [126]
def w16far_26 : List ℤ := [126]
def w16far_27 : List ℤ := [126]
def w16far_28 : List ℤ := [126]
def w16far_29 : List ℤ := [126]
def w16far_30 : List ℤ := [126]
def w16far_31 : List ℤ := [126]
def w16far_32 : List ℤ := [126]
def w16far_33 : List ℤ := [126]
def w16far_34 : List ℤ := [126]
def w16far_35 : List ℤ := [126]
def w16far_36 : List ℤ := [126]
def w16far_37 : List ℤ := [126]
def w16far_38 : List ℤ := [126]
def w16far_39 : List ℤ := [126]
def w16far_40 : List ℤ := [126]
def w16far_41 : List ℤ := [126]
def w16far_42 : List ℤ := [126]
def w16far_43 : List ℤ := [126]
def w16far_44 : List ℤ := [126]
def w16far_45 : List ℤ := [126]
def w16far_46 : List ℤ := [126]
def w16far_47 : List ℤ := [126]
def w16far_48 : List ℤ := [126]
def w16far_49 : List ℤ := [126]
def w16far_50 : List ℤ := [126]
def w16far_51 : List ℤ := [126]
def w16far_52 : List ℤ := [126]
def w16far_53 : List ℤ := [126]
def w16far_54 : List ℤ := [126]
def w16far_55 : List ℤ := [126]
def w16far_56 : List ℤ := [126]
def w16far_57 : List ℤ := [126]
def w16far_58 : List ℤ := [126]
def w16far_59 : List ℤ := [126]
def w16far_60 : List ℤ := [126]
def w16far_61 : List ℤ := [126]
def w16far_62 : List ℤ := [126]
def w16far_63 : List ℤ := [126]
def w16far_64 : List ℤ := [126]
def w16far_65 : List ℤ := [126]
def w16far_66 : List ℤ := [126]
def w16far_67 : List ℤ := [126]
def w16far_68 : List ℤ := [126]
def w16far_69 : List ℤ := [126]
def w16far_70 : List ℤ := [126]
def w16far_71 : List ℤ := [128]
def w16far_72 : List ℤ := [130]
def w16far_73 : List ℤ := [132]
def w16far_74 : List ℤ := [134]
def w16far_75 : List ℤ := [136]
def w16far_76 : List ℤ := [138]
def w16far_77 : List ℤ := [140]
def w16farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16far_0) (.leaf w16far_64)) (.leaf w16far_32)) (.node (.leaf w16far_16) (.leaf w16far_48))) (.node (.node (.node (.leaf w16far_8) (.leaf w16far_72)) (.leaf w16far_40)) (.node (.leaf w16far_24) (.leaf w16far_56)))) (.node (.node (.node (.node (.leaf w16far_4) (.leaf w16far_68)) (.leaf w16far_36)) (.node (.leaf w16far_20) (.leaf w16far_52))) (.node (.node (.node (.leaf w16far_12) (.leaf w16far_76)) (.leaf w16far_44)) (.node (.leaf w16far_28) (.leaf w16far_60))))) (.node (.node (.node (.node (.node (.leaf w16far_2) (.leaf w16far_66)) (.leaf w16far_34)) (.node (.leaf w16far_18) (.leaf w16far_50))) (.node (.node (.node (.leaf w16far_10) (.leaf w16far_74)) (.leaf w16far_42)) (.node (.leaf w16far_26) (.leaf w16far_58)))) (.node (.node (.node (.node (.leaf w16far_6) (.leaf w16far_70)) (.leaf w16far_38)) (.node (.leaf w16far_22) (.leaf w16far_54))) (.node (.node (.leaf w16far_14) (.leaf w16far_46)) (.node (.leaf w16far_30) (.leaf w16far_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16far_1) (.leaf w16far_65)) (.leaf w16far_33)) (.node (.leaf w16far_17) (.leaf w16far_49))) (.node (.node (.node (.leaf w16far_9) (.leaf w16far_73)) (.leaf w16far_41)) (.node (.leaf w16far_25) (.leaf w16far_57)))) (.node (.node (.node (.node (.leaf w16far_5) (.leaf w16far_69)) (.leaf w16far_37)) (.node (.leaf w16far_21) (.leaf w16far_53))) (.node (.node (.node (.leaf w16far_13) (.leaf w16far_77)) (.leaf w16far_45)) (.node (.leaf w16far_29) (.leaf w16far_61))))) (.node (.node (.node (.node (.node (.leaf w16far_3) (.leaf w16far_67)) (.leaf w16far_35)) (.node (.leaf w16far_19) (.leaf w16far_51))) (.node (.node (.node (.leaf w16far_11) (.leaf w16far_75)) (.leaf w16far_43)) (.node (.leaf w16far_27) (.leaf w16far_59)))) (.node (.node (.node (.node (.leaf w16far_7) (.leaf w16far_71)) (.leaf w16far_39)) (.node (.leaf w16far_23) (.leaf w16far_55))) (.node (.node (.leaf w16far_15) (.leaf w16far_47)) (.node (.leaf w16far_31) (.leaf w16far_63))))))
def w16Sigma : ℤ := 74926481124164348948602
def w16Mu : ℤ := 18098988588724326166
def w16C (k i : ℕ) : ℤ := w16ccT.get2 i (i - k)
def w16Wt : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 256]
def w16wt (i : ℕ) : ℕ := w16Wt.getD i 1
theorem w16_check : gramBandCheck 78 (64 + 2 * 8) 48 8 8 (scaleBand w16wt w16mbT.get2)
    (scaleBand w16wt w16rbT.get2) (scaleFar w16wt 256 (fun i => w16farT.get2 i 0)) w16Sigma w16C w16Mu = true := by decide +kernel
theorem w16_wt : ∀ i < 78, 0 < w16wt i ∧ w16wt i ≤ 256 := by decide +kernel
theorem w16_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 78, ∀ j < 78, near 8 i j → |W i j - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 78, ∑ j ∈ (range 78).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w16farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 78, x i ^ 2 ≤ qform 78 W x :=
  gramBand_scaled w16wt 256 (fun i hi => (w16_wt i hi).1) (fun i hi => (w16_wt i hi).2) (by decide)
    (by decide) (by decide) w16_check W hWs hnear hfar x

def w17mb_0 : List ℤ := [36770048376599577112, 479306441494086966, 466571179531635, 93926341, 0, 0, 0, 0]
def w17mb_1 : List ℤ := [33226230420982997671, 473406198372405775, 451798853731547, 11124677, 0, 0, 0, 0]
def w17mb_2 : List ℤ := [31845009242381145027, 54705934757874391, 415623919861981, 121795547, 0, 0, 0, 0]
def w17mb_3 : List ℤ := [29037709622539985446, 585769421576361341, 418834176863783, 123505932, 0, 0, 0, 0]
def w17mb_4 : List ℤ := [28967485109380294707, 582041046019272559, 360461161352449, 223369913, 0, 0, 0, 0]
def w17mb_5 : List ℤ := [24685546868985894144, 1033834327925804216, 527946450864896, 0, 0, 0, 0, 0]
def w17mb_6 : List ℤ := [35750566744696792702, 238849401621836570, 0, 0, 0, 0, 0, 0]
def w17mb_7 : List ℤ := [47369633523029687514, 0, 0, 0, 0, 0, 0, 0]
def w17mbT : RowTree := .node (.node (.node (.leaf w17mb_0) (.leaf w17mb_4)) (.node (.leaf w17mb_2) (.leaf w17mb_6))) (.node (.node (.leaf w17mb_1) (.leaf w17mb_5)) (.node (.leaf w17mb_3) (.leaf w17mb_7)))
def w17rb_0 : List ℤ := [1138704382246780929, 69608453160566785, 15982087192577, 13888031, 127, 2, 2, 2]
def w17rb_1 : List ℤ := [1138704382246780929, 69786453181202433, 16145866145793, 14209664, 132, 2, 2, 0]
def w17rb_2 : List ℤ := [1138704380099297281, 69964205972783105, 16310670770177, 14537441, 138, 2, 0, 0]
def w17rb_3 : List ℤ := [1138704382246780929, 70141712340615169, 16476502671361, 14871454, 143, 0, 0, 0]
def w17rb_4 : List ℤ := [1138704380099297281, 70318972486025217, 16643363422209, 15211793, 0, 0, 0, 0]
def w17rb_5 : List ℤ := [1138704380099297281, 70495987214319617, 16811254628353, 0, 0, 0, 0, 0]
def w17rb_6 : List ℤ := [1138704382246780929, 70672756726824961, 0, 0, 0, 0, 0, 0]
def w17rb_7 : List ℤ := [1138704380099297281, 0, 0, 0, 0, 0, 0, 0]
def w17rbT : RowTree := .node (.node (.node (.leaf w17rb_0) (.leaf w17rb_4)) (.node (.leaf w17rb_2) (.leaf w17rb_6))) (.node (.node (.leaf w17rb_1) (.leaf w17rb_5)) (.node (.leaf w17rb_3) (.leaf w17rb_7)))
def w17cc_0 : List ℤ := [232265126945930]
def w17cc_1 : List ℤ := [195827015344377, 8863170799887]
def w17cc_2 : List ℤ := [179958553075662, 10382569879867, 8627674691]
def w17cc_3 : List ℤ := [142941904490877, 1305063389205, 9909058167, 1737]
def w17cc_4 : List ℤ := [140787701478526, 17600490018010, 9919457065, 244, 0]
def w17cc_5 : List ℤ := [37728257525803, 17754574687126, 12584686728, 2907, 0, 0]
def w17cc_6 : List ℤ := [188178351072148, 117686044395248, 10996477802, 3711, 0, 0, 0]
def w17cc_7 : List ℤ := [315338028485008, 5413892157335, 60101175305, 6814, 0, 0, 0, 0]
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
def w17Sigma : ℤ := 24281073828084102273
def w17Mu : ℤ := 23001184058517809415
def w17C (k i : ℕ) : ℤ := w17ccT.get2 i (i - k)
theorem w17_check : gramBandCheck 8 64 48 8 8 w17mbT.get2 w17rbT.get2 (fun i => w17farT.get2 i 0) w17Sigma w17C w17Mu = true := by
  decide +kernel
theorem w17_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w17farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w17Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  (gramBand_blocks (by decide) (by decide) w17_check W hWs hnear hfar).2 x

def w18mb_0 : List ℤ := [40192738885975265834, 251600145639040276, 548738604394374, 106808722, 0, 0, 0, 0]
def w18mb_1 : List ℤ := [35380528439524256915, 439017782923363338, 577498635821130, 142447367, 0, 0, 0, 0]
def w18mb_2 : List ℤ := [36858522687134839643, 575712144213451632, 506609168006509, 51176680, 0, 0, 0, 0]
def w18mb_3 : List ℤ := [32003563346311454720, 203051970364908930, 589433666007211, 304326708, 0, 0, 0, 0]
def w18mb_4 : List ℤ := [36893688385113793287, 1182983628095204361, 330011068870426, 74458496, 0, 0, 0, 0]
def w18mb_5 : List ℤ := [20434805263737219408, 284519726229945674, 577276974415402, 19922697, 0, 0, 0, 0]
def w18mb_6 : List ℤ := [35431606456292298798, 73982447583896519, 119365173422297, 557510684, 0, 0, 0, 0]
def w18mb_7 : List ℤ := [7271646878028505658, 2039566795304614426, 405635933680174, 261164334, 0, 0, 0, 0]
def w18mb_8 : List ℤ := [24451269195715932418, 936182866856035988, 612618585324723, 746347534, 0, 0, 0, 0]
def w18mb_9 : List ℤ := [36560762129046241020, 2630480889793282973, 60746371204357, 121677827, 0, 0, 0, 0]
def w18mb_10 : List ℤ := [3581663261790438826, 422427324733411285, 560437710257796, 135732439, 0, 0, 0, 0]
def w18mb_11 : List ℤ := [32787627260184798800, 461976081319510459, 567607169492860, 13500622, 0, 0, 0, 0]
def w18mb_12 : List ℤ := [32895215663810075660, 44710792192265922, 48862900922769, 833323941, 0, 0, 0, 0]
def w18mb_13 : List ℤ := [2813051347552166853, 2724740988615219757, 640528439351896, 151701835, 0, 0, 0, 0]
def w18mb_14 : List ℤ := [36430503270911061261, 487899483066545674, 582480701821593, 16721385, 0, 0, 0, 0]
def w18mb_15 : List ℤ := [32821177730238783107, 52449699048242319, 380492837328478, 373379301, 0, 0, 0, 0]
def w18mb_16 : List ℤ := [21273566691780756442, 1151844529035409327, 722919042613369, 857723219, 0, 0, 0, 0]
def w18mb_17 : List ℤ := [40017805767699327639, 2600540814564796894, 28561769112423, 130814325, 0, 0, 0, 0]
def w18mb_18 : List ℤ := [1562139461835667001, 391113803236016455, 620067231835363, 18383875, 0, 0, 0, 0]
def w18mb_19 : List ℤ := [33671617244542452898, 53471920438973023, 38566827681376, 876985177, 0, 0, 0, 0]
def w18mb_20 : List ℤ := [2080951583445495564, 2518937902944039474, 731372115503319, 106516473, 0, 0, 0, 0]
def w18mb_21 : List ℤ := [39012553696430345120, 299565102042061618, 633434787631864, 455187056, 0, 0, 0, 0]
def w18mb_22 : List ℤ := [33496213131090734533, 1261172533038115187, 481115717043822, 585888613, 0, 0, 0, 0]
def w18mb_23 : List ℤ := [25180068450075129712, 1595814074707606944, 267571555381300, 37852374, 0, 0, 0, 0]
def w18mb_24 : List ℤ := [13870591806420390173, 101548323378763248, 702474560003172, 117850133, 0, 0, 0, 0]
def w18mb_25 : List ℤ := [36145001140325966344, 308331555193159647, 655250322665143, 300165345, 0, 0, 0, 0]
def w18mb_26 : List ℤ := [33421789977227940330, 773138006065007748, 684477403139737, 26568057, 0, 0, 0, 0]
def w18mb_27 : List ℤ := [34575082584836202319, 66895747620740035, 128470947230170, 1011977510, 0, 0, 0, 0]
def w18mb_28 : List ℤ := [6445645588635963459, 2515096612025043535, 734553655410890, 138237113, 0, 0, 0, 0]
def w18mb_29 : List ℤ := [36452435616747433652, 338219880493279581, 737688905916695, 311731658, 0, 0, 0, 0]
def w18mb_30 : List ℤ := [36290173912954760215, 749554541548464676, 637936687549060, 1056748045, 0, 0, 0, 0]
def w18mb_31 : List ℤ := [31098345501697659265, 2492104234908850769, 68958793168292, 175604, 0, 0, 0, 0]
def w18mb_32 : List ℤ := [3326912302617741454, 409125456151615, 129668532486757, 1000074021, 0, 0, 0, 0]
def w18mb_33 : List ℤ := [6225228802017135822, 2275095667329275120, 351110736899657, 716889635, 0, 0, 0, 0]
def w18mb_34 : List ℤ := [16697625767165102773, 1601711780273309787, 779122653574319, 759007620, 0, 0, 0, 0]
def w18mb_35 : List ℤ := [36699395269860050040, 1670894979443871487, 358497154840118, 31158573, 0, 0, 0, 0]
def w18mb_36 : List ℤ := [16718850741617741522, 67634167980657160, 737275479388689, 389612889, 0, 0, 0, 0]
def w18mb_37 : List ℤ := [34140676315359381416, 827775422266372312, 734645092605989, 809333095, 0, 0, 0, 0]
def w18mb_38 : List ℤ := [33702203754612936215, 1692604888490468904, 311069239207847, 3491300, 0, 0, 0, 0]
def w18mb_39 : List ℤ := [14136108377356466425, 7178389343223027, 378501106653585, 801938220, 0, 0, 0, 0]
def w18mb_40 : List ℤ := [17095552610652782672, 1616401112401644352, 826610220178073, 79844676, 0, 0, 0, 0]
def w18mb_41 : List ℤ := [36974617126494194255, 157742055148869180, 125311967254653, 1309659781, 0, 0, 0, 0]
def w18mb_42 : List ℤ := [5568105722997188355, 2554058668469046985, 872569159543393, 1171262547, 0, 0, 0, 0]
def w18mb_43 : List ℤ := [38375930833975699184, 2248388824215773891, 221265116150742, 1086077922, 0, 0, 0, 0]
def w18mb_44 : List ℤ := [9637276778190257197, 2051033214200848985, 220149048171194, 11525640, 0, 0, 0, 0]
def w18mb_45 : List ℤ := [9506911963937258522, 21485630891920854, 624710011122394, 458055102, 0, 0, 0, 0]
def w18mb_46 : List ℤ := [26812125083672103635, 833396614984425474, 552057266160817, 586646939, 0, 0, 0, 0]
def w18mb_47 : List ℤ := [23500311634976658877, 1050111745629683283, 674887458338246, 739072692, 0, 0, 0, 0]
def w18mb_48 : List ℤ := [28485433769590605231, 1303808336685079005, 750435268764183, 47155456, 0, 0, 0, 0]
def w18mb_49 : List ℤ := [31376724452876057507, 81840291274576395, 753853531418578, 835137028, 0, 0, 0, 0]
def w18mb_50 : List ℤ := [31292850681811129572, 1426260246526138571, 646256981644850, 110575953, 0, 0, 0, 0]
def w18mb_51 : List ℤ := [26573857923009125758, 186286328005457117, 939462218789442, 1652191850, 0, 0, 0, 0]
def w18mb_52 : List ℤ := [38347433645768930724, 2729997177144387286, 106776661822237, 277467, 0, 0, 0, 0]
def w18mb_53 : List ℤ := [4314567084661734384, 451117512935618, 123121384888273, 1561505225, 0, 0, 0, 0]
def w18mb_54 : List ℤ := [4952497904317761176, 2495978444005126002, 137911185213365, 2607623274, 0, 0, 0, 0]
def w18mb_55 : List ℤ := [5497956727462939665, 4105183632501025865, 455277160191027, 154152528, 0, 0, 0, 0]
def w18mb_56 : List ℤ := [17965399439251255563, 239562402439038948, 939467753532300, 1055236396, 0, 0, 0, 0]
def w18mb_57 : List ℤ := [36815891645887388482, 1609982590530738680, 453332502778972, 698401417, 0, 0, 0, 0]
def w18mb_58 : List ℤ := [17606006820267859168, 1049642558060088661, 616038235120161, 11978073, 0, 0, 0, 0]
def w18mb_59 : List ℤ := [23739824616934035411, 17619795660384876, 397988351516942, 1235587961, 0, 0, 0, 0]
def w18mb_60 : List ℤ := [15245102231357919650, 1792299653569201405, 967981618522835, 304465006, 0, 0, 0, 0]
def w18mb_61 : List ℤ := [36746587977963923778, 434982922919461513, 979449723776479, 161612034, 0, 0, 0, 0]
def w18mb_62 : List ℤ := [36885438333213009446, 226737305233937604, 743965017206413, 601839652, 0, 0, 0, 0]
def w18mb_63 : List ℤ := [27814169740876951990, 831524117946468101, 736345968343898, 2037227582, 0, 0, 0, 0]
def w18mb_64 : List ℤ := [27314780839516723204, 2777983337779163893, 366063187450729, 1872790952, 0, 0, 0, 0]
def w18mb_65 : List ℤ := [13450506963632743616, 2515115531908949747, 151953391579685, 12201406, 0, 0, 0, 0]
def w18mb_66 : List ℤ := [5536021389976826294, 16206128041672314, 672251828844661, 798985849, 0, 0, 0, 0]
def w18mb_67 : List ℤ := [24360717355097292077, 1037063504798036872, 398308355546041, 1400365528, 0, 0, 0, 0]
def w18mb_68 : List ℤ := [14327391150095590691, 1791176837418835989, 747093027035216, 791411060, 0, 0, 0, 0]
def w18mb_69 : List ℤ := [26652909637521587507, 996320310188527676, 1060723520107853, 2487470517, 0, 0, 0, 0]
def w18mb_70 : List ℤ := [37540526448369377159, 3088198753904977386, 80554745035215, 1464576, 0, 0, 0, 0]
def w18mb_71 : List ℤ := [2822598435407301735, 1801329065349420, 346514514725369, 3831510241, 0, 0, 0, 0]
def w18mb_72 : List ℤ := [12088709742897138835, 4613857147808077730, 176239537165230, 108227777, 0, 0, 0, 0]
def w18mb_73 : List ℤ := [6082901659795809453, 128906263080592666, 1057157140972656, 291496649, 0, 0, 0, 0]
def w18mb_74 : List ℤ := [36276820369695470977, 339704569658854344, 899902479325036, 585907815, 0, 0, 0, 0]
def w18mb_75 : List ℤ := [30657609720872874215, 672366313426929264, 455773373324955, 1697373659, 0, 0, 0, 0]
def w18mb_76 : List ℤ := [15419010845892296765, 1921884005529688687, 1105675210621202, 331284074, 0, 0, 0, 0]
def w18mb_77 : List ℤ := [37082852162113911628, 369787855957885749, 1125027905733690, 2331493137, 0, 0, 0, 0]
def w18mb_78 : List ℤ := [37453383112120925245, 2565506472282434527, 265863035057781, 1812161769, 0, 0, 0, 0]
def w18mb_79 : List ℤ := [8772722237518439950, 1966018104748492406, 384836125968436, 2345879, 1, 0, 0, 0]
def w18mb_80 : List ℤ := [12604793004020613598, 2488854192650012, 64870338817673, 2611890703, 25, 0, 0, 0]
def w18mb_81 : List ℤ := [2115616382188208578, 2747314392342552155, 844614256046985, 2459426660, 18, 0, 0, 0]
def w18mb_82 : List ℤ := [27300368346191443995, 2548501059697126591, 611949115029597, 62762582, 31, 0, 0, 0]
def w18mb_83 : List ℤ := [19607144438329749959, 64281477276118403, 1014607298275015, 841144666, 36, 0, 0, 0]
def w18mb_84 : List ℤ := [32312504966689501623, 845411888593406202, 1163758931380765, 1327243475, 24, 0, 0, 0]
def w18mb_85 : List ℤ := [36772535884423450358, 1317519234369427443, 748756272811039, 696515845, 33, 0, 0, 0]
def w18mb_86 : List ℤ := [23470150851033397716, 682138577972146398, 998277862729182, 491568341, 38, 0, 0, 0]
def w18mb_87 : List ℤ := [31072566545563637810, 474348566212417693, 1126893337638690, 98208875, 9, 0, 0, 0]
def w18mb_88 : List ℤ := [34827899589477907522, 92801615508028734, 284886416271575, 2537088896, 22, 0, 0, 0]
def w18mb_89 : List ℤ := [8755174069486537129, 2370332363934939234, 626989125273631, 1971411938, 44, 0, 0, 0]
def w18mb_90 : List ℤ := [19119534027350342728, 1815286604743830011, 1221415288668252, 2201942091, 18, 0, 0, 0]
def w18mb_91 : List ℤ := [36943745697782317930, 2002474324618470150, 497394720565882, 2094740354, 18, 0, 0, 0]
def w18mb_92 : List ℤ := [14922791849056776261, 1878472124991368580, 483093586213114, 63029940, 41, 0, 0, 0]
def w18mb_93 : List ℤ := [14389050453891567532, 55849768854115034, 1067984508951531, 913118393, 48, 0, 0, 0]
def w18mb_94 : List ℤ := [31631303334271449147, 793414426312080980, 1238089051154918, 363541319, 9, 0, 0, 0]
def w18mb_95 : List ℤ := [36397436034368692814, 310861310093545354, 227816850910456, 4709912283, 30, 0, 0, 0]
def w18mb_96 : List ℤ := [6658813186573070229, 3984547171116764996, 751829099580356, 144939191, 51, 0, 0, 0]
def w18mb_97 : List ℤ := [21768099391839848293, 121246335178481853, 1232385866148875, 513904986, 40, 0, 0, 0]
def w18mb_98 : List ℤ := [35470011846760608549, 421434347063416825, 943682543685829, 3219663658, 31, 0, 0, 0]
def w18mb_99 : List ℤ := [26980952687328752930, 2610661044276661884, 716168925841498, 3566112395, 4, 0, 0, 0]
def w18mb_100 : List ℤ := [20307878147397326294, 2850845810269086903, 107199031014473, 234921, 4, 0, 0, 0]
def w18mb_101 : List ℤ := [3015090885122584124, 185441969098266, 103759666667189, 3773269867, 61, 0, 0, 0]
def w18mb_102 : List ℤ := [2908097761520416514, 2933518995561853178, 1316977418296822, 688950114, 22, 0, 0, 0]
def w18mb_103 : List ℤ := [36597367258906498233, 526702119278037282, 478202216011076, 5493067234, 23, 0, 0, 0]
def w18mb_104 : List ℤ := [13209671010729905856, 4153132479378598741, 473509194931615, 725560918, 61, 0, 0, 0]
def w18mb_105 : List ℤ := [12960030925766315085, 542530829059871218, 1238638498454433, 1964150600, 40, 0, 0, 0]
def w18mb_106 : List ℤ := [33696370633694973791, 1446809295901602091, 794239702823721, 205415678, 69, 0, 0, 0]
def w18mb_107 : List ℤ := [21448467030654099063, 149466556279228885, 1344482788031453, 543865470, 0, 0, 0, 0]
def w18mb_108 : List ℤ := [36093775527679687024, 388221968778364914, 1067055663068646, 0, 0, 0, 0, 0]
def w18mb_109 : List ℤ := [28461688805936796307, 1502591722694982878, 0, 0, 0, 0, 0, 0]
def w18mb_110 : List ℤ := [32636418895534773214, 0, 0, 0, 0, 0, 0, 0]
def w18mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w18mb_0) (.leaf w18mb_64)) (.node (.leaf w18mb_32) (.leaf w18mb_96))) (.node (.node (.leaf w18mb_16) (.leaf w18mb_80)) (.leaf w18mb_48))) (.node (.node (.node (.leaf w18mb_8) (.leaf w18mb_72)) (.node (.leaf w18mb_40) (.leaf w18mb_104))) (.node (.node (.leaf w18mb_24) (.leaf w18mb_88)) (.leaf w18mb_56)))) (.node (.node (.node (.node (.leaf w18mb_4) (.leaf w18mb_68)) (.node (.leaf w18mb_36) (.leaf w18mb_100))) (.node (.node (.leaf w18mb_20) (.leaf w18mb_84)) (.leaf w18mb_52))) (.node (.node (.node (.leaf w18mb_12) (.leaf w18mb_76)) (.node (.leaf w18mb_44) (.leaf w18mb_108))) (.node (.node (.leaf w18mb_28) (.leaf w18mb_92)) (.leaf w18mb_60))))) (.node (.node (.node (.node (.node (.leaf w18mb_2) (.leaf w18mb_66)) (.node (.leaf w18mb_34) (.leaf w18mb_98))) (.node (.node (.leaf w18mb_18) (.leaf w18mb_82)) (.leaf w18mb_50))) (.node (.node (.node (.leaf w18mb_10) (.leaf w18mb_74)) (.node (.leaf w18mb_42) (.leaf w18mb_106))) (.node (.node (.leaf w18mb_26) (.leaf w18mb_90)) (.leaf w18mb_58)))) (.node (.node (.node (.node (.leaf w18mb_6) (.leaf w18mb_70)) (.node (.leaf w18mb_38) (.leaf w18mb_102))) (.node (.node (.leaf w18mb_22) (.leaf w18mb_86)) (.leaf w18mb_54))) (.node (.node (.node (.leaf w18mb_14) (.leaf w18mb_78)) (.node (.leaf w18mb_46) (.leaf w18mb_110))) (.node (.node (.leaf w18mb_30) (.leaf w18mb_94)) (.leaf w18mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w18mb_1) (.leaf w18mb_65)) (.node (.leaf w18mb_33) (.leaf w18mb_97))) (.node (.node (.leaf w18mb_17) (.leaf w18mb_81)) (.leaf w18mb_49))) (.node (.node (.node (.leaf w18mb_9) (.leaf w18mb_73)) (.node (.leaf w18mb_41) (.leaf w18mb_105))) (.node (.node (.leaf w18mb_25) (.leaf w18mb_89)) (.leaf w18mb_57)))) (.node (.node (.node (.node (.leaf w18mb_5) (.leaf w18mb_69)) (.node (.leaf w18mb_37) (.leaf w18mb_101))) (.node (.node (.leaf w18mb_21) (.leaf w18mb_85)) (.leaf w18mb_53))) (.node (.node (.node (.leaf w18mb_13) (.leaf w18mb_77)) (.node (.leaf w18mb_45) (.leaf w18mb_109))) (.node (.node (.leaf w18mb_29) (.leaf w18mb_93)) (.leaf w18mb_61))))) (.node (.node (.node (.node (.node (.leaf w18mb_3) (.leaf w18mb_67)) (.node (.leaf w18mb_35) (.leaf w18mb_99))) (.node (.node (.leaf w18mb_19) (.leaf w18mb_83)) (.leaf w18mb_51))) (.node (.node (.node (.leaf w18mb_11) (.leaf w18mb_75)) (.node (.leaf w18mb_43) (.leaf w18mb_107))) (.node (.node (.leaf w18mb_27) (.leaf w18mb_91)) (.leaf w18mb_59)))) (.node (.node (.node (.node (.leaf w18mb_7) (.leaf w18mb_71)) (.node (.leaf w18mb_39) (.leaf w18mb_103))) (.node (.node (.leaf w18mb_23) (.leaf w18mb_87)) (.leaf w18mb_55))) (.node (.node (.node (.leaf w18mb_15) (.leaf w18mb_79)) (.leaf w18mb_47)) (.node (.node (.leaf w18mb_31) (.leaf w18mb_95)) (.leaf w18mb_63))))))
def w18rb_0 : List ℤ := [1138704382246780929, 71377394430115841, 17666222030849, 17391977, 189, 2, 2, 2]
def w18rb_1 : List ℤ := [1138704380099297281, 71552946252283905, 17840328441857, 17779264, 197, 2, 2, 2]
def w18rb_2 : List ℤ := [1138704382246780929, 71728256079888385, 18015475957761, 18173649, 204, 2, 2, 2]
def w18rb_3 : List ℤ := [1138704382246780929, 71903324315582465, 18191666085889, 18575232, 212, 2, 2, 2]
def w18rb_4 : List ℤ := [1138704380099297281, 72078151764672513, 18368900268033, 18984114, 221, 2, 2, 2]
def w18rb_5 : List ℤ := [1138704382246780929, 72252738427158529, 18547179945985, 19400399, 229, 2, 2, 2]
def w18rb_6 : List ℤ := [1138704380099297281, 72427085108346881, 18726506496001, 19824190, 238, 2, 2, 2]
def w18rb_7 : List ℤ := [1138704380099297281, 72601192345108481, 18906881392641, 20255590, 247, 2, 2, 2]
def w18rb_8 : List ℤ := [1138704382246780929, 72775060540096513, 19088306044929, 20694707, 257, 2, 2, 2]
def w18rb_9 : List ℤ := [1138704382246780929, 72948690095964161, 19270781730817, 21141646, 267, 2, 2, 2]
def w18rb_10 : List ℤ := [1138704380099297281, 73122081818017793, 19454309859329, 21596514, 277, 2, 2, 2]
def w18rb_11 : List ℤ := [1138704382246780929, 73295236108910593, 19638891872257, 22059420, 288, 2, 2, 2]
def w18rb_12 : List ℤ := [1138704380099297281, 73468153102860289, 19824528982017, 22530474, 299, 2, 2, 2]
def w18rb_13 : List ℤ := [1138704380099297281, 73640834007826433, 20011222597633, 23009786, 310, 2, 2, 2]
def w18rb_14 : List ℤ := [1138704382246780929, 73813278689591297, 20198974029825, 23497467, 322, 2, 2, 2]
def w18rb_15 : List ℤ := [1138704380099297281, 73985487819243521, 20387784523777, 23993631, 334, 2, 2, 2]
def w18rb_16 : List ℤ := [1138704382246780929, 74157462202089473, 20577655357441, 24498389, 347, 2, 2, 2]
def w18rb_17 : List ℤ := [1138704380099297281, 74329201972346881, 20768587841537, 25011858, 360, 2, 2, 2]
def w18rb_18 : List ℤ := [1138704380099297281, 74500707801104385, 20960583221249, 25534152, 373, 2, 2, 2]
def w18rb_19 : List ℤ := [1138704380099297281, 74671980225232897, 21153642708993, 26065388, 387, 2, 2, 2]
def w18rb_20 : List ℤ := [1138704380099297281, 74843019513167873, 21347767582721, 26605683, 401, 2, 2, 2]
def w18rb_21 : List ℤ := [1138704380099297281, 75013826470215681, 21542959022081, 27155157, 416, 2, 2, 2]
def w18rb_22 : List ℤ := [1138704380099297281, 75184401499029505, 21739218305025, 27713928, 431, 2, 2, 2]
def w18rb_23 : List ℤ := [1138704382246780929, 75354745002262529, 21936546512897, 28282118, 447, 2, 2, 2]
def w18rb_24 : List ℤ := [1138704380099297281, 75524857382567937, 22134944890881, 28859849, 463, 2, 2, 2]
def w18rb_25 : List ℤ := [1138704380099297281, 75694739445252097, 22334414520321, 29447242, 480, 2, 2, 2]
def w18rb_26 : List ℤ := [1138704382246780929, 75864391458750465, 22534956646401, 30044423, 498, 2, 2, 2]
def w18rb_27 : List ℤ := [1138704382246780929, 76033813959933953, 22736572383233, 30651515, 516, 2, 2, 2]
def w18rb_28 : List ℤ := [1138704380099297281, 76203007619891201, 22939262844929, 31268645, 534, 2, 2, 2]
def w18rb_29 : List ℤ := [1138704382246780929, 76371972707057665, 23143029112833, 31895940, 553, 2, 2, 2]
def w18rb_30 : List ℤ := [1138704382246780929, 76540709892521985, 23347872301057, 32533528, 573, 2, 2, 2]
def w18rb_31 : List ℤ := [1138704382246780929, 76709219444719617, 23553793556481, 33181539, 594, 2, 2, 2]
def w18rb_32 : List ℤ := [1138704380099297281, 76877502034739201, 23760793862145, 33840101, 615, 2, 2, 2]
def w18rb_33 : List ℤ := [1138704380099297281, 77045558065233921, 23968874332161, 34509347, 636, 2, 2, 2]
def w18rb_34 : List ℤ := [1138704382246780929, 77213388073074689, 24178035982337, 35189409, 659, 2, 2, 2]
def w18rb_35 : List ℤ := [1138704380099297281, 77380992729350145, 24388279894017, 35880421, 682, 2, 2, 2]
def w18rb_36 : List ℤ := [1138704380099297281, 77548372168278017, 24599607115777, 36582517, 706, 2, 2, 2]
def w18rb_37 : List ℤ := [1138704380099297281, 77715527195164673, 24812018499585, 37295833, 730, 2, 2, 2]
def w18rb_38 : List ℤ := [1138704382246780929, 77882457944227841, 25025515225089, 38020505, 756, 2, 2, 2]
def w18rb_39 : List ℤ := [1138704380099297281, 78049165220773889, 25240098144257, 38756671, 782, 2, 2, 2]
def w18rb_40 : List ℤ := [1138704382246780929, 78215649561673729, 25455768371201, 39504471, 809, 2, 2, 2]
def w18rb_41 : List ℤ := [1138704382246780929, 78381911101145089, 25672526725121, 40264044, 837, 2, 2, 2]
def w18rb_42 : List ℤ := [1138704380099297281, 78547950778712065, 25890374254593, 41035532, 866, 2, 2, 2]
def w18rb_43 : List ℤ := [1138704382246780929, 78713768728592385, 26109311844353, 41819076, 895, 2, 2, 2]
def w18rb_44 : List ℤ := [1138704380099297281, 78879365353439233, 26329340477441, 42614820, 926, 2, 2, 2]
def w18rb_45 : List ℤ := [1138704380099297281, 79044741592776705, 26550461038593, 43422910, 957, 2, 2, 2]
def w18rb_46 : List ℤ := [1138704380099297281, 79209897446604801, 26772674412545, 44243489, 989, 2, 2, 2]
def w18rb_47 : List ℤ := [1138704382246780929, 79374833988665345, 26995981451265, 45076705, 1023, 2, 2, 2]
def w18rb_48 : List ℤ := [1138704382246780929, 79539550950522881, 27220383137793, 45922706, 1057, 2, 2, 2]
def w18rb_49 : List ℤ := [1138704380099297281, 79704049405919233, 27445880291329, 46781641, 1092, 2, 2, 2]
def w18rb_50 : List ℤ := [1138704382246780929, 79868329489072129, 27672473763841, 47653659, 1129, 2, 2, 2]
def w18rb_51 : List ℤ := [1138704382246780929, 80032391736852481, 27900164407297, 48538913, 1166, 2, 2, 2]
def w18rb_52 : List ℤ := [1138704382246780929, 80196236954566657, 28128953073665, 49437554, 1205, 2, 2, 2]
def w18rb_53 : List ℤ := [1138704380099297281, 80359865276432385, 28358840516609, 50349736, 1245, 2, 2, 2]
def w18rb_54 : List ℤ := [1138704380099297281, 80523277239320577, 28589827653633, 51275614, 1286, 2, 2, 2]
def w18rb_55 : List ℤ := [1138704380099297281, 80686473380102145, 28821915238401, 52215343, 1328, 2, 2, 2]
def w18rb_56 : List ℤ := [1138704382246780929, 80849454101430273, 29055104024577, 53169081, 1372, 2, 2, 2]
def w18rb_57 : List ℤ := [1138704380099297281, 81012220074393601, 29289394831361, 54136985, 1416, 2, 2, 2]
def w18rb_58 : List ℤ := [1138704382246780929, 81174771298992129, 29524788379649, 55119215, 1462, 2, 2, 2]
def w18rb_59 : List ℤ := [1138704382246780929, 81337108848967681, 29761285488641, 56115931, 1510, 2, 2, 2]
def w18rb_60 : List ℤ := [1138704382246780929, 81499232992755713, 29998886879233, 57127295, 1558, 2, 2, 2]
def w18rb_61 : List ℤ := [1138704380099297281, 81661143864573953, 30237593272321, 58153469, 1608, 2, 2, 2]
def w18rb_62 : List ℤ := [1138704382246780929, 81822842403946497, 30477405421569, 59194617, 1660, 2, 2, 2]
def w18rb_63 : List ℤ := [1138704380099297281, 81984328745091073, 30718324015105, 60250905, 1713, 2, 2, 2]
def w18rb_64 : List ℤ := [1138704382246780929, 82145603559096321, 30960349741057, 61322498, 1768, 2, 2, 2]
def w18rb_65 : List ℤ := [1138704380099297281, 82306667248615425, 31203483353089, 62409564, 1824, 2, 2, 2]
def w18rb_66 : List ℤ := [1138704380099297281, 82467520082083841, 31447725506561, 63512272, 1881, 2, 2, 2]
def w18rb_67 : List ℤ := [1138704382246780929, 82628162999025665, 31693076824065, 64630791, 1941, 2, 2, 2]
def w18rb_68 : List ℤ := [1138704382246780929, 82788595999440897, 31939538026497, 65765292, 2002, 2, 2, 2]
def w18rb_69 : List ℤ := [1138704382246780929, 82948819754418177, 32187109703681, 66915947, 2064, 2, 2, 2]
def w18rb_70 : List ℤ := [1138704382246780929, 83108834666610689, 32435792543745, 68082930, 2129, 2, 2, 2]
def w18rb_71 : List ℤ := [1138704380099297281, 83268641272889345, 32685587202049, 69266415, 2195, 2, 2, 2]
def w18rb_72 : List ℤ := [1138704382246780929, 83428240110125057, 32936494235649, 70466577, 2263, 2, 2, 2]
def w18rb_73 : List ℤ := [1138704380099297281, 83587631312535553, 33188514299905, 71683594, 2333, 2, 2, 2]
def w18rb_74 : List ℤ := [1138704382246780929, 83746815685427201, 33441647984641, 72917643, 2405, 2, 2, 2]
def w18rb_75 : List ℤ := [1138704380099297281, 83905793497235457, 33695895879681, 74168905, 2479, 2, 2, 2]
def w18rb_76 : List ℤ := [1138704382246780929, 84064565284831233, 33951258542081, 75437558, 2555, 2, 2, 2]
def w18rb_77 : List ℤ := [1138704380099297281, 84223131316649985, 34207736561665, 76723785, 2633, 2, 2, 2]
def w18rb_78 : List ℤ := [1138704380099297281, 84381492532215809, 34465330495489, 78027768, 2713, 2, 2, 2]
def w18rb_79 : List ℤ := [1138704380099297281, 84539648797310977, 34724040900609, 79349692, 3, 2, 2, 2]
def w18rb_80 : List ℤ := [1138704380099297281, 84697600783024129, 34983868301313, 80689742, 3, 2, 2, 2]
def w18rb_81 : List ℤ := [1138704380099297281, 84855349160443905, 35244813451265, 82048105, 3, 2, 2, 2]
def w18rb_82 : List ℤ := [1138704382246780929, 85012894063788033, 35506876448769, 83424967, 3, 2, 2, 2]
def w18rb_83 : List ℤ := [1138704382246780929, 85170236164145153, 35770058080257, 84820518, 3, 2, 2, 2]
def w18rb_84 : List ℤ := [1138704382246780929, 85327375729950721, 36034358673409, 86234948, 3, 2, 2, 2]
def w18rb_85 : List ℤ := [1138704382246780929, 85484313566511105, 36299778949121, 87668447, 3, 2, 2, 2]
def w18rb_86 : List ℤ := [1138704382246780929, 85641049539608577, 36566319169537, 89121210, 3, 2, 2, 2]
def w18rb_87 : List ℤ := [1138704382246780929, 85797584588767233, 36833980055553, 90593429, 3, 2, 2, 2]
def w18rb_88 : List ℤ := [1138704380099297281, 85953918982422529, 37102761869313, 92085299, 3, 2, 2, 2]
def w18rb_89 : List ℤ := [1138704380099297281, 86110053257445377, 37372665200641, 93597017, 3, 2, 2, 2]
def w18rb_90 : List ℤ := [1138704382246780929, 86265987548053505, 37643690311681, 95128779, 3, 2, 2, 2]
def w18rb_91 : List ℤ := [1138704382246780929, 86421722659553281, 37915837857793, 96680785, 3, 2, 2, 2]
def w18rb_92 : List ℤ := [1138704382246780929, 86577258994597889, 38189108101121, 98253235, 3, 2, 2, 2]
def w18rb_93 : List ℤ := [1138704380099297281, 86732596553187329, 38463501500417, 99846329, 3, 2, 2, 2]
def w18rb_94 : List ℤ := [1138704382246780929, 86887736409063425, 38739018645505, 101460269, 3, 2, 2, 2]
def w18rb_95 : List ℤ := [1138704382246780929, 87042678562226177, 39015659667457, 103095260, 3, 2, 2, 2]
def w18rb_96 : List ℤ := [1138704380099297281, 87197423683764225, 39293425156097, 104751506, 3, 2, 2, 2]
def w18rb_97 : List ℤ := [1138704382246780929, 87351972042113025, 39572315373569, 106429213, 3, 2, 2, 2]
def w18rb_98 : List ℤ := [1138704382246780929, 87506324174143489, 39852330778625, 108128588, 3, 2, 2, 2]
def w18rb_99 : List ℤ := [1138704380099297281, 87660480348291073, 40133471698945, 109849841, 3, 2, 2, 2]
def w18rb_100 : List ℤ := [1138704382246780929, 87814441369862145, 40415738462209, 111593179, 3, 2, 2, 2]
def w18rb_101 : List ℤ := [1138704380099297281, 87968207373074433, 40699131461633, 113358816, 3, 2, 2, 2]
def w18rb_102 : List ℤ := [1138704380099297281, 88121778894798849, 40983651090433, 115146962, 3, 2, 2, 2]
def w18rb_103 : List ℤ := [1138704380099297281, 88275155935035393, 41269297610753, 116957832, 4, 2, 2, 2]
def w18rb_104 : List ℤ := [1138704380099297281, 88428339701743617, 41556071350273, 118791639, 4, 2, 2, 0]
def w18rb_105 : List ℤ := [1138704382246780929, 88581330060705793, 41843972702209, 120648601, 4, 2, 0, 0]
def w18rb_106 : List ℤ := [1138704380099297281, 88734127817228289, 42133001797633, 122528933, 4, 0, 0, 0]
def w18rb_107 : List ℤ := [1138704382246780929, 88886732971311105, 42423159095297, 124432856, 0, 0, 0, 0]
def w18rb_108 : List ℤ := [1138704382246780929, 89039146194042881, 42714444922881, 0, 0, 0, 0, 0]
def w18rb_109 : List ℤ := [1138704382246780929, 89191367888076801, 0, 0, 0, 0, 0, 0]
def w18rb_110 : List ℤ := [1138704382246780929, 0, 0, 0, 0, 0, 0, 0]
def w18rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w18rb_0) (.leaf w18rb_64)) (.node (.leaf w18rb_32) (.leaf w18rb_96))) (.node (.node (.leaf w18rb_16) (.leaf w18rb_80)) (.leaf w18rb_48))) (.node (.node (.node (.leaf w18rb_8) (.leaf w18rb_72)) (.node (.leaf w18rb_40) (.leaf w18rb_104))) (.node (.node (.leaf w18rb_24) (.leaf w18rb_88)) (.leaf w18rb_56)))) (.node (.node (.node (.node (.leaf w18rb_4) (.leaf w18rb_68)) (.node (.leaf w18rb_36) (.leaf w18rb_100))) (.node (.node (.leaf w18rb_20) (.leaf w18rb_84)) (.leaf w18rb_52))) (.node (.node (.node (.leaf w18rb_12) (.leaf w18rb_76)) (.node (.leaf w18rb_44) (.leaf w18rb_108))) (.node (.node (.leaf w18rb_28) (.leaf w18rb_92)) (.leaf w18rb_60))))) (.node (.node (.node (.node (.node (.leaf w18rb_2) (.leaf w18rb_66)) (.node (.leaf w18rb_34) (.leaf w18rb_98))) (.node (.node (.leaf w18rb_18) (.leaf w18rb_82)) (.leaf w18rb_50))) (.node (.node (.node (.leaf w18rb_10) (.leaf w18rb_74)) (.node (.leaf w18rb_42) (.leaf w18rb_106))) (.node (.node (.leaf w18rb_26) (.leaf w18rb_90)) (.leaf w18rb_58)))) (.node (.node (.node (.node (.leaf w18rb_6) (.leaf w18rb_70)) (.node (.leaf w18rb_38) (.leaf w18rb_102))) (.node (.node (.leaf w18rb_22) (.leaf w18rb_86)) (.leaf w18rb_54))) (.node (.node (.node (.leaf w18rb_14) (.leaf w18rb_78)) (.node (.leaf w18rb_46) (.leaf w18rb_110))) (.node (.node (.leaf w18rb_30) (.leaf w18rb_94)) (.leaf w18rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w18rb_1) (.leaf w18rb_65)) (.node (.leaf w18rb_33) (.leaf w18rb_97))) (.node (.node (.leaf w18rb_17) (.leaf w18rb_81)) (.leaf w18rb_49))) (.node (.node (.node (.leaf w18rb_9) (.leaf w18rb_73)) (.node (.leaf w18rb_41) (.leaf w18rb_105))) (.node (.node (.leaf w18rb_25) (.leaf w18rb_89)) (.leaf w18rb_57)))) (.node (.node (.node (.node (.leaf w18rb_5) (.leaf w18rb_69)) (.node (.leaf w18rb_37) (.leaf w18rb_101))) (.node (.node (.leaf w18rb_21) (.leaf w18rb_85)) (.leaf w18rb_53))) (.node (.node (.node (.leaf w18rb_13) (.leaf w18rb_77)) (.node (.leaf w18rb_45) (.leaf w18rb_109))) (.node (.node (.leaf w18rb_29) (.leaf w18rb_93)) (.leaf w18rb_61))))) (.node (.node (.node (.node (.node (.leaf w18rb_3) (.leaf w18rb_67)) (.node (.leaf w18rb_35) (.leaf w18rb_99))) (.node (.node (.leaf w18rb_19) (.leaf w18rb_83)) (.leaf w18rb_51))) (.node (.node (.node (.leaf w18rb_11) (.leaf w18rb_75)) (.node (.leaf w18rb_43) (.leaf w18rb_107))) (.node (.node (.leaf w18rb_27) (.leaf w18rb_91)) (.leaf w18rb_59)))) (.node (.node (.node (.node (.leaf w18rb_7) (.leaf w18rb_71)) (.node (.leaf w18rb_39) (.leaf w18rb_103))) (.node (.node (.leaf w18rb_23) (.leaf w18rb_87)) (.leaf w18rb_55))) (.node (.node (.node (.leaf w18rb_15) (.leaf w18rb_79)) (.leaf w18rb_47)) (.node (.node (.leaf w18rb_31) (.leaf w18rb_95)) (.leaf w18rb_63))))))
def w18cc_0 : List ℤ := [241607709625478]
def w18cc_1 : List ℤ := [225781042409019, 1576765853620]
def w18cc_2 : List ℤ := [230669102419371, 2944138268019, 3438918097]
def w18cc_3 : List ℤ := [214128429961224, 3779004340673, 3872849271, 669]
def w18cc_4 : List ℤ := [230796503217079, 1435761256886, 3325452310, 955, 0]
def w18cc_5 : List ℤ := [168188020870038, 7760954999379, 4168000003, 336, 0, 0]
def w18cc_6 : List ℤ := [225937305823630, 2561341518209, 2165042301, 2152, 0, 0, 0]
def w18cc_7 : List ℤ := [91734541319305, 495742605966, 5197042637, 488, 0, 0, 0, 0]
def w18cc_8 : List ℤ := [182466610454256, 33664493903857, 799938857, 179, 0, 0, 0, 0]
def w18cc_9 : List ℤ := [229569196290249, 7767393899460, 6695309102, 3736, 0, 0, 0, 0]
def w18cc_10 : List ℤ := [50256587417439, 17349395131443, 5083628457, 4311, 0, 0, 0, 0]
def w18cc_11 : List ℤ := [216532342737906, 12726863735424, 400657803, 6193, 0, 0, 0, 0]
def w18cc_12 : List ℤ := [217256020730085, 3229463512374, 16885015131, 803, 0, 0, 0, 0]
def w18cc_13 : List ℤ := [40758636293903, 311548319775, 3969101252, 4089, 0, 0, 0, 0]
def w18cc_14 : List ℤ := [205710250688727, 101221478218422, 340545018, 94, 0, 0, 0, 0]
def w18cc_15 : List ℤ := [216988758563506, 3579507494209, 23795009247, 5808, 0, 0, 0, 0]
def w18cc_16 : List ℤ := [172079966343660, 365922352334, 4287384500, 5636, 0, 0, 0, 0]
def w18cc_17 : List ℤ := [240443123124298, 10135155493152, 2655072330, 123, 0, 0, 0, 0]
def w18cc_18 : List ℤ := [5221056816018, 27580852583000, 10713289378, 4388, 0, 0, 0, 0]
def w18cc_19 : List ℤ := [108683692999938, 191031967193365, 179861861, 7547, 0, 0, 0, 0]
def w18cc_20 : List ℤ := [23431890939653, 212616774496, 302861339997, 824, 0, 0, 0, 0]
def w18cc_21 : List ℤ := [173130087317895, 162771069686676, 537283965, 8979, 0, 0, 0, 0]
def w18cc_22 : List ℤ := [219337098809976, 2575473694518, 47260484162, 12218, 0, 0, 0, 0]
def w18cc_23 : List ℤ := [188274389788574, 8706152509966, 5539823929, 6883, 0, 0, 0, 0]
def w18cc_24 : List ℤ := [135032029140348, 12833731581929, 3321272812, 3981, 0, 0, 0, 0]
def w18cc_25 : List ℤ := [228305058145436, 1138479092933, 2151868674, 4045, 0, 0, 0, 0]
def w18cc_26 : List ℤ := [219080958525482, 2044848814847, 7877001206, 304, 0, 0, 0, 0]
def w18cc_27 : List ℤ := [222974960213106, 5343381719390, 4345690732, 1321, 0, 0, 0, 0]
def w18cc_28 : List ℤ := [84579276314692, 454151891987, 4730658387, 1991, 0, 0, 0, 0]
def w18cc_29 : List ℤ := [224856960330445, 45025419587203, 872400560, 184, 0, 0, 0, 0]
def w18cc_30 : List ℤ := [228771865184589, 2274874790991, 13150027611, 6872, 0, 0, 0, 0]
def w18cc_31 : List ℤ := [210844598870341, 4960933542319, 4967455439, 2475, 0, 0, 0, 0]
def w18cc_32 : List ℤ := [45927313809408, 17896512932695, 4222231781, 2099, 0, 0, 0, 0]
def w18cc_33 : List ℤ := [82568523503436, 13295184730, 495215391, 6994, 0, 0, 0, 0]
def w18cc_34 : List ℤ := [144682909455975, 41720763175674, 4274946235, 1, 0, 0, 0, 0]
def w18cc_35 : List ℤ := [229516663228431, 16760467800621, 6438677873, 32971, 0, 0, 0, 0]
def w18cc_36 : List ℤ := [150277719420127, 11022461220682, 8153714545, 13146, 0, 0, 0, 0]
def w18cc_37 : List ℤ := [221546980451067, 681283853400, 2365040008, 7943, 0, 0, 0, 0]
def w18cc_38 : List ℤ := [219970693954201, 5657336938554, 7428520054, 206, 0, 0, 0, 0]
def w18cc_39 : List ℤ := [136590576177241, 11650727886325, 5020868558, 3926, 0, 0, 0, 0]
def w18cc_40 : List ℤ := [152555686543535, 79391763042, 2141210280, 5531, 0, 0, 0, 0]
def w18cc_41 : List ℤ := [230467177751294, 16043081411640, 4195787868, 24, 0, 0, 0, 0]
def w18cc_42 : List ℤ := [76268938837436, 1035776663162, 8204261154, 8890, 0, 0, 0, 0]
def w18cc_43 : List ℤ := [230048460427105, 50704928649579, 823285643, 792, 0, 0, 0, 0]
def w18cc_44 : List ℤ := [108440969174982, 14794732867361, 17322846566, 8604, 0, 0, 0, 0]
def w18cc_45 : List ℤ := [104691439992260, 28638046926926, 1456327992, 23253, 0, 0, 0, 0]
def w18cc_46 : List ℤ := [194890785653645, 309904066445, 3073904640, 7148, 0, 0, 0, 0]
def w18cc_47 : List ℤ := [181453931142838, 6474803139583, 9035129812, 161, 0, 0, 0, 0]
def w18cc_48 : List ℤ := [201092919599577, 8762512608313, 4289038351, 6625, 0, 0, 0, 0]
def w18cc_49 : List ℤ := [211650899957457, 9816874175883, 5631603498, 4558, 0, 0, 0, 0]
def w18cc_50 : List ℤ := [211576550066468, 585220734918, 5650456593, 6167, 0, 0, 0, 0]
def w18cc_51 : List ℤ := [193688061475530, 10206990674505, 5393043948, 355, 0, 0, 0, 0]
def w18cc_52 : List ℤ := [235464469965181, 1456037452250, 4624926354, 5975, 0, 0, 0, 0]
def w18cc_53 : List ℤ := [60052537766116, 17555079346428, 7344184367, 791, 0, 0, 0, 0]
def w18cc_54 : List ℤ := [69856360548935, 11173600200, 686622469, 12916, 0, 0, 0, 0]
def w18cc_55 : List ℤ := [52710962280293, 54100587001167, 3104339660, 2, 0, 0, 0, 0]
def w18cc_56 : List ℤ := [103330536132571, 117919994753375, 2989239008, 39371, 0, 0, 0, 0]
def w18cc_57 : List ℤ := [230460337666953, 3495479392242, 13077962843, 56521, 0, 0, 0, 0]
def w18cc_58 : List ℤ := [154677993319656, 10577511826712, 13766392325, 4428, 0, 0, 0, 0]
def w18cc_59 : List ℤ := [182259661481833, 10274753209625, 2978432323, 15463, 0, 0, 0, 0]
def w18cc_60 : List ℤ := [143043387289532, 146038581806, 6030401424, 4589, 0, 0, 0, 0]
def w18cc_61 : List ℤ := [229471892361094, 18971857954396, 3306335404, 117, 0, 0, 0, 0]
def w18cc_62 : List ℤ := [230691994369935, 2869337388764, 10246284979, 10265, 0, 0, 0, 0]
def w18cc_63 : List ℤ := [198718696413286, 1488106812189, 6462785465, 3223, 0, 0, 0, 0]
def w18cc_64 : List ℤ := [196709319907633, 6335789220977, 4883004183, 1066, 0, 0, 0, 0]
def w18cc_65 : List ℤ := [131470433060649, 21382975377833, 5610612668, 3950, 0, 0, 0, 0]
def w18cc_66 : List ℤ := [70132120194394, 28966103694503, 2817722043, 15523, 0, 0, 0, 0]
def w18cc_67 : List ℤ := [185095206931904, 349165480540, 1750043440, 14416, 0, 0, 0, 0]
def w18cc_68 : List ℤ := [137825985544892, 8483516003571, 14513833236, 141, 0, 0, 0, 0]
def w18cc_69 : List ℤ := [193243082057169, 19677505299129, 3258302085, 17250, 0, 0, 0, 0]
def w18cc_70 : List ℤ := [232710322399790, 7805767976794, 8207495353, 11455, 0, 0, 0, 0]
def w18cc_71 : List ℤ := [35254305382993, 20093272613353, 8311230052, 8694, 0, 0, 0, 0]
def w18cc_72 : List ℤ := [125205191041873, 77066887155, 524133652, 19490, 0, 0, 0, 0]
def w18cc_73 : List ℤ := [58897611426472, 55796742379297, 14882516583, 10, 0, 0, 0, 0]
def w18cc_74 : List ℤ := [228667196018977, 3311911748560, 2131317222, 164560, 0, 0, 0, 0]
def w18cc_75 : List ℤ := [209250618690056, 2248995695681, 27177465429, 1309, 0, 0, 0, 0]
def w18cc_76 : List ℤ := [143851655890805, 4865198737347, 5958798237, 7494, 0, 0, 0, 0]
def w18cc_77 : List ℤ := [230454855170347, 20229121314390, 3297989738, 3880, 0, 0, 0, 0]
def w18cc_78 : List ℤ := [232536698172578, 2428573444437, 11638038735, 12282, 0, 0, 0, 0]
def w18cc_79 : List ℤ := [101848090078824, 16705008948828, 7391703219, 3487, 0, 0, 0, 0]
def w18cc_80 : List ℤ := [124898549434296, 29227893157288, 1731145308, 15318, 0, 0, 0, 0]
def w18cc_81 : List ℤ := [23902229265752, 28833507925, 5721236550, 11800, 0, 0, 0, 0]
def w18cc_82 : List ℤ := [91738369637880, 174035184377204, 786422397, 35, 0, 0, 0, 0]
def w18cc_83 : List ℤ := [159041736154517, 41961562588110, 53504105276, 31664, 0, 0, 0, 0]
def w18cc_84 : List ℤ := [215155625660624, 609321740591, 10099937610, 155798, 0, 0, 0, 0]
def w18cc_85 : List ℤ := [230238071334265, 5949503911656, 9659484906, 1036, 0, 0, 0, 0]
def w18cc_86 : List ℤ := [181184149990491, 8664356720194, 8189877886, 8008, 0, 0, 0, 0]
def w18cc_87 : List ℤ := [210667862638168, 5700350698024, 4924140322, 9340, 0, 0, 0, 0]
def w18cc_88 : List ℤ := [223802278694021, 3409083614390, 8342540675, 4581, 0, 0, 0, 0]
def w18cc_89 : List ℤ := [103055128874711, 627729864595, 8099377155, 4108, 0, 0, 0, 0]
def w18cc_90 : List ℤ := [158431512380934, 34826240569964, 1927411039, 706, 0, 0, 0, 0]
def w18cc_91 : List ℤ := [230218254096978, 17346826984562, 9212075723, 17165, 0, 0, 0, 0]
def w18cc_92 : List ℤ := [140657607992240, 13169379164334, 11673165784, 28965, 0, 0, 0, 0]
def w18cc_93 : List ℤ := [136895854107750, 20220973292204, 3271359790, 21044, 0, 0, 0, 0]
def w18cc_94 : List ℤ := [212734013183248, 616961133911, 5200379562, 13777, 0, 0, 0, 0]
def w18cc_95 : List ℤ := [228998669224969, 5647127998815, 11812498339, 679, 0, 0, 0, 0]
def w18cc_96 : List ℤ := [86249853766702, 2055203840981, 8812153529, 10100, 0, 0, 0, 0]
def w18cc_97 : List ℤ := [159459794055281, 69949962956742, 1506329474, 2588, 0, 0, 0, 0]
def w18cc_98 : List ℤ := [225976342470982, 1145499650492, 13198599348, 31142, 0, 0, 0, 0]
def w18cc_99 : List ℤ := [195459771456677, 2823741496220, 11702066860, 2544, 0, 0, 0, 0]
def w18cc_100 : List ℤ := [166430288204255, 20223589762931, 6323100014, 4880, 0, 0, 0, 0]
def w18cc_101 : List ℤ := [35371512544141, 25935652685219, 5547855857, 21573, 0, 0, 0, 0]
def w18cc_102 : List ℤ := [41968235337907, 7223088838, 975268295, 27625, 0, 0, 0, 0]
def w18cc_103 : List ℤ := [203886997770306, 105836458626150, 4441626575, 2, 0, 0, 0, 0]
def w18cc_104 : List ℤ := [131694172805979, 3886829360152, 47514342733, 161522, 0, 0, 0, 0]
def w18cc_105 : List ℤ := [121243250812118, 47750220259279, 3551301804, 24856, 0, 0, 0, 0]
def w18cc_106 : List ℤ := [219844189744141, 6773240544215, 5444134781, 40794, 0, 0, 0, 0]
def w18cc_107 : List ℤ := [172431171921219, 9964204527878, 15468707104, 8342, 0, 0, 0, 0]
def w18cc_108 : List ℤ := [228045417309191, 1312171937121, 5470205569, 24529, 0, 0, 0, 0]
def w18cc_109 : List ℤ := [201105237787306, 2577593448743, 11806103071, 1415, 0, 0, 0, 0]
def w18cc_110 : List ℤ := [216282070031771, 11313089702600, 7084885412, 4776, 0, 0, 0, 0]
def w18ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w18cc_0) (.leaf w18cc_64)) (.node (.leaf w18cc_32) (.leaf w18cc_96))) (.node (.node (.leaf w18cc_16) (.leaf w18cc_80)) (.leaf w18cc_48))) (.node (.node (.node (.leaf w18cc_8) (.leaf w18cc_72)) (.node (.leaf w18cc_40) (.leaf w18cc_104))) (.node (.node (.leaf w18cc_24) (.leaf w18cc_88)) (.leaf w18cc_56)))) (.node (.node (.node (.node (.leaf w18cc_4) (.leaf w18cc_68)) (.node (.leaf w18cc_36) (.leaf w18cc_100))) (.node (.node (.leaf w18cc_20) (.leaf w18cc_84)) (.leaf w18cc_52))) (.node (.node (.node (.leaf w18cc_12) (.leaf w18cc_76)) (.node (.leaf w18cc_44) (.leaf w18cc_108))) (.node (.node (.leaf w18cc_28) (.leaf w18cc_92)) (.leaf w18cc_60))))) (.node (.node (.node (.node (.node (.leaf w18cc_2) (.leaf w18cc_66)) (.node (.leaf w18cc_34) (.leaf w18cc_98))) (.node (.node (.leaf w18cc_18) (.leaf w18cc_82)) (.leaf w18cc_50))) (.node (.node (.node (.leaf w18cc_10) (.leaf w18cc_74)) (.node (.leaf w18cc_42) (.leaf w18cc_106))) (.node (.node (.leaf w18cc_26) (.leaf w18cc_90)) (.leaf w18cc_58)))) (.node (.node (.node (.node (.leaf w18cc_6) (.leaf w18cc_70)) (.node (.leaf w18cc_38) (.leaf w18cc_102))) (.node (.node (.leaf w18cc_22) (.leaf w18cc_86)) (.leaf w18cc_54))) (.node (.node (.node (.leaf w18cc_14) (.leaf w18cc_78)) (.node (.leaf w18cc_46) (.leaf w18cc_110))) (.node (.node (.leaf w18cc_30) (.leaf w18cc_94)) (.leaf w18cc_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w18cc_1) (.leaf w18cc_65)) (.node (.leaf w18cc_33) (.leaf w18cc_97))) (.node (.node (.leaf w18cc_17) (.leaf w18cc_81)) (.leaf w18cc_49))) (.node (.node (.node (.leaf w18cc_9) (.leaf w18cc_73)) (.node (.leaf w18cc_41) (.leaf w18cc_105))) (.node (.node (.leaf w18cc_25) (.leaf w18cc_89)) (.leaf w18cc_57)))) (.node (.node (.node (.node (.leaf w18cc_5) (.leaf w18cc_69)) (.node (.leaf w18cc_37) (.leaf w18cc_101))) (.node (.node (.leaf w18cc_21) (.leaf w18cc_85)) (.leaf w18cc_53))) (.node (.node (.node (.leaf w18cc_13) (.leaf w18cc_77)) (.node (.leaf w18cc_45) (.leaf w18cc_109))) (.node (.node (.leaf w18cc_29) (.leaf w18cc_93)) (.leaf w18cc_61))))) (.node (.node (.node (.node (.node (.leaf w18cc_3) (.leaf w18cc_67)) (.node (.leaf w18cc_35) (.leaf w18cc_99))) (.node (.node (.leaf w18cc_19) (.leaf w18cc_83)) (.leaf w18cc_51))) (.node (.node (.node (.leaf w18cc_11) (.leaf w18cc_75)) (.node (.leaf w18cc_43) (.leaf w18cc_107))) (.node (.node (.leaf w18cc_27) (.leaf w18cc_91)) (.leaf w18cc_59)))) (.node (.node (.node (.node (.leaf w18cc_7) (.leaf w18cc_71)) (.node (.leaf w18cc_39) (.leaf w18cc_103))) (.node (.node (.leaf w18cc_23) (.leaf w18cc_87)) (.leaf w18cc_55))) (.node (.node (.node (.leaf w18cc_15) (.leaf w18cc_79)) (.leaf w18cc_47)) (.node (.node (.leaf w18cc_31) (.leaf w18cc_95)) (.leaf w18cc_63))))))
def w18far_0 : List ℤ := [206]
def w18far_1 : List ℤ := [204]
def w18far_2 : List ℤ := [202]
def w18far_3 : List ℤ := [200]
def w18far_4 : List ℤ := [198]
def w18far_5 : List ℤ := [196]
def w18far_6 : List ℤ := [194]
def w18far_7 : List ℤ := [192]
def w18far_8 : List ℤ := [192]
def w18far_9 : List ℤ := [192]
def w18far_10 : List ℤ := [192]
def w18far_11 : List ℤ := [192]
def w18far_12 : List ℤ := [192]
def w18far_13 : List ℤ := [192]
def w18far_14 : List ℤ := [192]
def w18far_15 : List ℤ := [192]
def w18far_16 : List ℤ := [192]
def w18far_17 : List ℤ := [192]
def w18far_18 : List ℤ := [192]
def w18far_19 : List ℤ := [192]
def w18far_20 : List ℤ := [192]
def w18far_21 : List ℤ := [192]
def w18far_22 : List ℤ := [192]
def w18far_23 : List ℤ := [192]
def w18far_24 : List ℤ := [192]
def w18far_25 : List ℤ := [192]
def w18far_26 : List ℤ := [192]
def w18far_27 : List ℤ := [192]
def w18far_28 : List ℤ := [192]
def w18far_29 : List ℤ := [192]
def w18far_30 : List ℤ := [192]
def w18far_31 : List ℤ := [192]
def w18far_32 : List ℤ := [192]
def w18far_33 : List ℤ := [192]
def w18far_34 : List ℤ := [192]
def w18far_35 : List ℤ := [192]
def w18far_36 : List ℤ := [192]
def w18far_37 : List ℤ := [192]
def w18far_38 : List ℤ := [192]
def w18far_39 : List ℤ := [192]
def w18far_40 : List ℤ := [192]
def w18far_41 : List ℤ := [192]
def w18far_42 : List ℤ := [192]
def w18far_43 : List ℤ := [192]
def w18far_44 : List ℤ := [192]
def w18far_45 : List ℤ := [192]
def w18far_46 : List ℤ := [192]
def w18far_47 : List ℤ := [192]
def w18far_48 : List ℤ := [192]
def w18far_49 : List ℤ := [192]
def w18far_50 : List ℤ := [192]
def w18far_51 : List ℤ := [192]
def w18far_52 : List ℤ := [192]
def w18far_53 : List ℤ := [192]
def w18far_54 : List ℤ := [192]
def w18far_55 : List ℤ := [192]
def w18far_56 : List ℤ := [192]
def w18far_57 : List ℤ := [192]
def w18far_58 : List ℤ := [192]
def w18far_59 : List ℤ := [192]
def w18far_60 : List ℤ := [192]
def w18far_61 : List ℤ := [192]
def w18far_62 : List ℤ := [192]
def w18far_63 : List ℤ := [192]
def w18far_64 : List ℤ := [192]
def w18far_65 : List ℤ := [192]
def w18far_66 : List ℤ := [192]
def w18far_67 : List ℤ := [192]
def w18far_68 : List ℤ := [192]
def w18far_69 : List ℤ := [192]
def w18far_70 : List ℤ := [192]
def w18far_71 : List ℤ := [192]
def w18far_72 : List ℤ := [192]
def w18far_73 : List ℤ := [192]
def w18far_74 : List ℤ := [192]
def w18far_75 : List ℤ := [192]
def w18far_76 : List ℤ := [192]
def w18far_77 : List ℤ := [192]
def w18far_78 : List ℤ := [192]
def w18far_79 : List ℤ := [192]
def w18far_80 : List ℤ := [192]
def w18far_81 : List ℤ := [192]
def w18far_82 : List ℤ := [192]
def w18far_83 : List ℤ := [192]
def w18far_84 : List ℤ := [192]
def w18far_85 : List ℤ := [192]
def w18far_86 : List ℤ := [192]
def w18far_87 : List ℤ := [192]
def w18far_88 : List ℤ := [192]
def w18far_89 : List ℤ := [192]
def w18far_90 : List ℤ := [192]
def w18far_91 : List ℤ := [192]
def w18far_92 : List ℤ := [192]
def w18far_93 : List ℤ := [192]
def w18far_94 : List ℤ := [192]
def w18far_95 : List ℤ := [192]
def w18far_96 : List ℤ := [192]
def w18far_97 : List ℤ := [192]
def w18far_98 : List ℤ := [192]
def w18far_99 : List ℤ := [192]
def w18far_100 : List ℤ := [192]
def w18far_101 : List ℤ := [192]
def w18far_102 : List ℤ := [192]
def w18far_103 : List ℤ := [192]
def w18far_104 : List ℤ := [194]
def w18far_105 : List ℤ := [196]
def w18far_106 : List ℤ := [198]
def w18far_107 : List ℤ := [200]
def w18far_108 : List ℤ := [202]
def w18far_109 : List ℤ := [204]
def w18far_110 : List ℤ := [206]
def w18farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w18far_0) (.leaf w18far_64)) (.node (.leaf w18far_32) (.leaf w18far_96))) (.node (.node (.leaf w18far_16) (.leaf w18far_80)) (.leaf w18far_48))) (.node (.node (.node (.leaf w18far_8) (.leaf w18far_72)) (.node (.leaf w18far_40) (.leaf w18far_104))) (.node (.node (.leaf w18far_24) (.leaf w18far_88)) (.leaf w18far_56)))) (.node (.node (.node (.node (.leaf w18far_4) (.leaf w18far_68)) (.node (.leaf w18far_36) (.leaf w18far_100))) (.node (.node (.leaf w18far_20) (.leaf w18far_84)) (.leaf w18far_52))) (.node (.node (.node (.leaf w18far_12) (.leaf w18far_76)) (.node (.leaf w18far_44) (.leaf w18far_108))) (.node (.node (.leaf w18far_28) (.leaf w18far_92)) (.leaf w18far_60))))) (.node (.node (.node (.node (.node (.leaf w18far_2) (.leaf w18far_66)) (.node (.leaf w18far_34) (.leaf w18far_98))) (.node (.node (.leaf w18far_18) (.leaf w18far_82)) (.leaf w18far_50))) (.node (.node (.node (.leaf w18far_10) (.leaf w18far_74)) (.node (.leaf w18far_42) (.leaf w18far_106))) (.node (.node (.leaf w18far_26) (.leaf w18far_90)) (.leaf w18far_58)))) (.node (.node (.node (.node (.leaf w18far_6) (.leaf w18far_70)) (.node (.leaf w18far_38) (.leaf w18far_102))) (.node (.node (.leaf w18far_22) (.leaf w18far_86)) (.leaf w18far_54))) (.node (.node (.node (.leaf w18far_14) (.leaf w18far_78)) (.node (.leaf w18far_46) (.leaf w18far_110))) (.node (.node (.leaf w18far_30) (.leaf w18far_94)) (.leaf w18far_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w18far_1) (.leaf w18far_65)) (.node (.leaf w18far_33) (.leaf w18far_97))) (.node (.node (.leaf w18far_17) (.leaf w18far_81)) (.leaf w18far_49))) (.node (.node (.node (.leaf w18far_9) (.leaf w18far_73)) (.node (.leaf w18far_41) (.leaf w18far_105))) (.node (.node (.leaf w18far_25) (.leaf w18far_89)) (.leaf w18far_57)))) (.node (.node (.node (.node (.leaf w18far_5) (.leaf w18far_69)) (.node (.leaf w18far_37) (.leaf w18far_101))) (.node (.node (.leaf w18far_21) (.leaf w18far_85)) (.leaf w18far_53))) (.node (.node (.node (.leaf w18far_13) (.leaf w18far_77)) (.node (.leaf w18far_45) (.leaf w18far_109))) (.node (.node (.leaf w18far_29) (.leaf w18far_93)) (.leaf w18far_61))))) (.node (.node (.node (.node (.node (.leaf w18far_3) (.leaf w18far_67)) (.node (.leaf w18far_35) (.leaf w18far_99))) (.node (.node (.leaf w18far_19) (.leaf w18far_83)) (.leaf w18far_51))) (.node (.node (.node (.leaf w18far_11) (.leaf w18far_75)) (.node (.leaf w18far_43) (.leaf w18far_107))) (.node (.node (.leaf w18far_27) (.leaf w18far_91)) (.leaf w18far_59)))) (.node (.node (.node (.node (.leaf w18far_7) (.leaf w18far_71)) (.node (.leaf w18far_39) (.leaf w18far_103))) (.node (.node (.leaf w18far_23) (.leaf w18far_87)) (.leaf w18far_55))) (.node (.node (.node (.leaf w18far_15) (.leaf w18far_79)) (.leaf w18far_47)) (.node (.node (.leaf w18far_31) (.leaf w18far_95)) (.leaf w18far_63))))))
def w18Sigma : ℤ := 90353010896597586678415
def w18Mu : ℤ := 9933994855428752457044
def w18C (k i : ℕ) : ℤ := w18ccT.get2 i (i - k)
def w18Wt : List ℕ := [152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 256, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152, 152]
def w18wt (i : ℕ) : ℕ := w18Wt.getD i 1
theorem w18_check : gramBandCheck 111 (64 + 2 * 8) 48 8 8 (scaleBand w18wt w18mbT.get2)
    (scaleBand w18wt w18rbT.get2) (scaleFar w18wt 256 (fun i => w18farT.get2 i 0)) w18Sigma w18C w18Mu = true := by decide +kernel
theorem w18_wt : ∀ i < 111, 0 < w18wt i ∧ w18wt i ≤ 256 := by decide +kernel
theorem w18_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 111, ∀ j < 111, near 8 i j → |W i j - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 111, ∑ j ∈ (range 111).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w18farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w18Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 111, x i ^ 2 ≤ qform 111 W x :=
  gramBand_scaled w18wt 256 (fun i hi => (w18_wt i hi).1) (fun i hi => (w18_wt i hi).2) (by decide)
    (by decide) (by decide) w18_check W hWs hnear hfar x

/-- The centres of the wheels, window by window (`N / 2^60`, the published doubles). -/
def ctrNums_0 : List ℤ := [15859880826855706624, 23644046333414318080, 29307532654698663936, 34234944643923410944, 38729610328258756608, 42926953657092194304, 46902438044351004672, 50703515915718672384]
def ctrNums_1 : List ℤ := [57902380884411555840, 61340658458709901312, 64690657721807921152, 67962980141427425280]
def ctrNums_2 : List ℤ := [74307379478949478400, 77392411191055155200, 80426284569242435584, 83413266305989492736]
def ctrNums_3 : List ℤ := [89260819259489288192, 92127417221417205760, 94959324510637735936, 97758754357575319552, 100527685477282430976]
def ctrNums_4 : List ℤ := [105980990611689275392, 108668424751843065856, 111331522561219198976, 113971493603948675072, 116589446375279067136, 119186399903918587904, 121763293685002567680, 124320996229283184640]
def ctrNums_5 : List ℤ := [129381990129101930496, 131886725446183518208, 134375167974106202112, 136847924963756949504, 139305565170798624768, 141748622239253577728]
def ctrNums_6 : List ℤ := [146592963699173392384, 148995165303801151488, 151384622745572409344, 153761733308448571392, 156126873081351962624, 158480398533514100736, 160822647941241405440, 163153942682951286784, 165474588417111982080, 167784876155830861824, 170085083245223510016, 172375474262314909696, 174656301837037469696, 176927807406868168704, 179190221910762455040, 181443766428276588544, 183688652769104396288, 185925084017672650752, 188153255036933472256, 190373352935046709248, 192585557498256457728, 194790041592921849856]
def ctrNums_7 : List ℤ := [199176507459890577408, 201358803603239993344, 203534008647241662464, 205702265981596991488, 207863713972283113472, 210018486209051623424]
def ctrNums_8 : List ℤ := [214308515275704041472, 216444017420104499200, 218573334835623428096, 220696580436927512576, 222813863558056312832, 224925290112373293056, 227030962743362093056, 229130980966902923264, 231225441305613500416, 233314437415792181248, 235398060207457304576, 237476397957938839552, 239549536419443343360, 241617558920979873792, 243680546465006649344, 245738577819130429440, 247791729603166339072, 249840076371843481600, 251883690693421301760, 253922643224461934592, 255957002780987817984, 257986836406236577792, 260012209435211005952, 262033185556209270784, 264049826869506211840, 266062193943347101696, 268070345867403132928, 270074340303828746240, 272074233536052133888, 274070080515420815360, 276061934905817563136, 278049849126354157568, 280033874392243470336, 282014060753945034752]
def ctrNums_9 : List ℤ := [285963111366347161600, 287932070224074276864, 289897379459218997248, 291859083831148347392, 293817227137706557440, 295771852244484620288, 297723001112942739456, 299670714827439472640]
def ctrNums_10 : List ℤ := [303555996901418729472, 305493643273097838592, 307428010562408808448, 309359135838873976832, 311287055436853936128, 313211804976228925440, 315133419382329835520, 317051932905153232896, 318967379137890353152, 320879791034801192960, 322789200928461553664]
def ctrNums_11 : List ℤ := [326599141027215048704, 328499732936005779456, 330397446279455834112, 332292310520275795968, 334184354591215976448, 336073606908603400192, 337960095385434652672, 339843847444038680576]
def ctrNums_12 : List ℤ := [343603249615664316416, 345478952228320968704, 347352023444612513792, 349222488409650757632, 351090371845772541952, 352955698062642905088, 354818490967045963776, 356678774072376164352, 358536570507840585728, 360391903027383631872, 362244794018343813120, 364095265509852446720, 365943339180984238080, 367789036368668065792, 369632378075366883328, 371473384976535126016, 373312077427860963328, 375148475472301981696, 376982598846920065024, 378814466989523861504, 380644099045124669440, 382471513872212295680, 384296730048857243648, 386119765878644736000, 387940639396446863360, 389759368374037184512, 391575970325554528256, 393390462512819077120, 395202861950507941888, 397013185411192324096, 398821449430242689024, 400627670310604832768, 402431864127452610560, 404234046732719226880, 406034233759512199168, 407832440626415927296, 409628682541684162560, 411422974507327225856, 413215331323095810048, 415005767590365888512, 416794297715926237184, 418580935915673878528, 420365696218216857600, 422148592468390969344, 423929638330689388544, 425708847292610772992, 427486232667926298624, 429261807599868379136, 431035585064244871168, 432807577872478175232, 434577798674574213120, 436346259962020954112, 438112974070620618752, 439877953183255756800, 441641209332591624192, 443402754403717218304, 445162600136725757952, 446920758129237426176, 448677239838864375808]
def ctrNums_13 : List ℤ := [453936739796682801152, 455686628233978249216, 457434895658842587136, 459181552737627275264, 460926610012469329920, 462670077903355183104, 464411966710139584512, 466152286614521511936, 467891047681977810944, 469628259863656398848, 471363932998228639744, 473098076813703708672, 474830700929204486144, 476561814856706949120, 478291428002743189504]
def ctrNums_14 : List ℤ := [483471355270509887488, 485195057304798167040, 486917304065829371904, 488638104361336766464, 490357466904597889024, 492075400315880800256, 493791913123861495808, 495507013767013138432, 497220710594968027136, 498933011869853220864, 500643925767599816704, 502353460379226931200, 504061623712100974592, 505768423691170676736, 507473868160178388992, 509177964882848579584, 510880721544053456896, 512582145750956834816]
def ctrNums_15 : List ℤ := [517678498575290728448, 519374667521299316736, 521069540921753468928, 522763125940415365120, 524455429670770180096, 526146459137010696192, 527836221295004286976, 529524723033242730496, 531211971173774262272, 532897972473119440896, 534582733623170433024, 536266261252074373120, 537948561925100863488, 539629642145494728704, 541309508355312844800, 542988166936247402496, 544665624210433769472, 546341886441245179904, 548016959834073268224, 549690850537095102464, 551363564642027241472, 553035108184866816000, 554705487146620026880, 556374707454018453504, 558042774980222713856, 559709695545514917888, 561375474917979324416, 563040118814171398144, 564703632899775987712, 566366022790254559232, 568027294051481550848, 569687452200370831360, 571346502705490952192, 573004450987671420928, 574661302420598292480, 576317062331400585216, 577971736001226866688, 579625328665813188608, 581277845516041191424, 582929291698487689216, 584579672315965603840, 586228992428056117248, 587877257051632566272, 589524471161375817728, 591170639690282303488, 592815767530163142656, 594459859532135923712, 596102920507109539840, 597744955226260242432, 599385968421501665280, 601025964785946066944, 602664948974360985600, 604302925603615932416, 605939899253124497408]
def ctrNums_16 : List ℤ := [610844847564555026432, 612477854355176554496, 614109880516270620672, 615740930411420188672, 617371008369661706240, 619000118685877010432, 620628265621178810368, 622255453403290796032, 623881686226921586688, 625506968254134222848, 627131303614709366784, 628754696406504046592, 630377150695804108800, 631998670517673394176, 633619259876296097792, 635238922745314803712, 636857663068165111808, 638475484758402662400, 640092391700028719104, 641708387747808411648, 643323476727586750464, 644937662436598743040, 646550948643775578112, 648163339090046877696, 649774837488638230528, 651385447525365579776, 652995172858923974656, 654604017121173831680, 656211983917422608384, 657819076826702807040, 659425299402046177280, 661030655170753855488, 662635147634663489536, 664238780270412300288, 665841556529696866304, 667443479839529500672, 669044553602490302464, 670644781196977504256, 672244165977452838912, 673842711274685202432, 675440420395989073920, 677037296625462542336, 678633343224219435008, 680228563430620528640, 681822960460500566016, 683416537507392651264, 685009297742749761536, 686601244316163375104, 688192380355580002304, 689782708967512997888, 691372233237253718016, 692960956229079269376, 694548880986457374720, 696136010532248485888, 697722347868906061824, 699307895978673700864, 700892657823780175872, 702476636346631847936, 704059834470002458624, 705642255097221349376, 707223901112357879808, 708804775380405452800, 710384880747461738496, 711964220040907325440, 713542796069582012416, 715120611623959265280, 716697669476317921280, 718273972380912713728, 719849523074141519872, 721424324274711560192, 722998378683803631616, 724571688985233326080, 726144257845611724800, 727716087914502553600, 729287181824579600384, 730857542191779676160, 732427171615455838208, 733996072678528385024]
def ctrNums_17 : List ℤ := [738698431289938804736, 740264444416306053120, 741829741855321489408, 743394326094372143104, 744958199605418131456, 746521364845129629696, 748083824255022923776, 749645580261593448448]
def ctrNums_18 : List ℤ := [754326651903796445184, 755885618266235207680, 757443893137110466560, 759001478855525924864, 760558377746461097984, 762114592120893341696, 763670124275919093760, 765224976494873411584, 766779151047447805952, 768332650189807419392, 769885476164706762752, 771437631201603223552, 772989117516771229696, 774539937313413136384, 776090092781769719808, 777639586099230539776, 779188419430440894464, 780736594927409168384, 782284114729613131776, 783830980964103749632, 785377195745608990720, 786922761176636588032, 788467679347574702080, 790011952336792453120, 791555582210739011584, 793098571024041508864, 794640920819601768448, 796182633628693168128, 797723711471054225408, 799264156354984148992, 800803970277434195968, 802343155224100470784, 803881713169515020288, 805419646077135224832, 806956955899433582592, 808493644577985134592, 810029714043555545088, 811565166216186691584, 813100003005282123776, 814634226309692391424, 816167838017797750784, 817700840007591526400, 819233234146762031104, 820765022292773306368, 822296206292945731584, 823826787984535584768, 825356769194813423616, 826886151741142073344, 828414937431053697024, 829943128062325686272, 831470725423057338368, 832997731291742863360, 834524147437347274752, 836049975619377692672, 837575217587957923840, 839099875083898585088, 840623949838768930816, 842147443574967631872, 843670358005791064064, 845192694835504218112, 846714455759407677440, 848235642463905382400, 849756256626572001280, 851276299916219514880, 852795773992961835008, 854314680508281126912, 855833021105091248128, 857350797417801842688, 858868011072381911040, 860384663686421676032, 861900756869194842112, 863416292221720199168, 864931271336822177792, 866445695799190749184, 867959567185441456128, 869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800, 875520682598644449280, 877031268192307642368, 878541311524963483648, 880050814110709972992, 881559777456082386944, 883068203060107149312, 884576092414355963904, 886083447002998767616, 887590268302856552448, 889096557783453532160, 890602316907068522496, 892107547128787107840, 893612249896551317504, 895116426651211137024, 896620078826573529088, 898123207849451978752, 899625815139715645440, 901127902110337859584, 902629470167444226048, 904130520710360203264, 905631055131658027008, 907131074817204027392, 908630581146204504064, 910129575491252256768, 911628059218371149824, 913126033687062511616, 914623500250348519424, 916120460254817812480, 917616915040668352512, 919112865941751332864, 920608314285614825472, 922103261393545592832]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12, ctrNums_13, ctrNums_14, ctrNums_15, ctrNums_16, ctrNums_17, ctrNums_18]
def sizes : List ℕ := [8, 4, 4, 5, 8, 6, 22, 6, 34, 8, 11, 8, 59, 15, 18, 54, 78, 8, 111]
def nw (w : Fin 19) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (468374361246531584 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 34, 32942, 5338962, 594622604, 6911822509, 869283301426, 2265121056590, 56559627198195, 100273690706850, 194924005819339, 302266014063164, 302266014006550, 159753942, 426646106, 3812700221, 35379304241, 44470219059, 44470219052]
noncomputable def r (w : Fin 19) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 19 → ℝ := ![(w0Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w1Mu : ℝ) / 2 ^ 64, (w2Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w3Mu : ℝ) / 2 ^ 64, (w4Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ 64, (w10Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w11Mu : ℝ) / 2 ^ 64, (w12Mu : ℝ) / 2 ^ 64, (w13Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w14Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w15Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w17Mu : ℝ) / 2 ^ 64, (w18Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 276133269815698

noncomputable def mbT : Fin 19 → RowTree := ![w0mbT, w1mbT, w2mbT, w3mbT, w4mbT, w5mbT, w6mbT, w7mbT, w8mbT, w9mbT, w10mbT, w11mbT, w12mbT, w13mbT, w14mbT, w15mbT, w16mbT, w17mbT, w18mbT]
noncomputable def rbT : Fin 19 → RowTree := ![w0rbT, w1rbT, w2rbT, w3rbT, w4rbT, w5rbT, w6rbT, w7rbT, w8rbT, w9rbT, w10rbT, w11rbT, w12rbT, w13rbT, w14rbT, w15rbT, w16rbT, w17rbT, w18rbT]
noncomputable def farT : Fin 19 → RowTree := ![w0farT, w1farT, w2farT, w3farT, w4farT, w5farT, w6farT, w7farT, w8farT, w9farT, w10farT, w11farT, w12farT, w13farT, w14farT, w15farT, w16farT, w17farT, w18farT]

theorem loc0 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 0 i) (ctrW 0 j) - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 0 i) (ctrW 0 j)| ≤
      (w0farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 0 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 0 i) (ctrW 0 j) * x i * x j :=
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
    (hW : ∀ i < 5, ∀ j < 5, near 8 i j → |wheelForm Z S0 (ctrW 3 i) (ctrW 3 j) - (symm (bandUp 8 w3mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w3rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 5, ∑ j ∈ (range 5).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 3 i) (ctrW 3 j)| ≤
      (w3farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 5 → ℝ) :
    μw 3 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wheelForm Z S0 (ctrW 3 i) (ctrW 3 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 3 i) (ctrW 3 j)) (fun _ _ => rfl) _
    (w3_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc4 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 4 i) (ctrW 4 j) - (symm (bandUp 8 w4mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w4rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 4 i) (ctrW 4 j)| ≤
      (w4farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 4 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 4 i) (ctrW 4 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 4 i) (ctrW 4 j)) (fun _ _ => rfl) _
    (w4_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc5 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 6, ∀ j < 6, near 8 i j → |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) - (symm (bandUp 8 w5mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w5rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 6, ∑ j ∈ (range 6).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)| ≤
      (w5farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 6 → ℝ) :
    μw 5 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, wheelForm Z S0 (ctrW 5 i) (ctrW 5 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 5 i) (ctrW 5 j)) (fun _ _ => rfl) _
    (w5_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc6 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 22, ∀ j < 22, near 8 i j → |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) - (symm (bandUp 8 w6mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w6rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 22, ∑ j ∈ (range 22).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 6 i) (ctrW 6 j)| ≤
      (w6farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 22 → ℝ) :
    μw 6 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 22, ∑ j : Fin 22, wheelForm Z S0 (ctrW 6 i) (ctrW 6 j) * x i * x j :=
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
    (hW : ∀ i < 34, ∀ j < 34, near 8 i j → |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) - (symm (bandUp 8 w8mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w8rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 34, ∑ j ∈ (range 34).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)| ≤
      (w8farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 34 → ℝ) :
    μw 8 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 34, ∑ j : Fin 34, wheelForm Z S0 (ctrW 8 i) (ctrW 8 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 8 i) (ctrW 8 j)) (fun _ _ => rfl) _
    (w8_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc9 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 9 i) (ctrW 9 j) - (symm (bandUp 8 w9mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w9rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 9 i) (ctrW 9 j)| ≤
      (w9farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 9 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 9 i) (ctrW 9 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 9 i) (ctrW 9 j)) (fun _ _ => rfl) _
    (w9_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc10 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 11, ∀ j < 11, near 8 i j → |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 11, ∑ j ∈ (range 11).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)| ≤
      (w10farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 11 → ℝ) :
    μw 10 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 11, ∑ j : Fin 11, wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)) (fun _ _ => rfl) _
    (w10_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc11 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 8, ∀ j < 8, near 8 i j → |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) - (symm (bandUp 8 w11mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w11rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)| ≤
      (w11farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 8 → ℝ) :
    μw 11 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 8, ∑ j : Fin 8, wheelForm Z S0 (ctrW 11 i) (ctrW 11 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 11 i) (ctrW 11 j)) (fun _ _ => rfl) _
    (w11_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc12 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 59, ∀ j < 59, near 8 i j → |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 59, ∑ j ∈ (range 59).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)| ≤
      (w12farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 59 → ℝ) :
    μw 12 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 59, ∑ j : Fin 59, wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)) (fun _ _ => rfl) _
    (w12_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc13 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 15, ∀ j < 15, near 8 i j → |wheelForm Z S0 (ctrW 13 i) (ctrW 13 j) - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 15, ∑ j ∈ (range 15).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 13 i) (ctrW 13 j)| ≤
      (w13farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 15 → ℝ) :
    μw 13 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 15, ∑ j : Fin 15, wheelForm Z S0 (ctrW 13 i) (ctrW 13 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 13 i) (ctrW 13 j)) (fun _ _ => rfl) _
    (w13_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc14 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 18, ∀ j < 18, near 8 i j → |wheelForm Z S0 (ctrW 14 i) (ctrW 14 j) - (symm (bandUp 8 w14mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w14rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 18, ∑ j ∈ (range 18).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 14 i) (ctrW 14 j)| ≤
      (w14farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 18 → ℝ) :
    μw 14 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 18, ∑ j : Fin 18, wheelForm Z S0 (ctrW 14 i) (ctrW 14 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 14 i) (ctrW 14 j)) (fun _ _ => rfl) _
    (w14_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc15 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 54, ∀ j < 54, near 8 i j → |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 54, ∑ j ∈ (range 54).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)| ≤
      (w15farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 54 → ℝ) :
    μw 15 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 54, ∑ j : Fin 54, wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)) (fun _ _ => rfl) _
    (w15_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc16 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 78, ∀ j < 78, near 8 i j → |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 78, ∑ j ∈ (range 78).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)| ≤
      (w16farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 78 → ℝ) :
    μw 16 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 78, ∑ j : Fin 78, wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) * x i * x j :=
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
    (hW : ∀ i < 111, ∀ j < 111, near 8 i j → |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 111, ∑ j ∈ (range 111).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)| ≤
      (w18farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 111 → ℝ) :
    μw 18 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 111, ∑ j : Fin 111, wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)) (fun _ _ => rfl) _
    (w18_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem gap : ∀ w : Fin 19, (mucNum : ℝ) / 2 ^ 64 ≤ μw w - r w := by
  intro w; fin_cases w <;> norm_num [μw, r, rNums, mucNum, w0Mu, w1Mu, w2Mu, w3Mu, w4Mu, w5Mu, w6Mu, w7Mu, w8Mu, w9Mu, w10Mu, w11Mu, w12Mu, w13Mu, w14Mu, w15Mu, w16Mu, w17Mu, w18Mu]

theorem mbT_0 : mbT (⟨0, by decide⟩ : Fin 19) = w0mbT := rfl
theorem rbT_0 : rbT (⟨0, by decide⟩ : Fin 19) = w0rbT := rfl
theorem farT_0 : farT (⟨0, by decide⟩ : Fin 19) = w0farT := rfl
theorem mbT_1 : mbT (⟨1, by decide⟩ : Fin 19) = w1mbT := rfl
theorem rbT_1 : rbT (⟨1, by decide⟩ : Fin 19) = w1rbT := rfl
theorem farT_1 : farT (⟨1, by decide⟩ : Fin 19) = w1farT := rfl
theorem mbT_2 : mbT (⟨2, by decide⟩ : Fin 19) = w2mbT := rfl
theorem rbT_2 : rbT (⟨2, by decide⟩ : Fin 19) = w2rbT := rfl
theorem farT_2 : farT (⟨2, by decide⟩ : Fin 19) = w2farT := rfl
theorem mbT_3 : mbT (⟨3, by decide⟩ : Fin 19) = w3mbT := rfl
theorem rbT_3 : rbT (⟨3, by decide⟩ : Fin 19) = w3rbT := rfl
theorem farT_3 : farT (⟨3, by decide⟩ : Fin 19) = w3farT := rfl
theorem mbT_4 : mbT (⟨4, by decide⟩ : Fin 19) = w4mbT := rfl
theorem rbT_4 : rbT (⟨4, by decide⟩ : Fin 19) = w4rbT := rfl
theorem farT_4 : farT (⟨4, by decide⟩ : Fin 19) = w4farT := rfl
theorem mbT_5 : mbT (⟨5, by decide⟩ : Fin 19) = w5mbT := rfl
theorem rbT_5 : rbT (⟨5, by decide⟩ : Fin 19) = w5rbT := rfl
theorem farT_5 : farT (⟨5, by decide⟩ : Fin 19) = w5farT := rfl
theorem mbT_6 : mbT (⟨6, by decide⟩ : Fin 19) = w6mbT := rfl
theorem rbT_6 : rbT (⟨6, by decide⟩ : Fin 19) = w6rbT := rfl
theorem farT_6 : farT (⟨6, by decide⟩ : Fin 19) = w6farT := rfl
theorem mbT_7 : mbT (⟨7, by decide⟩ : Fin 19) = w7mbT := rfl
theorem rbT_7 : rbT (⟨7, by decide⟩ : Fin 19) = w7rbT := rfl
theorem farT_7 : farT (⟨7, by decide⟩ : Fin 19) = w7farT := rfl
theorem mbT_8 : mbT (⟨8, by decide⟩ : Fin 19) = w8mbT := rfl
theorem rbT_8 : rbT (⟨8, by decide⟩ : Fin 19) = w8rbT := rfl
theorem farT_8 : farT (⟨8, by decide⟩ : Fin 19) = w8farT := rfl
theorem mbT_9 : mbT (⟨9, by decide⟩ : Fin 19) = w9mbT := rfl
theorem rbT_9 : rbT (⟨9, by decide⟩ : Fin 19) = w9rbT := rfl
theorem farT_9 : farT (⟨9, by decide⟩ : Fin 19) = w9farT := rfl
theorem mbT_10 : mbT (⟨10, by decide⟩ : Fin 19) = w10mbT := rfl
theorem rbT_10 : rbT (⟨10, by decide⟩ : Fin 19) = w10rbT := rfl
theorem farT_10 : farT (⟨10, by decide⟩ : Fin 19) = w10farT := rfl
theorem mbT_11 : mbT (⟨11, by decide⟩ : Fin 19) = w11mbT := rfl
theorem rbT_11 : rbT (⟨11, by decide⟩ : Fin 19) = w11rbT := rfl
theorem farT_11 : farT (⟨11, by decide⟩ : Fin 19) = w11farT := rfl
theorem mbT_12 : mbT (⟨12, by decide⟩ : Fin 19) = w12mbT := rfl
theorem rbT_12 : rbT (⟨12, by decide⟩ : Fin 19) = w12rbT := rfl
theorem farT_12 : farT (⟨12, by decide⟩ : Fin 19) = w12farT := rfl
theorem mbT_13 : mbT (⟨13, by decide⟩ : Fin 19) = w13mbT := rfl
theorem rbT_13 : rbT (⟨13, by decide⟩ : Fin 19) = w13rbT := rfl
theorem farT_13 : farT (⟨13, by decide⟩ : Fin 19) = w13farT := rfl
theorem mbT_14 : mbT (⟨14, by decide⟩ : Fin 19) = w14mbT := rfl
theorem rbT_14 : rbT (⟨14, by decide⟩ : Fin 19) = w14rbT := rfl
theorem farT_14 : farT (⟨14, by decide⟩ : Fin 19) = w14farT := rfl
theorem mbT_15 : mbT (⟨15, by decide⟩ : Fin 19) = w15mbT := rfl
theorem rbT_15 : rbT (⟨15, by decide⟩ : Fin 19) = w15rbT := rfl
theorem farT_15 : farT (⟨15, by decide⟩ : Fin 19) = w15farT := rfl
theorem mbT_16 : mbT (⟨16, by decide⟩ : Fin 19) = w16mbT := rfl
theorem rbT_16 : rbT (⟨16, by decide⟩ : Fin 19) = w16rbT := rfl
theorem farT_16 : farT (⟨16, by decide⟩ : Fin 19) = w16farT := rfl
theorem mbT_17 : mbT (⟨17, by decide⟩ : Fin 19) = w17mbT := rfl
theorem rbT_17 : rbT (⟨17, by decide⟩ : Fin 19) = w17rbT := rfl
theorem farT_17 : farT (⟨17, by decide⟩ : Fin 19) = w17farT := rfl
theorem mbT_18 : mbT (⟨18, by decide⟩ : Fin 19) = w18mbT := rfl
theorem rbT_18 : rbT (⟨18, by decide⟩ : Fin 19) = w18rbT := rfl
theorem farT_18 : farT (⟨18, by decide⟩ : Fin 19) = w18farT := rfl

attribute [local irreducible] Topimatic.GramCertificate.wheelForm Topimatic.GramCertificate.RowTree.get2
  Topimatic.GramCertificate.symm Topimatic.GramCertificate.bandUp Topimatic.GramCertificate.near ctrW S0

/-- **§ 7.4, S = 0.40625, X = 10000000: `W ⪰ μ_c I` on the 467 wheels**, under the boxes of the windows
and the cross row sums. Each window is certified by T12; the gluing is `windows_by_margin` (T12_15). -/
theorem margin_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ w : Fin 19, ∀ i < nw w, ∀ j < nw w, near 8 i j →
      |wheelForm Z S0 (ctrW w i) (ctrW w j) - (symm (bandUp 8 (mbT w).get2) i j : ℝ) / 2 ^ 64| ≤
        |(symm (bandUp 8 (rbT w).get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ w : Fin 19, ∀ i < nw w, ∑ j ∈ (range (nw w)).filter (fun j => ¬ near 8 i j),
      |wheelForm Z S0 (ctrW w i) (ctrW w j)| ≤ ((farT w).get2 i 0 : ℝ) / 2 ^ 64)
    (hr : ∀ p : (Σ w, Fin (nw w)), ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1),
      |wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2)| ≤ r p.1)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    (mucNum : ℝ) / 2 ^ 64 * ∑ p, x p ^ 2 ≤
      ∑ p : (Σ w, Fin (nw w)), ∑ q : (Σ w, Fin (nw w)), wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2) * x p * x q := by
  refine gram_windows_by_margin nw (fun p q => wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2))
    (fun p q => wheelForm_symm Z _ _ _) μw r _ ?_ hr gap x
  intro w; fin_cases w
  · have hWw := hW (⟨0, by decide⟩ : Fin 19)
    have hFw := hF (⟨0, by decide⟩ : Fin 19)
    simp only [mbT_0, rbT_0] at hWw
    simp only [farT_0] at hFw
    exact loc0 Z hWw hFw
  · have hWw := hW (⟨1, by decide⟩ : Fin 19)
    have hFw := hF (⟨1, by decide⟩ : Fin 19)
    simp only [mbT_1, rbT_1] at hWw
    simp only [farT_1] at hFw
    exact loc1 Z hWw hFw
  · have hWw := hW (⟨2, by decide⟩ : Fin 19)
    have hFw := hF (⟨2, by decide⟩ : Fin 19)
    simp only [mbT_2, rbT_2] at hWw
    simp only [farT_2] at hFw
    exact loc2 Z hWw hFw
  · have hWw := hW (⟨3, by decide⟩ : Fin 19)
    have hFw := hF (⟨3, by decide⟩ : Fin 19)
    simp only [mbT_3, rbT_3] at hWw
    simp only [farT_3] at hFw
    exact loc3 Z hWw hFw
  · have hWw := hW (⟨4, by decide⟩ : Fin 19)
    have hFw := hF (⟨4, by decide⟩ : Fin 19)
    simp only [mbT_4, rbT_4] at hWw
    simp only [farT_4] at hFw
    exact loc4 Z hWw hFw
  · have hWw := hW (⟨5, by decide⟩ : Fin 19)
    have hFw := hF (⟨5, by decide⟩ : Fin 19)
    simp only [mbT_5, rbT_5] at hWw
    simp only [farT_5] at hFw
    exact loc5 Z hWw hFw
  · have hWw := hW (⟨6, by decide⟩ : Fin 19)
    have hFw := hF (⟨6, by decide⟩ : Fin 19)
    simp only [mbT_6, rbT_6] at hWw
    simp only [farT_6] at hFw
    exact loc6 Z hWw hFw
  · have hWw := hW (⟨7, by decide⟩ : Fin 19)
    have hFw := hF (⟨7, by decide⟩ : Fin 19)
    simp only [mbT_7, rbT_7] at hWw
    simp only [farT_7] at hFw
    exact loc7 Z hWw hFw
  · have hWw := hW (⟨8, by decide⟩ : Fin 19)
    have hFw := hF (⟨8, by decide⟩ : Fin 19)
    simp only [mbT_8, rbT_8] at hWw
    simp only [farT_8] at hFw
    exact loc8 Z hWw hFw
  · have hWw := hW (⟨9, by decide⟩ : Fin 19)
    have hFw := hF (⟨9, by decide⟩ : Fin 19)
    simp only [mbT_9, rbT_9] at hWw
    simp only [farT_9] at hFw
    exact loc9 Z hWw hFw
  · have hWw := hW (⟨10, by decide⟩ : Fin 19)
    have hFw := hF (⟨10, by decide⟩ : Fin 19)
    simp only [mbT_10, rbT_10] at hWw
    simp only [farT_10] at hFw
    exact loc10 Z hWw hFw
  · have hWw := hW (⟨11, by decide⟩ : Fin 19)
    have hFw := hF (⟨11, by decide⟩ : Fin 19)
    simp only [mbT_11, rbT_11] at hWw
    simp only [farT_11] at hFw
    exact loc11 Z hWw hFw
  · have hWw := hW (⟨12, by decide⟩ : Fin 19)
    have hFw := hF (⟨12, by decide⟩ : Fin 19)
    simp only [mbT_12, rbT_12] at hWw
    simp only [farT_12] at hFw
    exact loc12 Z hWw hFw
  · have hWw := hW (⟨13, by decide⟩ : Fin 19)
    have hFw := hF (⟨13, by decide⟩ : Fin 19)
    simp only [mbT_13, rbT_13] at hWw
    simp only [farT_13] at hFw
    exact loc13 Z hWw hFw
  · have hWw := hW (⟨14, by decide⟩ : Fin 19)
    have hFw := hF (⟨14, by decide⟩ : Fin 19)
    simp only [mbT_14, rbT_14] at hWw
    simp only [farT_14] at hFw
    exact loc14 Z hWw hFw
  · have hWw := hW (⟨15, by decide⟩ : Fin 19)
    have hFw := hF (⟨15, by decide⟩ : Fin 19)
    simp only [mbT_15, rbT_15] at hWw
    simp only [farT_15] at hFw
    exact loc15 Z hWw hFw
  · have hWw := hW (⟨16, by decide⟩ : Fin 19)
    have hFw := hF (⟨16, by decide⟩ : Fin 19)
    simp only [mbT_16, rbT_16] at hWw
    simp only [farT_16] at hFw
    exact loc16 Z hWw hFw
  · have hWw := hW (⟨17, by decide⟩ : Fin 19)
    have hFw := hF (⟨17, by decide⟩ : Fin 19)
    simp only [mbT_17, rbT_17] at hWw
    simp only [farT_17] at hFw
    exact loc17 Z hWw hFw
  · have hWw := hW (⟨18, by decide⟩ : Fin 19)
    have hFw := hF (⟨18, by decide⟩ : Fin 19)
    simp only [mbT_18, rbT_18] at hWw
    simp only [farT_18] at hFw
    exact loc18 Z hWw hFw

end Topimatic.WindowsByMargin_n1_0_40625_10000000
