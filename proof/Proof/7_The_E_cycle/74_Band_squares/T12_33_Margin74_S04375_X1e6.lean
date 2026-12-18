/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.4375, X = 1000000, 20 windows, 465 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_4375_1000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [17384185382645678950, 0, 0, 0, 0, 0, 0, 0]
def w0mb_1 : List ℤ := [9249048118487800752, (-59), 0, 0, 0, 0, 0, 0]
def w0mb_2 : List ℤ := [15394920056465152477, 811560, 0, 0, 0, 0, 0, 0]
def w0mb_3 : List ℤ := [2234168607358532842, 83002136, 0, 0, 0, 0, 0, 0]
def w0mb_4 : List ℤ := [3877587800385114981, 635465247, 0, 0, 0, 0, 0, 0]
def w0mb_5 : List ℤ := [19261500370728790155, 4052045772, 0, 0, 0, 0, 0, 0]
def w0mb_6 : List ℤ := [27479784488481767401, 133914007682, 0, 0, 0, 0, 0, 0]
def w0mb_7 : List ℤ := [4045392724275613263, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .node (.node (.node (.leaf w0mb_0) (.leaf w0mb_4)) (.node (.leaf w0mb_2) (.leaf w0mb_6))) (.node (.node (.leaf w0mb_1) (.leaf w0mb_5)) (.node (.leaf w0mb_3) (.leaf w0mb_7)))
def w0rb_0 : List ℤ := [1922629686861496321, 2, 2, 2, 2, 2, 2, 2]
def w0rb_1 : List ℤ := [1922629686861496321, 39448, 2, 2, 2, 2, 2, 0]
def w0rb_2 : List ℤ := [1922629686861496321, 83710715, 2, 2, 2, 2, 0, 0]
def w0rb_3 : List ℤ := [1922629686861496321, 4600225737, 2, 2, 2, 0, 0, 0]
def w0rb_4 : List ℤ := [1922629686861496321, 58294713217, 2, 2, 0, 0, 0, 0]
def w0rb_5 : List ℤ := [1922629686861496321, 346266177537, 2, 0, 0, 0, 0, 0]
def w0rb_6 : List ℤ := [1922629686861496321, 1312796758017, 0, 0, 0, 0, 0, 0]
def w0rb_7 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .node (.node (.node (.leaf w0rb_0) (.leaf w0rb_4)) (.node (.leaf w0rb_2) (.leaf w0rb_6))) (.node (.node (.leaf w0rb_1) (.leaf w0rb_5)) (.node (.leaf w0rb_3) (.leaf w0rb_7)))
def w0cc_0 : List ℤ := [123600364256788]
def w0cc_1 : List ℤ := [80882710883745, 0]
def w0cc_2 : List ℤ := [114634605004239, 0, 0]
def w0cc_3 : List ℤ := [3657935845401, 15, 0, 0]
def w0cc_4 : List ℤ := [27828964190711, 48729, 0, 0, 0]
def w0cc_5 : List ℤ := [131502095913121, 24519, 0, 0, 0, 0]
def w0cc_6 : List ℤ := [161607905936803, 33086, 0, 0, 0, 0, 0]
def w0cc_7 : List ℤ := [30897072286057, 889740, 0, 0, 0, 0, 0, 0]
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
def w0Sigma : ℤ := 146214303706446710953738
def w0Mu : ℤ := 20212844394807786435934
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

def w1mb_0 : List ℤ := [12889966977439488619, 250462672419, 0, 0, 0, 0, 0, 0]
def w1mb_1 : List ℤ := [27702862748486966972, (-270340451265), 0, 0, 0, 0, 0, 0]
def w1mb_2 : List ℤ := [20438390953941987981, 2150352596773, 0, 0, 0, 0, 0, 0]
def w1mb_3 : List ℤ := [16099511052181461463, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .node (.node (.leaf w1mb_0) (.leaf w1mb_2)) (.node (.leaf w1mb_1) (.leaf w1mb_3))
def w1rb_0 : List ℤ := [1922629686861496321, 17338778386433, 49, 2, 0, 0, 0, 0]
def w1rb_1 : List ℤ := [1922629686861496321, 31242721296385, 427, 0, 0, 0, 0, 0]
def w1rb_2 : List ℤ := [1922629686861496321, 51792523558913, 0, 0, 0, 0, 0, 0]
def w1rb_3 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .node (.node (.leaf w1rb_0) (.leaf w1rb_2)) (.node (.leaf w1rb_1) (.leaf w1rb_3))
def w1cc_0 : List ℤ := [21703520571038]
def w1cc_1 : List ℤ := [253163606220196, 49564723]
def w1cc_2 : List ℤ := [181358746015799, (-4586375), 0]
def w1cc_3 : List ℤ := [119397578131022, 50925000, 0, 0]
def w1ccT : RowTree := .node (.node (.leaf w1cc_0) (.leaf w1cc_2)) (.node (.leaf w1cc_1) (.leaf w1cc_3))
def w1far_0 : List ℤ := [0]
def w1far_1 : List ℤ := [0]
def w1far_2 : List ℤ := [0]
def w1far_3 : List ℤ := [0]
def w1farT : RowTree := .node (.node (.leaf w1far_0) (.leaf w1far_2)) (.node (.leaf w1far_1) (.leaf w1far_3))
def w1Sigma : ℤ := 12780359474387956808
def w1Mu : ℤ := 10857646752281540069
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

def w2mb_0 : List ℤ := [3774228203459560096, 294186300145260, 3870, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [36470806244914019139, 7666147626554, 10312, 0, 0, 0, 0, 0]
def w2mb_2 : List ℤ := [29145256598576337486, 25003390710489, 0, 0, 0, 0, 0, 0]
def w2mb_3 : List ℤ := [24322564203870120394, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.node (.leaf w2mb_0) (.leaf w2mb_2)) (.node (.leaf w2mb_1) (.leaf w2mb_3))
def w2rb_0 : List ℤ := [1922629686861496321, 166871168188417, 204, 2, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [1922629686861496321, 226969058279425, 653, 0, 0, 0, 0, 0]
def w2rb_2 : List ℤ := [1922629686861496321, 299535777660929, 0, 0, 0, 0, 0, 0]
def w2rb_3 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.node (.leaf w2rb_0) (.leaf w2rb_2)) (.node (.leaf w2rb_1) (.leaf w2rb_3))
def w2cc_0 : List ℤ := [8917568935660]
def w2cc_1 : List ℤ := [103299527690161, 50089240233]
def w2cc_2 : List ℤ := [82090518040751, 39834185, 1]
def w2cc_3 : List ℤ := [64423325123222, 163486915, 0, 0]
def w2ccT : RowTree := .node (.node (.leaf w2cc_0) (.leaf w2cc_2)) (.node (.leaf w2cc_1) (.leaf w2cc_3))
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2far_2 : List ℤ := [0]
def w2far_3 : List ℤ := [0]
def w2farT : RowTree := .node (.node (.leaf w2far_0) (.leaf w2far_2)) (.node (.leaf w2far_1) (.leaf w2far_3))
def w2Sigma : ℤ := 63010404944442968795569192
def w2Mu : ℤ := 30753041685721263163376583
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

def w3mb_0 : List ℤ := [24726598143431508780, 1081083904958656, 102340, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [6752285812448408920, (-3385620836881), 209529, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [7752259212847511258, 1646430853488368, 2141053, 0, 0, 0, 0, 0]
def w3mb_3 : List ℤ := [36273059913213031398, 2407776172256, 0, 0, 0, 0, 0, 0]
def w3mb_4 : List ℤ := [27902843581328744622, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.node (.leaf w3mb_0) (.leaf w3mb_4)) (.leaf w3mb_2)) (.node (.leaf w3mb_1) (.leaf w3mb_3))
def w3rb_0 : List ℤ := [1922629686861496321, 598640187932673, 26683, 2, 2, 0, 0, 0]
def w3rb_1 : List ℤ := [1922629686861496321, 726987595317249, 56361, 2, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [1922629686861496321, 870111789449217, 112710, 0, 0, 0, 0, 0]
def w3rb_3 : List ℤ := [1922629686861496321, 1028130676408321, 0, 0, 0, 0, 0, 0]
def w3rb_4 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.node (.leaf w3rb_0) (.leaf w3rb_4)) (.leaf w3rb_2)) (.node (.leaf w3rb_1) (.leaf w3rb_3))
def w3cc_0 : List ℤ := [278225774345132]
def w3cc_1 : List ℤ := [14400528248218, 16688676766]
def w3cc_2 : List ℤ := [67089958870560, (-1009763705), 2]
def w3cc_3 : List ℤ := [356364510490264, 105401267044, 62, 0]
def w3cc_4 : List ℤ := [301744274414914, 29018939, 137, 0, 0]
def w3ccT : RowTree := .node (.node (.node (.leaf w3cc_0) (.leaf w3cc_4)) (.leaf w3cc_2)) (.node (.leaf w3cc_1) (.leaf w3cc_3))
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3far_3 : List ℤ := [0]
def w3far_4 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.node (.leaf w3far_0) (.leaf w3far_4)) (.leaf w3far_2)) (.node (.leaf w3far_1) (.leaf w3far_3))
def w3Sigma : ℤ := 6704575057771535877
def w3Mu : ℤ := 4780047128444072086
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

def w4mb_0 : List ℤ := [6828025559886862786, 4740672413926062, 9412495, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [16214677085648639365, 13170868352534934, 3182996, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [2969121522874687226, 63976083811645, 58710409, 0, 0, 0, 0, 0]
def w4mb_3 : List ℤ := [36780730054200695412, 52941763431507, 73968830, 0, 0, 0, 0, 0]
def w4mb_4 : List ℤ := [30384642457621109460, 525990542453391, 71602545, 0, 0, 0, 0, 0]
def w4mb_5 : List ℤ := [19600278137107597176, 2939593772559639, 181778607, 0, 0, 0, 0, 0]
def w4mb_6 : List ℤ := [31927559643846310278, 21049901636447471, 0, 0, 0, 0, 0, 0]
def w4mb_7 : List ℤ := [3716065695451460208, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.node (.leaf w4mb_0) (.leaf w4mb_4)) (.node (.leaf w4mb_2) (.leaf w4mb_6))) (.node (.node (.leaf w4mb_1) (.leaf w4mb_5)) (.node (.leaf w4mb_3) (.leaf w4mb_7)))
def w4rb_0 : List ℤ := [1922629686861496321, 1591520551501825, 1166676, 2, 2, 2, 2, 2]
def w4rb_1 : List ℤ := [1922629686861496321, 1808754985140225, 1917499, 2, 2, 2, 2, 0]
def w4rb_2 : List ℤ := [1922629686861496321, 2040407886135297, 3063353, 2, 2, 2, 0, 0]
def w4rb_3 : List ℤ := [1922629686861496321, 2286238128144385, 4769273, 2, 2, 0, 0, 0]
def w4rb_4 : List ℤ := [1922629686861496321, 2545973897199617, 7252389, 2, 0, 0, 0, 0]
def w4rb_5 : List ℤ := [1922629686861496321, 2819318635036673, 10793176, 0, 0, 0, 0, 0]
def w4rb_6 : List ℤ := [1922629686861496321, 3105956179214337, 0, 0, 0, 0, 0, 0]
def w4rb_7 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.node (.leaf w4rb_0) (.leaf w4rb_4)) (.node (.leaf w4rb_2) (.leaf w4rb_6))) (.node (.node (.leaf w4rb_1) (.leaf w4rb_5)) (.node (.leaf w4rb_3) (.leaf w4rb_7)))
def w4cc_0 : List ℤ := [102076902796554]
def w4cc_1 : List ℤ := [197101717593680, 140691970489]
def w4cc_2 : List ℤ := [6693812430486, 241036246566, 333]
def w4cc_3 : List ℤ := [318039304612880, 34474856657, 49, 0]
def w4cc_4 : List ℤ := [285958615273087, 504283148, 31637, 0, 0]
def w4cc_5 : List ℤ := [221586425973263, 5572262928, 705, 0, 0, 0]
def w4cc_6 : List ℤ := [294012129852687, 40188427783, 759, 0, 0, 0, 0]
def w4cc_7 : List ℤ := [31427424593847, 216891070886, 2485, 0, 0, 0, 0, 0]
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
def w4Sigma : ℤ := 193899759144131635714242
def w4Mu : ℤ := 67686442061302909932978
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

def w5mb_0 : List ℤ := [19745771650938586297, 353429991431900, 826919745, 0, 0, 0, 0, 0]
def w5mb_1 : List ℤ := [35873653918456710870, 4404046113207579, 680862997, 0, 0, 0, 0, 0]
def w5mb_2 : List ℤ := [21223499234145922229, 92814579352395, 1480114948, 0, 0, 0, 0, 0]
def w5mb_3 : List ℤ := [35225374074225428900, 683580797621080, 433078753, 0, 0, 0, 0, 0]
def w5mb_4 : List ℤ := [7966762603322659304, 26109849654918865, 0, 0, 0, 0, 0, 0]
def w5mb_5 : List ℤ := [36890537590289888866, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .node (.node (.node (.leaf w5mb_0) (.leaf w5mb_4)) (.leaf w5mb_2)) (.node (.node (.leaf w5mb_1) (.leaf w5mb_5)) (.leaf w5mb_3))
def w5rb_0 : List ℤ := [1922629686861496321, 4042259674693633, 44091720, 2, 2, 2, 0, 0]
def w5rb_1 : List ℤ := [1922629686861496321, 4378659053895681, 60283776, 2, 2, 0, 0, 0]
def w5rb_2 : List ℤ := [1922629686861496321, 4726613136637953, 81324792, 2, 0, 0, 0, 0]
def w5rb_3 : List ℤ := [1922629686861496321, 5085763108601857, 108349075, 0, 0, 0, 0, 0]
def w5rb_4 : List ℤ := [1922629686861496321, 5455751304708097, 0, 0, 0, 0, 0, 0]
def w5rb_5 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .node (.node (.node (.leaf w5rb_0) (.leaf w5rb_4)) (.leaf w5rb_2)) (.node (.node (.leaf w5rb_1) (.leaf w5rb_5)) (.leaf w5rb_3))
def w5cc_0 : List ℤ := [36162063336716]
def w5cc_1 : List ℤ := [160377669037390, 14798486621]
def w5cc_2 : List ℤ := [59477045508859, 41579098325, 34624]
def w5cc_3 : List ℤ := [157264212033409, 2362837851, 6428, 0]
def w5cc_4 : List ℤ := [16108608423199, 11084687018, 63461, 0, 0]
def w5cc_5 : List ℤ := [165052892673579, 4133422796910, 4170, 0, 0, 0]
def w5ccT : RowTree := .node (.node (.node (.leaf w5cc_0) (.leaf w5cc_4)) (.leaf w5cc_2)) (.node (.node (.leaf w5cc_1) (.leaf w5cc_5)) (.leaf w5cc_3))
def w5far_0 : List ℤ := [0]
def w5far_1 : List ℤ := [0]
def w5far_2 : List ℤ := [0]
def w5far_3 : List ℤ := [0]
def w5far_4 : List ℤ := [0]
def w5far_5 : List ℤ := [0]
def w5farT : RowTree := .node (.node (.node (.leaf w5far_0) (.leaf w5far_4)) (.leaf w5far_2)) (.node (.node (.leaf w5far_1) (.leaf w5far_5)) (.leaf w5far_3))
def w5Sigma : ℤ := 518150290650396537880084
def w5Mu : ℤ := 391738640080223309942515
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

def w6mb_0 : List ℤ := [18218069942906941752, 11855311113866785, 3078629829, 0, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [19731972248377421579, 15262783648797608, 5877273606, 0, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [28819329720717324963, 169643915462888, 8470917284, 0, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [33738032218882303315, 78083128925652712, 1221325680, 0, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [3746402602361104963, (-1101673883352), 1460884747, 0, 0, 0, 0, 0]
def w6mb_5 : List ℤ := [3882557818315818726, 85619045450074128, 12729987671, 0, 0, 0, 0, 0]
def w6mb_6 : List ℤ := [26985619833389417542, 31790602782380327, 9889628949, 0, 0, 0, 0, 0]
def w6mb_7 : List ℤ := [16674483691029255905, 29748738531977636, 10811059218, 0, 0, 0, 0, 0]
def w6mb_8 : List ℤ := [15040533079194622270, 46594375957370, 9626595228, 0, 0, 0, 0, 0]
def w6mb_9 : List ℤ := [11588278531477703887, 50867870464931847, 35639449444, 0, 0, 0, 0, 0]
def w6mb_10 : List ℤ := [34918114767593541752, 424098574257795, 9423135535, 0, 0, 0, 0, 0]
def w6mb_11 : List ℤ := [7974533190332296423, 164907843232227655, 10215979447, 0, 0, 0, 0, 0]
def w6mb_12 : List ℤ := [6961322385811463761, 47854551694735676, 23522013730, 0, 0, 0, 0, 0]
def w6mb_13 : List ℤ := [13679814312054381514, 22342929077572, 5915503368, 0, 0, 0, 0, 0]
def w6mb_14 : List ℤ := [3069392923916809585, 163343537731233177, 65721719948, 0, 0, 0, 0, 0]
def w6mb_15 : List ℤ := [28644881941225024992, 84410742536660884, 31166418112, 0, 0, 0, 0, 0]
def w6mb_16 : List ℤ := [11371279083013791159, 4128344964175728, 111976499055, 0, 0, 0, 0, 0]
def w6mb_17 : List ℤ := [35818645110384734956, 10921605547052769, 115584867731, 0, 0, 0, 0, 0]
def w6mb_18 : List ℤ := [31940082611050099596, 398327326092036, 61235134688, 0, 0, 0, 0, 0]
def w6mb_19 : List ℤ := [15031480844395293950, 64290043736401568, 156188536891, 0, 0, 0, 0, 0]
def w6mb_20 : List ℤ := [33145845176064446724, 10403457479769091, 0, 0, 0, 0, 0, 0]
def w6mb_21 : List ℤ := [33552498045097107262, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.node (.node (.leaf w6mb_0) (.leaf w6mb_16)) (.leaf w6mb_8)) (.node (.node (.leaf w6mb_4) (.leaf w6mb_20)) (.leaf w6mb_12))) (.node (.node (.node (.leaf w6mb_2) (.leaf w6mb_18)) (.leaf w6mb_10)) (.node (.leaf w6mb_6) (.leaf w6mb_14)))) (.node (.node (.node (.node (.leaf w6mb_1) (.leaf w6mb_17)) (.leaf w6mb_9)) (.node (.node (.leaf w6mb_5) (.leaf w6mb_21)) (.leaf w6mb_13))) (.node (.node (.node (.leaf w6mb_3) (.leaf w6mb_19)) (.leaf w6mb_11)) (.node (.leaf w6mb_7) (.leaf w6mb_15))))
def w6rb_0 : List ℤ := [1922629686861496321, 6627214850260993, 306073384, 2, 2, 2, 2, 2]
def w6rb_1 : List ℤ := [1922629686861496321, 7037048464605185, 387409372, 2, 2, 2, 2, 2]
def w6rb_2 : List ℤ := [1922629686861496321, 7455992400838657, 486236338, 2, 2, 2, 2, 2]
def w6rb_3 : List ℤ := [1922629686861496321, 7883719058653185, 605438402, 3, 2, 2, 2, 2]
def w6rb_4 : List ℤ := [1922629686861496321, 8319908035166209, 748227315, 3, 2, 2, 2, 2]
def w6rb_5 : List ℤ := [1922629686861496321, 8764246611460097, 918161103, 5, 2, 2, 2, 2]
def w6rb_6 : List ℤ := [1922629686861496321, 9216429760970753, 1119162143, 6, 2, 2, 2, 2]
def w6rb_7 : List ℤ := [1922629686861496321, 9676160409534465, 1355534665, 9, 2, 2, 2, 2]
def w6rb_8 : List ℤ := [1922629686861496321, 10143149586382849, 1631981549, 13, 2, 2, 2, 2]
def w6rb_9 : List ℤ := [1922629686861496321, 10617116373811201, 1953620385, 18, 2, 2, 2, 2]
def w6rb_10 : List ℤ := [1922629686861496321, 11097787907178497, 2325998713, 26, 2, 2, 2, 2]
def w6rb_11 : List ℤ := [1922629686861496321, 11584899408461825, 2755108369, 37, 2, 2, 2, 2]
def w6rb_12 : List ℤ := [1922629686861496321, 12078194018484225, 3247399033, 53, 2, 2, 2, 2]
def w6rb_13 : List ℤ := [1922629686861496321, 12577422780137473, 3809790705, 75, 2, 2, 2, 2]
def w6rb_14 : List ℤ := [1922629686861496321, 13082344437055489, 4449685369, 105, 2, 2, 2, 2]
def w6rb_15 : List ℤ := [1922629686861496321, 13592725433614337, 5174977513, 146, 2, 2, 2, 0]
def w6rb_16 : List ℤ := [1922629686861496321, 14108339512279041, 5994063841, 202, 2, 2, 0, 0]
def w6rb_17 : List ℤ := [1922629686861496321, 14628967914930177, 6915851865, 277, 2, 0, 0, 0]
def w6rb_18 : List ℤ := [1922629686861496321, 15154398879547393, 7949767553, 378, 0, 0, 0, 0]
def w6rb_19 : List ℤ := [1922629686861496321, 15684427606654977, 9105761969, 0, 0, 0, 0, 0]
def w6rb_20 : List ℤ := [1922629686861496321, 16218856091549697, 0, 0, 0, 0, 0, 0]
def w6rb_21 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.node (.node (.leaf w6rb_0) (.leaf w6rb_16)) (.leaf w6rb_8)) (.node (.node (.leaf w6rb_4) (.leaf w6rb_20)) (.leaf w6rb_12))) (.node (.node (.node (.leaf w6rb_2) (.leaf w6rb_18)) (.leaf w6rb_10)) (.node (.leaf w6rb_6) (.leaf w6rb_14)))) (.node (.node (.node (.node (.leaf w6rb_1) (.leaf w6rb_17)) (.leaf w6rb_9)) (.node (.node (.leaf w6rb_5) (.leaf w6rb_21)) (.leaf w6rb_13))) (.node (.node (.node (.leaf w6rb_3) (.leaf w6rb_19)) (.leaf w6rb_11)) (.node (.leaf w6rb_7) (.leaf w6rb_15))))
def w6cc_0 : List ℤ := [211105307331341]
def w6cc_1 : List ℤ := [221653607822929, 170125985513]
def w6cc_2 : List ℤ := [276870099242817, 208600715561, 44179]
def w6cc_3 : List ℤ := [302580990277885, 1856175635, 80326, 0]
def w6cc_4 : List ℤ := [26369236624326, 781758151703, 92685, 0, 0]
def w6cc_5 : List ℤ := [33252806536438, (-126564990), 12228, 0, 0, 0]
def w6cc_6 : List ℤ := [266515750076973, 7800077656385, 167832, 0, 0, 0, 0]
def w6cc_7 : List ℤ := [199629709192030, 361353855673, 1159729, 0, 0, 0, 0, 0]
def w6cc_8 : List ℤ := [186813403064842, 451440201115, 112412, 0, 0, 0, 0, 0]
def w6cc_9 : List ℤ := [156327653909014, 755582847, 164059, 0, 0, 0, 0, 0]
def w6cc_10 : List ℤ := [308398954149661, 985745031808, 156107, 0, 0, 0, 0, 0]
def w6cc_11 : List ℤ := [116125043168492, 4165916263, 690640, 0, 0, 0, 0, 0]
def w6cc_12 : List ℤ := [101951585688333, 4302018500997, 92563, 0, 0, 0, 0, 0]
def w6cc_13 : List ℤ := [175366327132358, 1421955856263, 266508, 0, 0, 0, 0, 0]
def w6cc_14 : List ℤ := [7269641218305, 459563872, 832221, 0, 0, 0, 0, 0]
def w6cc_15 : List ℤ := [263657411172909, 81048939345367, 102189, 0, 0, 0, 0, 0]
def w6cc_16 : List ℤ := [154139514000086, 969862346493, 32610263, 0, 0, 0, 0, 0]
def w6cc_17 : List ℤ := [312758172376037, 81136978883, 358100, 0, 0, 0, 0, 0]
def w6cc_18 : List ℤ := [293367989732142, 105787576673, 2200745, 0, 0, 0, 0, 0]
def w6cc_19 : List ℤ := [186651134232639, 4113241263, 1119565, 0, 0, 0, 0, 0]
def w6cc_20 : List ℤ := [299516304720309, 1043445903274, 632331, 0, 0, 0, 0, 0]
def w6cc_21 : List ℤ := [301646355488158, 105223814507, 2534985, 0, 0, 0, 0, 0]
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
def w6Sigma : ℤ := 200349343004492732470210
def w6Mu : ℤ := 72935569835048127551926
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

def w7mb_0 : List ℤ := [3969402834223662418, 219821236793001876, 274456806250, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [34904982652925719414, 17104827890234963, 313585107946, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [35147417254855922186, 6582410286825856, 366200176743, 8, 0, 0, 0, 0]
def w7mb_3 : List ℤ := [36568529936648911869, 74866151268116685, 199502731512, 0, 0, 0, 0, 0]
def w7mb_4 : List ℤ := [17586733241041516814, 2601922153465981, 0, 0, 0, 0, 0, 0]
def w7mb_5 : List ℤ := [36504436116422688364, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.node (.leaf w7mb_0) (.leaf w7mb_4)) (.leaf w7mb_2)) (.node (.node (.leaf w7mb_1) (.leaf w7mb_5)) (.leaf w7mb_3))
def w7rb_0 : List ℤ := [1922629686861496321, 17846658091974657, 15168217505, 1587, 2, 2, 0, 0]
def w7rb_1 : List ℤ := [1922629686861496321, 18396834846212097, 17102593793, 3, 2, 0, 0, 0]
def w7rb_2 : List ℤ := [1922629686861496321, 18950516495089665, 19230033761, 4, 0, 0, 0, 0]
def w7rb_3 : List ℤ := [1922629686861496321, 19507541876670465, 21564270433, 0, 0, 0, 0, 0]
def w7rb_4 : List ℤ := [1922629686861496321, 20067755264835585, 0, 0, 0, 0, 0, 0]
def w7rb_5 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.node (.leaf w7rb_0) (.leaf w7rb_4)) (.leaf w7rb_2)) (.node (.node (.leaf w7rb_1) (.leaf w7rb_5)) (.leaf w7rb_3))
def w7cc_0 : List ℤ := [9788509898365]
def w7cc_1 : List ℤ := [156121761627105, 48226187274426]
def w7cc_2 : List ℤ := [164249947759108, 117621432677, 60212587]
def w7cc_3 : List ℤ := [168827642417326, 43030814137, 2156711, 0]
def w7cc_4 : List ℤ := [90109929348614, 476147842643, 2393940, 0, 0]
def w7cc_5 : List ℤ := [168682245583546, 31004263959, 1268835, 0, 0, 0]
def w7ccT : RowTree := .node (.node (.node (.leaf w7cc_0) (.leaf w7cc_4)) (.leaf w7cc_2)) (.node (.node (.leaf w7cc_1) (.leaf w7cc_5)) (.leaf w7cc_3))
def w7far_0 : List ℤ := [0]
def w7far_1 : List ℤ := [0]
def w7far_2 : List ℤ := [0]
def w7far_3 : List ℤ := [0]
def w7far_4 : List ℤ := [0]
def w7far_5 : List ℤ := [0]
def w7farT : RowTree := .node (.node (.node (.leaf w7far_0) (.leaf w7far_4)) (.leaf w7far_2)) (.node (.node (.leaf w7far_1) (.leaf w7far_5)) (.leaf w7far_3))
def w7Sigma : ℤ := 258676764398345255244267
def w7Mu : ℤ := 132090505450796066017182
def w7C (k i : ℕ) : ℤ := w7ccT.get2 i (i - k)
def w7Wt : List ℕ := [256, 128, 128, 128, 128, 128]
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

def w8mb_0 : List ℤ := [24380843053352237866, 166588452070410584, 169691943732, 6, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [9670590371165198501, 21462229455919145, 615299608759, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [31952475149515384287, 978326145894722, 115272019969, 147, 0, 0, 0, 0]
def w8mb_3 : List ℤ := [5527966872220201563, 294371059686491155, 731597805696, 1, 0, 0, 0, 0]
def w8mb_4 : List ℤ := [31135236743293639090, 1832535865725489, 807689770281, 26, 0, 0, 0, 0]
def w8mb_5 : List ℤ := [31508675959683663212, 36127343403342379, 1037738203390, 355, 0, 0, 0, 0]
def w8mb_6 : List ℤ := [36632049551691731269, 407865121796752622, 75371915396, 0, 0, 0, 0, 0]
def w8mb_7 : List ℤ := [2383844803080795632, 9958729029526, 89425841038, 529, 0, 0, 0, 0]
def w8mb_8 : List ℤ := [2677101743366874751, 415345691487107644, 1261048977776, 43, 0, 0, 0, 0]
def w8mb_9 : List ℤ := [34040785002157638269, 28264867474715858, 1494389486068, 566, 0, 0, 0, 0]
def w8mb_10 : List ℤ := [36870111232444015317, 320635668031345140, 279524324102, 4, 0, 0, 0, 0]
def w8mb_11 : List ℤ := [6241763810641603503, 2192457149312641, 1617687375377, 85, 0, 0, 0, 0]
def w8mb_12 : List ℤ := [33772302792493415227, 33402029444193751, 1924444104195, 28, 0, 0, 0, 0]
def w8mb_13 : List ℤ := [36888753283647851072, 9436537665941225, 1166436279401, 398, 0, 0, 0, 0]
def w8mb_14 : List ℤ := [20769921234592890435, 112269867834472815, 1812068998507, 798, 0, 0, 0, 0]
def w8mb_15 : List ℤ := [29710947612130774740, 198647803246020980, 1168874888399, 1437, 0, 0, 0, 0]
def w8mb_16 : List ℤ := [17500441878394473918, 308220437506058350, 607814208412, (-1), 0, 0, 0, 0]
def w8mb_17 : List ℤ := [8400710347831536792, (-2606059373863), 446502232949, 2586, 0, 0, 0, 0]
def w8mb_18 : List ℤ := [5861377652747454847, 398795179545498575, 950882360234, 4824, 0, 0, 0, 0]
def w8mb_19 : List ℤ := [11558083331878333864, 650438183092250619, 587540687910, 7, 0, 0, 0, 0]
def w8mb_20 : List ℤ := [6497319218273439285, 897462719698517, 2616350770314, 4316, 0, 0, 0, 0]
def w8mb_21 : List ℤ := [27384525165488033924, 439431309852791783, 831589555960, 32, 0, 0, 0, 0]
def w8mb_22 : List ℤ := [7985578074511610550, 3005177546014628, 3646329372843, 566, 0, 0, 0, 0]
def w8mb_23 : List ℤ := [33116483750958254726, 42208027409076980, 2618386014651, 2023, 0, 0, 0, 0]
def w8mb_24 : List ℤ := [22283018656477292720, 132515667194715242, 1402567147697, 11791, 0, 0, 0, 0]
def w8mb_25 : List ℤ := [11196062626502906226, 690903881356367632, 1185039204597, 8293, 0, 0, 0, 0]
def w8mb_26 : List ℤ := [8687983423978590293, 431063965793796149, 1051275311813, 0, 0, 0, 0, 0]
def w8mb_27 : List ℤ := [7217895071403575839, 30623425347228, 1241582302495, 10899, 0, 0, 0, 0]
def w8mb_28 : List ℤ := [8159156494104576566, 428670790748606726, 5952806300909, 847, 0, 0, 0, 0]
def w8mb_29 : List ℤ := [36402605057832602356, 29213910866113691, 6020791971621, 2656, 0, 0, 0, 0]
def w8mb_30 : List ℤ := [34637251534460654421, 82440453571369813, 6343707962398, 1209, 0, 0, 0, 0]
def w8mb_31 : List ℤ := [34189253149311670915, 33839883744527613, 7098043268662, 0, 0, 0, 0, 0]
def w8mb_32 : List ℤ := [36052281416429509238, 465069167109139391, 0, 0, 0, 0, 0, 0]
def w8mb_33 : List ℤ := [8166258437180423923, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8mb_0) (.leaf w8mb_32)) (.leaf w8mb_16)) (.node (.leaf w8mb_8) (.leaf w8mb_24))) (.node (.node (.leaf w8mb_4) (.leaf w8mb_20)) (.node (.leaf w8mb_12) (.leaf w8mb_28)))) (.node (.node (.node (.leaf w8mb_2) (.leaf w8mb_18)) (.node (.leaf w8mb_10) (.leaf w8mb_26))) (.node (.node (.leaf w8mb_6) (.leaf w8mb_22)) (.node (.leaf w8mb_14) (.leaf w8mb_30))))) (.node (.node (.node (.node (.node (.leaf w8mb_1) (.leaf w8mb_33)) (.leaf w8mb_17)) (.node (.leaf w8mb_9) (.leaf w8mb_25))) (.node (.node (.leaf w8mb_5) (.leaf w8mb_21)) (.node (.leaf w8mb_13) (.leaf w8mb_29)))) (.node (.node (.node (.leaf w8mb_3) (.leaf w8mb_19)) (.node (.leaf w8mb_11) (.leaf w8mb_27))) (.node (.node (.leaf w8mb_7) (.leaf w8mb_23)) (.node (.leaf w8mb_15) (.leaf w8mb_31)))))
def w8rb_0 : List ℤ := [1922629686861496321, 21766045295443969, 33262876993, 9, 2, 2, 2, 2]
def w8rb_1 : List ℤ := [1922629686861496321, 22337557467496449, 36856094785, 11, 2, 2, 2, 2]
def w8rb_2 : List ℤ := [1922629686861496321, 22911555519643649, 40749872321, 13, 2, 2, 2, 2]
def w8rb_3 : List ℤ := [1922629686861496321, 23487913153003521, 44961701761, 16, 2, 2, 2, 2]
def w8rb_4 : List ℤ := [1922629686861496321, 24066508397215745, 49509595009, 19, 2, 2, 2, 2]
def w8rb_5 : List ℤ := [1922629686861496321, 24647223509778433, 54412078657, 24, 2, 2, 2, 2]
def w8rb_6 : List ℤ := [1922629686861496321, 25229944841830401, 59688187009, 29, 2, 2, 2, 2]
def w8rb_7 : List ℤ := [1922629686861496321, 25814562502606849, 65357455233, 35, 2, 2, 2, 2]
def w8rb_8 : List ℤ := [1922629686861496321, 26400970627874817, 71439912705, 42, 2, 2, 2, 2]
def w8rb_9 : List ℤ := [1922629686861496321, 26989066876616705, 77956073217, 51, 2, 2, 2, 2]
def w8rb_10 : List ℤ := [1922629686861496321, 27578752363921409, 84926929153, 61, 2, 2, 2, 2]
def w8rb_11 : List ℤ := [1922629686861496321, 28169931694538753, 92373941505, 74, 2, 2, 2, 2]
def w8rb_12 : List ℤ := [1922629686861496321, 28762512828661761, 100319031169, 88, 2, 2, 2, 2]
def w8rb_13 : List ℤ := [1922629686861496321, 29356406746382337, 108784569985, 105, 2, 2, 2, 2]
def w8rb_14 : List ℤ := [1922629686861496321, 29951527649017857, 117793370625, 125, 2, 2, 2, 2]
def w8rb_15 : List ℤ := [1922629686861496321, 30547792556457985, 127368677377, 149, 2, 2, 2, 2]
def w8rb_16 : List ℤ := [1922629686861496321, 31145121441382401, 137534157313, 177, 2, 2, 2, 2]
def w8rb_17 : List ℤ := [1922629686861496321, 31743436826607617, 148313886721, 209, 2, 2, 2, 2]
def w8rb_18 : List ℤ := [1922629686861496321, 32342664288403457, 159732344833, 246, 2, 2, 2, 2]
def w8rb_19 : List ℤ := [1922629686861496321, 32942731550523393, 171814400769, 289, 2, 2, 2, 2]
def w8rb_20 : List ℤ := [1922629686861496321, 33543569021075457, 184585303809, 339, 2, 2, 2, 2]
def w8rb_21 : List ℤ := [1922629686861496321, 34145109658304513, 198070672385, 397, 2, 2, 2, 2]
def w8rb_22 : List ℤ := [1922629686861496321, 34747288299503617, 212296484097, 463, 2, 2, 2, 2]
def w8rb_23 : List ℤ := [1922629686861496321, 35350042466320385, 227289062913, 539, 2, 2, 2, 2]
def w8rb_24 : List ℤ := [1922629686861496321, 35953311492341761, 243075070465, 626, 2, 2, 2, 2]
def w8rb_25 : List ℤ := [1922629686861496321, 36557037127073793, 259681493505, 725, 2, 2, 2, 2]
def w8rb_26 : List ℤ := [1922629686861496321, 37161162596417537, 277135635969, 838, 2, 2, 2, 2]
def w8rb_27 : List ℤ := [1922629686861496321, 37765633542193153, 295465100289, 966, 2, 2, 2, 0]
def w8rb_28 : List ℤ := [1922629686861496321, 38370397351051265, 314697786369, 1112, 2, 2, 0, 0]
def w8rb_29 : List ℤ := [1922629686861496321, 38975403087364097, 334861874689, 1278, 2, 0, 0, 0]
def w8rb_30 : List ℤ := [1922629686861496321, 39580601761660929, 355985816577, 1465, 0, 0, 0, 0]
def w8rb_31 : List ℤ := [1922629686861496321, 40185945927974913, 378098321921, 0, 0, 0, 0, 0]
def w8rb_32 : List ℤ := [1922629686861496321, 40791389885169665, 0, 0, 0, 0, 0, 0]
def w8rb_33 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8rb_0) (.leaf w8rb_32)) (.leaf w8rb_16)) (.node (.leaf w8rb_8) (.leaf w8rb_24))) (.node (.node (.leaf w8rb_4) (.leaf w8rb_20)) (.node (.leaf w8rb_12) (.leaf w8rb_28)))) (.node (.node (.node (.leaf w8rb_2) (.leaf w8rb_18)) (.node (.leaf w8rb_10) (.leaf w8rb_26))) (.node (.node (.leaf w8rb_6) (.leaf w8rb_22)) (.node (.leaf w8rb_14) (.leaf w8rb_30))))) (.node (.node (.node (.node (.node (.leaf w8rb_1) (.leaf w8rb_33)) (.leaf w8rb_17)) (.node (.leaf w8rb_9) (.leaf w8rb_25))) (.node (.node (.leaf w8rb_5) (.leaf w8rb_21)) (.node (.leaf w8rb_13) (.leaf w8rb_29)))) (.node (.node (.node (.leaf w8rb_3) (.leaf w8rb_19)) (.node (.leaf w8rb_11) (.leaf w8rb_27))) (.node (.node (.leaf w8rb_7) (.leaf w8rb_23)) (.node (.leaf w8rb_15) (.leaf w8rb_31)))))
def w8cc_0 : List ℤ := [257314901861820]
def w8cc_1 : List ℤ := [146888323890586, 1961267379355]
def w8cc_2 : List ℤ := [298457932406046, 442633604993, 1997805]
def w8cc_3 : List ℤ := [94991582124638, 9930167213, 12689842, 0]
def w8cc_4 : List ℤ := [294119829728113, 9387865106050, 1170032, 0, 0]
def w8cc_5 : List ℤ := [296179660304770, 18874171303, 23331579, 0, 0, 0]
def w8cc_6 : List ℤ := [321286338484876, 369519742308, 8319115, 0, 0, 0, 0]
def w8cc_7 : List ℤ := [4214463038416, 4579126739178, 12638366, 0, 0, 0, 0, 0]
def w8cc_8 : List ℤ := [18826919684266, 8522768192, 710680, 0, 0, 0, 0, 0]
def w8cc_9 : List ℤ := [301516874640443, 66832435830880, 76538358, 0, 0, 0, 0, 0]
def w8cc_10 : List ℤ := [322407377373009, 283937917884, 202912843, 0, 0, 0, 0, 0]
def w8cc_11 : List ℤ := [105585883886179, 3012754265745, 15014436, 0, 0, 0, 0, 0]
def w8cc_12 : List ℤ := [307497844409956, 62904481534, 2626464, 0, 0, 0, 0, 0]
def w8cc_13 : List ℤ := [322478225208480, 329069488978, 46413635, 0, 0, 0, 0, 0]
def w8cc_14 : List ℤ := [234858017763014, 88648019711, 18959203, 0, 0, 0, 0, 0]
def w8cc_15 : List ℤ := [286772644423799, 1448153737810, 10957651, 0, 0, 0, 0, 0]
def w8cc_16 : List ℤ := [212701907892099, 2098470516079, 23373631, 0, 0, 0, 0, 0]
def w8cc_17 : List ℤ := [132879160359706, 4389821745726, 12347731, 0, 0, 0, 0, 0]
def w8cc_18 : List ℤ := [99899226022192, (-59699369), 8656779, 0, 0, 0, 0, 0]
def w8cc_19 : List ℤ := [164583060105859, 12093294443739, 10179434, 0, 0, 0, 0, 0]
def w8cc_20 : List ℤ := [108424030669585, 11972302146904, 28835104, 0, 0, 0, 0, 0]
def w8cc_21 : List ℤ := [274173664616106, 25074197176, 10814580, 0, 0, 0, 0, 0]
def w8cc_22 : List ℤ := [127971779768751, 4855367539363, 73101665, 0, 0, 0, 0, 0]
def w8cc_23 : List ℤ := [304184650343066, 71139473637, 9188405, 0, 0, 0, 0, 0]
def w8cc_24 : List ℤ := [244347211479640, 420353425070, 86317437, 0, 0, 0, 0, 0]
def w8cc_25 : List ℤ := [161593744810496, 1642920992764, 26076736, 0, 0, 0, 0, 0]
def w8cc_26 : List ℤ := [135446796987584, 12952390561362, 17388941, 0, 0, 0, 0, 0]
def w8cc_27 : List ℤ := [118167244368086, 9641169883464, 22215957, 0, 0, 0, 0, 0]
def w8cc_28 : List ℤ := [130016327008436, 783160877, 23512812, 0, 0, 0, 0, 0]
def w8cc_29 : List ℤ := [319939941921376, 9988099258164, 31829899, 0, 0, 0, 0, 0]
def w8cc_30 : List ℤ := [311624166173660, 276612174228, 138701357, 0, 0, 0, 0, 0]
def w8cc_31 : List ℤ := [309432093993244, 801430868636, 57008815, 0, 0, 0, 0, 0]
def w8cc_32 : List ℤ := [318416311228922, 331299016895, 61669284, 0, 0, 0, 0, 0]
def w8cc_33 : List ℤ := [130434873191197, 4424651647057, 69491252, 0, 0, 0, 0, 0]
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
def w8Sigma : ℤ := 155636678582394191785390
def w8Mu : ℤ := 26825723147876011676923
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

def w9mb_0 : List ℤ := [36550244950166391615, 102288249842302234, 7927670634078, 21297, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [31864811633368980978, 331577011141862890, 3695499334339, 2639, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [13984462827411053151, 37188113774949266, 9928327564098, 808, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [35757646052873961998, 9681596234503039, 3541960610717, 42633, 0, 0, 0, 0]
def w9mb_4 : List ℤ := [12184441206341693543, 467921459630132897, 9994142134551, 496, 0, 0, 0, 0]
def w9mb_5 : List ℤ := [32261028112496130458, 4800284338441768, 5690629380009, 0, 0, 0, 0, 0]
def w9mb_6 : List ℤ := [17568039563058220937, 315234340858478011, 0, 0, 0, 0, 0, 0]
def w9mb_7 : List ℤ := [37078414809782206576, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.node (.leaf w9mb_0) (.leaf w9mb_4)) (.node (.leaf w9mb_2) (.leaf w9mb_6))) (.node (.node (.leaf w9mb_1) (.leaf w9mb_5)) (.node (.leaf w9mb_3) (.leaf w9mb_7)))
def w9rb_0 : List ℤ := [1922629686861496321, 42607885301055489, 477016711169, 2814, 2, 2, 2, 2]
def w9rb_1 : List ℤ := [1922629686861496321, 43213301005418497, 504511055873, 3190, 2, 2, 2, 0]
def w9rb_2 : List ℤ := [1922629686861496321, 43818610006687745, 533171092481, 3609, 2, 2, 0, 0]
def w9rb_3 : List ℤ := [1922629686861496321, 44423775193661441, 563027056641, 4076, 2, 0, 0, 0]
def w9rb_4 : List ℤ := [1922629686861496321, 45028760998641665, 594109356033, 4595, 0, 0, 0, 0]
def w9rb_5 : List ℤ := [1922629686861496321, 45633532390801409, 626448563201, 0, 0, 0, 0, 0]
def w9rb_6 : List ℤ := [1922629686861496321, 46238056419688449, 0, 0, 0, 0, 0, 0]
def w9rb_7 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.node (.leaf w9rb_0) (.leaf w9rb_4)) (.node (.leaf w9rb_2) (.leaf w9rb_6))) (.node (.node (.leaf w9rb_1) (.leaf w9rb_5)) (.node (.leaf w9rb_3) (.leaf w9rb_7)))
def w9cc_0 : List ℤ := [324553223247588]
def w9cc_1 : List ℤ := [291588030811904, 1353629101082]
def w9cc_2 : List ℤ := [90558506689029, 4883987429060, 104910639]
def w9cc_3 : List ℤ := [318953752737823, 1763737858014, 54433129, 0]
def w9cc_4 : List ℤ := [21982913080220, 130367830261, 470876163, 0, 0]
def w9cc_5 : List ℤ := [279908006654541, 91421339503835, 47695332, 0, 0, 0]
def w9cc_6 : List ℤ := [153607459268395, 73018819162, 1952630821, 1, 0, 0, 0]
def w9cc_7 : List ℤ := [327887153480299, 8814162962111, 87318213, 0, 0, 0, 0, 0]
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
def w9Sigma : ℤ := 12074340716869795420
def w9Mu : ℤ := 10059838847088332904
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

def w10mb_0 : List ℤ := [24422870556590897390, 180050263110392378, 2458959652803, 117991, 0, 0, 0, 0]
def w10mb_1 : List ℤ := [6201575848165287239, 697734836420209407, 15439624098861, 68270, 0, 0, 0, 0]
def w10mb_2 : List ℤ := [36714739207092934319, 372075889144320646, 6971011736151, 6387, 0, 0, 0, 0]
def w10mb_3 : List ℤ := [15701254649145957959, 31958229823799528, 17028603477306, 26407, 0, 0, 0, 0]
def w10mb_4 : List ℤ := [36746375119126958473, 118709151024810111, 15341963294098, 3164, 0, 0, 0, 0]
def w10mb_5 : List ℤ := [31499419021368306446, 12862410107376445, 17287141444784, 20192, 0, 0, 0, 0]
def w10mb_6 : List ℤ := [34003458738372017051, 72867834558904749, 3194332362464, 260377, 0, 0, 0, 0]
def w10mb_7 : List ℤ := [6036306214756527781, 871049127646183308, 16535237099929, 16914, 0, 0, 0, 0]
def w10mb_8 : List ℤ := [29514873291986641626, 52712954788660305, 21349366334550, 0, 0, 0, 0, 0]
def w10mb_9 : List ℤ := [36495656220022482896, 1005716092772523713, 0, 0, 0, 0, 0, 0]
def w10mb_10 : List ℤ := [2020399979324878306, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .node (.node (.node (.node (.leaf w10mb_0) (.leaf w10mb_8)) (.leaf w10mb_4)) (.node (.node (.leaf w10mb_2) (.leaf w10mb_10)) (.leaf w10mb_6))) (.node (.node (.node (.leaf w10mb_1) (.leaf w10mb_9)) (.leaf w10mb_5)) (.node (.leaf w10mb_3) (.leaf w10mb_7)))
def w10rb_0 : List ℤ := [1922629686861496321, 48049825962262529, 768991256577, 8179, 2, 2, 2, 2]
def w10rb_1 : List ℤ := [1922629686861496321, 48653048280514561, 808078765057, 9138, 2, 2, 2, 2]
def w10rb_2 : List ℤ := [1922629686861496321, 49255872643203073, 848609576961, 10194, 2, 2, 2, 2]
def w10rb_3 : List ℤ := [1922629686861496321, 49858271871238145, 890615153665, 11357, 2, 2, 2, 2]
def w10rb_4 : List ℤ := [1922629686861496321, 50460220194816001, 934127058945, 12635, 2, 2, 2, 0]
def w10rb_5 : List ℤ := [1922629686861496321, 51061692381003777, 979176931329, 14038, 2, 2, 0, 0]
def w10rb_6 : List ℤ := [1922629686861496321, 51662664002174977, 1025796481025, 15577, 2, 0, 0, 0]
def w10rb_7 : List ℤ := [1922629686861496321, 52263111905771521, 1074017486849, 17262, 0, 0, 0, 0]
def w10rb_8 : List ℤ := [1922629686861496321, 52863013140561921, 1123871791105, 0, 0, 0, 0, 0]
def w10rb_9 : List ℤ := [1922629686861496321, 53462346298818561, 0, 0, 0, 0, 0, 0]
def w10rb_10 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .node (.node (.node (.node (.leaf w10rb_0) (.leaf w10rb_8)) (.leaf w10rb_4)) (.node (.node (.leaf w10rb_2) (.leaf w10rb_10)) (.leaf w10rb_6))) (.node (.node (.node (.leaf w10rb_1) (.leaf w10rb_9)) (.leaf w10rb_5)) (.node (.leaf w10rb_3) (.leaf w10rb_7)))
def w10cc_0 : List ℤ := [35509754652016]
def w10cc_1 : List ℤ := [5895035930690, 340271813721]
def w10cc_2 : List ℤ := [44937722891938, 7942986474490, 4647117]
def w10cc_3 : List ℤ := [25921213277851, 555617698086, 175764091, 0]
def w10cc_4 : List ℤ := [45655716648516, 82738207189, 10410333, 1, 0]
def w10cc_5 : List ℤ := [41619981169983, 174489269008, 44086294, 0, 0, 0]
def w10cc_6 : List ℤ := [43591460277233, 20739504715, 22550993, 0, 0, 0, 0]
def w10cc_7 : List ℤ := [4824809593076, 112179701946, 27874122, 0, 0, 0, 0, 0]
def w10cc_8 : List ℤ := [38105698047556, 12115528243178, 4917661, 0, 0, 0, 0, 0]
def w10cc_9 : List ℤ := [45189596096696, 92760931754, 229990626, 0, 0, 0, 0, 0]
def w10cc_10 : List ℤ := [1629908851757, 11948318521875, 300791072, 2, 0, 0, 0, 0]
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
def w10Sigma : ℤ := 130190016442622985093775
def w10Mu : ℤ := 3750584536828807453193
def w10C (k i : ℕ) : ℤ := w10ccT.get2 i (i - k)
def w10Wt : List ℕ := [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 256]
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

def w11mb_0 : List ℤ := [37157309784398908373, 81026884343598971, 24631440636795, 13548, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [35292196278319582223, 26709001392163970, 25615761366299, 184906, 0, 0, 0, 0]
def w11mb_2 : List ℤ := [35252232300544966438, 337211192191974784, 17253285691199, 140872, 0, 0, 0, 0]
def w11mb_3 : List ℤ := [22646155788316863905, 237822947550359100, 19512305761113, 1895, 0, 0, 0, 0]
def w11mb_4 : List ℤ := [24573689812863527008, 2873544577939348, 16035946097985, 253707, 0, 0, 0, 0]
def w11mb_5 : List ℤ := [19532998508520648057, 354128391907592908, 12284626545592, 0, 0, 0, 0, 0]
def w11mb_6 : List ℤ := [14378450516747195746, 510546954303696151, 0, 0, 0, 0, 0, 0]
def w11mb_7 : List ℤ := [31329840719179507157, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.node (.node (.leaf w11mb_0) (.leaf w11mb_4)) (.node (.leaf w11mb_2) (.leaf w11mb_6))) (.node (.node (.leaf w11mb_1) (.leaf w11mb_5)) (.node (.leaf w11mb_3) (.leaf w11mb_7)))
def w11rb_0 : List ℤ := [1922629686861496321, 55256729746669569, 1340260139009, 28325, 2, 2, 2, 2]
def w11rb_1 : List ℤ := [1922629686861496321, 55853587124715521, 1398759845889, 31166, 2, 2, 2, 0]
def w11rb_2 : List ℤ := [1922629686861496321, 56449778514395137, 1459084601345, 34253, 2, 2, 0, 0]
def w11rb_3 : List ℤ := [1922629686861496321, 57045286333186049, 1521266421761, 37604, 2, 0, 0, 0]
def w11rb_4 : List ℤ := [1922629686861496321, 57640093736763393, 1585337311233, 41240, 0, 0, 0, 0]
def w11rb_5 : List ℤ := [1922629686861496321, 58234184551890945, 1651329269761, 0, 0, 0, 0, 0]
def w11rb_6 : List ℤ := [1922629686861496321, 58827543075094529, 0, 0, 0, 0, 0, 0]
def w11rb_7 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.node (.node (.leaf w11rb_0) (.leaf w11rb_4)) (.node (.leaf w11rb_2) (.leaf w11rb_6))) (.node (.node (.leaf w11rb_1) (.leaf w11rb_5)) (.node (.leaf w11rb_3) (.leaf w11rb_7)))
def w11cc_0 : List ℤ := [314320697057834]
def w11cc_1 : List ℤ := [300908264543513, 1107174365576]
def w11cc_2 : List ℤ := [300616183985784, 381225537356, 336571002]
def w11cc_3 : List ℤ := [190260923365012, 4817807490343, 365622584, 0]
def w11cc_4 : List ℤ := [210872451338660, 5368630490726, 246501359, 3, 0]
def w11cc_5 : List ℤ := [151133379409747, 58516013700, 440472555, 2, 0, 0]
def w11cc_6 : List ℤ := [24419546888176, 10063758573098, 326613854, 0, 0, 0, 0]
def w11cc_7 : List ℤ := [256300687307171, 89796054304218, 349109306, 5, 0, 0, 0, 0]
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
def w11Sigma : ℤ := 14216029371515715166
def w11Mu : ℤ := 12176336371689767864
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

def w12mb_0 : List ℤ := [36428799813213565491, 30174712396648498, 30982402489841, 161594, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [30850176856211439198, 151262535100349309, 18831300801037, 686605, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [18080691404477368498, 602030424686469730, 32246440386072, 8430, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [29601208886922835822, 6774724447895598, 22529415854165, 1209398, 0, 0, 0, 0]
def w12mb_4 : List ℤ := [20043155670605650301, 915553086721120552, 18040226668037, 1175212, 0, 0, 0, 0]
def w12mb_5 : List ℤ := [15328811741181745716, 830541542367471900, 10035131568174, 126, 0, 0, 0, 0]
def w12mb_6 : List ℤ := [8205794515824809048, 83994812828446, 2635033561492, 2015543, 0, 0, 0, 0]
def w12mb_7 : List ℤ := [2107628803932457305, 1221534698839179449, 41232035566921, 554779, 0, 0, 0, 0]
def w12mb_8 : List ℤ := [31600452411739716298, 313044910915944159, 43629865675739, 399888, 0, 0, 0, 0]
def w12mb_9 : List ℤ := [32147537428723436684, 212742541246645405, 41055014343499, 801429, 0, 0, 0, 0]
def w12mb_10 : List ℤ := [29182794289829737936, 396752660552980110, 30813357540454, 7016, 0, 0, 0, 0]
def w12mb_11 : List ℤ := [21122716122962281170, 3203004900533352, 31373225790166, 1300654, 0, 0, 0, 0]
def w12mb_12 : List ℤ := [20921389236426058031, 552838582398411324, 50934972890262, 29220, 0, 0, 0, 0]
def w12mb_13 : List ℤ := [32650381102208507560, 11411037171432515, 11814520771470, 2813225, 0, 0, 0, 0]
def w12mb_14 : List ℤ := [7375429684731272790, 1043971436986513591, 60699466565162, 1291661, 0, 0, 0, 0]
def w12mb_15 : List ℤ := [36401879086755392438, 453523297791414314, 36318715947832, 2804860, 0, 0, 0, 0]
def w12mb_16 : List ℤ := [21009585162954809237, 919425293935568497, 15515577968288, 1101, 0, 0, 0, 0]
def w12mb_17 : List ℤ := [8666402578104260817, 341584488075401, 21974877910778, 2711918, 0, 0, 0, 0]
def w12mb_18 : List ℤ := [12001216079634082247, 770601566743782412, 22766555205787, 3744850, 0, 0, 0, 0]
def w12mb_19 : List ℤ := [12036773551565309727, 1001935789975998600, 58608936555065, 1317804, 0, 0, 0, 0]
def w12mb_20 : List ℤ := [29810001093278203689, 334919310828097962, 51666093938961, 25954, 0, 0, 0, 0]
def w12mb_21 : List ℤ := [25442952492505984332, 6093869474565078, 46104160911278, 8056851, 0, 0, 0, 0]
def w12mb_22 : List ℤ := [22133768896962341139, 1786642817438011370, 6476580681725, 6674, 0, 0, 0, 0]
def w12mb_23 : List ℤ := [2983624361405730113, 1422770804282633, 42012127732491, 2794345, 0, 0, 0, 0]
def w12mb_24 : List ℤ := [18960598906443534962, 543810302831544713, 56417333476918, 2060694, 0, 0, 0, 0]
def w12mb_25 : List ℤ := [24676371074359681259, 376964472618266303, 67545811275776, 2704170, 0, 0, 0, 0]
def w12mb_26 : List ℤ := [28647286447342523781, 469475916901882876, 79592136346203, 8848766, 0, 0, 0, 0]
def w12mb_27 : List ℤ := [32646868095559979645, 1450501854547759696, 5808213325076, 18298, 0, 0, 0, 0]
def w12mb_28 : List ℤ := [2299986900852021607, 2884936262248337, 57946788812304, 3145615, 0, 0, 0, 0]
def w12mb_29 : List ℤ := [22498607520738909119, 453940469083840353, 37999622693417, 7619547, 0, 0, 0, 0]
def w12mb_30 : List ℤ := [14345070584269920972, 1044564633789620833, 79338757229262, 103499, 0, 0, 0, 0]
def w12mb_31 : List ℤ := [28925634123015537870, 13367749330416773, 72385461799669, 5260249, 0, 0, 0, 0]
def w12mb_32 : List ℤ := [25758488943889390162, 643725507561065454, 85359961432068, 3990917, 0, 0, 0, 0]
def w12mb_33 : List ℤ := [29399425560112485436, 465822956188078287, 68924875608864, 3231700, 0, 0, 0, 0]
def w12mb_34 : List ℤ := [23061916225973311381, 357033809078018332, 81907266290374, 60849, 0, 0, 0, 0]
def w12mb_35 : List ℤ := [26664614498334401520, 6191643878214612, 7610418549806, 15700753, 0, 0, 0, 0]
def w12mb_36 : List ℤ := [2430818902479041816, 1537360164152497151, 78125166858561, 14917726, 0, 0, 0, 0]
def w12mb_37 : List ℤ := [24178987759579914194, 1385588414451205904, 41928177286587, 3466260, 0, 0, 0, 0]
def w12mb_38 : List ℤ := [12550568033995337415, 307702919908953463, 98948872914054, 3928059, 0, 0, 0, 0]
def w12mb_39 : List ℤ := [28892321366902179963, 330199312258326800, 100307374002986, 182110, 0, 0, 0, 0]
def w12mb_40 : List ℤ := [28516234494305193045, 14332877745227867, 90595841058086, 6068408, 0, 0, 0, 0]
def w12mb_41 : List ℤ := [25188182536721564162, 451531586041575241, 125424829716060, 3214351, 0, 0, 0, 0]
def w12mb_42 : List ℤ := [33926366722590491378, 227272698461435990, 137699083943486, 1756059, 0, 0, 0, 0]
def w12mb_43 : List ℤ := [36268004641181036253, 117327975920540865, 91576760253333, 14827731, 0, 0, 0, 0]
def w12mb_44 : List ℤ := [23551674206417198334, 951078072237611094, 104482905469490, 27033300, 0, 0, 0, 0]
def w12mb_45 : List ℤ := [26079255561268716582, 1649090231187964289, 9091969171871, 1182, 0, 0, 0, 0]
def w12mb_46 : List ℤ := [2203285991040284366, 65814762044902, 9067949070499, 31600685, 0, 0, 0, 0]
def w12mb_47 : List ℤ := [2168768447953705981, 1742119269378388184, 164670171106869, 1522327, 0, 0, 0, 0]
def w12mb_48 : List ℤ := [38174569292087309381, 78900054880130985, 65087344876438, 48385406, 0, 0, 0, 0]
def w12mb_49 : List ℤ := [14774853994806369750, 2414387537813904281, 24014591770490, 2135844, 0, 0, 0, 0]
def w12mb_50 : List ℤ := [5274223810438692679, 102733495057538991, 170322651024743, 5878654, 0, 0, 0, 0]
def w12mb_51 : List ℤ := [36676952609913950340, 267524641699586832, 160940929851441, 3322529, 0, 0, 0, 0]
def w12mb_52 : List ℤ := [33803296720512286519, 144344432540517600, 177579063915435, 1393750, 0, 0, 0, 0]
def w12mb_53 : List ℤ := [36436936927346031247, 56681568924327522, 86007981314558, 20880649, 0, 0, 0, 0]
def w12mb_54 : List ℤ := [17290263803181697005, 814557761221472398, 93750812970215, 32829433, 0, 0, 0, 0]
def w12mb_55 : List ℤ := [18404061429308861608, 1227852885005847971, 137863439365733, 26832814, 0, 0, 0, 0]
def w12mb_56 : List ℤ := [26312152360611395999, 963579381170070958, 79225310322063, 0, 0, 0, 0, 0]
def w12mb_57 : List ℤ := [14755133176138321469, 641229803323420857, 0, 0, 0, 0, 0, 0]
def w12mb_58 : List ℤ := [21658347783936321278, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12mb_0) (.leaf w12mb_32)) (.node (.leaf w12mb_16) (.leaf w12mb_48))) (.node (.node (.leaf w12mb_8) (.leaf w12mb_40)) (.node (.leaf w12mb_24) (.leaf w12mb_56)))) (.node (.node (.node (.leaf w12mb_4) (.leaf w12mb_36)) (.node (.leaf w12mb_20) (.leaf w12mb_52))) (.node (.node (.leaf w12mb_12) (.leaf w12mb_44)) (.leaf w12mb_28)))) (.node (.node (.node (.node (.leaf w12mb_2) (.leaf w12mb_34)) (.node (.leaf w12mb_18) (.leaf w12mb_50))) (.node (.node (.leaf w12mb_10) (.leaf w12mb_42)) (.node (.leaf w12mb_26) (.leaf w12mb_58)))) (.node (.node (.node (.leaf w12mb_6) (.leaf w12mb_38)) (.node (.leaf w12mb_22) (.leaf w12mb_54))) (.node (.node (.leaf w12mb_14) (.leaf w12mb_46)) (.leaf w12mb_30))))) (.node (.node (.node (.node (.node (.leaf w12mb_1) (.leaf w12mb_33)) (.node (.leaf w12mb_17) (.leaf w12mb_49))) (.node (.node (.leaf w12mb_9) (.leaf w12mb_41)) (.node (.leaf w12mb_25) (.leaf w12mb_57)))) (.node (.node (.node (.leaf w12mb_5) (.leaf w12mb_37)) (.node (.leaf w12mb_21) (.leaf w12mb_53))) (.node (.node (.leaf w12mb_13) (.leaf w12mb_45)) (.leaf w12mb_29)))) (.node (.node (.node (.node (.leaf w12mb_3) (.leaf w12mb_35)) (.node (.leaf w12mb_19) (.leaf w12mb_51))) (.node (.node (.leaf w12mb_11) (.leaf w12mb_43)) (.leaf w12mb_27))) (.node (.node (.node (.leaf w12mb_7) (.leaf w12mb_39)) (.node (.leaf w12mb_23) (.leaf w12mb_55))) (.node (.node (.leaf w12mb_15) (.leaf w12mb_47)) (.leaf w12mb_31)))))
def w12rb_0 : List ℤ := [1922629686861496321, 60603076918116353, 1935147098113, 64426, 2, 2, 2, 2]
def w12rb_1 : List ℤ := [1922629686861496321, 61193360982933505, 2011223597057, 70232, 2, 2, 2, 2]
def w12rb_2 : List ℤ := [1922629686861496321, 61782843096825857, 2089412579329, 76490, 2, 2, 2, 2]
def w12rb_3 : List ℤ := [1922629686861496321, 62371510240673793, 2169745813505, 83228, 2, 2, 2, 2]
def w12rb_4 : List ℤ := [1922629686861496321, 62959350737534977, 2252254978049, 90479, 2, 2, 2, 2]
def w12rb_5 : List ℤ := [1922629686861496321, 63546353313120257, 2336971689985, 98273, 2, 2, 2, 2]
def w12rb_6 : List ℤ := [1922629686861496321, 64132506558922753, 2423927508993, 106646, 2, 2, 2, 2]
def w12rb_7 : List ℤ := [1922629686861496321, 64717800140177409, 2513153929217, 115634, 2, 2, 2, 2]
def w12rb_8 : List ℤ := [1922629686861496321, 65302223587901441, 2604682342401, 125274, 2, 2, 2, 2]
def w12rb_9 : List ℤ := [1922629686861496321, 65885767104200705, 2698544058369, 135605, 2, 2, 2, 2]
def w12rb_10 : List ℤ := [1922629686861496321, 66468421562269697, 2794770317313, 146669, 2, 2, 2, 2]
def w12rb_11 : List ℤ := [1922629686861496321, 67050177835302913, 2893392236545, 158509, 2, 2, 2, 2]
def w12rb_12 : List ℤ := [1922629686861496321, 67631027199148033, 2994440863745, 171170, 2, 2, 2, 2]
def w12rb_13 : List ℤ := [1922629686861496321, 68210961198088193, 3097947119617, 184701, 2, 2, 2, 2]
def w12rb_14 : List ℤ := [1922629686861496321, 68789972315930625, 3203941838849, 199150, 2, 2, 2, 2]
def w12rb_15 : List ℤ := [1922629686861496321, 69368052365393921, 3312455725057, 214569, 2, 2, 2, 2]
def w12rb_16 : List ℤ := [1922629686861496321, 69945194769809409, 3423519375361, 231012, 2, 2, 2, 2]
def w12rb_17 : List ℤ := [1922629686861496321, 70521391744548865, 3537163280385, 248536, 2, 2, 2, 2]
def w12rb_18 : List ℤ := [1922629686861496321, 71096637384032257, 3653417787393, 267200, 2, 2, 2, 2]
def w12rb_19 : List ℤ := [1922629686861496321, 71670924843155457, 3772313124865, 287065, 2, 2, 2, 2]
def w12rb_20 : List ℤ := [1922629686861496321, 72244248484773889, 3893879414785, 308195, 2, 2, 2, 2]
def w12rb_21 : List ℤ := [1922629686861496321, 72816602134872065, 4018146598913, 330656, 2, 2, 2, 2]
def w12rb_22 : List ℤ := [1922629686861496321, 73387980290523137, 4145144537089, 354520, 2, 2, 2, 2]
def w12rb_23 : List ℤ := [1922629686861496321, 73958377583017985, 4274902900737, 379856, 2, 2, 2, 2]
def w12rb_24 : List ℤ := [1922629686861496321, 74527789448953857, 4407451279361, 406741, 2, 2, 2, 2]
def w12rb_25 : List ℤ := [1922629686861496321, 75096210653839361, 4542819033089, 435253, 2, 2, 2, 2]
def w12rb_26 : List ℤ := [1922629686861496321, 75663637036924929, 4681035440129, 465474, 2, 2, 2, 2]
def w12rb_27 : List ℤ := [1922629686861496321, 76230064169025537, 4822129614849, 497486, 2, 2, 2, 2]
def w12rb_28 : List ℤ := [1922629686861496321, 76795487889391617, 4966130524161, 531378, 2, 2, 2, 2]
def w12rb_29 : List ℤ := [1922629686861496321, 77359904574144513, 5113066962945, 567242, 2, 2, 2, 2]
def w12rb_30 : List ℤ := [1922629686861496321, 77923310330970113, 5262967578625, 605170, 2, 2, 2, 2]
def w12rb_31 : List ℤ := [1922629686861496321, 78485701670207489, 5415860854785, 645262, 2, 2, 2, 2]
def w12rb_32 : List ℤ := [1922629686861496321, 79047075907502081, 5571775102977, 687618, 2, 2, 2, 2]
def w12rb_33 : List ℤ := [1922629686861496321, 79607429284757505, 5730738520065, 732343, 2, 2, 2, 2]
def w12rb_34 : List ℤ := [1922629686861496321, 80166759386054657, 5892779065345, 779547, 2, 2, 2, 2]
def w12rb_35 : List ℤ := [1922629686861496321, 80725063527038977, 6057924575233, 829341, 2, 2, 2, 2]
def w12rb_36 : List ℤ := [1922629686861496321, 81282339023355905, 6226202722305, 881843, 2, 2, 2, 2]
def w12rb_37 : List ℤ := [1922629686861496321, 81838583727521793, 6397640966145, 937174, 2, 2, 2, 2]
def w12rb_38 : List ℤ := [1922629686861496321, 82393795357835265, 6572266635265, 995457, 2, 2, 2, 2]
def w12rb_39 : List ℤ := [1922629686861496321, 82947971901030401, 6750106877953, 1056821, 2, 2, 2, 2]
def w12rb_40 : List ℤ := [1922629686861496321, 83501111612276737, 6931188621313, 1121401, 2, 2, 2, 2]
def w12rb_41 : List ℤ := [1922629686861496321, 84053212612526081, 7115538685953, 1189334, 2, 2, 2, 2]
def w12rb_42 : List ℤ := [1922629686861496321, 84604273559601153, 7303183663105, 1260761, 2, 2, 2, 2]
def w12rb_43 : List ℤ := [1922629686861496321, 85154292977106945, 7494149996545, 1335830, 2, 2, 2, 2]
def w12rb_44 : List ℤ := [1922629686861496321, 85703269791301633, 7688463908865, 1414692, 2, 2, 2, 2]
def w12rb_45 : List ℤ := [1922629686861496321, 86251202391572481, 7886151450625, 1497503, 2, 2, 2, 2]
def w12rb_46 : List ℤ := [1922629686861496321, 86798089972613121, 8087238524929, 1584425, 2, 2, 2, 2]
def w12rb_47 : List ℤ := [1922629686861496321, 87343931594899457, 8291750821889, 1675623, 2, 2, 2, 2]
def w12rb_48 : List ℤ := [1922629686861496321, 87888726855778305, 8499713867777, 1771269, 3, 2, 2, 2]
def w12rb_49 : List ℤ := [1922629686861496321, 88432474547290113, 8711152943105, 1871539, 3, 2, 2, 2]
def w12rb_50 : List ℤ := [1922629686861496321, 88975174669434881, 8926093246465, 1976615, 3, 2, 2, 2]
def w12rb_51 : List ℤ := [1922629686861496321, 89516826416906241, 9144559681537, 2086684, 3, 2, 2, 2]
def w12rb_52 : List ℤ := [1922629686861496321, 90057429655486465, 9366577004545, 2201938, 3, 2, 2, 0]
def w12rb_53 : List ℤ := [1922629686861496321, 90596984116740097, 9592169791489, 2322576, 3, 2, 0, 0]
def w12rb_54 : List ℤ := [1922629686861496321, 91135489666449409, 9821362421761, 2448801, 3, 0, 0, 0]
def w12rb_55 : List ℤ := [1922629686861496321, 91672946304614401, 10054179110913, 2580824, 0, 0, 0, 0]
def w12rb_56 : List ℤ := [1922629686861496321, 92209354031235073, 10290643845121, 0, 0, 0, 0, 0]
def w12rb_57 : List ℤ := [1922629686861496321, 92744713114746881, 0, 0, 0, 0, 0, 0]
def w12rb_58 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12rb_0) (.leaf w12rb_32)) (.node (.leaf w12rb_16) (.leaf w12rb_48))) (.node (.node (.leaf w12rb_8) (.leaf w12rb_40)) (.node (.leaf w12rb_24) (.leaf w12rb_56)))) (.node (.node (.node (.leaf w12rb_4) (.leaf w12rb_36)) (.node (.leaf w12rb_20) (.leaf w12rb_52))) (.node (.node (.leaf w12rb_12) (.leaf w12rb_44)) (.leaf w12rb_28)))) (.node (.node (.node (.node (.leaf w12rb_2) (.leaf w12rb_34)) (.node (.leaf w12rb_18) (.leaf w12rb_50))) (.node (.node (.leaf w12rb_10) (.leaf w12rb_42)) (.node (.leaf w12rb_26) (.leaf w12rb_58)))) (.node (.node (.node (.leaf w12rb_6) (.leaf w12rb_38)) (.node (.leaf w12rb_22) (.leaf w12rb_54))) (.node (.node (.leaf w12rb_14) (.leaf w12rb_46)) (.leaf w12rb_30))))) (.node (.node (.node (.node (.node (.leaf w12rb_1) (.leaf w12rb_33)) (.node (.leaf w12rb_17) (.leaf w12rb_49))) (.node (.node (.leaf w12rb_9) (.leaf w12rb_41)) (.node (.leaf w12rb_25) (.leaf w12rb_57)))) (.node (.node (.node (.leaf w12rb_5) (.leaf w12rb_37)) (.node (.leaf w12rb_21) (.leaf w12rb_53))) (.node (.node (.leaf w12rb_13) (.leaf w12rb_45)) (.leaf w12rb_29)))) (.node (.node (.node (.node (.leaf w12rb_3) (.leaf w12rb_35)) (.node (.leaf w12rb_19) (.leaf w12rb_51))) (.node (.node (.leaf w12rb_11) (.leaf w12rb_43)) (.leaf w12rb_27))) (.node (.node (.node (.leaf w12rb_7) (.leaf w12rb_39)) (.node (.leaf w12rb_23) (.leaf w12rb_55))) (.node (.node (.leaf w12rb_15) (.leaf w12rb_47)) (.leaf w12rb_31)))))
def w12cc_0 : List ℤ := [271925578651153]
def w12cc_1 : List ℤ := [248665714073134, 238248490880]
def w12cc_2 : List ℤ := [185510236711567, 1306027940447, 244625716]
def w12cc_3 : List ℤ := [243103914422591, 6967669927618, 162592868, 1]
def w12cc_4 : List ℤ := [196530286480502, 59821750289, 373208032, 6, 0]
def w12cc_5 : List ℤ := [168522338443573, 10002098374247, 198973418, 0, 0, 0]
def w12cc_6 : List ℤ := [114420458791057, 10581335470709, 197083190, 11, 0, 0, 0]
def w12cc_7 : List ℤ := [10420026177821, 1564284276, 127850571, 13, 0, 0, 0, 0]
def w12cc_8 : List ℤ := [8812912210095, 251694704495130, 49444677, 0, 0, 0, 0, 0]
def w12cc_9 : List ℤ := [242529617865211, 76022188753946, 8495775861, 38, 0, 0, 0, 0]
def w12cc_10 : List ℤ := [241305973192798, 1879999152148, 10629219583, 114, 0, 0, 0, 0]
def w12cc_11 : List ℤ := [202267042782734, 3530112185847, 363444808, 97, 0, 0, 0, 0]
def w12cc_12 : List ℤ := [201220443116799, 33994482465, 274162487, 7, 0, 0, 0, 0]
def w12cc_13 : List ℤ := [256192929205110, 5898795222655, 333020624, 0, 0, 0, 0, 0]
def w12cc_14 : List ℤ := [106776237758159, 95617685912, 543476861, 14, 0, 0, 0, 0]
def w12cc_15 : List ℤ := [270700092968549, 20991867699369, 99011594, 0, 0, 0, 0, 0]
def w12cc_16 : List ℤ := [201633681778716, 3596970283453, 1220526857, 24, 0, 0, 0, 0]
def w12cc_17 : List ℤ := [118615493805867, 9790169690617, 288057481, 26, 0, 0, 0, 0]
def w12cc_18 : List ℤ := [146023757322776, 6169286335, 165212140, 22, 0, 0, 0, 0]
def w12cc_19 : List ℤ := [145837015325160, 11330353201256, 397760937, 0, 0, 0, 0, 0]
def w12cc_20 : List ℤ := [243590497654823, 14750557584606, 334742522, 49, 0, 0, 0, 0]
def w12cc_21 : List ℤ := [223978956801686, 2951951648223, 862845725, 55, 0, 0, 0, 0]
def w12cc_22 : List ℤ := [207528137798349, 58408813827, 455388822, 19, 0, 0, 0, 0]
def w12cc_23 : List ℤ := [40099640293210, 18484079432220, 441946791, 0, 0, 0, 0, 0]
def w12cc_24 : List ℤ := [190394723931412, 76147461520, 67004793, 77, 0, 0, 0, 0]
def w12cc_25 : List ℤ := [220186312349164, 6132386777762, 2249423773, 0, 0, 0, 0, 0]
def w12cc_26 : List ℤ := [238808128265964, 3675742590672, 636201556, 150, 0, 0, 0, 0]
def w12cc_27 : List ℤ := [256144068786374, 4220853234792, 658635574, 23, 0, 0, 0, 0]
def w12cc_28 : List ℤ := [17939806691116, 12158238087675, 715579907, 26, 0, 0, 0, 0]
def w12cc_29 : List ℤ := [209365840463797, 345234380784, 48685017, 80, 0, 0, 0, 0]
def w12cc_30 : List ℤ := [162185805301471, 4655100813262, 6935035609, 0, 0, 0, 0, 0]
def w12cc_31 : List ℤ := [239660399674105, 13827994725241, 389682174, 376, 0, 0, 0, 0]
def w12cc_32 : List ℤ := [225446120667269, 119695899852, 1050290969, 78, 0, 0, 0, 0]
def w12cc_33 : List ℤ := [242080889969556, 6130487449567, 648473376, 1, 0, 0, 0, 0]
def w12cc_34 : List ℤ := [212166153902617, 4131381459255, 812921339, 47, 0, 0, 0, 0]
def w12cc_35 : List ℤ := [229676237232410, 3613007716835, 611297421, 38, 0, 0, 0, 0]
def w12cc_36 : List ℤ := [27041931694898, 57866756356, 828864249, 29, 0, 0, 0, 0]
def w12cc_37 : List ℤ := [180344067664968, 122060457058990, 71142571, 1, 0, 0, 0, 0]
def w12cc_38 : List ℤ := [148935812177822, 16491452914964, 6202836400, 147, 0, 0, 0, 0]
def w12cc_39 : List ℤ := [239828974914471, 4435720247996, 499160838, 1184, 0, 0, 0, 0]
def w12cc_40 : List ℤ := [238157571105253, 2956022378420, 1426424510, 41, 0, 0, 0, 0]
def w12cc_41 : List ℤ := [222665592057024, 129201816884, 897983361, 57, 0, 0, 0, 0]
def w12cc_42 : List ℤ := [261380482012849, 4353835911881, 816734590, 2, 0, 0, 0, 0]
def w12cc_43 : List ℤ := [270851282510096, 1866837464378, 1209393106, 55, 0, 0, 0, 0]
def w12cc_44 : List ℤ := [214612190159204, 930045342276, 1131084307, 31, 0, 0, 0, 0]
def w12cc_45 : List ℤ := [226533528764632, 9514779297841, 725924508, 14, 0, 0, 0, 0]
def w12cc_46 : List ℤ := [8179378346957, 22019598450053, 1472616086, 166, 0, 0, 0, 0]
def w12cc_47 : List ℤ := [20213068803844, 34096034509, 121877596, 383, 0, 0, 0, 0]
def w12cc_48 : List ℤ := [94171390549450, 261724326904680, 3353416221, 0, 0, 0, 0, 0]
def w12cc_49 : List ℤ := [164925668978725, 1730096558779, 24738943739, 11686, 0, 0, 0, 0]
def w12cc_50 : List ℤ := [76257186782404, 31430811328702, 1483933594, 229, 0, 0, 0, 0]
def w12cc_51 : List ℤ := [272423934892130, 2892337821306, 312625226, 1103, 0, 0, 0, 0]
def w12cc_52 : List ℤ := [260857404350541, 2108361720161, 4795442720, 28, 0, 0, 0, 0]
def w12cc_53 : List ℤ := [271480736321913, 1188037643693, 1268406107, 166, 0, 0, 0, 0]
def w12cc_54 : List ℤ := [180533379801954, 448263861551, 1461590374, 26, 0, 0, 0, 0]
def w12cc_55 : List ℤ := [186782491435451, 9687269410133, 680200296, 11, 0, 0, 0, 0]
def w12cc_56 : List ℤ := [227505830809437, 14113849171149, 1114947993, 165, 0, 0, 0, 0]
def w12cc_57 : List ℤ := [164499015302122, 9093422119840, 1584710807, 390, 0, 0, 0, 0]
def w12cc_58 : List ℤ := [205163157764356, 8369226711832, 747667472, 308, 0, 0, 0, 0]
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
def w12Sigma : ℤ := 135898136040259993190205
def w12Mu : ℤ := 182579534878741012556
def w12C (k i : ℕ) : ℤ := w12ccT.get2 i (i - k)
def w12Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 255, 256, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181]
def w12wt (i : ℕ) : ℕ := w12Wt.getD i 1
theorem w12_check : gramBandCheck 59 (64 + 2 * 8) 48 8 8 (scaleBand w12wt w12mbT.get2)
    (scaleBand w12wt w12rbT.get2) (scaleFar w12wt 256 (fun i => w12farT.get2 i 0)) w12Sigma w12C w12Mu = true := by decide +kernel
theorem w12_wt : ∀ i < 59, 0 < w12wt i ∧ w12wt i ≤ 256 := by decide +kernel
theorem w12_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 59, ∀ j < 59, near 8 i j → |W i j - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 59, ∑ j ∈ (range 59).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w12farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w12Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 59, x i ^ 2 ≤ qform 59 W x :=
  gramBand_scaled w12wt 256 (fun i hi => (w12_wt i hi).1) (fun i hi => (w12_wt i hi).2) (by decide)
    (by decide) (by decide) w12_check W hWs hnear hfar x

def w13mb_0 : List ℤ := [23084706067137431188, 8616613544101206, 121853444920639, 58550340, 0, 0, 0, 0]
def w13mb_1 : List ℤ := [20372479413171080395, 1593051883537921648, 107167556259972, 30600977, 0, 0, 0, 0]
def w13mb_2 : List ℤ := [17431957401494724292, 801011160502545128, 118788575364988, 757754, 0, 0, 0, 0]
def w13mb_3 : List ℤ := [18904158007697117550, 19052043977145814, 193478654516346, 15206188, 0, 0, 0, 0]
def w13mb_4 : List ℤ := [30244885003719096144, 359696868092311917, 53381653692037, 66811136, 0, 0, 0, 0]
def w13mb_5 : List ℤ := [8185368048176528508, 1521851434444504259, 245432355157658, 14670702, 0, 0, 0, 0]
def w13mb_6 : List ℤ := [36701124643983336706, 321251576214180608, 250692248785713, 90884911, 0, 0, 0, 0]
def w13mb_7 : List ℤ := [36668433072653686141, 1906136667337538001, 20525607455274, 520528, 0, 0, 0, 0]
def w13mb_8 : List ℤ := [2926012432366788490, 10602518408346752, 192463768272099, 27936343, 0, 0, 0, 0]
def w13mb_9 : List ℤ := [27041755013618227957, 535234616030050900, 253662021532926, 12960631, 0, 0, 0, 0]
def w13mb_10 : List ℤ := [34867742823385684031, 237879288831414313, 236901649820561, 20400400, 0, 0, 0, 0]
def w13mb_11 : List ℤ := [31907818812423170461, 359519978032858642, 258732214583435, 26066553, 0, 0, 0, 0]
def w13mb_12 : List ℤ := [34125827524000661865, 443190949888981936, 274415126080865, 0, 0, 0, 0, 0]
def w13mb_13 : List ℤ := [35409340781962509334, 73529142389125673, 0, 0, 0, 0, 0, 0]
def w13mb_14 : List ℤ := [37384916544427738310, 0, 0, 0, 0, 0, 0, 0]
def w13mbT : RowTree := .node (.node (.node (.node (.leaf w13mb_0) (.leaf w13mb_8)) (.node (.leaf w13mb_4) (.leaf w13mb_12))) (.node (.node (.leaf w13mb_2) (.leaf w13mb_10)) (.node (.leaf w13mb_6) (.leaf w13mb_14)))) (.node (.node (.node (.leaf w13mb_1) (.leaf w13mb_9)) (.node (.leaf w13mb_5) (.leaf w13mb_13))) (.node (.node (.leaf w13mb_3) (.leaf w13mb_11)) (.leaf w13mb_7)))
def w13rb_0 : List ℤ := [1922629686861496321, 94875669325938689, 11528514830337, 3507195, 5, 2, 2, 2]
def w13rb_1 : List ℤ := [1922629686861496321, 95405790696833025, 11787361140737, 3686177, 5, 2, 2, 2]
def w13rb_2 : List ℤ := [1922629686861496321, 95934866108973057, 12050018140161, 3872854, 6, 2, 2, 2]
def w13rb_3 : List ℤ := [1922629686861496321, 96462896367665153, 12316508291073, 4067494, 6, 2, 2, 2]
def w13rb_4 : List ℤ := [1922629686861496321, 96989882278215681, 12586853842945, 4270370, 6, 2, 2, 2]
def w13rb_5 : List ℤ := [1922629686861496321, 97515824645931009, 12861076930561, 4481762, 7, 2, 2, 2]
def w13rb_6 : List ℤ := [1922629686861496321, 98040724544552961, 13139199377409, 4701957, 7, 2, 2, 2]
def w13rb_7 : List ℤ := [1922629686861496321, 98564582913605633, 13421242925057, 4931251, 8, 2, 2, 2]
def w13rb_8 : List ℤ := [1922629686861496321, 99087400692613121, 13707229085697, 5169946, 8, 2, 2, 0]
def w13rb_9 : List ℤ := [1922629686861496321, 99609179223752705, 13997179125761, 5418350, 9, 2, 0, 0]
def w13rb_10 : List ℤ := [1922629686861496321, 100129919446548481, 14291114180609, 5676781, 10, 0, 0, 0]
def w13rb_11 : List ℤ := [1922629686861496321, 100649622837395457, 14589055156225, 5945563, 0, 0, 0, 0]
def w13rb_12 : List ℤ := [1922629686861496321, 101168290604253185, 14891022843905, 0, 0, 0, 0, 0]
def w13rb_13 : List ℤ := [1922629686861496321, 101685924089298945, 0, 0, 0, 0, 0, 0]
def w13rb_14 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w13rbT : RowTree := .node (.node (.node (.node (.leaf w13rb_0) (.leaf w13rb_8)) (.node (.leaf w13rb_4) (.leaf w13rb_12))) (.node (.node (.leaf w13rb_2) (.leaf w13rb_10)) (.node (.leaf w13rb_6) (.leaf w13rb_14)))) (.node (.node (.node (.leaf w13rb_1) (.leaf w13rb_9)) (.node (.leaf w13rb_5) (.leaf w13rb_13))) (.node (.node (.leaf w13rb_3) (.leaf w13rb_11)) (.leaf w13rb_7)))
def w13cc_0 : List ℤ := [138810274935051]
def w13cc_1 : List ℤ := [127489667521852, 66652258616]
def w13cc_2 : List ℤ := [113644590588840, 13416980415599, 942575326]
def w13cc_3 : List ℤ := [120902691492661, 7568042351141, 902585202, 453]
def w13cc_4 : List ℤ := [163861487153355, 169131739385, 1122343417, 258, 0]
def w13cc_5 : List ℤ := [56193442748007, 2356998507241, 1718291965, 7, 0, 0]
def w13cc_6 : List ℤ := [181480195055903, 29079455372335, 349796131, 135, 0, 0, 0]
def w13cc_7 : List ℤ := [183398523031149, 1899958720405, 4689710592, 438, 0, 0, 0, 0]
def w13cc_8 : List ℤ := [5864070286913, 22319654597625, 2966480659, 561, 0, 0, 0, 0]
def w13cc_9 : List ℤ := [152591549444814, 3882295337236, 120171100, 538, 0, 0, 0, 0]
def w13cc_10 : List ℤ := [178307113604880, 3764495229990, 70482237577, 3, 0, 0, 0, 0]
def w13cc_11 : List ℤ := [169192948965031, 1432439889252, 1784944730, 10231, 0, 0, 0, 0]
def w13cc_12 : List ℤ := [176078259110466, 2281593859755, 1426590359, 91, 0, 0, 0, 0]
def w13cc_13 : List ℤ := [179940322819199, 2702598918143, 1641980955, 123, 0, 0, 0, 0]
def w13cc_14 : List ℤ := [186052460205933, 438738753354, 1673409307, 165, 0, 0, 0, 0]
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
def w13Sigma : ℤ := 183633016879541550566604
def w13Mu : ℤ := 51154017818488222206036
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

def w14mb_0 : List ℤ := [9452455397041531305, 1913400478641638689, 261121327798944, 43809454, 0, 0, 0, 0]
def w14mb_1 : List ℤ := [30456483669608006562, 589396493074931989, 228717020266840, 19446954, 0, 0, 0, 0]
def w14mb_2 : List ℤ := [26148817265825401008, 251990756949568517, 308915521050919, 47969793, 0, 0, 0, 0]
def w14mb_3 : List ℤ := [34669159039056399532, 596528064546479636, 243633229705025, 1195108, 0, 0, 0, 0]
def w14mb_4 : List ℤ := [26794032587815463530, 14104862133816377, 146737968953882, 127946462, 0, 0, 0, 0]
def w14mb_5 : List ℤ := [15896711754212650875, 1463405355909602960, 301240461574265, 2447000, 0, 0, 0, 0]
def w14mb_6 : List ℤ := [31899255601846428662, 26679431490339903, 74930508554469, 166730065, 0, 0, 0, 0]
def w14mb_7 : List ℤ := [7820933357922335035, 1766891040328598560, 370041201057369, 200476566, 0, 0, 0, 0]
def w14mb_8 : List ℤ := [37779947825288989578, 2051706056009607195, 51141282691103, 94139127, 0, 0, 0, 0]
def w14mb_9 : List ℤ := [5103946141171725100, 931926083070592523, 198176498409276, 590397, 0, 0, 0, 0]
def w14mb_10 : List ℤ := [19444414235735221967, 5571736310778696, 139340364721730, 143283760, 0, 0, 0, 0]
def w14mb_11 : List ℤ := [13487387310923940413, 1306055236154614154, 185470571781535, 142404308, 0, 0, 0, 0]
def w14mb_12 : List ℤ := [17617962375431071190, 1252867707751248577, 389449215594251, 77609067, 0, 0, 0, 0]
def w14mb_13 : List ℤ := [36228699647451364132, 662918461575908586, 295514521029612, 12299952, 0, 0, 0, 0]
def w14mb_14 : List ℤ := [26966905785462434476, 101576002580480982, 407259691778819, 85256359, 0, 0, 0, 0]
def w14mb_15 : List ℤ := [36565028949282013460, 676519502076730569, 330167115028543, 0, 0, 0, 0, 0]
def w14mb_16 : List ℤ := [29073129781198496636, 718714478242733957, 0, 0, 0, 0, 0, 0]
def w14mb_17 : List ℤ := [24867877878536779884, 0, 0, 0, 0, 0, 0, 0]
def w14mbT : RowTree := .node (.node (.node (.node (.node (.leaf w14mb_0) (.leaf w14mb_16)) (.leaf w14mb_8)) (.node (.leaf w14mb_4) (.leaf w14mb_12))) (.node (.node (.leaf w14mb_2) (.leaf w14mb_10)) (.node (.leaf w14mb_6) (.leaf w14mb_14)))) (.node (.node (.node (.node (.leaf w14mb_1) (.leaf w14mb_17)) (.leaf w14mb_9)) (.node (.leaf w14mb_5) (.leaf w14mb_13))) (.node (.node (.leaf w14mb_3) (.leaf w14mb_11)) (.node (.leaf w14mb_7) (.leaf w14mb_15))))
def w14rb_0 : List ℤ := [1922629686861496321, 103746143397085185, 16461973487617, 7794784, 16, 2, 2, 2]
def w14rb_1 : List ℤ := [1922629686861496321, 104258627350560769, 16788525875201, 8145772, 17, 2, 2, 2]
def w14rb_2 : List ℤ := [1922629686861496321, 104770086014812161, 17119244746753, 8509993, 18, 2, 2, 2]
def w14rb_3 : List ℤ := [1922629686861496321, 105280521134669825, 17454149271553, 8887846, 20, 2, 2, 2]
def w14rb_4 : List ℤ := [1922629686861496321, 105789934454964225, 17793258520577, 9279738, 21, 2, 2, 2]
def w14rb_5 : List ℤ := [1922629686861496321, 106298327720525825, 18136591237121, 9686084, 23, 2, 2, 2]
def w14rb_6 : List ℤ := [1922629686861496321, 106805702541967361, 18484166131713, 10107308, 24, 2, 2, 2]
def w14rb_7 : List ℤ := [1922629686861496321, 107312061066772481, 18836001652737, 10543843, 26, 2, 2, 2]
def w14rb_8 : List ℤ := [1922629686861496321, 107817404905553921, 19192116051969, 10996132, 28, 2, 2, 2]
def w14rb_9 : List ℤ := [1922629686861496321, 108321736205795329, 19552527450113, 11464628, 30, 2, 2, 2]
def w14rb_10 : List ℤ := [1922629686861496321, 108825056309673985, 19917253738497, 11949790, 32, 2, 2, 2]
def w14rb_11 : List ℤ := [1922629686861496321, 109327368035762177, 20286312611841, 12452089, 35, 2, 2, 0]
def w14rb_12 : List ℤ := [1922629686861496321, 109828672592019457, 20659721666561, 12972006, 37, 2, 0, 0]
def w14rb_13 : List ℤ := [1922629686861496321, 110328972394364929, 21037498138625, 13510030, 40, 0, 0, 0]
def w14rb_14 : List ℤ := [1922629686861496321, 110828269321846785, 21419659296769, 14066661, 0, 0, 0, 0]
def w14rb_15 : List ℤ := [1922629686861496321, 111326565656166401, 21806222082049, 0, 0, 0, 0, 0]
def w14rb_16 : List ℤ := [1922629686861496321, 111823863276371969, 0, 0, 0, 0, 0, 0]
def w14rb_17 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w14rbT : RowTree := .node (.node (.node (.node (.node (.leaf w14rb_0) (.leaf w14rb_16)) (.leaf w14rb_8)) (.node (.leaf w14rb_4) (.leaf w14rb_12))) (.node (.node (.leaf w14rb_2) (.leaf w14rb_10)) (.node (.leaf w14rb_6) (.leaf w14rb_14)))) (.node (.node (.node (.node (.leaf w14rb_1) (.leaf w14rb_17)) (.leaf w14rb_9)) (.node (.leaf w14rb_5) (.leaf w14rb_13))) (.node (.node (.leaf w14rb_3) (.leaf w14rb_11)) (.node (.leaf w14rb_7) (.leaf w14rb_15))))
def w14cc_0 : List ℤ := [103044039031445]
def w14cc_1 : List ℤ := [266021716386524, 56252244437632]
def w14cc_2 : List ℤ := [246645567648539, 6710304970792, 7676730994]
def w14cc_3 : List ℤ := [294411148971262, 3094982537168, 2604582980, 1288]
def w14cc_4 : List ℤ := [250578960844791, 6138053319079, 3794226595, 221, 0]
def w14cc_5 : List ℤ := [172661564047203, 170460856775, 2506912176, 589, 0, 0]
def w14cc_6 : List ℤ := [278617740383282, 25675906787401, 1774004635, 12, 0, 0, 0]
def w14cc_7 : List ℤ := [73082293547446, 289597517912, 5285358910, 1547, 0, 0, 0, 0]
def w14cc_8 : List ℤ := [301113602319286, 73241028008818, 814716971, 43, 0, 0, 0, 0]
def w14cc_9 : List ℤ := [20039257005046, 24573364128419, 18264015588, 2159, 0, 0, 0, 0]
def w14cc_10 : List ℤ := [111095711176453, 167747700029724, 514513040, 8310, 0, 0, 0, 0]
def w14cc_11 : List ℤ := [149982757680887, 98069595029, 35672116453, 947, 0, 0, 0, 0]
def w14cc_12 : List ℤ := [185227066994908, 26380135361222, 3799587775, 106, 0, 0, 0, 0]
def w14cc_13 : List ℤ := [301598226328958, 20490205210612, 3746196264, 3907, 0, 0, 0, 0]
def w14cc_14 : List ℤ := [251547774250505, 6658247831528, 6369468675, 2876, 0, 0, 0, 0]
def w14cc_15 : List ℤ := [303961616058449, 1223205977553, 2968293772, 1269, 0, 0, 0, 0]
def w14cc_16 : List ℤ := [263912442422053, 6742441000295, 4904647496, 124, 0, 0, 0, 0]
def w14cc_17 : List ℤ := [239217540572757, 8249905096689, 3290575956, 1027, 0, 0, 0, 0]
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
def w14Sigma : ℤ := 319150686300682492162488
def w14Mu : ℤ := 181250815909921053709873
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

def w15mb_0 : List ℤ := [33645775440415434802, 1369708162810172149, 239276968118516, 287460014, 0, 0, 0, 0]
def w15mb_1 : List ℤ := [19287616112806122327, 1846962133954275749, 94663185237259, 89631, 0, 0, 0, 0]
def w15mb_2 : List ℤ := [7490697373570328273, 555176849311185, 90503536263678, 328508977, 0, 0, 0, 0]
def w15mb_3 : List ℤ := [7085871661697558019, 1963843896699841492, 470615088310386, 71101981, 0, 0, 0, 0]
def w15mb_4 : List ℤ := [36121572391994313911, 411076379363714066, 486718723697818, 31712353, 0, 0, 0, 0]
def w15mb_5 : List ℤ := [36710861382890260128, 177200654270848168, 481216641788164, 48268512, 0, 0, 0, 0]
def w15mb_6 : List ℤ := [35714035469498437237, 259641097708747052, 406704400402991, 531855042, 0, 0, 0, 0]
def w15mb_7 : List ℤ := [29713249583924853109, 2782578006516492102, 51416072043566, 75898069, 0, 0, 0, 0]
def w15mb_8 : List ℤ := [3675533698785554067, 386931666086785220, 465130429515121, 8862223, 0, 0, 0, 0]
def w15mb_9 : List ℤ := [32802452235802500284, 43084780276322885, 248691636393306, 254741556, 0, 0, 0, 0]
def w15mb_10 : List ℤ := [17304903259324757791, 1203693811042003739, 122184781419282, 446347835, 0, 0, 0, 0]
def w15mb_11 : List ℤ := [8371069989194687639, 2046932285727965055, 566712184124122, 508430667, 0, 0, 0, 0]
def w15mb_12 : List ℤ := [38089936980024267683, 2262319661033024229, 77549989717918, 27433435, 0, 0, 0, 0]
def w15mb_13 : List ℤ := [5112231381986680341, 119101198222053791, 564958222580634, 166259056, 0, 0, 0, 0]
def w15mb_14 : List ℤ := [36781610915847818892, 695104394192769039, 474054721707938, 7848055, 0, 0, 0, 0]
def w15mb_15 : List ℤ := [30340520395524943435, 31480317094556777, 277820195017533, 365970462, 0, 0, 0, 0]
def w15mb_16 : List ℤ := [17556612863651179731, 1429708003568197316, 590645594359837, 32092052, 0, 0, 0, 0]
def w15mb_17 : List ℤ := [36660189318599730613, 121020120767094077, 410212342480766, 262445138, 0, 0, 0, 0]
def w15mb_18 : List ℤ := [25108941809004516039, 962698823898363270, 613129744457725, 160204496, 0, 0, 0, 0]
def w15mb_19 : List ℤ := [36895266216191821413, 572849906046892396, 592764937527401, 0, 0, 0, 0, 0]
def w15mb_20 : List ℤ := [35108907256200087594, 2407394920067419128, 0, 0, 0, 0, 0, 0]
def w15mb_21 : List ℤ := [2124286735298755712, 0, 0, 0, 0, 0, 0, 0]
def w15mbT : RowTree := .node (.node (.node (.node (.node (.leaf w15mb_0) (.leaf w15mb_16)) (.leaf w15mb_8)) (.node (.node (.leaf w15mb_4) (.leaf w15mb_20)) (.leaf w15mb_12))) (.node (.node (.node (.leaf w15mb_2) (.leaf w15mb_18)) (.leaf w15mb_10)) (.node (.leaf w15mb_6) (.leaf w15mb_14)))) (.node (.node (.node (.node (.leaf w15mb_1) (.leaf w15mb_17)) (.leaf w15mb_9)) (.node (.node (.leaf w15mb_5) (.leaf w15mb_21)) (.leaf w15mb_13))) (.node (.node (.node (.leaf w15mb_3) (.leaf w15mb_19)) (.leaf w15mb_11)) (.node (.leaf w15mb_7) (.leaf w15mb_15))))
def w15rb_0 : List ℤ := [1922629686861496321, 113803110102597633, 23805642244097, 17826421, 64, 2, 2, 2]
def w15rb_1 : List ℤ := [1922629686861496321, 114295446498705409, 24218961313793, 18528130, 69, 2, 2, 2]
def w15rb_2 : List ℤ := [1922629686861496321, 114786797736689665, 24636795912193, 19252806, 73, 2, 2, 2]
def w15rb_3 : List ℤ := [1922629686861496321, 115277165561380865, 25059161571329, 20001043, 78, 2, 2, 2]
def w15rb_4 : List ℤ := [1922629686861496321, 115766552120262657, 25486073593857, 20773444, 84, 2, 2, 2]
def w15rb_5 : List ℤ := [1922629686861496321, 116254959963471873, 25917547249665, 21570621, 89, 2, 2, 2]
def w15rb_6 : List ℤ := [1922629686861496321, 116742391506927617, 26353597579265, 22393201, 95, 2, 2, 2]
def w15rb_7 : List ℤ := [1922629686861496321, 117228848898113537, 26794239295489, 23241820, 102, 2, 2, 2]
def w15rb_8 : List ℤ := [1922629686861496321, 117714334150295553, 27239487340545, 24117126, 109, 2, 2, 2]
def w15rb_9 : List ℤ := [1922629686861496321, 118198850350481409, 27689356001281, 25019776, 116, 2, 2, 2]
def w15rb_10 : List ℤ := [1922629686861496321, 118682399243501569, 28143859695617, 25950443, 123, 2, 2, 2]
def w15rb_11 : List ℤ := [1922629686861496321, 119164983513710593, 28603012644865, 26909806, 132, 2, 2, 2]
def w15rb_12 : List ℤ := [1922629686861496321, 119646605308592129, 29066828775425, 27898561, 140, 2, 2, 2]
def w15rb_13 : List ℤ := [1922629686861496321, 120127267312500737, 29535322046465, 28917411, 149, 2, 2, 2]
def w15rb_14 : List ℤ := [1922629686861496321, 120606971807137793, 30008505991169, 29967075, 159, 2, 2, 2]
def w15rb_15 : List ℤ := [1922629686861496321, 121085721074204673, 30486394175489, 31048281, 169, 2, 2, 0]
def w15rb_16 : List ℤ := [1922629686861496321, 121563518200709121, 30968999837697, 32161771, 180, 2, 0, 0]
def w15rb_17 : List ℤ := [1922629686861496321, 122040364528828417, 31456336412673, 33308298, 192, 0, 0, 0]
def w15rb_18 : List ℤ := [1922629686861496321, 122516263279788033, 31948416614401, 34488626, 0, 0, 0, 0]
def w15rb_19 : List ℤ := [1922629686861496321, 122991217137942529, 32445253484545, 0, 0, 0, 0, 0]
def w15rb_20 : List ℤ := [1922629686861496321, 123465227713904641, 0, 0, 0, 0, 0, 0]
def w15rb_21 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w15rbT : RowTree := .node (.node (.node (.node (.node (.leaf w15rb_0) (.leaf w15rb_16)) (.leaf w15rb_8)) (.node (.node (.leaf w15rb_4) (.leaf w15rb_20)) (.leaf w15rb_12))) (.node (.node (.node (.leaf w15rb_2) (.leaf w15rb_18)) (.leaf w15rb_10)) (.node (.leaf w15rb_6) (.leaf w15rb_14)))) (.node (.node (.node (.node (.leaf w15rb_1) (.leaf w15rb_17)) (.leaf w15rb_9)) (.node (.node (.leaf w15rb_5) (.leaf w15rb_21)) (.leaf w15rb_13))) (.node (.node (.node (.leaf w15rb_3) (.leaf w15rb_19)) (.leaf w15rb_11)) (.node (.leaf w15rb_7) (.leaf w15rb_15))))
def w15cc_0 : List ℤ := [22650241002128]
def w15cc_1 : List ℤ := [16407211559739, 1014553871735]
def w15cc_2 : List ℤ := [8289917191747, 1888602626871, 177234378]
def w15cc_3 : List ℤ := [8092046267351, 1101519936, 96797953, 213]
def w15cc_4 : List ℤ := [23152209386414, 4071631816589, 183161947, 0, 0]
def w15cc_5 : List ℤ := [23714648639131, 297714326159, 975724894, 665, 0, 0]
def w15cc_6 : List ℤ := [23360589247825, 125358325710, 352700013, 147, 0, 0, 0]
def w15cc_7 : List ℤ := [21095147297532, 186468417180, 340442553, 23, 0, 0, 0, 0]
def w15cc_8 : List ℤ := [1812697961851, 2213014070411, 292088847, 34, 0, 0, 0, 0]
def w15cc_9 : List ℤ := [22000249442720, 3581151290327, 40891797, 382, 0, 0, 0, 0]
def w15cc_10 : List ℤ := [15388716139640, 32155360382, 4304960735, 60, 0, 0, 0, 0]
def w15cc_11 : List ℤ := [9229866123867, 1312300830309, 189650259, 82, 0, 0, 0, 0]
def w15cc_12 : List ℤ := [23909256405829, 3720709468962, 133209323, 194, 0, 0, 0, 0]
def w15cc_13 : List ℤ := [5448521944068, 1587317990986, 1030118092, 487, 0, 0, 0, 0]
def w15cc_14 : List ℤ := [23735614124361, 366723337428, 54416978, 924, 0, 0, 0, 0]
def w15cc_15 : List ℤ := [21335248377736, 491298794249, 1739632546, 19, 0, 0, 0, 0]
def w15cc_16 : List ℤ := [15522214601283, 24747190477, 335079524, 512, 0, 0, 0, 0]
def w15cc_17 : List ℤ := [23644039320511, 1545302342641, 218467080, 6, 0, 0, 0, 0]
def w15cc_18 : List ℤ := [19173087283385, 85831111903, 638400445, 288, 0, 0, 0, 0]
def w15cc_19 : List ℤ := [23750764140989, 842398560511, 291076365, 35, 0, 0, 0, 0]
def w15cc_20 : List ℤ := [28525745313655, 507373521496, 672736975, 234, 0, 0, 0, 0]
def w15cc_21 : List ℤ := [589749881678, 28406221113023, 6699537054, 2243, 0, 0, 0, 0]
def w15ccT : RowTree := .node (.node (.node (.node (.node (.leaf w15cc_0) (.leaf w15cc_16)) (.leaf w15cc_8)) (.node (.node (.leaf w15cc_4) (.leaf w15cc_20)) (.leaf w15cc_12))) (.node (.node (.node (.leaf w15cc_2) (.leaf w15cc_18)) (.leaf w15cc_10)) (.node (.leaf w15cc_6) (.leaf w15cc_14)))) (.node (.node (.node (.node (.leaf w15cc_1) (.leaf w15cc_17)) (.leaf w15cc_9)) (.node (.node (.leaf w15cc_5) (.leaf w15cc_21)) (.leaf w15cc_13))) (.node (.node (.node (.leaf w15cc_3) (.leaf w15cc_19)) (.leaf w15cc_11)) (.node (.leaf w15cc_7) (.leaf w15cc_15))))
def w15far_0 : List ℤ := [28]
def w15far_1 : List ℤ := [26]
def w15far_2 : List ℤ := [24]
def w15far_3 : List ℤ := [22]
def w15far_4 : List ℤ := [20]
def w15far_5 : List ℤ := [18]
def w15far_6 : List ℤ := [16]
def w15far_7 : List ℤ := [14]
def w15far_8 : List ℤ := [14]
def w15far_9 : List ℤ := [14]
def w15far_10 : List ℤ := [14]
def w15far_11 : List ℤ := [14]
def w15far_12 : List ℤ := [14]
def w15far_13 : List ℤ := [14]
def w15far_14 : List ℤ := [14]
def w15far_15 : List ℤ := [16]
def w15far_16 : List ℤ := [18]
def w15far_17 : List ℤ := [20]
def w15far_18 : List ℤ := [22]
def w15far_19 : List ℤ := [24]
def w15far_20 : List ℤ := [26]
def w15far_21 : List ℤ := [28]
def w15farT : RowTree := .node (.node (.node (.node (.node (.leaf w15far_0) (.leaf w15far_16)) (.leaf w15far_8)) (.node (.node (.leaf w15far_4) (.leaf w15far_20)) (.leaf w15far_12))) (.node (.node (.node (.leaf w15far_2) (.leaf w15far_18)) (.leaf w15far_10)) (.node (.leaf w15far_6) (.leaf w15far_14)))) (.node (.node (.node (.node (.leaf w15far_1) (.leaf w15far_17)) (.leaf w15far_9)) (.node (.node (.leaf w15far_5) (.leaf w15far_21)) (.leaf w15far_13))) (.node (.node (.node (.leaf w15far_3) (.leaf w15far_19)) (.leaf w15far_11)) (.node (.leaf w15far_7) (.leaf w15far_15))))
def w15Sigma : ℤ := 32486253155101749139686195
def w15Mu : ℤ := 67511532421648669129910
def w15C (k i : ℕ) : ℤ := w15ccT.get2 i (i - k)
def w15Wt : List ℕ := [256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 321, 4096]
def w15wt (i : ℕ) : ℕ := w15Wt.getD i 1
theorem w15_check : gramBandCheck 22 (64 + 2 * 12) 48 8 8 (scaleBand w15wt w15mbT.get2)
    (scaleBand w15wt w15rbT.get2) (scaleFar w15wt 4096 (fun i => w15farT.get2 i 0)) w15Sigma w15C w15Mu = true := by decide +kernel
theorem w15_wt : ∀ i < 22, 0 < w15wt i ∧ w15wt i ≤ 4096 := by decide +kernel
theorem w15_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 22, ∀ j < 22, near 8 i j → |W i j - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 22, ∑ j ∈ (range 22).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w15farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w15Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 22, x i ^ 2 ≤ qform 22 W x :=
  gramBand_scaled w15wt 4096 (fun i hi => (w15_wt i hi).1) (fun i hi => (w15_wt i hi).2) (by decide)
    (by decide) (by decide) w15_check W hWs hnear hfar x

def w16mb_0 : List ℤ := [31545065327089323874, 127458585720827391, 657129788111377, 536967486, 0, 0, 0, 0]
def w16mb_1 : List ℤ := [36109731594958887646, 1599160992049551473, 312552054684838, 47937184, 0, 0, 0, 0]
def w16mb_2 : List ℤ := [16880961042711135339, 139315664050306645, 690331967303468, 215483880, 0, 0, 0, 0]
def w16mb_3 : List ℤ := [36813559721609369085, 604830122647765364, 633813121369699, 34919341, 0, 0, 0, 0]
def w16mb_4 : List ℤ := [33277612767007564726, 94949054002044347, 628398852485157, 175192124, 0, 0, 0, 0]
def w16mb_5 : List ℤ := [32562154192805096052, 460245061940147068, 91262693851954, 1111768174, 0, 0, 0, 0]
def w16mb_6 : List ℤ := [4671731243361006817, 2853905266055479631, 658521259604216, 263809594, 0, 0, 0, 0]
def w16mb_7 : List ℤ := [33088111255185360935, 660585125826354369, 612587234215425, 924324839, 0, 0, 0, 0]
def w16mb_8 : List ℤ := [30341456446482928248, 2242323126036027131, 136721773049362, 22045484, 0, 0, 0, 0]
def w16mb_9 : List ℤ := [6662486406332172139, 52343475698417078, 689207779921645, 194193749, 0, 0, 0, 0]
def w16mb_10 : List ℤ := [33227565110794964538, 441926079308473950, 290148046128380, 746086804, 0, 0, 0, 0]
def w16mb_11 : List ℤ := [13811297823830501501, 1655324530841364876, 511112122171891, 1296504963, 0, 0, 0, 0]
def w16mb_12 : List ℤ := [23971977307720298106, 2804661703962379732, 255155768765097, 5039667, 0, 0, 0, 0]
def w16mb_13 : List ℤ := [11756790688373020656, 10669783580199761, 471449728161700, 848459437, 0, 0, 0, 0]
def w16mb_14 : List ℤ := [21505011641807157760, 1734458396027785874, 693124539338795, 1170432602, 0, 0, 0, 0]
def w16mb_15 : List ℤ := [31107068966049351982, 2331764671693414323, 145912268550954, 4630654, 0, 0, 0, 0]
def w16mb_16 : List ℤ := [6446123843562156590, 9047342155557801, 480319748045219, 626740916, 0, 0, 0, 0]
def w16mb_17 : List ℤ := [21021717178693199460, 1176280453258967633, 432350371251325, 746861043, 0, 0, 0, 0]
def w16mb_18 : List ℤ := [18668298617676028758, 1364755836333124663, 657677614576323, 679279452, 0, 0, 0, 0]
def w16mb_19 : List ℤ := [27997399870643450672, 1210861305667617037, 811319379474216, 1247051383, 0, 0, 0, 0]
def w16mb_20 : List ℤ := [34018747106749811718, 2169177714284990446, 221703119439974, 339719288, 0, 0, 0, 0]
def w16mb_21 : List ℤ := [9155180385554295725, 577274957000120133, 768026291681054, 25830123, 0, 0, 0, 0]
def w16mb_22 : List ℤ := [31344456111392031800, 42186168976231544, 185504900462163, 1900077044, 0, 0, 0, 0]
def w16mb_23 : List ℤ := [7496309037902247488, 3046428075411731220, 727143746797009, 34521798, 0, 0, 0, 0]
def w16mb_24 : List ℤ := [28891222628122319650, 53917681513989709, 725906369064822, 514916113, 0, 0, 0, 0]
def w16mb_25 : List ℤ := [28526470094142213609, 780124050091543356, 743034444303521, 1149562980, 0, 0, 0, 0]
def w16mb_26 : List ℤ := [28819578884477390991, 1704138076719236916, 657341487429936, 451458388, 0, 0, 0, 0]
def w16mb_27 : List ℤ := [25109904504272684924, 654778796482336501, 822805650510920, 0, 0, 0, 0, 0]
def w16mb_28 : List ℤ := [31040252179416598076, 2106010474620700264, 0, 0, 0, 0, 0, 0]
def w16mb_29 : List ℤ := [10434089224779068963, 0, 0, 0, 0, 0, 0, 0]
def w16mbT : RowTree := .node (.node (.node (.node (.node (.leaf w16mb_0) (.leaf w16mb_16)) (.node (.leaf w16mb_8) (.leaf w16mb_24))) (.node (.node (.leaf w16mb_4) (.leaf w16mb_20)) (.node (.leaf w16mb_12) (.leaf w16mb_28)))) (.node (.node (.node (.leaf w16mb_2) (.leaf w16mb_18)) (.node (.leaf w16mb_10) (.leaf w16mb_26))) (.node (.node (.leaf w16mb_6) (.leaf w16mb_22)) (.leaf w16mb_14)))) (.node (.node (.node (.node (.leaf w16mb_1) (.leaf w16mb_17)) (.node (.leaf w16mb_9) (.leaf w16mb_25))) (.node (.node (.leaf w16mb_5) (.leaf w16mb_21)) (.node (.leaf w16mb_13) (.leaf w16mb_29)))) (.node (.node (.node (.leaf w16mb_3) (.leaf w16mb_19)) (.node (.leaf w16mb_11) (.leaf w16mb_27))) (.node (.node (.leaf w16mb_7) (.leaf w16mb_23)) (.leaf w16mb_15))))
def w16rb_0 : List ℤ := [1922629686861496321, 125351893030404097, 35001225379841, 42324880, 292, 2, 2, 2]
def w16rb_1 : List ℤ := [1922629686861496321, 125821227460722689, 35526862962689, 43764306, 310, 2, 2, 2]
def w16rb_2 : List ℤ := [1922629686861496321, 126289633909669889, 36057342476289, 45244111, 329, 2, 2, 2]
def w16rb_3 : List ℤ := [1922629686861496321, 126757115330035713, 36592675586049, 46765174, 349, 2, 2, 2]
def w16rb_4 : List ℤ := [1922629686861496321, 127223673869303809, 37132873760769, 48328389, 370, 2, 2, 2]
def w16rb_5 : List ℤ := [1922629686861496321, 127689312211828737, 37677948403713, 49934662, 392, 2, 2, 2]
def w16rb_6 : List ℤ := [1922629686861496321, 128154033041965057, 38227910590465, 51584912, 415, 2, 2, 2]
def w16rb_7 : List ℤ := [1922629686861496321, 128617838507196417, 38782771200001, 53280073, 440, 2, 2, 2]
def w16rb_8 : List ℤ := [1922629686861496321, 129080732097183745, 39342541045761, 55021092, 465, 2, 2, 2]
def w16rb_9 : List ℤ := [1922629686861496321, 129542714885668865, 39907231006721, 56808929, 492, 2, 2, 2]
def w16rb_10 : List ℤ := [1922629686861496321, 130003790362312705, 40476851437569, 58644558, 521, 2, 2, 2]
def w16rb_11 : List ℤ := [1922629686861496321, 130463961211469825, 41051412758529, 60528967, 551, 2, 2, 2]
def w16rb_12 : List ℤ := [1922629686861496321, 130923229849059329, 41630925127681, 62463159, 583, 2, 2, 2]
def w16rb_13 : List ℤ := [1922629686861496321, 131381598154129409, 42215398768641, 64448148, 616, 2, 2, 2]
def w16rb_14 : List ℤ := [1922629686861496321, 131839069616340993, 42804843511809, 66484964, 651, 2, 2, 2]
def w16rb_15 : List ℤ := [1922629686861496321, 132295646114742273, 43399269187585, 68574652, 688, 2, 2, 2]
def w16rb_16 : List ℤ := [1922629686861496321, 132751330602123265, 43998685560833, 70718270, 726, 2, 2, 2]
def w16rb_17 : List ℤ := [1922629686861496321, 133206125762838529, 44603102003201, 72916891, 767, 2, 2, 2]
def w16rb_18 : List ℤ := [1922629686861496321, 133660033744371713, 45212527951873, 75171600, 809, 2, 2, 2]
def w16rb_19 : List ℤ := [1922629686861496321, 134113057231077377, 45826972581889, 77483500, 854, 2, 2, 2]
def w16rb_20 : List ℤ := [1922629686861496321, 134565198907310081, 46446445068289, 79853707, 901, 2, 2, 2]
def w16rb_21 : List ℤ := [1922629686861496321, 135016461188988929, 47070954389505, 82283351, 950, 2, 2, 2]
def w16rb_22 : List ℤ := [1922629686861496321, 135466846492033025, 47700509261825, 84773578, 1002, 2, 2, 2]
def w16rb_23 : List ℤ := [1922629686861496321, 135916357769232385, 48335118467073, 87325547, 1056, 2, 2, 0]
def w16rb_24 : List ℤ := [1922629686861496321, 136364997436506113, 48974790459393, 89940434, 1113, 2, 0, 0]
def w16rb_25 : List ℤ := [1922629686861496321, 136812768446644225, 49619533824001, 92619428, 1172, 0, 0, 0]
def w16rb_26 : List ℤ := [1922629686861496321, 137259672141824001, 50269356621825, 95363734, 0, 0, 0, 0]
def w16rb_27 : List ℤ := [1922629686861496321, 137705712280141825, 50924267110401, 0, 0, 0, 0, 0]
def w16rb_28 : List ℤ := [1922629686861496321, 138150891009081345, 0, 0, 0, 0, 0, 0]
def w16rb_29 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w16rbT : RowTree := .node (.node (.node (.node (.node (.leaf w16rb_0) (.leaf w16rb_16)) (.node (.leaf w16rb_8) (.leaf w16rb_24))) (.node (.node (.leaf w16rb_4) (.leaf w16rb_20)) (.node (.leaf w16rb_12) (.leaf w16rb_28)))) (.node (.node (.node (.leaf w16rb_2) (.leaf w16rb_18)) (.node (.leaf w16rb_10) (.leaf w16rb_26))) (.node (.node (.leaf w16rb_6) (.leaf w16rb_22)) (.leaf w16rb_14)))) (.node (.node (.node (.node (.leaf w16rb_1) (.leaf w16rb_17)) (.node (.leaf w16rb_9) (.leaf w16rb_25))) (.node (.node (.leaf w16rb_5) (.leaf w16rb_21)) (.node (.leaf w16rb_13) (.leaf w16rb_29)))) (.node (.node (.node (.leaf w16rb_3) (.leaf w16rb_19)) (.node (.leaf w16rb_11) (.leaf w16rb_27))) (.node (.node (.leaf w16rb_7) (.leaf w16rb_23)) (.leaf w16rb_15))))
def w16cc_0 : List ℤ := [282606567691065]
def w16cc_1 : List ℤ := [305469553347024, 1366292534073]
def w16cc_2 : List ℤ := [186567373852677, 15859162363597, 7044103921]
def w16cc_3 : List ℤ := [308925217276145, 2261884965032, 3099640132, 5756]
def w16cc_4 : List ℤ := [291015585485918, 5931040538704, 11209316589, 475, 0]
def w16cc_5 : List ℤ := [287193816755199, 988269931363, 6215337463, 3499, 0, 0]
def w16cc_6 : List ℤ := [36862270310534, 5780566402418, 7788924430, 408, 0, 0, 0]
def w16cc_7 : List ℤ := [77974882106955, 279264411642145, 962664698, 1824, 0, 0, 0, 0]
def w16cc_8 : List ℤ := [274175678746356, 25433603452056, 64438595235, 11727, 0, 0, 0, 0]
def w16cc_9 : List ℤ := [58902931063607, 24773502846715, 23799529903, 25815, 0, 0, 0, 0]
def w16cc_10 : List ℤ := [290774020158437, 2691410800898, 1510652756, 35911, 0, 0, 0, 0]
def w16cc_11 : List ℤ := [160353086846136, 4603836926797, 35446235145, 244, 0, 0, 0, 0]
def w16cc_12 : List ℤ := [235657239877898, 31272418660799, 3022879856, 9987, 0, 0, 0, 0]
def w16cc_13 : List ℤ := [134925877653775, 36052975467482, 9655965316, 7773, 0, 0, 0, 0]
def w16cc_14 : List ℤ := [221434529327192, 238685152873, 3280054237, 24494, 0, 0, 0, 0]
def w16cc_15 : List ℤ := [278488722323487, 23728767728804, 10585149293, 65, 0, 0, 0, 0]
def w16cc_16 : List ℤ := [52583358053252, 25364138843091, 9482498463, 19050, 0, 0, 0, 0]
def w16cc_17 : List ℤ := [218084025590046, 520464554141, 1587232963, 16012, 0, 0, 0, 0]
def w16cc_18 : List ℤ := [200403898430917, 16339626321861, 27671899738, 50, 0, 0, 0, 0]
def w16cc_19 : List ℤ := [261269899645886, 20629815160778, 6005771785, 36107, 0, 0, 0, 0]
def w16cc_20 : List ℤ := [294497517791191, 14039045771684, 9941769915, 10375, 0, 0, 0, 0]
def w16cc_21 : List ℤ := [105373313158326, 22313187628357, 9407176325, 10268, 0, 0, 0, 0]
def w16cc_22 : List ℤ := [280256110602971, 16595727502225, 2280588260, 14459, 0, 0, 0, 0]
def w16cc_23 : List ℤ := [81057717728487, 454699849866, 22080163650, 3495, 0, 0, 0, 0]
def w16cc_24 : List ℤ := [241699370090177, 113855329668761, 2005197420, 743, 0, 0, 0, 0]
def w16cc_25 : List ℤ := [265091455789173, 662989721388, 27175825848, 20539, 0, 0, 0, 0]
def w16cc_26 : List ℤ := [266607711944645, 8915047851723, 9098334713, 1290, 0, 0, 0, 0]
def w16cc_27 : List ℤ := [244015173202870, 19363441811008, 8491219468, 6454, 0, 0, 0, 0]
def w16cc_28 : List ℤ := [278953642350408, 8128360535531, 7469218434, 13137, 0, 0, 0, 0]
def w16cc_29 : List ℤ := [123898975770933, 22870712196785, 10214974020, 5130, 0, 0, 0, 0]
def w16ccT : RowTree := .node (.node (.node (.node (.node (.leaf w16cc_0) (.leaf w16cc_16)) (.node (.leaf w16cc_8) (.leaf w16cc_24))) (.node (.node (.leaf w16cc_4) (.leaf w16cc_20)) (.node (.leaf w16cc_12) (.leaf w16cc_28)))) (.node (.node (.node (.leaf w16cc_2) (.leaf w16cc_18)) (.node (.leaf w16cc_10) (.leaf w16cc_26))) (.node (.node (.leaf w16cc_6) (.leaf w16cc_22)) (.leaf w16cc_14)))) (.node (.node (.node (.node (.leaf w16cc_1) (.leaf w16cc_17)) (.node (.leaf w16cc_9) (.leaf w16cc_25))) (.node (.node (.leaf w16cc_5) (.leaf w16cc_21)) (.node (.leaf w16cc_13) (.leaf w16cc_29)))) (.node (.node (.node (.leaf w16cc_3) (.leaf w16cc_19)) (.node (.leaf w16cc_11) (.leaf w16cc_27))) (.node (.node (.leaf w16cc_7) (.leaf w16cc_23)) (.leaf w16cc_15))))
def w16far_0 : List ℤ := [44]
def w16far_1 : List ℤ := [42]
def w16far_2 : List ℤ := [40]
def w16far_3 : List ℤ := [38]
def w16far_4 : List ℤ := [36]
def w16far_5 : List ℤ := [34]
def w16far_6 : List ℤ := [32]
def w16far_7 : List ℤ := [30]
def w16far_8 : List ℤ := [30]
def w16far_9 : List ℤ := [30]
def w16far_10 : List ℤ := [30]
def w16far_11 : List ℤ := [30]
def w16far_12 : List ℤ := [30]
def w16far_13 : List ℤ := [30]
def w16far_14 : List ℤ := [30]
def w16far_15 : List ℤ := [30]
def w16far_16 : List ℤ := [30]
def w16far_17 : List ℤ := [30]
def w16far_18 : List ℤ := [30]
def w16far_19 : List ℤ := [30]
def w16far_20 : List ℤ := [30]
def w16far_21 : List ℤ := [30]
def w16far_22 : List ℤ := [30]
def w16far_23 : List ℤ := [32]
def w16far_24 : List ℤ := [34]
def w16far_25 : List ℤ := [36]
def w16far_26 : List ℤ := [38]
def w16far_27 : List ℤ := [40]
def w16far_28 : List ℤ := [42]
def w16far_29 : List ℤ := [44]
def w16farT : RowTree := .node (.node (.node (.node (.node (.leaf w16far_0) (.leaf w16far_16)) (.node (.leaf w16far_8) (.leaf w16far_24))) (.node (.node (.leaf w16far_4) (.leaf w16far_20)) (.node (.leaf w16far_12) (.leaf w16far_28)))) (.node (.node (.node (.leaf w16far_2) (.leaf w16far_18)) (.node (.leaf w16far_10) (.leaf w16far_26))) (.node (.node (.leaf w16far_6) (.leaf w16far_22)) (.leaf w16far_14)))) (.node (.node (.node (.node (.leaf w16far_1) (.leaf w16far_17)) (.node (.leaf w16far_9) (.leaf w16far_25))) (.node (.node (.leaf w16far_5) (.leaf w16far_21)) (.node (.leaf w16far_13) (.leaf w16far_29)))) (.node (.node (.node (.leaf w16far_3) (.leaf w16far_19)) (.node (.leaf w16far_11) (.leaf w16far_27))) (.node (.node (.leaf w16far_7) (.leaf w16far_23)) (.leaf w16far_15))))
def w16Sigma : ℤ := 284922652052153512330567
def w16Mu : ℤ := 144835427308236909953942
def w16C (k i : ℕ) : ℤ := w16ccT.get2 i (i - k)
def w16Wt : List ℕ := [215, 215, 215, 215, 215, 215, 256, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215]
def w16wt (i : ℕ) : ℕ := w16Wt.getD i 1
theorem w16_check : gramBandCheck 30 (64 + 2 * 8) 48 8 8 (scaleBand w16wt w16mbT.get2)
    (scaleBand w16wt w16rbT.get2) (scaleFar w16wt 256 (fun i => w16farT.get2 i 0)) w16Sigma w16C w16Mu = true := by decide +kernel
theorem w16_wt : ∀ i < 30, 0 < w16wt i ∧ w16wt i ≤ 256 := by decide +kernel
theorem w16_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 30, ∀ j < 30, near 8 i j → |W i j - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 30, ∑ j ∈ (range 30).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w16farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 30, x i ^ 2 ≤ qform 30 W x :=
  gramBand_scaled w16wt 256 (fun i hi => (w16_wt i hi).1) (fun i hi => (w16_wt i hi).2) (by decide)
    (by decide) (by decide) w16_check W hWs hnear hfar x

def w17mb_0 : List ℤ := [36962388717645171446, 1664254840716762556, 504434999700475, 128055260, 0, 0, 0, 0]
def w17mb_1 : List ℤ := [17839314098679317386, 159632895958121341, 1049955375591663, 1107285078, 0, 0, 0, 0]
def w17mb_2 : List ℤ := [36734826582722952222, 1340714376350911136, 688064430503771, 50182467, 0, 0, 0, 0]
def w17mb_3 : List ℤ := [23740543159757783293, 59366344368585937, 911620549367861, 600328980, 0, 0, 0, 0]
def w17mb_4 : List ℤ := [31129915371941034547, 687756960343558953, 936425197994414, 621043059, 0, 0, 0, 0]
def w17mb_5 : List ℤ := [31582747929544057930, 694445779915416543, 1028688105000642, 418033785, 0, 0, 0, 0]
def w17mb_6 : List ℤ := [34262196551528863283, 455332847730215065, 329946701740426, 4087738942, 11, 0, 0, 0]
def w17mb_7 : List ℤ := [10874095045016340327, 4366887491251641130, 400279502244012, 2638826484, 2, 0, 0, 0]
def w17mb_8 : List ℤ := [12988032261886046290, 2751652575784754454, 93557613773436, 6263977, 17, 0, 0, 0]
def w17mb_9 : List ℤ := [2993801007794997097, 6433181651130278, 558909125902430, 1600768984, 25, 0, 0, 0]
def w17mb_10 : List ℤ := [17751419618402987593, 1586172588475598260, 787409118032646, 1146014831, 29, 0, 0, 0]
def w17mb_11 : List ℤ := [24699458632465011092, 1107969463783276966, 870505398829335, 1943962413, 31, 0, 0, 0]
def w17mb_12 : List ℤ := [26978576090950907929, 1841242179080242284, 894916827333211, 424207231, 42, 0, 0, 0]
def w17mb_13 : List ℤ := [27351288330269667047, 394096944012758375, 1180969653640319, 383500301, 46, 0, 0, 0]
def w17mb_14 : List ℤ := [35693815835002847312, 347046431570443323, 1237019374869164, 1802549667, 27, 0, 0, 0]
def w17mb_15 : List ℤ := [36961280440765497502, 1593752007094615945, 692715345670323, 307569843, 50, 0, 0, 0]
def w17mb_16 : List ℤ := [20428972209296102355, 266495940584204113, 1260180019598139, 216261434, 8, 0, 0, 0]
def w17mb_17 : List ℤ := [36781172946197528482, 181060314575929825, 194122379833930, 3287329965, 36, 0, 0, 0]
def w17mb_18 : List ℤ := [5614987784026551611, 2703276026715237439, 846336708210682, 3978075599, 22, 0, 0, 0]
def w17mb_19 : List ℤ := [24164615923915441006, 3199499089874253486, 502642864674866, 482740484, 60, 0, 0, 0]
def w17mb_20 : List ℤ := [14147595850388692951, 381314959680320418, 1313688540516316, 3479931448, 13, 0, 0, 0]
def w17mb_21 : List ℤ := [36611518644812093157, 2675786463035526710, 271929443745518, 10999488, 32, 0, 0, 0]
def w17mb_22 : List ℤ := [7477598661448108740, 8318522668617009, 668536989383803, 2210632580, 13, 0, 0, 0]
def w17mb_23 : List ℤ := [18244409445857893675, 1618766779348443716, 270952580134455, 6824232243, 24, 0, 0, 0]
def w17mb_24 : List ℤ := [7317056564334708952, 4900240800198179735, 453998076415926, 22223509, 45, 0, 0, 0]
def w17mb_25 : List ℤ := [12071255493569041629, 15689462538173399, 830723281444510, 2436232592, 79, 0, 0, 0]
def w17mb_26 : List ℤ := [21914933279587612341, 1670012602481974965, 1404809711218898, 1752904783, 62, 0, 0, 0]
def w17mb_27 : List ℤ := [36596661726385097721, 1179639454721071863, 1061458355610678, 3777737067, 21, 0, 0, 0]
def w17mb_28 : List ℤ := [27328785449527444273, 2484443411721345833, 360931972361297, 6289516, 30, 0, 0, 0]
def w17mb_29 : List ℤ := [9180289748609823391, 4051399377980677, 484294699066145, 3527047851, 67, 0, 0, 0]
def w17mb_30 : List ℤ := [12230545520920189522, 2213181569764938363, 1048695850487865, 1808883608, 52, 0, 0, 0]
def w17mb_31 : List ℤ := [26174283060565460666, 1108890894693378669, 795093897673148, 5040477295, 61, 0, 0, 0]
def w17mb_32 : List ℤ := [19638180386079031937, 3033522871586000114, 889279800199869, 4012635431, 31, 0, 0, 0]
def w17mb_33 : List ℤ := [21673106297688329262, 2367141990682335085, 444741760172043, 93799412, 94, 0, 0, 0]
def w17mb_34 : List ℤ := [10715393492048182916, 54409559332472271, 1294445939119266, 2579599470, 102, 0, 0, 0]
def w17mb_35 : List ℤ := [30935240028519169744, 1455424877748052501, 1352194342371341, 161452564, 87, 0, 0, 0]
def w17mb_36 : List ℤ := [31929151707037400513, 88970231669512121, 1122701638004332, 2152959088, 113, 0, 0, 0]
def w17mb_37 : List ℤ := [26272439432503641917, 1161105070145461257, 1402862253302676, 1482416403, 127, 0, 0, 0]
def w17mb_38 : List ℤ := [32470728424122749701, 782922317233326943, 1535499077830266, 1069270078, 129, 0, 0, 0]
def w17mb_39 : List ℤ := [35160505123008140778, 552832340112751423, 1509068775206935, 5977644362, 43, 0, 0, 0]
def w17mb_40 : List ℤ := [34201428952830739550, 3036442253777770058, 485360800479726, 4805447373, 45, 0, 0, 0]
def w17mb_41 : List ℤ := [10862515184472424297, 2393535403875539498, 497432549466268, 5715699, 16, 0, 0, 0]
def w17mb_42 : List ℤ := [11015511447747454306, 2764887420598517, 176656809382913, 6345584384, 101, 0, 0, 0]
def w17mb_43 : List ℤ := [3888265849257222711, 3027086006090024928, 1039956869620291, 5231939645, 141, 0, 0, 0]
def w17mb_44 : List ℤ := [22619060137164442382, 2444591687188253747, 1405221654866093, 1771550813, 153, 0, 0, 0]
def w17mb_45 : List ℤ := [30203612533827838089, 813906166476383717, 1474468902873926, 246821032, 157, 0, 0, 0]
def w17mb_46 : List ℤ := [31373079619111240125, 110697514072347857, 1476930665626056, 8237060057, 40, 0, 0, 0]
def w17mb_47 : List ℤ := [31152715312540300982, 3621851998880332141, 368164235653619, 113570387, 163, 0, 0, 0]
def w17mb_48 : List ℤ := [7665879470373024316, 49245034729666788, 1442879202056008, 3485575925, 195, 0, 0, 0]
def w17mb_49 : List ℤ := [29824299979047770895, 1471401847055412319, 1666657563511220, 239192043, 43, 0, 0, 0]
def w17mb_50 : List ℤ := [34065344610936781677, 98454651813040109, 365315161143566, 7136479657, 208, 0, 0, 0]
def w17mb_51 : List ℤ := [7410784014011882733, 2893869885592191462, 1679674420588665, 3737582811, 210, 0, 0, 0]
def w17mb_52 : List ℤ := [33684103867971934270, 1487195610940038699, 1640459931357813, 7494023554, 48, 0, 0, 0]
def w17mb_53 : List ℤ := [32542499841290823922, 2925335118975513389, 363401313102278, 2000489304, 221, 0, 0, 0]
def w17mb_54 : List ℤ := [7127640440846790167, 767933017018928657, 1632800361039490, 187017779, 77, 0, 0, 0]
def w17mb_55 : List ℤ := [31756343833171826446, 69745528467139802, 557231977045936, 7275880847, 271, 0, 0, 0]
def w17mb_56 : List ℤ := [10757175676855656539, 2673139268680600956, 1887093241634123, 1543785202, 250, 0, 0, 0]
def w17mb_57 : List ℤ := [36023791172149574989, 555245464533853801, 1697306530994650, 5791759846, 204, 0, 0, 0]
def w17mb_58 : List ℤ := [32098885788378520851, 2050096279316056282, 1338029774688669, 253402664, 262, 0, 0, 0]
def w17mb_59 : List ℤ := [25022550531418213217, 88147151898676758, 1677216550729375, 4464467814, 309, 0, 0, 0]
def w17mb_60 : List ℤ := [31115183472562485843, 1519587208128817264, 1912669012766072, 9562515434, 45, 0, 0, 0]
def w17mb_61 : List ℤ := [35111340295783570799, 3194872450098134360, 269254774554709, 2990826, 59, 0, 0, 0]
def w17mb_62 : List ℤ := [4886926751654134822, 983466082004337, 347643353820240, 9465999716, 251, 0, 0, 0]
def w17mb_63 : List ℤ := [6276178630190355711, 3041985909524804995, 1433672530046252, 5255482765, 378, 0, 0, 0]
def w17mb_64 : List ℤ := [25607459252914467661, 1655850259476143281, 2091017171692411, 1447758278, 403, 0, 0, 0]
def w17mb_65 : List ℤ := [36970346999789536642, 447835270744789769, 2169165244268534, 11906269193, 52, 0, 0, 0]
def w17mb_66 : List ℤ := [38008173968264936470, 3618081437958706983, 271661873867113, 1818016687, 401, 0, 0, 0]
def w17mb_67 : List ℤ := [4704002091675047757, 544518654878481166, 2037421680170514, 532724366, 286, 0, 0, 0]
def w17mb_68 : List ℤ := [35015456364428426597, 155466429086176324, 1422364616788445, 5160456634, 393, 0, 0, 0]
def w17mb_69 : List ℤ := [24251107187936321215, 1480150365201894625, 1893522850798415, 5340361910, 426, 0, 0, 0]
def w17mb_70 : List ℤ := [31974939035591061269, 1506961179896375509, 1994066950143882, 346067906, 58, 0, 0, 0]
def w17mb_71 : List ℤ := [33330609251090228262, 95375356837879044, 269703167432610, 19472483726, 269, 0, 0, 0]
def w17mb_72 : List ℤ := [4479026073191120661, 5301576387102858042, 1187138273200034, 6439431683, 301, 0, 0, 0]
def w17mb_73 : List ℤ := [19465766036797886730, 1724486216080486598, 1295471018137517, 7587243974, 0, 0, 0, 0]
def w17mb_74 : List ℤ := [21057467289839990884, 1994796129802749802, 1115971373067089, 0, 0, 0, 0, 0]
def w17mb_75 : List ℤ := [17973381734374791160, 47568394565755322, 0, 0, 0, 0, 0, 0]
def w17mb_76 : List ℤ := [26997234709561227386, 0, 0, 0, 0, 0, 0, 0]
def w17mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w17mb_0) (.leaf w17mb_64)) (.leaf w17mb_32)) (.node (.leaf w17mb_16) (.leaf w17mb_48))) (.node (.node (.node (.leaf w17mb_8) (.leaf w17mb_72)) (.leaf w17mb_40)) (.node (.leaf w17mb_24) (.leaf w17mb_56)))) (.node (.node (.node (.node (.leaf w17mb_4) (.leaf w17mb_68)) (.leaf w17mb_36)) (.node (.leaf w17mb_20) (.leaf w17mb_52))) (.node (.node (.node (.leaf w17mb_12) (.leaf w17mb_76)) (.leaf w17mb_44)) (.node (.leaf w17mb_28) (.leaf w17mb_60))))) (.node (.node (.node (.node (.node (.leaf w17mb_2) (.leaf w17mb_66)) (.leaf w17mb_34)) (.node (.leaf w17mb_18) (.leaf w17mb_50))) (.node (.node (.node (.leaf w17mb_10) (.leaf w17mb_74)) (.leaf w17mb_42)) (.node (.leaf w17mb_26) (.leaf w17mb_58)))) (.node (.node (.node (.node (.leaf w17mb_6) (.leaf w17mb_70)) (.leaf w17mb_38)) (.node (.leaf w17mb_22) (.leaf w17mb_54))) (.node (.node (.leaf w17mb_14) (.leaf w17mb_46)) (.node (.leaf w17mb_30) (.leaf w17mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w17mb_1) (.leaf w17mb_65)) (.leaf w17mb_33)) (.node (.leaf w17mb_17) (.leaf w17mb_49))) (.node (.node (.node (.leaf w17mb_9) (.leaf w17mb_73)) (.leaf w17mb_41)) (.node (.leaf w17mb_25) (.leaf w17mb_57)))) (.node (.node (.node (.node (.leaf w17mb_5) (.leaf w17mb_69)) (.leaf w17mb_37)) (.node (.leaf w17mb_21) (.leaf w17mb_53))) (.node (.node (.leaf w17mb_13) (.leaf w17mb_45)) (.node (.leaf w17mb_29) (.leaf w17mb_61))))) (.node (.node (.node (.node (.node (.leaf w17mb_3) (.leaf w17mb_67)) (.leaf w17mb_35)) (.node (.leaf w17mb_19) (.leaf w17mb_51))) (.node (.node (.node (.leaf w17mb_11) (.leaf w17mb_75)) (.leaf w17mb_43)) (.node (.leaf w17mb_27) (.leaf w17mb_59)))) (.node (.node (.node (.node (.leaf w17mb_7) (.leaf w17mb_71)) (.leaf w17mb_39)) (.node (.leaf w17mb_23) (.leaf w17mb_55))) (.node (.node (.leaf w17mb_15) (.leaf w17mb_47)) (.node (.leaf w17mb_31) (.leaf w17mb_63))))))
def w17rb_0 : List ℤ := [1922629686861496321, 139923042028486657, 54275411542017, 113270518, 1676, 2, 2, 2]
def w17rb_1 : List ℤ := [1922629686861496321, 140363951291498497, 54961012080641, 116507026, 1762, 2, 2, 2]
def w17rb_2 : List ℤ := [1922629686861496321, 140804014982823937, 55651753918465, 119819035, 1852, 2, 2, 2]
def w17rb_3 : List ℤ := [1922629686861496321, 141243234444640257, 56347643936769, 123207888, 1946, 2, 2, 2]
def w17rb_4 : List ℤ := [1922629686861496321, 141681613166608385, 57048689213441, 126674944, 2044, 2, 2, 2]
def w17rb_5 : List ℤ := [1922629686861496321, 142119153027776513, 57754896760833, 130221580, 2147, 2, 2, 2]
def w17rb_6 : List ℤ := [1922629686861496321, 142555856980934657, 58466273132545, 133849185, 3, 2, 2, 2]
def w17rb_7 : List ℤ := [1922629686861496321, 142991727442001921, 59182825209857, 137559166, 3, 2, 2, 2]
def w17rb_8 : List ℤ := [1922629686861496321, 143426766558461953, 59904559153153, 141352945, 3, 2, 2, 2]
def w17rb_9 : List ℤ := [1922629686861496321, 143860977283104769, 60631481712641, 145231962, 3, 2, 2, 2]
def w17rb_10 : List ℤ := [1922629686861496321, 144294362568720385, 61363599048705, 149197671, 4, 2, 2, 2]
def w17rb_11 : List ℤ := [1922629686861496321, 144726923220615169, 62100917190657, 153251543, 4, 2, 2, 2]
def w17rb_12 : List ℤ := [1922629686861496321, 145158663533756417, 62843442298881, 157395066, 4, 2, 2, 2]
def w17rb_13 : List ℤ := [1922629686861496321, 145589584850321409, 63591180402689, 161629743, 4, 2, 2, 2]
def w17rb_14 : List ℤ := [1922629686861496321, 146019690123100161, 64344137269249, 165957094, 4, 2, 2, 2]
def w17rb_15 : List ℤ := [1922629686861496321, 146448981768011777, 65102318403585, 170378656, 4, 2, 2, 2]
def w17rb_16 : List ℤ := [1922629686861496321, 146877462200975361, 65865729572865, 174895982, 4, 2, 2, 2]
def w17rb_17 : List ℤ := [1922629686861496321, 147305134106345473, 66634376282113, 179510641, 4, 2, 2, 2]
def w17rb_18 : List ℤ := [1922629686861496321, 147731999900041217, 67408263905281, 184224219, 5, 2, 2, 2]
def w17rb_19 : List ℤ := [1922629686861496321, 148158061997981697, 68187397423105, 189038318, 5, 2, 2, 2]
def w17rb_20 : List ℤ := [1922629686861496321, 148583322279215105, 68971782471681, 193954559, 5, 2, 2, 2]
def w17rb_21 : List ℤ := [1922629686861496321, 149007784501837825, 69761423769601, 198974577, 5, 2, 2, 2]
def w17rb_22 : List ℤ := [1922629686861496321, 149431449471156225, 70556326559745, 204100025, 5, 2, 2, 2]
def w17rb_23 : List ℤ := [1922629686861496321, 149854321213702145, 71356495036417, 209332573, 5, 2, 2, 2]
def w17rb_24 : List ℤ := [1922629686861496321, 150276400803217409, 72161934311425, 214673909, 5, 2, 2, 2]
def w17rb_25 : List ℤ := [1922629686861496321, 150697691729362945, 72972649234433, 220125735, 6, 2, 2, 2]
def w17rb_26 : List ℤ := [1922629686861496321, 151118195871186945, 73788643737601, 225689772, 6, 2, 2, 2]
def w17rb_27 : List ℤ := [1922629686861496321, 151537915376173057, 74609922670593, 231367759, 6, 2, 2, 2]
def w17rb_28 : List ℤ := [1922629686861496321, 151956853465546753, 75436490096641, 237161451, 6, 2, 2, 2]
def w17rb_29 : List ℤ := [1922629686861496321, 152375011749920769, 76268350603265, 243072619, 6, 2, 2, 2]
def w17rb_30 : List ℤ := [1922629686861496321, 152792393450520577, 77105507860481, 249103052, 7, 2, 2, 2]
def w17rb_31 : List ℤ := [1922629686861496321, 153208999909523457, 77947966062593, 255254557, 7, 2, 2, 2]
def w17rb_32 : List ℤ := [1922629686861496321, 153624834348154881, 78795729010689, 261528960, 7, 2, 2, 2]
def w17rb_33 : List ℤ := [1922629686861496321, 154039898377027585, 79648800505857, 267928099, 7, 2, 2, 2]
def w17rb_34 : List ℤ := [1922629686861496321, 154454195217367041, 80507184480257, 274453836, 8, 2, 2, 2]
def w17rb_35 : List ℤ := [1922629686861496321, 154867727016656897, 81370884079617, 281108044, 8, 2, 2, 2]
def w17rb_36 : List ℤ := [1922629686861496321, 155280495653945345, 82239903367169, 287892619, 8, 2, 2, 2]
def w17rb_37 : List ℤ := [1922629686861496321, 155692504350457857, 83114245488641, 294809470, 9, 2, 2, 2]
def w17rb_38 : List ℤ := [1922629686861496321, 156103754179936257, 83993913720833, 301860527, 9, 2, 2, 2]
def w17rb_39 : List ℤ := [1922629686861496321, 156514248632041473, 84878911471617, 309047736, 9, 2, 2, 2]
def w17rb_40 : List ℤ := [1922629686861496321, 156923989585821697, 85769241362433, 316373061, 9, 2, 2, 2]
def w17rb_41 : List ℤ := [1922629686861496321, 157332979188760577, 86664907063297, 323838483, 10, 2, 2, 2]
def w17rb_42 : List ℤ := [1922629686861496321, 157741219856777217, 87565911326721, 331446002, 10, 2, 2, 2]
def w17rb_43 : List ℤ := [1922629686861496321, 158148714274226177, 88472257036289, 339197635, 10, 2, 2, 2]
def w17rb_44 : List ℤ := [1922629686861496321, 158555464320155649, 89383946682369, 347095417, 11, 2, 2, 2]
def w17rb_45 : List ℤ := [1922629686861496321, 158961472142049281, 90300983279617, 355141400, 11, 2, 2, 2]
def w17rb_46 : List ℤ := [1922629686861496321, 159366740692697089, 91223369318401, 363337655, 12, 2, 2, 2]
def w17rb_47 : List ℤ := [1922629686861496321, 159771271851147265, 92151107026945, 371686269, 12, 2, 2, 2]
def w17rb_48 : List ℤ := [1922629686861496321, 160175067496448001, 93084199288833, 380189352, 12, 2, 2, 2]
def w17rb_49 : List ℤ := [1922629686861496321, 160578131118260225, 94022648201217, 388849024, 13, 2, 2, 2]
def w17rb_50 : List ℤ := [1922629686861496321, 160980463253454849, 94966455992321, 397667430, 13, 2, 2, 2]
def w17rb_51 : List ℤ := [1922629686861496321, 161382067660128257, 95915624890369, 406646729, 14, 2, 2, 2]
def w17rb_52 : List ℤ := [1922629686861496321, 161782945680457729, 96870156861441, 415789100, 14, 2, 2, 2]
def w17rb_53 : List ℤ := [1922629686861496321, 162183099998797825, 97830053871617, 425096739, 15, 2, 2, 2]
def w17rb_54 : List ℤ := [1922629686861496321, 162582532762632193, 98795318149121, 434571861, 15, 2, 2, 2]
def w17rb_55 : List ℤ := [1922629686861496321, 162981246119444481, 99765951135745, 444216698, 16, 2, 2, 2]
def w17rb_56 : List ℤ := [1922629686861496321, 163379242216718337, 100741954797569, 454033501, 17, 2, 2, 2]
def w17rb_57 : List ℤ := [1922629686861496321, 163776523470372865, 101723330838529, 464024540, 17, 2, 2, 2]
def w17rb_58 : List ℤ := [1922629686861496321, 164173092027891713, 102710080569345, 474192100, 18, 2, 2, 2]
def w17rb_59 : List ℤ := [1922629686861496321, 164568949768323073, 103702205825025, 484538489, 18, 2, 2, 2]
def w17rb_60 : List ℤ := [1922629686861496321, 164964099376021505, 104699707654145, 495066028, 19, 2, 2, 2]
def w17rb_61 : List ℤ := [1922629686861496321, 165358542998470657, 105702587760641, 505777061, 20, 2, 2, 2]
def w17rb_62 : List ℤ := [1922629686861496321, 165752281977847809, 106710847324161, 516673947, 20, 2, 2, 2]
def w17rb_63 : List ℤ := [1922629686861496321, 166145319535378433, 107724487655425, 527759067, 21, 2, 2, 2]
def w17rb_64 : List ℤ := [1922629686861496321, 166537657550110721, 108743509540865, 539034816, 22, 2, 2, 2]
def w17rb_65 : List ℤ := [1922629686861496321, 166929297901092865, 109767914291201, 550503607, 23, 2, 2, 2]
def w17rb_66 : List ℤ := [1922629686861496321, 167320242735808513, 110797702692865, 562167877, 24, 2, 2, 2]
def w17rb_67 : List ℤ := [1922629686861496321, 167710494470176769, 111832876056577, 574030077, 24, 2, 2, 2]
def w17rb_68 : List ℤ := [1922629686861496321, 168100054983245825, 112873434644481, 586092677, 25, 2, 2, 2]
def w17rb_69 : List ℤ := [1922629686861496321, 168488926959370241, 113919379505153, 598358167, 26, 2, 2, 2]
def w17rb_70 : List ℤ := [1922629686861496321, 168877111472291841, 114970711425025, 610829052, 27, 2, 2, 0]
def w17rb_71 : List ℤ := [1922629686861496321, 169264611206365185, 116027430535169, 623507861, 28, 2, 0, 0]
def w17rb_72 : List ℤ := [1922629686861496321, 169651428845944833, 117089538146305, 636397137, 29, 0, 0, 0]
def w17rb_73 : List ℤ := [1922629686861496321, 170037565464772609, 118157034127361, 649499441, 0, 0, 0, 0]
def w17rb_74 : List ℤ := [1922629686861496321, 170423023747203073, 119229919264769, 0, 0, 0, 0, 0]
def w17rb_75 : List ℤ := [1922629686861496321, 170807805572284417, 0, 0, 0, 0, 0, 0]
def w17rb_76 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w17rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w17rb_0) (.leaf w17rb_64)) (.leaf w17rb_32)) (.node (.leaf w17rb_16) (.leaf w17rb_48))) (.node (.node (.node (.leaf w17rb_8) (.leaf w17rb_72)) (.leaf w17rb_40)) (.node (.leaf w17rb_24) (.leaf w17rb_56)))) (.node (.node (.node (.node (.leaf w17rb_4) (.leaf w17rb_68)) (.leaf w17rb_36)) (.node (.leaf w17rb_20) (.leaf w17rb_52))) (.node (.node (.node (.leaf w17rb_12) (.leaf w17rb_76)) (.leaf w17rb_44)) (.node (.leaf w17rb_28) (.leaf w17rb_60))))) (.node (.node (.node (.node (.node (.leaf w17rb_2) (.leaf w17rb_66)) (.leaf w17rb_34)) (.node (.leaf w17rb_18) (.leaf w17rb_50))) (.node (.node (.node (.leaf w17rb_10) (.leaf w17rb_74)) (.leaf w17rb_42)) (.node (.leaf w17rb_26) (.leaf w17rb_58)))) (.node (.node (.node (.node (.leaf w17rb_6) (.leaf w17rb_70)) (.leaf w17rb_38)) (.node (.leaf w17rb_22) (.leaf w17rb_54))) (.node (.node (.leaf w17rb_14) (.leaf w17rb_46)) (.node (.leaf w17rb_30) (.leaf w17rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w17rb_1) (.leaf w17rb_65)) (.leaf w17rb_33)) (.node (.leaf w17rb_17) (.leaf w17rb_49))) (.node (.node (.node (.leaf w17rb_9) (.leaf w17rb_73)) (.leaf w17rb_41)) (.node (.leaf w17rb_25) (.leaf w17rb_57)))) (.node (.node (.node (.node (.leaf w17rb_5) (.leaf w17rb_69)) (.leaf w17rb_37)) (.node (.leaf w17rb_21) (.leaf w17rb_53))) (.node (.node (.leaf w17rb_13) (.leaf w17rb_45)) (.node (.leaf w17rb_29) (.leaf w17rb_61))))) (.node (.node (.node (.node (.node (.leaf w17rb_3) (.leaf w17rb_67)) (.leaf w17rb_35)) (.node (.leaf w17rb_19) (.leaf w17rb_51))) (.node (.node (.node (.leaf w17rb_11) (.leaf w17rb_75)) (.leaf w17rb_43)) (.node (.leaf w17rb_27) (.leaf w17rb_59)))) (.node (.node (.node (.node (.leaf w17rb_7) (.leaf w17rb_71)) (.leaf w17rb_39)) (.node (.leaf w17rb_23) (.leaf w17rb_55))) (.node (.node (.leaf w17rb_15) (.leaf w17rb_47)) (.node (.leaf w17rb_31) (.leaf w17rb_63))))))
def w17cc_0 : List ℤ := [96079351209884]
def w17cc_1 : List ℤ := [63550227763847, 4649750455664]
def w17cc_2 : List ℤ := [95560302281998, 674184462569, 1409337568]
def w17cc_3 : List ℤ := [75031189281495, 3766127527637, 4434999815, 358]
def w17cc_4 : List ℤ := [87333564999461, 212295081907, 1932820236, 4677, 0]
def w17cc_5 : List ℤ := [88000218998615, 2113937074206, 3261460730, 141, 0, 0]
def w17cc_6 : List ℤ := [91858157018521, 2118265013825, 2878271654, 2148, 0, 0, 0]
def w17cc_7 : List ℤ := [78987627581585, 2203704737622, 5197155708, 3162, 0, 0, 0, 0]
def w17cc_8 : List ℤ := [109604748441104, 56840772159201, 2229706348, 2949, 0, 0, 0, 0]
def w17cc_9 : List ℤ := [8213292180125, 62332318094331, 9012182508, 47782, 0, 0, 0, 0]
def w17cc_10 : List ℤ := [62593560771533, 837002793490, 529864805, 14853, 0, 0, 0, 0]
def w17cc_11 : List ℤ := [76505435552558, 6801399364354, 73067423991, 35, 0, 0, 0, 0]
def w17cc_12 : List ℤ := [80596822006487, 3887244335697, 3376838574, 209272, 0, 0, 0, 0]
def w17cc_13 : List ℤ := [81075092733362, 6132286591872, 3054351349, 4915, 0, 0, 0, 0]
def w17cc_14 : List ℤ := [94065255217680, 1304609237898, 2980606110, 6821, 0, 0, 0, 0]
def w17cc_15 : List ℤ := [95859244999587, 990317473811, 3910129587, 1413, 0, 0, 0, 0]
def w17cc_16 : List ℤ := [68789310231723, 4462960780219, 3530101072, 1270, 0, 0, 0, 0]
def w17cc_17 : List ℤ := [95603798251243, 1039817113538, 1939816599, 5144, 0, 0, 0, 0]
def w17cc_18 : List ℤ := [27831099821900, 508325982973, 4917580845, 861, 0, 0, 0, 0]
def w17cc_19 : List ℤ := [71233056841148, 26073524240983, 545055004, 844, 0, 0, 0, 0]
def w17cc_20 : List ℤ := [54032627162733, 12054040576778, 8163054172, 9230, 0, 0, 0, 0]
def w17cc_21 : List ℤ := [95347378117176, 1893959784702, 1894151004, 38369, 0, 0, 0, 0]
def w17cc_22 : List ℤ := [34887768886847, 7533123749568, 6526437432, 1819, 0, 0, 0, 0]
def w17cc_23 : List ℤ := [64528028276058, 63839544151, 765573977, 17288, 0, 0, 0, 0]
def w17cc_24 : List ℤ := [34423931252154, 6734036073892, 5143895328, 31, 0, 0, 0, 0]
def w17cc_25 : List ℤ := [32345056528926, 38211521332459, 1127157923, 17009, 0, 0, 0, 0]
def w17cc_26 : List ℤ := [71752859753479, 126026370012, 3540240323, 28389, 0, 0, 0, 0]
def w17cc_27 : List ℤ := [95133199089799, 6247691411231, 6894270722, 173, 0, 0, 0, 0]
def w17cc_28 : List ℤ := [81180231752574, 3328220042205, 5255549872, 20219, 0, 0, 0, 0]
def w17cc_29 : List ℤ := [40766340990737, 8215087803978, 2995095503, 6558, 0, 0, 0, 0]
def w17cc_30 : List ℤ := [50477258226175, 26436876068, 1193479016, 10660, 0, 0, 0, 0]
def w17cc_31 : List ℤ := [78435963749046, 11769583778159, 3188951107, 21, 0, 0, 0, 0]
def w17cc_32 : List ℤ := [67242710343553, 3794177834147, 5576910437, 23225, 0, 0, 0, 0]
def w17cc_33 : List ℤ := [70252073107137, 12109785088415, 2721089530, 9620, 0, 0, 0, 0]
def w17cc_34 : List ℤ := [45371128679542, 9044314585874, 3550037796, 17250, 0, 0, 0, 0]
def w17cc_35 : List ℤ := [86992738725723, 321572014145, 1699369968, 16019, 0, 0, 0, 0]
def w17cc_36 : List ℤ := [88398244575400, 4491009062282, 7658508677, 358, 0, 0, 0, 0]
def w17cc_37 : List ℤ := [79471139189780, 269960405927, 4172496524, 15262, 0, 0, 0, 0]
def w17cc_38 : List ℤ := [89241091010331, 3921937596212, 3409263672, 498, 0, 0, 0, 0]
def w17cc_39 : List ℤ := [93250303863392, 2354806766284, 4738550004, 6538, 0, 0, 0, 0]
def w17cc_40 : List ℤ := [91874704658837, 1591296959858, 4618750968, 5007, 0, 0, 0, 0]
def w17cc_41 : List ℤ := [45821118306654, 8871667683751, 4344088335, 3216, 0, 0, 0, 0]
def w17cc_42 : List ℤ := [44972421211672, 14021857396215, 1418105461, 17208, 0, 0, 0, 0]
def w17cc_43 : List ℤ := [17484450995135, 15594721589, 2914123741, 14040, 0, 0, 0, 0]
def w17cc_44 : List ℤ := [56335053234085, 46474275696636, 1054445134, 33, 0, 0, 0, 0]
def w17cc_45 : List ℤ := [85052108051992, 11635261285316, 15966260308, 37876, 0, 0, 0, 0]
def w17cc_46 : List ℤ := [87614809072897, 2567877160196, 6695788164, 80325, 0, 0, 0, 0]
def w17cc_47 : List ℤ := [87312441170818, 339020173355, 4653613451, 8441, 0, 0, 0, 0]
def w17cc_48 : List ℤ := [34564000078205, 11135090781643, 4525040446, 779, 0, 0, 0, 0]
def w17cc_49 : List ℤ := [85243199133601, 382088577538, 1131892828, 25237, 0, 0, 0, 0]
def w17cc_50 : List ℤ := [91560416305181, 4633473968016, 11205876976, 349, 0, 0, 0, 0]
def w17cc_51 : List ℤ := [35347565808481, 288382273899, 5248394913, 27070, 0, 0, 0, 0]
def w17cc_52 : List ℤ := [88425337060885, 21976533764384, 1071025475, 753, 0, 0, 0, 0]
def w17cc_53 : List ℤ := [89302807637288, 4511554249211, 12755734452, 20923, 0, 0, 0, 0]
def w17cc_54 : List ℤ := [33099305430620, 8793018046249, 4979986513, 28384, 0, 0, 0, 0]
def w17cc_55 : List ℤ := [88006250114362, 6227648643625, 1092347454, 22750, 0, 0, 0, 0]
def w17cc_56 : List ℤ := [46332526022979, 211799799503, 13242013719, 6013, 0, 0, 0, 0]
def w17cc_57 : List ℤ := [93215521639901, 15487284207124, 1699661220, 1517, 0, 0, 0, 0]
def w17cc_58 : List ℤ := [88727904759031, 1597140060836, 10933199064, 22193, 0, 0, 0, 0]
def w17cc_59 : List ℤ := [77051748015877, 6202228313682, 4887781628, 8944, 0, 0, 0, 0]
def w17cc_60 : List ℤ := [87238817314006, 306764150333, 4048045618, 16679, 0, 0, 0, 0]
def w17cc_61 : List ℤ := [93066321121179, 4675777426129, 5843143036, 767, 0, 0, 0, 0]
def w17cc_62 : List ℤ := [22017578013680, 9214821368630, 5885317908, 15553, 0, 0, 0, 0]
def w17cc_63 : List ℤ := [30698522666143, 11665258053, 776622410, 29424, 0, 0, 0, 0]
def w17cc_64 : List ℤ := [73646696426656, 26599873687966, 4238422685, 9, 0, 0, 0, 0]
def w17cc_65 : List ℤ := [95629536790522, 6030894455949, 12536386268, 115408, 0, 0, 0, 0]
def w17cc_66 : List ℤ := [97253174552280, 1256608621023, 7621549273, 45955, 0, 0, 0, 0]
def w17cc_67 : List ℤ := [20488999527634, 9986447164550, 6088922410, 5277, 0, 0, 0, 0]
def w17cc_68 : List ℤ := [92763672702274, 7133614555367, 749832973, 33421, 0, 0, 0, 0]
def w17cc_69 : List ℤ := [75934469574759, 447829218603, 26693161222, 5018, 0, 0, 0, 0]
def w17cc_70 : List ℤ := [88385562171514, 5232445781239, 4115975938, 6979, 0, 0, 0, 0]
def w17cc_71 : List ℤ := [90455203744735, 4576389816607, 6693780388, 14933, 0, 0, 0, 0]
def w17cc_72 : List ℤ := [21401191364213, 282730135370, 6056172062, 18879, 0, 0, 0, 0]
def w17cc_73 : List ℤ := [7675019268527, 66497739517485, 800372836, 1051, 0, 0, 0, 0]
def w17cc_74 : List ℤ := [35855964953511, 60185265582119, 14890291944, 57787, 0, 0, 0, 0]
def w17cc_75 : List ℤ := [62121672210940, 14857976756619, 45308678755, 80770, 0, 0, 0, 0]
def w17cc_76 : List ℤ := [80919043272256, 203550801450, 8354267239, 265365, 0, 0, 0, 0]
def w17ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w17cc_0) (.leaf w17cc_64)) (.leaf w17cc_32)) (.node (.leaf w17cc_16) (.leaf w17cc_48))) (.node (.node (.node (.leaf w17cc_8) (.leaf w17cc_72)) (.leaf w17cc_40)) (.node (.leaf w17cc_24) (.leaf w17cc_56)))) (.node (.node (.node (.node (.leaf w17cc_4) (.leaf w17cc_68)) (.leaf w17cc_36)) (.node (.leaf w17cc_20) (.leaf w17cc_52))) (.node (.node (.node (.leaf w17cc_12) (.leaf w17cc_76)) (.leaf w17cc_44)) (.node (.leaf w17cc_28) (.leaf w17cc_60))))) (.node (.node (.node (.node (.node (.leaf w17cc_2) (.leaf w17cc_66)) (.leaf w17cc_34)) (.node (.leaf w17cc_18) (.leaf w17cc_50))) (.node (.node (.node (.leaf w17cc_10) (.leaf w17cc_74)) (.leaf w17cc_42)) (.node (.leaf w17cc_26) (.leaf w17cc_58)))) (.node (.node (.node (.node (.leaf w17cc_6) (.leaf w17cc_70)) (.leaf w17cc_38)) (.node (.leaf w17cc_22) (.leaf w17cc_54))) (.node (.node (.leaf w17cc_14) (.leaf w17cc_46)) (.node (.leaf w17cc_30) (.leaf w17cc_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w17cc_1) (.leaf w17cc_65)) (.leaf w17cc_33)) (.node (.leaf w17cc_17) (.leaf w17cc_49))) (.node (.node (.node (.leaf w17cc_9) (.leaf w17cc_73)) (.leaf w17cc_41)) (.node (.leaf w17cc_25) (.leaf w17cc_57)))) (.node (.node (.node (.node (.leaf w17cc_5) (.leaf w17cc_69)) (.leaf w17cc_37)) (.node (.leaf w17cc_21) (.leaf w17cc_53))) (.node (.node (.leaf w17cc_13) (.leaf w17cc_45)) (.node (.leaf w17cc_29) (.leaf w17cc_61))))) (.node (.node (.node (.node (.node (.leaf w17cc_3) (.leaf w17cc_67)) (.leaf w17cc_35)) (.node (.leaf w17cc_19) (.leaf w17cc_51))) (.node (.node (.node (.leaf w17cc_11) (.leaf w17cc_75)) (.leaf w17cc_43)) (.node (.leaf w17cc_27) (.leaf w17cc_59)))) (.node (.node (.node (.node (.leaf w17cc_7) (.leaf w17cc_71)) (.leaf w17cc_39)) (.node (.leaf w17cc_23) (.leaf w17cc_55))) (.node (.node (.leaf w17cc_15) (.leaf w17cc_47)) (.node (.leaf w17cc_31) (.leaf w17cc_63))))))
def w17far_0 : List ℤ := [138]
def w17far_1 : List ℤ := [136]
def w17far_2 : List ℤ := [134]
def w17far_3 : List ℤ := [132]
def w17far_4 : List ℤ := [130]
def w17far_5 : List ℤ := [128]
def w17far_6 : List ℤ := [126]
def w17far_7 : List ℤ := [124]
def w17far_8 : List ℤ := [124]
def w17far_9 : List ℤ := [124]
def w17far_10 : List ℤ := [124]
def w17far_11 : List ℤ := [124]
def w17far_12 : List ℤ := [124]
def w17far_13 : List ℤ := [124]
def w17far_14 : List ℤ := [124]
def w17far_15 : List ℤ := [124]
def w17far_16 : List ℤ := [124]
def w17far_17 : List ℤ := [124]
def w17far_18 : List ℤ := [124]
def w17far_19 : List ℤ := [124]
def w17far_20 : List ℤ := [124]
def w17far_21 : List ℤ := [124]
def w17far_22 : List ℤ := [124]
def w17far_23 : List ℤ := [124]
def w17far_24 : List ℤ := [124]
def w17far_25 : List ℤ := [124]
def w17far_26 : List ℤ := [124]
def w17far_27 : List ℤ := [124]
def w17far_28 : List ℤ := [124]
def w17far_29 : List ℤ := [124]
def w17far_30 : List ℤ := [124]
def w17far_31 : List ℤ := [124]
def w17far_32 : List ℤ := [124]
def w17far_33 : List ℤ := [124]
def w17far_34 : List ℤ := [124]
def w17far_35 : List ℤ := [124]
def w17far_36 : List ℤ := [124]
def w17far_37 : List ℤ := [124]
def w17far_38 : List ℤ := [124]
def w17far_39 : List ℤ := [124]
def w17far_40 : List ℤ := [124]
def w17far_41 : List ℤ := [124]
def w17far_42 : List ℤ := [124]
def w17far_43 : List ℤ := [124]
def w17far_44 : List ℤ := [124]
def w17far_45 : List ℤ := [124]
def w17far_46 : List ℤ := [124]
def w17far_47 : List ℤ := [124]
def w17far_48 : List ℤ := [124]
def w17far_49 : List ℤ := [124]
def w17far_50 : List ℤ := [124]
def w17far_51 : List ℤ := [124]
def w17far_52 : List ℤ := [124]
def w17far_53 : List ℤ := [124]
def w17far_54 : List ℤ := [124]
def w17far_55 : List ℤ := [124]
def w17far_56 : List ℤ := [124]
def w17far_57 : List ℤ := [124]
def w17far_58 : List ℤ := [124]
def w17far_59 : List ℤ := [124]
def w17far_60 : List ℤ := [124]
def w17far_61 : List ℤ := [124]
def w17far_62 : List ℤ := [124]
def w17far_63 : List ℤ := [124]
def w17far_64 : List ℤ := [124]
def w17far_65 : List ℤ := [124]
def w17far_66 : List ℤ := [124]
def w17far_67 : List ℤ := [124]
def w17far_68 : List ℤ := [124]
def w17far_69 : List ℤ := [124]
def w17far_70 : List ℤ := [126]
def w17far_71 : List ℤ := [128]
def w17far_72 : List ℤ := [130]
def w17far_73 : List ℤ := [132]
def w17far_74 : List ℤ := [134]
def w17far_75 : List ℤ := [136]
def w17far_76 : List ℤ := [138]
def w17farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w17far_0) (.leaf w17far_64)) (.leaf w17far_32)) (.node (.leaf w17far_16) (.leaf w17far_48))) (.node (.node (.node (.leaf w17far_8) (.leaf w17far_72)) (.leaf w17far_40)) (.node (.leaf w17far_24) (.leaf w17far_56)))) (.node (.node (.node (.node (.leaf w17far_4) (.leaf w17far_68)) (.leaf w17far_36)) (.node (.leaf w17far_20) (.leaf w17far_52))) (.node (.node (.node (.leaf w17far_12) (.leaf w17far_76)) (.leaf w17far_44)) (.node (.leaf w17far_28) (.leaf w17far_60))))) (.node (.node (.node (.node (.node (.leaf w17far_2) (.leaf w17far_66)) (.leaf w17far_34)) (.node (.leaf w17far_18) (.leaf w17far_50))) (.node (.node (.node (.leaf w17far_10) (.leaf w17far_74)) (.leaf w17far_42)) (.node (.leaf w17far_26) (.leaf w17far_58)))) (.node (.node (.node (.node (.leaf w17far_6) (.leaf w17far_70)) (.leaf w17far_38)) (.node (.leaf w17far_22) (.leaf w17far_54))) (.node (.node (.leaf w17far_14) (.leaf w17far_46)) (.node (.leaf w17far_30) (.leaf w17far_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w17far_1) (.leaf w17far_65)) (.leaf w17far_33)) (.node (.leaf w17far_17) (.leaf w17far_49))) (.node (.node (.node (.leaf w17far_9) (.leaf w17far_73)) (.leaf w17far_41)) (.node (.leaf w17far_25) (.leaf w17far_57)))) (.node (.node (.node (.node (.leaf w17far_5) (.leaf w17far_69)) (.leaf w17far_37)) (.node (.leaf w17far_21) (.leaf w17far_53))) (.node (.node (.leaf w17far_13) (.leaf w17far_45)) (.node (.leaf w17far_29) (.leaf w17far_61))))) (.node (.node (.node (.node (.node (.leaf w17far_3) (.leaf w17far_67)) (.leaf w17far_35)) (.node (.leaf w17far_19) (.leaf w17far_51))) (.node (.node (.node (.leaf w17far_11) (.leaf w17far_75)) (.leaf w17far_43)) (.node (.leaf w17far_27) (.leaf w17far_59)))) (.node (.node (.node (.node (.leaf w17far_7) (.leaf w17far_71)) (.leaf w17far_39)) (.node (.leaf w17far_23) (.leaf w17far_55))) (.node (.node (.leaf w17far_15) (.leaf w17far_47)) (.node (.leaf w17far_31) (.leaf w17far_63))))))
def w17Sigma : ℤ := 135887165688215573269196
def w17Mu : ℤ := 2091935570969914009259
def w17C (k i : ℕ) : ℤ := w17ccT.get2 i (i - k)
def w17Wt : List ℕ := [64, 64, 64, 64, 64, 64, 64, 106, 148, 256, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64]
def w17wt (i : ℕ) : ℕ := w17Wt.getD i 1
theorem w17_check : gramBandCheck 77 (64 + 2 * 8) 48 8 8 (scaleBand w17wt w17mbT.get2)
    (scaleBand w17wt w17rbT.get2) (scaleFar w17wt 256 (fun i => w17farT.get2 i 0)) w17Sigma w17C w17Mu = true := by decide +kernel
theorem w17_wt : ∀ i < 77, 0 < w17wt i ∧ w17wt i ≤ 256 := by decide +kernel
theorem w17_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 77, ∀ j < 77, near 8 i j → |W i j - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 77, ∑ j ∈ (range 77).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w17farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w17Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 77, x i ^ 2 ≤ qform 77 W x :=
  gramBand_scaled w17wt 256 (fun i hi => (w17_wt i hi).1) (fun i hi => (w17_wt i hi).2) (by decide)
    (by decide) (by decide) w17_check W hWs hnear hfar x

def w18mb_0 : List ℤ := [13926768479165486423, 355546434294068230, 2386363271668019, 3991679902, 618, 0, 0, 0]
def w18mb_1 : List ℤ := [36797579271545117960, 942240484502049637, 2207369186154046, 3889575883, 617, 0, 0, 0]
def w18mb_2 : List ℤ := [33726682602011667826, 902975425150373541, 2146014501433525, 646839380, 588, 0, 0, 0]
def w18mb_3 : List ℤ := [32499668796592182232, 147069768077780754, 1997096680612284, 4765878710, 608, 0, 0, 0]
def w18mb_4 : List ℤ := [30015056154464863155, 1063050746444466124, 2011904150571336, 4781330895, 548, 0, 0, 0]
def w18mb_5 : List ℤ := [29974907792553248627, 1047913983835203449, 1768265985755025, 8477421027, 0, 0, 0, 0]
def w18mb_6 : List ℤ := [26121857448989453722, 1829421852534485820, 2457744821454078, 0, 0, 0, 0, 0]
def w18mb_7 : List ℤ := [35956349985794600684, 524251684230834415, 0, 0, 0, 0, 0, 0]
def w18mb_8 : List ℤ := [49364780023719470898, 0, 0, 0, 0, 0, 0, 0]
def w18mbT : RowTree := .node (.node (.node (.node (.leaf w18mb_0) (.leaf w18mb_8)) (.leaf w18mb_4)) (.node (.leaf w18mb_2) (.leaf w18mb_6))) (.node (.node (.leaf w18mb_1) (.leaf w18mb_5)) (.node (.leaf w18mb_3) (.leaf w18mb_7)))
def w18rb_0 : List ℤ := [1922629686861496321, 172340210175049729, 124675187277825, 732732737, 37, 2, 2, 2]
def w18rb_1 : List ℤ := [1922629686861496321, 172721640851898369, 125780410499073, 747399562, 38, 2, 2, 2]
def w18rb_2 : List ℤ := [1922629686861496321, 173102407419428865, 126891023400961, 762300586, 39, 2, 2, 0]
def w18rb_3 : List ℤ := [1922629686861496321, 173482512025124865, 128007026245633, 777438538, 41, 2, 0, 0]
def w18rb_4 : List ℤ := [1922629686861496321, 173861956548034561, 129128418770945, 792816168, 42, 0, 0, 0]
def w18rb_5 : List ℤ := [1922629686861496321, 174240743135641601, 130255200452609, 808436242, 0, 0, 0, 0]
def w18rb_6 : List ℤ := [1922629686861496321, 174618873935429633, 131387371028481, 0, 0, 0, 0, 0]
def w18rb_7 : List ℤ := [1922629686861496321, 174996350021140481, 0, 0, 0, 0, 0, 0]
def w18rb_8 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w18rbT : RowTree := .node (.node (.node (.node (.leaf w18rb_0) (.leaf w18rb_8)) (.leaf w18rb_4)) (.node (.leaf w18rb_2) (.leaf w18rb_6))) (.node (.node (.leaf w18rb_1) (.leaf w18rb_5)) (.node (.leaf w18rb_3) (.leaf w18rb_7)))
def w18cc_0 : List ℤ := [23233856218085]
def w18cc_1 : List ℤ := [225970179327212, 55199276568249]
def w18cc_2 : List ℤ := [211532216368772, 12541363622450, 370487546828]
def w18cc_3 : List ℤ := [202525947689547, 12929964602317, 29592283178, 619716]
def w18cc_4 : List ℤ := [183439132392952, 2197920868394, 30733564948, 52144, 0]
def w18cc_5 : List ℤ := [182270748798160, 17555370722712, 29872753733, 9264, 0, 0]
def w18cc_6 : List ℤ := [146808891142110, 17413485342138, 33225546897, 71288, 0, 0, 0]
def w18cc_7 : List ℤ := [224102665604507, 37746635616620, 29389172183, 78961, 0, 0, 0, 0]
def w18cc_8 : List ℤ := [304540993276241, 7078249361057, 50715549876, 140898, 0, 0, 0, 0]
def w18ccT : RowTree := .node (.node (.node (.node (.leaf w18cc_0) (.leaf w18cc_8)) (.leaf w18cc_4)) (.node (.leaf w18cc_2) (.leaf w18cc_6))) (.node (.node (.leaf w18cc_1) (.leaf w18cc_5)) (.node (.leaf w18cc_3) (.leaf w18cc_7)))
def w18far_0 : List ℤ := [2]
def w18far_1 : List ℤ := [0]
def w18far_2 : List ℤ := [0]
def w18far_3 : List ℤ := [0]
def w18far_4 : List ℤ := [0]
def w18far_5 : List ℤ := [0]
def w18far_6 : List ℤ := [0]
def w18far_7 : List ℤ := [0]
def w18far_8 : List ℤ := [2]
def w18farT : RowTree := .node (.node (.node (.node (.leaf w18far_0) (.leaf w18far_8)) (.leaf w18far_4)) (.node (.leaf w18far_2) (.leaf w18far_6))) (.node (.node (.leaf w18far_1) (.leaf w18far_5)) (.node (.leaf w18far_3) (.leaf w18far_7)))
def w18Sigma : ℤ := 904467820468395778400768
def w18Mu : ℤ := 768973893979561950601523
def w18C (k i : ℕ) : ℤ := w18ccT.get2 i (i - k)
def w18Wt : List ℕ := [256, 215, 215, 215, 215, 215, 215, 215, 215]
def w18wt (i : ℕ) : ℕ := w18Wt.getD i 1
theorem w18_check : gramBandCheck 9 (64 + 2 * 8) 48 8 8 (scaleBand w18wt w18mbT.get2)
    (scaleBand w18wt w18rbT.get2) (scaleFar w18wt 256 (fun i => w18farT.get2 i 0)) w18Sigma w18C w18Mu = true := by decide +kernel
theorem w18_wt : ∀ i < 9, 0 < w18wt i ∧ w18wt i ≤ 256 := by decide +kernel
theorem w18_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 9, ∀ j < 9, near 8 i j → |W i j - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w18farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w18Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 9, x i ^ 2 ≤ qform 9 W x :=
  gramBand_scaled w18wt 256 (fun i hi => (w18_wt i hi).1) (fun i hi => (w18_wt i hi).2) (by decide)
    (by decide) (by decide) w18_check W hWs hnear hfar x

def w19mb_0 : List ℤ := [41554967417183680700, 544015419418413230, 2537769428520673, 4546955546, 987, 0, 0, 0]
def w19mb_1 : List ℤ := [35590311274168241857, 885713977499802787, 2653246291945727, 5743532852, 905, 0, 0, 0]
def w19mb_2 : List ℤ := [36885314310762978073, 1102241628918433576, 2368770183495727, 2356433945, 1058, 0, 0, 0]
def w19mb_3 : List ℤ := [32640108286531625538, 445049298899428306, 2705240512808424, 10786972684, 658, 0, 0, 0]
def w19mb_4 : List ℤ := [36981234795033561708, 2001829581290163168, 1637194932953710, 3097766427, 1091, 0, 0, 0]
def w19mb_5 : List ℤ := [22173912168638017109, 566480721620711430, 2650786690972967, 982518555, 285, 0, 0, 0]
def w19mb_6 : List ℤ := [35629454043316819465, 175333466724807362, 680943051427636, 17362786623, 859, 0, 0, 0]
def w19mb_7 : List ℤ := [9093725670690281205, 3058643479236305626, 1992461721865268, 9338311490, 1272, 0, 0, 0]
def w19mb_8 : List ℤ := [26365809456377543438, 1616687901911204369, 2873366217076532, 23419176530, 174, 0, 0, 0]
def w19mb_9 : List ℤ := [37699646044480420240, 3994395804009804946, 381698226774327, 4646567988, 1204, 0, 0, 0]
def w19mb_10 : List ℤ := [4955869264944826644, 782369016429139402, 2584926502896809, 5353413428, 1247, 0, 0, 0]
def w19mb_11 : List ℤ := [33337099012656153066, 885903175786199821, 2612399709897610, 698762083, 153, 0, 0, 0]
def w19mb_12 : List ℤ := [33418374030800198261, 112968301325256528, 315966871589493, 25814815133, 1504, 0, 0, 0]
def w19mb_13 : List ℤ := [4018826578781709100, 4128169433882349348, 3000723211714530, 5940977653, 1372, 0, 0, 0]
def w19mb_14 : List ℤ := [37767592620875525054, 936270894050670916, 2671505835985536, 891132783, 970, 0, 0, 0]
def w19mb_15 : List ℤ := [33355831073976542288, 137525134017942944, 1850596165708353, 12787244068, 1816, 0, 0, 0]
def w19mb_16 : List ℤ := [22951651069964834715, 1944972142108736758, 3377438253757003, 26188954493, 110, 0, 0, 0]
def w19mb_17 : List ℤ := [41531268424959459806, 3923164068156593004, 199598431107059, 4943451928, 1593, 0, 0, 0]
def w19mb_18 : List ℤ := [2428977153547856505, 731743575075101214, 2819515074430861, 909090490, 147, 0, 0, 0]
def w19mb_19 : List ℤ := [34099915693716644949, 131409326640032075, 257434469901344, 26193724116, 2004, 0, 0, 0]
def w19mb_20 : List ℤ := [3096342319345996175, 3745766535767028618, 3384685215823305, 4425873585, 1741, 0, 0, 0]
def w19mb_21 : List ℤ := [40307152558072621127, 621630623031460019, 2876783622730190, 15817157028, 1420, 0, 0, 0]
def w19mb_22 : List ℤ := [34005139582761177265, 2192271636540669537, 2284483533986336, 18174776674, 870, 0, 0, 0]
def w19mb_23 : List ℤ := [26764884566616632755, 2482389751738327115, 1366149958083992, 1728875995, 2040, 0, 0, 0]
def w19mb_24 : List ℤ := [15873979091138097052, 233046170484924667, 3139594653858748, 4827074246, 1966, 0, 0, 0]
def w19mb_25 : List ℤ := [36246779606915967382, 637021095833293181, 2958057589695508, 11124918753, 2093, 0, 0, 0]
def w19mb_26 : List ℤ := [33894580216291081625, 1448137747837414640, 3071189184108108, 1260772390, 503, 0, 0, 0]
def w19mb_27 : List ℤ := [34897335615579547669, 160940197605947771, 726027401203040, 30436084735, 2369, 0, 0, 0]
def w19mb_28 : List ℤ := [8201683548412502497, 3842093823004255506, 3320895090972858, 5625254841, 2392, 0, 0, 0]
def w19mb_29 : List ℤ := [37161103174728828610, 700319178375754687, 3277411017999718, 11106323784, 2236, 0, 0, 0]
def w19mb_30 : List ℤ := [36400931709340899534, 1362108392955146838, 2993056980054875, 30274584124, 325, 0, 0, 0]
def w19mb_31 : List ℤ := [32984663933322574758, 3651991646728768556, 424261681568935, 19333226, 568, 0, 0, 0]
def w19mb_32 : List ℤ := [4633565885111711496, 2305946956061035, 731429877755445, 28624266139, 1420, 0, 0, 0]
def w19mb_33 : List ℤ := [7954582613624887722, 3347637401977542558, 1782280596719845, 22311623050, 2829, 0, 0, 0]
def w19mb_34 : List ℤ := [19224011163676587068, 2569449476406324242, 3464876657654114, 23929773920, 1473, 0, 0, 0]
def w19mb_35 : List ℤ := [37068332892824217322, 2719958691796335246, 1758440677529400, 1488893139, 2794, 0, 0, 0]
def w19mb_36 : List ℤ := [18651252684818840570, 167178364021028778, 3274538268461415, 13935040849, 2873, 0, 0, 0]
def w19mb_37 : List ℤ := [34520483357234586308, 1536383342225601452, 3285957121634781, 24378842256, 1393, 0, 0, 0]
def w19mb_38 : List ℤ := [34363156930879667579, 2651288248130161808, 1555331354134246, 240785962, 1677, 0, 0, 0]
def w19mb_39 : List ℤ := [16132624586045388492, 25801389586692909, 1842272452712780, 24926466227, 3386, 0, 0, 0]
def w19mb_40 : List ℤ := [19008401991524274619, 2626714460276606976, 3628025541685982, 3240872441, 674, 0, 0, 0]
def w19mb_41 : List ℤ := [37121420211613781374, 335618756835483668, 710349118972474, 37463466465, 3811, 0, 0, 0]
def w19mb_42 : List ℤ := [7226707615819939433, 3836847822319365456, 3908307130301694, 34150294983, 1194, 0, 0, 0]
def w19mb_43 : List ℤ := [39410339445147800054, 3449403371272722073, 1194655160123910, 30691184064, 1180, 0, 0, 0]
def w19mb_44 : List ℤ := [11947220740229499019, 3056967434262492994, 1154381617901738, 626928281, 2947, 0, 0, 0]
def w19mb_45 : List ℤ := [11458632400570700032, 61736673324436738, 2837590696337232, 14765196295, 2711, 0, 0, 0]
def w19mb_46 : List ℤ := [28017596829178703732, 1424318842827352007, 2555420216783293, 18381391208, 3301, 0, 0, 0]
def w19mb_47 : List ℤ := [25053499698191802856, 1748456263007936502, 3043200153705518, 24177264135, 3698, 0, 0, 0]
def w19mb_48 : List ℤ := [29617482445990040514, 2270895023985389587, 3327763605997431, 2253551887, 3784, 0, 0, 0]
def w19mb_49 : List ℤ := [32124675827851699997, 208701158704186803, 3342171023146853, 26835151790, 3394, 0, 0, 0]
def w19mb_50 : List ℤ := [32063689782894006222, 2450767756583576008, 2924723251615819, 4504948890, 4900, 0, 0, 0]
def w19mb_51 : List ℤ := [27830732408871981089, 406532989132543408, 4143231023875500, 45857045891, 751, 0, 0, 0]
def w19mb_52 : List ℤ := [39178150269992860007, 4070252318214890692, 619080744447826, 25821121, 859, 0, 0, 0]
def w19mb_53 : List ℤ := [5802896760296017551, 2260785927059321, 699339192904242, 41940685886, 1066, 0, 0, 0]
def w19mb_54 : List ℤ := [6529601580544203949, 3618071975732996488, 848086751047202, 71519762572, 2920, 0, 0, 0]
def w19mb_55 : List ℤ := [7856891518212877679, 6089496677945227943, 2262022965249446, 5791107021, 5324, 0, 0, 0]
def w19mb_56 : List ℤ := [20773113771405066752, 487538373482674961, 4051537277809715, 31336210447, 2906, 0, 0, 0]
def w19mb_57 : List ℤ := [36986850980074071375, 2596450098389686173, 2160255446988484, 21082890999, 3848, 0, 0, 0]
def w19mb_58 : List ℤ := [19568714217218596315, 1724566576501953699, 2803551464194748, 677730202, 2682, 0, 0, 0]
def w19mb_59 : List ℤ := [25226164045744803711, 54442665380647315, 1923886212038922, 35727320606, 5943, 0, 0, 0]
def w19mb_60 : List ℤ := [17221538569437830293, 2834985219789019324, 4164582249750980, 11244718658, 6092, 0, 0, 0]
def w19mb_61 : List ℤ := [36990216876206595806, 880600970703457685, 4182279272650445, 6251857040, 4898, 0, 0, 0]
def w19mb_62 : List ℤ := [36892310089317117006, 482072769215072006, 3299411186702272, 18819209138, 5014, 0, 0, 0]
def w19mb_63 : List ℤ := [28922465747408046289, 1431886475084997381, 3310471928421351, 57515255149, 2912, 0, 0, 0]
def w19mb_64 : List ℤ := [28824643066417342165, 4326008507672438065, 1876375596953583, 49122426367, 1330, 0, 0, 0]
def w19mb_65 : List ℤ := [16205459966795376906, 3646755117121854069, 838589701555922, 650231835, 4864, 0, 0, 0]
def w19mb_66 : List ℤ := [7189006464863843079, 47808401429642773, 3022724780938576, 23628511193, 3171, 0, 0, 0]
def w19mb_67 : List ℤ := [25793444717255190937, 1703396331971297456, 1933042504798527, 38615116536, 5598, 0, 0, 0]
def w19mb_68 : List ℤ := [16389969444529796183, 2748892946909811079, 3340526628366570, 24419251828, 7977, 0, 0, 0]
def w19mb_69 : List ℤ := [28123089903515943553, 1714884794518794901, 4663871953948471, 66319350778, 854, 0, 0, 0]
def w19mb_70 : List ℤ := [38996516022937359814, 4600545676284100316, 486593336241082, 103639954, 3177, 0, 0, 0]
def w19mb_71 : List ℤ := [4033550167775106075, 7131113784051392, 1789905077654991, 99971053713, 1806, 0, 0, 0]
def w19mb_72 : List ℤ := [14781700617071631535, 6755410723691393873, 989416078792722, 4216496071, 8275, 0, 0, 0]
def w19mb_73 : List ℤ := [8095516184879367214, 282235656608535919, 4466104388433972, 10423069003, 7340, 0, 0, 0]
def w19mb_74 : List ℤ := [36360659435178709984, 684875932234888679, 3887651259932482, 18138531221, 4164, 0, 0, 0]
def w19mb_75 : List ℤ := [31454039959353673269, 1175895254889792646, 2165907707789028, 47425992410, 9184, 0, 0, 0]
def w19mb_76 : List ℤ := [17418471381178873958, 3039492812483439133, 4671452376555591, 12116935875, 9587, 0, 0, 0]
def w19mb_77 : List ℤ := [37288516519956962772, 766981735061313894, 4784149552205449, 62090226628, 2856, 0, 0, 0]
def w19mb_78 : List ℤ := [37946284720704852358, 3881439370533355380, 1393183454640086, 47718849148, 3906, 0, 0, 0]
def w19mb_79 : List ℤ := [10966539932760810014, 2947179947071672832, 1868663839724820, 159084467, 850, 0, 0, 0]
def w19mb_80 : List ℤ := [14614737407936473376, 9640661625583552, 402383363432377, 65769019360, 8469, 0, 0, 0]
def w19mb_81 : List ℤ := [3135372091195527772, 3955172412012623772, 3914867205322924, 68210153500, 6191, 0, 0, 0]
def w19mb_82 : List ℤ := [30268570567146410703, 4049147069619672375, 2798211938175565, 2782591836, 9690, 0, 0, 0]
def w19mb_83 : List ℤ := [21473059243903723494, 163489287391230332, 4311383554923341, 26807784984, 11163, 0, 0, 0]
def w19mb_84 : List ℤ := [32913055741494021346, 1550309286950116209, 4867021276919747, 38551001544, 7778, 0, 0, 0]
def w19mb_85 : List ℤ := [36904073045715313625, 2205027431888528738, 3321627165254978, 21287637113, 10142, 0, 0, 0]
def w19mb_86 : List ℤ := [25012473115533967229, 1203586871435751069, 4252844401303928, 16248861148, 11463, 0, 0, 0]
def w19mb_87 : List ℤ := [31831334495125703990, 906954013289748458, 4719350552256556, 3903150379, 3553, 0, 0, 0]
def w19mb_88 : List ℤ := [35107528199041504979, 214016498183372933, 1441755633982551, 63991442411, 7336, 0, 0, 0]
def w19mb_89 : List ℤ := [10673234657045395434, 3474366898184965165, 2916731714921194, 54610306207, 13143, 0, 0, 0]
def w19mb_90 : List ℤ := [21447073627685125862, 2928507083824946534, 5117509713652493, 58854017218, 6203, 0, 0, 0]
def w19mb_91 : List ℤ := [37368211243144937699, 3121522435323888238, 2365384332335865, 54190843741, 6075, 0, 0, 0]
def w19mb_92 : List ℤ := [17152061454851252058, 2839988376563676480, 2273290299523954, 2736642608, 12219, 0, 0, 0]
def w19mb_93 : List ℤ := [16380953454343087858, 141917647993757129, 4505939250004711, 28276071467, 14160, 0, 0, 0]
def w19mb_94 : List ℤ := [32311587774110451573, 1442393664813430271, 5121966994134686, 11965235424, 3383, 0, 0, 0]
def w19mb_95 : List ℤ := [36493960486391102504, 601885024035784530, 1205606543899204, 118837511804, 9872, 0, 0, 0]
def w19mb_96 : List ℤ := [8547359141515274012, 5923088300114427043, 3432714079979002, 5657098548, 14886, 0, 0, 0]
def w19mb_97 : List ℤ := [24138281190046014874, 279163231532788401, 5097454652638502, 16678906934, 12115, 0, 0, 0]
def w19mb_98 : List ℤ := [35661708983072050244, 809398833850234686, 4078233056458759, 85762549306, 10289, 0, 0, 0]
def w19mb_99 : List ℤ := [28368634205447390381, 4120607428294402058, 3391017420328859, 85748004873, 1924, 0, 0, 0]
def w19mb_100 : List ℤ := [23422597826856135882, 4069992111473106517, 620944597009803, 20948630, 1889, 0, 0, 0]
def w19mb_101 : List ℤ := [4258675914853600616, 982466351734612, 604045517098662, 91594787825, 18003, 0, 0, 0]
def w19mb_102 : List ℤ := [4130220691676408292, 4244551723865787647, 5629000548971439, 20851885944, 7476, 0, 0, 0]
def w19mb_103 : List ℤ := [38204553757187245290, 952378202400137450, 2302297645605917, 136471222219, 7591, 0, 0, 0]
def w19mb_104 : List ℤ := [15546719347869139944, 6173543635703428573, 2282327283626457, 21792410661, 17360, 0, 0, 0]
def w19mb_105 : List ℤ := [15289470627435412803, 976413613609067043, 5138359356736410, 52831284411, 12019, 0, 0, 0]
def w19mb_106 : List ℤ := [34243057233889158457, 2336509494770503245, 3490501246159804, 7624703623, 19215, 0, 0, 0]
def w19mb_107 : List ℤ := [23114168648245000765, 333631043715282962, 5495235777893477, 17665430646, 0, 0, 0, 0]
def w19mb_108 : List ℤ := [36204532085286842297, 760623859452126755, 4507814979002159, 0, 0, 0, 0, 0]
def w19mb_109 : List ℤ := [29534233911717196741, 2563872556851663796, 0, 0, 0, 0, 0, 0]
def w19mb_110 : List ℤ := [33243913719250100923, 0, 0, 0, 0, 0, 0, 0]
def w19mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w19mb_0) (.leaf w19mb_64)) (.node (.leaf w19mb_32) (.leaf w19mb_96))) (.node (.node (.leaf w19mb_16) (.leaf w19mb_80)) (.leaf w19mb_48))) (.node (.node (.node (.leaf w19mb_8) (.leaf w19mb_72)) (.node (.leaf w19mb_40) (.leaf w19mb_104))) (.node (.node (.leaf w19mb_24) (.leaf w19mb_88)) (.leaf w19mb_56)))) (.node (.node (.node (.node (.leaf w19mb_4) (.leaf w19mb_68)) (.node (.leaf w19mb_36) (.leaf w19mb_100))) (.node (.node (.leaf w19mb_20) (.leaf w19mb_84)) (.leaf w19mb_52))) (.node (.node (.node (.leaf w19mb_12) (.leaf w19mb_76)) (.node (.leaf w19mb_44) (.leaf w19mb_108))) (.node (.node (.leaf w19mb_28) (.leaf w19mb_92)) (.leaf w19mb_60))))) (.node (.node (.node (.node (.node (.leaf w19mb_2) (.leaf w19mb_66)) (.node (.leaf w19mb_34) (.leaf w19mb_98))) (.node (.node (.leaf w19mb_18) (.leaf w19mb_82)) (.leaf w19mb_50))) (.node (.node (.node (.leaf w19mb_10) (.leaf w19mb_74)) (.node (.leaf w19mb_42) (.leaf w19mb_106))) (.node (.node (.leaf w19mb_26) (.leaf w19mb_90)) (.leaf w19mb_58)))) (.node (.node (.node (.node (.leaf w19mb_6) (.leaf w19mb_70)) (.node (.leaf w19mb_38) (.leaf w19mb_102))) (.node (.node (.leaf w19mb_22) (.leaf w19mb_86)) (.leaf w19mb_54))) (.node (.node (.node (.leaf w19mb_14) (.leaf w19mb_78)) (.node (.leaf w19mb_46) (.leaf w19mb_110))) (.node (.node (.leaf w19mb_30) (.leaf w19mb_94)) (.leaf w19mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w19mb_1) (.leaf w19mb_65)) (.node (.leaf w19mb_33) (.leaf w19mb_97))) (.node (.node (.leaf w19mb_17) (.leaf w19mb_81)) (.leaf w19mb_49))) (.node (.node (.node (.leaf w19mb_9) (.leaf w19mb_73)) (.node (.leaf w19mb_41) (.leaf w19mb_105))) (.node (.node (.leaf w19mb_25) (.leaf w19mb_89)) (.leaf w19mb_57)))) (.node (.node (.node (.node (.leaf w19mb_5) (.leaf w19mb_69)) (.node (.leaf w19mb_37) (.leaf w19mb_101))) (.node (.node (.leaf w19mb_21) (.leaf w19mb_85)) (.leaf w19mb_53))) (.node (.node (.node (.leaf w19mb_13) (.leaf w19mb_77)) (.node (.leaf w19mb_45) (.leaf w19mb_109))) (.node (.node (.leaf w19mb_29) (.leaf w19mb_93)) (.leaf w19mb_61))))) (.node (.node (.node (.node (.node (.leaf w19mb_3) (.leaf w19mb_67)) (.node (.leaf w19mb_35) (.leaf w19mb_99))) (.node (.node (.leaf w19mb_19) (.leaf w19mb_83)) (.leaf w19mb_51))) (.node (.node (.node (.leaf w19mb_11) (.leaf w19mb_75)) (.node (.leaf w19mb_43) (.leaf w19mb_107))) (.node (.node (.leaf w19mb_27) (.leaf w19mb_91)) (.leaf w19mb_59)))) (.node (.node (.node (.node (.leaf w19mb_7) (.leaf w19mb_71)) (.node (.leaf w19mb_39) (.leaf w19mb_103))) (.node (.node (.leaf w19mb_23) (.leaf w19mb_87)) (.leaf w19mb_55))) (.node (.node (.node (.leaf w19mb_15) (.leaf w19mb_79)) (.leaf w19mb_47)) (.node (.node (.leaf w19mb_31) (.leaf w19mb_95)) (.leaf w19mb_63))))))
def w19rb_0 : List ℤ := [1922629686861496321, 176499756078465025, 137129042640897, 907405303, 53, 2, 2, 2]
def w19rb_1 : List ℤ := [1922629686861496321, 176873992148221953, 138293536620545, 924801521, 55, 2, 2, 2]
def w19rb_2 : List ℤ := [1922629686861496321, 177247586388803585, 139463415824385, 942462991, 57, 2, 2, 2]
def w19rb_3 : List ℤ := [1922629686861496321, 177620540142387201, 140638679203841, 960392647, 58, 2, 2, 2]
def w19rb_4 : List ℤ := [1922629686861496321, 177992855824891905, 141819326496769, 978593437, 60, 2, 2, 2]
def w19rb_5 : List ℤ := [1922629686861496321, 178364535046930433, 143005355606017, 997068337, 62, 2, 2, 2]
def w19rb_6 : List ℤ := [1922629686861496321, 178735579955986433, 144196766269441, 1015820339, 64, 2, 2, 2]
def w19rb_7 : List ℤ := [1922629686861496321, 179105992162672641, 145393557176321, 1034852451, 66, 2, 2, 2]
def w19rb_8 : List ℤ := [1922629686861496321, 179475774351343617, 146595727540225, 1054167697, 69, 2, 2, 2]
def w19rb_9 : List ℤ := [1922629686861496321, 179844927327305729, 147803276050433, 1073769131, 71, 2, 2, 2]
def w19rb_10 : List ℤ := [1922629686861496321, 180213453238042625, 149016201658369, 1093659809, 73, 2, 2, 2]
def w19rb_11 : List ℤ := [1922629686861496321, 180581354767908865, 150234502791169, 1113842819, 76, 2, 2, 2]
def w19rb_12 : List ℤ := [1922629686861496321, 180948633259081729, 151458178662401, 1134321265, 78, 2, 2, 2]
def w19rb_13 : List ℤ := [1922629686861496321, 181315290859044865, 152687227437057, 1155098265, 80, 2, 2, 2]
def w19rb_14 : List ℤ := [1922629686861496321, 181681328909975553, 153921648066561, 1176176957, 83, 2, 2, 2]
def w19rb_15 : List ℤ := [1922629686861496321, 182046749559357441, 155161438978049, 1197560505, 86, 2, 2, 2]
def w19rb_16 : List ℤ := [1922629686861496321, 182411554954674177, 156406598336513, 1219252081, 88, 2, 2, 2]
def w19rb_17 : List ℤ := [1922629686861496321, 182775746706538497, 157657125093377, 1241254881, 91, 2, 2, 2]
def w19rb_18 : List ℤ := [1922629686861496321, 183139326157127681, 158913017151489, 1263572119, 94, 2, 2, 2]
def w19rb_19 : List ℤ := [1922629686861496321, 183502295722360833, 160174273462273, 1286207031, 97, 2, 2, 2]
def w19rb_20 : List ℤ := [1922629686861496321, 183864657281286145, 161440891666433, 1309162859, 100, 2, 2, 2]
def w19rb_21 : List ℤ := [1922629686861496321, 184226412712951809, 162712870715393, 1332442881, 103, 2, 2, 2]
def w19rb_22 : List ℤ := [1922629686861496321, 184587563627970561, 163990207987713, 1356050385, 106, 2, 2, 2]
def w19rb_23 : List ℤ := [1922629686861496321, 184948111636955137, 165272902434817, 1379988669, 110, 2, 2, 2]
def w19rb_24 : List ℤ := [1922629686861496321, 185308058350518273, 166560951173121, 1404261067, 113, 2, 2, 2]
def w19rb_25 : List ℤ := [1922629686861496321, 185667406453014529, 167854353154049, 1428870921, 117, 2, 2, 2]
def w19rb_26 : List ℤ := [1922629686861496321, 186026157018185729, 169153106280449, 1453821589, 120, 2, 2, 2]
def w19rb_27 : List ℤ := [1922629686861496321, 186384312193515521, 170457207930881, 1479116457, 124, 2, 2, 2]
def w19rb_28 : List ℤ := [1922629686861496321, 186741873589616641, 171766656532481, 1504758919, 128, 2, 2, 2]
def w19rb_29 : List ℤ := [1922629686861496321, 187098842817101825, 173081449725953, 1530752397, 132, 2, 2, 2]
def w19rb_30 : List ℤ := [1922629686861496321, 187455222291890177, 174401585414145, 1557100323, 136, 2, 2, 2]
def w19rb_31 : List ℤ := [1922629686861496321, 187811012819288065, 175727061237761, 1583806155, 140, 2, 2, 2]
def w19rb_32 : List ℤ := [1922629686861496321, 188166216546779137, 177057875099649, 1610873363, 144, 2, 2, 2]
def w19rb_33 : List ℤ := [1922629686861496321, 188520835353411585, 178394024902657, 1638305441, 148, 2, 2, 2]
def w19rb_34 : List ℤ := [1922629686861496321, 188874871118233601, 179735507763201, 1666105893, 153, 2, 2, 2]
def w19rb_35 : List ℤ := [1922629686861496321, 189228325451857921, 181082321846273, 1694278255, 157, 2, 2, 2]
def w19rb_36 : List ℤ := [1922629686861496321, 189581199696461825, 182434464006145, 1722826069, 162, 2, 2, 2]
def w19rb_37 : List ℤ := [1922629686861496321, 189933495731093505, 183791932407809, 1751752899, 167, 2, 2, 2]
def w19rb_38 : List ℤ := [1922629686861496321, 190285215971672065, 185154723905537, 1781062327, 172, 2, 2, 2]
def w19rb_39 : List ℤ := [1922629686861496321, 190636360955068417, 186522836926465, 1810757965, 177, 2, 2, 2]
def w19rb_40 : List ℤ := [1922629686861496321, 190986933097201665, 187896268062721, 1840843413, 182, 2, 2, 2]
def w19rb_41 : List ℤ := [1922629686861496321, 191336934008684545, 189275014692865, 1871322325, 187, 2, 2, 2]
def w19rb_42 : List ℤ := [1922629686861496321, 191686365300129793, 190659074195457, 1902198349, 193, 2, 2, 2]
def w19rb_43 : List ℤ := [1922629686861496321, 192035228850585601, 192048444473345, 1933475165, 199, 2, 2, 2]
def w19rb_44 : List ℤ := [1922629686861496321, 192383526002229249, 193443121856513, 1965156461, 204, 2, 2, 2]
def w19rb_45 : List ℤ := [1922629686861496321, 192731258097238017, 194843104247809, 1997245945, 210, 2, 2, 2]
def w19rb_46 : List ℤ := [1922629686861496321, 193078428088401921, 196248388501505, 2029747357, 216, 2, 2, 2]
def w19rb_47 : List ℤ := [1922629686861496321, 193425036244156417, 197658971734017, 2062664433, 222, 2, 2, 2]
def w19rb_48 : List ℤ := [1922629686861496321, 193771084980420609, 199074850799617, 2096000941, 229, 2, 2, 2]
def w19rb_49 : List ℤ := [1922629686861496321, 194116575370936321, 200496023076865, 2129760665, 235, 2, 2, 2]
def w19rb_50 : List ℤ := [1922629686861496321, 194461509831622657, 201922485420033, 2163947413, 242, 2, 2, 2]
def w19rb_51 : List ℤ := [1922629686861496321, 194805889167785985, 203354235469825, 2198564989, 249, 2, 2, 2]
def w19rb_52 : List ℤ := [1922629686861496321, 195149715526909953, 204791269031937, 2233617241, 256, 2, 2, 2]
def w19rb_53 : List ℤ := [1922629686861496321, 195492990519607297, 206233583484929, 2269108025, 263, 2, 2, 2]
def w19rb_54 : List ℤ := [1922629686861496321, 195835715488055297, 207681176207361, 2305041205, 271, 2, 2, 2]
def w19rb_55 : List ℤ := [1922629686861496321, 196177892311302145, 209134043791361, 2341420677, 278, 2, 2, 2]
def w19rb_56 : List ℤ := [1922629686861496321, 196519522063089665, 210592182566913, 2378250353, 286, 2, 2, 2]
def w19rb_57 : List ℤ := [1922629686861496321, 196860606890901505, 212055589650433, 2415534161, 294, 2, 2, 2]
def w19rb_58 : List ℤ := [1922629686861496321, 197201148136914945, 213524261634049, 2453276037, 302, 2, 2, 2]
def w19rb_59 : List ℤ := [1922629686861496321, 197541147411742721, 214998195109889, 2491479957, 310, 2, 2, 2]
def w19rb_60 : List ℤ := [1922629686861496321, 197880606325997569, 216477387194369, 2530149889, 319, 2, 2, 2]
def w19rb_61 : List ℤ := [1922629686861496321, 198219526221856769, 217961834217473, 2569289837, 328, 2, 2, 2]
def w19rb_62 : List ℤ := [1922629686861496321, 198557908978368513, 219451533033473, 2608903813, 337, 2, 2, 2]
def w19rb_63 : List ℤ := [1922629686861496321, 198895756474580993, 220946479972353, 2648995861, 346, 2, 2, 2]
def w19rb_64 : List ℤ := [1922629686861496321, 199233069247365121, 222446671626241, 2689570017, 355, 2, 2, 2]
def w19rb_65 : List ℤ := [1922629686861496321, 199569849444204545, 223952104325121, 2730630361, 365, 2, 2, 2]
def w19rb_66 : List ℤ := [1922629686861496321, 199906098675712001, 225462774923265, 2772180981, 375, 2, 2, 2]
def w19rb_67 : List ℤ := [1922629686861496321, 200241818284064769, 226978679488513, 2814225969, 385, 2, 2, 2]
def w19rb_68 : List ℤ := [1922629686861496321, 200577010148311041, 228499814875137, 2856769461, 395, 2, 2, 2]
def w19rb_69 : List ℤ := [1922629686861496321, 200911674805321729, 230026177150977, 2899815589, 406, 2, 2, 2]
def w19rb_70 : List ℤ := [1922629686861496321, 201245814939451393, 231557762383873, 2943368501, 417, 2, 2, 2]
def w19rb_71 : List ℤ := [1922629686861496321, 201579431356006401, 233094567690241, 2987432397, 428, 2, 2, 2]
def w19rb_72 : List ℤ := [1922629686861496321, 201912526202470401, 234636588875777, 3032011445, 439, 2, 2, 2]
def w19rb_73 : List ℤ := [1922629686861496321, 202245100015714305, 236183822532609, 3077109861, 451, 2, 2, 2]
def w19rb_74 : List ℤ := [1922629686861496321, 202577154943221761, 237736264466433, 3122731877, 463, 2, 2, 2]
def w19rb_75 : List ℤ := [1922629686861496321, 202908692327170049, 239293911007233, 3168881737, 475, 2, 2, 2]
def w19rb_76 : List ℤ := [1922629686861496321, 203239714046607361, 240856758484993, 3215563693, 487, 2, 2, 2]
def w19rb_77 : List ℤ := [1922629686861496321, 203570220369969153, 242424802705409, 3262782033, 500, 2, 2, 2]
def w19rb_78 : List ℤ := [1922629686861496321, 203900214518480897, 243998039998465, 3310541045, 513, 2, 2, 2]
def w19rb_79 : List ℤ := [1922629686861496321, 204229696492142593, 245576467218433, 3358845045, 527, 2, 2, 2]
def w19rb_80 : List ℤ := [1922629686861496321, 204558667901566977, 247160079122433, 3407698373, 540, 2, 2, 2]
def w19rb_81 : List ℤ := [1922629686861496321, 204887131162673153, 248748873089025, 3457105357, 554, 2, 2, 2]
def w19rb_82 : List ℤ := [1922629686861496321, 205215086543896577, 250342844399617, 3507070377, 568, 2, 2, 2]
def w19rb_83 : List ℤ := [1922629686861496321, 205542536192720897, 251941988335617, 3557597817, 583, 2, 2, 2]
def w19rb_84 : List ℤ := [1922629686861496321, 205869481719758849, 253546302275585, 3608692065, 598, 2, 2, 2]
def w19rb_85 : List ℤ := [1922629686861496321, 206195923930316801, 255155781500929, 3660357537, 613, 2, 2, 2]
def w19rb_86 : List ℤ := [1922629686861496321, 206521864435007489, 256770422341633, 3712598665, 629, 2, 2, 2]
def w19rb_87 : List ℤ := [1922629686861496321, 206847304844443649, 258390219554817, 3765419913, 645, 2, 2, 2]
def w19rb_88 : List ℤ := [1922629686861496321, 207172246500802561, 260015170519041, 3818825737, 661, 2, 2, 2]
def w19rb_89 : List ℤ := [1922629686861496321, 207496691283132417, 261645270515713, 3872820617, 678, 2, 2, 2]
def w19rb_90 : List ℤ := [1922629686861496321, 207820639191433217, 263280514826241, 3927409049, 695, 2, 2, 2]
def w19rb_91 : List ℤ := [1922629686861496321, 208144093446930433, 264920899780609, 3982595561, 712, 2, 2, 2]
def w19rb_92 : List ℤ := [1922629686861496321, 208467053781188609, 266566421184513, 4038384681, 730, 2, 2, 2]
def w19rb_93 : List ℤ := [1922629686861496321, 208789522341691393, 268217074843649, 4094780977, 748, 2, 2, 2]
def w19rb_94 : List ℤ := [1922629686861496321, 209111501007486977, 269872856039425, 4151788985, 766, 2, 2, 2]
def w19rb_95 : List ℤ := [1922629686861496321, 209432990047010817, 271533761101825, 4209413313, 785, 2, 2, 2]
def w19rb_96 : List ℤ := [1922629686861496321, 209753991876182017, 273199785312257, 4267658545, 805, 2, 2, 2]
def w19rb_97 : List ℤ := [1922629686861496321, 210074506763436033, 274870924476417, 4326529321, 824, 2, 2, 2]
def w19rb_98 : List ℤ := [1922629686861496321, 210394536856256513, 276547174400001, 4386030257, 845, 2, 2, 2]
def w19rb_99 : List ℤ := [1922629686861496321, 210714084033691649, 278228530364417, 4446165993, 865, 2, 2, 2]
def w19rb_100 : List ℤ := [1922629686861496321, 211033148295741441, 279914988175361, 4506941209, 886, 2, 2, 2]
def w19rb_101 : List ℤ := [1922629686861496321, 211351731521454081, 281606544162817, 4568360593, 908, 2, 2, 2]
def w19rb_102 : List ℤ := [1922629686861496321, 211669835589877761, 283303192559617, 4630428833, 930, 2, 2, 2]
def w19rb_103 : List ℤ := [1922629686861496321, 211987461037883393, 285004929695745, 4693150641, 952, 2, 2, 2]
def w19rb_104 : List ℤ := [1922629686861496321, 212304609744519169, 286711750328321, 4756530769, 975, 2, 2, 0]
def w19rb_105 : List ℤ := [1922629686861496321, 212621282783526913, 288423650787329, 4820573945, 999, 2, 0, 0]
def w19rb_106 : List ℤ := [1922629686861496321, 212937481765519361, 290140626354177, 4885284945, 1022, 0, 0, 0]
def w19rb_107 : List ℤ := [1922629686861496321, 213253207227367425, 291862672834561, 4950668545, 0, 0, 0, 0]
def w19rb_108 : List ℤ := [1922629686861496321, 213568461316554753, 293589784461313, 0, 0, 0, 0, 0]
def w19rb_109 : List ℤ := [1922629686861496321, 213883245106823169, 0, 0, 0, 0, 0, 0]
def w19rb_110 : List ℤ := [1922629686861496321, 0, 0, 0, 0, 0, 0, 0]
def w19rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w19rb_0) (.leaf w19rb_64)) (.node (.leaf w19rb_32) (.leaf w19rb_96))) (.node (.node (.leaf w19rb_16) (.leaf w19rb_80)) (.leaf w19rb_48))) (.node (.node (.node (.leaf w19rb_8) (.leaf w19rb_72)) (.node (.leaf w19rb_40) (.leaf w19rb_104))) (.node (.node (.leaf w19rb_24) (.leaf w19rb_88)) (.leaf w19rb_56)))) (.node (.node (.node (.node (.leaf w19rb_4) (.leaf w19rb_68)) (.node (.leaf w19rb_36) (.leaf w19rb_100))) (.node (.node (.leaf w19rb_20) (.leaf w19rb_84)) (.leaf w19rb_52))) (.node (.node (.node (.leaf w19rb_12) (.leaf w19rb_76)) (.node (.leaf w19rb_44) (.leaf w19rb_108))) (.node (.node (.leaf w19rb_28) (.leaf w19rb_92)) (.leaf w19rb_60))))) (.node (.node (.node (.node (.node (.leaf w19rb_2) (.leaf w19rb_66)) (.node (.leaf w19rb_34) (.leaf w19rb_98))) (.node (.node (.leaf w19rb_18) (.leaf w19rb_82)) (.leaf w19rb_50))) (.node (.node (.node (.leaf w19rb_10) (.leaf w19rb_74)) (.node (.leaf w19rb_42) (.leaf w19rb_106))) (.node (.node (.leaf w19rb_26) (.leaf w19rb_90)) (.leaf w19rb_58)))) (.node (.node (.node (.node (.leaf w19rb_6) (.leaf w19rb_70)) (.node (.leaf w19rb_38) (.leaf w19rb_102))) (.node (.node (.leaf w19rb_22) (.leaf w19rb_86)) (.leaf w19rb_54))) (.node (.node (.node (.leaf w19rb_14) (.leaf w19rb_78)) (.node (.leaf w19rb_46) (.leaf w19rb_110))) (.node (.node (.leaf w19rb_30) (.leaf w19rb_94)) (.leaf w19rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w19rb_1) (.leaf w19rb_65)) (.node (.leaf w19rb_33) (.leaf w19rb_97))) (.node (.node (.leaf w19rb_17) (.leaf w19rb_81)) (.leaf w19rb_49))) (.node (.node (.node (.leaf w19rb_9) (.leaf w19rb_73)) (.node (.leaf w19rb_41) (.leaf w19rb_105))) (.node (.node (.leaf w19rb_25) (.leaf w19rb_89)) (.leaf w19rb_57)))) (.node (.node (.node (.node (.leaf w19rb_5) (.leaf w19rb_69)) (.node (.leaf w19rb_37) (.leaf w19rb_101))) (.node (.node (.leaf w19rb_21) (.leaf w19rb_85)) (.leaf w19rb_53))) (.node (.node (.node (.leaf w19rb_13) (.leaf w19rb_77)) (.node (.leaf w19rb_45) (.leaf w19rb_109))) (.node (.node (.leaf w19rb_29) (.leaf w19rb_93)) (.leaf w19rb_61))))) (.node (.node (.node (.node (.node (.leaf w19rb_3) (.leaf w19rb_67)) (.node (.leaf w19rb_35) (.leaf w19rb_99))) (.node (.node (.leaf w19rb_19) (.leaf w19rb_83)) (.leaf w19rb_51))) (.node (.node (.node (.leaf w19rb_11) (.leaf w19rb_75)) (.node (.leaf w19rb_43) (.leaf w19rb_107))) (.node (.node (.leaf w19rb_27) (.leaf w19rb_91)) (.leaf w19rb_59)))) (.node (.node (.node (.node (.leaf w19rb_7) (.leaf w19rb_71)) (.node (.leaf w19rb_39) (.leaf w19rb_103))) (.node (.node (.leaf w19rb_23) (.leaf w19rb_87)) (.leaf w19rb_55))) (.node (.node (.node (.leaf w19rb_15) (.leaf w19rb_79)) (.leaf w19rb_47)) (.node (.node (.leaf w19rb_31) (.leaf w19rb_95)) (.leaf w19rb_63))))))
def w19cc_0 : List ℤ := [51314574582874]
def w19cc_1 : List ℤ := [47122480843410, 711459796606]
def w19cc_2 : List ℤ := [48023849621267, 1261327853430, 3318878210]
def w19cc_3 : List ℤ := [44950725344860, 1540180933389, 3778585871, 5946]
def w19cc_4 : List ℤ := [48101730171200, 664319750925, 3310135839, 8180, 0]
def w19cc_5 : List ℤ := [36230724822902, 2792785739922, 4038769368, 3293, 0, 0]
def w19cc_6 : List ℤ := [47141283497402, 1049095728134, 2284123274, 16104, 0, 0, 0]
def w19cc_7 : List ℤ := [21035837105382, 249489998711, 4909956186, 4322, 0, 0, 0, 0]
def w19cc_8 : List ℤ := [38812570939304, 9757721853250, 969369294, 1820, 0, 0, 0, 0]
def w19cc_9 : List ℤ := [48521901733538, 2793735691779, 6356382961, 24717, 0, 0, 0, 0]
def w19cc_10 : List ℤ := [11585146796886, 5524216393004, 4968185496, 29791, 0, 0, 0, 0]
def w19cc_11 : List ℤ := [45263433038343, 4531749191426, 527910497, 40493, 0, 0, 0, 0]
def w19cc_12 : List ℤ := [45530192346963, 1311966307443, 14973607903, 6426, 0, 0, 0, 0]
def w19cc_13 : List ℤ := [10083280342784, 166397119154, 3873215630, 31011, 0, 0, 0, 0]
def w19cc_14 : List ℤ := [40145043324556, 27474856812019, 465716821, 1036, 0, 0, 0, 0]
def w19cc_15 : List ℤ := [45474854567609, 1551458544310, 19971191194, 38050, 0, 0, 0, 0]
def w19cc_16 : List ℤ := [36962954935867, 202798383060, 4465822443, 39540, 0, 0, 0, 0]
def w19cc_17 : List ℤ := [74366849147728, 5186479033250, 4011142564, 2188, 0, 0, 0, 0]
def w19cc_18 : List ℤ := [13687884716004, 41594807958807, 49055827058, 150965, 0, 0, 0, 0]
def w19cc_19 : List ℤ := [34790694390446, 28699893733598, 264545309, 47548, 0, 0, 0, 0]
def w19cc_20 : List ℤ := [6271884851654, 162252228623, 110587967994, 6552, 0, 0, 0, 0]
def w19cc_21 : List ℤ := [30499332069074, 40079507580392, 496544027, 35657, 0, 0, 0, 0]
def w19cc_22 : List ℤ := [45955003139856, 1320206184990, 36215966493, 50526, 0, 0, 0, 0]
def w19cc_23 : List ℤ := [40217219787379, 3201229297473, 6329836418, 47357, 0, 0, 0, 0]
def w19cc_24 : List ℤ := [29657911137748, 4141998815530, 3336068727, 34803, 0, 0, 0, 0]
def w19cc_25 : List ℤ := [47577485942436, 527010194070, 2279637610, 26541, 0, 0, 0, 0]
def w19cc_26 : List ℤ := [45882304391808, 898450543837, 7104162451, 2885, 0, 0, 0, 0]
def w19cc_27 : List ℤ := [46569868279579, 2118008931197, 4172391096, 10923, 0, 0, 0, 0]
def w19cc_28 : List ℤ := [19535142903135, 231716345865, 4492015079, 15692, 0, 0, 0, 0]
def w19cc_29 : List ℤ := [46377318908204, 13198690723315, 1046231652, 1844, 0, 0, 0, 0]
def w19cc_30 : List ℤ := [47675762871081, 1010128481877, 11408234276, 43859, 0, 0, 0, 0]
def w19cc_31 : List ℤ := [45177575122943, 1917216440528, 4742470682, 19324, 0, 0, 0, 0]
def w19cc_32 : List ℤ := [10611513497761, 5424658865446, 4213055555, 16071, 0, 0, 0, 0]
def w19cc_33 : List ℤ := [19101120450527, 14260998005, 630216157, 42615, 0, 0, 0, 0]
def w19cc_34 : List ℤ := [31348892652487, 11761408329199, 4625676445, 29, 0, 0, 0, 0]
def w19cc_35 : List ℤ := [47836379793687, 5498094945255, 6261770031, 181024, 0, 0, 0, 0]
def w19cc_36 : List ℤ := [32680233197252, 3814932440498, 7417264049, 78388, 0, 0, 0, 0]
def w19cc_37 : List ℤ := [46339532591545, 343012824939, 2466881381, 51227, 0, 0, 0, 0]
def w19cc_38 : List ℤ := [46172655545716, 2224939020535, 6724264604, 2089, 0, 0, 0, 0]
def w19cc_39 : List ℤ := [29975646205709, 3853240679029, 4758719552, 28616, 0, 0, 0, 0]
def w19cc_40 : List ℤ := [33261485584625, 57473037246, 2260568307, 35305, 0, 0, 0, 0]
def w19cc_41 : List ℤ := [47893004397202, 5299690718529, 4124441865, 350, 0, 0, 0, 0]
def w19cc_42 : List ℤ := [17758345382061, 469467311122, 7319957758, 55805, 0, 0, 0, 0]
def w19cc_43 : List ℤ := [47593124489217, 14499438200403, 995358056, 6539, 0, 0, 0, 0]
def w19cc_44 : List ℤ := [24671037461419, 4859344593050, 14769508160, 52495, 0, 0, 0, 0]
def w19cc_45 : List ℤ := [23028191955618, 8315070925018, 1684488680, 129054, 0, 0, 0, 0]
def w19cc_46 : List ℤ := [41359551858482, 178779473211, 3140079894, 43276, 0, 0, 0, 0]
def w19cc_47 : List ℤ := [38811591829723, 2311024584077, 8269319377, 1705, 0, 0, 0, 0]
def w19cc_48 : List ℤ := [42529743230102, 3022997143552, 4146353923, 43029, 0, 0, 0, 0]
def w19cc_49 : List ℤ := [44421711392696, 3582934361069, 5261975268, 29825, 0, 0, 0, 0]
def w19cc_50 : List ℤ := [44518394992111, 314865937505, 5250967721, 41805, 0, 0, 0, 0]
def w19cc_51 : List ℤ := [41039285844042, 3694352644886, 5049091556, 3556, 0, 0, 0, 0]
def w19cc_52 : List ℤ := [49587254153594, 664379963699, 4408848122, 40540, 0, 0, 0, 0]
def w19cc_53 : List ℤ := [13754025992453, 5508381390625, 6775154501, 6791, 0, 0, 0, 0]
def w19cc_54 : List ℤ := [16377958726287, 10695317888, 837831341, 74987, 0, 0, 0, 0]
def w19cc_55 : List ℤ := [11725237411677, 14825087040739, 3412226981, 35, 0, 0, 0, 0]
def w19cc_56 : List ℤ := [3096595190413, 34848564016546, 3475044552, 204638, 0, 0, 0, 0]
def w19cc_57 : List ℤ := [46941144929484, 10420150974187, 12946215217, 293053, 0, 0, 0, 0]
def w19cc_58 : List ℤ := [33607309776278, 3692493816665, 87803827232, 33145, 0, 0, 0, 0]
def w19cc_59 : List ℤ := [38869729463400, 3443366971928, 3088233420, 679112, 0, 0, 0, 0]
def w19cc_60 : List ℤ := [31392304195473, 93499711818, 5598277395, 30141, 0, 0, 0, 0]
def w19cc_61 : List ℤ := [47700775339564, 6060476663428, 3321603090, 1353, 0, 0, 0, 0]
def w19cc_62 : List ℤ := [47999428731300, 1237761335353, 8902830971, 61683, 0, 0, 0, 0]
def w19cc_63 : List ℤ := [42072917786147, 673842874073, 5883926692, 24038, 0, 0, 0, 0]
def w19cc_64 : List ℤ := [41937550448203, 2283872176256, 4612965853, 8796, 0, 0, 0, 0]
def w19cc_65 : List ℤ := [29481391161589, 6922232074462, 5280403746, 26311, 0, 0, 0, 0]
def w19cc_66 : List ℤ := [15589834922006, 8300449840953, 3002588942, 91740, 0, 0, 0, 0]
def w19cc_67 : List ℤ := [39501593748429, 204782347811, 1908873899, 78606, 0, 0, 0, 0]
def w19cc_68 : List ℤ := [30347021918317, 2893815599543, 13011787165, 1480, 0, 0, 0, 0]
def w19cc_69 : List ℤ := [40984370783870, 6078539767556, 3284026122, 101713, 0, 0, 0, 0]
def w19cc_70 : List ℤ := [49380631272525, 2806900899402, 7387174859, 65603, 0, 0, 0, 0]
def w19cc_71 : List ℤ := [7801984746914, 6251762089678, 7636736015, 54000, 0, 0, 0, 0]
def w19cc_72 : List ℤ := [28656641004745, 60808473070, 661279947, 108593, 0, 0, 0, 0]
def w19cc_73 : List ℤ := [11053876298589, 15819963101912, 15395889565, 141, 0, 0, 0, 0]
def w19cc_74 : List ℤ := [47606006493134, 1710156537842, 2317038371, 859902, 0, 0, 0, 0]
def w19cc_75 : List ℤ := [44034113416810, 964476543087, 27114021155, 9874, 0, 0, 0, 0]
def w19cc_76 : List ℤ := [31539929942185, 1791967703721, 5480311639, 63279, 0, 0, 0, 0]
def w19cc_77 : List ℤ := [47849418825083, 6467071901392, 3300885833, 25569, 0, 0, 0, 0]
def w19cc_78 : List ℤ := [48727129273653, 1074349361112, 9939645816, 72278, 0, 0, 0, 0]
def w19cc_79 : List ℤ := [23157900301502, 5345518648131, 6709771671, 25782, 0, 0, 0, 0]
def w19cc_80 : List ℤ := [27142420772159, 8540137015733, 1918743559, 87082, 0, 0, 0, 0]
def w19cc_81 : List ℤ := [6263619723227, 22132429253, 5415152261, 65720, 0, 0, 0, 0]
def w19cc_82 : List ℤ := [8021379562620, 42375992988669, 994881286, 461, 0, 0, 0, 0]
def w19cc_83 : List ℤ := [11710388759114, 33654589256388, 41944163099, 162612, 0, 0, 0, 0]
def w19cc_84 : List ℤ := [45129708142732, 869641338811, 23406678889, 730808, 0, 0, 0, 0]
def w19cc_85 : List ℤ := [47957511708333, 2304867745604, 24707230061, 23280, 0, 0, 0, 0]
def w19cc_86 : List ℤ := [38699372954214, 3085235234296, 7237364229, 153627, 0, 0, 0, 0]
def w19cc_87 : List ℤ := [44276039139562, 2086778184575, 4648082972, 57326, 0, 0, 0, 0]
def w19cc_88 : List ℤ := [46718853603783, 1374315881981, 7374886021, 29789, 0, 0, 0, 0]
def w19cc_89 : List ℤ := [23337612785331, 307211593758, 7153083287, 28177, 0, 0, 0, 0]
def w19cc_90 : List ℤ := [34174551028454, 9990746764332, 2070996336, 5916, 0, 0, 0, 0]
def w19cc_91 : List ℤ := [47990394134034, 5748282940158, 8387255609, 91920, 0, 0, 0, 0]
def w19cc_92 : List ℤ := [30989527380647, 4363874529803, 10049252562, 157036, 0, 0, 0, 0]
def w19cc_93 : List ℤ := [29829259108084, 6149624581751, 3307695092, 115572, 0, 0, 0, 0]
def w19cc_94 : List ℤ := [44682710043196, 318266647685, 4922875944, 75779, 0, 0, 0, 0]
def w19cc_95 : List ℤ := [47671626836388, 2166255668588, 10137309371, 5926, 0, 0, 0, 0]
def w19cc_96 : List ℤ := [20026267528582, 846943110804, 7692670517, 63615, 0, 0, 0, 0]
def w19cc_97 : List ℤ := [32466193855014, 19848446008155, 1697169827, 17971, 0, 0, 0, 0]
def w19cc_98 : List ℤ := [47127173172479, 570008530418, 11503162051, 167291, 0, 0, 0, 0]
def w19cc_99 : List ℤ := [41599208234264, 1152452537290, 10536622072, 18957, 0, 0, 0, 0]
def w19cc_100 : List ℤ := [36819420584410, 6647304179718, 5807383500, 34476, 0, 0, 0, 0]
def w19cc_101 : List ℤ := [7663538162695, 7417177643808, 5470469170, 122125, 0, 0, 0, 0]
def w19cc_102 : List ℤ := [10250896309006, 7508006231, 1131738803, 138331, 0, 0, 0, 0]
def w19cc_103 : List ℤ := [40244023528373, 27787521800753, 5289568253, 38, 0, 0, 0, 0]
def w19cc_104 : List ℤ := [29473718893213, 1562692187604, 36851004526, 802087, 0, 0, 0, 0]
def w19cc_105 : List ℤ := [25617483905830, 14056370097463, 3839098897, 136510, 0, 0, 0, 0]
def w19cc_106 : List ℤ := [46034985515416, 2555011369472, 5196630809, 227572, 0, 0, 0, 0]
def w19cc_107 : List ℤ := [36976500301586, 3405368850941, 13460680333, 49619, 0, 0, 0, 0]
def w19cc_108 : List ℤ := [47507147226419, 605040292198, 5088373922, 138399, 0, 0, 0, 0]
def w19cc_109 : List ℤ := [42526250903335, 1074334533851, 9973334134, 11115, 0, 0, 0, 0]
def w19cc_110 : List ℤ := [45349229050397, 4045777136870, 6367764444, 32061, 0, 0, 0, 0]
def w19ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w19cc_0) (.leaf w19cc_64)) (.node (.leaf w19cc_32) (.leaf w19cc_96))) (.node (.node (.leaf w19cc_16) (.leaf w19cc_80)) (.leaf w19cc_48))) (.node (.node (.node (.leaf w19cc_8) (.leaf w19cc_72)) (.node (.leaf w19cc_40) (.leaf w19cc_104))) (.node (.node (.leaf w19cc_24) (.leaf w19cc_88)) (.leaf w19cc_56)))) (.node (.node (.node (.node (.leaf w19cc_4) (.leaf w19cc_68)) (.node (.leaf w19cc_36) (.leaf w19cc_100))) (.node (.node (.leaf w19cc_20) (.leaf w19cc_84)) (.leaf w19cc_52))) (.node (.node (.node (.leaf w19cc_12) (.leaf w19cc_76)) (.node (.leaf w19cc_44) (.leaf w19cc_108))) (.node (.node (.leaf w19cc_28) (.leaf w19cc_92)) (.leaf w19cc_60))))) (.node (.node (.node (.node (.node (.leaf w19cc_2) (.leaf w19cc_66)) (.node (.leaf w19cc_34) (.leaf w19cc_98))) (.node (.node (.leaf w19cc_18) (.leaf w19cc_82)) (.leaf w19cc_50))) (.node (.node (.node (.leaf w19cc_10) (.leaf w19cc_74)) (.node (.leaf w19cc_42) (.leaf w19cc_106))) (.node (.node (.leaf w19cc_26) (.leaf w19cc_90)) (.leaf w19cc_58)))) (.node (.node (.node (.node (.leaf w19cc_6) (.leaf w19cc_70)) (.node (.leaf w19cc_38) (.leaf w19cc_102))) (.node (.node (.leaf w19cc_22) (.leaf w19cc_86)) (.leaf w19cc_54))) (.node (.node (.node (.leaf w19cc_14) (.leaf w19cc_78)) (.node (.leaf w19cc_46) (.leaf w19cc_110))) (.node (.node (.leaf w19cc_30) (.leaf w19cc_94)) (.leaf w19cc_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w19cc_1) (.leaf w19cc_65)) (.node (.leaf w19cc_33) (.leaf w19cc_97))) (.node (.node (.leaf w19cc_17) (.leaf w19cc_81)) (.leaf w19cc_49))) (.node (.node (.node (.leaf w19cc_9) (.leaf w19cc_73)) (.node (.leaf w19cc_41) (.leaf w19cc_105))) (.node (.node (.leaf w19cc_25) (.leaf w19cc_89)) (.leaf w19cc_57)))) (.node (.node (.node (.node (.leaf w19cc_5) (.leaf w19cc_69)) (.node (.leaf w19cc_37) (.leaf w19cc_101))) (.node (.node (.leaf w19cc_21) (.leaf w19cc_85)) (.leaf w19cc_53))) (.node (.node (.node (.leaf w19cc_13) (.leaf w19cc_77)) (.node (.leaf w19cc_45) (.leaf w19cc_109))) (.node (.node (.leaf w19cc_29) (.leaf w19cc_93)) (.leaf w19cc_61))))) (.node (.node (.node (.node (.node (.leaf w19cc_3) (.leaf w19cc_67)) (.node (.leaf w19cc_35) (.leaf w19cc_99))) (.node (.node (.leaf w19cc_19) (.leaf w19cc_83)) (.leaf w19cc_51))) (.node (.node (.node (.leaf w19cc_11) (.leaf w19cc_75)) (.node (.leaf w19cc_43) (.leaf w19cc_107))) (.node (.node (.leaf w19cc_27) (.leaf w19cc_91)) (.leaf w19cc_59)))) (.node (.node (.node (.node (.leaf w19cc_7) (.leaf w19cc_71)) (.node (.leaf w19cc_39) (.leaf w19cc_103))) (.node (.node (.leaf w19cc_23) (.leaf w19cc_87)) (.leaf w19cc_55))) (.node (.node (.node (.leaf w19cc_15) (.leaf w19cc_79)) (.leaf w19cc_47)) (.node (.node (.leaf w19cc_31) (.leaf w19cc_95)) (.leaf w19cc_63))))))
def w19far_0 : List ℤ := [206]
def w19far_1 : List ℤ := [204]
def w19far_2 : List ℤ := [202]
def w19far_3 : List ℤ := [200]
def w19far_4 : List ℤ := [198]
def w19far_5 : List ℤ := [196]
def w19far_6 : List ℤ := [194]
def w19far_7 : List ℤ := [192]
def w19far_8 : List ℤ := [192]
def w19far_9 : List ℤ := [192]
def w19far_10 : List ℤ := [192]
def w19far_11 : List ℤ := [192]
def w19far_12 : List ℤ := [192]
def w19far_13 : List ℤ := [192]
def w19far_14 : List ℤ := [192]
def w19far_15 : List ℤ := [192]
def w19far_16 : List ℤ := [192]
def w19far_17 : List ℤ := [192]
def w19far_18 : List ℤ := [192]
def w19far_19 : List ℤ := [192]
def w19far_20 : List ℤ := [192]
def w19far_21 : List ℤ := [192]
def w19far_22 : List ℤ := [192]
def w19far_23 : List ℤ := [192]
def w19far_24 : List ℤ := [192]
def w19far_25 : List ℤ := [192]
def w19far_26 : List ℤ := [192]
def w19far_27 : List ℤ := [192]
def w19far_28 : List ℤ := [192]
def w19far_29 : List ℤ := [192]
def w19far_30 : List ℤ := [192]
def w19far_31 : List ℤ := [192]
def w19far_32 : List ℤ := [192]
def w19far_33 : List ℤ := [192]
def w19far_34 : List ℤ := [192]
def w19far_35 : List ℤ := [192]
def w19far_36 : List ℤ := [192]
def w19far_37 : List ℤ := [192]
def w19far_38 : List ℤ := [192]
def w19far_39 : List ℤ := [192]
def w19far_40 : List ℤ := [192]
def w19far_41 : List ℤ := [192]
def w19far_42 : List ℤ := [192]
def w19far_43 : List ℤ := [192]
def w19far_44 : List ℤ := [192]
def w19far_45 : List ℤ := [192]
def w19far_46 : List ℤ := [192]
def w19far_47 : List ℤ := [192]
def w19far_48 : List ℤ := [192]
def w19far_49 : List ℤ := [192]
def w19far_50 : List ℤ := [192]
def w19far_51 : List ℤ := [192]
def w19far_52 : List ℤ := [192]
def w19far_53 : List ℤ := [192]
def w19far_54 : List ℤ := [192]
def w19far_55 : List ℤ := [192]
def w19far_56 : List ℤ := [192]
def w19far_57 : List ℤ := [192]
def w19far_58 : List ℤ := [192]
def w19far_59 : List ℤ := [192]
def w19far_60 : List ℤ := [192]
def w19far_61 : List ℤ := [192]
def w19far_62 : List ℤ := [192]
def w19far_63 : List ℤ := [192]
def w19far_64 : List ℤ := [192]
def w19far_65 : List ℤ := [192]
def w19far_66 : List ℤ := [192]
def w19far_67 : List ℤ := [192]
def w19far_68 : List ℤ := [192]
def w19far_69 : List ℤ := [192]
def w19far_70 : List ℤ := [192]
def w19far_71 : List ℤ := [192]
def w19far_72 : List ℤ := [192]
def w19far_73 : List ℤ := [192]
def w19far_74 : List ℤ := [192]
def w19far_75 : List ℤ := [192]
def w19far_76 : List ℤ := [192]
def w19far_77 : List ℤ := [192]
def w19far_78 : List ℤ := [192]
def w19far_79 : List ℤ := [192]
def w19far_80 : List ℤ := [192]
def w19far_81 : List ℤ := [192]
def w19far_82 : List ℤ := [192]
def w19far_83 : List ℤ := [192]
def w19far_84 : List ℤ := [192]
def w19far_85 : List ℤ := [192]
def w19far_86 : List ℤ := [192]
def w19far_87 : List ℤ := [192]
def w19far_88 : List ℤ := [192]
def w19far_89 : List ℤ := [192]
def w19far_90 : List ℤ := [192]
def w19far_91 : List ℤ := [192]
def w19far_92 : List ℤ := [192]
def w19far_93 : List ℤ := [192]
def w19far_94 : List ℤ := [192]
def w19far_95 : List ℤ := [192]
def w19far_96 : List ℤ := [192]
def w19far_97 : List ℤ := [192]
def w19far_98 : List ℤ := [192]
def w19far_99 : List ℤ := [192]
def w19far_100 : List ℤ := [192]
def w19far_101 : List ℤ := [192]
def w19far_102 : List ℤ := [192]
def w19far_103 : List ℤ := [192]
def w19far_104 : List ℤ := [194]
def w19far_105 : List ℤ := [196]
def w19far_106 : List ℤ := [198]
def w19far_107 : List ℤ := [200]
def w19far_108 : List ℤ := [202]
def w19far_109 : List ℤ := [204]
def w19far_110 : List ℤ := [206]
def w19farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w19far_0) (.leaf w19far_64)) (.node (.leaf w19far_32) (.leaf w19far_96))) (.node (.node (.leaf w19far_16) (.leaf w19far_80)) (.leaf w19far_48))) (.node (.node (.node (.leaf w19far_8) (.leaf w19far_72)) (.node (.leaf w19far_40) (.leaf w19far_104))) (.node (.node (.leaf w19far_24) (.leaf w19far_88)) (.leaf w19far_56)))) (.node (.node (.node (.node (.leaf w19far_4) (.leaf w19far_68)) (.node (.leaf w19far_36) (.leaf w19far_100))) (.node (.node (.leaf w19far_20) (.leaf w19far_84)) (.leaf w19far_52))) (.node (.node (.node (.leaf w19far_12) (.leaf w19far_76)) (.node (.leaf w19far_44) (.leaf w19far_108))) (.node (.node (.leaf w19far_28) (.leaf w19far_92)) (.leaf w19far_60))))) (.node (.node (.node (.node (.node (.leaf w19far_2) (.leaf w19far_66)) (.node (.leaf w19far_34) (.leaf w19far_98))) (.node (.node (.leaf w19far_18) (.leaf w19far_82)) (.leaf w19far_50))) (.node (.node (.node (.leaf w19far_10) (.leaf w19far_74)) (.node (.leaf w19far_42) (.leaf w19far_106))) (.node (.node (.leaf w19far_26) (.leaf w19far_90)) (.leaf w19far_58)))) (.node (.node (.node (.node (.leaf w19far_6) (.leaf w19far_70)) (.node (.leaf w19far_38) (.leaf w19far_102))) (.node (.node (.leaf w19far_22) (.leaf w19far_86)) (.leaf w19far_54))) (.node (.node (.node (.leaf w19far_14) (.leaf w19far_78)) (.node (.leaf w19far_46) (.leaf w19far_110))) (.node (.node (.leaf w19far_30) (.leaf w19far_94)) (.leaf w19far_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w19far_1) (.leaf w19far_65)) (.node (.leaf w19far_33) (.leaf w19far_97))) (.node (.node (.leaf w19far_17) (.leaf w19far_81)) (.leaf w19far_49))) (.node (.node (.node (.leaf w19far_9) (.leaf w19far_73)) (.node (.leaf w19far_41) (.leaf w19far_105))) (.node (.node (.leaf w19far_25) (.leaf w19far_89)) (.leaf w19far_57)))) (.node (.node (.node (.node (.leaf w19far_5) (.leaf w19far_69)) (.node (.leaf w19far_37) (.leaf w19far_101))) (.node (.node (.leaf w19far_21) (.leaf w19far_85)) (.leaf w19far_53))) (.node (.node (.node (.leaf w19far_13) (.leaf w19far_77)) (.node (.leaf w19far_45) (.leaf w19far_109))) (.node (.node (.leaf w19far_29) (.leaf w19far_93)) (.leaf w19far_61))))) (.node (.node (.node (.node (.node (.leaf w19far_3) (.leaf w19far_67)) (.node (.leaf w19far_35) (.leaf w19far_99))) (.node (.node (.leaf w19far_19) (.leaf w19far_83)) (.leaf w19far_51))) (.node (.node (.node (.leaf w19far_11) (.leaf w19far_75)) (.node (.leaf w19far_43) (.leaf w19far_107))) (.node (.node (.leaf w19far_27) (.leaf w19far_91)) (.leaf w19far_59)))) (.node (.node (.node (.node (.leaf w19far_7) (.leaf w19far_71)) (.node (.leaf w19far_39) (.leaf w19far_103))) (.node (.node (.leaf w19far_23) (.leaf w19far_87)) (.leaf w19far_55))) (.node (.node (.node (.leaf w19far_15) (.leaf w19far_79)) (.leaf w19far_47)) (.node (.node (.leaf w19far_31) (.leaf w19far_95)) (.leaf w19far_63))))))
def w19Sigma : ℤ := 129926891992438082896762
def w19Mu : ℤ := 223414571577190725061
def w19C (k i : ℕ) : ℤ := w19ccT.get2 i (i - k)
def w19Wt : List ℕ := [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 47, 256, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]
def w19wt (i : ℕ) : ℕ := w19Wt.getD i 1
theorem w19_check : gramBandCheck 111 (64 + 2 * 8) 48 8 8 (scaleBand w19wt w19mbT.get2)
    (scaleBand w19wt w19rbT.get2) (scaleFar w19wt 256 (fun i => w19farT.get2 i 0)) w19Sigma w19C w19Mu = true := by decide +kernel
theorem w19_wt : ∀ i < 111, 0 < w19wt i ∧ w19wt i ≤ 256 := by decide +kernel
theorem w19_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 111, ∀ j < 111, near 8 i j → |W i j - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 111, ∑ j ∈ (range 111).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w19farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w19Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 111, x i ^ 2 ≤ qform 111 W x :=
  gramBand_scaled w19wt 256 (fun i hi => (w19_wt i hi).1) (fun i hi => (w19_wt i hi).2) (by decide)
    (by decide) (by decide) w19_check W hWs hnear hfar x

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
def ctrNums_15 : List ℤ := [517678498575290728448, 519374667521299316736, 521069540921753468928, 522763125940415365120, 524455429670770180096, 526146459137010696192, 527836221295004286976, 529524723033242730496, 531211971173774262272, 532897972473119440896, 534582733623170433024, 536266261252074373120, 537948561925100863488, 539629642145494728704, 541309508355312844800, 542988166936247402496, 544665624210433769472, 546341886441245179904, 548016959834073268224, 549690850537095102464, 551363564642027241472, 553035108184866816000]
def ctrNums_16 : List ℤ := [558042774980222713856, 559709695545514917888, 561375474917979324416, 563040118814171398144, 564703632899775987712, 566366022790254559232, 568027294051481550848, 569687452200370831360, 571346502705490952192, 573004450987671420928, 574661302420598292480, 576317062331400585216, 577971736001226866688, 579625328665813188608, 581277845516041191424, 582929291698487689216, 584579672315965603840, 586228992428056117248, 587877257051632566272, 589524471161375817728, 591170639690282303488, 592815767530163142656, 594459859532135923712, 596102920507109539840, 597744955226260242432, 599385968421501665280, 601025964785946066944, 602664948974360985600, 604302925603615932416, 605939899253124497408]
def ctrNums_17 : List ℤ := [610844847564555026432, 612477854355176554496, 614109880516270620672, 615740930411420188672, 617371008369661706240, 619000118685877010432, 620628265621178810368, 622255453403290796032, 623881686226921586688, 625506968254134222848, 627131303614709366784, 628754696406504046592, 630377150695804108800, 631998670517673394176, 633619259876296097792, 635238922745314803712, 636857663068165111808, 638475484758402662400, 640092391700028719104, 641708387747808411648, 643323476727586750464, 644937662436598743040, 646550948643775578112, 648163339090046877696, 649774837488638230528, 651385447525365579776, 652995172858923974656, 654604017121173831680, 656211983917422608384, 657819076826702807040, 659425299402046177280, 661030655170753855488, 662635147634663489536, 664238780270412300288, 665841556529696866304, 667443479839529500672, 669044553602490302464, 670644781196977504256, 672244165977452838912, 673842711274685202432, 675440420395989073920, 677037296625462542336, 678633343224219435008, 680228563430620528640, 681822960460500566016, 683416537507392651264, 685009297742749761536, 686601244316163375104, 688192380355580002304, 689782708967512997888, 691372233237253718016, 692960956229079269376, 694548880986457374720, 696136010532248485888, 697722347868906061824, 699307895978673700864, 700892657823780175872, 702476636346631847936, 704059834470002458624, 705642255097221349376, 707223901112357879808, 708804775380405452800, 710384880747461738496, 711964220040907325440, 713542796069582012416, 715120611623959265280, 716697669476317921280, 718273972380912713728, 719849523074141519872, 721424324274711560192, 722998378683803631616, 724571688985233326080, 726144257845611724800, 727716087914502553600, 729287181824579600384, 730857542191779676160, 732427171615455838208]
def ctrNums_18 : List ℤ := [737131699973267128320, 738698431289938804736, 740264444416306053120, 741829741855321489408, 743394326094372143104, 744958199605418131456, 746521364845129629696, 748083824255022923776, 749645580261593448448]
def ctrNums_19 : List ℤ := [754326651903796445184, 755885618266235207680, 757443893137110466560, 759001478855525924864, 760558377746461097984, 762114592120893341696, 763670124275919093760, 765224976494873411584, 766779151047447805952, 768332650189807419392, 769885476164706762752, 771437631201603223552, 772989117516771229696, 774539937313413136384, 776090092781769719808, 777639586099230539776, 779188419430440894464, 780736594927409168384, 782284114729613131776, 783830980964103749632, 785377195745608990720, 786922761176636588032, 788467679347574702080, 790011952336792453120, 791555582210739011584, 793098571024041508864, 794640920819601768448, 796182633628693168128, 797723711471054225408, 799264156354984148992, 800803970277434195968, 802343155224100470784, 803881713169515020288, 805419646077135224832, 806956955899433582592, 808493644577985134592, 810029714043555545088, 811565166216186691584, 813100003005282123776, 814634226309692391424, 816167838017797750784, 817700840007591526400, 819233234146762031104, 820765022292773306368, 822296206292945731584, 823826787984535584768, 825356769194813423616, 826886151741142073344, 828414937431053697024, 829943128062325686272, 831470725423057338368, 832997731291742863360, 834524147437347274752, 836049975619377692672, 837575217587957923840, 839099875083898585088, 840623949838768930816, 842147443574967631872, 843670358005791064064, 845192694835504218112, 846714455759407677440, 848235642463905382400, 849756256626572001280, 851276299916219514880, 852795773992961835008, 854314680508281126912, 855833021105091248128, 857350797417801842688, 858868011072381911040, 860384663686421676032, 861900756869194842112, 863416292221720199168, 864931271336822177792, 866445695799190749184, 867959567185441456128, 869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800, 875520682598644449280, 877031268192307642368, 878541311524963483648, 880050814110709972992, 881559777456082386944, 883068203060107149312, 884576092414355963904, 886083447002998767616, 887590268302856552448, 889096557783453532160, 890602316907068522496, 892107547128787107840, 893612249896551317504, 895116426651211137024, 896620078826573529088, 898123207849451978752, 899625815139715645440, 901127902110337859584, 902629470167444226048, 904130520710360203264, 905631055131658027008, 907131074817204027392, 908630581146204504064, 910129575491252256768, 911628059218371149824, 913126033687062511616, 914623500250348519424, 916120460254817812480, 917616915040668352512, 919112865941751332864, 920608314285614825472, 922103261393545592832]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12, ctrNums_13, ctrNums_14, ctrNums_15, ctrNums_16, ctrNums_17, ctrNums_18, ctrNums_19]
def sizes : List ℕ := [8, 4, 4, 5, 8, 6, 22, 6, 34, 8, 11, 8, 59, 15, 18, 22, 30, 77, 9, 111]
def nw (w : Fin 20) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (504403158265495552 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 14777, 5750452, 463097398, 26991685112, 224011101463, 14510374187177, 33155963109731, 532647896732560, 873091796491141, 1549566788134653, 2262837957561877, 2262837951707905, 8779703698, 20490013168, 49618524247, 135579454697, 908354567834, 1129052411617, 1129052409550]
noncomputable def r (w : Fin 20) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 20 → ℝ := ![(w0Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w1Mu : ℝ) / 2 ^ 64, (w2Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w3Mu : ℝ) / 2 ^ 64, (w4Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ 64, (w10Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w11Mu : ℝ) / 2 ^ 64, (w12Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w13Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w14Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w15Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w17Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w18Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w19Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 523104658136165

noncomputable def mbT : Fin 20 → RowTree := ![w0mbT, w1mbT, w2mbT, w3mbT, w4mbT, w5mbT, w6mbT, w7mbT, w8mbT, w9mbT, w10mbT, w11mbT, w12mbT, w13mbT, w14mbT, w15mbT, w16mbT, w17mbT, w18mbT, w19mbT]
noncomputable def rbT : Fin 20 → RowTree := ![w0rbT, w1rbT, w2rbT, w3rbT, w4rbT, w5rbT, w6rbT, w7rbT, w8rbT, w9rbT, w10rbT, w11rbT, w12rbT, w13rbT, w14rbT, w15rbT, w16rbT, w17rbT, w18rbT, w19rbT]
noncomputable def farT : Fin 20 → RowTree := ![w0farT, w1farT, w2farT, w3farT, w4farT, w5farT, w6farT, w7farT, w8farT, w9farT, w10farT, w11farT, w12farT, w13farT, w14farT, w15farT, w16farT, w17farT, w18farT, w19farT]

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
    (hW : ∀ i < 22, ∀ j < 22, near 8 i j → |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) - (symm (bandUp 8 w15mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w15rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 22, ∑ j ∈ (range 22).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)| ≤
      (w15farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 22 → ℝ) :
    μw 15 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 22, ∑ j : Fin 22, wheelForm Z S0 (ctrW 15 i) (ctrW 15 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 15 i) (ctrW 15 j)) (fun _ _ => rfl) _
    (w15_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc16 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 30, ∀ j < 30, near 8 i j → |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 30, ∑ j ∈ (range 30).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)| ≤
      (w16farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 30 → ℝ) :
    μw 16 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 30, ∑ j : Fin 30, wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)) (fun _ _ => rfl) _
    (w16_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc17 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 77, ∀ j < 77, near 8 i j → |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 77, ∑ j ∈ (range 77).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)| ≤
      (w17farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 77 → ℝ) :
    μw 17 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 77, ∑ j : Fin 77, wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)) (fun _ _ => rfl) _
    (w17_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc18 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 9, ∀ j < 9, near 8 i j → |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) - (symm (bandUp 8 w18mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w18rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)| ≤
      (w18farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 9 → ℝ) :
    μw 18 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 9, ∑ j : Fin 9, wheelForm Z S0 (ctrW 18 i) (ctrW 18 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 18 i) (ctrW 18 j)) (fun _ _ => rfl) _
    (w18_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc19 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 111, ∀ j < 111, near 8 i j → |wheelForm Z S0 (ctrW 19 i) (ctrW 19 j) - (symm (bandUp 8 w19mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w19rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 111, ∑ j ∈ (range 111).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 19 i) (ctrW 19 j)| ≤
      (w19farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 111 → ℝ) :
    μw 19 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 111, ∑ j : Fin 111, wheelForm Z S0 (ctrW 19 i) (ctrW 19 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 19 i) (ctrW 19 j)) (fun _ _ => rfl) _
    (w19_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem gap : ∀ w : Fin 20, (mucNum : ℝ) / 2 ^ 64 ≤ μw w - r w := by
  intro w; fin_cases w <;> norm_num [μw, r, rNums, mucNum, w0Mu, w1Mu, w2Mu, w3Mu, w4Mu, w5Mu, w6Mu, w7Mu, w8Mu, w9Mu, w10Mu, w11Mu, w12Mu, w13Mu, w14Mu, w15Mu, w16Mu, w17Mu, w18Mu, w19Mu]

theorem mbT_0 : mbT (⟨0, by decide⟩ : Fin 20) = w0mbT := rfl
theorem rbT_0 : rbT (⟨0, by decide⟩ : Fin 20) = w0rbT := rfl
theorem farT_0 : farT (⟨0, by decide⟩ : Fin 20) = w0farT := rfl
theorem mbT_1 : mbT (⟨1, by decide⟩ : Fin 20) = w1mbT := rfl
theorem rbT_1 : rbT (⟨1, by decide⟩ : Fin 20) = w1rbT := rfl
theorem farT_1 : farT (⟨1, by decide⟩ : Fin 20) = w1farT := rfl
theorem mbT_2 : mbT (⟨2, by decide⟩ : Fin 20) = w2mbT := rfl
theorem rbT_2 : rbT (⟨2, by decide⟩ : Fin 20) = w2rbT := rfl
theorem farT_2 : farT (⟨2, by decide⟩ : Fin 20) = w2farT := rfl
theorem mbT_3 : mbT (⟨3, by decide⟩ : Fin 20) = w3mbT := rfl
theorem rbT_3 : rbT (⟨3, by decide⟩ : Fin 20) = w3rbT := rfl
theorem farT_3 : farT (⟨3, by decide⟩ : Fin 20) = w3farT := rfl
theorem mbT_4 : mbT (⟨4, by decide⟩ : Fin 20) = w4mbT := rfl
theorem rbT_4 : rbT (⟨4, by decide⟩ : Fin 20) = w4rbT := rfl
theorem farT_4 : farT (⟨4, by decide⟩ : Fin 20) = w4farT := rfl
theorem mbT_5 : mbT (⟨5, by decide⟩ : Fin 20) = w5mbT := rfl
theorem rbT_5 : rbT (⟨5, by decide⟩ : Fin 20) = w5rbT := rfl
theorem farT_5 : farT (⟨5, by decide⟩ : Fin 20) = w5farT := rfl
theorem mbT_6 : mbT (⟨6, by decide⟩ : Fin 20) = w6mbT := rfl
theorem rbT_6 : rbT (⟨6, by decide⟩ : Fin 20) = w6rbT := rfl
theorem farT_6 : farT (⟨6, by decide⟩ : Fin 20) = w6farT := rfl
theorem mbT_7 : mbT (⟨7, by decide⟩ : Fin 20) = w7mbT := rfl
theorem rbT_7 : rbT (⟨7, by decide⟩ : Fin 20) = w7rbT := rfl
theorem farT_7 : farT (⟨7, by decide⟩ : Fin 20) = w7farT := rfl
theorem mbT_8 : mbT (⟨8, by decide⟩ : Fin 20) = w8mbT := rfl
theorem rbT_8 : rbT (⟨8, by decide⟩ : Fin 20) = w8rbT := rfl
theorem farT_8 : farT (⟨8, by decide⟩ : Fin 20) = w8farT := rfl
theorem mbT_9 : mbT (⟨9, by decide⟩ : Fin 20) = w9mbT := rfl
theorem rbT_9 : rbT (⟨9, by decide⟩ : Fin 20) = w9rbT := rfl
theorem farT_9 : farT (⟨9, by decide⟩ : Fin 20) = w9farT := rfl
theorem mbT_10 : mbT (⟨10, by decide⟩ : Fin 20) = w10mbT := rfl
theorem rbT_10 : rbT (⟨10, by decide⟩ : Fin 20) = w10rbT := rfl
theorem farT_10 : farT (⟨10, by decide⟩ : Fin 20) = w10farT := rfl
theorem mbT_11 : mbT (⟨11, by decide⟩ : Fin 20) = w11mbT := rfl
theorem rbT_11 : rbT (⟨11, by decide⟩ : Fin 20) = w11rbT := rfl
theorem farT_11 : farT (⟨11, by decide⟩ : Fin 20) = w11farT := rfl
theorem mbT_12 : mbT (⟨12, by decide⟩ : Fin 20) = w12mbT := rfl
theorem rbT_12 : rbT (⟨12, by decide⟩ : Fin 20) = w12rbT := rfl
theorem farT_12 : farT (⟨12, by decide⟩ : Fin 20) = w12farT := rfl
theorem mbT_13 : mbT (⟨13, by decide⟩ : Fin 20) = w13mbT := rfl
theorem rbT_13 : rbT (⟨13, by decide⟩ : Fin 20) = w13rbT := rfl
theorem farT_13 : farT (⟨13, by decide⟩ : Fin 20) = w13farT := rfl
theorem mbT_14 : mbT (⟨14, by decide⟩ : Fin 20) = w14mbT := rfl
theorem rbT_14 : rbT (⟨14, by decide⟩ : Fin 20) = w14rbT := rfl
theorem farT_14 : farT (⟨14, by decide⟩ : Fin 20) = w14farT := rfl
theorem mbT_15 : mbT (⟨15, by decide⟩ : Fin 20) = w15mbT := rfl
theorem rbT_15 : rbT (⟨15, by decide⟩ : Fin 20) = w15rbT := rfl
theorem farT_15 : farT (⟨15, by decide⟩ : Fin 20) = w15farT := rfl
theorem mbT_16 : mbT (⟨16, by decide⟩ : Fin 20) = w16mbT := rfl
theorem rbT_16 : rbT (⟨16, by decide⟩ : Fin 20) = w16rbT := rfl
theorem farT_16 : farT (⟨16, by decide⟩ : Fin 20) = w16farT := rfl
theorem mbT_17 : mbT (⟨17, by decide⟩ : Fin 20) = w17mbT := rfl
theorem rbT_17 : rbT (⟨17, by decide⟩ : Fin 20) = w17rbT := rfl
theorem farT_17 : farT (⟨17, by decide⟩ : Fin 20) = w17farT := rfl
theorem mbT_18 : mbT (⟨18, by decide⟩ : Fin 20) = w18mbT := rfl
theorem rbT_18 : rbT (⟨18, by decide⟩ : Fin 20) = w18rbT := rfl
theorem farT_18 : farT (⟨18, by decide⟩ : Fin 20) = w18farT := rfl
theorem mbT_19 : mbT (⟨19, by decide⟩ : Fin 20) = w19mbT := rfl
theorem rbT_19 : rbT (⟨19, by decide⟩ : Fin 20) = w19rbT := rfl
theorem farT_19 : farT (⟨19, by decide⟩ : Fin 20) = w19farT := rfl

attribute [local irreducible] Topimatic.GramCertificate.wheelForm Topimatic.GramCertificate.RowTree.get2
  Topimatic.GramCertificate.symm Topimatic.GramCertificate.bandUp Topimatic.GramCertificate.near ctrW S0

/-- **§ 7.4, S = 0.4375, X = 1000000: `W ⪰ μ_c I` on the 465 wheels**, under the boxes of the windows
and the cross row sums. Each window is certified by T12; the gluing is `windows_by_margin` (T12_15). -/
theorem margin_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ w : Fin 20, ∀ i < nw w, ∀ j < nw w, near 8 i j →
      |wheelForm Z S0 (ctrW w i) (ctrW w j) - (symm (bandUp 8 (mbT w).get2) i j : ℝ) / 2 ^ 64| ≤
        |(symm (bandUp 8 (rbT w).get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ w : Fin 20, ∀ i < nw w, ∑ j ∈ (range (nw w)).filter (fun j => ¬ near 8 i j),
      |wheelForm Z S0 (ctrW w i) (ctrW w j)| ≤ ((farT w).get2 i 0 : ℝ) / 2 ^ 64)
    (hr : ∀ p : (Σ w, Fin (nw w)), ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1),
      |wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2)| ≤ r p.1)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    (mucNum : ℝ) / 2 ^ 64 * ∑ p, x p ^ 2 ≤
      ∑ p : (Σ w, Fin (nw w)), ∑ q : (Σ w, Fin (nw w)), wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2) * x p * x q := by
  refine gram_windows_by_margin nw (fun p q => wheelForm Z S0 (ctrW p.1 p.2) (ctrW q.1 q.2))
    (fun p q => wheelForm_symm Z _ _ _) μw r _ ?_ hr gap x
  intro w; fin_cases w
  · have hWw := hW (⟨0, by decide⟩ : Fin 20)
    have hFw := hF (⟨0, by decide⟩ : Fin 20)
    simp only [mbT_0, rbT_0] at hWw
    simp only [farT_0] at hFw
    exact loc0 Z hWw hFw
  · have hWw := hW (⟨1, by decide⟩ : Fin 20)
    have hFw := hF (⟨1, by decide⟩ : Fin 20)
    simp only [mbT_1, rbT_1] at hWw
    simp only [farT_1] at hFw
    exact loc1 Z hWw hFw
  · have hWw := hW (⟨2, by decide⟩ : Fin 20)
    have hFw := hF (⟨2, by decide⟩ : Fin 20)
    simp only [mbT_2, rbT_2] at hWw
    simp only [farT_2] at hFw
    exact loc2 Z hWw hFw
  · have hWw := hW (⟨3, by decide⟩ : Fin 20)
    have hFw := hF (⟨3, by decide⟩ : Fin 20)
    simp only [mbT_3, rbT_3] at hWw
    simp only [farT_3] at hFw
    exact loc3 Z hWw hFw
  · have hWw := hW (⟨4, by decide⟩ : Fin 20)
    have hFw := hF (⟨4, by decide⟩ : Fin 20)
    simp only [mbT_4, rbT_4] at hWw
    simp only [farT_4] at hFw
    exact loc4 Z hWw hFw
  · have hWw := hW (⟨5, by decide⟩ : Fin 20)
    have hFw := hF (⟨5, by decide⟩ : Fin 20)
    simp only [mbT_5, rbT_5] at hWw
    simp only [farT_5] at hFw
    exact loc5 Z hWw hFw
  · have hWw := hW (⟨6, by decide⟩ : Fin 20)
    have hFw := hF (⟨6, by decide⟩ : Fin 20)
    simp only [mbT_6, rbT_6] at hWw
    simp only [farT_6] at hFw
    exact loc6 Z hWw hFw
  · have hWw := hW (⟨7, by decide⟩ : Fin 20)
    have hFw := hF (⟨7, by decide⟩ : Fin 20)
    simp only [mbT_7, rbT_7] at hWw
    simp only [farT_7] at hFw
    exact loc7 Z hWw hFw
  · have hWw := hW (⟨8, by decide⟩ : Fin 20)
    have hFw := hF (⟨8, by decide⟩ : Fin 20)
    simp only [mbT_8, rbT_8] at hWw
    simp only [farT_8] at hFw
    exact loc8 Z hWw hFw
  · have hWw := hW (⟨9, by decide⟩ : Fin 20)
    have hFw := hF (⟨9, by decide⟩ : Fin 20)
    simp only [mbT_9, rbT_9] at hWw
    simp only [farT_9] at hFw
    exact loc9 Z hWw hFw
  · have hWw := hW (⟨10, by decide⟩ : Fin 20)
    have hFw := hF (⟨10, by decide⟩ : Fin 20)
    simp only [mbT_10, rbT_10] at hWw
    simp only [farT_10] at hFw
    exact loc10 Z hWw hFw
  · have hWw := hW (⟨11, by decide⟩ : Fin 20)
    have hFw := hF (⟨11, by decide⟩ : Fin 20)
    simp only [mbT_11, rbT_11] at hWw
    simp only [farT_11] at hFw
    exact loc11 Z hWw hFw
  · have hWw := hW (⟨12, by decide⟩ : Fin 20)
    have hFw := hF (⟨12, by decide⟩ : Fin 20)
    simp only [mbT_12, rbT_12] at hWw
    simp only [farT_12] at hFw
    exact loc12 Z hWw hFw
  · have hWw := hW (⟨13, by decide⟩ : Fin 20)
    have hFw := hF (⟨13, by decide⟩ : Fin 20)
    simp only [mbT_13, rbT_13] at hWw
    simp only [farT_13] at hFw
    exact loc13 Z hWw hFw
  · have hWw := hW (⟨14, by decide⟩ : Fin 20)
    have hFw := hF (⟨14, by decide⟩ : Fin 20)
    simp only [mbT_14, rbT_14] at hWw
    simp only [farT_14] at hFw
    exact loc14 Z hWw hFw
  · have hWw := hW (⟨15, by decide⟩ : Fin 20)
    have hFw := hF (⟨15, by decide⟩ : Fin 20)
    simp only [mbT_15, rbT_15] at hWw
    simp only [farT_15] at hFw
    exact loc15 Z hWw hFw
  · have hWw := hW (⟨16, by decide⟩ : Fin 20)
    have hFw := hF (⟨16, by decide⟩ : Fin 20)
    simp only [mbT_16, rbT_16] at hWw
    simp only [farT_16] at hFw
    exact loc16 Z hWw hFw
  · have hWw := hW (⟨17, by decide⟩ : Fin 20)
    have hFw := hF (⟨17, by decide⟩ : Fin 20)
    simp only [mbT_17, rbT_17] at hWw
    simp only [farT_17] at hFw
    exact loc17 Z hWw hFw
  · have hWw := hW (⟨18, by decide⟩ : Fin 20)
    have hFw := hF (⟨18, by decide⟩ : Fin 20)
    simp only [mbT_18, rbT_18] at hWw
    simp only [farT_18] at hFw
    exact loc18 Z hWw hFw
  · have hWw := hW (⟨19, by decide⟩ : Fin 20)
    have hFw := hF (⟨19, by decide⟩ : Fin 20)
    simp only [mbT_19, rbT_19] at hWw
    simp only [farT_19] at hFw
    exact loc19 Z hWw hFw

end Topimatic.WindowsByMargin_n1_0_4375_1000000
