/- A configuration of the windows by the margin (§ 7.4), each window certified by a Gram certificate.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled

/-! # § 7.4: S = 0.37890625, X = 100000000, 19 windows, 465 wheels: `W ⪰ μ_c I`

Each window is known in boxes (b_lib.Ball.W: Arb, and floats with error bounds from the IEEE 754 rules alone, rounded
outward to `2^-P`); the cross row sums are bounded by `r_w` (kabs_bound, |Im γ| < ½ and Trudgian). Both are
hypotheses. Each window is certified by T12 (row test, or the weighted fallback); `gram_windows_by_margin`
(T12_15) glues them. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.WindowsByMargin_n1_0_37890625_100000000

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

def w0mb_0 : List ℤ := [13576923684350397714, 0, 0, 0, 0, 0, 0, 0]
def w0mb_1 : List ℤ := [5840815209991377452, 0, 0, 0, 0, 0, 0, 0]
def w0mb_2 : List ℤ := [11483612452177889497, 220, 0, 0, 0, 0, 0, 0]
def w0mb_3 : List ℤ := [889891936992561082, 45794, 0, 0, 0, 0, 0, 0]
def w0mb_4 : List ℤ := [1814699081745868109, 991182, 0, 0, 0, 0, 0, 0]
def w0mb_5 : List ℤ := [15480984097001686525, (-10226697), 0, 0, 0, 0, 0, 0]
def w0mb_6 : List ℤ := [24910413679474746451, 185037908, 0, 0, 0, 0, 0, 0]
def w0mb_7 : List ℤ := [1927469329188637013, 0, 0, 0, 0, 0, 0, 0]
def w0mbT : RowTree := .node (.node (.node (.leaf w0mb_0) (.leaf w0mb_4)) (.node (.leaf w0mb_2) (.leaf w0mb_6))) (.node (.node (.leaf w0mb_1) (.leaf w0mb_5)) (.node (.leaf w0mb_3) (.leaf w0mb_7)))
def w0rb_0 : List ℤ := [785860391392509953, 2, 2, 2, 2, 2, 2, 2]
def w0rb_1 : List ℤ := [785860389245026305, 1811, 2, 2, 2, 2, 2, 0]
def w0rb_2 : List ℤ := [785860391392509953, 12079, 2, 2, 2, 2, 0, 0]
def w0rb_3 : List ℤ := [785860389245026305, 2522001, 2, 2, 2, 0, 0, 0]
def w0rb_4 : List ℤ := [785860389245026305, 74482717, 2, 2, 0, 0, 0, 0]
def w0rb_5 : List ℤ := [785860389245026305, 801039109, 2, 0, 0, 0, 0, 0]
def w0rb_6 : List ℤ := [785860389245026305, 4734654193, 0, 0, 0, 0, 0, 0]
def w0rb_7 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w0rbT : RowTree := .node (.node (.node (.leaf w0rb_0) (.leaf w0rb_4)) (.node (.leaf w0rb_2) (.leaf w0rb_6))) (.node (.node (.leaf w0rb_1) (.leaf w0rb_5)) (.node (.leaf w0rb_3) (.leaf w0rb_7)))
def w0cc_0 : List ℤ := [80145735131086]
def w0cc_1 : List ℤ := [47654322864810, 0]
def w0cc_2 : List ℤ := [72799320237654, 0, 0]
def w0cc_3 : List ℤ := [2113793025166, 0, 0, 0]
def w0cc_4 : List ℤ := [10482919310822, 33, 0, 0, 0]
def w0cc_5 : List ℤ := [86286471348338, 51, 0, 0, 0, 0]
def w0cc_6 : List ℤ := [111833180015630, (-63), 0, 0, 0, 0, 0]
def w0cc_7 : List ℤ := [13054567284157, 888, 0, 0, 0, 0, 0, 0]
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
def w0Sigma : ℤ := 14912455646108989447347896
def w0Mu : ℤ := 1727906149885906442395404
def w0C (k i : ℕ) : ℤ := w0ccT.get2 i (i - k)
def w0Wt : List ℕ := [1448, 1448, 1448, 4096, 1448, 1448, 1448, 1448]
def w0wt (i : ℕ) : ℕ := w0Wt.getD i 1
theorem w0_check : gramBandCheck 8 (64 + 2 * 12) 48 8 8 (scaleBand w0wt w0mbT.get2)
    (scaleBand w0wt w0rbT.get2) (scaleFar w0wt 4096 (fun i => w0farT.get2 i 0)) w0Sigma w0C w0Mu = true := by decide +kernel
theorem w0_wt : ∀ i < 8, 0 < w0wt i ∧ w0wt i ≤ 4096 := by decide +kernel
theorem w0_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 8, ∀ j < 8, near 8 i j → |W i j - (symm (bandUp 8 w0mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w0rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 8, ∑ j ∈ (range 8).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w0farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w0Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 8, x i ^ 2 ≤ qform 8 W x :=
  gramBand_scaled w0wt 4096 (fun i hi => (w0_wt i hi).1) (fun i hi => (w0_wt i hi).2) (by decide)
    (by decide) (by decide) w0_check W hWs hnear hfar x

def w1mb_0 : List ℤ := [9081335794249718188, 1033469340, 0, 0, 0, 0, 0, 0]
def w1mb_1 : List ℤ := [25178046864497094905, (-3047849998), 0, 0, 0, 0, 0, 0]
def w1mb_2 : List ℤ := [16801421531920793858, 13240476549, 0, 0, 0, 0, 0, 0]
def w1mb_3 : List ℤ := [12208617088254395708, 0, 0, 0, 0, 0, 0, 0]
def w1mbT : RowTree := .node (.node (.leaf w1mb_0) (.leaf w1mb_2)) (.node (.leaf w1mb_1) (.leaf w1mb_3))
def w1rb_0 : List ℤ := [785860391392509953, 147760188929, 2, 2, 0, 0, 0, 0]
def w1rb_1 : List ℤ := [785860391392509953, 323962699777, 2, 0, 0, 0, 0, 0]
def w1rb_2 : List ℤ := [785860391392509953, 635557515265, 0, 0, 0, 0, 0, 0]
def w1rb_3 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w1rbT : RowTree := .node (.node (.leaf w1rb_0) (.leaf w1rb_2)) (.node (.leaf w1rb_1) (.leaf w1rb_3))
def w1cc_0 : List ℤ := [18875591361708]
def w1cc_1 : List ℤ := [263611711002601, 235156]
def w1cc_2 : List ℤ := [183067747646560, (-49657), 0]
def w1cc_3 : List ℤ := [117421704711366, 310636, 0, 0]
def w1ccT : RowTree := .node (.node (.leaf w1cc_0) (.leaf w1cc_2)) (.node (.leaf w1cc_1) (.leaf w1cc_3))
def w1far_0 : List ℤ := [0]
def w1far_1 : List ℤ := [0]
def w1far_2 : List ℤ := [0]
def w1far_3 : List ℤ := [0]
def w1farT : RowTree := .node (.node (.leaf w1far_0) (.leaf w1far_2)) (.node (.leaf w1far_1) (.leaf w1far_3))
def w1Sigma : ℤ := 8998381853458773181
def w1Mu : ℤ := 8212520502545942836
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

def w2mb_0 : List ℤ := [1758157426059412596, 5862471601825, 0, 0, 0, 0, 0, 0]
def w2mb_1 : List ℤ := [36326231465585620575, 73206255419, 0, 0, 0, 0, 0, 0]
def w2mb_2 : List ℤ := [26955228432431446280, 198853383580, 0, 0, 0, 0, 0, 0]
def w2mb_3 : List ℤ := [21172742381210655048, 0, 0, 0, 0, 0, 0, 0]
def w2mbT : RowTree := .node (.node (.leaf w2mb_0) (.leaf w2mb_2)) (.node (.leaf w2mb_1) (.leaf w2mb_3))
def w2rb_0 : List ℤ := [785860389245026305, 3023907471361, 3, 2, 0, 0, 0, 0]
def w2rb_1 : List ℤ := [785860391392509953, 4556835692545, 10, 0, 0, 0, 0, 0]
def w2rb_2 : List ℤ := [785860389245026305, 6596127244289, 0, 0, 0, 0, 0, 0]
def w2rb_3 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w2rbT : RowTree := .node (.node (.leaf w2rb_0) (.leaf w2rb_2)) (.node (.leaf w2rb_1) (.leaf w2rb_3))
def w2cc_0 : List ℤ := [6462182857944]
def w2cc_1 : List ℤ := [73525984003746, 974095145]
def w2cc_2 : List ℤ := [53763950088547, 267268, 0]
def w2cc_3 : List ℤ := [36583319584075, 992846, 0, 0]
def w2ccT : RowTree := .node (.node (.leaf w2cc_0) (.leaf w2cc_2)) (.node (.leaf w2cc_1) (.leaf w2cc_3))
def w2far_0 : List ℤ := [0]
def w2far_1 : List ℤ := [0]
def w2far_2 : List ℤ := [0]
def w2far_3 : List ℤ := [0]
def w2farT : RowTree := .node (.node (.leaf w2far_0) (.leaf w2far_2)) (.node (.leaf w2far_1) (.leaf w2far_3))
def w2Sigma : ℤ := 114585400983508398192721
def w2Mu : ℤ := 63083204970245452395132
def w2C (k i : ℕ) : ℤ := w2ccT.get2 i (i - k)
def w2Wt : List ℕ := [256, 64, 64, 64]
def w2wt (i : ℕ) : ℕ := w2Wt.getD i 1
theorem w2_check : gramBandCheck 4 (64 + 2 * 8) 48 8 8 (scaleBand w2wt w2mbT.get2)
    (scaleBand w2wt w2rbT.get2) (scaleFar w2wt 256 (fun i => w2farT.get2 i 0)) w2Sigma w2C w2Mu = true := by decide +kernel
theorem w2_wt : ∀ i < 4, 0 < w2wt i ∧ w2wt i ≤ 256 := by decide +kernel
theorem w2_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 4, ∀ j < 4, near 8 i j → |W i j - (symm (bandUp 8 w2mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w2rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 4, ∑ j ∈ (range 4).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w2farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w2Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 4, x i ^ 2 ≤ qform 4 W x :=
  gramBand_scaled w2wt 256 (fun i hi => (w2_wt i hi).1) (fun i hi => (w2_wt i hi).2) (by decide)
    (by decide) (by decide) w2_check W hWs hnear hfar x

def w3mb_0 : List ℤ := [21655377419816930782, 33391882592344, 0, 0, 0, 0, 0, 0]
def w3mb_1 : List ℤ := [3820419632160572045, 101439532578, 3, 0, 0, 0, 0, 0]
def w3mb_2 : List ℤ := [4614108729249908713, 57559377542049, 83, 0, 0, 0, 0, 0]
def w3mb_3 : List ℤ := [36078707029520880607, (-100381575531), 0, 0, 0, 0, 0, 0]
def w3mb_4 : List ℤ := [25411077033518134813, 0, 0, 0, 0, 0, 0, 0]
def w3mbT : RowTree := .node (.node (.node (.leaf w3mb_0) (.leaf w3mb_4)) (.leaf w3mb_2)) (.node (.leaf w3mb_1) (.leaf w3mb_3))
def w3rb_0 : List ℤ := [785860391392509953, 16603614052353, 1165, 2, 2, 0, 0, 0]
def w3rb_1 : List ℤ := [785860389245026305, 21511573831681, 2, 2, 0, 0, 0, 0]
def w3rb_2 : List ℤ := [785860389245026305, 27335385088001, 3, 0, 0, 0, 0, 0]
def w3rb_3 : List ℤ := [785860389245026305, 34146480226305, 0, 0, 0, 0, 0, 0]
def w3rb_4 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w3rbT : RowTree := .node (.node (.node (.leaf w3rb_0) (.leaf w3rb_4)) (.leaf w3rb_2)) (.node (.leaf w3rb_1) (.leaf w3rb_3))
def w3cc_0 : List ℤ := [277003582099761]
def w3cc_1 : List ℤ := [11416290554464, 517744365]
def w3cc_2 : List ℤ := [59490791832647, 38162963, 0]
def w3cc_3 : List ℤ := [372395650767486, 4155527881, 0, 0]
def w3cc_4 : List ℤ := [304731875874075, (-1157734), 0, 0, 0]
def w3ccT : RowTree := .node (.node (.node (.leaf w3cc_0) (.leaf w3cc_4)) (.leaf w3cc_2)) (.node (.leaf w3cc_1) (.leaf w3cc_3))
def w3far_0 : List ℤ := [0]
def w3far_1 : List ℤ := [0]
def w3far_2 : List ℤ := [0]
def w3far_3 : List ℤ := [0]
def w3far_4 : List ℤ := [0]
def w3farT : RowTree := .node (.node (.node (.leaf w3far_0) (.leaf w3far_4)) (.leaf w3far_2)) (.node (.leaf w3far_1) (.leaf w3far_3))
def w3Sigma : ℤ := 3790097787498818792
def w3Mu : ℤ := 3004175916388297504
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

def w4mb_0 : List ℤ := [3898184432116668262, 239071018220003, 599, 0, 0, 0, 0, 0]
def w4mb_1 : List ℤ := [12337564287156078664, 837742631265394, 141, 0, 0, 0, 0, 0]
def w4mb_2 : List ℤ := [1284896440295977945, 512218820603, 6883, 0, 0, 0, 0, 0]
def w4mb_3 : List ℤ := [36757782520426648471, 23299350870, 9365, 0, 0, 0, 0, 0]
def w4mb_4 : List ℤ := [28490376499971888379, 12969818004551, 8970, 0, 0, 0, 0, 0]
def w4mb_5 : List ℤ := [15883759949201574277, 109987065610925, 31058, 0, 0, 0, 0, 0]
def w4mb_6 : List ℤ := [30439246102708750260, 1745771677266382, 0, 0, 0, 0, 0, 0]
def w4mb_7 : List ℤ := [1729454196352448146, 0, 0, 0, 0, 0, 0, 0]
def w4mbT : RowTree := .node (.node (.node (.leaf w4mb_0) (.leaf w4mb_4)) (.node (.leaf w4mb_2) (.leaf w4mb_6))) (.node (.node (.leaf w4mb_1) (.leaf w4mb_5)) (.node (.leaf w4mb_3) (.leaf w4mb_7)))
def w4rb_0 : List ℤ := [785860389245026305, 61141717090305, 42, 2, 2, 2, 2, 2]
def w4rb_1 : List ℤ := [785860391392509953, 72513646755841, 80, 2, 2, 2, 2, 0]
def w4rb_2 : List ℤ := [785860389245026305, 85152093569025, 148, 2, 2, 2, 0, 0]
def w4rb_3 : List ℤ := [785860391392509953, 99097102254081, 266, 2, 2, 0, 0, 0]
def w4rb_4 : List ℤ := [785860389245026305, 114383744663553, 465, 2, 0, 0, 0, 0]
def w4rb_5 : List ℤ := [785860389245026305, 131042344697857, 788, 0, 0, 0, 0, 0]
def w4rb_6 : List ℤ := [785860389245026305, 149098719346689, 0, 0, 0, 0, 0, 0]
def w4rb_7 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w4rbT : RowTree := .node (.node (.node (.leaf w4rb_0) (.leaf w4rb_4)) (.node (.leaf w4rb_2) (.leaf w4rb_6))) (.node (.node (.leaf w4rb_1) (.leaf w4rb_5)) (.node (.leaf w4rb_3) (.leaf w4rb_7)))
def w4cc_0 : List ℤ := [85480684561563]
def w4cc_1 : List ℤ := [181309008674715, 8472582184]
def w4cc_2 : List ℤ := [4629011279558, 16666698879, 0]
def w4cc_3 : List ℤ := [326881391816952, 399140364, 0, 0]
def w4cc_4 : List ℤ := [286017677660976, 215929, 5, 0, 0]
def w4cc_5 : List ℤ := [208843268529537, 137371885, 0, 0, 0, 0]
def w4cc_6 : List ℤ := [296158435105581, 1595430846, 0, 0, 0, 0, 0]
def w4cc_7 : List ℤ := [27142693509451, 17857480610, 0, 0, 0, 0, 0, 0]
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
def w4Sigma : ℤ := 83880007425123834412994
def w4Mu : ℤ := 32369183033208021274076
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

def w5mb_0 : List ℤ := [16001964240241879440, 6941705335636, 233942, 0, 0, 0, 0, 0]
def w5mb_1 : List ℤ := [35536566671564108156, 212270407132783, 180686, 0, 0, 0, 0, 0]
def w5mb_2 : List ℤ := [17665529694114116168, 1903982104780, 508392, 0, 0, 0, 0, 0]
def w5mb_3 : List ℤ := [34685758118769185525, 18004078542503, 98585, 0, 0, 0, 0, 0]
def w5mb_4 : List ℤ := [4771456775193947520, 2298548846451751, 0, 0, 0, 0, 0, 0]
def w5mb_5 : List ℤ := [36892596172773514470, 0, 0, 0, 0, 0, 0, 0]
def w5mbT : RowTree := .node (.node (.node (.leaf w5mb_0) (.leaf w5mb_4)) (.leaf w5mb_2)) (.node (.node (.leaf w5mb_1) (.leaf w5mb_5)) (.leaf w5mb_3))
def w5rb_0 : List ℤ := [785860391392509953, 211850524884993, 5140, 2, 2, 2, 0, 0]
def w5rb_1 : List ℤ := [785860389245026305, 235675182432257, 7798, 2, 2, 0, 0, 0]
def w5rb_2 : List ℤ := [785860389245026305, 260968275247105, 11623, 2, 0, 0, 0, 0]
def w5rb_3 : List ℤ := [785860391392509953, 287734078898177, 17038, 0, 0, 0, 0, 0]
def w5rb_4 : List ℤ := [785860389245026305, 315974157336577, 0, 0, 0, 0, 0, 0]
def w5rb_5 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w5rbT : RowTree := .node (.node (.node (.leaf w5rb_0) (.leaf w5rb_4)) (.leaf w5rb_2)) (.node (.node (.leaf w5rb_1) (.leaf w5rb_5)) (.leaf w5rb_3))
def w5cc_0 : List ℤ := [78062453563282]
def w5cc_1 : List ℤ := [188869229564701, 134645264]
def w5cc_2 : List ℤ := [92801900109603, 1701748399, 5]
def w5cc_3 : List ℤ := [185426233686254, 31065125, 1, 0]
def w5cc_4 : List ℤ := [13083026091580, 247607164, 14, 0, 0]
def w5cc_5 : List ℤ := [194227908827040, 448031979181, 1, 0, 0, 0]
def w5ccT : RowTree := .node (.node (.node (.leaf w5cc_0) (.leaf w5cc_4)) (.leaf w5cc_2)) (.node (.node (.leaf w5cc_1) (.leaf w5cc_5)) (.leaf w5cc_3))
def w5far_0 : List ℤ := [0]
def w5far_1 : List ℤ := [0]
def w5far_2 : List ℤ := [0]
def w5far_3 : List ℤ := [0]
def w5far_4 : List ℤ := [0]
def w5far_5 : List ℤ := [0]
def w5farT : RowTree := .node (.node (.node (.leaf w5far_0) (.leaf w5far_4)) (.leaf w5far_2)) (.node (.node (.leaf w5far_1) (.leaf w5far_5)) (.leaf w5far_3))
def w5Sigma : ℤ := 310090411864644890308034
def w5Mu : ℤ := 258564773900190674637440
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

def w6mb_0 : List ℤ := [14400557149955655824, 812007541659590, 1350564, 0, 0, 0, 0, 0]
def w6mb_1 : List ℤ := [16027816512418104867, 950258500463949, 3195330, 0, 0, 0, 0, 0]
def w6mb_2 : List ℤ := [26534507103674305196, 2596656625716, 5204701, 0, 0, 0, 0, 0]
def w6mb_3 : List ℤ := [32755381887609897091, 9733148931433769, 392421, 0, 0, 0, 0, 0]
def w6mb_4 : List ℤ := [1743183423952137918, (-90064200917), 500958, 0, 0, 0, 0, 0]
def w6mb_5 : List ℤ := [1838116101993087535, 11339982772170548, 8952494, 0, 0, 0, 0, 0]
def w6mb_6 : List ℤ := [24304789813703534343, 2530098642180081, 6400865, 0, 0, 0, 0, 0]
def w6mb_7 : List ℤ := [12806692276070664033, 2776101914047391, 7202840, 0, 0, 0, 0, 0]
def w6mb_8 : List ℤ := [11152835354998773829, 2575697090450, 6172322, 0, 0, 0, 0, 0]
def w6mb_9 : List ℤ := [7881051061930008830, 5354199810305602, 35340251, 0, 0, 0, 0, 0]
def w6mb_10 : List ℤ := [34288841599460235900, 7551406736925, 5987136, 0, 0, 0, 0, 0]
def w6mb_11 : List ℤ := [4778908240595299521, 21588357854778032, 6678586, 0, 0, 0, 0, 0]
def w6mb_12 : List ℤ := [3993170600864048141, 5228132618347153, 20316163, 0, 0, 0, 0, 0]
def w6mb_13 : List ℤ := [9833939731808452630, 3166965557170, 3220284, 0, 0, 0, 0, 0]
def w6mb_14 : List ℤ := [1338964712699904779, 26807654434435543, 79860191, 0, 0, 0, 0, 0]
def w6mb_15 : List ℤ := [26317342310252353360, 9798205522898387, 29566376, 0, 0, 0, 0, 0]
def w6mb_16 : List ℤ := [7686655112962457457, 201212209345969, 162571233, 0, 0, 0, 0, 0]
def w6mb_17 : List ℤ := [35465802840473372253, 670958185482459, 169551608, 0, 0, 0, 0, 0]
def w6mb_18 : List ℤ := [30433842772792751195, 4327984687221, 72723660, 0, 0, 0, 0, 0]
def w6mb_19 : List ℤ := [11147009605380965764, 7680984284990864, 253425127, 0, 0, 0, 0, 0]
def w6mb_20 : List ℤ := [31992036370662707075, 650372989055616, 0, 0, 0, 0, 0, 0]
def w6mb_21 : List ℤ := [32176322764012719037, 0, 0, 0, 0, 0, 0, 0]
def w6mbT : RowTree := .node (.node (.node (.node (.node (.leaf w6mb_0) (.leaf w6mb_16)) (.leaf w6mb_8)) (.node (.node (.leaf w6mb_4) (.leaf w6mb_20)) (.leaf w6mb_12))) (.node (.node (.node (.leaf w6mb_2) (.leaf w6mb_18)) (.leaf w6mb_10)) (.node (.leaf w6mb_6) (.leaf w6mb_14)))) (.node (.node (.node (.node (.leaf w6mb_1) (.leaf w6mb_17)) (.leaf w6mb_9)) (.node (.node (.leaf w6mb_5) (.leaf w6mb_21)) (.leaf w6mb_13))) (.node (.node (.node (.leaf w6mb_3) (.leaf w6mb_19)) (.leaf w6mb_11)) (.node (.leaf w6mb_7) (.leaf w6mb_15))))
def w6rb_0 : List ℤ := [785860391392509953, 409519802810369, 68022, 2, 2, 2, 2, 2]
def w6rb_1 : List ℤ := [785860391392509953, 443626216751105, 93131, 2, 2, 2, 2, 2]
def w6rb_2 : List ℤ := [785860389245026305, 479181670449153, 126080, 2, 2, 2, 2, 2]
def w6rb_3 : List ℤ := [785860389245026305, 516175841722369, 168886, 2, 2, 2, 2, 2]
def w6rb_4 : List ℤ := [785860389245026305, 554597033705473, 223975, 2, 2, 2, 2, 2]
def w6rb_5 : List ℤ := [785860389245026305, 594432335282177, 294238, 2, 2, 2, 2, 2]
def w6rb_6 : List ℤ := [785860389245026305, 635667730137089, 383106, 2, 2, 2, 2, 2]
def w6rb_7 : List ℤ := [785860391392509953, 678288247750657, 494611, 2, 2, 2, 2, 2]
def w6rb_8 : List ℤ := [785860389245026305, 722278053576705, 633468, 2, 2, 2, 2, 2]
def w6rb_9 : List ℤ := [785860389245026305, 767620571725825, 805156, 2, 2, 2, 2, 2]
def w6rb_10 : List ℤ := [785860391392509953, 814298567802881, 1016003, 2, 2, 2, 2, 2]
def w6rb_11 : List ℤ := [785860389245026305, 862294248521729, 1273278, 2, 2, 2, 2, 2]
def w6rb_12 : List ℤ := [785860389245026305, 911589335105537, 1585291, 2, 2, 2, 2, 2]
def w6rb_13 : List ℤ := [785860389245026305, 962165144027137, 1961491, 2, 2, 2, 2, 2]
def w6rb_14 : List ℤ := [785860389245026305, 1014002654117889, 2412576, 2, 2, 2, 2, 2]
def w6rb_15 : List ℤ := [785860391392509953, 1067082558996481, 2950601, 2, 2, 2, 2, 0]
def w6rb_16 : List ℤ := [785860389245026305, 1121385342566401, 3589098, 2, 2, 2, 0, 0]
def w6rb_17 : List ℤ := [785860389245026305, 1176891318861825, 4343190, 2, 2, 0, 0, 0]
def w6rb_18 : List ℤ := [785860391392509953, 1233580671893505, 5229722, 2, 0, 0, 0, 0]
def w6rb_19 : List ℤ := [785860391392509953, 1291433516466177, 6267380, 0, 0, 0, 0, 0]
def w6rb_20 : List ℤ := [785860389245026305, 1350429927538689, 0, 0, 0, 0, 0, 0]
def w6rb_21 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w6rbT : RowTree := .node (.node (.node (.node (.node (.leaf w6rb_0) (.leaf w6rb_16)) (.leaf w6rb_8)) (.node (.node (.leaf w6rb_4) (.leaf w6rb_20)) (.leaf w6rb_12))) (.node (.node (.node (.leaf w6rb_2) (.leaf w6rb_18)) (.leaf w6rb_10)) (.node (.leaf w6rb_6) (.leaf w6rb_14)))) (.node (.node (.node (.node (.leaf w6rb_1) (.leaf w6rb_17)) (.leaf w6rb_9)) (.node (.node (.leaf w6rb_5) (.leaf w6rb_21)) (.leaf w6rb_13))) (.node (.node (.node (.leaf w6rb_3) (.leaf w6rb_19)) (.leaf w6rb_11)) (.node (.leaf w6rb_7) (.leaf w6rb_15))))
def w6cc_0 : List ℤ := [197227063672004]
def w6cc_1 : List ℤ := [209348495775364, 12472410734]
def w6cc_2 : List ℤ := [275055570586149, 13750825441, 21]
def w6cc_3 : List ℤ := [307409946718482, 28599005, 46, 0]
def w6cc_4 : List ℤ := [23499660269553, 95916274866, 57, 0, 0]
def w6cc_5 : List ℤ := [28975772105648, (-11610407), 4, 0, 0, 0]
def w6cc_6 : List ℤ := [262485278521759, 1185589182187, 65, 0, 0, 0, 0]
def w6cc_7 : List ℤ := [184573337978393, 29200437132, 936, 0, 0, 0, 0, 0]
def w6cc_8 : List ℤ := [170460718921533, 45564151747, 74, 0, 0, 0, 0, 0]
def w6cc_9 : List ℤ := [138365601128215, 45774891, 118, 0, 0, 0, 0, 0]
def w6cc_10 : List ℤ := [314872275640362, 117225823036, 110, 0, 0, 0, 0, 0]
def w6cc_11 : List ℤ := [98726073443169, 72652454, 774, 0, 0, 0, 0, 0]
def w6cc_12 : List ℤ := [85824175841751, 662437019379, 58, 0, 0, 0, 0, 0]
def w6cc_13 : List ℤ := [158301518896710, 184541397148, 205, 0, 0, 0, 0, 0]
def w6cc_14 : List ℤ := [4879328181795, 72163337, 854, 0, 0, 0, 0, 0]
def w6cc_15 : List ℤ := [273131552131087, 19817877648454, 62, 0, 0, 0, 0, 0]
def w6cc_16 : List ℤ := [136213098193541, 108675464576, 59038, 0, 0, 0, 0, 0]
def w6cc_17 : List ℤ := [320480704297992, 4474992471, 328, 0, 0, 0, 0, 0]
def w6cc_18 : List ℤ := [295742648320713, 6342353138, 3616, 0, 0, 0, 0, 0]
def w6cc_19 : List ℤ := [170398954883414, 44333152, 1603, 0, 0, 0, 0, 0]
def w6cc_20 : List ℤ := [303617174474947, 136554746468, 745, 0, 0, 0, 0, 0]
def w6cc_21 : List ℤ := [304541617846172, 6489227681, 4505, 0, 0, 0, 0, 0]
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
def w6Sigma : ℤ := 87387112549335577361766
def w6Mu : ℤ := 35776197803936449357532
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

def w7mb_0 : List ℤ := [1884537151601271355, 39640569280435276, 536966556, 0, 0, 0, 0, 0]
def w7mb_1 : List ℤ := [34252697357937573289, 1060321563599392, 641800650, 0, 0, 0, 0, 0]
def w7mb_2 : List ℤ := [34592343923991118577, 317990439271712, 789168190, 0, 0, 0, 0, 0]
def w7mb_3 : List ℤ := [36465733857882935349, 9176150333394362, 351199077, 0, 0, 0, 0, 0]
def w7mb_4 : List ℤ := [13742797027123608800, 101082692369253, 0, 0, 0, 0, 0, 0]
def w7mb_5 : List ℤ := [36374216020232783083, 0, 0, 0, 0, 0, 0, 0]
def w7mbT : RowTree := .node (.node (.node (.leaf w7mb_0) (.leaf w7mb_4)) (.leaf w7mb_2)) (.node (.node (.leaf w7mb_1) (.leaf w7mb_5)) (.leaf w7mb_3))
def w7rb_0 : List ℤ := [785860389245026305, 1534081426784257, 12375011, 2, 2, 2, 0, 0]
def w7rb_1 : List ℤ := [785860391392509953, 1597453220446209, 14522502, 2, 2, 0, 0, 0]
def w7rb_2 : List ℤ := [785860391392509953, 1661869479690241, 16979503, 2, 0, 0, 0, 0]
def w7rb_3 : List ℤ := [785860389245026305, 1727310684225537, 19781423, 0, 0, 0, 0, 0]
def w7rb_4 : List ℤ := [785860391392509953, 1793757439590401, 0, 0, 0, 0, 0, 0]
def w7rb_5 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w7rbT : RowTree := .node (.node (.node (.leaf w7rb_0) (.leaf w7rb_4)) (.leaf w7rb_2)) (.node (.node (.leaf w7rb_1) (.leaf w7rb_5)) (.leaf w7rb_3))
def w7cc_0 : List ℤ := [6887329070146]
def w7cc_1 : List ℤ := [114956346046596, 8738915183210]
def w7cc_2 : List ℤ := [116082189650844, 4950863382, 118376]
def w7cc_3 : List ℤ := [120335193450791, 1470366367, 2997, 0]
def w7cc_4 : List ℤ := [47789209508173, 40930301955, 3649, 0, 0]
def w7cc_5 : List ℤ := [120134476183282, 1135335042, 1567, 0, 0, 0]
def w7ccT : RowTree := .node (.node (.node (.leaf w7cc_0) (.leaf w7cc_4)) (.leaf w7cc_2)) (.node (.node (.leaf w7cc_1) (.leaf w7cc_5)) (.leaf w7cc_3))
def w7far_0 : List ℤ := [0]
def w7far_1 : List ℤ := [0]
def w7far_2 : List ℤ := [0]
def w7far_3 : List ℤ := [0]
def w7far_4 : List ℤ := [0]
def w7far_5 : List ℤ := [0]
def w7farT : RowTree := .node (.node (.node (.leaf w7far_0) (.leaf w7far_4)) (.leaf w7far_2)) (.node (.node (.leaf w7far_1) (.leaf w7far_5)) (.leaf w7far_3))
def w7Sigma : ℤ := 31431992705093644473485230
def w7Mu : ℤ := 18238344559596681265057160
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

def w8mb_0 : List ℤ := [21049203049102400640, 27508477891173535, 282727958, 0, 0, 0, 0, 0]
def w8mb_1 : List ℤ := [6184802196839531881, 1782739264486816, 1575804469, 0, 0, 0, 0, 0]
def w8mb_2 : List ℤ := [30453237416249335230, 27157542742183, 168692168, 0, 0, 0, 0, 0]
def w8mb_3 : List ℤ := [2931933903519281096, 54310759709208182, 1983948320, 0, 0, 0, 0, 0]
def w8mb_4 : List ℤ := [29405799888088843082, 46559351018055, 2265009221, 0, 0, 0, 0, 0]
def w8mb_5 : List ℤ := [29893557780945016051, 3020062850445322, 3156574722, 0, 0, 0, 0, 0]
def w8mb_6 : List ℤ := [36460314106756494207, 89863532304846884, 96024933, 0, 0, 0, 0, 0]
def w8mb_7 : List ℤ := [958287760531010010, (-5892083559067), 120427588, 0, 0, 0, 0, 0]
def w8mb_8 : List ℤ := [1116713189085061272, 92637141671700982, 4092471610, 0, 0, 0, 0, 0]
def w8mb_9 : List ℤ := [33061474568623504592, 2199196510531714, 5141830601, 0, 0, 0, 0, 0]
def w8mb_10 : List ℤ := [36842416845479139444, 64118351554512864, 550338142, 0, 0, 0, 0, 0]
def w8mb_11 : List ℤ := [3452308794964643331, 83082622432863, 5716962450, 0, 0, 0, 0, 0]
def w8mb_12 : List ℤ := [32785707287241781871, 2736341826327115, 7206320234, 0, 0, 0, 0, 0]
def w8mb_13 : List ℤ := [36880894551459911087, 578622074148434, 3696588592, 0, 0, 0, 0, 0]
def w8mb_14 : List ℤ := [17147721779183076374, 16085294250504627, 6650406078, 0, 0, 0, 0, 0]
def w8mb_15 : List ℤ := [27636264693375107436, 29205513664997702, 3703940879, 0, 0, 0, 0, 0]
def w8mb_16 : List ℤ := [13635477769174393491, 62552594997353251, 1550123892, 0, 0, 0, 0, 0]
def w8mb_17 : List ℤ := [5129463621639788552, 4403042586700, 1028482108, 0, 0, 0, 0, 0]
def w8mb_18 : List ℤ := [3177505108360618532, 88235742572533278, 2803076016, 0, 0, 0, 0, 0]
def w8mb_19 : List ℤ := [7816264911762730047, 135583069576258358, 1481872967, 0, 0, 0, 0, 0]
def w8mb_20 : List ℤ := [3642680353496423207, 24825355734219, 10846784669, 0, 0, 0, 0, 0]
def w8mb_21 : List ℤ := [24776898424493540597, 87462952401951396, 2352582571, 0, 0, 0, 0, 0]
def w8mb_22 : List ℤ := [4790898669507551418, 132675713488440, 16892868701, 0, 0, 0, 0, 0]
def w8mb_23 : List ℤ := [31937597048243043483, 4362261596863000, 10864028758, 0, 0, 0, 0, 0]
def w8mb_24 : List ℤ := [18833377044241971633, 20299089397588600, 4720440330, 0, 0, 0, 0, 0]
def w8mb_25 : List ℤ := [7513565974370216572, 146019538825294733, 3762569448, 0, 0, 0, 0, 0]
def w8mb_26 : List ℤ := [5346369489994414512, 97886928506559375, 3221879898, 0, 0, 0, 0, 0]
def w8mb_27 : List ℤ := [4195108792822424064, (-8014126526244), 4018249565, 0, 0, 0, 0, 0]
def w8mb_28 : List ℤ := [4935159903996269432, 94968107670149253, 32451385665, 0, 0, 0, 0, 0]
def w8mb_29 : List ℤ := [36209781885688838681, 2342817431996915, 32974335885, 0, 0, 0, 0, 0]
def w8mb_30 : List ℤ := [33915845732691142747, 8572228567845186, 35357000861, 0, 0, 0, 0, 0]
def w8mb_31 : List ℤ := [33336162679201442675, 2925424656411895, 41032253355, 0, 0, 0, 0, 0]
def w8mb_32 : List ℤ := [35745884137048151069, 106115238802986612, 0, 0, 0, 0, 0, 0]
def w8mb_33 : List ℤ := [4937903990026387760, 0, 0, 0, 0, 0, 0, 0]
def w8mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8mb_0) (.leaf w8mb_32)) (.leaf w8mb_16)) (.node (.leaf w8mb_8) (.leaf w8mb_24))) (.node (.node (.leaf w8mb_4) (.leaf w8mb_20)) (.node (.leaf w8mb_12) (.leaf w8mb_28)))) (.node (.node (.node (.leaf w8mb_2) (.leaf w8mb_18)) (.node (.leaf w8mb_10) (.leaf w8mb_26))) (.node (.node (.leaf w8mb_6) (.leaf w8mb_22)) (.node (.leaf w8mb_14) (.leaf w8mb_30))))) (.node (.node (.node (.node (.node (.leaf w8mb_1) (.leaf w8mb_33)) (.leaf w8mb_17)) (.node (.leaf w8mb_9) (.leaf w8mb_25))) (.node (.node (.leaf w8mb_5) (.leaf w8mb_21)) (.node (.leaf w8mb_13) (.leaf w8mb_29)))) (.node (.node (.node (.leaf w8mb_3) (.leaf w8mb_19)) (.node (.leaf w8mb_11) (.leaf w8mb_27))) (.node (.node (.leaf w8mb_7) (.leaf w8mb_23)) (.node (.leaf w8mb_15) (.leaf w8mb_31)))))
def w8rb_0 : List ℤ := [785860389245026305, 1998939691679745, 35253121, 2, 2, 2, 2, 2]
def w8rb_1 : List ℤ := [785860389245026305, 2069218258321409, 40419468, 2, 2, 2, 2, 2]
def w8rb_2 : List ℤ := [785860391392509953, 2140408163336193, 46210464, 2, 2, 2, 2, 2]
def w8rb_3 : List ℤ := [785860389245026305, 2212491165696001, 52685316, 2, 2, 2, 2, 2]
def w8rb_4 : List ℤ := [785860389245026305, 2285449280225281, 59907221, 2, 2, 2, 2, 2]
def w8rb_5 : List ℤ := [785860389245026305, 2359264735657985, 67943505, 2, 2, 2, 2, 2]
def w8rb_6 : List ℤ := [785860391392509953, 2433920012386305, 76865775, 2, 2, 2, 2, 2]
def w8rb_7 : List ℤ := [785860389245026305, 2509397817294849, 86750054, 2, 2, 2, 2, 2]
def w8rb_8 : List ℤ := [785860389245026305, 2585681134092289, 97676926, 2, 2, 2, 2, 2]
def w8rb_9 : List ℤ := [785860391392509953, 2662753168785409, 109731673, 2, 2, 2, 2, 2]
def w8rb_10 : List ℤ := [785860391392509953, 2740597400010753, 123004410, 2, 2, 2, 2, 2]
def w8rb_11 : List ℤ := [785860389245026305, 2819197545480193, 137590226, 2, 2, 2, 2, 2]
def w8rb_12 : List ℤ := [785860391392509953, 2898537578758145, 153589306, 2, 2, 2, 2, 2]
def w8rb_13 : List ℤ := [785860391392509953, 2978601746038785, 171107068, 2, 2, 2, 2, 2]
def w8rb_14 : List ℤ := [785860391392509953, 3059374524203009, 190254287, 2, 2, 2, 2, 2]
def w8rb_15 : List ℤ := [785860389245026305, 3140840671150081, 211147218, 3, 2, 2, 2, 2]
def w8rb_16 : List ℤ := [785860391392509953, 3222985175465985, 233907713, 3, 2, 2, 2, 2]
def w8rb_17 : List ℤ := [785860389245026305, 3305793285783553, 258663347, 3, 2, 2, 2, 2]
def w8rb_18 : List ℤ := [785860389245026305, 3389250523365377, 285547523, 4, 2, 2, 2, 2]
def w8rb_19 : List ℤ := [785860389245026305, 3473342627577857, 314699584, 4, 2, 2, 2, 2]
def w8rb_20 : List ℤ := [785860389245026305, 3558055606222849, 346264926, 5, 2, 2, 2, 2]
def w8rb_21 : List ℤ := [785860389245026305, 3643375718760449, 380395091, 6, 2, 2, 2, 2]
def w8rb_22 : List ℤ := [785860389245026305, 3729289442754561, 417247876, 7, 2, 2, 2, 2]
def w8rb_23 : List ℤ := [785860389245026305, 3815783532593153, 456987426, 8, 2, 2, 2, 2]
def w8rb_24 : List ℤ := [785860391392509953, 3902844952379393, 499784320, 10, 2, 2, 2, 2]
def w8rb_25 : List ℤ := [785860389245026305, 3990460909486081, 545815673, 12, 2, 2, 2, 2]
def w8rb_26 : List ℤ := [785860389245026305, 4078618854555649, 595265200, 14, 2, 2, 2, 2]
def w8rb_27 : List ℤ := [785860389245026305, 4167306456334337, 648323317, 16, 2, 2, 2, 0]
def w8rb_28 : List ℤ := [785860389245026305, 4256511626838017, 705187205, 19, 2, 2, 0, 0]
def w8rb_29 : List ℤ := [785860389245026305, 4346222471020545, 766060889, 23, 2, 0, 0, 0]
def w8rb_30 : List ℤ := [785860389245026305, 4436427353882625, 831155301, 27, 0, 0, 0, 0]
def w8rb_31 : List ℤ := [785860389245026305, 4527114850140161, 900688347, 0, 0, 0, 0, 0]
def w8rb_32 : List ℤ := [785860389245026305, 4618273719058433, 0, 0, 0, 0, 0, 0]
def w8rb_33 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w8rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w8rb_0) (.leaf w8rb_32)) (.leaf w8rb_16)) (.node (.leaf w8rb_8) (.leaf w8rb_24))) (.node (.node (.leaf w8rb_4) (.leaf w8rb_20)) (.node (.leaf w8rb_12) (.leaf w8rb_28)))) (.node (.node (.node (.leaf w8rb_2) (.leaf w8rb_18)) (.node (.leaf w8rb_10) (.leaf w8rb_26))) (.node (.node (.leaf w8rb_6) (.leaf w8rb_22)) (.node (.leaf w8rb_14) (.leaf w8rb_30))))) (.node (.node (.node (.node (.node (.leaf w8rb_1) (.leaf w8rb_33)) (.leaf w8rb_17)) (.node (.leaf w8rb_9) (.leaf w8rb_25))) (.node (.node (.leaf w8rb_5) (.leaf w8rb_21)) (.node (.leaf w8rb_13) (.leaf w8rb_29)))) (.node (.node (.node (.leaf w8rb_3) (.leaf w8rb_19)) (.node (.leaf w8rb_11) (.leaf w8rb_27))) (.node (.node (.leaf w8rb_7) (.leaf w8rb_23)) (.node (.leaf w8rb_15) (.leaf w8rb_31)))))
def w8cc_0 : List ℤ := [246303074944315]
def w8cc_1 : List ℤ := [125014327318681, 338340180917]
def w8cc_2 : List ℤ := [298575120454640, 43200113898, 3477]
def w8cc_3 : List ℤ := [75984139795236, 275545738, 38186, 0]
def w8cc_4 : List ℤ := [293203740637270, 2165308481529, 1712, 0, 0]
def w8cc_5 : List ℤ := [295719955344810, 481053894, 79098, 0, 0, 0]
def w8cc_6 : List ℤ := [327630549999906, 30937997473, 23402, 0, 0, 0, 0]
def w8cc_7 : List ℤ := [2686571626554, 989367068423, 38503, 0, 0, 0, 0, 0]
def w8cc_8 : List ℤ := [16457790318110, (-7910953781), 888, 0, 0, 0, 0, 0]
def w8cc_9 : List ℤ := [311054000214833, 17051809494264, 161691, 0, 0, 0, 0, 0]
def w8cc_10 : List ℤ := [329391678822255, 21418263639, 753305, 0, 0, 0, 0, 0]
def w8cc_11 : List ℤ := [85708868376991, 589693818259, 50077, 0, 0, 0, 0, 0]
def w8cc_12 : List ℤ := [310174988843004, 2936576239, 5061, 0, 0, 0, 0, 0]
def w8cc_13 : List ℤ := [329566392323658, 26725166775, 202067, 0, 0, 0, 0, 0]
def w8cc_14 : List ℤ := [220983744257261, 5318742069, 70382, 0, 0, 0, 0, 0]
def w8cc_15 : List ℤ := [283914219150180, 220508600316, 33979, 0, 0, 0, 0, 0]
def w8cc_16 : List ℤ := [195429612367502, 311626624655, 91168, 0, 0, 0, 0, 0]
def w8cc_17 : List ℤ := [111459668600115, 969642875822, 39522, 0, 0, 0, 0, 0]
def w8cc_18 : List ℤ := [80687223299707, 119671637, 24029, 0, 0, 0, 0, 0]
def w8cc_19 : List ℤ := [143358334549768, 3312810737501, 27953, 0, 0, 0, 0, 0]
def w8cc_20 : List ℤ := [88940445808430, 2865097232390, 105241, 0, 0, 0, 0, 0]
def w8cc_21 : List ℤ := [268220302405235, 845575733, 31314, 0, 0, 0, 0, 0]
def w8cc_22 : List ℤ := [106747442176969, 987846205417, 369452, 0, 0, 0, 0, 0]
def w8cc_23 : List ℤ := [305996276852843, 3765223637, 26571, 0, 0, 0, 0, 0]
def w8cc_24 : List ℤ := [232239636526388, 43186938074, 479405, 0, 0, 0, 0, 0]
def w8cc_25 : List ℤ := [140151338196566, 264787246547, 107555, 0, 0, 0, 0, 0]
def w8cc_26 : List ℤ := [114309513370027, 3156244030377, 61575, 0, 0, 0, 0, 0]
def w8cc_27 : List ℤ := [97886312872359, 2594174437785, 81329, 0, 0, 0, 0, 0]
def w8cc_28 : List ℤ := [108765036201889, (-248024759), 85385, 0, 0, 0, 0, 0]
def w8cc_29 : List ℤ := [326443998725490, 2645119676060, 124357, 0, 0, 0, 0, 0]
def w8cc_30 : List ℤ := [315630926241001, 21741347716, 903859, 0, 0, 0, 0, 0]
def w8cc_31 : List ℤ := [312835794846709, 82275597140, 306002, 0, 0, 0, 0, 0]
def w8cc_32 : List ℤ := [324292620423187, 28328874933, 339354, 0, 0, 0, 0, 0]
def w8cc_33 : List ℤ := [108851696911968, 991282730342, 397343, 0, 0, 0, 0, 0]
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
def w8Sigma : ℤ := 62677277791398340141250
def w8Mu : ℤ := 10903051099967096595700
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

def w9mb_0 : List ℤ := [35841535747548070836, 11776524140132509, 47574890437, 0, 0, 0, 0, 0]
def w9mb_1 : List ℤ := [30338490178995922926, 68157358988809510, 17195237186, 0, 0, 0, 0, 0]
def w9mb_2 : List ℤ := [10118251658220926116, 3713588459471480, 64230960586, 0, 0, 0, 0, 0]
def w9mb_3 : List ℤ := [35383779720285916732, 623821728726139, 16259479519, 0, 0, 0, 0, 0]
def w9mb_4 : List ℤ := [8425436191212014557, 96259767246517907, 64772504410, 0, 0, 0, 0, 0]
def w9mb_5 : List ℤ := [30835400423696737123, 229996058199548, 30576618572, 0, 0, 0, 0, 0]
def w9mb_6 : List ℤ := [13715757705950624330, 58912230477226876, 0, 0, 0, 0, 0, 0]
def w9mb_7 : List ℤ := [36457008148462876898, 0, 0, 0, 0, 0, 0, 0]
def w9mbT : RowTree := .node (.node (.node (.leaf w9mb_0) (.leaf w9mb_4)) (.node (.leaf w9mb_2) (.leaf w9mb_6))) (.node (.node (.leaf w9mb_1) (.leaf w9mb_5)) (.node (.leaf w9mb_3) (.leaf w9mb_7)))
def w9rb_0 : List ℤ := [785860389245026305, 4894469467930625, 1227812453, 63, 2, 2, 2, 2]
def w9rb_1 : List ℤ := [785860389245026305, 4987405798998017, 1323055443, 75, 2, 2, 2, 0]
def w9rb_2 : List ℤ := [785860391392509953, 5080760469946369, 1424194111, 88, 2, 2, 0, 0]
def w9rb_3 : List ℤ := [785860389245026305, 5174523523497985, 1531496677, 103, 2, 0, 0, 0]
def w9rb_4 : List ℤ := [785860389245026305, 5268685128204289, 1645238709, 121, 0, 0, 0, 0]
def w9rb_5 : List ℤ := [785860389245026305, 5363235637166081, 1765703153, 0, 0, 0, 0, 0]
def w9rb_6 : List ℤ := [785860391392509953, 5458165646753793, 0, 0, 0, 0, 0, 0]
def w9rb_7 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w9rbT : RowTree := .node (.node (.node (.leaf w9rb_0) (.leaf w9rb_4)) (.node (.leaf w9rb_2) (.leaf w9rb_6))) (.node (.node (.leaf w9rb_1) (.leaf w9rb_5)) (.node (.leaf w9rb_3) (.leaf w9rb_7)))
def w9cc_0 : List ℤ := [343663366585348]
def w9cc_1 : List ℤ := [307323390552671, 147178288291]
def w9cc_2 : List ℤ := [87182093591796, 952526350906, 594572]
def w9cc_3 : List ℤ := [340757104645403, 182947439069, 240310, 0]
def w9cc_4 : List ℤ := [18150119321106, 7862765906, 3164295, 0, 0]
def w9cc_5 : List ℤ := [309935186211326, 22778503266476, 204938, 0, 0, 0]
def w9cc_6 : List ℤ := [151820816906234, 3186073911, 15327491, 0, 0, 0, 0]
def w9cc_7 : List ℤ := [347480567396488, 1666610076199, 423719, 0, 0, 0, 0, 0]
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
def w9Sigma : ℤ := 8349113708988385306
def w9Mu : ℤ := 7552431914666570331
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

def w10mb_0 : List ℤ := [21283806178946752747, 30520516842745521, 9986822805, 0, 0, 0, 0, 0]
def w10mb_1 : List ℤ := [3421229470191862197, 177713050370906605, 115444869018, 0, 0, 0, 0, 0]
def w10mb_2 : List ℤ := [36566941615377811564, 76824962663723487, 40095653252, 0, 0, 0, 0, 0]
def w10mb_3 : List ℤ := [11813709845769874623, 2998446594681407, 131855076656, 0, 0, 0, 0, 0]
def w10mb_4 : List ℤ := [36692698823398195962, 15358166627626717, 114767689875, 0, 0, 0, 0, 0]
def w10mb_5 : List ℤ := [29887323491322005568, 743777109952373, 134546376359, 0, 0, 0, 0, 0]
def w10mb_6 : List ℤ := [33091398609569325532, 9142179141129488, 14141570022, 0, 0, 0, 0, 0]
def w10mb_7 : List ℤ := [3297106180896007945, 220976394650885732, 126344691579, 0, 0, 0, 0, 0]
def w10mb_8 : List ℤ := [27302048666194387153, 5581008868935095, 0, 0, 0, 0, 0, 0]
def w10mb_9 : List ℤ := [35835622339714712833, 0, 0, 0, 0, 0, 0, 0]
def w10mbT : RowTree := .node (.node (.node (.node (.leaf w10mb_0) (.leaf w10mb_8)) (.leaf w10mb_4)) (.node (.leaf w10mb_2) (.leaf w10mb_6))) (.node (.node (.node (.leaf w10mb_1) (.leaf w10mb_9)) (.leaf w10mb_5)) (.node (.leaf w10mb_3) (.leaf w10mb_7)))
def w10rb_0 : List ℤ := [785860391392509953, 5745140815626241, 2320703853, 259, 2, 2, 2, 2]
def w10rb_1 : List ℤ := [785860389245026305, 5841497911984129, 2479284673, 300, 2, 2, 2, 2]
def w10rb_2 : List ℤ := [785860389245026305, 5938189923516417, 2646441885, 347, 2, 2, 2, 2]
def w10rb_3 : List ℤ := [785860389245026305, 6035208444837889, 2822510661, 401, 2, 2, 2, 0]
def w10rb_4 : List ℤ := [785860389245026305, 6132545263501313, 3007833689, 462, 2, 2, 0, 0]
def w10rb_5 : List ℤ := [785860391392509953, 6230192301277185, 3202761113, 532, 2, 0, 0, 0]
def w10rb_6 : List ℤ := [785860391392509953, 6328141580599297, 3407650609, 611, 0, 0, 0, 0]
def w10rb_7 : List ℤ := [785860389245026305, 6426385400725505, 3622867329, 0, 0, 0, 0, 0]
def w10rb_8 : List ℤ := [785860389245026305, 6524916077690881, 0, 0, 0, 0, 0, 0]
def w10rb_9 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w10rbT : RowTree := .node (.node (.node (.node (.leaf w10rb_0) (.leaf w10rb_8)) (.leaf w10rb_4)) (.node (.leaf w10rb_2) (.leaf w10rb_6))) (.node (.node (.node (.leaf w10rb_1) (.leaf w10rb_9)) (.leaf w10rb_5)) (.node (.leaf w10rb_3) (.leaf w10rb_7)))
def w10cc_0 : List ℤ := [278205613529297]
def w10cc_1 : List ℤ := [25570873455769, 471178924227]
def w10cc_2 : List ℤ := [376990760581927, 29849263485781, 154178]
def w10cc_3 : List ℤ := [191564853599071, 875247241751, 19390497, 0]
def w10cc_4 : List ℤ := [378881860133056, 67226474070, 456800, 0, 0]
def w10cc_5 : List ℤ := [338114974821531, 174098657482, 2956248, 0, 0, 0]
def w10cc_6 : List ℤ := [357885909452973, 9447964078, 1300995, 0, 0, 0, 0]
def w10cc_7 : List ℤ := [10768380232176, 109714742526, 1709100, 0, 0, 0, 0, 0]
def w10cc_8 : List ℤ := [308945854254049, 88136411208724, 169712, 0, 0, 0, 0, 0]
def w10cc_9 : List ℤ := [374024842468984, 77572845924, 50392567, 0, 0, 0, 0, 0]
def w10ccT : RowTree := .node (.node (.node (.node (.leaf w10cc_0) (.leaf w10cc_8)) (.leaf w10cc_4)) (.node (.leaf w10cc_2) (.leaf w10cc_6))) (.node (.node (.node (.leaf w10cc_1) (.leaf w10cc_9)) (.leaf w10cc_5)) (.node (.leaf w10cc_3) (.leaf w10cc_7)))
def w10far_0 : List ℤ := [4]
def w10far_1 : List ℤ := [2]
def w10far_2 : List ℤ := [0]
def w10far_3 : List ℤ := [0]
def w10far_4 : List ℤ := [0]
def w10far_5 : List ℤ := [0]
def w10far_6 : List ℤ := [0]
def w10far_7 : List ℤ := [0]
def w10far_8 : List ℤ := [2]
def w10far_9 : List ℤ := [4]
def w10farT : RowTree := .node (.node (.node (.node (.leaf w10far_0) (.leaf w10far_8)) (.leaf w10far_4)) (.node (.leaf w10far_2) (.leaf w10far_6))) (.node (.node (.node (.leaf w10far_1) (.leaf w10far_9)) (.leaf w10far_5)) (.node (.leaf w10far_3) (.leaf w10far_7)))
def w10Sigma : ℤ := 3270301570554256169
def w10Mu : ℤ := 2471489876422993633
def w10C (k i : ℕ) : ℤ := w10ccT.get2 i (i - k)
theorem w10_check : gramBandCheck 10 64 48 8 8 w10mbT.get2 w10rbT.get2 (fun i => w10farT.get2 i 0) w10Sigma w10C w10Mu = true := by
  decide +kernel
theorem w10_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 10, ∀ j < 10, near 8 i j → |W i j - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 10, ∑ j ∈ (range 10).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w10farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w10Mu : ℝ) / 2 ^ 64 * ∑ i ∈ range 10, x i ^ 2 ≤ qform 10 W x :=
  (gramBand_blocks (by decide) (by decide) w10_check W hWs hnear hfar).2 x

def w11mb_0 : List ℤ := [36073464802871653259, 9039821553479492, 215713370947, 0, 0, 0, 0, 0]
def w11mb_1 : List ℤ := [34774084865624014884, 1928772879005576, 227271359784, 0, 0, 0, 0, 0]
def w11mb_2 : List ℤ := [34720056665402615602, 60620484495764351, 134155073854, 0, 0, 0, 0, 0]
def w11mb_3 : List ℤ := [19241335277766945983, 43965375593475445, 158142413919, 0, 0, 0, 0, 0]
def w11mb_4 : List ℤ := [21465083437948149189, 91175604561083, 121718976620, 0, 0, 0, 0, 0]
def w11mb_5 : List ℤ := [15802645158683813685, 75201259641869902, 85277980625, 0, 0, 0, 0, 0]
def w11mb_6 : List ℤ := [10498195829666761654, 121300989360234464, 0, 0, 0, 0, 0, 0]
def w11mb_7 : List ℤ := [28492839304386327944, 0, 0, 0, 0, 0, 0, 0]
def w11mbT : RowTree := .node (.node (.node (.leaf w11mb_0) (.leaf w11mb_4)) (.node (.leaf w11mb_2) (.leaf w11mb_6))) (.node (.node (.leaf w11mb_1) (.leaf w11mb_5)) (.node (.leaf w11mb_3) (.leaf w11mb_7)))
def w11rb_0 : List ℤ := [785860389245026305, 6921760335200257, 4867161969, 1356, 2, 2, 2, 2]
def w11rb_1 : List ℤ := [785860389245026305, 7021616160571393, 5152427737, 1540, 2, 2, 2, 0]
def w11rb_2 : List ℤ := [785860389245026305, 7121716161544193, 5450785193, 1747, 2, 2, 0, 0]
def w11rb_3 : List ℤ := [785860391392509953, 7222053660786689, 5762658801, 1979, 2, 0, 0, 0]
def w11rb_4 : List ℤ := [785860389245026305, 7322622148739073, 6088480273, 2239, 0, 0, 0, 0]
def w11rb_5 : List ℤ := [785860391392509953, 7423415216504833, 6428688625, 0, 0, 0, 0, 0]
def w11rb_6 : List ℤ := [785860389245026305, 7524426639736833, 0, 0, 0, 0, 0, 0]
def w11rb_7 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w11rbT : RowTree := .node (.node (.node (.leaf w11rb_0) (.leaf w11rb_4)) (.node (.leaf w11rb_2) (.leaf w11rb_6))) (.node (.node (.leaf w11rb_1) (.leaf w11rb_5)) (.node (.leaf w11rb_3) (.leaf w11rb_7)))
def w11cc_0 : List ℤ := [332120342111137]
def w11cc_1 : List ℤ := [323562908920722, 116902619355]
def w11cc_2 : List ℤ := [323202816913840, 25602489909, 2789597]
def w11cc_3 : List ℤ := [194879320459864, 805571562729, 3016795, 0]
def w11cc_4 : List ℤ := [218008537340920, 968957857861, 1782756, 0, 0]
def w11cc_5 : List ℤ := [152341094755328, 1796227191, 3485318, 0, 0, 0]
def w11cc_6 : List ℤ := [20494169696331, 2120156424596, 2397975, 0, 0, 0, 0]
def w11cc_7 : List ℤ := [277662679649775, 25421072670757, 2404250, 0, 0, 0, 0, 0]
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
def w11Sigma : ℤ := 10399357811691132250
def w11Mu : ℤ := 9598549574501277657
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

def w12mb_0 : List ℤ := [29060786853302577723, 24068703729321161, 150792361596, 15, 0, 0, 0, 0]
def w12mb_1 : List ℤ := [14255296948554467670, 126179997455568428, 308778843072, 0, 0, 0, 0, 0]
def w12mb_2 : List ℤ := [27494284690402247841, 318867205369399, 191310660635, 31, 0, 0, 0, 0]
def w12mb_3 : List ℤ := [16337192207870923381, 213259290443397937, 141488846035, 37, 0, 0, 0, 0]
def w12mb_4 : List ℤ := [11364028752437078785, 234437789184747561, 65098612380, 0, 0, 0, 0, 0]
def w12mb_5 : List ℤ := [4968130669441915140, 11433894213401, 10989342668, 76, 0, 0, 0, 0]
def w12mb_6 : List ℤ := [814304065609149808, 389695206326099260, 418636927603, 10, 0, 0, 0, 0]
def w12mb_7 : List ℤ := [29312759255207480377, 50753668352033492, 462271485473, 8, 0, 0, 0, 0]
def w12mb_8 : List ℤ := [30705566286840165156, 36529736332008172, 426073741570, 22, 0, 0, 0, 0]
def w12mb_9 : List ℤ := [26977457387554988243, 86200518163780538, 290815849414, 0, 0, 0, 0, 0]
def w12mb_10 : List ℤ := [17544378212101065027, 102879292896878, 297766749966, 35, 0, 0, 0, 0]
def w12mb_11 : List ℤ := [17315199191218123657, 113765651840165288, 568097376634, 0, 0, 0, 0, 0]
def w12mb_12 : List ℤ := [31339848260223008873, 783643656830624, 80981928126, 112, 0, 0, 0, 0]
def w12mb_13 : List ℤ := [4312517255493156409, 297646832924374610, 714776461462, 39, 0, 0, 0, 0]
def w12mb_14 : List ℤ := [36081565311969951186, 98581772835533528, 360035901438, 119, 0, 0, 0, 0]
def w12mb_15 : List ℤ := [17320008857606381586, 268016881730225170, 116491378400, (-1), 0, 0, 0, 0]
def w12mb_16 : List ℤ := [5348535174209913846, (-5716271375954), 185302304144, 114, 0, 0, 0, 0]
def w12mb_17 : List ℤ := [8256618719595764615, 212182242536973837, 193210973376, 149, 0, 0, 0, 0]
def w12mb_18 : List ℤ := [8245209405868061086, 256189794347765128, 683600107106, 42, 0, 0, 0, 0]
def w12mb_19 : List ℤ := [27703315670396169488, 68161117120474078, 579171163497, 0, 0, 0, 0, 0]
def w12mb_20 : List ℤ := [22481002966285545713, 285895902990386, 483620710982, 408, 0, 0, 0, 0]
def w12mb_21 : List ℤ := [18143738907247662738, 546772236948135285, 36263305351, 0, 0, 0, 0, 0]
def w12mb_22 : List ℤ := [1287855951721969265, 37081011273576, 439491261463, 117, 0, 0, 0, 0]
def w12mb_23 : List ℤ := [15186355075497429779, 132359932141997343, 650781581028, 77, 0, 0, 0, 0]
def w12mb_24 : List ℤ := [21567417403566409851, 80213399721568185, 827520835770, 90, 0, 0, 0, 0]
def w12mb_25 : List ℤ := [26320648279128872269, 87508725823826848, 1001458169588, 546, 0, 0, 0, 0]
def w12mb_26 : List ℤ := [30457517060447025129, 488719074956226476, 31399238499, 0, 0, 0, 0, 0]
def w12mb_27 : List ℤ := [911366125493309646, 107373776920414, 674932128500, 138, 0, 0, 0, 0]
def w12mb_28 : List ℤ := [19082567986875333699, 104664151425463351, 384060844680, 377, 0, 0, 0, 0]
def w12mb_29 : List ℤ := [10459500744822145537, 265324634905137108, 1024208290972, 1, 0, 0, 0, 0]
def w12mb_30 : List ℤ := [26627912265641386243, 752152921369875, 907758381628, 220, 0, 0, 0, 0]
def w12mb_31 : List ℤ := [22849381499387519708, 133328777058755999, 1130292562651, 186, 0, 0, 0, 0]
def w12mb_32 : List ℤ := [27238600436473153836, 106232433878322446, 850411794447, 142, 0, 0, 0, 0]
def w12mb_33 : List ℤ := [19718363994345289614, 75334008129660589, 1070254359689, 0, 0, 0, 0, 0]
def w12mb_34 : List ℤ := [23925222291699994556, 327266385382381, 45191730602, 1182, 0, 0, 0, 0]
def w12mb_35 : List ℤ := [984924255562041868, 531687503804841735, 961901545798, 898, 0, 0, 0, 0]
def w12mb_36 : List ℤ := [20107299397314920285, 376733008549819414, 437978914471, 157, 0, 0, 0, 0]
def w12mb_37 : List ℤ := [8754339657159234243, 62261432492841277, 1376998641320, 181, 0, 0, 0, 0]
def w12mb_38 : List ℤ := [26626838014069736601, 66666648566561010, 1402454201761, 2, 0, 0, 0, 0]
def w12mb_39 : List ℤ := [26169492610412804093, 822315289707310, 1224636873653, 317, 0, 0, 0, 0]
def w12mb_40 : List ℤ := [22183006892059521210, 99056562942330951, 1888607995622, 123, 0, 0, 0, 0]
def w12mb_41 : List ℤ := [32979564426782357775, 35943391973103292, 2139789005521, 61, 0, 0, 0, 0]
def w12mb_42 : List ℤ := [36062883361708518928, 16627284079444851, 1241611200069, 872, 0, 0, 0, 0]
def w12mb_43 : List ℤ := [20270526833582728449, 223260963133507947, 1413690137340, 2437, 0, 0, 0, 0]
def w12mb_44 : List ℤ := [22170448831825605785, 583207015467020237, 57196438578, (-1), 0, 0, 0, 0]
def w12mb_45 : List ℤ := [862617621685475997, (-15925752810596), 56853137490, 2887, 0, 0, 0, 0]
def w12mb_46 : List ℤ := [842561249780051502, 603499444153079479, 2624055845554, 51, 0, 0, 0, 0]
def w12mb_47 : List ℤ := [37311530209580250020, 9995956128226150, 764844468891, 4272, 0, 0, 0, 0]
def w12mb_48 : List ℤ := [10571494979208457206, 782481036252208374, 205710038372, 82, 0, 0, 0, 0]
def w12mb_49 : List ℤ := [2721192931910131702, 14433000714563849, 2841285935166, 270, 0, 0, 0, 0]
def w12mb_50 : List ℤ := [36608933400892577706, 43921306600576498, 2633995860076, 129, 0, 0, 0, 0]
def w12mb_51 : List ℤ := [32828433995118576780, 19767465036661983, 3003476767330, 45, 0, 0, 0, 0]
def w12mb_52 : List ℤ := [36285982365698890358, 6338591691954441, 1142699317981, 1728, 0, 0, 0, 0]
def w12mb_53 : List ℤ := [13433731681441687412, 227868076649534091, 1277589624863, 2555, 0, 0, 0, 0]
def w12mb_54 : List ℤ := [14551358675456474335, 318242117527190017, 2133872465941, 2399, 0, 0, 0, 0]
def w12mb_55 : List ℤ := [23407539849668671167, 283319772812205536, 1022653833065, 0, 0, 0, 0, 0]
def w12mb_56 : List ℤ := [10857898184532208715, 165861092196911072, 0, 0, 0, 0, 0, 0]
def w12mb_57 : List ℤ := [18133182426745939558, 0, 0, 0, 0, 0, 0, 0]
def w12mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12mb_0) (.leaf w12mb_32)) (.node (.leaf w12mb_16) (.leaf w12mb_48))) (.node (.node (.leaf w12mb_8) (.leaf w12mb_40)) (.node (.leaf w12mb_24) (.leaf w12mb_56)))) (.node (.node (.node (.leaf w12mb_4) (.leaf w12mb_36)) (.node (.leaf w12mb_20) (.leaf w12mb_52))) (.node (.node (.leaf w12mb_12) (.leaf w12mb_44)) (.leaf w12mb_28)))) (.node (.node (.node (.node (.leaf w12mb_2) (.leaf w12mb_34)) (.node (.leaf w12mb_18) (.leaf w12mb_50))) (.node (.node (.leaf w12mb_10) (.leaf w12mb_42)) (.leaf w12mb_26))) (.node (.node (.node (.leaf w12mb_6) (.leaf w12mb_38)) (.node (.leaf w12mb_22) (.leaf w12mb_54))) (.node (.node (.leaf w12mb_14) (.leaf w12mb_46)) (.leaf w12mb_30))))) (.node (.node (.node (.node (.node (.leaf w12mb_1) (.leaf w12mb_33)) (.node (.leaf w12mb_17) (.leaf w12mb_49))) (.node (.node (.leaf w12mb_9) (.leaf w12mb_41)) (.node (.leaf w12mb_25) (.leaf w12mb_57)))) (.node (.node (.node (.leaf w12mb_5) (.leaf w12mb_37)) (.node (.leaf w12mb_21) (.leaf w12mb_53))) (.node (.node (.leaf w12mb_13) (.leaf w12mb_45)) (.leaf w12mb_29)))) (.node (.node (.node (.node (.leaf w12mb_3) (.leaf w12mb_35)) (.node (.leaf w12mb_19) (.leaf w12mb_51))) (.node (.node (.leaf w12mb_11) (.leaf w12mb_43)) (.leaf w12mb_27))) (.node (.node (.node (.leaf w12mb_7) (.leaf w12mb_39)) (.node (.leaf w12mb_23) (.leaf w12mb_55))) (.node (.node (.leaf w12mb_15) (.leaf w12mb_47)) (.leaf w12mb_31)))))
def w12rb_0 : List ℤ := [785860389245026305, 7930534302842881, 8361403057, 2, 2, 2, 2, 2]
def w12rb_1 : List ℤ := [785860391392509953, 8032547443310593, 8797554097, 3, 2, 2, 2, 2]
def w12rb_2 : List ℤ := [785860391392509953, 8134743757422593, 9251365265, 3, 2, 2, 2, 2]
def w12rb_3 : List ℤ := [785860391392509953, 8237117792583681, 9723332209, 3, 2, 2, 2, 2]
def w12rb_4 : List ℤ := [785860391392509953, 8339664146530305, 10213957489, 3, 2, 2, 2, 2]
def w12rb_5 : List ℤ := [785860389245026305, 8442377551216641, 10723750481, 3, 2, 2, 2, 2]
def w12rb_6 : List ℤ := [785860389245026305, 8545252906369025, 11253227313, 3, 2, 2, 2, 2]
def w12rb_7 : List ℤ := [785860389245026305, 8648285094936577, 11802910785, 4, 2, 2, 2, 2]
def w12rb_8 : List ℤ := [785860389245026305, 8751469184417793, 12373330401, 4, 2, 2, 2, 2]
def w12rb_9 : List ℤ := [785860391392509953, 8854800292642817, 12965022209, 4, 2, 2, 2, 2]
def w12rb_10 : List ℤ := [785860391392509953, 8958273654882305, 13578528833, 4, 2, 2, 2, 2]
def w12rb_11 : List ℤ := [785860391392509953, 9061884623847425, 14214399233, 5, 2, 2, 2, 2]
def w12rb_12 : List ℤ := [785860391392509953, 9165628501917697, 14873189057, 5, 2, 2, 2, 2]
def w12rb_13 : List ℤ := [785860389245026305, 9269500876685313, 15555460001, 5, 2, 2, 2, 2]
def w12rb_14 : List ℤ := [785860389245026305, 9373497285410817, 16261780193, 6, 2, 2, 2, 2]
def w12rb_15 : List ℤ := [785860391392509953, 9477613416349697, 16992723905, 6, 2, 2, 2, 2]
def w12rb_16 : List ℤ := [785860389245026305, 9581844991311873, 17748871681, 7, 2, 2, 2, 2]
def w12rb_17 : List ℤ := [785860389245026305, 9686187883102209, 18530809889, 7, 2, 2, 2, 2]
def w12rb_18 : List ℤ := [785860389245026305, 9790637964525569, 19339131169, 8, 2, 2, 2, 2]
def w12rb_19 : List ℤ := [785860389245026305, 9895191209050113, 20174433889, 8, 2, 2, 2, 2]
def w12rb_20 : List ℤ := [785860391392509953, 9999843741138945, 21037322465, 9, 2, 2, 2, 2]
def w12rb_21 : List ℤ := [785860391392509953, 10104591634923521, 21928406913, 10, 2, 2, 2, 2]
def w12rb_22 : List ℤ := [785860389245026305, 10209431149084673, 22848303201, 11, 2, 2, 2, 2]
def w12rb_23 : List ℤ := [785860391392509953, 10314358559080449, 23797632833, 11, 2, 2, 2, 2]
def w12rb_24 : List ℤ := [785860389245026305, 10419370190700545, 24777022721, 12, 2, 2, 2, 2]
def w12rb_25 : List ℤ := [785860389245026305, 10524462503952385, 25787105537, 13, 2, 2, 2, 2]
def w12rb_26 : List ℤ := [785860391392509953, 10629631975620609, 26828519361, 15, 2, 2, 2, 2]
def w12rb_27 : List ℤ := [785860389245026305, 10734875183153153, 27901907521, 16, 2, 2, 2, 2]
def w12rb_28 : List ℤ := [785860391392509953, 10840188720775169, 29007918529, 17, 2, 2, 2, 2]
def w12rb_29 : List ℤ := [785860391392509953, 10945569300152321, 30147206401, 18, 2, 2, 2, 2]
def w12rb_30 : List ℤ := [785860389245026305, 11051013632950273, 31320430017, 20, 2, 2, 2, 2]
def w12rb_31 : List ℤ := [785860389245026305, 11156518598606849, 32528253377, 22, 2, 2, 2, 2]
def w12rb_32 : List ℤ := [785860389245026305, 11262081009451009, 33771345665, 23, 2, 2, 2, 2]
def w12rb_33 : List ℤ := [785860391392509953, 11367697828806657, 35050380609, 25, 2, 2, 2, 2]
def w12rb_34 : List ℤ := [785860391392509953, 11473366053552129, 36366036929, 27, 2, 2, 2, 2]
def w12rb_35 : List ℤ := [785860389245026305, 11579082714120193, 37718998145, 29, 2, 2, 2, 2]
def w12rb_36 : List ℤ := [785860391392509953, 11684844924829697, 39109952321, 32, 2, 2, 2, 2]
def w12rb_37 : List ℤ := [785860389245026305, 11790649816776705, 40539592257, 34, 2, 2, 2, 2]
def w12rb_38 : List ℤ := [785860389245026305, 11896494638497793, 42008615233, 37, 2, 2, 2, 2]
def w12rb_39 : List ℤ := [785860389245026305, 12002376638529537, 43517722881, 40, 2, 2, 2, 2]
def w12rb_40 : List ℤ := [785860391392509953, 12108293149294593, 45067621249, 43, 2, 2, 2, 2]
def w12rb_41 : List ℤ := [785860389245026305, 12214241503215617, 46659020545, 46, 2, 2, 2, 2]
def w12rb_42 : List ℤ := [785860389245026305, 12320219150155777, 48292635521, 50, 2, 2, 2, 2]
def w12rb_43 : List ℤ := [785860391392509953, 12426223539978241, 49969184513, 54, 2, 2, 2, 2]
def w12rb_44 : List ℤ := [785860389245026305, 12532252156100609, 51689390593, 58, 2, 2, 2, 2]
def w12rb_45 : List ℤ := [785860389245026305, 12638302616158209, 53453980161, 62, 2, 2, 2, 2]
def w12rb_46 : List ℤ := [785860389245026305, 12744372470677505, 55263683841, 67, 2, 2, 2, 2]
def w12rb_47 : List ℤ := [785860389245026305, 12850459437957121, 57119236225, 72, 2, 2, 2, 2]
def w12rb_48 : List ℤ := [785860391392509953, 12956561135632385, 59021374977, 78, 2, 2, 2, 2]
def w12rb_49 : List ℤ := [785860389245026305, 13062675349110785, 60970842369, 83, 2, 2, 2, 2]
def w12rb_50 : List ℤ := [785860389245026305, 13168799863799809, 62968383745, 89, 2, 2, 2, 2]
def w12rb_51 : List ℤ := [785860391392509953, 13274932465106945, 65014747521, 96, 2, 2, 2, 0]
def w12rb_52 : List ℤ := [785860389245026305, 13381071039102977, 67110686721, 103, 2, 2, 0, 0]
def w12rb_53 : List ℤ := [785860391392509953, 13487213538967553, 69256956929, 110, 2, 0, 0, 0]
def w12rb_54 : List ℤ := [785860391392509953, 13593357817217025, 71454316673, 118, 0, 0, 0, 0]
def w12rb_55 : List ℤ := [785860389245026305, 13699501894139905, 73703528321, 0, 0, 0, 0, 0]
def w12rb_56 : List ℤ := [785860391392509953, 13805643823579137, 0, 0, 0, 0, 0, 0]
def w12rb_57 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w12rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12rb_0) (.leaf w12rb_32)) (.node (.leaf w12rb_16) (.leaf w12rb_48))) (.node (.node (.leaf w12rb_8) (.leaf w12rb_40)) (.node (.leaf w12rb_24) (.leaf w12rb_56)))) (.node (.node (.node (.leaf w12rb_4) (.leaf w12rb_36)) (.node (.leaf w12rb_20) (.leaf w12rb_52))) (.node (.node (.leaf w12rb_12) (.leaf w12rb_44)) (.leaf w12rb_28)))) (.node (.node (.node (.node (.leaf w12rb_2) (.leaf w12rb_34)) (.node (.leaf w12rb_18) (.leaf w12rb_50))) (.node (.node (.leaf w12rb_10) (.leaf w12rb_42)) (.leaf w12rb_26))) (.node (.node (.node (.leaf w12rb_6) (.leaf w12rb_38)) (.node (.leaf w12rb_22) (.leaf w12rb_54))) (.node (.node (.leaf w12rb_14) (.leaf w12rb_46)) (.leaf w12rb_30))))) (.node (.node (.node (.node (.node (.leaf w12rb_1) (.leaf w12rb_33)) (.node (.leaf w12rb_17) (.leaf w12rb_49))) (.node (.node (.leaf w12rb_9) (.leaf w12rb_41)) (.node (.leaf w12rb_25) (.leaf w12rb_57)))) (.node (.node (.node (.leaf w12rb_5) (.leaf w12rb_37)) (.node (.leaf w12rb_21) (.leaf w12rb_53))) (.node (.node (.leaf w12rb_13) (.leaf w12rb_45)) (.leaf w12rb_29)))) (.node (.node (.node (.node (.leaf w12rb_3) (.leaf w12rb_35)) (.node (.leaf w12rb_19) (.leaf w12rb_51))) (.node (.node (.leaf w12rb_11) (.leaf w12rb_43)) (.leaf w12rb_27))) (.node (.node (.node (.leaf w12rb_7) (.leaf w12rb_39)) (.node (.leaf w12rb_23) (.leaf w12rb_55))) (.node (.node (.leaf w12rb_15) (.leaf w12rb_47)) (.leaf w12rb_31)))))
def w12cc_0 : List ℤ := [246261238786169]
def w12cc_1 : List ℤ := [169822119250443, 209842630436]
def w12cc_2 : List ℤ := [239292810510941, 1595266840587, 1314681]
def w12cc_3 : List ℤ := [182506436828351, 2860970204, 3903825, 0]
def w12cc_4 : List ℤ := [150413960987585, 2508804696631, 1716511, 0, 0]
def w12cc_5 : List ℤ := [94230311266303, 3346389939219, 1664490, 0, 0, 0]
def w12cc_6 : List ℤ := [5023187557273, 368423225, 1314262, 0, 0, 0, 0]
def w12cc_7 : List ℤ := [75224328075173, 235583104210943, 250391, 0, 0, 0, 0, 0]
def w12cc_8 : List ℤ := [253285517356483, 1447799815521, 253079292, 0, 0, 0, 0, 0]
def w12cc_9 : List ℤ := [236961531753129, 309651475795, 13193981, 0, 0, 0, 0, 0]
def w12cc_10 : List ℤ := [189464385968797, 781032499487, 3611699, 0, 0, 0, 0, 0]
def w12cc_11 : List ℤ := [188161807707123, 1165825144, 2634980, 0, 0, 0, 0, 0]
def w12cc_12 : List ℤ := [255957039873077, 1298125744980, 3374316, 0, 0, 0, 0, 0]
def w12cc_13 : List ℤ := [86526834292942, 6573345382, 6482289, 0, 0, 0, 0, 0]
def w12cc_14 : List ℤ := [275028791886287, 7385629738124, 679295, 0, 0, 0, 0, 0]
def w12cc_15 : List ℤ := [188182932302346, 769582661242, 17736034, 0, 0, 0, 0, 0]
def w12cc_16 : List ℤ := [98491412483754, 3057869852594, 2810637, 0, 0, 0, 0, 0]
def w12cc_17 : List ℤ := [126305933569390, (-124650878), 1329079, 0, 0, 0, 0, 0]
def w12cc_18 : List ℤ := [126155600204160, 3606802502008, 4039425, 0, 0, 0, 0, 0]
def w12cc_19 : List ℤ := [240178733890380, 4360058957587, 3284317, 0, 0, 0, 0, 0]
def w12cc_20 : List ℤ := [215619058755645, 609311083879, 11634097, 0, 0, 0, 0, 0]
def w12cc_21 : List ℤ := [192819309830858, 2846791329, 5177373, 0, 0, 0, 0, 0]
def w12cc_22 : List ℤ := [30850754195770, 6088257478908, 4815649, 0, 0, 0, 0, 0]
def w12cc_23 : List ℤ := [175581346273821, 2580533218, 403788, 0, 0, 0, 0, 0]
def w12cc_24 : List ℤ := [211011939308178, 1618509457261, 30585919, 0, 0, 0, 0, 0]
def w12cc_25 : List ℤ := [233950520206641, 816163075321, 7957817, 0, 0, 0, 0, 0]
def w12cc_26 : List ℤ := [252218904707292, 803090353990, 8419940, 0, 0, 0, 0, 0]
def w12cc_27 : List ℤ := [12686205970711, 4160243320848, 9190643, 0, 0, 0, 0, 0]
def w12cc_28 : List ℤ := [197969234536667, 18171946820, 267287, 0, 0, 0, 0, 0]
def w12cc_29 : List ℤ := [143791993043336, 1135108378226, 114226120, 0, 0, 0, 0, 0]
def w12cc_30 : List ℤ := [235319485387809, 3961685069375, 4165234, 0, 0, 0, 0, 0]
def w12cc_31 : List ℤ := [217434823707697, 6862289620, 15292929, 0, 0, 0, 0, 0]
def w12cc_32 : List ℤ := [238116522962104, 1316533381177, 8282271, 0, 0, 0, 0, 0]
def w12cc_33 : List ℤ := [201379507345735, 957865765754, 11160891, 0, 0, 0, 0, 0]
def w12cc_34 : List ℤ := [222678589555029, 803179954887, 7667907, 0, 0, 0, 0, 0]
def w12cc_35 : List ℤ := [18236076315941, 3155399510, 11410609, 0, 0, 0, 0, 0]
def w12cc_36 : List ℤ := [193571113808741, 62598241407985, 435730, 0, 0, 0, 0, 0]
def w12cc_37 : List ℤ := [130366077404533, 4178557654428, 113249502, 0, 0, 0, 0, 0]
def w12cc_38 : List ℤ := [235337985773842, 1025395777683, 4857913, 0, 0, 0, 0, 0]
def w12cc_39 : List ℤ := [233242925955580, 608210062140, 22678065, 0, 0, 0, 0, 0]
def w12cc_40 : List ℤ := [214110003357812, 7569462654, 12794807, 0, 0, 0, 0, 0]
def w12cc_41 : List ℤ := [262720630849361, 993306727050, 11272907, 0, 0, 0, 0, 0]
def w12cc_42 : List ℤ := [275031884965731, 293739164495, 18938342, 0, 0, 0, 0, 0]
def w12cc_43 : List ℤ := [204292852071926, 129800178402, 17486941, 0, 0, 0, 0, 0]
def w12cc_44 : List ℤ := [214029917035826, 2346371104192, 9692586, 0, 0, 0, 0, 0]
def w12cc_45 : List ℤ := [5584287451531, 5850396824007, 14857240, 0, 0, 0, 0, 0]
def w12cc_46 : List ℤ := [4679145954233, (-6123671963), 573762, 0, 0, 0, 0, 0]
def w12cc_47 : List ℤ := [40484500219159, 276915561969269, 21858671, 0, 0, 0, 0, 0]
def w12cc_48 : List ℤ := [144599356532574, 521882377381, 1204047338, 1, 0, 0, 0, 0]
def w12cc_49 : List ℤ := [62602001506599, 11618352146223, 40562193, 0, 0, 0, 0, 0]
def w12cc_50 : List ℤ := [277148188592927, 494999770379, 3054402, 0, 0, 0, 0, 0]
def w12cc_51 : List ℤ := [262095336883356, 340251513024, 97445952, 0, 0, 0, 0, 0]
def w12cc_52 : List ℤ := [275893171065711, 161930514012, 20405166, 0, 0, 0, 0, 0]
def w12cc_53 : List ℤ := [164475708522231, 49327462987, 24603793, 0, 0, 0, 0, 0]
def w12cc_54 : List ℤ := [171588258533384, 2974533063437, 8892586, 0, 0, 0, 0, 0]
def w12cc_55 : List ℤ := [220112487676762, 3982053932591, 16677336, 0, 0, 0, 0, 0]
def w12cc_56 : List ℤ := [146672689975589, 2763561967132, 26700413, 0, 0, 0, 0, 0]
def w12cc_57 : List ℤ := [192780315593116, 2427908472373, 9975187, 0, 0, 0, 0, 0]
def w12ccT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12cc_0) (.leaf w12cc_32)) (.node (.leaf w12cc_16) (.leaf w12cc_48))) (.node (.node (.leaf w12cc_8) (.leaf w12cc_40)) (.node (.leaf w12cc_24) (.leaf w12cc_56)))) (.node (.node (.node (.leaf w12cc_4) (.leaf w12cc_36)) (.node (.leaf w12cc_20) (.leaf w12cc_52))) (.node (.node (.leaf w12cc_12) (.leaf w12cc_44)) (.leaf w12cc_28)))) (.node (.node (.node (.node (.leaf w12cc_2) (.leaf w12cc_34)) (.node (.leaf w12cc_18) (.leaf w12cc_50))) (.node (.node (.leaf w12cc_10) (.leaf w12cc_42)) (.leaf w12cc_26))) (.node (.node (.node (.leaf w12cc_6) (.leaf w12cc_38)) (.node (.leaf w12cc_22) (.leaf w12cc_54))) (.node (.node (.leaf w12cc_14) (.leaf w12cc_46)) (.leaf w12cc_30))))) (.node (.node (.node (.node (.node (.leaf w12cc_1) (.leaf w12cc_33)) (.node (.leaf w12cc_17) (.leaf w12cc_49))) (.node (.node (.leaf w12cc_9) (.leaf w12cc_41)) (.node (.leaf w12cc_25) (.leaf w12cc_57)))) (.node (.node (.node (.leaf w12cc_5) (.leaf w12cc_37)) (.node (.leaf w12cc_21) (.leaf w12cc_53))) (.node (.node (.leaf w12cc_13) (.leaf w12cc_45)) (.leaf w12cc_29)))) (.node (.node (.node (.node (.leaf w12cc_3) (.leaf w12cc_35)) (.node (.leaf w12cc_19) (.leaf w12cc_51))) (.node (.node (.leaf w12cc_11) (.leaf w12cc_43)) (.leaf w12cc_27))) (.node (.node (.node (.leaf w12cc_7) (.leaf w12cc_39)) (.node (.leaf w12cc_23) (.leaf w12cc_55))) (.node (.node (.leaf w12cc_15) (.leaf w12cc_47)) (.leaf w12cc_31)))))
def w12far_0 : List ℤ := [100]
def w12far_1 : List ℤ := [98]
def w12far_2 : List ℤ := [96]
def w12far_3 : List ℤ := [94]
def w12far_4 : List ℤ := [92]
def w12far_5 : List ℤ := [90]
def w12far_6 : List ℤ := [88]
def w12far_7 : List ℤ := [86]
def w12far_8 : List ℤ := [86]
def w12far_9 : List ℤ := [86]
def w12far_10 : List ℤ := [86]
def w12far_11 : List ℤ := [86]
def w12far_12 : List ℤ := [86]
def w12far_13 : List ℤ := [86]
def w12far_14 : List ℤ := [86]
def w12far_15 : List ℤ := [86]
def w12far_16 : List ℤ := [86]
def w12far_17 : List ℤ := [86]
def w12far_18 : List ℤ := [86]
def w12far_19 : List ℤ := [86]
def w12far_20 : List ℤ := [86]
def w12far_21 : List ℤ := [86]
def w12far_22 : List ℤ := [86]
def w12far_23 : List ℤ := [86]
def w12far_24 : List ℤ := [86]
def w12far_25 : List ℤ := [86]
def w12far_26 : List ℤ := [86]
def w12far_27 : List ℤ := [86]
def w12far_28 : List ℤ := [86]
def w12far_29 : List ℤ := [86]
def w12far_30 : List ℤ := [86]
def w12far_31 : List ℤ := [86]
def w12far_32 : List ℤ := [86]
def w12far_33 : List ℤ := [86]
def w12far_34 : List ℤ := [86]
def w12far_35 : List ℤ := [86]
def w12far_36 : List ℤ := [86]
def w12far_37 : List ℤ := [86]
def w12far_38 : List ℤ := [86]
def w12far_39 : List ℤ := [86]
def w12far_40 : List ℤ := [86]
def w12far_41 : List ℤ := [86]
def w12far_42 : List ℤ := [86]
def w12far_43 : List ℤ := [86]
def w12far_44 : List ℤ := [86]
def w12far_45 : List ℤ := [86]
def w12far_46 : List ℤ := [86]
def w12far_47 : List ℤ := [86]
def w12far_48 : List ℤ := [86]
def w12far_49 : List ℤ := [86]
def w12far_50 : List ℤ := [86]
def w12far_51 : List ℤ := [88]
def w12far_52 : List ℤ := [90]
def w12far_53 : List ℤ := [92]
def w12far_54 : List ℤ := [94]
def w12far_55 : List ℤ := [96]
def w12far_56 : List ℤ := [98]
def w12far_57 : List ℤ := [100]
def w12farT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w12far_0) (.leaf w12far_32)) (.node (.leaf w12far_16) (.leaf w12far_48))) (.node (.node (.leaf w12far_8) (.leaf w12far_40)) (.node (.leaf w12far_24) (.leaf w12far_56)))) (.node (.node (.node (.leaf w12far_4) (.leaf w12far_36)) (.node (.leaf w12far_20) (.leaf w12far_52))) (.node (.node (.leaf w12far_12) (.leaf w12far_44)) (.leaf w12far_28)))) (.node (.node (.node (.node (.leaf w12far_2) (.leaf w12far_34)) (.node (.leaf w12far_18) (.leaf w12far_50))) (.node (.node (.leaf w12far_10) (.leaf w12far_42)) (.leaf w12far_26))) (.node (.node (.node (.leaf w12far_6) (.leaf w12far_38)) (.node (.leaf w12far_22) (.leaf w12far_54))) (.node (.node (.leaf w12far_14) (.leaf w12far_46)) (.leaf w12far_30))))) (.node (.node (.node (.node (.node (.leaf w12far_1) (.leaf w12far_33)) (.node (.leaf w12far_17) (.leaf w12far_49))) (.node (.node (.leaf w12far_9) (.leaf w12far_41)) (.node (.leaf w12far_25) (.leaf w12far_57)))) (.node (.node (.node (.leaf w12far_5) (.leaf w12far_37)) (.node (.leaf w12far_21) (.leaf w12far_53))) (.node (.node (.leaf w12far_13) (.leaf w12far_45)) (.leaf w12far_29)))) (.node (.node (.node (.node (.leaf w12far_3) (.leaf w12far_35)) (.node (.leaf w12far_19) (.leaf w12far_51))) (.node (.node (.leaf w12far_11) (.leaf w12far_43)) (.leaf w12far_27))) (.node (.node (.node (.leaf w12far_7) (.leaf w12far_39)) (.node (.leaf w12far_23) (.leaf w12far_55))) (.node (.node (.leaf w12far_15) (.leaf w12far_47)) (.leaf w12far_31)))))
def w12Sigma : ℤ := 52981215170591075282042
def w12Mu : ℤ := 691928861434549182397
def w12C (k i : ℕ) : ℤ := w12ccT.get2 i (i - k)
def w12Wt : List ℕ := [181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181]
def w12wt (i : ℕ) : ℕ := w12Wt.getD i 1
theorem w12_check : gramBandCheck 58 (64 + 2 * 8) 48 8 8 (scaleBand w12wt w12mbT.get2)
    (scaleBand w12wt w12rbT.get2) (scaleFar w12wt 256 (fun i => w12farT.get2 i 0)) w12Sigma w12C w12Mu = true := by decide +kernel
theorem w12_wt : ∀ i < 58, 0 < w12wt i ∧ w12wt i ≤ 256 := by decide +kernel
theorem w12_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 58, ∀ j < 58, near 8 i j → |W i j - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 58, ∑ j ∈ (range 58).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w12farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w12Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 58, x i ^ 2 ≤ qform 58 W x :=
  gramBand_scaled w12wt 256 (fun i hi => (w12_wt i hi).1) (fun i hi => (w12_wt i hi).2) (by decide)
    (by decide) (by decide) w12_check W hWs hnear hfar x

def w13mb_0 : List ℤ := [19741428484921018976, 430521759424053, 1813618571757, 5449, 0, 0, 0, 0]
def w13mb_1 : List ℤ := [16675326152212873704, 444555905413744511, 1525511672059, 2877, 0, 0, 0, 0]
def w13mb_2 : List ℤ := [13522189651091340319, 222881501924743800, 1757104645380, 18, 0, 0, 0, 0]
def w13mb_3 : List ℤ := [15127631833381194214, 1375230760088932, 3367272388343, 1134, 0, 0, 0, 0]
def w13mb_4 : List ℤ := [28307457674611681265, 76764767617964245, 604663568389, 7844, 0, 0, 0, 0]
def w13mb_5 : List ℤ := [4954241171701399751, 504577592242256674, 4585720559398, 862, 0, 0, 0, 0]
def w13mb_6 : List ℤ := [36338039488596046790, 52700092840119898, 4602780191370, 12000, 0, 0, 0, 0]
def w13mb_7 : List ℤ := [35406106114665346891, 691968971934162633, 169423913722, 12, 0, 0, 0, 0]
def w13mb_8 : List ℤ := [1259563312971742912, 693461216363935, 3343251355673, 2384, 0, 0, 0, 0]
def w13mb_9 : List ℤ := [24379254946493883183, 121695780289990676, 4830067369346, 842, 0, 0, 0, 0]
def w13mb_10 : List ℤ := [34207242667185594438, 40603851429015489, 4410721775879, 1540, 0, 0, 0, 0]
def w13mb_11 : List ℤ := [30401016555693988809, 70339016282490001, 4959763118312, 1856, 0, 0, 0, 0]
def w13mb_12 : List ℤ := [33243953468500024266, 80870018887182542, 5365122761939, 0, 0, 0, 0, 0]
def w13mb_13 : List ℤ := [34924910420993218327, 7537255643850210, 0, 0, 0, 0, 0, 0]
def w13mb_14 : List ℤ := [33288238919702100552, 0, 0, 0, 0, 0, 0, 0]
def w13mbT : RowTree := .node (.node (.node (.node (.leaf w13mb_0) (.leaf w13mb_8)) (.node (.leaf w13mb_4) (.leaf w13mb_12))) (.node (.node (.leaf w13mb_2) (.leaf w13mb_10)) (.node (.leaf w13mb_6) (.leaf w13mb_14)))) (.node (.node (.node (.leaf w13mb_1) (.leaf w13mb_9)) (.node (.leaf w13mb_5) (.leaf w13mb_13))) (.node (.node (.leaf w13mb_3) (.leaf w13mb_11)) (.leaf w13mb_7)))
def w13rb_0 : List ℤ := [785860391392509953, 14230151378239489, 85754260993, 177, 2, 2, 2, 2]
def w13rb_1 : List ℤ := [785860391392509953, 14336253981884417, 88330762241, 189, 2, 2, 2, 2]
def w13rb_2 : List ℤ := [785860389245026305, 14442343331528705, 90964534785, 202, 2, 2, 2, 2]
def w13rb_3 : List ℤ := [785860391392509953, 14548417615233025, 93656364033, 216, 2, 2, 2, 2]
def w13rb_4 : List ℤ := [785860391392509953, 14654475155275777, 96407037953, 230, 2, 2, 2, 2]
def w13rb_5 : List ℤ := [785860389245026305, 14760514374598657, 99217346561, 245, 2, 2, 2, 2]
def w13rb_6 : List ℤ := [785860389245026305, 14866533461262337, 102088082689, 261, 2, 2, 2, 2]
def w13rb_7 : List ℤ := [785860389245026305, 14972530972426241, 105020041729, 278, 2, 2, 2, 2]
def w13rb_8 : List ℤ := [785860389245026305, 15078505230368769, 108014021121, 296, 2, 2, 2, 0]
def w13rb_9 : List ℤ := [785860391392509953, 15184454758694913, 111070819841, 316, 2, 2, 0, 0]
def w13rb_10 : List ℤ := [785860389245026305, 15290377980346369, 114191240193, 336, 2, 0, 0, 0]
def w13rb_11 : List ℤ := [785860389245026305, 15396273452482561, 117376086017, 357, 0, 0, 0, 0]
def w13rb_12 : List ℤ := [785860391392509953, 15502139698708481, 120626162945, 0, 0, 0, 0, 0]
def w13rb_13 : List ℤ := [785860391392509953, 15607975309737985, 0, 0, 0, 0, 0, 0]
def w13rb_14 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w13rbT : RowTree := .node (.node (.node (.node (.leaf w13rb_0) (.leaf w13rb_8)) (.node (.leaf w13rb_4) (.leaf w13rb_12))) (.node (.node (.leaf w13rb_2) (.leaf w13rb_10)) (.node (.leaf w13rb_6) (.leaf w13rb_14)))) (.node (.node (.node (.leaf w13rb_1) (.leaf w13rb_9)) (.node (.leaf w13rb_5) (.leaf w13rb_13))) (.node (.node (.leaf w13rb_3) (.leaf w13rb_11)) (.leaf w13rb_7)))
def w13cc_0 : List ℤ := [90904210357139]
def w13cc_1 : List ℤ := [81302711324741, 2542074047]
def w13cc_2 : List ℤ := [70063809843244, 2934934705516, 10708757]
def w13cc_3 : List ℤ := [76001664331038, 1707486419615, 10071348, 0]
def w13cc_4 : List ℤ := [113372871897048, 9712164750, 13461113, 0, 0]
def w13cc_5 : List ℤ := [17837542857542, 363437618563, 23781116, 0, 0, 0]
def w13cc_6 : List ℤ := [130127278054999, 15183434414119, 2862739, 0, 0, 0, 0]
def w13cc_7 : List ℤ := [129029323877306, 217364169052, 137990645, 0, 0, 0, 0, 0]
def w13cc_8 : List ℤ := [4393411618142, 8142666913828, 53705698, 0, 0, 0, 0, 0]
def w13cc_9 : List ℤ := [103583269299671, 239654942949, 704796, 0, 0, 0, 0, 0]
def w13cc_10 : List ℤ := [126566480457568, 630610435908, 1155408639, 0, 0, 0, 0, 0]
def w13cc_11 : List ℤ := [118221456795631, 172196889024, 25028837, 1, 0, 0, 0, 0]
def w13cc_12 : List ℤ := [124507393045042, 319357437998, 18705445, 0, 0, 0, 0, 0]
def w13cc_13 : List ℤ := [128078967453020, 348633745512, 22518617, 0, 0, 0, 0, 0]
def w13cc_14 : List ℤ := [124636149274526, 31587237901, 23129253, 0, 0, 0, 0, 0]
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
def w13Sigma : ℤ := 20797570884125716348397158
def w13Mu : ℤ := 7434787205672748267138899
def w13C (k i : ℕ) : ℤ := w13ccT.get2 i (i - k)
def w13Wt : List ℕ := [1448, 1448, 1448, 1448, 1448, 1448, 1448, 1448, 4096, 1448, 1448, 1448, 1448, 1448, 1448]
def w13wt (i : ℕ) : ℕ := w13Wt.getD i 1
theorem w13_check : gramBandCheck 15 (64 + 2 * 12) 48 8 8 (scaleBand w13wt w13mbT.get2)
    (scaleBand w13wt w13rbT.get2) (scaleFar w13wt 4096 (fun i => w13farT.get2 i 0)) w13Sigma w13C w13Mu = true := by decide +kernel
theorem w13_wt : ∀ i < 15, 0 < w13wt i ∧ w13wt i ≤ 4096 := by decide +kernel
theorem w13_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 15, ∀ j < 15, near 8 i j → |W i j - (symm (bandUp 8 w13mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w13rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 15, ∑ j ∈ (range 15).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w13farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w13Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2 * ∑ i ∈ range 15, x i ^ 2 ≤ qform 15 W x :=
  gramBand_scaled w13wt 4096 (fun i hi => (w13_wt i hi).1) (fun i hi => (w13_wt i hi).2) (by decide)
    (by decide) (by decide) w13_check W hWs hnear hfar x

def w14mb_0 : List ℤ := [5803670581647800410, 609753549020739285, 4973319105887, 4501, 0, 0, 0, 0]
def w14mb_1 : List ℤ := [28296235055485621297, 143657775749784938, 4207969126531, 1511, 0, 0, 0, 0]
def w14mb_2 : List ℤ := [23310942615167884658, 45895354595746321, 6280505302572, 4903, 0, 0, 0, 0]
def w14mb_3 : List ℤ := [33942902918265263160, 140929354083509148, 4578832122413, 32, 0, 0, 0, 0]
def w14mb_4 : List ℤ := [24086632558429480788, 878579524096220, 2328661999049, 16353, 0, 0, 0, 0]
def w14mb_5 : List ℤ := [12006352881554912803, 419640203237067977, 6057650722385, 99, 0, 0, 0, 0]
def w14mb_6 : List ℤ := [30298558557852134597, 2405646895923215, 950498600381, 26338, 0, 0, 0, 0]
def w14mb_7 : List ℤ := [4663466282371221232, 610775224946985644, 7749059187918, 33070, 0, 0, 0, 0]
def w14mb_8 : List ℤ := [36915206479213701263, 732821533273784207, 565536959409, 12915, 0, 0, 0, 0]
def w14mb_9 : List ℤ := [2613472259508745432, 273629677192997967, 3475951179962, 11, 0, 0, 0, 0]
def w14mb_10 : List ℤ := [15704474337004822237, 228830157824771, 2174198443148, 22541, 0, 0, 0, 0]
def w14mb_11 : List ℤ := [9647056287955438673, 427790317900552572, 3157086432555, 19829, 0, 0, 0, 0]
def w14mb_12 : List ℤ := [13662085637556217401, 358615267253975119, 8533979540390, 9059, 0, 0, 0, 0]
def w14mb_13 : List ℤ := [35913185085954723815, 157846159688047869, 5921646317303, 765, 0, 0, 0, 0]
def w14mb_14 : List ℤ := [24289008391299011152, 12752785226350996, 9081252474395, 9477, 0, 0, 0, 0]
def w14mb_15 : List ℤ := [36450406093574656948, 149707584908940950, 6860113349303, 0, 0, 0, 0, 0]
def w14mb_16 : List ℤ := [26831050916169625601, 188269471969650472, 0, 0, 0, 0, 0, 0]
def w14mb_17 : List ℤ := [21802394406056486418, 0, 0, 0, 0, 0, 0, 0]
def w14mbT : RowTree := .node (.node (.node (.node (.node (.leaf w14mb_0) (.leaf w14mb_16)) (.leaf w14mb_8)) (.node (.leaf w14mb_4) (.leaf w14mb_12))) (.node (.node (.leaf w14mb_2) (.leaf w14mb_10)) (.node (.leaf w14mb_6) (.leaf w14mb_14)))) (.node (.node (.node (.node (.leaf w14mb_1) (.leaf w14mb_17)) (.leaf w14mb_9)) (.node (.leaf w14mb_5) (.leaf w14mb_13))) (.node (.node (.leaf w14mb_3) (.leaf w14mb_11)) (.node (.leaf w14mb_7) (.leaf w14mb_15))))
def w14rb_0 : List ℤ := [785860389245026305, 16030983417495553, 137883352321, 511, 2, 2, 2, 2]
def w14rb_1 : List ℤ := [785860389245026305, 16136645183012865, 141541843457, 542, 2, 2, 2, 2]
def w14rb_2 : List ℤ := [785860389245026305, 16242268226715649, 145271256833, 575, 2, 2, 2, 2]
def w14rb_3 : List ℤ := [785860391392509953, 16347851340644353, 149072413185, 609, 2, 2, 2, 2]
def w14rb_4 : List ℤ := [785860391392509953, 16453393283284993, 152946132481, 645, 2, 2, 2, 2]
def w14rb_5 : List ℤ := [785860391392509953, 16558892846678017, 156893237505, 683, 2, 2, 2, 2]
def w14rb_6 : List ℤ := [785860391392509953, 16664348856418305, 160914552065, 722, 2, 2, 2, 2]
def w14rb_7 : List ℤ := [785860389245026305, 16769760104546305, 165010901249, 764, 2, 2, 2, 2]
def w14rb_8 : List ℤ := [785860391392509953, 16875125550874625, 169183110657, 808, 2, 2, 2, 2]
def w14rb_9 : List ℤ := [785860389245026305, 16980444020998145, 173432007681, 854, 2, 2, 2, 2]
def w14rb_10 : List ℤ := [785860391392509953, 17085714374066177, 177758420737, 903, 2, 2, 2, 2]
def w14rb_11 : List ℤ := [785860391392509953, 17190935637000193, 182163179265, 954, 2, 2, 2, 0]
def w14rb_12 : List ℤ := [785860391392509953, 17296106702503937, 186647112961, 1007, 2, 2, 0, 0]
def w14rb_13 : List ℤ := [785860389245026305, 17401226496835585, 191211054081, 1063, 2, 0, 0, 0]
def w14rb_14 : List ℤ := [785860391392509953, 17506294080471041, 195855833089, 1122, 0, 0, 0, 0]
def w14rb_15 : List ℤ := [785860389245026305, 17611308446777345, 200582284801, 0, 0, 0, 0, 0]
def w14rb_16 : List ℤ := [785860391392509953, 17716268622675969, 0, 0, 0, 0, 0, 0]
def w14rb_17 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w14rbT : RowTree := .node (.node (.node (.node (.node (.leaf w14rb_0) (.leaf w14rb_16)) (.leaf w14rb_8)) (.node (.leaf w14rb_4) (.leaf w14rb_12))) (.node (.node (.leaf w14rb_2) (.leaf w14rb_10)) (.node (.leaf w14rb_6) (.leaf w14rb_14)))) (.node (.node (.node (.node (.leaf w14rb_1) (.leaf w14rb_17)) (.leaf w14rb_9)) (.node (.leaf w14rb_5) (.leaf w14rb_13))) (.node (.node (.leaf w14rb_3) (.leaf w14rb_11)) (.node (.leaf w14rb_7) (.leaf w14rb_15))))
def w14cc_0 : List ℤ := [56311382568485]
def w14cc_1 : List ℤ := [225583528759262, 23248515494709]
def w14cc_2 : List ℤ := [201798294309427, 1367264774696, 189621342]
def w14cc_3 : List ℤ := [252092864911613, 488301521607, 40049974, 0]
def w14cc_4 : List ℤ := [205882245919836, 1200267208164, 66821185, 0, 0]
def w14cc_5 : List ℤ := [128264669326875, 9161961956, 38997004, 0, 0, 0]
def w14cc_6 : List ℤ := [235957309299307, 7024365853966, 24284247, 0, 0, 0, 0]
def w14cc_7 : List ℤ := [26183178282328, 21886465510, 101399138, 0, 0, 0, 0, 0]
def w14cc_8 : List ℤ := [259628598638919, 50083668204519, 8648786, 0, 0, 0, 0, 0]
def w14cc_9 : List ℤ := [10260996390909, 8571076657686, 898721406, 0, 0, 0, 0, 0]
def w14cc_10 : List ℤ := [133479681494310, 80978944748431, 4676764, 3, 0, 0, 0, 0]
def w14cc_11 : List ℤ := [106694151976517, 3056661341, 1028685466, 0, 0, 0, 0, 0]
def w14cc_12 : List ℤ := [141171711815951, 8608498644757, 34972051, 0, 0, 0, 0, 0]
def w14cc_13 : List ℤ := [260282586702264, 5454034310930, 63530597, 0, 0, 0, 0, 0]
def w14cc_14 : List ℤ := [206923241942421, 1302042257238, 129789930, 0, 0, 0, 0, 0]
def w14cc_15 : List ℤ := [262543860014573, 132321935018, 48846610, 0, 0, 0, 0, 0]
def w14cc_16 : List ℤ := [219714249963832, 1224275058017, 94226608, 0, 0, 0, 0, 0]
def w14cc_17 : List ℤ := [193684348865301, 1839749469412, 56100471, 0, 0, 0, 0, 0]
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
def w14Sigma : ℤ := 168548988049002131133685
def w14Mu : ℤ := 115478094225659907107452
def w14C (k i : ℕ) : ℤ := w14ccT.get2 i (i - k)
def w14Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181]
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

def w15mb_0 : List ℤ := [32560902975550644809, 385123810642338357, 4360729064586, 57037, 0, 0, 0, 0]
def w15mb_1 : List ℤ := [15157564110640845860, 679141183358354268, 1297818458694, (-1), 0, 0, 0, 0]
def w15mb_2 : List ℤ := [4401886920963960264, (-3038397025516), 1222232672288, 65984, 0, 0, 0, 0]
def w15mb_3 : List ℤ := [4087272428244305529, 713369038019148448, 10845495462802, 7102, 0, 0, 0, 0]
def w15mb_4 : List ℤ := [35323203118462754068, 73424156554349793, 11518775651342, 2425, 0, 0, 0, 0]
def w15mb_5 : List ℤ := [36649682355403011108, 23959734664577094, 11344276533741, 4959, 0, 0, 0, 0]
def w15mb_6 : List ℤ := [35325171640086772989, 46551818336982306, 8675826475683, 111019, 0, 0, 0, 0]
def w15mb_7 : List ℤ := [26452370523458326249, 1005699920788667870, 572945782712, 9681, 0, 0, 0, 0]
def w15mb_8 : List ℤ := [1697162090951185066, 84679067630780383, 10843713052831, 510, 0, 0, 0, 0]
def w15mb_9 : List ℤ := [31545161105843792917, 4184608399152409, 4705145574776, 48668, 0, 0, 0, 0]
def w15mb_10 : List ℤ := [13445093799474972602, 384674272066731384, 1803266437335, 95329, 0, 0, 0, 0]
def w15mb_11 : List ℤ := [5047795804860017104, 723617342715136758, 13591426754927, 116272, 0, 0, 0, 0]
def w15mb_12 : List ℤ := [37081440957970455661, 848621722967864869, 994932462849, 2485, 0, 0, 0, 0]
def w15mb_13 : List ℤ := [2645342388210320581, 17546408836342751, 14048094023253, 23084, 0, 0, 0, 0]
def w15mb_14 : List ℤ := [36735581463648017717, 155165382542855358, 11120354895439, 428, 0, 0, 0, 0]
def w15mb_15 : List ℤ := [28424759122260112677, 2716633119144615, 5453434999139, 70368, 0, 0, 0, 0]
def w15mb_16 : List ℤ := [13705415933791217845, 431232656875049271, 14866845848148, 2803, 0, 0, 0, 0]
def w15mb_17 : List ℤ := [36478481087688895658, 16380394051027067, 9170634380686, 44326, 0, 0, 0, 0]
def w15mb_18 : List ℤ := [22087551554843702684, 249723342181927739, 15656186987224, 22069, 0, 0, 0, 0]
def w15mb_19 : List ℤ := [36861070519636505315, 120438763862105726, 13976493751880, 182657, 0, 0, 0, 0]
def w15mb_20 : List ℤ := [32210084999410534908, 951968296465962982, 364181106308, (-2), 0, 0, 0, 0]
def w15mb_21 : List ℤ := [818763501576730686, (-8087010224029), 546126334209, 199031, 0, 0, 0, 0]
def w15mb_22 : List ℤ := [1215325801088807320, 956209563835815583, 11074118395895, 71291, 0, 0, 0, 0]
def w15mb_23 : List ℤ := [24070181572101939386, 328595134597615190, 14081730931341, 3573, 0, 0, 0, 0]
def w15mb_24 : List ℤ := [29915242182482205256, 15935525978058074, 17127632777639, 115502, 0, 0, 0, 0]
def w15mb_25 : List ℤ := [35725824763935304280, 493785801380157571, 6380727463390, 5103, 0, 0, 0, 0]
def w15mb_26 : List ℤ := [13006672102712614008, 21111293422789017, 18352069328980, 31899, 0, 0, 0, 0]
def w15mb_27 : List ℤ := [36780230558985120668, 126031708898220177, 16378208741571, 2735, 0, 0, 0, 0]
def w15mb_28 : List ℤ := [32150331845074725085, 10347236586482382, 16193199298946, 29524, 0, 0, 0, 0]
def w15mb_29 : List ℤ := [31234545154192727336, 106693661069576969, 1232606938760, 302842, 0, 0, 0, 0]
def w15mb_30 : List ℤ := [2339241329295428012, 1060593485460704346, 16610606154698, 48083, 0, 0, 0, 0]
def w15mb_31 : List ℤ := [30753756463666258383, 163109077782149243, 15259479803881, 267605, 0, 0, 0, 0]
def w15mb_32 : List ℤ := [27710606287148215096, 869740964887807336, 2117971562437, 1849, 0, 0, 0, 0]
def w15mb_33 : List ℤ := [3764023592896643446, 5840338824982075, 18314282300744, 33680, 0, 0, 0, 0]
def w15mb_34 : List ℤ := [32086658472966649582, 100499323307795222, 5778036495783, 202296, 0, 0, 0, 0]
def w15mb_35 : List ℤ := [9952671908632690339, 583553410056764979, 12023980386940, 344795, 0, 0, 0, 0]
def w15mb_36 : List ℤ := [20306870228807990830, 962096030513036089, 4850109147157, 228, 0, 0, 0, 0]
def w15mb_37 : List ℤ := [7999694727496394635, 620490654423364, 11030516721703, 196008, 0, 0, 0, 0]
def w15mb_38 : List ℤ := [17950347439678237365, 506722576764782166, 17911503313015, 366007, 0, 0, 0, 0]
def w15mb_39 : List ℤ := [28520293691093256383, 914856341532305770, 2311034232815, 228, 0, 0, 0, 0]
def w15mb_40 : List ℤ := [3603786637021936069, 555893032306415, 11318802156010, 160727, 0, 0, 0, 0]
def w15mb_41 : List ℤ := [17431177626645761814, 370941506479275487, 9797190439374, 200443, 0, 0, 0, 0]
def w15mb_42 : List ℤ := [14818864652866883019, 446349223602902162, 17132472272450, 145081, 0, 0, 0, 0]
def w15mb_43 : List ℤ := [25428059650783997828, 312458770129711205, 22395151949930, 393064, 0, 0, 0, 0]
def w15mb_44 : List ℤ := [32571545321877013787, 819994257786348937, 4031133668560, 71341, 0, 0, 0, 0]
def w15mb_45 : List ℤ := [5745057788627179156, 144234560942089740, 21157874786108, 2291, 0, 0, 0, 0]
def w15mb_46 : List ℤ := [29684622013905357949, 4392517420679505, 3172853745347, 595341, 0, 0, 0, 0]
def w15mb_47 : List ℤ := [4393226205599001075, 1113281569363516072, 19177585680519, 2677, 0, 0, 0, 0]
def w15mb_48 : List ℤ := [25963660712189716406, 4837790356551151, 19628099520662, 119876, 0, 0, 0, 0]
def w15mb_49 : List ℤ := [26184871110319379026, 207883761267431836, 20198851303344, 289107, 0, 0, 0, 0]
def w15mb_50 : List ℤ := [26479768475989632166, 487333258853877994, 17168698671782, 101557, 0, 0, 0, 0]
def w15mb_51 : List ℤ := [22054295460562786200, 166288106910399225, 22862628653479, 0, 0, 0, 0, 0]
def w15mb_52 : List ℤ := [28881429932473243714, 795285021170661961, 0, 0, 0, 0, 0, 0]
def w15mb_53 : List ℤ := [6849421968584481796, 0, 0, 0, 0, 0, 0, 0]
def w15mbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w15mb_0) (.leaf w15mb_32)) (.node (.leaf w15mb_16) (.leaf w15mb_48))) (.node (.node (.leaf w15mb_8) (.leaf w15mb_40)) (.leaf w15mb_24))) (.node (.node (.node (.leaf w15mb_4) (.leaf w15mb_36)) (.node (.leaf w15mb_20) (.leaf w15mb_52))) (.node (.node (.leaf w15mb_12) (.leaf w15mb_44)) (.leaf w15mb_28)))) (.node (.node (.node (.node (.leaf w15mb_2) (.leaf w15mb_34)) (.node (.leaf w15mb_18) (.leaf w15mb_50))) (.node (.node (.leaf w15mb_10) (.leaf w15mb_42)) (.leaf w15mb_26))) (.node (.node (.node (.leaf w15mb_6) (.leaf w15mb_38)) (.leaf w15mb_22)) (.node (.node (.leaf w15mb_14) (.leaf w15mb_46)) (.leaf w15mb_30))))) (.node (.node (.node (.node (.node (.leaf w15mb_1) (.leaf w15mb_33)) (.node (.leaf w15mb_17) (.leaf w15mb_49))) (.node (.node (.leaf w15mb_9) (.leaf w15mb_41)) (.leaf w15mb_25))) (.node (.node (.node (.leaf w15mb_5) (.leaf w15mb_37)) (.node (.leaf w15mb_21) (.leaf w15mb_53))) (.node (.node (.leaf w15mb_13) (.leaf w15mb_45)) (.leaf w15mb_29)))) (.node (.node (.node (.node (.leaf w15mb_3) (.leaf w15mb_35)) (.node (.leaf w15mb_19) (.leaf w15mb_51))) (.node (.node (.leaf w15mb_11) (.leaf w15mb_43)) (.leaf w15mb_27))) (.node (.node (.node (.leaf w15mb_7) (.leaf w15mb_39)) (.leaf w15mb_23)) (.node (.node (.leaf w15mb_15) (.leaf w15mb_47)) (.leaf w15mb_31)))))
def w15rb_0 : List ℤ := [785860391392509953, 18135548598157313, 225468808705, 1538, 2, 2, 2, 2]
def w15rb_1 : List ℤ := [785860389245026305, 18240223829819393, 230702814209, 1619, 2, 2, 2, 2]
def w15rb_2 : List ℤ := [785860389245026305, 18344839368146945, 236024338945, 1704, 2, 2, 2, 2]
def w15rb_3 : List ℤ := [785860389245026305, 18449394441388033, 241434219009, 1793, 2, 2, 2, 2]
def w15rb_4 : List ℤ := [785860391392509953, 18553888210681857, 246933291521, 1885, 2, 2, 2, 2]
def w15rb_5 : List ℤ := [785860389245026305, 18658319803613185, 252522395649, 1982, 2, 2, 2, 2]
def w15rb_6 : List ℤ := [785860389245026305, 18762688481984513, 258202368513, 2084, 2, 2, 2, 2]
def w15rb_7 : List ℤ := [785860389245026305, 18866993440489473, 263974047233, 2190, 2, 2, 2, 2]
def w15rb_8 : List ℤ := [785860389245026305, 18971233840267265, 269838272001, 2300, 2, 2, 2, 2]
def w15rb_9 : List ℤ := [785860389245026305, 19075409077338113, 275795879937, 2416, 2, 2, 2, 2]
def w15rb_10 : List ℤ := [785860391392509953, 19179518312841217, 281847708673, 2536, 2, 2, 2, 2]
def w15rb_11 : List ℤ := [785860389245026305, 19283560842133505, 287994597377, 2662, 2, 2, 2, 2]
def w15rb_12 : List ℤ := [785860389245026305, 19387535927017473, 294237383169, 2793, 2, 2, 2, 2]
def w15rb_13 : List ℤ := [785860389245026305, 19491442963513345, 300576905217, 2929, 2, 2, 2, 2]
def w15rb_14 : List ℤ := [785860389245026305, 19595281179869185, 307014001153, 3072, 2, 2, 2, 2]
def w15rb_15 : List ℤ := [785860391392509953, 19699049972105217, 313549509121, 3221, 2, 2, 2, 2]
def w15rb_16 : List ℤ := [785860389245026305, 19802748669132801, 320184264705, 3375, 2, 2, 2, 2]
def w15rb_17 : List ℤ := [785860389245026305, 19906376599863297, 326919107073, 3537, 2, 2, 2, 2]
def w15rb_18 : List ℤ := [785860389245026305, 20009933227425793, 333754871809, 3705, 2, 2, 2, 2]
def w15rb_19 : List ℤ := [785860389245026305, 20113417813622785, 340692396033, 3880, 2, 2, 2, 2]
def w15rb_20 : List ℤ := [785860391392509953, 20216829888692225, 347732515329, 4062, 2, 2, 2, 2]
def w15rb_21 : List ℤ := [785860389245026305, 20320168747991041, 354876065281, 4251, 2, 2, 2, 2]
def w15rb_22 : List ℤ := [785860389245026305, 20423433888202753, 362123881473, 4448, 2, 2, 2, 2]
def w15rb_23 : List ℤ := [785860391392509953, 20526624738902017, 369476797441, 4654, 2, 2, 2, 2]
def w15rb_24 : List ℤ := [785860389245026305, 20629740729663489, 376935648257, 4867, 2, 2, 2, 2]
def w15rb_25 : List ℤ := [785860389245026305, 20732781357170689, 384501265409, 5089, 2, 2, 2, 2]
def w15rb_26 : List ℤ := [785860391392509953, 20835745983889409, 392174482433, 5319, 2, 2, 2, 2]
def w15rb_27 : List ℤ := [785860389245026305, 20938634207166465, 399956132865, 5559, 2, 2, 2, 2]
def w15rb_28 : List ℤ := [785860391392509953, 21041445490130945, 407847045121, 5808, 2, 2, 2, 2]
def w15rb_29 : List ℤ := [785860389245026305, 21144179329466369, 415848051713, 6067, 2, 2, 2, 2]
def w15rb_30 : List ℤ := [785860389245026305, 21246835255410689, 423959981057, 6336, 2, 2, 2, 2]
def w15rb_31 : List ℤ := [785860391392509953, 21349412764647425, 432183663617, 6615, 2, 2, 2, 2]
def w15rb_32 : List ℤ := [785860389245026305, 21451911420968961, 440519925761, 6904, 2, 2, 2, 2]
def w15rb_33 : List ℤ := [785860389245026305, 21554330721058817, 448969594881, 7205, 2, 2, 2, 2]
def w15rb_34 : List ℤ := [785860391392509953, 21656670295818241, 457533496321, 7517, 2, 2, 2, 2]
def w15rb_35 : List ℤ := [785860389245026305, 21758929675485185, 466212457473, 7840, 2, 2, 2, 2]
def w15rb_36 : List ℤ := [785860391392509953, 21861108390297601, 475007299585, 8176, 2, 2, 2, 2]
def w15rb_37 : List ℤ := [785860389245026305, 21963206071156737, 483918849025, 8524, 2, 2, 2, 2]
def w15rb_38 : List ℤ := [785860389245026305, 22065222315409409, 492947922945, 8885, 2, 2, 2, 2]
def w15rb_39 : List ℤ := [785860391392509953, 22167156720402433, 502095346689, 9259, 2, 2, 2, 2]
def w15rb_40 : List ℤ := [785860389245026305, 22269008849928193, 511361939457, 9647, 2, 2, 2, 2]
def w15rb_41 : List ℤ := [785860391392509953, 22370778435551233, 520748518401, 10049, 2, 2, 2, 2]
def w15rb_42 : List ℤ := [785860391392509953, 22472464940400641, 530255900673, 10466, 2, 2, 2, 2]
def w15rb_43 : List ℤ := [785860391392509953, 22574068196704257, 539884902401, 10897, 2, 2, 2, 2]
def w15rb_44 : List ℤ := [785860389245026305, 22675587734700033, 549636338689, 11343, 2, 2, 2, 2]
def w15rb_45 : List ℤ := [785860389245026305, 22777023151734785, 559511026689, 11806, 2, 2, 2, 2]
def w15rb_46 : List ℤ := [785860391392509953, 22878374212927489, 569509773313, 12284, 2, 2, 2, 2]
def w15rb_47 : List ℤ := [785860389245026305, 22979640582733825, 579633391617, 12780, 2, 2, 2, 0]
def w15rb_48 : List ℤ := [785860391392509953, 23080821892055041, 589882692609, 13292, 2, 2, 0, 0]
def w15rb_49 : List ℤ := [785860389245026305, 23181917872455681, 600258481153, 13823, 2, 0, 0, 0]
def w15rb_50 : List ℤ := [785860391392509953, 23282928221945857, 610761568257, 14371, 0, 0, 0, 0]
def w15rb_51 : List ℤ := [785860391392509953, 23383852537872385, 621392756737, 0, 0, 0, 0, 0]
def w15rb_52 : List ℤ := [785860389245026305, 23484690618908673, 0, 0, 0, 0, 0, 0]
def w15rb_53 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w15rbT : RowTree := .node (.node (.node (.node (.node (.node (.leaf w15rb_0) (.leaf w15rb_32)) (.node (.leaf w15rb_16) (.leaf w15rb_48))) (.node (.node (.leaf w15rb_8) (.leaf w15rb_40)) (.leaf w15rb_24))) (.node (.node (.node (.leaf w15rb_4) (.leaf w15rb_36)) (.node (.leaf w15rb_20) (.leaf w15rb_52))) (.node (.node (.leaf w15rb_12) (.leaf w15rb_44)) (.leaf w15rb_28)))) (.node (.node (.node (.node (.leaf w15rb_2) (.leaf w15rb_34)) (.node (.leaf w15rb_18) (.leaf w15rb_50))) (.node (.node (.leaf w15rb_10) (.leaf w15rb_42)) (.leaf w15rb_26))) (.node (.node (.node (.leaf w15rb_6) (.leaf w15rb_38)) (.leaf w15rb_22)) (.node (.node (.leaf w15rb_14) (.leaf w15rb_46)) (.leaf w15rb_30))))) (.node (.node (.node (.node (.node (.leaf w15rb_1) (.leaf w15rb_33)) (.node (.leaf w15rb_17) (.leaf w15rb_49))) (.node (.node (.leaf w15rb_9) (.leaf w15rb_41)) (.leaf w15rb_25))) (.node (.node (.node (.leaf w15rb_5) (.leaf w15rb_37)) (.node (.leaf w15rb_21) (.leaf w15rb_53))) (.node (.node (.leaf w15rb_13) (.leaf w15rb_45)) (.leaf w15rb_29)))) (.node (.node (.node (.node (.leaf w15rb_3) (.leaf w15rb_35)) (.node (.leaf w15rb_19) (.leaf w15rb_51))) (.node (.node (.leaf w15rb_11) (.leaf w15rb_43)) (.leaf w15rb_27))) (.node (.node (.node (.leaf w15rb_7) (.leaf w15rb_39)) (.leaf w15rb_23)) (.node (.node (.leaf w15rb_15) (.leaf w15rb_47)) (.leaf w15rb_31)))))
def w15cc_0 : List ℤ := [23066282276061]
def w15cc_1 : List ℤ := [15481902850273, 280119062125]
def w15cc_2 : List ℤ := [7666309892208, 735962339347, 3171768]
def w15cc_3 : List ℤ := [7350651885926, (-6784345), 1406402, 0]
def w15cc_4 : List ℤ := [23988111428828, 1628202045793, 2674776, 0, 0]
def w15cc_5 : List ℤ := [24501612564176, 51350963307, 24753889, 0, 0, 0]
def w15cc_6 : List ℤ := [24043840798946, 16406154045, 8056198, 0, 0, 0, 0]
def w15cc_7 : List ℤ := [20718134384802, 32482738117, 7767871, 0, 0, 0, 0, 0]
def w15cc_8 : List ℤ := [3640319006764, 814399805129, 6053784, 0, 0, 0, 0, 0]
def w15cc_9 : List ℤ := [22683158836399, 390262124783, 463962, 0, 0, 0, 0, 0]
def w15cc_10 : List ℤ := [14526037183749, 3094215223, 49975652, 0, 0, 0, 0, 0]
def w15cc_11 : List ℤ := [8361913548019, 444289330924, 3480082, 0, 0, 0, 0, 0]
def w15cc_12 : List ℤ := [24605751420055, 1451854705867, 2082728, 0, 0, 0, 0, 0]
def w15cc_13 : List ℤ := [5428694859495, 578623676795, 27269632, 0, 0, 0, 0, 0]
def w15cc_14 : List ℤ := [24530356939460, 54226569398, 678386, 0, 0, 0, 0, 0]
def w15cc_15 : List ℤ := [21501026605186, 106123232973, 43415206, 0, 0, 0, 0, 0]
def w15cc_16 : List ℤ := [14674887453223, 2119746854, 7605621, 0, 0, 0, 0, 0]
def w15cc_17 : List ℤ := [24437152467665, 493011169230, 4255306, 0, 0, 0, 0, 0]
def w15cc_18 : List ℤ := [18867277091806, 11245542212, 16996674, 0, 0, 0, 0, 0]
def w15cc_19 : List ℤ := [24571933583041, 222059725992, 6296057, 0, 0, 0, 0, 0]
def w15cc_20 : List ℤ := [22818868553646, 82233010185, 13921841, 0, 0, 0, 0, 0]
def w15cc_21 : List ℤ := [2070190116056, 11198716124018, 152685846, 0, 0, 0, 0, 0]
def w15cc_22 : List ℤ := [817809168115, (-1050067242), 267758, 0, 0, 0, 0, 0]
def w15cc_23 : List ℤ := [2100878960616, 19616476671543, 70814594, 0, 0, 0, 0, 0]
def w15cc_24 : List ℤ := [21918155978027, 2621976377544, 227183656, 26, 0, 0, 0, 0]
def w15cc_25 : List ℤ := [24181855041583, 12184369432, 112453986, 1, 0, 0, 0, 0]
def w15cc_26 : List ℤ := [14264547274162, 342585416772, 13110318, 0, 0, 0, 0, 0]
def w15cc_27 : List ℤ := [24544749512500, 24829895151, 4426908, 0, 0, 0, 0, 0]
def w15cc_28 : List ℤ := [22907589608608, 86147168298, 21584746, 0, 0, 0, 0, 0]
def w15cc_29 : List ℤ := [22569829989539, 7578137279, 11195093, 0, 0, 0, 0, 0]
def w15cc_30 : List ℤ := [4960321889813, 79310411667, 11859685, 0, 0, 0, 0, 0]
def w15cc_31 : List ℤ := [22101038268690, 3587228070348, 916255, 0, 0, 0, 0, 0]
def w15cc_32 : List ℤ := [21219089055637, 123809327841, 56181783, 0, 0, 0, 0, 0]
def w15cc_33 : List ℤ := [6930493781940, 687674695155, 11583691, 0, 0, 0, 0, 0]
def w15cc_34 : List ℤ := [22883967491083, 14138022120, 1674608, 0, 0, 0, 0, 0]
def w15cc_35 : List ℤ := [12341824534518, 73680327891, 44334889, 0, 0, 0, 0, 0]
def w15cc_36 : List ℤ := [18039068034675, 793270173997, 4236126, 0, 0, 0, 0, 0]
def w15cc_37 : List ℤ := [10897386138672, 894795669018, 16345145, 0, 0, 0, 0, 0]
def w15cc_38 : List ℤ := [16926148651238, 954914263, 4510839, 0, 0, 0, 0, 0]
def w15cc_39 : List ℤ := [21530747532669, 502263939743, 16982179, 0, 0, 0, 0, 0]
def w15cc_40 : List ℤ := [6729348217829, 712875087612, 17753901, 0, 0, 0, 0, 0]
def w15cc_41 : List ℤ := [16666554089082, 1385729111, 1800807, 0, 0, 0, 0, 0]
def w15cc_42 : List ℤ := [15290645619649, 373404466526, 28219373, 0, 0, 0, 0, 0]
def w15cc_43 : List ℤ := [20290213671097, 489743457503, 9862241, 0, 0, 0, 0, 0]
def w15cc_44 : List ℤ := [23058843500302, 258359973743, 18798107, 0, 0, 0, 0, 0]
def w15cc_45 : List ℤ := [9019084467665, 596613442354, 18517710, 0, 0, 0, 0, 0]
def w15cc_46 : List ℤ := [21983259149139, 268303578086, 2932983, 0, 0, 0, 0, 0]
def w15cc_47 : List ℤ := [7681995074116, 3351807539, 39357679, 0, 0, 0, 0, 0]
def w15cc_48 : List ℤ := [20371302019367, 2431369087029, 2421463, 0, 0, 0, 0, 0]
def w15cc_49 : List ℤ := [20606052179846, 3979265547, 41883195, 0, 0, 0, 0, 0]
def w15cc_50 : List ℤ := [20724982994150, 169256617954, 16165136, 0, 0, 0, 0, 0]
def w15cc_51 : List ℤ := [18845355645917, 394504186881, 16445678, 0, 0, 0, 0, 0]
def w15cc_52 : List ℤ := [21675287366591, 148038915122, 13898345, 0, 0, 0, 0, 0]
def w15cc_53 : List ℤ := [10010875598836, 615570411730, 20353623, 0, 0, 0, 0, 0]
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
def w15Sigma : ℤ := 51679466742923323251200
def w15Mu : ℤ := 11277877896138026251
def w15C (k i : ℕ) : ℤ := w15ccT.get2 i (i - k)
def w15Wt : List ℕ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 256, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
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

def w16mb_0 : List ℤ := [36835409284212836421, 541256318438717916, 12081028911088, 18704, 0, 0, 0, 0]
def w16mb_1 : List ℤ := [14003087031390397893, 25033723941300198, 32053621186556, 298675, 0, 0, 0, 0]
def w16mb_2 : List ℤ := [36624585350271748343, 384623383916221288, 18275184030214, 4682, 0, 0, 0, 0]
def w16mb_3 : List ℤ := [20497494300411548462, 5849797265445059, 26592091135049, 143150, 0, 0, 0, 0]
def w16mb_4 : List ℤ := [29416764859725745250, 170985589766833233, 27544584837939, 145124, 0, 0, 0, 0]
def w16mb_5 : List ℤ := [29970792497166034717, 167798903965602259, 31223806331595, 93851, 0, 0, 0, 0]
def w16mb_6 : List ℤ := [33410895476729667563, 104863651117185532, 6559614724420, 1563477, 0, 0, 0, 0]
def w16mb_7 : List ℤ := [6920603225913164189, 1702418874169839348, 7374996575850, 1098348, 0, 0, 0, 0]
def w16mb_8 : List ℤ := [7618561188295880334, 1158000941586150125, 1278033938663, 359, 0, 0, 0, 0]
def w16mb_9 : List ℤ := [1296478011917227560, 371672248118717, 13852555172815, 557484, 0, 0, 0, 0]
def w16mb_10 : List ℤ := [13912799999494427914, 549032081522148851, 21733233384012, 353064, 0, 0, 0, 0]
def w16mb_11 : List ℤ := [21469305566307532183, 336451610059626233, 24917457982550, 580472, 0, 0, 0, 0]
def w16mb_12 : List ℤ := [24221461149347235832, 538345436084686320, 25903078701303, 90000, 0, 0, 0, 0]
def w16mb_13 : List ℤ := [24715983562459322386, 81402174470660074, 37552224733823, 68274, 0, 0, 0, 0]
def w16mb_14 : List ℤ := [35302562056741508810, 59636088186150576, 39824123353774, 595100, 0, 0, 0, 0]
def w16mb_15 : List ℤ := [36869463365203003761, 503874423880893613, 18436366210748, 60215, 0, 0, 0, 0]
def w16mb_16 : List ℤ := [16773765756158526858, 49619186229256631, 40946654111823, 39087, 0, 0, 0, 0]
def w16mb_17 : List ℤ := [36743135649839318678, 30753125804756532, 3380473801861, 1464372, 0, 0, 0, 0]
def w16mb_18 : List ℤ := [2997164836610287201, 1124850814660536956, 22577614397310, 1522545, 0, 0, 0, 0]
def w16mb_19 : List ℤ := [19677352459104531106, 1135774844337212768, 11950056779131, 112938, 0, 0, 0, 0]
def w16mb_20 : List ℤ := [10216666196082551861, 82237072582170465, 42212407877776, 1519199, 0, 0, 0, 0]
def w16mb_21 : List ℤ := [35612904138298661179, 1067383325202073570, 5299680172619, 649, 0, 0, 0, 0]
def w16mb_22 : List ℤ := [4392329876557174344, 446441038074118, 17586127065513, 867454, 0, 0, 0, 0]
def w16mb_23 : List ℤ := [14428271025485178982, 570878955141525725, 4863462025199, 3100762, 0, 0, 0, 0]
def w16mb_24 : List ℤ := [3934891001769388018, 1987970179030871971, 9708121560453, 1641, 0, 0, 0, 0]
def w16mb_25 : List ℤ := [7693833950204306027, 1030531008012225, 23492558854527, 854614, 0, 0, 0, 0]
def w16mb_26 : List ℤ := [18422494579227672495, 514695912015551892, 47139837267501, 568136, 0, 0, 0, 0]
def w16mb_27 : List ℤ := [36352111910592567856, 334328868043209657, 31762329889241, 1751502, 0, 0, 0, 0]
def w16mb_28 : List ℤ := [24110162351668012231, 998930368330754508, 7733236267188, 329, 0, 0, 0, 0]
def w16mb_29 : List ℤ := [5776233387271172680, 182842560202511, 11443194740686, 1598629, 0, 0, 0, 0]
def w16mb_30 : List ℤ := [8466507788673205029, 856242042863503111, 31528751766790, 657918, 0, 0, 0, 0]
def w16mb_31 : List ℤ := [22965757298670420168, 341600711036600145, 21961470487358, 2068302, 0, 0, 0, 0]
def w16mb_32 : List ℤ := [15774270970855814385, 1047888512671441050, 24914507464353, 1909867, 0, 0, 0, 0]
def w16mb_33 : List ℤ := [17577977134124301855, 942273506004311696, 10211427493979, 12364, 0, 0, 0, 0]
def w16mb_34 : List ℤ := [7095756995940567746, 5967454323371408, 42408422731844, 846908, 0, 0, 0, 0]
def w16mb_35 : List ℤ := [29151224316588704922, 393678740728124367, 44943646032428, 21805, 0, 0, 0, 0]
def w16mb_36 : List ℤ := [30402848127358868098, 9813277674592189, 35098212633533, 792609, 0, 0, 0, 0]
def w16mb_37 : List ℤ := [23459256146315180340, 346795293636924128, 47157997838315, 451948, 0, 0, 0, 0]
def w16mb_38 : List ℤ := [31063004252326100415, 192236714762739750, 53264770777776, 291146, 0, 0, 0, 0]
def w16mb_39 : List ℤ := [34585791687545703114, 120366931703304966, 51120254420900, 2818297, 0, 0, 0, 0]
def w16mb_40 : List ℤ := [32739312389908809989, 1139577027250045128, 10945741396727, 2440883, 0, 0, 0, 0]
def w16mb_41 : List ℤ := [6892268900787894928, 961008728100399229, 11864317098063, 309, 0, 0, 0, 0]
def w16mb_42 : List ℤ := [7367517227043793019, 117291812631867, 2986243447681, 3523818, 0, 0, 0, 0]
def w16mb_43 : List ℤ := [1839393133873790212, 1309703988772370649, 28901974151236, 2217505, 0, 0, 0, 0]
def w16mb_44 : List ℤ := [17526884869713014859, 801424166123695388, 47084105129014, 609592, 0, 0, 0, 0]
def w16mb_45 : List ℤ := [28098522275397701293, 215602229294338053, 50484322945345, 37167, 0, 0, 0, 0]
def w16mb_46 : List ℤ := [29723849361342392702, 12720241911827584, 48963721757538, 4228652, 0, 0, 0, 0]
def w16mb_47 : List ℤ := [28493567061882787870, 1410453249978218180, 7908793022346, 16233, 0, 0, 0, 0]
def w16mb_48 : List ℤ := [4524055389239036574, 5314198874317785, 49024763753321, 1277265, 0, 0, 0, 0]
def w16mb_49 : List ℤ := [27770912654657133456, 403197999345439714, 59381351639205, 44304, 0, 0, 0, 0]
def w16mb_50 : List ℤ := [33138221286096977535, 13525398690230937, 7854479774221, 4029416, 0, 0, 0, 0]
def w16mb_51 : List ℤ := [4339458231678734370, 1205798826406176956, 58081818381622, 1388482, 0, 0, 0, 0]
def w16mb_52 : List ℤ := [31603812891750825970, 405260246431375523, 56115015982759, 4318821, 0, 0, 0, 0]
def w16mb_53 : List ℤ := [30088686474937641611, 1228830965377299888, 7774933634965, 758748, 0, 0, 0, 0]
def w16mb_54 : List ℤ := [4106686108839811250, 211092370872334942, 57830916444540, 31193, 0, 0, 0, 0]
def w16mb_55 : List ℤ := [30205225143296779063, 8346486352743037, 13790250185841, 4044573, 0, 0, 0, 0]
def w16mb_56 : List ℤ := [7131509320123613189, 1061002481837408973, 68886583880811, 483000, 0, 0, 0, 0]
def w16mb_57 : List ℤ := [35097868311495334089, 123102681714416712, 60730579918874, 2524438, 0, 0, 0, 0]
def w16mb_58 : List ℤ := [30556584055109127013, 630555752249224144, 44309309034669, 39797, 0, 0, 0, 0]
def w16mb_59 : List ℤ := [21964027218700326062, 9718458107028475, 59906587486579, 1762753, 0, 0, 0, 0]
def w16mb_60 : List ℤ := [29379646574564825056, 417688363892793725, 67598553746022, 5943864, 0, 0, 0, 0]
def w16mb_61 : List ℤ := [32685188395742971361, 1374371610439430842, 5227528420302, 65, 0, 0, 0, 0]
def w16mb_62 : List ℤ := [2489944933371341585, 15177613062701, 7351580032954, 5981603, 0, 0, 0, 0]
def w16mb_63 : List ℤ := [3476915159798311616, 1312924720053554429, 46033614874996, 2420705, 0, 0, 0, 0]
def w16mb_64 : List ℤ := [21466774719212297885, 517229086738654564, 80218385065343, 399057, 0, 0, 0, 0]
def w16mb_65 : List ℤ := [36898104892309852687, 83204310830050778, 80026878585718, 7357750, 0, 0, 0, 0]
def w16mb_66 : List ℤ := [36366648188822870060, 1499547985167824989, 5273068264680, 668229, 0, 0, 0, 0]
def w16mb_67 : List ℤ := [2358906014611719225, 133541809375285322, 77691458879353, 114893, 0, 0, 0, 0]
def w16mb_68 : List ℤ := [34409494323275705255, 22158031202729581, 48112090948401, 2560321, 0, 0, 0, 0]
def w16mb_69 : List ℤ := [21083801145765128625, 482803341078703407, 70203584015845, 2236408, 0, 0, 0, 0]
def w16mb_70 : List ℤ := [30372726115320399051, 412739643523801517, 75433182010101, 73162, 0, 0, 0, 0]
def w16mb_71 : List ℤ := [32193630851539881382, 13085077204477108, 4960355521801, 12665286, 0, 0, 0, 0]
def w16mb_72 : List ℤ := [2098743885235074330, 2228536691986294520, 33662565267082, 3589565, 0, 0, 0, 0]
def w16mb_73 : List ℤ := [14004379516804538572, 617948733594364469, 41994043142959, 4452600, 0, 0, 0, 0]
def w16mb_74 : List ℤ := [17266677841730133402, 747947935411701723, 34822303581813, 0, 0, 0, 0, 0]
def w16mb_75 : List ℤ := [14143732089946061005, 4419407595605496, 0, 0, 0, 0, 0, 0]
def w16mb_76 : List ℤ := [24328765352783975910, 0, 0, 0, 0, 0, 0, 0]
def w16mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16mb_0) (.leaf w16mb_64)) (.leaf w16mb_32)) (.node (.leaf w16mb_16) (.leaf w16mb_48))) (.node (.node (.node (.leaf w16mb_8) (.leaf w16mb_72)) (.leaf w16mb_40)) (.node (.leaf w16mb_24) (.leaf w16mb_56)))) (.node (.node (.node (.node (.leaf w16mb_4) (.leaf w16mb_68)) (.leaf w16mb_36)) (.node (.leaf w16mb_20) (.leaf w16mb_52))) (.node (.node (.node (.leaf w16mb_12) (.leaf w16mb_76)) (.leaf w16mb_44)) (.node (.leaf w16mb_28) (.leaf w16mb_60))))) (.node (.node (.node (.node (.node (.leaf w16mb_2) (.leaf w16mb_66)) (.leaf w16mb_34)) (.node (.leaf w16mb_18) (.leaf w16mb_50))) (.node (.node (.node (.leaf w16mb_10) (.leaf w16mb_74)) (.leaf w16mb_42)) (.node (.leaf w16mb_26) (.leaf w16mb_58)))) (.node (.node (.node (.node (.leaf w16mb_6) (.leaf w16mb_70)) (.leaf w16mb_38)) (.node (.leaf w16mb_22) (.leaf w16mb_54))) (.node (.node (.leaf w16mb_14) (.leaf w16mb_46)) (.node (.leaf w16mb_30) (.leaf w16mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16mb_1) (.leaf w16mb_65)) (.leaf w16mb_33)) (.node (.leaf w16mb_17) (.leaf w16mb_49))) (.node (.node (.node (.leaf w16mb_9) (.leaf w16mb_73)) (.leaf w16mb_41)) (.node (.leaf w16mb_25) (.leaf w16mb_57)))) (.node (.node (.node (.node (.leaf w16mb_5) (.leaf w16mb_69)) (.leaf w16mb_37)) (.node (.leaf w16mb_21) (.leaf w16mb_53))) (.node (.node (.leaf w16mb_13) (.leaf w16mb_45)) (.node (.leaf w16mb_29) (.leaf w16mb_61))))) (.node (.node (.node (.node (.node (.leaf w16mb_3) (.leaf w16mb_67)) (.leaf w16mb_35)) (.node (.leaf w16mb_19) (.leaf w16mb_51))) (.node (.node (.node (.leaf w16mb_11) (.leaf w16mb_75)) (.leaf w16mb_43)) (.node (.leaf w16mb_27) (.leaf w16mb_59)))) (.node (.node (.node (.node (.leaf w16mb_7) (.leaf w16mb_71)) (.leaf w16mb_39)) (.node (.leaf w16mb_23) (.leaf w16mb_55))) (.node (.node (.leaf w16mb_15) (.leaf w16mb_47)) (.node (.leaf w16mb_31) (.leaf w16mb_63))))))
def w16rb_0 : List ℤ := [785860389245026305, 23887174957006849, 676498306049, 18077, 2, 2, 2, 2]
def w16rb_1 : List ℤ := [785860391392509953, 23987577635733505, 687914932225, 18769, 2, 2, 2, 2]
def w16rb_2 : List ℤ := [785860389245026305, 24087892468957185, 699465255937, 19483, 2, 2, 2, 2]
def w16rb_3 : List ℤ := [785860391392509953, 24188119221796865, 711150068737, 20221, 2, 2, 2, 2]
def w16rb_4 : List ℤ := [785860389245026305, 24288257659371521, 722970163201, 20984, 2, 2, 2, 2]
def w16rb_5 : List ℤ := [785860391392509953, 24388307479691265, 734926327809, 21770, 2, 2, 2, 2]
def w16rb_6 : List ℤ := [785860389245026305, 24488268514983937, 747019348993, 22583, 2, 2, 2, 2]
def w16rb_7 : List ℤ := [785860389245026305, 24588140563922945, 759250016257, 23421, 2, 2, 2, 2]
def w16rb_8 : List ℤ := [785860389245026305, 24687923391627265, 771619110913, 24286, 2, 2, 2, 2]
def w16rb_9 : List ℤ := [785860389245026305, 24787616763215873, 784127420417, 25178, 2, 2, 2, 2]
def w16rb_10 : List ℤ := [785860391392509953, 24887220477362177, 796775716865, 26099, 2, 2, 2, 2]
def w16rb_11 : List ℤ := [785860391392509953, 24986734399848449, 809564788737, 27049, 2, 2, 2, 2]
def w16rb_12 : List ℤ := [785860389245026305, 25086158262239233, 822495406081, 28028, 2, 2, 2, 2]
def w16rb_13 : List ℤ := [785860391392509953, 25185491863207937, 835568349185, 29038, 2, 2, 2, 2]
def w16rb_14 : List ℤ := [785860389245026305, 25284735135645697, 848784386049, 30079, 2, 2, 2, 2]
def w16rb_15 : List ℤ := [785860389245026305, 25383887878225921, 862144294913, 31152, 2, 2, 2, 2]
def w16rb_16 : List ℤ := [785860391392509953, 25482949822513153, 875648841729, 32258, 2, 2, 2, 2]
def w16rb_17 : List ℤ := [785860389245026305, 25581920968507393, 889298794497, 33397, 2, 2, 2, 2]
def w16rb_18 : List ℤ := [785860389245026305, 25680800980664321, 903094921217, 34572, 2, 2, 2, 2]
def w16rb_19 : List ℤ := [785860391392509953, 25779589791875073, 917037983745, 35781, 2, 2, 2, 2]
def w16rb_20 : List ℤ := [785860391392509953, 25878287200813057, 931128741889, 37027, 2, 2, 2, 2]
def w16rb_21 : List ℤ := [785860391392509953, 25976893140369409, 945367959553, 38310, 2, 2, 2, 2]
def w16rb_22 : List ℤ := [785860389245026305, 26075407476326401, 959756394497, 39631, 2, 2, 2, 2]
def w16rb_23 : List ℤ := [785860391392509953, 26173830007357441, 974294800385, 40992, 2, 2, 2, 2]
def w16rb_24 : List ℤ := [785860389245026305, 26272160666353665, 988983932929, 42392, 2, 2, 2, 2]
def w16rb_25 : List ℤ := [785860389245026305, 26370399251988481, 1003824543745, 43833, 2, 2, 2, 2]
def w16rb_26 : List ℤ := [785860391392509953, 26468545764261889, 1018817382401, 45316, 2, 2, 2, 2]
def w16rb_27 : List ℤ := [785860389245026305, 26566599934738433, 1033963198465, 46843, 2, 2, 2, 2]
def w16rb_28 : List ℤ := [785860391392509953, 26664561696309249, 1049262733313, 48413, 2, 2, 2, 2]
def w16rb_29 : List ℤ := [785860389245026305, 26762430981865473, 1064716734465, 50028, 2, 2, 2, 2]
def w16rb_30 : List ℤ := [785860389245026305, 26860207724298241, 1080325943297, 51690, 2, 2, 2, 2]
def w16rb_31 : List ℤ := [785860391392509953, 26957891722280961, 1096091097089, 53398, 2, 2, 2, 2]
def w16rb_32 : List ℤ := [785860391392509953, 27055482975813633, 1112012939265, 55155, 2, 2, 2, 2]
def w16rb_33 : List ℤ := [785860391392509953, 27152981350678529, 1128092192769, 56962, 2, 2, 2, 2]
def w16rb_34 : List ℤ := [785860389245026305, 27250386712657921, 1144329601025, 58819, 2, 2, 2, 2]
def w16rb_35 : List ℤ := [785860391392509953, 27347698994642945, 1160725889025, 60728, 2, 2, 2, 2]
def w16rb_36 : List ℤ := [785860389245026305, 27444918196633601, 1177281787905, 62689, 2, 2, 2, 2]
def w16rb_37 : List ℤ := [785860391392509953, 27542044184412161, 1193998024705, 64705, 2, 2, 2, 2]
def w16rb_38 : List ℤ := [785860391392509953, 27639076823760897, 1210875324417, 66777, 2, 2, 2, 2]
def w16rb_39 : List ℤ := [785860391392509953, 27736016181788673, 1227914403841, 68905, 2, 2, 2, 2]
def w16rb_40 : List ℤ := [785860391392509953, 27832862124277761, 1245115987969, 71091, 2, 2, 2, 2]
def w16rb_41 : List ℤ := [785860389245026305, 27929614584119297, 1262480793601, 73336, 2, 2, 2, 2]
def w16rb_42 : List ℤ := [785860389245026305, 28026273359986689, 1280009535489, 75642, 2, 2, 2, 2]
def w16rb_43 : List ℤ := [785860389245026305, 28122838653206529, 1297702926337, 78009, 2, 2, 2, 2]
def w16rb_44 : List ℤ := [785860391392509953, 28219310329561089, 1315561674753, 80440, 2, 2, 2, 2]
def w16rb_45 : List ℤ := [785860391392509953, 28315688187723777, 1333586495489, 82935, 2, 2, 2, 2]
def w16rb_46 : List ℤ := [785860389245026305, 28411972361912321, 1351778084865, 85497, 2, 2, 2, 2]
def w16rb_47 : List ℤ := [785860391392509953, 28508162785017857, 1370137155585, 88126, 2, 2, 2, 2]
def w16rb_48 : List ℤ := [785860389245026305, 28604259322822657, 1388664408065, 90824, 2, 2, 2, 2]
def w16rb_49 : List ℤ := [785860389245026305, 28700262042435585, 1407360538625, 93592, 2, 2, 2, 2]
def w16rb_50 : List ℤ := [785860389245026305, 28796170809638913, 1426226243585, 96433, 2, 2, 2, 2]
def w16rb_51 : List ℤ := [785860389245026305, 28891985624432641, 1445262221313, 99346, 2, 2, 2, 2]
def w16rb_52 : List ℤ := [785860391392509953, 28987706486816769, 1464469166081, 102335, 2, 2, 2, 2]
def w16rb_53 : List ℤ := [785860391392509953, 29083333396791297, 1483847757825, 105400, 2, 2, 2, 2]
def w16rb_54 : List ℤ := [785860389245026305, 29178866287247361, 1503398694913, 108544, 2, 2, 2, 2]
def w16rb_55 : List ℤ := [785860391392509953, 29274305091076097, 1523122655233, 111768, 2, 2, 2, 2]
def w16rb_56 : List ℤ := [785860389245026305, 29369649942495233, 1543020326913, 115073, 2, 2, 2, 2]
def w16rb_57 : List ℤ := [785860389245026305, 29464900640178177, 1563092389889, 118461, 2, 2, 2, 2]
def w16rb_58 : List ℤ := [785860389245026305, 29560057318342657, 1583339520001, 121934, 2, 2, 2, 2]
def w16rb_59 : List ℤ := [785860391392509953, 29655119842770945, 1603762393089, 125493, 2, 2, 2, 2]
def w16rb_60 : List ℤ := [785860389245026305, 29750088347680769, 1624361684993, 129142, 2, 2, 2, 2]
def w16rb_61 : List ℤ := [785860389245026305, 29844962765963265, 1645138063361, 132880, 2, 2, 2, 2]
def w16rb_62 : List ℤ := [785860389245026305, 29939742963400705, 1666092199937, 136710, 2, 2, 2, 2]
def w16rb_63 : List ℤ := [785860389245026305, 30034429141319681, 1687224762369, 140634, 2, 2, 2, 2]
def w16rb_64 : List ℤ := [785860391392509953, 30129021299720193, 1708536414209, 144654, 2, 2, 2, 2]
def w16rb_65 : List ℤ := [785860391392509953, 30223519237275649, 1730027810817, 148772, 2, 2, 2, 2]
def w16rb_66 : List ℤ := [785860391392509953, 30317923155312641, 1751699615745, 152989, 2, 2, 2, 2]
def w16rb_67 : List ℤ := [785860389245026305, 30412232986722305, 1773552488449, 157308, 2, 2, 2, 2]
def w16rb_68 : List ℤ := [785860391392509953, 30506448731504641, 1795587084289, 161731, 2, 2, 2, 2]
def w16rb_69 : List ℤ := [785860391392509953, 30600570523877377, 1817804042241, 166259, 2, 2, 2, 2]
def w16rb_70 : List ℤ := [785860391392509953, 30694598162513921, 1840204025857, 170894, 2, 2, 2, 0]
def w16rb_71 : List ℤ := [785860391392509953, 30788531848740865, 1862787674113, 175639, 2, 2, 0, 0]
def w16rb_72 : List ℤ := [785860389245026305, 30882371515449345, 1885555638273, 180497, 2, 0, 0, 0]
def w16rb_73 : List ℤ := [785860391392509953, 30976117229748225, 1908508553217, 185468, 0, 0, 0, 0]
def w16rb_74 : List ℤ := [785860391392509953, 31069768991637505, 1931647066113, 0, 0, 0, 0, 0]
def w16rb_75 : List ℤ := [785860391392509953, 31163326801117185, 0, 0, 0, 0, 0, 0]
def w16rb_76 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w16rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16rb_0) (.leaf w16rb_64)) (.leaf w16rb_32)) (.node (.leaf w16rb_16) (.leaf w16rb_48))) (.node (.node (.node (.leaf w16rb_8) (.leaf w16rb_72)) (.leaf w16rb_40)) (.node (.leaf w16rb_24) (.leaf w16rb_56)))) (.node (.node (.node (.node (.leaf w16rb_4) (.leaf w16rb_68)) (.leaf w16rb_36)) (.node (.leaf w16rb_20) (.leaf w16rb_52))) (.node (.node (.node (.leaf w16rb_12) (.leaf w16rb_76)) (.leaf w16rb_44)) (.node (.leaf w16rb_28) (.leaf w16rb_60))))) (.node (.node (.node (.node (.node (.leaf w16rb_2) (.leaf w16rb_66)) (.leaf w16rb_34)) (.node (.leaf w16rb_18) (.leaf w16rb_50))) (.node (.node (.node (.leaf w16rb_10) (.leaf w16rb_74)) (.leaf w16rb_42)) (.node (.leaf w16rb_26) (.leaf w16rb_58)))) (.node (.node (.node (.node (.leaf w16rb_6) (.leaf w16rb_70)) (.leaf w16rb_38)) (.node (.leaf w16rb_22) (.leaf w16rb_54))) (.node (.node (.leaf w16rb_14) (.leaf w16rb_46)) (.node (.leaf w16rb_30) (.leaf w16rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16rb_1) (.leaf w16rb_65)) (.leaf w16rb_33)) (.node (.leaf w16rb_17) (.leaf w16rb_49))) (.node (.node (.node (.leaf w16rb_9) (.leaf w16rb_73)) (.leaf w16rb_41)) (.node (.leaf w16rb_25) (.leaf w16rb_57)))) (.node (.node (.node (.node (.leaf w16rb_5) (.leaf w16rb_69)) (.leaf w16rb_37)) (.node (.leaf w16rb_21) (.leaf w16rb_53))) (.node (.node (.leaf w16rb_13) (.leaf w16rb_45)) (.node (.leaf w16rb_29) (.leaf w16rb_61))))) (.node (.node (.node (.node (.node (.leaf w16rb_3) (.leaf w16rb_67)) (.leaf w16rb_35)) (.node (.leaf w16rb_19) (.leaf w16rb_51))) (.node (.node (.node (.leaf w16rb_11) (.leaf w16rb_75)) (.leaf w16rb_43)) (.node (.leaf w16rb_27) (.leaf w16rb_59)))) (.node (.node (.node (.node (.leaf w16rb_7) (.leaf w16rb_71)) (.leaf w16rb_39)) (.node (.leaf w16rb_23) (.leaf w16rb_55))) (.node (.node (.leaf w16rb_15) (.leaf w16rb_47)) (.node (.leaf w16rb_31) (.leaf w16rb_63))))))
def w16cc_0 : List ℤ := [276249743442061]
def w16cc_1 : List ℤ := [164994419406718, 4206667402929]
def w16cc_2 : List ℤ := [275334770829033, 325754251282, 93894277]
def w16cc_3 : List ℤ := [202915376645845, 2999242858037, 417104548, 0]
def w16cc_4 : List ℤ := [245627985817433, 61893943960, 142507519, 4, 0]
def w16cc_5 : List ℤ := [248032172809949, 1494578475860, 281367941, 0, 0, 0]
def w16cc_6 : List ℤ := [262498838109251, 1452505376259, 240766170, 2, 0, 0, 0]
def w16cc_7 : List ℤ := [109687134147631, 857697042287, 270280620, 1, 0, 0, 0, 0]
def w16cc_8 : List ℤ := [111344973579219, 33323285257194, 53652261, 1, 0, 0, 0, 0]
def w16cc_9 : List ℤ := [3371052258742, 31581730738340, 204175959, 18, 0, 0, 0, 0]
def w16cc_10 : List ℤ := [164380579723735, 334575037431, 24643860, 21, 0, 0, 0, 0]
def w16cc_11 : List ℤ := [207882881605926, 7171050100398, 12478514106, 0, 0, 0, 0, 0]
def w16cc_12 : List ℤ := [221727675021247, 3474879422063, 283864390, 502, 0, 0, 0, 0]
def w16cc_13 : List ℤ := [224074513624366, 5212881790941, 257348764, 5, 0, 0, 0, 0]
def w16cc_14 : List ℤ := [270120666796334, 779969059559, 250823695, 6, 0, 0, 0, 0]
def w16cc_15 : List ℤ := [276277593006800, 474009956028, 359815849, 1, 0, 0, 0, 0]
def w16cc_16 : List ℤ := [182120321141977, 3915738409018, 316537736, 1, 0, 0, 0, 0]
def w16cc_17 : List ℤ := [275784537793662, 584959802744, 143273788, 5, 0, 0, 0, 0]
def w16cc_18 : List ℤ := [60029424599616, 239416774007, 482722001, 0, 0, 0, 0, 0]
def w16cc_19 : List ℤ := [194415424405082, 40231648281977, 26317507, 0, 0, 0, 0, 0]
def w16cc_20 : List ℤ := [137643994215471, 12542751619727, 807515656, 11, 0, 0, 0, 0]
def w16cc_21 : List ℤ := [271343833089145, 1282754020206, 131970327, 54, 0, 0, 0, 0]
def w16cc_22 : List ℤ := [80783768857890, 8445733599582, 658445660, 1, 0, 0, 0, 0]
def w16cc_23 : List ℤ := [167762749719530, 11860870978, 41934048, 24, 0, 0, 0, 0]
def w16cc_24 : List ℤ := [74572049721526, 7306099392128, 467394047, 0, 0, 0, 0, 0]
def w16cc_25 : List ℤ := [102022099025946, 57236203484734, 62242507, 23, 0, 0, 0, 0]
def w16cc_26 : List ℤ := [191621426188692, 21530410592, 279509259, 40, 0, 0, 0, 0]
def w16cc_27 : List ℤ := [274190495059531, 5766917344797, 494393952, 0, 0, 0, 0, 0]
def w16cc_28 : List ℤ := [221184628763310, 2617922102005, 528178953, 18, 0, 0, 0, 0]
def w16cc_29 : List ℤ := [97322392081598, 9696549579684, 248712170, 6, 0, 0, 0, 0]
def w16cc_30 : List ℤ := [123860151185555, 4026202388, 75066024, 14, 0, 0, 0, 0]
def w16cc_31 : List ℤ := [215060159745794, 14842327935313, 252447802, 0, 0, 0, 0, 0]
def w16cc_32 : List ℤ := [176121598417625, 3410288173361, 546527792, 35, 0, 0, 0, 0]
def w16cc_33 : List ℤ := [186385209025279, 12774367240861, 219249459, 11, 0, 0, 0, 0]
def w16cc_34 : List ℤ := [110809785959315, 10854299045248, 303722361, 21, 0, 0, 0, 0]
def w16cc_35 : List ℤ := [244437784309876, 115612498604, 117628372, 23, 0, 0, 0, 0]
def w16cc_36 : List ℤ := [249849427739147, 3457885877821, 821695833, 0, 0, 0, 0, 0]
def w16cc_37 : List ℤ := [218009642483739, 84322732383, 394763548, 16, 0, 0, 0, 0]
def w16cc_38 : List ℤ := [252668886682445, 3415344823003, 301608601, 0, 0, 0, 0, 0]
def w16cc_39 : List ℤ := [267233340615350, 1633503165999, 464426226, 7, 0, 0, 0, 0]
def w16cc_40 : List ℤ := [259712414627105, 967057699781, 452611283, 4, 0, 0, 0, 0]
def w16cc_41 : List ℤ := [108940627720197, 9420804372191, 410713943, 2, 0, 0, 0, 0]
def w16cc_42 : List ℤ := [112330103952835, 18939755123656, 90487701, 23, 0, 0, 0, 0]
def w16cc_43 : List ℤ := [33276592147191, 2202435990, 233824465, 20, 0, 0, 0, 0]
def w16cc_44 : List ℤ := [166275733996308, 84502855873010, 57077656, 0, 0, 0, 0, 0]
def w16cc_45 : List ℤ := [239537968664003, 10347391149693, 1864772023, 67, 0, 0, 0, 0]
def w16cc_46 : List ℤ := [246923017434943, 1932457996541, 607970456, 143, 0, 0, 0, 0]
def w16cc_47 : List ℤ := [241521921663974, 110600469381, 452500699, 8, 0, 0, 0, 0]
def w16cc_48 : List ℤ := [81927347578535, 12538316084918, 425745363, 0, 0, 0, 0, 0]
def w16cc_49 : List ℤ := [238286485224696, 139255524647, 70305732, 37, 0, 0, 0, 0]
def w16cc_50 : List ℤ := [261324708846631, 3632920947594, 1284764995, 0, 0, 0, 0, 0]
def w16cc_51 : List ℤ := [80446977909508, 111116258695, 535041843, 33, 0, 0, 0, 0]
def w16cc_52 : List ℤ := [252928717296050, 32181197603262, 64531837, 0, 0, 0, 0, 0]
def w16cc_53 : List ℤ := [248482006246167, 3439917628865, 1550127964, 33, 0, 0, 0, 0]
def w16cc_54 : List ℤ := [76537513179060, 10617787086172, 476341067, 37, 0, 0, 0, 0]
def w16cc_55 : List ℤ := [248936671967127, 5921538909388, 67179818, 37, 0, 0, 0, 0]
def w16cc_56 : List ℤ := [111643513385461, 71948048169, 1622268769, 7, 0, 0, 0, 0]
def w16cc_57 : List ℤ := [268499547112383, 20404219336956, 118937922, 1, 0, 0, 0, 0]
def w16cc_58 : List ℤ := [250512895701427, 984275372118, 1324763133, 35, 0, 0, 0, 0]
def w16cc_59 : List ℤ := [210427261862718, 5404186545430, 485624904, 9, 0, 0, 0, 0]
def w16cc_60 : List ℤ := [245417886937006, 99149316786, 379753662, 20, 0, 0, 0, 0]
def w16cc_61 : List ℤ := [259448008933781, 3654123448931, 611237031, 0, 0, 0, 0, 0]
def w16cc_62 : List ℤ := [48651010526834, 11373407393304, 591382232, 18, 0, 0, 0, 0]
def w16cc_63 : List ℤ := [67933187689626, 659692430, 43259663, 52, 0, 0, 0, 0]
def w16cc_64 : List ℤ := [203758090955368, 41494918112686, 324433659, 0, 0, 0, 0, 0]
def w16cc_65 : List ℤ := [276297903339732, 5449812326049, 1454890026, 264, 0, 0, 0, 0]
def w16cc_66 : List ℤ := [274277883525829, 646538095575, 845271301, 77, 0, 0, 0, 0]
def w16cc_67 : List ℤ := [45553402309751, 11738337825332, 621863932, 4, 0, 0, 0, 0]
def w16cc_68 : List ℤ := [266432527408141, 6294087605376, 41277148, 57, 0, 0, 0, 0]
def w16cc_69 : List ℤ := [205948721446798, 178472192119, 3661757144, 5, 0, 0, 0, 0]
def w16cc_70 : List ℤ := [249665222384974, 5033246706709, 387707380, 5, 0, 0, 0, 0]
def w16cc_71 : List ℤ := [257399655861044, 3549387447864, 731875593, 21, 0, 0, 0, 0]
def w16cc_72 : List ℤ := [40648422756582, 109136447582, 648696355, 23, 0, 0, 0, 0]
def w16cc_73 : List ℤ := [115576673367147, 117709948636414, 41375373, 1, 0, 0, 0, 0]
def w16cc_74 : List ℤ := [184623123051847, 11477593049587, 1778036164, 106, 0, 0, 0, 0]
def w16cc_75 : List ℤ := [165639177726620, 8698010617191, 780107535, 190, 0, 0, 0, 0]
def w16cc_76 : List ℤ := [222365053027134, 57263359712, 404956598, 83, 0, 0, 0, 0]
def w16ccT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16cc_0) (.leaf w16cc_64)) (.leaf w16cc_32)) (.node (.leaf w16cc_16) (.leaf w16cc_48))) (.node (.node (.node (.leaf w16cc_8) (.leaf w16cc_72)) (.leaf w16cc_40)) (.node (.leaf w16cc_24) (.leaf w16cc_56)))) (.node (.node (.node (.node (.leaf w16cc_4) (.leaf w16cc_68)) (.leaf w16cc_36)) (.node (.leaf w16cc_20) (.leaf w16cc_52))) (.node (.node (.node (.leaf w16cc_12) (.leaf w16cc_76)) (.leaf w16cc_44)) (.node (.leaf w16cc_28) (.leaf w16cc_60))))) (.node (.node (.node (.node (.node (.leaf w16cc_2) (.leaf w16cc_66)) (.leaf w16cc_34)) (.node (.leaf w16cc_18) (.leaf w16cc_50))) (.node (.node (.node (.leaf w16cc_10) (.leaf w16cc_74)) (.leaf w16cc_42)) (.node (.leaf w16cc_26) (.leaf w16cc_58)))) (.node (.node (.node (.node (.leaf w16cc_6) (.leaf w16cc_70)) (.leaf w16cc_38)) (.node (.leaf w16cc_22) (.leaf w16cc_54))) (.node (.node (.leaf w16cc_14) (.leaf w16cc_46)) (.node (.leaf w16cc_30) (.leaf w16cc_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16cc_1) (.leaf w16cc_65)) (.leaf w16cc_33)) (.node (.leaf w16cc_17) (.leaf w16cc_49))) (.node (.node (.node (.leaf w16cc_9) (.leaf w16cc_73)) (.leaf w16cc_41)) (.node (.leaf w16cc_25) (.leaf w16cc_57)))) (.node (.node (.node (.node (.leaf w16cc_5) (.leaf w16cc_69)) (.leaf w16cc_37)) (.node (.leaf w16cc_21) (.leaf w16cc_53))) (.node (.node (.leaf w16cc_13) (.leaf w16cc_45)) (.node (.leaf w16cc_29) (.leaf w16cc_61))))) (.node (.node (.node (.node (.node (.leaf w16cc_3) (.leaf w16cc_67)) (.leaf w16cc_35)) (.node (.leaf w16cc_19) (.leaf w16cc_51))) (.node (.node (.node (.leaf w16cc_11) (.leaf w16cc_75)) (.leaf w16cc_43)) (.node (.leaf w16cc_27) (.leaf w16cc_59)))) (.node (.node (.node (.node (.leaf w16cc_7) (.leaf w16cc_71)) (.leaf w16cc_39)) (.node (.leaf w16cc_23) (.leaf w16cc_55))) (.node (.node (.leaf w16cc_15) (.leaf w16cc_47)) (.node (.leaf w16cc_31) (.leaf w16cc_63))))))
def w16far_0 : List ℤ := [138]
def w16far_1 : List ℤ := [136]
def w16far_2 : List ℤ := [134]
def w16far_3 : List ℤ := [132]
def w16far_4 : List ℤ := [130]
def w16far_5 : List ℤ := [128]
def w16far_6 : List ℤ := [126]
def w16far_7 : List ℤ := [124]
def w16far_8 : List ℤ := [124]
def w16far_9 : List ℤ := [124]
def w16far_10 : List ℤ := [124]
def w16far_11 : List ℤ := [124]
def w16far_12 : List ℤ := [124]
def w16far_13 : List ℤ := [124]
def w16far_14 : List ℤ := [124]
def w16far_15 : List ℤ := [124]
def w16far_16 : List ℤ := [124]
def w16far_17 : List ℤ := [124]
def w16far_18 : List ℤ := [124]
def w16far_19 : List ℤ := [124]
def w16far_20 : List ℤ := [124]
def w16far_21 : List ℤ := [124]
def w16far_22 : List ℤ := [124]
def w16far_23 : List ℤ := [124]
def w16far_24 : List ℤ := [124]
def w16far_25 : List ℤ := [124]
def w16far_26 : List ℤ := [124]
def w16far_27 : List ℤ := [124]
def w16far_28 : List ℤ := [124]
def w16far_29 : List ℤ := [124]
def w16far_30 : List ℤ := [124]
def w16far_31 : List ℤ := [124]
def w16far_32 : List ℤ := [124]
def w16far_33 : List ℤ := [124]
def w16far_34 : List ℤ := [124]
def w16far_35 : List ℤ := [124]
def w16far_36 : List ℤ := [124]
def w16far_37 : List ℤ := [124]
def w16far_38 : List ℤ := [124]
def w16far_39 : List ℤ := [124]
def w16far_40 : List ℤ := [124]
def w16far_41 : List ℤ := [124]
def w16far_42 : List ℤ := [124]
def w16far_43 : List ℤ := [124]
def w16far_44 : List ℤ := [124]
def w16far_45 : List ℤ := [124]
def w16far_46 : List ℤ := [124]
def w16far_47 : List ℤ := [124]
def w16far_48 : List ℤ := [124]
def w16far_49 : List ℤ := [124]
def w16far_50 : List ℤ := [124]
def w16far_51 : List ℤ := [124]
def w16far_52 : List ℤ := [124]
def w16far_53 : List ℤ := [124]
def w16far_54 : List ℤ := [124]
def w16far_55 : List ℤ := [124]
def w16far_56 : List ℤ := [124]
def w16far_57 : List ℤ := [124]
def w16far_58 : List ℤ := [124]
def w16far_59 : List ℤ := [124]
def w16far_60 : List ℤ := [124]
def w16far_61 : List ℤ := [124]
def w16far_62 : List ℤ := [124]
def w16far_63 : List ℤ := [124]
def w16far_64 : List ℤ := [124]
def w16far_65 : List ℤ := [124]
def w16far_66 : List ℤ := [124]
def w16far_67 : List ℤ := [124]
def w16far_68 : List ℤ := [124]
def w16far_69 : List ℤ := [124]
def w16far_70 : List ℤ := [126]
def w16far_71 : List ℤ := [128]
def w16far_72 : List ℤ := [130]
def w16far_73 : List ℤ := [132]
def w16far_74 : List ℤ := [134]
def w16far_75 : List ℤ := [136]
def w16far_76 : List ℤ := [138]
def w16farT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w16far_0) (.leaf w16far_64)) (.leaf w16far_32)) (.node (.leaf w16far_16) (.leaf w16far_48))) (.node (.node (.node (.leaf w16far_8) (.leaf w16far_72)) (.leaf w16far_40)) (.node (.leaf w16far_24) (.leaf w16far_56)))) (.node (.node (.node (.node (.leaf w16far_4) (.leaf w16far_68)) (.leaf w16far_36)) (.node (.leaf w16far_20) (.leaf w16far_52))) (.node (.node (.node (.leaf w16far_12) (.leaf w16far_76)) (.leaf w16far_44)) (.node (.leaf w16far_28) (.leaf w16far_60))))) (.node (.node (.node (.node (.node (.leaf w16far_2) (.leaf w16far_66)) (.leaf w16far_34)) (.node (.leaf w16far_18) (.leaf w16far_50))) (.node (.node (.node (.leaf w16far_10) (.leaf w16far_74)) (.leaf w16far_42)) (.node (.leaf w16far_26) (.leaf w16far_58)))) (.node (.node (.node (.node (.leaf w16far_6) (.leaf w16far_70)) (.leaf w16far_38)) (.node (.leaf w16far_22) (.leaf w16far_54))) (.node (.node (.leaf w16far_14) (.leaf w16far_46)) (.node (.leaf w16far_30) (.leaf w16far_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w16far_1) (.leaf w16far_65)) (.leaf w16far_33)) (.node (.leaf w16far_17) (.leaf w16far_49))) (.node (.node (.node (.leaf w16far_9) (.leaf w16far_73)) (.leaf w16far_41)) (.node (.leaf w16far_25) (.leaf w16far_57)))) (.node (.node (.node (.node (.leaf w16far_5) (.leaf w16far_69)) (.leaf w16far_37)) (.node (.leaf w16far_21) (.leaf w16far_53))) (.node (.node (.leaf w16far_13) (.leaf w16far_45)) (.node (.leaf w16far_29) (.leaf w16far_61))))) (.node (.node (.node (.node (.node (.leaf w16far_3) (.leaf w16far_67)) (.leaf w16far_35)) (.node (.leaf w16far_19) (.leaf w16far_51))) (.node (.node (.node (.leaf w16far_11) (.leaf w16far_75)) (.leaf w16far_43)) (.node (.leaf w16far_27) (.leaf w16far_59)))) (.node (.node (.node (.node (.leaf w16far_7) (.leaf w16far_71)) (.leaf w16far_39)) (.node (.leaf w16far_23) (.leaf w16far_55))) (.node (.node (.leaf w16far_15) (.leaf w16far_47)) (.node (.leaf w16far_31) (.leaf w16far_63))))))
def w16Sigma : ℤ := 69573378774501809464289
def w16Mu : ℤ := 15778662162374820561901
def w16C (k i : ℕ) : ℤ := w16ccT.get2 i (i - k)
def w16Wt : List ℕ := [181, 181, 181, 181, 181, 181, 181, 181, 181, 256, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181]
def w16wt (i : ℕ) : ℕ := w16Wt.getD i 1
theorem w16_check : gramBandCheck 77 (64 + 2 * 8) 48 8 8 (scaleBand w16wt w16mbT.get2)
    (scaleBand w16wt w16rbT.get2) (scaleFar w16wt 256 (fun i => w16farT.get2 i 0)) w16Sigma w16C w16Mu = true := by decide +kernel
theorem w16_wt : ∀ i < 77, 0 < w16wt i ∧ w16wt i ≤ 256 := by decide +kernel
theorem w16_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 77, ∀ j < 77, near 8 i j → |W i j - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 77, ∑ j ∈ (range 77).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w16farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 77, x i ^ 2 ≤ qform 77 W x :=
  gramBand_scaled w16wt 256 (fun i hi => (w16_wt i hi).1) (fun i hi => (w16_wt i hi).2) (by decide)
    (by decide) (by decide) w16_check W hWs hnear hfar x

def w17mb_0 : List ℤ := [10062139369248825339, 74501213095953598, 95875026651366, 1589214, 0, 0, 0, 0]
def w17mb_1 : List ℤ := [36746959864278761358, 231361067097424750, 86379407939994, 1664235, 0, 0, 0, 0]
def w17mb_2 : List ℤ := [32705004358164386331, 236955387804820391, 83253121407584, 135177, 0, 0, 0, 0]
def w17mb_3 : List ℤ := [31150842967177651887, 18699697613800195, 75639700173837, 2291855, 0, 0, 0, 0]
def w17mb_4 : List ℤ := [28016339845653861422, 309066258336545827, 76284912484304, 2348133, 0, 0, 0, 0]
def w17mb_5 : List ℤ := [27928697118973654911, 309358285223725227, 64188905094254, 4333712, 0, 0, 0, 0]
def w17mb_6 : List ℤ := [23235237832881581380, 559136779430245590, 99520538942937, 0, 0, 0, 0, 0]
def w17mb_7 : List ℤ := [35561261582903817806, 102250403326884593, 0, 0, 0, 0, 0, 0]
def w17mb_8 : List ℤ := [45559461538322936581, 0, 0, 0, 0, 0, 0, 0]
def w17mbT : RowTree := .node (.node (.node (.node (.leaf w17mb_0) (.leaf w17mb_8)) (.leaf w17mb_4)) (.node (.leaf w17mb_2) (.leaf w17mb_6))) (.node (.node (.leaf w17mb_1) (.leaf w17mb_5)) (.node (.leaf w17mb_3) (.leaf w17mb_7)))
def w17rb_0 : List ℤ := [785860389245026305, 31536619454464001, 2050145742849, 217813, 2, 2, 2, 2]
def w17rb_1 : List ℤ := [785860389245026305, 31629708105875457, 2074411118593, 223644, 2, 2, 2, 2]
def w17rb_2 : List ℤ := [785860389245026305, 31722703006203905, 2098866491393, 229609, 2, 2, 2, 0]
def w17rb_3 : List ℤ := [785860391392509953, 31815604289667073, 2123512487937, 235707, 2, 2, 0, 0]
def w17rb_4 : List ℤ := [785860389245026305, 31908411889156097, 2148349730817, 241943, 2, 0, 0, 0]
def w17rb_5 : List ℤ := [785860391392509953, 32001125871779841, 2173378826241, 248319, 0, 0, 0, 0]
def w17rb_6 : List ℤ := [785860391392509953, 32093746304647169, 2198600388609, 0, 0, 0, 0, 0]
def w17rb_7 : List ℤ := [785860391392509953, 32186273187758081, 0, 0, 0, 0, 0, 0]
def w17rb_8 : List ℤ := [785860391392509953, 0, 0, 0, 0, 0, 0, 0]
def w17rbT : RowTree := .node (.node (.node (.node (.leaf w17rb_0) (.leaf w17rb_8)) (.leaf w17rb_4)) (.node (.leaf w17rb_2) (.leaf w17rb_6))) (.node (.node (.leaf w17rb_1) (.leaf w17rb_5)) (.node (.leaf w17rb_3) (.leaf w17rb_7)))
def w17cc_0 : List ℤ := [19970330282432]
def w17cc_1 : List ℤ := [193831446714302, 11328608477272]
def w17cc_2 : List ℤ := [170416769577373, 2561879525156, 14578697373]
def w17cc_3 : List ℤ := [160319387833018, 2985308704671, 956804171, 242]
def w17cc_4 : List ℤ := [137771188629999, 250410044851, 1048878727, 18, 0]
def w17cc_5 : List ℤ := [137000711891511, 4816483795345, 1012979912, 2, 0, 0]
def w17cc_6 : List ℤ := [93228308281473, 4848107758278, 1188823352, 31, 0, 0, 0]
def w17cc_7 : List ℤ := [187117873176480, 12876729513872, 1005944971, 37, 0, 0, 0, 0]
def w17cc_8 : List ℤ := [238144541689668, 1173082214093, 2291933409, 68, 0, 0, 0, 0]
def w17ccT : RowTree := .node (.node (.node (.node (.leaf w17cc_0) (.leaf w17cc_8)) (.leaf w17cc_4)) (.node (.leaf w17cc_2) (.leaf w17cc_6))) (.node (.node (.leaf w17cc_1) (.leaf w17cc_5)) (.node (.leaf w17cc_3) (.leaf w17cc_7)))
def w17far_0 : List ℤ := [2]
def w17far_1 : List ℤ := [0]
def w17far_2 : List ℤ := [0]
def w17far_3 : List ℤ := [0]
def w17far_4 : List ℤ := [0]
def w17far_5 : List ℤ := [0]
def w17far_6 : List ℤ := [0]
def w17far_7 : List ℤ := [0]
def w17far_8 : List ℤ := [2]
def w17farT : RowTree := .node (.node (.node (.node (.leaf w17far_0) (.leaf w17far_8)) (.leaf w17far_4)) (.node (.leaf w17far_2) (.leaf w17far_6))) (.node (.node (.leaf w17far_1) (.leaf w17far_5)) (.node (.leaf w17far_3) (.leaf w17far_7)))
def w17Sigma : ℤ := 653346945604375503654615
def w17Mu : ℤ := 600383423340202931735145
def w17C (k i : ℕ) : ℤ := w17ccT.get2 i (i - k)
def w17Wt : List ℕ := [256, 181, 181, 181, 181, 181, 181, 181, 181]
def w17wt (i : ℕ) : ℕ := w17Wt.getD i 1
theorem w17_check : gramBandCheck 9 (64 + 2 * 8) 48 8 8 (scaleBand w17wt w17mbT.get2)
    (scaleBand w17wt w17rbT.get2) (scaleFar w17wt 256 (fun i => w17farT.get2 i 0)) w17Sigma w17C w17Mu = true := by decide +kernel
theorem w17_wt : ∀ i < 9, 0 < w17wt i ∧ w17wt i ≤ 256 := by decide +kernel
theorem w17_form (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < 9, ∀ j < 9, near 8 i j → |W i j - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hfar : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |W i j| ≤ ((fun i => w17farT.get2 i 0) i : ℝ) / 2 ^ 64)
    (x : ℕ → ℝ) :
    (w17Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2 * ∑ i ∈ range 9, x i ^ 2 ≤ qform 9 W x :=
  gramBand_scaled w17wt 256 (fun i hi => (w17_wt i hi).1) (fun i hi => (w17_wt i hi).2) (by decide)
    (by decide) (by decide) w17_check W hWs hnear hfar x

def w18mb_0 : List ℤ := [39133144090108699446, 109404705583205354, 104093398921790, 1822537, 0, 0, 0, 0]
def w18mb_1 : List ℤ := [35156719628750153471, 205165301973425744, 110378472103983, 2589815, 0, 0, 0, 0]
def w18mb_2 : List ℤ := [36846623250635270299, 286084770186032152, 94960548361600, 806563, 0, 0, 0, 0]
def w18mb_3 : List ℤ := [31327652554852472634, 87232807158080483, 112901118875293, 6386160, 0, 0, 0, 0]
def w18mb_4 : List ℤ := [36853065832602981951, 674517617575718307, 58013016211413, 1310123, 0, 0, 0, 0]
def w18mb_5 : List ℤ := [18703724747712442777, 135663281663733647, 110353946108516, 290658, 0, 0, 0, 0]
def w18mb_6 : List ℤ := [35219389984195804133, 29119725421961018, 18025058512493, 13383393, 0, 0, 0, 0]
def w18mb_7 : List ℤ := [5703387421676008627, 1317986603557004653, 72569823149417, 5430167, 0, 0, 0, 0]
def w18mb_8 : List ℤ := [22685839981216310159, 522300171163454354, 115511093102343, 17875615, 0, 0, 0, 0]
def w18mb_9 : List ℤ := [35694295049223867356, 1686814571731126531, 8279653979868, 2334332, 0, 0, 0, 0]
def w18mb_10 : List ℤ := [2523214274928994909, 216458520460300477, 106644714547467, 2537894, 0, 0, 0, 0]
def w18mb_11 : List ℤ := [32210323432285192117, 230097708990799061, 108227241666202, 186248, 0, 0, 0, 0]
def w18mb_12 : List ℤ := [32335693974075939397, 16358996953595940, 6452505695175, 20233873, 0, 0, 0, 0]
def w18mb_13 : List ℤ := [1913176234359238649, 1751096707826842206, 120921824525759, 2855961, 0, 0, 0, 0]
def w18mb_14 : List ℤ := [35358245011458543428, 242620358936850137, 111495552965499, 224817, 0, 0, 0, 0]
def w18mb_15 : List ℤ := [32252595278795414702, 18544016246707836, 68332649084793, 8135724, 0, 0, 0, 0]
def w18mb_16 : List ℤ := [19590761285242370892, 658486259950584127, 137065572715112, 21165375, 0, 0, 0, 0]
def w18mb_17 : List ℤ := [38846430002163520878, 1679826097196140022, 3469474407558, 2537410, 0, 0, 0, 0]
def w18mb_18 : List ℤ := [969819856976385254, 198154911582250377, 119801763184778, 265154, 0, 0, 0, 0]
def w18mb_19 : List ℤ := [33214154547174941694, 20061003882485928, 4917272050461, 22141229, 0, 0, 0, 0]
def w18mb_20 : List ℤ := [1353287735400074500, 1651022048243129788, 139937048064707, 1877104, 0, 0, 0, 0]
def w18mb_21 : List ℤ := [38010127151580486523, 136586033497292149, 122689382192305, 9694580, 0, 0, 0, 0]
def w18mb_22 : List ℤ := [32992122218704822921, 693764576133468069, 89049180156247, 14138967, 0, 0, 0, 0]
def w18mb_23 : List ℤ := [23662983689728252702, 992008665656745748, 45596485121674, 602034, 0, 0, 0, 0]
def w18mb_24 : List ℤ := [11984086619620482884, 41513419875220124, 138281144019842, 2111677, 0, 0, 0, 0]
def w18mb_25 : List ℤ := [36034211591217275671, 141406511625419449, 127635108839631, 5946788, 0, 0, 0, 0]
def w18mb_26 : List ℤ := [32927560418499570607, 391237211466631180, 134200309933340, 405149, 0, 0, 0, 0]
def w18mb_27 : List ℤ := [34236859820617159262, 25968846599155696, 19608715529097, 25377859, 0, 0, 0, 0]
def w18mb_28 : List ℤ := [4963718250447118372, 1602271715255477492, 143760076982725, 2486562, 0, 0, 0, 0]
def w18mb_29 : List ℤ := [35936573579735916715, 154258883117756801, 146226349960653, 6500405, 0, 0, 0, 0]
def w18mb_30 : List ℤ := [36187547861176215160, 395271931869773345, 120227177656713, 27817279, 0, 0, 0, 0]
def w18mb_31 : List ℤ := [29441549335164024498, 1653793855478472297, 9589340649391, 965, 0, 0, 0, 0]
def w18mb_32 : List ℤ := [2320555836735685800, 56502992083303, 19825748199250, 26263041, 0, 0, 0, 0]
def w18mb_33 : List ℤ := [4770722961527452552, 1498055701462482446, 60734309664617, 17329295, 0, 0, 0, 0]
def w18mb_34 : List ℤ := [14457601239722762022, 968030877365900208, 154965847425028, 18070131, 0, 0, 0, 0]
def w18mb_35 : List ℤ := [36482721892896006449, 992750553284921712, 63816363084386, 473638, 0, 0, 0, 0]
def w18mb_36 : List ℤ := [14852598302445084052, 25604978317074939, 146162623919087, 8022711, 0, 0, 0, 0]
def w18mb_37 : List ℤ := [33741764849108676200, 423048833166912657, 145012202194918, 20238421, 0, 0, 0, 0]
def w18mb_38 : List ℤ := [33117862742507154377, 1048104447938349236, 54209708003612, 35906, 0, 0, 0, 0]
def w18mb_39 : List ℤ := [12246656074573101005, 1824016343662464, 67921407076743, 19402640, 0, 0, 0, 0]
def w18mb_40 : List ℤ := [15236778239591488375, 962814851878358078, 166337727010527, 1436398, 0, 0, 0, 0]
def w18mb_41 : List ℤ := [36900889794801977202, 69667246004355072, 19051379300325, 34690216, 0, 0, 0, 0]
def w18mb_42 : List ℤ := [4194211637171887579, 1657461730107988364, 173413464982878, 30391633, 0, 0, 0, 0]
def w18mb_43 : List ℤ := [37730230445600005962, 1426341384757056868, 35776354037603, 28901083, 0, 0, 0, 0]
def w18mb_44 : List ℤ := [7696876993390293595, 1330929840839688000, 36436778264729, 151695, 0, 0, 0, 0]
def w18mb_45 : List ℤ := [7762795349641202847, 6884035784114962, 120838248809219, 10618825, 0, 0, 0, 0]
def w18mb_46 : List ℤ := [25563084044793113773, 468478762421881682, 104737128194191, 14041370, 0, 0, 0, 0]
def w18mb_47 : List ℤ := [21949012323241567917, 607964914546915167, 131862730668181, 16768269, 0, 0, 0, 0]
def w18mb_48 : List ℤ := [27364367007582753092, 713988905246353898, 149110302904291, 708020, 0, 0, 0, 0]
def w18mb_49 : List ℤ := [30609782301788711978, 29588403971146831, 149866545306313, 19325427, 0, 0, 0, 0]
def w18mb_50 : List ℤ := [30510600471672791865, 792878756831286032, 125590242910876, 1994827, 0, 0, 0, 0]
def w18mb_51 : List ℤ := [25291800726404135019, 80587611113353570, 189182923382969, 45219204, 0, 0, 0, 0]
def w18mb_52 : List ℤ := [37776337411042939532, 1786185826061396750, 15858127466527, 2151, 0, 0, 0, 0]
def w18mb_53 : List ℤ := [3130057454257477679, 83282399160834, 18679900155123, 43885161, 0, 0, 0, 0]
def w18mb_54 : List ℤ := [3667835277617359965, 1668454504167865234, 19398439027388, 71718145, 0, 0, 0, 0]
def w18mb_55 : List ℤ := [3770366727489621203, 2679223629229082293, 80657177974406, 3030878, 0, 0, 0, 0]
def w18mb_56 : List ℤ := [15492315389220592566, 111570822114408850, 192682568019692, 26839993, 0, 0, 0, 0]
def w18mb_57 : List ℤ := [36714914568370940850, 967395190075526330, 83419988225005, 17339032, 0, 0, 0, 0]
def w18mb_58 : List ℤ := [15731708681044855902, 614145394835181392, 118902736143920, 150858, 0, 0, 0, 0]
def w18mb_59 : List ℤ := [22223984327341349855, 5210533836724588, 71957612900002, 32345349, 0, 0, 0, 0]
def w18mb_60 : List ℤ := [13356933767570449714, 1099708009224169614, 199220492578724, 6058581, 0, 0, 0, 0]
def w18mb_61 : List ℤ := [36599326621541947731, 202424858734548791, 202618604385647, 3085126, 0, 0, 0, 0]
def w18mb_62 : List ℤ := [36882262864017758852, 100931227912961456, 147711492714282, 14441640, 0, 0, 0, 0]
def w18mb_63 : List ℤ := [26663732995014975173, 464301393825693595, 144853329365071, 54388829, 0, 0, 0, 0]
def w18mb_64 : List ℤ := [25913434467079562150, 1722778846860761214, 62773132954820, 54047216, 0, 0, 0, 0]
def w18mb_65 : List ℤ := [11106643608144130609, 1682031332071181920, 23791406134202, 162684, 0, 0, 0, 0]
def w18mb_66 : List ℤ := [4168903279855671519, 5000028105206072, 131458985245504, 20270202, 0, 0, 0, 0]
def w18mb_67 : List ℤ := [22893605578653460073, 606587168682751564, 71867771943124, 38427695, 0, 0, 0, 0]
def w18mb_68 : List ℤ := [12409993127662669071, 1130696305854949518, 147619396774550, 19311749, 0, 0, 0, 0]
def w18mb_69 : List ℤ := [25250571337109868283, 557862891421744474, 214728318935261, 71075709, 0, 0, 0, 0]
def w18mb_70 : List ℤ := [36391719469448839946, 2021175649890912155, 11459367968194, 13656, 0, 0, 0, 0]
def w18mb_71 : List ℤ := [1920008176135339868, 384539349380048, 58843012165945, 111124377, 0, 0, 0, 0]
def w18mb_72 : List ℤ := [9809359556300666845, 3050817159368919658, 27328109190142, 2035331, 0, 0, 0, 0]
def w18mb_73 : List ℤ := [4500171306553345940, 55178781770410563, 221221422164023, 6057897, 0, 0, 0, 0]
def w18mb_74 : List ℤ := [36186236707236871290, 160122145544753426, 183811920368163, 14165343, 0, 0, 0, 0]
def w18mb_75 : List ℤ := [29817593138769036897, 367931907037314799, 84032393263776, 46116252, 0, 0, 0, 0]
def w18mb_76 : List ℤ := [13522523226032054655, 1179339617247947967, 232093635568440, 6660465, 0, 0, 0, 0]
def w18mb_77 : List ℤ := [36978735035410987931, 167578491752505210, 235157907985046, 66744403, 0, 0, 0, 0]
def w18mb_78 : List ℤ := [37148133908656062682, 1652195176271416458, 44396553855735, 52054186, 0, 0, 0, 0]
def w18mb_79 : List ℤ := [6941960761950550863, 1267590034412125375, 69235001275728, 24301, 0, 0, 0, 0]
def w18mb_80 : List ℤ := [10734626290470960630, 576545945678160, 8938602479331, 78974396, 0, 0, 0, 0]
def w18mb_81 : List ℤ := [1379056801899454159, 1855897198064295702, 161582124382530, 66765436, 0, 0, 0, 0]
def w18mb_82 : List ℤ := [24676248974654321522, 1542301563364502657, 117767605803415, 1035107, 0, 0, 0, 0]
def w18mb_83 : List ℤ := [17803206109266901554, 23599960156585677, 210995859016904, 19686981, 0, 0, 0, 0]
def w18mb_84 : List ℤ := [31675654268794680848, 438999220558549293, 246698937236976, 34553710, 0, 0, 0, 0]
def w18mb_85 : List ℤ := [36702490779783231228, 759884808958080200, 148720813436318, 17123840, 0, 0, 0, 0]
def w18mb_86 : List ℤ := [21922694678035132275, 370735953106396862, 207079444356980, 11124806, 0, 0, 0, 0]
def w18mb_87 : List ℤ := [30279871402140223621, 236824961800564685, 238081829133854, 1813273, 0, 0, 0, 0]
def w18mb_88 : List ℤ := [34530392690278310748, 37670724153223746, 48998075321599, 76504256, 0, 0, 0, 0]
def w18mb_89 : List ℤ := [7060514424101203514, 1568835018524028472, 119117538195566, 54006586, 0, 0, 0, 0]
def w18mb_90 : List ℤ := [17012696264394320700, 1088973431210057411, 259407208550042, 62793409, 0, 0, 0, 0]
def w18mb_91 : List ℤ := [36701844896585377065, 1248554541548269366, 92052543683755, 61420889, 0, 0, 0, 0]
def w18mb_92 : List ℤ := [12902498678035067301, 1201592353118251312, 89919356052129, 1061130, 0, 0, 0, 0]
def w18mb_93 : List ℤ := [12499301203494517590, 20479942601794820, 223825305866999, 22143732, 0, 0, 0, 0]
def w18mb_94 : List ℤ := [30911976820837902181, 417672537651105572, 265189840365678, 8206583, 0, 0, 0, 0]
def w18mb_95 : List ℤ := [36312674330927597609, 151999830300355584, 37554318096734, 141902127, 0, 0, 0, 0]
def w18mb_96 : List ℤ := [5108281413106516600, 2596009670466723289, 145885875617787, 2740132, 0, 0, 0, 0]
def w18mb_97 : List ℤ := [19629869113402898157, 49501216251910846, 263859940142748, 11869816, 0, 0, 0, 0]
def w18mb_98 : List ℤ := [35260924453235117915, 209492883535889688, 193364579261869, 91412814, 0, 0, 0, 0]
def w18mb_99 : List ℤ := [25643661996594986887, 1592958234782148389, 133773174182226, 113203171, 0, 0, 0, 0]
def w18mb_100 : List ℤ := [17571896748692993214, 1940626817889110679, 15926447430877, 1163, 0, 0, 0, 0]
def w18mb_101 : List ℤ := [2072707984225022561, 19804904073018, 15341555999285, 119177106, 0, 0, 0, 0]
def w18mb_102 : List ℤ := [1988526421041325903, 1978479517359354413, 274706080709647, 17065405, 0, 0, 0, 0]
def w18mb_103 : List ℤ := [35260562189303617043, 277895284953628234, 87507920622894, 167989383, 0, 0, 0, 0]
def w18mb_104 : List ℤ := [11154772449446174231, 2700986581565712438, 86546724136245, 18117759, 0, 0, 0, 0]
def w18mb_105 : List ℤ := [10916266154095683802, 287625272590063627, 264905761855120, 55603584, 0, 0, 0, 0]
def w18mb_106 : List ℤ := [33179759409301288435, 867718655853166089, 159229532406334, 4100643, 0, 0, 0, 0]
def w18mb_107 : List ℤ := [19775897048668727341, 63103763994453989, 291637084347308, 12542158, 0, 0, 0, 0]
def w18mb_108 : List ℤ := [35975250149645065056, 188717778121246348, 223504032580510, 0, 0, 0, 0, 0]
def w18mb_109 : List ℤ := [27366765898250263266, 841802990469396314, 0, 0, 0, 0, 0, 0]
def w18mb_110 : List ℤ := [32021623401100726526, 0, 0, 0, 0, 0, 0, 0]
def w18mbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w18mb_0) (.leaf w18mb_64)) (.node (.leaf w18mb_32) (.leaf w18mb_96))) (.node (.node (.leaf w18mb_16) (.leaf w18mb_80)) (.leaf w18mb_48))) (.node (.node (.node (.leaf w18mb_8) (.leaf w18mb_72)) (.node (.leaf w18mb_40) (.leaf w18mb_104))) (.node (.node (.leaf w18mb_24) (.leaf w18mb_88)) (.leaf w18mb_56)))) (.node (.node (.node (.node (.leaf w18mb_4) (.leaf w18mb_68)) (.node (.leaf w18mb_36) (.leaf w18mb_100))) (.node (.node (.leaf w18mb_20) (.leaf w18mb_84)) (.leaf w18mb_52))) (.node (.node (.node (.leaf w18mb_12) (.leaf w18mb_76)) (.node (.leaf w18mb_44) (.leaf w18mb_108))) (.node (.node (.leaf w18mb_28) (.leaf w18mb_92)) (.leaf w18mb_60))))) (.node (.node (.node (.node (.node (.leaf w18mb_2) (.leaf w18mb_66)) (.node (.leaf w18mb_34) (.leaf w18mb_98))) (.node (.node (.leaf w18mb_18) (.leaf w18mb_82)) (.leaf w18mb_50))) (.node (.node (.node (.leaf w18mb_10) (.leaf w18mb_74)) (.node (.leaf w18mb_42) (.leaf w18mb_106))) (.node (.node (.leaf w18mb_26) (.leaf w18mb_90)) (.leaf w18mb_58)))) (.node (.node (.node (.node (.leaf w18mb_6) (.leaf w18mb_70)) (.node (.leaf w18mb_38) (.leaf w18mb_102))) (.node (.node (.leaf w18mb_22) (.leaf w18mb_86)) (.leaf w18mb_54))) (.node (.node (.node (.leaf w18mb_14) (.leaf w18mb_78)) (.node (.leaf w18mb_46) (.leaf w18mb_110))) (.node (.node (.leaf w18mb_30) (.leaf w18mb_94)) (.leaf w18mb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w18mb_1) (.leaf w18mb_65)) (.node (.leaf w18mb_33) (.leaf w18mb_97))) (.node (.node (.leaf w18mb_17) (.leaf w18mb_81)) (.leaf w18mb_49))) (.node (.node (.node (.leaf w18mb_9) (.leaf w18mb_73)) (.node (.leaf w18mb_41) (.leaf w18mb_105))) (.node (.node (.leaf w18mb_25) (.leaf w18mb_89)) (.leaf w18mb_57)))) (.node (.node (.node (.node (.leaf w18mb_5) (.leaf w18mb_69)) (.node (.leaf w18mb_37) (.leaf w18mb_101))) (.node (.node (.leaf w18mb_21) (.leaf w18mb_85)) (.leaf w18mb_53))) (.node (.node (.node (.leaf w18mb_13) (.leaf w18mb_77)) (.node (.leaf w18mb_45) (.leaf w18mb_109))) (.node (.node (.leaf w18mb_29) (.leaf w18mb_93)) (.leaf w18mb_61))))) (.node (.node (.node (.node (.node (.leaf w18mb_3) (.leaf w18mb_67)) (.node (.leaf w18mb_35) (.leaf w18mb_99))) (.node (.node (.leaf w18mb_19) (.leaf w18mb_83)) (.leaf w18mb_51))) (.node (.node (.node (.leaf w18mb_11) (.leaf w18mb_75)) (.node (.leaf w18mb_43) (.leaf w18mb_107))) (.node (.node (.leaf w18mb_27) (.leaf w18mb_91)) (.leaf w18mb_59)))) (.node (.node (.node (.node (.leaf w18mb_7) (.leaf w18mb_71)) (.node (.leaf w18mb_39) (.leaf w18mb_103))) (.node (.node (.leaf w18mb_23) (.leaf w18mb_87)) (.leaf w18mb_55))) (.node (.node (.node (.leaf w18mb_15) (.leaf w18mb_79)) (.leaf w18mb_47)) (.node (.node (.leaf w18mb_31) (.leaf w18mb_95)) (.leaf w18mb_63))))))
def w18rb_0 : List ℤ := [785860389245026305, 32555446699032577, 2327616520193, 289652, 2, 2, 2, 2]
def w18rb_1 : List ℤ := [785860391392509953, 32647506705776641, 2354005630977, 297079, 2, 2, 2, 2]
def w18rb_2 : List ℤ := [785860389245026305, 32739473565417473, 2380591427585, 304667, 2, 2, 2, 2]
def w18rb_3 : List ℤ := [785860391392509953, 32831347277955073, 2407374499841, 312418, 2, 2, 2, 2]
def w18rb_4 : List ℤ := [785860389245026305, 32923127910498305, 2434355453953, 320337, 2, 2, 2, 2]
def w18rb_5 : List ℤ := [785860391392509953, 33014815395938305, 2461534859265, 328424, 2, 2, 2, 2]
def w18rb_6 : List ℤ := [785860389245026305, 33106410002710529, 2488913317889, 336685, 2, 2, 2, 2]
def w18rb_7 : List ℤ := [785860389245026305, 33197911730814977, 2516491403265, 345121, 2, 2, 2, 2]
def w18rb_8 : List ℤ := [785860391392509953, 33289320446033921, 2544269701121, 353735, 2, 2, 2, 2]
def w18rb_9 : List ℤ := [785860389245026305, 33380636483911681, 2572248784897, 362531, 2, 2, 2, 2]
def w18rb_10 : List ℤ := [785860389245026305, 33471859710230529, 2600429232129, 371512, 2, 2, 2, 2]
def w18rb_11 : List ℤ := [785860391392509953, 33562990393425921, 2628811616257, 380680, 2, 2, 2, 2]
def w18rb_12 : List ℤ := [785860389245026305, 33654028399280129, 2657396510721, 390040, 2, 2, 2, 2]
def w18rb_13 : List ℤ := [785860389245026305, 33744973929119745, 2686184480769, 399593, 2, 2, 2, 2]
def w18rb_14 : List ℤ := [785860391392509953, 33835826982944769, 2715176091649, 409344, 2, 2, 2, 2]
def w18rb_15 : List ℤ := [785860389245026305, 33926587627864065, 2744371912705, 419296, 2, 2, 2, 2]
def w18rb_16 : List ℤ := [785860391392509953, 34017256065204225, 2773772488705, 429452, 2, 2, 2, 2]
def w18rb_17 : List ℤ := [785860391392509953, 34107832093638657, 2803378397185, 439815, 2, 2, 2, 2]
def w18rb_18 : List ℤ := [785860389245026305, 34198316048711681, 2833190187009, 450388, 2, 2, 2, 2]
def w18rb_19 : List ℤ := [785860391392509953, 34288707930423297, 2863208407041, 461177, 2, 2, 2, 2]
def w18rb_20 : List ℤ := [785860389245026305, 34379007872991233, 2893433618433, 472182, 2, 2, 2, 2]
def w18rb_21 : List ℤ := [785860389245026305, 34469215809306625, 2923866365953, 483410, 2, 2, 2, 2]
def w18rb_22 : List ℤ := [785860391392509953, 34559331873587201, 2954507190273, 494862, 2, 2, 2, 2]
def w18rb_23 : List ℤ := [785860391392509953, 34649356200050689, 2985356640257, 506542, 2, 2, 2, 2]
def w18rb_24 : List ℤ := [785860389245026305, 34739288788697089, 3016415256577, 518455, 2, 2, 2, 2]
def w18rb_25 : List ℤ := [785860389245026305, 34829129840852993, 3047683579905, 530603, 2, 2, 2, 2]
def w18rb_26 : List ℤ := [785860391392509953, 34918879289409537, 3079162134529, 542992, 2, 2, 2, 2]
def w18rb_27 : List ℤ := [785860389245026305, 35008537335693313, 3110851469313, 555623, 2, 2, 2, 2]
def w18rb_28 : List ℤ := [785860389245026305, 35098104046813185, 3142752108545, 568502, 3, 2, 2, 2]
def w18rb_29 : List ℤ := [785860391392509953, 35187579422769153, 3174864592897, 581632, 3, 2, 2, 2]
def w18rb_30 : List ℤ := [785860391392509953, 35276963664887809, 3207189430273, 595017, 3, 2, 2, 2]
def w18rb_31 : List ℤ := [785860391392509953, 35366256840278017, 3239727161345, 608661, 3, 2, 2, 2]
def w18rb_32 : List ℤ := [785860389245026305, 35455458881830913, 3272478294017, 622568, 3, 2, 2, 2]
def w18rb_33 : List ℤ := [785860389245026305, 35544570057981953, 3305443360769, 636743, 3, 2, 2, 2]
def w18rb_34 : List ℤ := [785860391392509953, 35633590435840001, 3338622861313, 651188, 3, 2, 2, 2]
def w18rb_35 : List ℤ := [785860391392509953, 35722520082513921, 3372017336321, 665909, 3, 2, 2, 2]
def w18rb_36 : List ℤ := [785860391392509953, 35811358930894849, 3405627277313, 680910, 3, 2, 2, 2]
def w18rb_37 : List ℤ := [785860391392509953, 35900107383635969, 3439453200385, 696194, 3, 2, 2, 2]
def w18rb_38 : List ℤ := [785860391392509953, 35988765306519553, 3473495605249, 711767, 3, 2, 2, 2]
def w18rb_39 : List ℤ := [785860391392509953, 36077332967981057, 3507755016193, 727632, 3, 2, 2, 2]
def w18rb_40 : List ℤ := [785860391392509953, 36165810300911617, 3542231924737, 743794, 3, 2, 2, 2]
def w18rb_41 : List ℤ := [785860391392509953, 36254197305311233, 3576926822401, 760257, 3, 2, 2, 2]
def w18rb_42 : List ℤ := [785860389245026305, 36342494383833089, 3611840217089, 777026, 3, 2, 2, 2]
def w18rb_43 : List ℤ := [785860391392509953, 36430701402259457, 3646972600321, 794106, 3, 2, 2, 2]
def w18rb_44 : List ℤ := [785860389245026305, 36518818427699201, 3682324463617, 811501, 3, 2, 2, 2]
def w18rb_45 : List ℤ := [785860389245026305, 36606845728587777, 3717896306689, 829215, 4, 2, 2, 2]
def w18rb_46 : List ℤ := [785860391392509953, 36694783372034049, 3753688612865, 847253, 4, 2, 2, 2]
def w18rb_47 : List ℤ := [785860391392509953, 36782631290929153, 3789701857281, 865621, 4, 2, 2, 2]
def w18rb_48 : List ℤ := [785860391392509953, 36870389820817409, 3825936547841, 884322, 4, 2, 2, 2]
def w18rb_49 : List ℤ := [785860389245026305, 36958058894589953, 3862393135105, 903363, 4, 2, 2, 2]
def w18rb_50 : List ℤ := [785860389245026305, 37045638780682241, 3899072118785, 922746, 4, 2, 2, 2]
def w18rb_51 : List ℤ := [785860391392509953, 37133129344876545, 3935973974017, 942478, 4, 2, 2, 2]
def w18rb_52 : List ℤ := [785860391392509953, 37220530855608321, 3973099159553, 962564, 4, 2, 2, 2]
def w18rb_53 : List ℤ := [785860389245026305, 37307843312877569, 4010448166913, 983008, 4, 2, 2, 2]
def w18rb_54 : List ℤ := [785860389245026305, 37395066985119745, 4048021454849, 1003816, 4, 2, 2, 2]
def w18rb_55 : List ℤ := [785860389245026305, 37482201805225985, 4085819498497, 1024993, 4, 2, 2, 2]
def w18rb_56 : List ℤ := [785860391392509953, 37569247840305153, 4123842748417, 1046544, 5, 2, 2, 2]
def w18rb_57 : List ℤ := [785860391392509953, 37656205425901569, 4162091679745, 1068474, 5, 2, 2, 2]
def w18rb_58 : List ℤ := [785860391392509953, 37743074494906369, 4200566743041, 1090789, 5, 2, 2, 2]
def w18rb_59 : List ℤ := [785860389245026305, 37829855181537281, 4239268405249, 1113494, 5, 2, 2, 2]
def w18rb_60 : List ℤ := [785860389245026305, 37916547620012033, 4278197108737, 1136594, 5, 2, 2, 2]
def w18rb_61 : List ℤ := [785860391392509953, 38003151810330625, 4317353320449, 1160095, 5, 2, 2, 2]
def w18rb_62 : List ℤ := [785860391392509953, 38089668088037377, 4356737482753, 1184002, 5, 2, 2, 2]
def w18rb_63 : List ℤ := [785860391392509953, 38176096318914561, 4396350046209, 1208321, 5, 2, 2, 2]
def w18rb_64 : List ℤ := [785860391392509953, 38262436771397633, 4436191477761, 1233058, 6, 2, 2, 2]
def w18rb_65 : List ℤ := [785860391392509953, 38348689445486593, 4476262178817, 1258218, 6, 2, 2, 2]
def w18rb_66 : List ℤ := [785860389245026305, 38434854542508033, 4516562616321, 1283808, 6, 2, 2, 2]
def w18rb_67 : List ℤ := [785860391392509953, 38520932129570817, 4557093224449, 1309832, 6, 2, 2, 2]
def w18rb_68 : List ℤ := [785860391392509953, 38606922273783809, 4597854445569, 1336297, 6, 2, 2, 2]
def w18rb_69 : List ℤ := [785860389245026305, 38692825109364737, 4638846705665, 1363208, 6, 2, 2, 2]
def w18rb_70 : List ℤ := [785860391392509953, 38778640837640193, 4680070438913, 1390573, 7, 2, 2, 2]
def w18rb_71 : List ℤ := [785860389245026305, 38864369391501313, 4721526079489, 1418396, 7, 2, 2, 2]
def w18rb_72 : List ℤ := [785860389245026305, 38950011039383553, 4763214053377, 1446683, 7, 2, 2, 2]
def w18rb_73 : List ℤ := [785860389245026305, 39035565781286913, 4805134794753, 1475442, 7, 2, 2, 2]
def w18rb_74 : List ℤ := [785860389245026305, 39121033818537985, 4847288705025, 1504678, 7, 2, 2, 2]
def w18rb_75 : List ℤ := [785860389245026305, 39206415285354497, 4889676242945, 1534397, 8, 2, 2, 2]
def w18rb_76 : List ℤ := [785860389245026305, 39291710181736449, 4932297785345, 1564605, 8, 2, 2, 2]
def w18rb_77 : List ℤ := [785860389245026305, 39376918641901569, 4975153766401, 1595310, 8, 2, 2, 2]
def w18rb_78 : List ℤ := [785860391392509953, 39462040867176449, 5018244603905, 1626518, 8, 2, 2, 2]
def w18rb_79 : List ℤ := [785860389245026305, 39547076924669953, 5061570715649, 1658234, 8, 2, 2, 2]
def w18rb_80 : List ℤ := [785860389245026305, 39632026814382081, 5105132486657, 1690467, 9, 2, 2, 2]
def w18rb_81 : List ℤ := [785860389245026305, 39716890871857153, 5148930359297, 1723221, 9, 2, 2, 2]
def w18rb_82 : List ℤ := [785860391392509953, 39801668962877441, 5192964710401, 1756505, 9, 2, 2, 2]
def w18rb_83 : List ℤ := [785860391392509953, 39886361490096129, 5237235957761, 1790324, 10, 2, 2, 2]
def w18rb_84 : List ℤ := [785860391392509953, 39970968319295489, 5281744486401, 1824685, 10, 2, 2, 2]
def w18rb_85 : List ℤ := [785860391392509953, 40055489651802113, 5326490722305, 1859596, 10, 2, 2, 2]
def w18rb_86 : List ℤ := [785860391392509953, 40139925554724865, 5371475034113, 1895063, 10, 2, 2, 2]
def w18rb_87 : List ℤ := [785860389245026305, 40224276296499201, 5416697839617, 1931094, 11, 2, 2, 2]
def w18rb_88 : List ℤ := [785860391392509953, 40308541810016257, 5462159515649, 1967695, 11, 2, 2, 2]
def w18rb_89 : List ℤ := [785860389245026305, 40392722296602625, 5507860463617, 2004874, 11, 2, 2, 2]
def w18rb_90 : List ℤ := [785860391392509953, 40476817890476033, 5553801052161, 2042637, 12, 2, 2, 2]
def w18rb_91 : List ℤ := [785860391392509953, 40560828725854209, 5599981699073, 2080992, 12, 2, 2, 2]
def w18rb_92 : List ℤ := [785860389245026305, 40644754802737153, 5646402756609, 2119946, 12, 2, 2, 2]
def w18rb_93 : List ℤ := [785860389245026305, 40728596255342593, 5693064626177, 2159507, 13, 2, 2, 2]
def w18rb_94 : List ℤ := [785860389245026305, 40812353352105985, 5739967676417, 2199682, 13, 2, 2, 2]
def w18rb_95 : List ℤ := [785860389245026305, 40896026093027329, 5787112275969, 2240478, 13, 2, 2, 2]
def w18rb_96 : List ℤ := [785860389245026305, 40979614545215489, 5834498826241, 2281904, 14, 2, 2, 2]
def w18rb_97 : List ℤ := [785860391392509953, 41063118977105921, 5882127671297, 2323966, 14, 2, 2, 2]
def w18rb_98 : List ℤ := [785860391392509953, 41146539388698625, 5929999212545, 2366673, 15, 2, 2, 2]
def w18rb_99 : List ℤ := [785860391392509953, 41229876048429057, 5978113794049, 2410032, 15, 2, 2, 2]
def w18rb_100 : List ℤ := [785860391392509953, 41313128822079489, 6026471800833, 2454051, 16, 2, 2, 2]
def w18rb_101 : List ℤ := [785860389245026305, 41396297910976513, 6075073576961, 2498738, 16, 2, 2, 2]
def w18rb_102 : List ℤ := [785860389245026305, 41479383650664449, 6123919491073, 2544101, 16, 2, 2, 2]
def w18rb_103 : List ℤ := [785860391392509953, 41562385839816705, 6173009920001, 2590148, 17, 2, 2, 2]
def w18rb_104 : List ℤ := [785860391392509953, 41645304813977601, 6222345207809, 2636887, 17, 2, 2, 0]
def w18rb_105 : List ℤ := [785860389245026305, 41728140640256001, 6271925698561, 2684326, 18, 2, 0, 0]
def w18rb_106 : List ℤ := [785860391392509953, 41810893452869633, 6321751785473, 2732474, 19, 0, 0, 0]
def w18rb_107 : List ℤ := [785860391392509953, 41893563251818497, 6371823779841, 2781338, 0, 0, 0, 0]
def w18rb_108 : List ℤ := [785860389245026305, 41976150305538049, 6422142042113, 0, 0, 0, 0, 0]
def w18rb_109 : List ℤ := [785860389245026305, 42058654748246017, 0, 0, 0, 0, 0, 0]
def w18rb_110 : List ℤ := [785860389245026305, 0, 0, 0, 0, 0, 0, 0]
def w18rbT : RowTree := .node (.node (.node (.node (.node (.node (.node (.leaf w18rb_0) (.leaf w18rb_64)) (.node (.leaf w18rb_32) (.leaf w18rb_96))) (.node (.node (.leaf w18rb_16) (.leaf w18rb_80)) (.leaf w18rb_48))) (.node (.node (.node (.leaf w18rb_8) (.leaf w18rb_72)) (.node (.leaf w18rb_40) (.leaf w18rb_104))) (.node (.node (.leaf w18rb_24) (.leaf w18rb_88)) (.leaf w18rb_56)))) (.node (.node (.node (.node (.leaf w18rb_4) (.leaf w18rb_68)) (.node (.leaf w18rb_36) (.leaf w18rb_100))) (.node (.node (.leaf w18rb_20) (.leaf w18rb_84)) (.leaf w18rb_52))) (.node (.node (.node (.leaf w18rb_12) (.leaf w18rb_76)) (.node (.leaf w18rb_44) (.leaf w18rb_108))) (.node (.node (.leaf w18rb_28) (.leaf w18rb_92)) (.leaf w18rb_60))))) (.node (.node (.node (.node (.node (.leaf w18rb_2) (.leaf w18rb_66)) (.node (.leaf w18rb_34) (.leaf w18rb_98))) (.node (.node (.leaf w18rb_18) (.leaf w18rb_82)) (.leaf w18rb_50))) (.node (.node (.node (.leaf w18rb_10) (.leaf w18rb_74)) (.node (.leaf w18rb_42) (.leaf w18rb_106))) (.node (.node (.leaf w18rb_26) (.leaf w18rb_90)) (.leaf w18rb_58)))) (.node (.node (.node (.node (.leaf w18rb_6) (.leaf w18rb_70)) (.node (.leaf w18rb_38) (.leaf w18rb_102))) (.node (.node (.leaf w18rb_22) (.leaf w18rb_86)) (.leaf w18rb_54))) (.node (.node (.node (.leaf w18rb_14) (.leaf w18rb_78)) (.node (.leaf w18rb_46) (.leaf w18rb_110))) (.node (.node (.leaf w18rb_30) (.leaf w18rb_94)) (.leaf w18rb_62)))))) (.node (.node (.node (.node (.node (.node (.leaf w18rb_1) (.leaf w18rb_65)) (.node (.leaf w18rb_33) (.leaf w18rb_97))) (.node (.node (.leaf w18rb_17) (.leaf w18rb_81)) (.leaf w18rb_49))) (.node (.node (.node (.leaf w18rb_9) (.leaf w18rb_73)) (.node (.leaf w18rb_41) (.leaf w18rb_105))) (.node (.node (.leaf w18rb_25) (.leaf w18rb_89)) (.leaf w18rb_57)))) (.node (.node (.node (.node (.leaf w18rb_5) (.leaf w18rb_69)) (.node (.leaf w18rb_37) (.leaf w18rb_101))) (.node (.node (.leaf w18rb_21) (.leaf w18rb_85)) (.leaf w18rb_53))) (.node (.node (.node (.leaf w18rb_13) (.leaf w18rb_77)) (.node (.leaf w18rb_45) (.leaf w18rb_109))) (.node (.node (.leaf w18rb_29) (.leaf w18rb_93)) (.leaf w18rb_61))))) (.node (.node (.node (.node (.node (.leaf w18rb_3) (.leaf w18rb_67)) (.node (.leaf w18rb_35) (.leaf w18rb_99))) (.node (.node (.leaf w18rb_19) (.leaf w18rb_83)) (.leaf w18rb_51))) (.node (.node (.node (.leaf w18rb_11) (.leaf w18rb_75)) (.node (.leaf w18rb_43) (.leaf w18rb_107))) (.node (.node (.leaf w18rb_27) (.leaf w18rb_91)) (.leaf w18rb_59)))) (.node (.node (.node (.node (.leaf w18rb_7) (.leaf w18rb_71)) (.node (.leaf w18rb_39) (.leaf w18rb_103))) (.node (.node (.leaf w18rb_23) (.leaf w18rb_87)) (.leaf w18rb_55))) (.node (.node (.node (.leaf w18rb_15) (.leaf w18rb_79)) (.leaf w18rb_47)) (.node (.node (.leaf w18rb_31) (.leaf w18rb_95)) (.leaf w18rb_63))))))
def w18cc_0 : List ℤ := [202057246843995]
def w18cc_1 : List ℤ := [191107521356924, 581381811155]
def w18cc_2 : List ℤ := [195794315610450, 1152724091667, 553157275]
def w18cc_3 : List ℤ := [180022593727774, 1568893699097, 620163880, 10]
def w18cc_4 : List ℤ := [195813674325116, 520294116998, 520766459, 15, 0]
def w18cc_5 : List ℤ := [137265005248175, 3698707095649, 673396882, 4, 0, 0]
def w18cc_6 : List ℤ := [191278853008948, 1061203929078, 318113646, 38, 0, 0, 0]
def w18cc_7 : List ℤ := [69970965101404, 163458482373, 863232746, 7, 0, 0, 0, 0]
def w18cc_8 : List ℤ := [150736448031390, 20225208000499, 101183476, 2, 0, 0, 0, 0]
def w18cc_9 : List ℤ := [192572637674480, 3720354449995, 1113622688, 75, 0, 0, 0, 0]
def w18cc_10 : List ℤ := [37312593344618, 9405283718847, 822820836, 83, 0, 0, 0, 0]
def w18cc_11 : List ℤ := [182532143524182, 6228999690084, 46165491, 127, 0, 0, 0, 0]
def w18cc_12 : List ℤ := [183001016333723, 1353440620143, 3068907303, 13, 0, 0, 0, 0]
def w18cc_13 : List ℤ := [28724021728559, 95980218684, 636644665, 73, 0, 0, 0, 0]
def w18cc_14 : List ℤ := [180142895649702, 65458304801351, 37859490, 1, 0, 0, 0, 0]
def w18cc_15 : List ℤ := [182754766985120, 1444496270824, 4520217316, 119, 0, 0, 0, 0]
def w18cc_16 : List ℤ := [140732515777758, 108946684071, 664569263, 107, 0, 0, 0, 0]
def w18cc_17 : List ℤ := [201045303732105, 5024028670214, 401475838, 1, 0, 0, 0, 0]
def w18cc_18 : List ℤ := [2907186485398, 17943162562602, 2091528560, 96, 0, 0, 0, 0]
def w18cc_19 : List ℤ := [113891416121365, 146373169402387, 18529749, 161, 0, 0, 0, 0]
def w18cc_20 : List ℤ := [14917227219235, 75396393407, 88495295534, 14, 0, 0, 0, 0]
def w18cc_21 : List ℤ := [159559558388067, 118840545631943, 46358647, 196, 0, 0, 0, 0]
def w18cc_22 : List ℤ := [184914199857902, 911641376904, 10072666925, 209, 0, 0, 0, 0]
def w18cc_23 : List ℤ := [155436752836772, 4028480718629, 825627160, 135, 0, 0, 0, 0]
def w18cc_24 : List ℤ := [107654725692391, 6852685041286, 517082134, 65, 0, 0, 0, 0]
def w18cc_25 : List ℤ := [193545239649114, 414032328437, 314976039, 82, 0, 0, 0, 0]
def w18cc_26 : List ℤ := [184725151491706, 784485916351, 1379207897, 4, 0, 0, 0, 0]
def w18cc_27 : List ℤ := [188479394672186, 2274120216869, 708088480, 21, 0, 0, 0, 0]
def w18cc_28 : List ℤ := [64012834821984, 147931623059, 780058830, 33, 0, 0, 0, 0]
def w18cc_29 : List ℤ := [191394850914510, 26876268522418, 111708222, 2, 0, 0, 0, 0]
def w18cc_30 : List ℤ := [193966141076109, 865067184546, 2411410269, 145, 0, 0, 0, 0]
def w18cc_31 : List ℤ := [174284743219670, 2188110219112, 820342584, 42, 0, 0, 0, 0]
def w18cc_32 : List ℤ := [33985465630678, 10188764327927, 665543730, 36, 0, 0, 0, 0]
def w18cc_33 : List ℤ := [62365681067119, 1767452294, 59078469, 154, 0, 0, 0, 0]
def w18cc_34 : List ℤ := [116727351894715, 25791830261642, 626377619, 0, 0, 0, 0, 0]
def w18cc_35 : List ℤ := [194577251342288, 8904410609261, 1045654715, 830, 0, 0, 0, 0]
def w18cc_36 : List ℤ := [121178482454106, 5478261664134, 1425486840, 298, 0, 0, 0, 0]
def w18cc_37 : List ℤ := [187072397432908, 226865416542, 352159855, 166, 0, 0, 0, 0]
def w18cc_38 : List ℤ := [185256948468535, 2428177209362, 1295122032, 3, 0, 0, 0, 0]
def w18cc_39 : List ℤ := [108989230679300, 6074760325776, 832328385, 71, 0, 0, 0, 0]
def w18cc_40 : List ℤ := [122987738611011, 17952360526, 314197286, 116, 0, 0, 0, 0]
def w18cc_41 : List ℤ := [195746772118190, 8405834393680, 669149191, 0, 0, 0, 0, 0]
def w18cc_42 : List ℤ := [57171608396540, 382087673624, 1452207971, 191, 0, 0, 0, 0]
def w18cc_43 : List ℤ := [195725753105688, 31128841592542, 104503704, 13, 0, 0, 0, 0]
def w18cc_44 : List ℤ := [83475134560957, 7824320472872, 3256883886, 190, 0, 0, 0, 0]
def w18cc_45 : List ℤ := [82503468482036, 17119750771028, 196267222, 571, 0, 0, 0, 0]
def w18cc_46 : List ℤ := [161903136474013, 89495065776, 468686774, 159, 0, 0, 0, 0]
def w18cc_47 : List ℤ := [149406196911731, 3106950928060, 1572650024, 2, 0, 0, 0, 0]
def w18cc_48 : List ℤ := [167711891445169, 4369264539402, 694616778, 138, 0, 0, 0, 0]
def w18cc_49 : List ℤ := [177792078909829, 4571146400200, 947661687, 93, 0, 0, 0, 0]
def w18cc_50 : List ℤ := [177550564207048, 178669056598, 954648873, 121, 0, 0, 0, 0]
def w18cc_51 : List ℤ := [160926727310336, 4794954748025, 905090816, 5, 0, 0, 0, 0]
def w18cc_52 : List ℤ := [198305560639638, 537677290634, 759510380, 117, 0, 0, 0, 0]
def w18cc_53 : List ℤ := [45061070513877, 9671447144477, 1262273959, 12, 0, 0, 0, 0]
def w18cc_54 : List ℤ := [51973878222216, 1966073021, 85865139, 302, 0, 0, 0, 0]
def w18cc_55 : List ℤ := [40287401472511, 34469034118091, 445115703, 0, 0, 0, 0, 0]
def w18cc_56 : List ℤ := [101481358747249, 71406458289334, 400757381, 1046, 0, 0, 0, 0]
def w18cc_57 : List ℤ := [195405639351022, 1178982609594, 2149677844, 1482, 0, 0, 0, 0]
def w18cc_58 : List ℤ := [125003056175917, 5315764047361, 2038712615, 81, 0, 0, 0, 0]
def w18cc_59 : List ℤ := [150323097890673, 5275320299713, 458387641, 284, 0, 0, 0, 0]
def w18cc_60 : List ℤ := [114471620895033, 37182444211, 1021341751, 95, 0, 0, 0, 0]
def w18cc_61 : List ℤ := [194816560622581, 10315241938116, 513985539, 1, 0, 0, 0, 0]
def w18cc_62 : List ℤ := [195862876782139, 1115576419225, 1868684774, 231, 0, 0, 0, 0]
def w18cc_63 : List ℤ := [165502133461300, 553309727325, 1116743200, 57, 0, 0, 0, 0]
def w18cc_64 : List ℤ := [163022624121605, 3012283690921, 809770643, 17, 0, 0, 0, 0]
def w18cc_65 : List ℤ := [102751347954714, 11346994814183, 939776877, 79, 0, 0, 0, 0]
def w18cc_66 : List ℤ := [54112058981504, 17577021956676, 413452658, 353, 0, 0, 0, 0]
def w18cc_67 : List ℤ := [152782092431332, 99134452403, 248617894, 356, 0, 0, 0, 0]
def w18cc_68 : List ℤ := [109851381382376, 4263050361179, 2608531503, 2, 0, 0, 0, 0]
def w18cc_69 : List ℤ := [160470043473079, 11051966259980, 505081658, 402, 0, 0, 0, 0]
def w18cc_70 : List ℤ := [194477196829191, 3732689034505, 1442905107, 270, 0, 0, 0, 0]
def w18cc_71 : List ℤ := [26398527110981, 11159228440187, 1436796362, 189, 0, 0, 0, 0]
def w18cc_72 : List ℤ := [96396850653980, 15614126732, 63269119, 476, 0, 0, 0, 0]
def w18cc_73 : List ℤ := [49362664703982, 33982333673732, 2393398804, 0, 0, 0, 0, 0]
def w18cc_74 : List ℤ := [193939427400614, 1200045051669, 304401373, 4520, 0, 0, 0, 0]
def w18cc_75 : List ℤ := [175427173586209, 886483332811, 4812031401, 23, 0, 0, 0, 0]
def w18cc_76 : List ℤ := [115210790008663, 2252005585825, 1017671080, 132, 0, 0, 0, 0]
def w18cc_77 : List ℤ := [195815023984443, 10991202415581, 514339331, 78, 0, 0, 0, 0]
def w18cc_78 : List ℤ := [196583808195331, 918786807217, 2163066870, 282, 0, 0, 0, 0]
def w18cc_79 : List ℤ := [78299334009720, 9024292965456, 1289476544, 62, 0, 0, 0, 0]
def w18cc_80 : List ℤ := [99911073283571, 17382807459462, 242494216, 366, 0, 0, 0, 0]
def w18cc_81 : List ℤ := [15451079105660, 6030938755, 949439927, 284, 0, 0, 0, 0]
def w18cc_82 : List ℤ := [92843858530314, 128971861990970, 96062939, 0, 0, 0, 0, 0]
def w18cc_83 : List ℤ := [132499334518611, 17821162512501, 11228826399, 849, 0, 0, 0, 0]
def w18cc_84 : List ℤ := [181021758390626, 191065051790, 1361979214, 4640, 0, 0, 0, 0]
def w18cc_85 : List ℤ := [195344505609694, 2603949388812, 1709858235, 12, 0, 0, 0, 0]
def w18cc_86 : List ℤ := [149261327783000, 4176806958908, 1463310097, 160, 0, 0, 0, 0]
def w18cc_87 : List ℤ := [176812177075346, 2666941866457, 817467358, 205, 0, 0, 0, 0]
def w18cc_88 : List ℤ := [189291763040978, 1438163919477, 1489668243, 94, 0, 0, 0, 0]
def w18cc_89 : List ℤ := [79609396789237, 213673073192, 1445819069, 80, 0, 0, 0, 0]
def w18cc_90 : List ℤ := [128747252878315, 21159860304142, 277937518, 11, 0, 0, 0, 0]
def w18cc_91 : List ℤ := [195146097897070, 9081687542614, 1606612885, 434, 0, 0, 0, 0]
def w18cc_92 : List ℤ := [112083670629451, 6869753469880, 2163435317, 728, 0, 0, 0, 0]
def w18cc_93 : List ℤ := [109746658762871, 11511012069781, 506495710, 524, 0, 0, 0, 0]
def w18cc_94 : List ℤ := [178737439389513, 200281771249, 861411573, 338, 0, 0, 0, 0]
def w18cc_95 : List ℤ := [194266805269507, 2509110768027, 2189867052, 10, 0, 0, 0, 0]
def w18cc_96 : List ℤ := [65111750297394, 840105326076, 1593093332, 217, 0, 0, 0, 0]
def w18cc_97 : List ℤ := [134163307811460, 42810152876828, 207568359, 49, 0, 0, 0, 0]
def w18cc_98 : List ℤ := [191352775099744, 395402705836, 2405768004, 784, 0, 0, 0, 0]
def w18cc_99 : List ℤ := [162135816306385, 1175527429793, 2111735735, 45, 0, 0, 0, 0]
def w18cc_100 : List ℤ := [132328929065734, 10549332307029, 1085030703, 95, 0, 0, 0, 0]
def w18cc_101 : List ℤ := [27055024193765, 15746540443491, 885910681, 513, 0, 0, 0, 0]
def w18cc_102 : List ℤ := [29822139192078, 710789471, 129230131, 750, 0, 0, 0, 0]
def w18cc_103 : List ℤ := [177596033820289, 71234869893156, 608865481, 0, 0, 0, 0, 0]
def w18cc_104 : List ℤ := [103577870844415, 1676181709981, 9890752848, 4730, 0, 0, 0, 0]
def w18cc_105 : List ℤ := [98442485868763, 27999816449476, 529070771, 614, 0, 0, 0, 0]
def w18cc_106 : List ℤ := [185391850342476, 3136960236134, 897188125, 1016, 0, 0, 0, 0]
def w18cc_107 : List ℤ := [141287852078010, 5025553963560, 2889406826, 188, 0, 0, 0, 0]
def w18cc_108 : List ℤ := [193341740937327, 479535324572, 922216410, 606, 0, 0, 0, 0]
def w18cc_109 : List ℤ := [167739978270611, 1048056707786, 2216347196, 24, 0, 0, 0, 0]
def w18cc_110 : List ℤ := [182076766182118, 5388565009086, 1241250991, 95, 0, 0, 0, 0]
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
def w18Sigma : ℤ := 58516475652185481609216
def w18Mu : ℤ := 4775889591305816145654
def w18C (k i : ℕ) : ℤ := w18ccT.get2 i (i - k)
def w18Wt : List ℕ := [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 256, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]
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
def ctrNums_10 : List ℤ := [303555996901418729472, 305493643273097838592, 307428010562408808448, 309359135838873976832, 311287055436853936128, 313211804976228925440, 315133419382329835520, 317051932905153232896, 318967379137890353152, 320879791034801192960]
def ctrNums_11 : List ℤ := [326599141027215048704, 328499732936005779456, 330397446279455834112, 332292310520275795968, 334184354591215976448, 336073606908603400192, 337960095385434652672, 339843847444038680576]
def ctrNums_12 : List ℤ := [345478952228320968704, 347352023444612513792, 349222488409650757632, 351090371845772541952, 352955698062642905088, 354818490967045963776, 356678774072376164352, 358536570507840585728, 360391903027383631872, 362244794018343813120, 364095265509852446720, 365943339180984238080, 367789036368668065792, 369632378075366883328, 371473384976535126016, 373312077427860963328, 375148475472301981696, 376982598846920065024, 378814466989523861504, 380644099045124669440, 382471513872212295680, 384296730048857243648, 386119765878644736000, 387940639396446863360, 389759368374037184512, 391575970325554528256, 393390462512819077120, 395202861950507941888, 397013185411192324096, 398821449430242689024, 400627670310604832768, 402431864127452610560, 404234046732719226880, 406034233759512199168, 407832440626415927296, 409628682541684162560, 411422974507327225856, 413215331323095810048, 415005767590365888512, 416794297715926237184, 418580935915673878528, 420365696218216857600, 422148592468390969344, 423929638330689388544, 425708847292610772992, 427486232667926298624, 429261807599868379136, 431035585064244871168, 432807577872478175232, 434577798674574213120, 436346259962020954112, 438112974070620618752, 439877953183255756800, 441641209332591624192, 443402754403717218304, 445162600136725757952, 446920758129237426176, 448677239838864375808]
def ctrNums_13 : List ℤ := [453936739796682801152, 455686628233978249216, 457434895658842587136, 459181552737627275264, 460926610012469329920, 462670077903355183104, 464411966710139584512, 466152286614521511936, 467891047681977810944, 469628259863656398848, 471363932998228639744, 473098076813703708672, 474830700929204486144, 476561814856706949120, 478291428002743189504]
def ctrNums_14 : List ℤ := [483471355270509887488, 485195057304798167040, 486917304065829371904, 488638104361336766464, 490357466904597889024, 492075400315880800256, 493791913123861495808, 495507013767013138432, 497220710594968027136, 498933011869853220864, 500643925767599816704, 502353460379226931200, 504061623712100974592, 505768423691170676736, 507473868160178388992, 509177964882848579584, 510880721544053456896, 512582145750956834816]
def ctrNums_15 : List ℤ := [517678498575290728448, 519374667521299316736, 521069540921753468928, 522763125940415365120, 524455429670770180096, 526146459137010696192, 527836221295004286976, 529524723033242730496, 531211971173774262272, 532897972473119440896, 534582733623170433024, 536266261252074373120, 537948561925100863488, 539629642145494728704, 541309508355312844800, 542988166936247402496, 544665624210433769472, 546341886441245179904, 548016959834073268224, 549690850537095102464, 551363564642027241472, 553035108184866816000, 554705487146620026880, 556374707454018453504, 558042774980222713856, 559709695545514917888, 561375474917979324416, 563040118814171398144, 564703632899775987712, 566366022790254559232, 568027294051481550848, 569687452200370831360, 571346502705490952192, 573004450987671420928, 574661302420598292480, 576317062331400585216, 577971736001226866688, 579625328665813188608, 581277845516041191424, 582929291698487689216, 584579672315965603840, 586228992428056117248, 587877257051632566272, 589524471161375817728, 591170639690282303488, 592815767530163142656, 594459859532135923712, 596102920507109539840, 597744955226260242432, 599385968421501665280, 601025964785946066944, 602664948974360985600, 604302925603615932416, 605939899253124497408]
def ctrNums_16 : List ℤ := [610844847564555026432, 612477854355176554496, 614109880516270620672, 615740930411420188672, 617371008369661706240, 619000118685877010432, 620628265621178810368, 622255453403290796032, 623881686226921586688, 625506968254134222848, 627131303614709366784, 628754696406504046592, 630377150695804108800, 631998670517673394176, 633619259876296097792, 635238922745314803712, 636857663068165111808, 638475484758402662400, 640092391700028719104, 641708387747808411648, 643323476727586750464, 644937662436598743040, 646550948643775578112, 648163339090046877696, 649774837488638230528, 651385447525365579776, 652995172858923974656, 654604017121173831680, 656211983917422608384, 657819076826702807040, 659425299402046177280, 661030655170753855488, 662635147634663489536, 664238780270412300288, 665841556529696866304, 667443479839529500672, 669044553602490302464, 670644781196977504256, 672244165977452838912, 673842711274685202432, 675440420395989073920, 677037296625462542336, 678633343224219435008, 680228563430620528640, 681822960460500566016, 683416537507392651264, 685009297742749761536, 686601244316163375104, 688192380355580002304, 689782708967512997888, 691372233237253718016, 692960956229079269376, 694548880986457374720, 696136010532248485888, 697722347868906061824, 699307895978673700864, 700892657823780175872, 702476636346631847936, 704059834470002458624, 705642255097221349376, 707223901112357879808, 708804775380405452800, 710384880747461738496, 711964220040907325440, 713542796069582012416, 715120611623959265280, 716697669476317921280, 718273972380912713728, 719849523074141519872, 721424324274711560192, 722998378683803631616, 724571688985233326080, 726144257845611724800, 727716087914502553600, 729287181824579600384, 730857542191779676160, 732427171615455838208]
def ctrNums_17 : List ℤ := [737131699973267128320, 738698431289938804736, 740264444416306053120, 741829741855321489408, 743394326094372143104, 744958199605418131456, 746521364845129629696, 748083824255022923776, 749645580261593448448]
def ctrNums_18 : List ℤ := [754326651903796445184, 755885618266235207680, 757443893137110466560, 759001478855525924864, 760558377746461097984, 762114592120893341696, 763670124275919093760, 765224976494873411584, 766779151047447805952, 768332650189807419392, 769885476164706762752, 771437631201603223552, 772989117516771229696, 774539937313413136384, 776090092781769719808, 777639586099230539776, 779188419430440894464, 780736594927409168384, 782284114729613131776, 783830980964103749632, 785377195745608990720, 786922761176636588032, 788467679347574702080, 790011952336792453120, 791555582210739011584, 793098571024041508864, 794640920819601768448, 796182633628693168128, 797723711471054225408, 799264156354984148992, 800803970277434195968, 802343155224100470784, 803881713169515020288, 805419646077135224832, 806956955899433582592, 808493644577985134592, 810029714043555545088, 811565166216186691584, 813100003005282123776, 814634226309692391424, 816167838017797750784, 817700840007591526400, 819233234146762031104, 820765022292773306368, 822296206292945731584, 823826787984535584768, 825356769194813423616, 826886151741142073344, 828414937431053697024, 829943128062325686272, 831470725423057338368, 832997731291742863360, 834524147437347274752, 836049975619377692672, 837575217587957923840, 839099875083898585088, 840623949838768930816, 842147443574967631872, 843670358005791064064, 845192694835504218112, 846714455759407677440, 848235642463905382400, 849756256626572001280, 851276299916219514880, 852795773992961835008, 854314680508281126912, 855833021105091248128, 857350797417801842688, 858868011072381911040, 860384663686421676032, 861900756869194842112, 863416292221720199168, 864931271336822177792, 866445695799190749184, 867959567185441456128, 869472887064174395392, 870985656996032544768, 872497878533759696896, 874009553222257868800, 875520682598644449280, 877031268192307642368, 878541311524963483648, 880050814110709972992, 881559777456082386944, 883068203060107149312, 884576092414355963904, 886083447002998767616, 887590268302856552448, 889096557783453532160, 890602316907068522496, 892107547128787107840, 893612249896551317504, 895116426651211137024, 896620078826573529088, 898123207849451978752, 899625815139715645440, 901127902110337859584, 902629470167444226048, 904130520710360203264, 905631055131658027008, 907131074817204027392, 908630581146204504064, 910129575491252256768, 911628059218371149824, 913126033687062511616, 914623500250348519424, 916120460254817812480, 917616915040668352512, 919112865941751332864, 920608314285614825472, 922103261393545592832]
def ctrNums : List (List ℤ) := [ctrNums_0, ctrNums_1, ctrNums_2, ctrNums_3, ctrNums_4, ctrNums_5, ctrNums_6, ctrNums_7, ctrNums_8, ctrNums_9, ctrNums_10, ctrNums_11, ctrNums_12, ctrNums_13, ctrNums_14, ctrNums_15, ctrNums_16, ctrNums_17, ctrNums_18]
def sizes : List ℕ := [8, 4, 4, 5, 8, 6, 22, 6, 34, 8, 10, 8, 58, 15, 18, 54, 77, 9, 111]
def nw (w : Fin 19) : ℕ := sizes.getD w.val 0
noncomputable def ctrW (w : ℕ) (i : ℕ) : ℝ := (get2 ctrNums w i : ℝ) / 2 ^ 60
noncomputable def S0 : ℝ := (436849163854938112 : ℝ) / 2 ^ 60
/-- The cross row sums `r_w` (units `2^-64`). -/
def rNums : List ℤ := [2, 2, 123, 42102, 9470082, 158683158, 41011557704, 123243141530, 4967032693887, 9588519442256, 9588519442228, 3214, 694013, 2067386, 6391453, 79148145, 996199784, 1330787092, 1330787092]
noncomputable def r (w : Fin 19) : ℝ := (rNums.getD w.val 0 : ℝ) / 2 ^ 64
noncomputable def μw : Fin 19 → ℝ := ![(w0Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w1Mu : ℝ) / 2 ^ 64, (w2Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w3Mu : ℝ) / 2 ^ 64, (w4Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w5Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w6Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w7Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w8Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w9Mu : ℝ) / 2 ^ 64, (w10Mu : ℝ) / 2 ^ 64, (w11Mu : ℝ) / 2 ^ 64, (w12Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w13Mu : ℝ) / 2 ^ (64 + 2 * 12) / ((4096 : ℕ) / 2 ^ 12 : ℝ) ^ 2, (w14Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w15Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w16Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w17Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2, (w18Mu : ℝ) / 2 ^ (64 + 2 * 8) / ((256 : ℕ) / 2 ^ 8 : ℝ) ^ 2]
/-- The margin `μ_c` (units `2^-64`). -/
def mucNum : ℤ := 172086680741656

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
    (hW : ∀ i < 10, ∀ j < 10, near 8 i j → |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) - (symm (bandUp 8 w10mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w10rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 10, ∑ j ∈ (range 10).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 10 i) (ctrW 10 j)| ≤
      (w10farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 10 → ℝ) :
    μw 10 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 10, ∑ j : Fin 10, wheelForm Z S0 (ctrW 10 i) (ctrW 10 j) * x i * x j :=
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
    (hW : ∀ i < 58, ∀ j < 58, near 8 i j → |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) - (symm (bandUp 8 w12mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w12rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 58, ∑ j ∈ (range 58).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 12 i) (ctrW 12 j)| ≤
      (w12farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 58 → ℝ) :
    μw 12 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 58, ∑ j : Fin 58, wheelForm Z S0 (ctrW 12 i) (ctrW 12 j) * x i * x j :=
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
    (hW : ∀ i < 77, ∀ j < 77, near 8 i j → |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) - (symm (bandUp 8 w16mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w16rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 77, ∑ j ∈ (range 77).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)| ≤
      (w16farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 77 → ℝ) :
    μw 16 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 77, ∑ j : Fin 77, wheelForm Z S0 (ctrW 16 i) (ctrW 16 j) * x i * x j :=
  fin_of_nat_form _ (fun i j => wheelForm Z S0 (ctrW 16 i) (ctrW 16 j)) (fun _ _ => rfl) _
    (w16_form _ (fun _ _ => wheelForm_symm Z _ _ _) hW hF) x

theorem loc17 {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < 9, ∀ j < 9, near 8 i j → |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) - (symm (bandUp 8 w17mbT.get2) i j : ℝ) / 2 ^ 64| ≤
      |(symm (bandUp 8 w17rbT.get2) i j : ℝ)| / 2 ^ 64)
    (hF : ∀ i < 9, ∑ j ∈ (range 9).filter (fun j => ¬ near 8 i j), |wheelForm Z S0 (ctrW 17 i) (ctrW 17 j)| ≤
      (w17farT.get2 i 0 : ℝ) / 2 ^ 64) (x : Fin 9 → ℝ) :
    μw 17 * ∑ i, x i ^ 2 ≤ ∑ i : Fin 9, ∑ j : Fin 9, wheelForm Z S0 (ctrW 17 i) (ctrW 17 j) * x i * x j :=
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

/-- **§ 7.4, S = 0.37890625, X = 100000000: `W ⪰ μ_c I` on the 465 wheels**, under the boxes of the windows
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

end Topimatic.WindowsByMargin_n1_0_37890625_100000000
