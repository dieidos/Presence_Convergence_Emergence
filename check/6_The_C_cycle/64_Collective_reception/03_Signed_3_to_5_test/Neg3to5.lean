/- The signed 3 → 5 test of the collective reception (§ 6.4, S = 6/5, five translates), with A12 (SignedGluingCases, A12_13 and A12_17).
Principal attachment: T10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_17_GramBlocks
import Proof.«1_Framework».T01_07_NewPivots

/-! # The signed 3 → 5 test (S = 6/5, five translates): the 5 × 5 matrix of the smoothed density, known in boxes (Arb), satisfies `W ⪰ μ I`, checked by the kernel.

The boxes are those of the published ball computation, rounded outward to the scale `2^P`.
Only the final inequality is checked here; the boxes themselves come from Arb and the closed
bounds of the computation. No `sorry`, no `axiom`, no `native_decide`. -/

open Finset Topimatic Topimatic.GramCertificate

namespace Topimatic.SignedGluingCasesBad

def gramP : ℕ := 128
def gramQ : ℕ := 80
def gramN : ℕ := 5
/-- Midpoints `⌊mid · 2^P⌋`. -/
def gramMid : List (List ℤ) := [[766803089764923479727139044840842635565, 821219765110989151279822699142309108568, 830360373442698690650451535881678604302, 827042447996277502712051186270780097466, 810701417618674091413812689304008322530], [821219765110989151279822699142309108568, 853749281418705966532182286723789810412, 874289517871289981460880642231423816740, 881154653762337806891928506439884830578, 873363121652720533207254505739985527328], [830360373442698690650451535881678604302, 874289517871289981460880642231423816740, 905974293244929361650176487252071899460, 923256387149500498412645147216137713988, 924706873209614374973930887979912738001], [827042447996277502712051186270780097466, 881154653762337806891928506439884830578, 923256387149500498412645147216137713988, 950753255785183644065450819561455228867, 961770614884865871102600203188810290348], [810701417618674091413812689304008322530, 873363121652720533207254505739985527328, 924706873209614374973930887979912738001, 961770614884865871102600203188810290348, 982268919226308387318169584002896979096]]
/-- Radii `⌈rad · 2^P⌉ + 1`. -/
def gramRad : List (List ℤ) := [[186774318593, 185481768193, 181657538817, 175458234881, 167133004033], [185481768193, 186774318593, 185481768193, 181657538817, 175458234881], [181657538817, 185481768193, 186774318593, 185481768193, 181657538817], [175458234881, 181657538817, 185481768193, 186774318593, 185481768193], [167133004033, 175458234881, 181657538817, 185481768193, 186774318593]]
/-- Column `i` of the factor `C` (scale `2^q`), entries `k ≤ i`. -/
def gramCols : List (List ℤ) := [[1854600851027157088464433], [1901817327446515009473043, 223419013484761566514590], [1922985555547183946308827, 438090004056331151942554, 36518788205028940408103], [1915301755944130419611542, 635471223642496145093868, 105830085888328470208996, 7042767130982651774758], [1877458469602555528945751, 807822902645919257692419, 201570816041333625871477, 27456315634021062026907, 231452617363041275514]]
/-- The certified margin, in units `2^-P`. -/
def gramMu : ℤ := 9339892688541805251358438643884

def get2 (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

/-- The uniform shift `σ` (units `2^-P`). -/
def gramSigma : ℤ := 9339892688541806459533782054720

theorem signed_3_to_5_gramCheck : gramCheck gramN gramP gramQ (get2 gramMid) (get2 gramRad) (fun _ => gramSigma)
    (bandC gramN (fun k i => get2 gramCols i k)) gramMu = true := by decide +kernel

/-- **The signed 3 to 5 matrix, read by T12.** For every symmetric matrix in the boxes:
`σ I + Cᵀ C` is a sum of blocks (`BlockSum`) and `W ⪰ (μ / 2^P) I`. -/
theorem signed_3_to_5_blocks (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hW : ∀ i < gramN, ∀ j < gramN, |W i j - (symm (get2 gramMid) i j : ℝ) / 2 ^ gramP| ≤
      |(symm (get2 gramRad) i j : ℝ)| / 2 ^ gramP) (x : ℕ → ℝ) :
    (gramMu : ℝ) / 2 ^ gramP * ∑ i ∈ range gramN, x i ^ 2 ≤ qform gramN W x :=
  (gramCheck_blocks signed_3_to_5_gramCheck W hWs hW).2 x

/-- The five centres `c + k/5`, `k = −2, …, 2`, with `c` the published centre (36 decimals). -/
noncomputable def centres35 (i : ℕ) : ℝ := 9878218713195596715481518238918202175610 / 10 ^ 36 + ((i : ℝ) - 2) / 5

/-- **The signed 3 → 5 test, on the Weil form of ζ.** If the entries of the Weil form `Bw` of the
five translates (S = 6/5) lie in the boxes (the ball computation from the primes), then the form is
`⪰ (μ / 2^P) I`; the symmetry is `Bw_symm`. -/
theorem signed_3_to_5_weil {ι : Type*} (Z : Spectrum ι)
    (hW : ∀ i < gramN, ∀ j < gramN, |NewPivots.Bw Z (6 / 5) centres35 i j - (symm (get2 gramMid) i j : ℝ) / 2 ^ gramP| ≤
      |(symm (get2 gramRad) i j : ℝ)| / 2 ^ gramP) (x : ℕ → ℝ) :
    (gramMu : ℝ) / 2 ^ gramP * ∑ i ∈ range gramN, x i ^ 2 ≤ qform gramN (NewPivots.Bw Z (6 / 5) centres35) x :=
  signed_3_to_5_blocks _ (NewPivots.Bw_symm Z (6 / 5) centres35) hW x

theorem signed_3_to_5_mu_pos : 0 < gramMu := by decide

end Topimatic.SignedGluingCasesBad

#print axioms Topimatic.SignedGluingCasesBad.signed_3_to_5_blocks
#print axioms Topimatic.SignedGluingCasesBad.signed_3_to_5_weil
