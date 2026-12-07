import RFHeisenberg.WallBaselineReads
import RFHeisenberg.BlockBaselineMeasurable
import RFHeisenberg.WallNormalMark

/-! A single actual local mark for both samples. The absolute centered
baseline is inserted by definition on every field, including any sample at
which a probabilistic Taylor majorant happens to fail. -/
namespace RFHeisenberg.Collar
open Real Seed Wall
noncomputable section
variable {d N w : ℕ}

def combinedWallMark (hw : 0<w) (hN : w≤N) (μ t δ W : ℝ) (r : ℕ)
    (m : Cell d → ℝ) (Z : Cell d → Field d N → ℝ) (v : Cell d) (g : Field d N) :=
  Z v g+|rectBaseline hw hN v μ t δ r g-m v|/W

/-- The true combined mark is Borel and reads just one coarse layer, even at
the cutoff equality. No moment premise is needed for these assertions. -/
theorem combinedWallMark_regular (hd : 0<d) (hw : 0<w) (hN : w≤N) (μ t δ W : ℝ) (r : ℕ)
    (hr : r<w) (hW : 0<W) (m : Cell d → ℝ) (Z : Cell d → Field d N → ℝ)
    (hZ : ∀ v, Measurable (Z v)) (h₀ : ∀ v g, 0≤Z v g)
    (hread : ∀ v g h, (∀ y∈rectMarkReads hw hN v 1, g y=h y) → Z v g=Z v h) :
    let M := combinedWallMark hw hN μ t δ W r m Z
    (∀ v, Measurable (M v)) ∧ (∀ v g,0≤M v g) ∧
    ∀ v g h, (∀ y∈rectMarkReads hw hN v 1, g y=h y) → M v g=M v h := by
  intro M
  constructor
  · intro v
    have hB : Measurable (rectBaseline hw hN v μ t δ r) := physicalBlockBaseline_measurable hd _ _ μ t δ r
    exact (hZ v).add (((hB.sub measurable_const).abs).div_const W)
  constructor
  · intro v g
    exact add_nonneg (h₀ v g) (div_nonneg (abs_nonneg _) hW.le)
  · intro v g h hg
    dsimp only [M,combinedWallMark]
    rw [hread v g h hg,rectBaseline_reads hd hw hN v μ t δ hr g h hg]

/-- The observed variational premise follows for every unit-square field
from the single-chart normal energy mark. No almost-everywhere estimate on
a field-dependent rotated sample is required. -/
theorem observed_near_of_normal_mark (hd : 0<d) (hw : 2≤w) (hN : w≤N) {J : ℝ} (hJ : J≠0)
    (μ δ : ℝ) (r : ℕ) (hr : r<w) (c C W : ℝ) (hW : 0<W)
    (m : Cell d → ℝ) (Z : Cell d → Field d N → ℝ) (h₀ : ∀ v g,0≤Z v g)
    (hread : ∀ v g h, (∀ y∈rectMarkReads (by omega : 0<w) hN v 1, g y=h y) → Z v g=Z v h)
    (hZ : ∀ v, Measurable (Z v))
    (hnorm : ∀ g : Field d N, (∀ x i, |g x i|≤1) → ∀ (a : Config d N) (v : Cell d),
      c*rectCost a (by omega) hN v-W*Z v g ≤
        normalBlockEnergy (rectangularOwner (by omega) hN) v μ (1/J) δ r g a ∧
      normalBlockEnergy (rectangularOwner (by omega) hN) v μ (1/J) δ r g a ≤
        C*rectCost a (by omega) hN v+W*Z v g)
    (g : Field d N) (hg : ∀ x i, |g x i|≤1) (o : Wall.Cell d N w) :
    let M := combinedWallMark (by omega) hN μ (1/J) δ W r m Z
    observedNearBounds (by omega) hN o J μ (1/J) δ r c C W (rotatedMarkEnvelope (by omega) hN 1 M) g := by
  intro M
  have HM := combinedWallMark_regular hd (by omega) hN μ (1/J) δ W r hr hW m Z hZ h₀ hread
  apply observed_near_of_block_bounds hd hw hN hJ μ δ r 1 hr c C W hW.le m M HM.2.2 _ g hg o
  intro j hj a v
  let B := rectBaseline (by omega) hN v μ (1/J) δ r j
  let E := normalBlockEnergy (rectangularOwner (by omega) hN) v μ (1/J) δ r j a
  have Hz : 0≤W*Z v j := mul_nonneg hW.le (h₀ v j)
  have Hm : W*M v j = W*Z v j+|B-m v| := by dsimp only [M,combinedWallMark,B];field_simp
  obtain ⟨he₁,he₂⟩ := hnorm j hj a v
  change _≤E at he₁
  change E≤_ at he₂
  change _≤B+E ∧ B+E≤_
  have hv := le_abs_self (B-m v)
  have hneg := neg_abs_le (B-m v)
  constructor <;> nlinarith only [he₁,he₂,Hm,hv,hneg,Hz,abs_nonneg (B-m v)]

end
end RFHeisenberg.Collar
