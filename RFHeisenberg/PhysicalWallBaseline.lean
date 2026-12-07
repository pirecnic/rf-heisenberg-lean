import RFHeisenberg.WallCenteredBaseline
import RFHeisenberg.WallQuarticMoment
import RFHeisenberg.BlockQuarticCovariance

/-! The common random baseline on a true pinned cell, with a deterministic
center and an unconditional even-moment bound at all sufficiently small
positive disorder ratios. -/
namespace RFHeisenberg.Collar
open Real Wall Filter MeasureTheory
open scoped Topology
noncomputable section

theorem physical_wall_baseline_moment (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {N : ℕ} (ht : 0<t) (ht₁ : t≤1)
      (hN : wallWidth t≤N) (_ : wallReadRadius t<wallWidth t),
      let hw := (wallWidth_bounds ht ht₁).1
      let w := wallWidth t
      let W := (w:ℝ)^(d-2)
      let μ := wallMass t
      let r := wallReadRadius t
      let ν := squareFieldLaw (Site d N) 1
      let n := 2*v+2
      ∃ m : Seed.Cell d → ℝ, ∀ j,
        let Z (g : Field d N) := |rectBaseline hw hN j μ t δ r g-m j|/W
        Integrable (fun g => Z g^n) ν ∧ (∫ g,Z g^n ∂ν)≤(C*t^(1/2:ℝ))^n := by
  obtain ⟨b,hb,H⟩ := readFourthAt_centered_moment d hd v
  let A := (coordinateDamping v)⁻¹^8*b
  have hA : 0≤A := mul_nonneg (by positivity) hb
  obtain ⟨Q,hQ,Hq⟩ := wall_fourth_moment_of_fixed_angles d hd v hA
  obtain ⟨C,hC,HC⟩ := rectBaseline_centered_moment_of_quartic d hd hδ v hQ
  refine ⟨C,hC,?_⟩
  filter_upwards [Hq] with t hq
  intro N ht ht₁ hN hr hw w W μ r ν n
  let owner := rectangularOwner (d:=d) hw hN
  let P := blockSites owner
  let E := blockLiveSlots owner
  refine ⟨fun j => baselineCenter μ t r (P j) (E j),?_⟩
  intro j Z
  have hsize : ((P j).card:ℝ)≤(2*(wallWidth t:ℝ))^d := by exact_mod_cast rect_block_sites_card (d:=d) hw hN j
  have he : E j⊆edgeSlotsBasedIn (P j) := by
    intro e he
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,?_⟩,Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  have hangle := readFourthMean_continuous hd μ r (P j) (E j)
  apply HC ht ht₁ hN hr j
  · exact (continuous_const.mul (hangle.sub continuous_const)).div_const W
  · apply hq (P j) (E j) hsize
    intro s
    have hi := H hm hm₁ hmN s r (P j) (E j) he
    dsimp only at hi
    apply hi.trans_eq
    congr 1
    push_cast
    dsimp [A,r];ring

end
end RFHeisenberg.Collar
