import RFHeisenberg.ObservedD5Scale
import RFHeisenberg.ObservedMarkReads
import RFHeisenberg.WallLocalizationScales

/-! Polynomial error probability for the physical observed-block parameters. -/
namespace RFHeisenberg.Collar
open Chaining Filter MeasureTheory Seed
open scoped ENNReal

/-- The actual fixed-threshold exceptional event at unit field and coupling
`1/l` has quadratic probability once the same near-energy mark is shown to
be local and to have the manuscript's twelfth-moment estimate. The constant
and disorder threshold are chosen before the box and observed block. -/
theorem observed_probability_of_local_mark {d : ℕ} (hd : 5 ≤ d)
    {c C κ p D : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκ' : κ ≤ axisThreshold d) (hp : (d:ℝ) < p) (hD : 0 < D) (k : ℕ) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∃ l₀ : ℝ, 0 < l₀ ∧
    ∀ {l : ℝ} (hl : 0 < l) (_ : l ≤ l₀) (hl₁ : l ≤ 1)
      {N : ℕ} (hN : wallWidth l ≤ N) (o : Wall.Cell d N (wallWidth l))
      (δ : ℝ) (Z : Cell d → Field d N → ℝ),
      let hw := (Wall.wallWidth_bounds hl hl₁).1
      let W := (wallWidth l : ℝ)^(d-2)
      let ν := squareFieldLaw (Site d N) 1
      (∀ v, Measurable (Z v)) → (∀ v g, 0 ≤ Z v g) →
      (∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y = g' y) → Z v g = Z v g') →
      (∀ v, eLpNorm (fun g => Z v g ^ 12) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (D*l^4)) →
      (∀ᵐ g ∂ν, observedNearBounds hw hN o l⁻¹ (wallMass l) l δ (wallReadRadius l)
        c C W Z g) →
      ν.real (observedBad hw hN o (κ*W) l⁻¹ (wallMass l) l δ (wallReadRadius l)) ≤ CP*l^2 := by
  let β := c*((7:ℝ)⁻¹^d*κ)/4
  let B := c*((7:ℝ)⁻¹^d*κ)/32
  let A := (((2*k+1:ℕ):ℝ)^d*animalBoundCoeff d p)
  let K := |A| * D / B^12
  have hβ : 0 < β := by dsimp [β]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hP := (allSizesConstants_pos (d:=d) (by omega)).1
  obtain ⟨s,hs,_,Hread⟩ := wall_read_radius_fits
  have Hsurg := wallWidth_tendsto.eventually
    (eventual_observed_bad_probability_power (d:=d) (by omega) c C hc hC
      (q:=12) (by decide))
  have Hwidth := wallWidth_tendsto.eventually_ge_atTop 2
  have Hev := (((((Hsurg.and Hwidth).and (eventual_wall_contour_threshold (d:=d)
    (by omega) hβ)).and (wall_contour_exponential_le_power (d:=d) (by omega) hβ 2)).and
    (wall_seed_cube_root_power_le d 2)).and (Ioo_mem_nhdsGT hs))
  obtain ⟨l₀,hl₀,hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp Hev
  refine ⟨K+allSizesPrefactor d, add_nonneg hK hP.le, l₀, hl₀, ?_⟩
  intro l hl hl₀' hl₁ N hN o δ Z hw W ν hm hz hre hmom hnear
  obtain ⟨⟨⟨⟨⟨HG, hw₂⟩, Ht⟩, He⟩, HF⟩, hls⟩ := hall ⟨hl,hl₀'⟩
  let F := (seedTubeFactor d (shellLayers (wallWidth l)):ℝ)
  let τ := κ*W
  let u := l⁻¹*(c*((7:ℝ)⁻¹^d*τ)/4)
  let b := c*((7:ℝ)⁻¹^d*τ)/(32*W*F)
  have hJ := inv_pos.mpr hl
  have hF : 0 < F := by dsimp [F,seedTubeFactor]; positivity
  have hW : 0 < W := pow_pos (Nat.cast_pos.mpr hw) _
  have hτ : 0 < τ := mul_pos hκ hW
  have hu : l⁻¹*(β*W) = u := by dsimp [β,u,τ]; ring
  have hb : b=B/F := by dsimp [b,B,τ]; field_simp [hW.ne']
  have hjl : l⁻¹*l=1 := inv_mul_cancel₀ hl.ne'
  have hthreshold := Ht l⁻¹ hJ
  have htail := He l⁻¹ hJ
  dsimp only at hthreshold htail
  rw [hjl] at hthreshold htail
  change _ ≤ l⁻¹*(β*W) at hthreshold
  rw [hu] at hthreshold
  change allSizesPrefactor d * Real.exp (-(allSizesRate d / 2) *
    ((l⁻¹*(β*W)) / _) ^ 2) ≤ _ at htail
  rw [hu] at htail
  have hh := HG hw₂ hN o τ l⁻¹ (wallMass l) l δ 1 W hτ
    (mul_le_mul_of_nonneg_right hκ' hW.le) hJ (by norm_num) hW (wallReadRadius l)
    (by have hh := Hread hl (le_of_lt hls.2); omega) Z (2*k) p (D*l^4)
    hthreshold hp (by positivity) hm hz
    (rectMark_rangeIndependent_of_local hw hN k Z hm hre (by norm_num)) hmom hnear
  have hpower : (l^(1/3:ℝ))^12 = l^4 := by
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have hF12 : F^12*l^4 ≤ l^2 := by
    change (F*l^(1/3:ℝ))^12 ≤ l^2 at HF
    simpa only [mul_pow,hpower] using HF
  have hmark : A*(D*l^4)/b^12 ≤ K*l^2 := by
    rw [hb]
    calc
      _ ≤ |A| * (D*l^4)/(B/F)^12 := by gcongr; exact le_abs_self _
      _ = K*(F^12*l^4) := by dsimp [K]; rw [div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hF12 hK
  have hbpos : 0 < b^12 := by rw [hb]; positivity
  have hmarkE := ENNReal.ofReal_le_ofReal hmark
  rw [ENNReal.ofReal_div_of_pos hbpos] at hmarkE
  have hbound := hh.trans (add_le_add hmarkE (ENNReal.ofReal_le_ofReal htail))
  rw [← ENNReal.ofReal_add (mul_nonneg hK (sq_nonneg l)) (mul_nonneg hP.le (sq_nonneg l)),
    ← add_mul] at hbound
  simpa only [Measure.real, ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hK hP.le) (sq_nonneg l))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end RFHeisenberg.Collar
