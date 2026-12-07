import RFHeisenberg.WallBaselineExpansion
import RFHeisenberg.WallQuarticScale
import RFHeisenberg.BlockBaselineMeasurable

/-! Combining the two centered polynomial coefficients with the error in the
actual accepted block energy. The resulting mark is the absolute fluctuation
of the physical baseline itself, so that its dependence range is preserved. -/
namespace RFHeisenberg.Collar
open MeasureTheory Real Wall
noncomputable section
variable {d N : ℕ}

def quarticAngularMean (μ : ℝ) (r : ℕ) (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N))
    (g : Field d N) := endpointMean (readEnergyFourthAt μ r P E g)

def baselineCenter (μ t : ℝ) (r : ℕ) (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)) :=
  let ν := squareFieldLaw (Site d N) 1
  t^2*(∫ g, readBlockQuadratic μ r P E g ∂ν)+t^4*(∫ g, quarticAngularMean μ r P E g ∂ν)-
    blockWellMean P μ t

private theorem four_moment (n : ℕ) (hn : 0<n)
    (F : Field d N → ℝ) (hm : Measurable F) (Z : Fin 4 → Field d N → ℝ) (b : Fin 4 → ℝ)
    (hb : ∀ i,0≤b i) (hz : ∀ i g,0≤Z i g) (hc : ∀ i, Continuous (Z i))
    (hM : ∀ i, (∫ g, Z i g^n ∂squareFieldLaw (Site d N) 1)≤(b i)^n)
    (hF : ∀ᵐ g ∂squareFieldLaw (Site d N) 1, |F g|≤∑ i,Z i g) :
    Integrable (fun g => |F g|^n) (squareFieldLaw (Site d N) 1) ∧
      (∫ g, |F g|^n ∂squareFieldLaw (Site d N) 1)≤(∑ i,b i)^n := by
  let ν := squareFieldLaw (Site d N) 1
  have hi : Integrable (fun g => (∑ i,Z i g)^n) ν :=
    integrable_continuous_square (by norm_num) ((continuous_finset_sum _ fun i _ => hc i).pow n)
  have hdom := hF.mono fun g hg => pow_le_pow_left₀ (abs_nonneg _) hg n
  constructor
  · apply hi.mono' ((hm.abs.pow_const _).aestronglyMeasurable)
    filter_upwards [hdom] with g hg
    rwa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]
  · apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) hi hdom).trans
    exact moment_sum_le ν n hn Z b hb hz
      (fun i => integrable_continuous_square (by norm_num) ((hc i).pow n)) hM

theorem rectBaseline_centered_moment_of_quartic (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ)
    {A : ℝ} (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {t : ℝ} (ht : 0<t) (ht₁ : t≤1) (hN : wallWidth t≤N)
      (_ : wallReadRadius t<wallWidth t) (j : Seed.Cell d),
      let hw := (wallWidth_bounds ht ht₁).1
      let P := blockSites (rectangularOwner (d:=d) hw hN) j
      let E := blockLiveSlots (rectangularOwner (d:=d) hw hN) j
      let W := (wallWidth t:ℝ)^(d-2)
      let μ := wallMass t
      let r := wallReadRadius t
      let n := 2*v+2
      let ν := squareFieldLaw (Site d N) 1
      let Q := quarticAngularMean μ r P E
      let U := fun g => t^4*(Q g-∫ h,Q h ∂ν)/W
      Continuous U → (∫ g, (U g)^n ∂ν)≤(A*t^(1/2:ℝ))^n →
      Integrable (fun g => (|rectBaseline hw hN j μ t δ r g-baselineCenter μ t r P E|/W)^n) ν ∧
      (∫ g, (|rectBaseline hw hN j μ t δ r g-baselineCenter μ t r P E|/W)^n ∂ν)
        ≤(C*t^(1/2:ℝ))^n := by
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  obtain ⟨B,hB,HB⟩ := wall_diagonal_expansion d hd hδ v
  obtain ⟨D,hD,HD⟩ := wall_baseline_potential d hd hδ n hn
  obtain ⟨K,hK,HK⟩ := normalized_read_block_quadratic_moment d hd v
  let K' := 1+K
  have hk' : 0≤K' := by dsimp [K'];positivity
  have hkn : K≤K'^n := by
    apply (show K≤K' by dsimp [K'];linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤K' by dsimp [K'];linarith) hn
  refine ⟨B+D+K'+A,by positivity,?_⟩
  intro N t ht ht₁ hN hr j hw P E W μ r n' ν Q U hUc hUI
  obtain ⟨Y,hYc,hY₀,hYI,hY⟩ := HB ht ht₁ hN j
  obtain ⟨Z,hZc,hZ₀,_,hZI,hZ⟩ := HD ht ht₁ hN hr
  have hW : 0<W := pow_pos (Nat.cast_pos.mpr hw) _
  have hP : (P.card:ℝ)≤(2*(wallWidth t:ℝ))^d := by exact_mod_cast rect_block_sites_card (d:=d) hw hN j
  have hE : E⊆edgeSlotsBasedIn P := by
    intro e he
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,?_⟩,Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  let q := readBlockQuadratic μ r P E
  let V g := t^2*(q g-∫ h,q h ∂ν)/W
  have hVc : Continuous V := (continuous_const.mul ((readBlockQuadratic_continuous ..).sub continuous_const)).div_const W
  have hnEven : Even n := ⟨v+1,by dsimp [n];omega⟩
  have hV : (∫ g, |V g|^n ∂ν)≤(K'*t^2)^n := by
    simp only [hnEven.pow_abs]
    apply (HK ht ht₁ hN P E hP hE).trans
    rw [mul_pow];exact mul_le_mul_of_nonneg_right hkn (by positivity)
  have hU : (∫ g, |U g|^n ∂ν)≤(A*t^(1/2:ℝ))^n := by simpa only [hnEven.pow_abs] using hUI
  let L : Fin 4 → Field d N → ℝ := ![Y,Z j,fun g => |V g|,fun g => |U g|]
  let b : Fin 4 → ℝ := ![B*t,D*t^(1/2:ℝ),K'*t^2,A*t^(1/2:ℝ)]
  have hc (i) : Continuous (L i) := by fin_cases i <;> first | exact hYc | exact hZc j | exact hVc.abs | exact hUc.abs
  have h₀ i g : 0≤L i g := by fin_cases i <;> first | exact hY₀ g | exact hZ₀ j g | exact abs_nonneg _
  have hb i : 0≤b i := by fin_cases i <;> simp [b] <;> positivity
  have hI i : (∫ g, L i g^n ∂ν)≤(b i)^n := by
    fin_cases i <;> first | exact hYI | exact hZI j | exact hV | exact hU
  let F g := (rectBaseline hw hN j μ t δ r g-baselineCenter μ t r P E)/W
  have hm : Measurable F := ((physicalBlockBaseline_measurable (by omega : 0<d) P E μ t δ r).sub measurable_const).div_const W
  have dom : ∀ᵐ g ∂ν, |F g|≤∑ i,L i g := by
    filter_upwards [hY,ae_field_in_square (Site d N) (by norm_num : (0:ℝ)<1)] with g hdiag hg
    let chart y := acceptedLocalCorrection μ t δ r y g
    let diag := endpointMean (acceptedDiagonalAt μ t δ r P E g)
    let pot := blockPotentialMean P μ t δ r g
    let mean := blockWellMean P μ t
    have hid : rectBaseline hw hN j μ t δ r g=diag-pot := physicalBlockBaseline_eq P E g t chart
      (fun x => acceptedLocalCorrection_C1 (by omega) ..) (fun x => acceptedCorrection_periodic μ t δ r x g)
    have h₁ : |diag-(t^2*q g+t^4*Q g)|≤W*Y g := hdiag
    have h₂ : |pot-mean|≤W*Z j g := hZ j g (fun x i => abs_le.mpr (hg x i))
    let R := (diag-(t^2*q g+t^4*Q g))/W
    let S := (pot-mean)/W
    have hR : |R|≤Y g := by dsimp [R];rw [abs_div,abs_of_pos hW,div_le_iff₀ hW];exact h₁.trans_eq (mul_comm ..)
    have hS : |S|≤Z j g := by dsimp [S];rw [abs_div,abs_of_pos hW,div_le_iff₀ hW];exact h₂.trans_eq (mul_comm ..)
    have splitF : F g=R-S+V g+U g := by
      dsimp only [F,R,S,V,U,baselineCenter];rw [hid];dsimp only [q,Q,mean,ν];ring
    rw [splitF,Fin.sum_univ_four]
    exact (abs_add_le ..).trans (add_le_add_right ((abs_add_le ..).trans
      (add_le_add_right ((abs_sub ..).trans (add_le_add hR hS)) _)) _)
  obtain ⟨hfi,hh⟩ := four_moment n hn F hm L b hb h₀ hc hI dom
  simp only [F,abs_div,abs_of_pos hW] at hh hfi
  refine ⟨hfi,?_⟩
  apply hh.trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hb i)
  have ht' : t≤t^(1/2:ℝ) := by
    conv_lhs => rw [←rpow_one t]
    apply rpow_le_rpow_of_exponent_ge ht ht₁;norm_num
  have ht₂ : t^2≤t^(1/2:ℝ) := by
    rw [←rpow_natCast t 2];apply rpow_le_rpow_of_exponent_ge ht ht₁;norm_num
  rw [Fin.sum_univ_four]
  change B*t+D*t^(1/2:ℝ)+K'*t^2+A*t^(1/2:ℝ)≤_
  simp only [add_mul]
  gcongr

end
end RFHeisenberg.Collar
