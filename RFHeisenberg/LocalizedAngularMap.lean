import RFHeisenberg.PhysicalTorqueRemainder
import RFHeisenberg.BondFluxTaylor
import RFHeisenberg.LocalFirstResponse
import RFHeisenberg.AngularChange
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The sitewise conditional fourth-order correction and its actual angular map -/
namespace RFHeisenberg
open MeasureTheory Real Matrix Function Filter Set
open scoped Matrix Topology
noncomputable section
variable {d N : ℕ}

def rawAngleCorrection (μ t : ℝ) (x : Site d N) (g : Field d N) (s : ℝ) :=
  quarticAngleAt t (pinnedAngularJet g μ s) (centeredAngularFourth g μ s) x

def localAngleCorrection (μ t : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) (s : ℝ) :=
  ∫ h, rawAngleCorrection μ t x (readBallField x r g h) s ∂squareFieldLaw (Site d N) 1

def acceptedLocalCorrection (μ t δ : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) : ℝ → ℝ := by
  classical
  exact if angularCutoffPasses (localAngleCorrection μ t r x g) δ
    then localAngleCorrection μ t r x g else fun _ => 0

theorem readBallField_full_box (x : Site d N) {r : ℕ} (hr : N≤r) (g h : Field d N) :
    readBallField x r g h=g := by
  funext y
  have hl : responseRadius x y≤r := by
    unfold responseRadius gridRadius
    apply le_trans _ hr
    apply Finset.sup_le
    intro i _
    have hx := (x i).isLt
    have hy := (y i).isLt
    change ((y i:ℤ)-(x i:ℤ)).natAbs ≤ N
    omega
  simp [readBallField,hl]

/-- Taking the radius at least the side length implements the full-box
correction used in the last energy comparison. -/
theorem localAngleCorrection_full_box (μ t : ℝ) (x : Site d N) {r : ℕ} (hr : N≤r)
    (g : Field d N) : localAngleCorrection μ t r x g=rawAngleCorrection μ t x g := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0<(1:ℝ))
  funext s
  simp [localAngleCorrection,readBallField_full_box x hr]

theorem acceptedLocalCorrection_reads (μ t δ : ℝ) (r : ℕ) (x : Site d N) (g h : Field d N)
    (he : ∀ y, responseRadius x y≤r → g y=h y) :
    acceptedLocalCorrection μ t δ r x g = acceptedLocalCorrection μ t δ r x h := by
  have eq (k : Field d N) : readBallField x r g k=readBallField x r h k := by
    funext y
    by_cases hy : responseRadius x y≤r <;> simp [readBallField,hy,he]
  have hl : localAngleCorrection μ t r x g=localAngleCorrection μ t r x h := by
    funext s;simp only [localAngleCorrection,eq]
  unfold acceptedLocalCorrection
  rw [hl]

private theorem smooth_mulVec {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype α]
    (A : Matrix β α ℝ) (v : E → α → ℝ) (hv : ∀ y, ContDiff ℝ 1 (fun p => v p y)) (x : β) :
    ContDiff ℝ 1 (fun p => (A *ᵥ v p) x) := by
  simp only [Matrix.mulVec,dotProduct]
  exact ContDiff.sum (fun y _ => contDiff_const.mul (hv y))

private theorem raw_correction_smooth (hd : 0<d) (μ t : ℝ) (x : Site d N) :
    ContDiff ℝ 1 (fun p : ℝ × Field d N => rawAngleCorrection μ t x p.2 p.1) := by
  let j (p : ℝ × Field d N) := pinnedAngularJet p.2 μ p.1
  have hf (y : Site d N) : ContDiff ℝ 1 (fun p : ℝ × Field d N => longitudinal p.2 p.1 y) := by
    unfold longitudinal;fun_prop
  have ha (y : Site d N) : ContDiff ℝ 1 (fun p : ℝ × Field d N => transverse p.2 p.1 y) := by
    unfold transverse;fun_prop
  have hu (y) : ContDiff ℝ 1 (fun p => (j p).first y) := smooth_mulVec _ _ ha y
  have hv (y) : ContDiff ℝ 1 (fun p => (j p).second y) :=
    smooth_mulVec _ _ (fun z => (hf z).neg.mul (hu z)) y
  have gu (e) : ContDiff ℝ 1 (fun p => pinnedGradient (j p).first e) := by
    simp only [← pinnedIncidence_mulVec];exact smooth_mulVec _ _ hu e
  have gv (e) : ContDiff ℝ 1 (fun p => pinnedGradient (j p).second e) := by
    simp only [← pinnedIncidence_mulVec];exact smooth_mulVec _ _ hv e
  have hc (y) : ContDiff ℝ 1 (fun p => cubicDivergence (j p).first y) :=
    smooth_mulVec _ _ (fun e => (gu e).pow 3) y
  have hw (y) : ContDiff ℝ 1 (fun p => (j p).third y) :=
    smooth_mulVec _ _ (fun z => ((((hf z).neg.mul (hv z)).sub
      (((ha z).mul ((hu z).pow 2)).div_const 2)).add ((hc z).div_const 6)).add
      ((contDiff_const.mul ((hu z).pow 3)).div_const 6)) y
  have hr (y) : ContDiff ℝ 1 (fun p : ℝ × Field d N => rawFourthTorque p.2 μ p.1 y) := by
    have he : ContDiff ℝ 1 (fun p => ∑ e, pinnedIncidence d N e y *
        (-((pinnedGradient (j p).first e)^2*pinnedGradient (j p).second e/2))) :=
      ContDiff.sum (fun e _ => contDiff_const.mul ((((gu e).pow 2).mul (gv e)).div_const 2).neg)
    simp only [rawFourthTorque,torqueJet_fourth]
    exact (((he.sub (((contDiff_const.mul ((hu y).pow 2)).mul (hv y)).div_const 2)).add
      ((hf y).mul (hw y))).add (((ha y).mul (hu y)).mul (hv y))).sub
        (((hf y).mul ((hu y).pow 3)).div_const 6)
  have hm (y : Site d N) : ContDiff ℝ 1 (fun p : ℝ × Field d N => meanFourthTorque μ p.1 y) := by
    simp only [meanFourthTorque,rawFourthTorque,mean_fourth_torque hd]
    fun_prop
  have hq : ContDiff ℝ 1 (fun p : ℝ × Field d N => centeredAngularFourth p.2 μ p.1 x) :=
    (smooth_mulVec _ _ (fun y => (hr y).sub (hm y)) x).neg
  exact (((contDiff_const.mul (hu x)).add (contDiff_const.mul (hv x))).add
    (contDiff_const.mul (hw x))).add (contDiff_const.mul hq)

theorem rawAngleCorrection_field_continuous (hd : 0<d) (μ t s : ℝ) (x : Site d N) :
    Continuous (fun g => rawAngleCorrection μ t x g s) := by
  let f (p : ℝ × Field d N) := rawAngleCorrection μ t x p.2 p.1
  have h : Continuous f := (raw_correction_smooth hd μ t x).continuous
  change Continuous (f ∘ fun g : Field d N => (s,g))
  exact h.comp (continuous_const.prodMk continuous_id)

theorem rawAngleCorrection_angle_differentiable (hd : 0<d) (μ t : ℝ) (g : Field d N) (x : Site d N) :
    Differentiable ℝ (rawAngleCorrection μ t x g) := by
  let f (p : ℝ × Field d N) := rawAngleCorrection μ t x p.2 p.1
  have h : Differentiable ℝ f := (raw_correction_smooth hd μ t x).differentiable (by norm_num)
  change Differentiable ℝ (f ∘ fun s : ℝ => (s,g))
  exact h.comp (differentiable_id.prodMk (differentiable_const g))

private theorem compact_square_mean_cont (F : ℝ → Field d N → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun s => ∫ g, F s g ∂squareFieldLaw (Site d N) 1) := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let K := Icc (fun (_ : Site d N) (_ : Fin 2) => (-1:ℝ)) (fun _ _ => 1)
  have hK : IsCompact K := isCompact_Icc
  have hk : ∀ᵐ g ∂ν, g∈K := by
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
    exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩
  have h := continuous_parametric_integral_of_continuous (μ:=ν) hF hK
  rwa [Measure.restrict_eq_self_of_ae_mem hk] at h

private theorem compact_square_mean_C1 (F : ℝ → Field d N → ℝ)
    (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    ContDiff ℝ 1 (fun s => ∫ g, F s g ∂squareFieldLaw (Site d N) 1) := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let K := Icc (fun (_ : Site d N) (_ : Fin 2) => (-1:ℝ)) (fun _ _ => 1)
  have hK : IsCompact K := isCompact_Icc
  have hk : ∀ᵐ g ∂ν, g∈K := by
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
    exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩
  let Q (s : ℝ) (g : Field d N) := (fderiv ℝ (Function.uncurry F) (s,g)) (1,0)
  have hQ : Continuous (Function.uncurry Q) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdiff (s : ℝ) (g : Field d N) : HasDerivAt (fun z => F z g) (Q s g) s := by
    exact ((hF.differentiable (by norm_num) (s,g)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s g)))
  have Hd (s : ℝ) : HasDerivAt (fun z => ∫ g, F z g ∂ν) (∫ g, Q s g ∂ν) s := by
    have hcomp : IsCompact (Icc (s-1) (s+1) ×ˢ K) := isCompact_Icc.prod hK
    obtain ⟨B,hB⟩ := (hcomp.image hQ.norm).bddAbove
    have hc (z : ℝ) : Continuous (F z) := hF.continuous.comp (continuous_const.prodMk continuous_id)
    have hc' : Continuous (Q s) := hQ.comp (continuous_const.prodMk continuous_id)
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=F) (F':=Q) (bound:=fun _ => B)
      (show (0:ℝ)<1 by norm_num) (Filter.Eventually.of_forall fun z => (hc z).aestronglyMeasurable)
      (integrable_continuous_square (by norm_num) (hc s)) hc'.aestronglyMeasurable _ (integrable_const _)
      (Filter.Eventually.of_forall fun g z _ => hdiff z g)).2
    filter_upwards [hk] with g hg z hz
    have hh : |z-s|<1 := by simpa [Metric.mem_ball,Real.dist_eq] using hz
    exact hB (Set.mem_image_of_mem _ (show (z,g) ∈ Icc (s-1) (s+1) ×ˢ K from
      ⟨⟨by linarith only [(abs_lt.mp hh).1],by linarith only [(abs_lt.mp hh).2]⟩,hg⟩))
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (Hd s).differentiableAt,?_⟩
  exact (compact_square_mean_cont Q hQ).congr (fun s => (Hd s).deriv.symm)

private theorem smooth_read_field (x : Site d N) (r : ℕ) (g : Field d N) :
    ContDiff ℝ 1 (fun p : ℝ × Field d N => readBallField x r g p.2) := by
    apply contDiff_pi.mpr
    intro y
    by_cases hy : responseRadius x y≤r
    · simp only [readBallField,if_pos hy];exact contDiff_const
    · simp only [readBallField,if_neg hy];exact (contDiff_apply ℝ (Fin 2 → ℝ) y).comp contDiff_snd

set_option maxHeartbeats 800000 in
theorem localAngleCorrection_C1 (hd : 0<d) (μ t : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) :
    ContDiff ℝ 1 (localAngleCorrection μ t r x g) := by
  let F (s : ℝ) (h : Field d N) := rawAngleCorrection μ t x (readBallField x r g h) s
  change ContDiff ℝ 1 (fun s => ∫ h, F s h ∂squareFieldLaw (Site d N) 1)
  apply compact_square_mean_C1 F
  let T (p : ℝ × Field d N) : ℝ × Field d N := (p.1,readBallField x r g p.2)
  have hT : ContDiff ℝ 1 T := contDiff_fst.prodMk (smooth_read_field x r g)
  change ContDiff ℝ 1 ((fun p : ℝ × Field d N => rawAngleCorrection μ t x p.2 p.1) ∘ T)
  exact (raw_correction_smooth hd μ t x).comp hT

private theorem raw_correction_period (μ t : ℝ) (x : Site d N) (g : Field d N) :
    Periodic (rawAngleCorrection μ t x g) (2*π) := by
  intro s
  have hj (h : Field d N) : pinnedAngularJet h μ (s+2*π)=pinnedAngularJet h μ s := by
    have hf : longitudinal h (s+2*π)=longitudinal h s := by funext y;simp [longitudinal]
    have ha : transverse h (s+2*π)=transverse h s := by funext y;simp [transverse]
    simp only [pinnedAngularJet,hf,ha]
  have hr (h : Field d N) (y : Site d N) :
      rawFourthTorque h μ (s+2*π) y=rawFourthTorque h μ s y := by
    simp only [rawFourthTorque,hj,torqueJet_fourth,longitudinal,transverse,sin_add_two_pi,cos_add_two_pi]
  have hm : meanFourthTorque (d:=d) (N:=N) μ (s+2*π)=meanFourthTorque μ s := by
    funext y;simp only [meanFourthTorque,hr]
  simp only [rawAngleCorrection,quarticAngleAt,quarticAngleValue,centeredAngularFourth,
    hm,hj,funext (hr g)]

theorem localAngleCorrection_periodic (μ t : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) :
    Periodic (localAngleCorrection μ t r x g) (2*π) := by
  intro s
  simp only [localAngleCorrection,raw_correction_period μ t x _ s]

theorem acceptedLocalCorrection_C1 (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) :
    ContDiff ℝ 1 (acceptedLocalCorrection μ t δ r x g) := by
  classical
  unfold acceptedLocalCorrection
  split_ifs
  · exact localAngleCorrection_C1 hd μ t r x g
  · exact contDiff_const

theorem acceptedLocalCorrection_bijective (hd : 0<d) (μ t : ℝ) {δ : ℝ} (hδ : δ<1)
    (r : ℕ) (x : Site d N) (g : Field d N) :
    Function.Bijective (angularChange (acceptedLocalCorrection μ t δ r x g)) := by
  classical
  have h := checkedAngularChange_bijective _ hδ (localAngleCorrection_periodic μ t r x g)
    ((localAngleCorrection_C1 hd μ t r x g).differentiable (by norm_num))
  by_cases hc : angularCutoffPasses (localAngleCorrection μ t r x g) δ
  · simpa only [checkedAngularChange,acceptedLocalCorrection,if_pos hc] using h
  · have he : angularChange (fun _ => 0) = id := by funext v;simp [angularChange]
    simpa only [acceptedLocalCorrection,if_neg hc,he] using
      (Function.bijective_id : Function.Bijective (@id Real.Angle))

def physicalCorrectedBondFlux (μ t δ : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  let T (x : Site d N) := acceptedLocalCorrection μ t δ r x g
  endpointMean (fun s => (1+deriv (T e.1) s)*sin (pinnedGradient (fun x => T x s) e))

def correctedBondFluxBudget (μ t δ : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  let T (x : Site d N) := acceptedLocalCorrection μ t δ r x g
  endpointMean (fun s => fluxRemainderBudget t
    (pinnedGradient (fun x => T x s) e) (deriv (T e.1) s)
    (pinnedGradient (pinnedAngularJet g μ s).first e) (pinnedGradient (pinnedAngularJet g μ s).second e)
    (deriv (fun v => (pinnedAngularJet g μ v).first e.1) s))

theorem physical_corrected_flux_second_error (hd : 0<d) (μ t δ : ℝ) (r : ℕ)
    (e : PinnedEdgeSlot d N) (g : Field d N) :
    |physicalCorrectedBondFlux μ t δ r e g-t^2*secondBondCoefficient g μ e| ≤
      correctedBondFluxBudget μ t δ r e g := by
  let T (x : Site d N) := acceptedLocalCorrection μ t δ r x g
  have hT (x : Site d N) : ContDiff ℝ 1 (T x) := acceptedLocalCorrection_C1 hd μ t δ r x g
  have hz : Continuous (fun s => pinnedGradient (fun x => T x s) e) := by
    simp only [← pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ (fun x _ => continuous_const.mul (hT x).continuous)
  exact physical_bond_flux_remainder g μ t e _ _ hz ((hT e.1).continuous_deriv (by simp))

end
end RFHeisenberg
