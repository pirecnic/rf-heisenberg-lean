import RFHeisenberg.PhysicalFirstMoment
import RFHeisenberg.MassiveHeatKernel
import RFHeisenberg.SpatialEnvelope
import RFHeisenberg.OptimizedEnergy

/-! # First angular response conditioned on a finite read ball

The conditional version fixes every coordinate inside the indicated ball
and integrates the outside sites against their product law. The omitted
first response is a linear combination of independent square coordinates.
-/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Real KilledWalk Matrix
open scoped NNReal BigOperators Matrix
noncomputable section
variable {d N : ℕ}

theorem gridRadius_eq_norm (hd : 0 < d) (z : Grid d) :
    (gridRadius z : ℝ) = ‖fun i => (z i : ℝ)‖ := by
  have h (i : Fin d) : ((z i).natAbs : ℝ) = ‖(z i : ℝ)‖ := by
    rw [Real.norm_eq_abs,← Int.cast_abs]
    have hh := congrArg (fun a : ℤ => (a:ℝ)) (Int.natCast_natAbs (z i))
    simpa only [Int.cast_natCast] using hh
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply le_antisymm
  · obtain ⟨i,_,hi⟩ := Finset.sup_mem_of_nonempty (f := fun i => (z i).natAbs)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
    change ((Finset.univ.sup (fun i => (z i).natAbs) : ℕ) : ℝ) ≤ _
    rw [← hi,h]
    exact norm_le_pi_norm (fun j => (z j : ℝ)) i
  · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro i
    rw [← h]
    exact_mod_cast Finset.le_sup (s := Finset.univ) (f := fun i => (z i).natAbs) (Finset.mem_univ i)

def responseRadius (x y : Site d N) := gridRadius (gridSite y-gridSite x)

/-- Frozen interior, independently sampled exterior; integrating this field
gives the local version prescribed by (NF.2) on every fixed input. -/
def readBallField (x : Site d N) (r : ℕ) (g h : Field d N) : Field d N :=
  fun y => if responseRadius x y ≤ r then g y else h y

def localFirstResponse (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) : ℝ :=
  ∫ h, (pinnedAngularJet (readBallField x r g h) μ s).first x ∂squareFieldLaw (Site d N) 1

private theorem integrated_read_coordinate (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (i : Fin 2) :
    Integrable (fun h => physicalResponseCoordinate μ x i (readBallField x r g h))
        (squareFieldLaw (Site d N) 1) ∧
    (∫ h, physicalResponseCoordinate μ x i (readBallField x r g h) ∂squareFieldLaw (Site d N) 1) =
      physicalResponseCoordinate μ x i (readBallField x r g 0) := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  have hcoord (y) : Integrable (fun h : Field d N => h y i) ν := by
    apply Integrable.of_bound (((measurable_pi_apply i).comp (measurable_pi_apply y)).aestronglyMeasurable) 1
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : (0:ℝ)<1)] with h hh
    exact abs_le.mpr (hh y i)
  have hz (y) : (∫ h : Field d N, h y i ∂ν) = 0 := by
    have H := measurePreserving_fieldCoordinate (Site d N) (by norm_num : (0:ℝ)<1) y i
    have eq := integral_map (f := fun a : ℝ => a) H.aemeasurable measurable_id.aestronglyMeasurable
    rw [H.map_eq] at eq
    exact eq.symm.trans (integral_id_fieldCoordinateLaw (by norm_num))
  have ht (y) : Integrable (fun h : Field d N =>
      massiveColumn d N (μ^2) x y * readBallField x r g h y i) ν := by
    by_cases hr : responseRadius x y ≤ r
    · simpa [readBallField,hr] using integrable_const (μ:=ν) (massiveColumn d N (μ^2) x y*g y i)
    · simpa [readBallField,hr] using (hcoord y).const_mul (massiveColumn d N (μ^2) x y)
  refine ⟨integrable_finset_sum _ (fun y _ => ht y),?_⟩
  unfold physicalResponseCoordinate
  rw [integral_finset_sum _ (fun y _ => ht y)]
  apply Finset.sum_congr rfl
  intro y _
  change (∫ h : Field d N, massiveColumn d N (μ^2) x y * readBallField x r g h y i ∂ν) = _
  by_cases hr : responseRadius x y ≤ r
  · simp [readBallField,hr]
  · simp [readBallField,hr,integral_const_mul,hz y]

theorem localFirstResponse_eq (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) :
    localFirstResponse μ x r g s = (pinnedAngularJet (readBallField x r g 0) μ s).first x := by
  have hexp (h : Field d N) : (pinnedAngularJet h μ s).first x =
      (-physicalResponseCoordinate μ x 0 h)*sin s + physicalResponseCoordinate μ x 1 h*cos s :=
    firstAngular_response .. 
  obtain ⟨h0,e0⟩ := integrated_read_coordinate μ x r g 0
  obtain ⟨h1,e1⟩ := integrated_read_coordinate μ x r g 1
  unfold localFirstResponse
  simp_rw [hexp]
  have hf : Integrable (fun h : Field d N => -physicalResponseCoordinate μ x 0 (readBallField x r g h)*sin s)
      (squareFieldLaw (Site d N) 1) :=
    h0.neg.mul_const _
  rw [integral_add hf (h1.mul_const _),integral_mul_const,integral_mul_const,
    integral_neg,e0,e1]

theorem firstResponse_residual (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) :
    (pinnedAngularJet g μ s).first x - localFirstResponse μ x r g s =
      (pinnedAngularJet (readBallField x r 0 g) μ s).first x := by
  have hexp (h : Field d N) : (pinnedAngularJet h μ s).first x =
      (-physicalResponseCoordinate μ x 0 h)*sin s + physicalResponseCoordinate μ x 1 h*cos s :=
    firstAngular_response .. 
  have hc (k) : physicalResponseCoordinate μ x k g =
      physicalResponseCoordinate μ x k (readBallField x r g 0) +
      physicalResponseCoordinate μ x k (readBallField x r 0 g) := by
    simp only [physicalResponseCoordinate,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : responseRadius x y ≤ r <;> simp [readBallField,h]
  rw [localFirstResponse_eq]
  simp_rw [hexp]
  rw [hc 0,hc 1]
  ring

def tailGreenWeight (μ : ℝ) (x : Site d N) (r : ℕ) (y : Site d N) :=
  if responseRadius x y ≤ r then 0 else exp (μ*r/8) * massiveColumn d N (μ^2) x y

theorem tailGreenWeight_square (d : ℕ) (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ} (_ : 0 < μ) (_ : μ ≤ 1) (x : Site d N) (r : ℕ),
      (∑ y, (tailGreenWeight μ x r y)^2) ≤ C := by
  obtain ⟨b,hb,h⟩ := pinnedMassive_M7 d (by omega)
  let C := ∑' z : Grid d, (spatialKernel 2 z)^2
  have hC : 0 ≤ C := tsum_nonneg (fun _ => sq_nonneg _)
  refine ⟨1+b^2*C, by positivity,?_⟩
  intro N μ hp h₁ x r
  let off (y : Site d N) := gridSite y-gridSite x
  have inj : Function.Injective off := by
    intro y z he
    have hh : gridSite y=gridSite z := sub_left_inj.mp he
    funext i
    apply Fin.ext
    have he := congrFun hh i
    change ((y i).val : ℤ)=((z i).val : ℤ) at he
    exact_mod_cast he
  have hh (y) : (tailGreenWeight μ x r y)^2 ≤ b^2*(spatialKernel 2 (off y))^2 := by
    have hk : 0 ≤ spatialKernel 2 (off y) := Real.rpow_nonneg (by positivity) _
    rw [← mul_pow]
    unfold tailGreenWeight
    split_ifs with hy
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg (b*spatialKernel 2 (off y))
    apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (massiveColumn_nonneg (by omega) (sq_nonneg _) _ _))
    have he := h hp h₁ x y
    have hnorm : ‖fun i => (gridSite y i:ℝ)-gridSite x i‖ = (responseRadius x y : ℝ) := by
      rw [responseRadius,gridRadius_eq_norm (by omega)]
      simp only [Pi.sub_apply,Int.cast_sub]
    dsimp only at he
    rw [hnorm] at he
    change massiveColumn d N (μ^2) x y ≤ b*spatialKernel 2 (off y)*exp (-μ*responseRadius x y/8) at he
    have hre : (r:ℝ) ≤ responseRadius x y := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hy))
    calc
      _ ≤ exp (μ*r/8)*(b*spatialKernel 2 (off y)*exp (-μ*responseRadius x y/8)) :=
        mul_le_mul_of_nonneg_left he (exp_pos _).le
      _ = b*spatialKernel 2 (off y)*exp (μ*r/8 + -μ*responseRadius x y/8) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hb.le hk)
        (exp_le_one_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hre hp.le]))
  have hsum := Summable.tsum_le_tsum_of_inj (f:=fun y => (spatialKernel 2 (off y))^2)
    (g:=fun z => (spatialKernel 2 z)^2) off inj (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
    (hasSum_fintype _).summable (spatialKernel_two_square hd)
  rw [tsum_fintype] at hsum
  calc
    _ ≤ ∑ y, b^2 * (spatialKernel 2 (off y))^2 := Finset.sum_le_sum (fun y _ => hh y)
    _ = b^2*(∑ y, (spatialKernel 2 (off y))^2) := Finset.mul_sum .. |>.symm
    _ ≤ b^2*C := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ _ := by linarith

def weightedFieldCoordinate {ι : Type*} [Fintype ι] (u : ι → ℝ) (k : Fin 2) (g : ι → Fin 2 → ℝ) :=
  ∑ y, u y*g y k

def weightedAmplitude {ι : Type*} [Fintype ι] (u : ι → ℝ) (g : ι → Fin 2 → ℝ) :=
  sqrt ((weightedFieldCoordinate u 0 g)^2+(weightedFieldCoordinate u 1 g)^2)

private theorem scaled_amplitude (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) :
    exp (μ*r/8)*firstAngularAmplitude μ x (readBallField x r 0 g) =
      weightedAmplitude (tailGreenWeight μ x r) g := by
  have h (k) : exp (μ*r/8)*physicalResponseCoordinate μ x k (readBallField x r 0 g) =
      weightedFieldCoordinate (tailGreenWeight μ x r) k g := by
    unfold weightedFieldCoordinate physicalResponseCoordinate
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hr : responseRadius x y ≤ r <;> simp [readBallField,tailGreenWeight,hr,mul_assoc]
  unfold firstAngularAmplitude weightedAmplitude
  rw [← h 0,← h 1,mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (exp_pos _).le]

/-- Exponential moment of a two-coordinate linear response. All constants
depend only on the squared ℓ² norm of the deterministic weight sequence. -/
theorem weightedAmplitude_mgf {ι : Type*} [Fintype ι] (u : ι → ℝ) {C : ℝ}
    (hc : ∑ y, (u y)^2 ≤ C) :
    (∫ g, exp (weightedAmplitude u g) ∂squareFieldLaw ι 1) ≤ 4*exp (2*C) := by
  let ν := squareFieldLaw ι 1
  let X := weightedFieldCoordinate u
  let E (k : Fin 2) (g : ι → Fin 2 → ℝ) := exp (2*X k g)+exp (-2*X k g)
  have hsg (k : Fin 2) := weight_subgaussian u k
  have hI (k : Fin 2) : Integrable (E k) ν :=
    ((hsg k).integrable_exp_mul 2).add ((hsg k).integrable_exp_mul (-2))
  have hbound (k : Fin 2) (s : ℝ) (hs : s^2=4) :
      (∫ g, exp (s*X k g) ∂ν) ≤ exp (2*C) := by
    apply ((hsg k).mgf_le s).trans
    apply exp_le_exp.mpr
    push_cast
    simp only [hs,Real.norm_eq_abs,sq_abs]
    linarith
  have hev (k : Fin 2) : (∫ g, E k g ∂ν) ≤ 2*exp (2*C) := by
    have hp := hbound k 2 (by norm_num)
    have hn := hbound k (-2) (by norm_num)
    have i₁ : Integrable (fun g => exp (2*X k g)) ν := (hsg k).integrable_exp_mul 2
    have i₂ : Integrable (fun g => exp (-2*X k g)) ν := (hsg k).integrable_exp_mul (-2)
    change (∫ g, exp (2*X k g)+exp (-2*X k g) ∂ν) ≤ _
    rw [integral_add i₁ i₂]
    linarith
  have hp (k : Fin 2) (g : ι → Fin 2 → ℝ) : exp (2*|X k g|) ≤ E k g := by
    dsimp only [E]
    by_cases hh : 0 ≤ X k g
    · rw [abs_of_nonneg hh]; linarith [exp_pos (-2*X k g)]
    · rw [abs_of_neg (lt_of_not_ge hh),mul_neg,← neg_mul]; linarith [exp_pos (2*X k g)]
  have hn (k : Fin 2) (g : ι → Fin 2 → ℝ) : 0 ≤ E k g := by dsimp [E]; positivity
  have hpt (g) : exp (weightedAmplitude u g) ≤ E 0 g+E 1 g := by
    have hA : weightedAmplitude u g ≤ |X 0 g|+|X 1 g| := by
      apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
      change (X 0 g)^2+(X 1 g)^2 ≤ _
      nlinarith [sq_abs (X 0 g),sq_abs (X 1 g),mul_nonneg (abs_nonneg (X 0 g)) (abs_nonneg (X 1 g))]
    rcases le_total |X 0 g| |X 1 g| with h|h
    · exact (exp_le_exp.mpr (by linarith : weightedAmplitude u g ≤ 2*|X 1 g|)).trans
        ((hp 1 g).trans (le_add_of_nonneg_left (hn 0 g)))
    · exact (exp_le_exp.mpr (by linarith : weightedAmplitude u g ≤ 2*|X 0 g|)).trans
        ((hp 0 g).trans (le_add_of_nonneg_right (hn 1 g)))
  calc
    _ ≤ ∫ g, E 0 g+E 1 g ∂ν := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) ((hI 0).add (hI 1))
      (Filter.Eventually.of_forall hpt)
    _ ≤ _ := by rw [integral_add (hI 0) (hI 1)]; linarith [hev 0,hev 1]

/-- Fixed nonnegative real moments of the exponentially rescaled actual
truncation error, with supremum over phase and any angular derivative. -/
theorem local_first_deriv_sup_real_moment (d : ℕ) (hd : 5 ≤ d) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ} (_ : 0 < μ) (_ : μ ≤ 1) (x : Site d N) (r k : ℕ),
      let F := fun g : Field d N => (exp (μ*r/8) *
        (⨆ s : ℝ, |iteratedDeriv k (fun a =>
          (pinnedAngularJet g μ a).first x - localFirstResponse μ x r g a) s|))^p
      Integrable F (squareFieldLaw (Site d N) 1) ∧
      (∫ g, F g ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨D,hD,h⟩ := tailGreenWeight_square d hd
  let m := ⌈p⌉₊
  refine ⟨1+(m.factorial:ℝ)*(4*exp (2*D)),by positivity,?_⟩
  intro N μ hμ h₁ x r k
  let u := tailGreenWeight μ x r
  let ν := squareFieldLaw (Site d N) 1
  let A := weightedAmplitude u
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  dsimp only
  simp_rw [firstResponse_residual,physical_first_deriv_sup,scaled_amplitude]
  have hc : Continuous A := by
    unfold A weightedAmplitude weightedFieldCoordinate
    fun_prop
  have hA (g : Field d N) : 0 ≤ A g := sqrt_nonneg _
  have hint : Integrable (fun g => (A g)^p) ν := integrable_continuous_square (by norm_num)
    (hc.rpow_const (fun _ => Or.inr hp))
  refine ⟨hint,?_⟩
  have hI : Integrable (fun g => exp (A g)) ν := integrable_continuous_square (by norm_num) hc.rexp
  have hm (g : Field d N) : (A g)^p ≤ 1+(m.factorial:ℝ)*exp (A g) := by
    by_cases hh : A g ≤ 1
    · exact (rpow_le_one (hA g) hh hp).trans (le_add_of_nonneg_right (by positivity))
    have hh' := rpow_le_rpow_of_exponent_le (le_of_not_ge hh) (Nat.le_ceil p)
    rw [rpow_natCast] at hh'
    have hf := (div_le_iff₀' (by exact_mod_cast m.factorial_pos : 0 < (m.factorial:ℝ))).mp
      (pow_div_factorial_le_exp (A g) (hA g) m)
    exact (hh'.trans hf).trans (le_add_of_nonneg_left zero_le_one)
  have hb := weightedAmplitude_mgf u (h hμ h₁ x r)
  calc
    _ ≤ ∫ g, 1+(m.factorial:ℝ)*exp (A g) ∂ν := integral_mono hint
      ((integrable_const _).add (hI.const_mul _)) hm
    _ = 1+(m.factorial:ℝ)*(∫ g, exp (A g) ∂ν) := by
      rw [integral_add (integrable_const _) (hI.const_mul _),integral_const_mul]; simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

/-- Unscaled version: the p-th moment decays as exp(-p μ r / 8). -/
theorem local_first_error_moment (d : ℕ) (hd : 5 ≤ d) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ} (_ : 0 < μ) (_ : μ ≤ 1) (x : Site d N) (r k : ℕ),
      let A := fun g : Field d N => ⨆ s : ℝ, |iteratedDeriv k (fun a =>
        (pinnedAngularJet g μ a).first x - localFirstResponse μ x r g a) s|
      Integrable (fun g => (A g)^p) (squareFieldLaw (Site d N) 1) ∧
      (∫ g, (A g)^p ∂squareFieldLaw (Site d N) 1) ≤ C*exp (-p*μ*r/8) := by
  obtain ⟨C,hC,h⟩ := local_first_deriv_sup_real_moment d hd p hp
  refine ⟨C,hC,?_⟩
  intro N μ hμ h₁ x r k
  let A (g : Field d N) := ⨆ s : ℝ, |iteratedDeriv k (fun a =>
    (pinnedAngularJet g μ a).first x - localFirstResponse μ x r g a) s|
  have hA (g : Field d N) : 0 ≤ A g := by
    dsimp only [A]
    simp_rw [firstResponse_residual,physical_first_deriv_sup]
    exact sqrt_nonneg _
  let b := μ*r/8
  have he (g) : (exp b * A g)^p = exp (p*b)*(A g)^p := by
    rw [Real.mul_rpow (exp_pos _).le (hA g),← Real.exp_mul,mul_comm b p]
  obtain ⟨hI,hb⟩ := h hμ h₁ x r k
  change Integrable (fun g => (exp b * A g)^p) _ at hI
  change (∫ g, (exp b * A g)^p ∂squareFieldLaw (Site d N) 1) ≤ C at hb
  simp_rw [he] at hI hb
  rw [integral_const_mul] at hb
  have hi := hI.const_mul (exp (p*b))⁻¹
  dsimp only
  constructor
  · simpa only [← mul_assoc,inv_mul_cancel₀ (exp_ne_zero _),one_mul] using hi
  · calc (∫ g, (A g)^p ∂squareFieldLaw (Site d N) 1) ≤ C / exp (p*b) :=
           (le_div_iff₀ (exp_pos _)).mpr (by rwa [mul_comm])
         _ = _ := by rw [div_eq_mul_inv,← exp_neg]; dsimp only [b]; congr 2; ring

end
end RFHeisenberg
