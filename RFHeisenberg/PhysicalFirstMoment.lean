import RFHeisenberg.PhysicalGreenCube
import RFHeisenberg.NormalFormCoefficients
import RFHeisenberg.FieldMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Uniform fixed moments of the physical first-order response and its angular derivatives. -/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Real KilledWalk Matrix
open scoped NNReal BigOperators Matrix
noncomputable section

theorem physical_column_square_sum {d N : ℕ} (hd : 5 ≤ d) {m : ℝ} (hm : 0 ≤ m) (x : Site d N) :
    (∑ y, ((2*(d:ℝ)+m)*massiveColumn d N m x y)^2) < 5.2 := by
  let off (y : Site d N) := gridSite y-gridSite x
  have hinj : Function.Injective off := by
    intro y z h
    have he : gridSite y = gridSite z := sub_left_inj.mp h
    funext i
    apply Fin.ext
    have hh := congrFun he i
    change ((y i).val : ℤ) = ((z i).val : ℤ) at hh
    exact_mod_cast hh
  obtain ⟨_,_,_,hS,hs⟩ := actual_green_moments hd
  calc
    _ ≤ ∑ y, realGreen (off y)^2 := by
      apply Finset.sum_le_sum
      intro y _
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (massiveColumn_nonneg (by omega) hm x y))
        (physical_column_le_realGreen hd hm y x) 2
    _ ≤ _ := by
      simpa only [tsum_fintype] using Summable.tsum_le_tsum_of_inj
        (f := fun y => realGreen (off y)^2) (g := fun z => realGreen z^2) off hinj
        (fun _ _ => sq_nonneg _) (fun _ => le_rfl) (hasSum_fintype _).summable hS
    _ < _ := hs

theorem physical_weights_square {d N : ℕ} (hd : 5 ≤ d) {m : ℝ} (hm : 0 ≤ m) (x : Site d N) :
    (∑ y, (massiveColumn d N m x y)^2) ≤ 5.2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  apply le_trans _ (physical_column_square_sum hd hm x).le
  apply Finset.sum_le_sum
  intro y _
  have hg := massiveColumn_nonneg (by omega : 0 < d) hm x y
  exact pow_le_pow_left₀ hg (le_mul_of_one_le_left hg (by linarith)) 2

theorem weight_subgaussian {ι : Type*} [Fintype ι] (w : ι → ℝ) (k : Fin 2) :
    HasSubgaussianMGF (fun g : ι → Fin 2 → ℝ => ∑ i, w i*g i k) (∑ i, ‖w i‖₊^2)
      (squareFieldLaw ι 1) := by
  letI := isProbabilityMeasure_fieldSiteLaw (by norm_num : 0 < (1:ℝ))
  have hi : iIndepFun (fun i (g : ι → Fin 2 → ℝ) => w i*g i k) (squareFieldLaw ι 1) :=
    iIndepFun_pi (μ := fun _ : ι => fieldSiteLaw 1) (X := fun i z => w i*z k)
      (fun _ => (measurable_const.mul (measurable_pi_apply _)).aemeasurable)
  apply HasSubgaussianMGF.sum_of_iIndepFun hi
  intro i _
  have h := measurePreserving_fieldCoordinate ι (t := 1) (by norm_num) i k
  have h0 : HasSubgaussianMGF (fun a : ℝ => a) 1 (fieldCoordinateLaw 1) := by
    convert hasSubgaussianMGF_fieldCoordinateLaw (show (0:ℝ)<1 by norm_num) using 1
    norm_num
  rw [← h.map_eq] at h0
  have hX := HasSubgaussianMGF.of_map h.aemeasurable h0
  change HasSubgaussianMGF (fun g : ι → Fin 2 → ℝ => g i k) 1 (squareFieldLaw ι 1) at hX
  constructor
  · intro u
    simpa only [mul_assoc] using hX.integrable_exp_mul (u*w i)
  · intro u
    have he := hX.mgf_le (u*w i)
    simp only [mgf,mul_assoc,NNReal.coe_one,one_mul] at he
    unfold mgf
    apply he.trans_eq
    congr 2
    simp [Real.norm_eq_abs,sq_abs]
    ring

def physicalResponseCoordinate {d N : ℕ} (μ : ℝ) (x : Site d N) (k : Fin 2) (g : Field d N) : ℝ :=
  ∑ y, massiveColumn d N (μ^2) x y * g y k

def firstAngularAmplitude {d N : ℕ} (μ : ℝ) (x : Site d N) (g : Field d N) : ℝ :=
  Real.sqrt ((physicalResponseCoordinate μ x 0 g)^2 + (physicalResponseCoordinate μ x 1 g)^2)

private theorem response_trig {d N : ℕ} (μ s : ℝ) (x : Site d N) (g : Field d N) :
    (pinnedAngularJet g μ s).first x =
      -(physicalResponseCoordinate μ x 0 g)*sin s + physicalResponseCoordinate μ x 1 g*cos s := by
  exact firstAngular_response g μ s x

theorem physical_first_pointwise {d N : ℕ} (μ s : ℝ) (x : Site d N) (g : Field d N) :
    |(pinnedAngularJet g μ s).first x| ≤ firstAngularAmplitude μ x g := by
  rw [response_trig, firstAngularAmplitude, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  let a := physicalResponseCoordinate μ x 0 g
  let b := physicalResponseCoordinate μ x 1 g
  change (-a*sin s+b*cos s)^2 ≤ a^2+b^2
  nlinarith only [sq_nonneg (a*cos s+b*sin s),
    congrArg (fun z => a^2*z) (Real.sin_sq_add_cos_sq s),
    congrArg (fun z => b^2*z) (Real.sin_sq_add_cos_sq s)]

private theorem coordinate_mgf_bound {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N)
    (k : Fin 2) (u : ℝ) :
    mgf (physicalResponseCoordinate μ x k) (squareFieldLaw (Site d N) 1) u ≤ exp (5.2*u^2/2) := by
  have h := (weight_subgaussian (massiveColumn d N (μ^2) x) k).mgf_le u
  apply h.trans (exp_le_exp.mpr ?_)
  have hs := physical_weights_square hd (sq_nonneg μ) x
  push_cast
  simp only [Real.norm_eq_abs, sq_abs]
  gcongr

private theorem trig_derivative (k : ℕ) (a b : ℝ) :
    ∃ c e : ℝ, c^2+e^2 = a^2+b^2 ∧
      iteratedDeriv k (fun s => a*sin s+b*cos s) = fun s => c*sin s+e*cos s := by
  induction k with
  | zero => exact ⟨a,b,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨c,e,he,hf⟩ := ih
    refine ⟨-e,c,by nlinarith,?_⟩
    rw [iteratedDeriv_succ,hf]
    funext s
    convert (((Real.hasDerivAt_sin s).const_mul c).add ((Real.hasDerivAt_cos s).const_mul e)).deriv using 1
    ring

/-- One measurable samplewise majorant simultaneously bounds all phases
and every order of angular differentiation of the first response. -/
theorem physical_first_deriv_pointwise {d N : ℕ} (μ s : ℝ) (x : Site d N) (g : Field d N) (k : ℕ) :
    |iteratedDeriv k (fun u => (pinnedAngularJet g μ u).first x) s| ≤ firstAngularAmplitude μ x g := by
  let a := physicalResponseCoordinate μ x 0 g
  let b := physicalResponseCoordinate μ x 1 g
  have h : (fun u => (pinnedAngularJet g μ u).first x) = fun u => -a*sin u+b*cos u :=
    funext (fun u => response_trig μ u x g)
  obtain ⟨c,e,hn,hf⟩ := trig_derivative k (-a) b
  rw [h,hf,firstAngularAmplitude,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  change (c*sin s+e*cos s)^2 ≤ a^2+b^2
  nlinarith only [hn,sq_nonneg (c*cos s-e*sin s),
    congrArg (fun z => c^2*z) (Real.sin_sq_add_cos_sq s),
    congrArg (fun z => e^2*z) (Real.sin_sq_add_cos_sq s)]

private theorem exp_amplitude_bound {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) :
    (∫ g, exp (firstAngularAmplitude μ x g) ∂squareFieldLaw (Site d N) 1) ≤ 4 * exp 10.4 := by
  let X := physicalResponseCoordinate μ x
  have hsg (k : Fin 2) := weight_subgaussian (massiveColumn d N (μ^2) x) k
  let E (k : Fin 2) (g : Field d N) := exp (2*X k g)+exp (-2*X k g)
  have hi (k : Fin 2) : Integrable (E k) (squareFieldLaw (Site d N) 1) :=
    ((hsg k).integrable_exp_mul 2).add ((hsg k).integrable_exp_mul (-2))
  have hb (k : Fin 2) : (∫ g, E k g ∂squareFieldLaw (Site d N) 1) ≤ 2 *exp 10.4 := by
    have hp := coordinate_mgf_bound hd μ x k 2
    have hn := coordinate_mgf_bound hd μ x k (-2)
    norm_num [mgf] at hp hn
    have i₁ : Integrable (fun g => exp (2*X k g)) (squareFieldLaw (Site d N) 1) := (hsg k).integrable_exp_mul 2
    have i₂ : Integrable (fun g => exp (-2*X k g)) (squareFieldLaw (Site d N) 1) := (hsg k).integrable_exp_mul (-2)
    change (∫ g, exp (2*X k g)+exp (-2*X k g) ∂squareFieldLaw (Site d N) 1) ≤ _
    rw [integral_add i₁ i₂]
    dsimp [X]; norm_num [neg_mul]; linarith
  have hcase (k : Fin 2) (g : Field d N) : exp (2*|X k g|) ≤ E k g := by
    dsimp [E]
    by_cases h : 0 ≤ X k g
    · rw [abs_of_nonneg h]; linarith [exp_pos (-2*X k g)]
    · rw [abs_of_neg (by linarith : X k g < 0),mul_neg,← neg_mul]; linarith [exp_pos (2*X k g)]
  calc
    _ ≤ ∫ g, E 0 g+E 1 g ∂squareFieldLaw (Site d N) 1 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (exp_pos _).le) ((hi 0).add (hi 1)) ?_
      apply Filter.Eventually.of_forall
      intro g
      change exp (firstAngularAmplitude μ x g) ≤ E 0 g+E 1 g
      have hA : firstAngularAmplitude μ x g ≤ |X 0 g|+|X 1 g| := by
        apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
        change (X 0 g)^2+(X 1 g)^2 ≤ (|X 0 g|+|X 1 g|)^2
        nlinarith [sq_abs (X 0 g),sq_abs (X 1 g),mul_nonneg (abs_nonneg (X 0 g)) (abs_nonneg (X 1 g))]
      rcases le_total |X 0 g| |X 1 g| with h|h
      · exact (exp_le_exp.mpr (by linarith : firstAngularAmplitude μ x g ≤ 2*|X 1 g|)).trans
          ((hcase 1 g).trans (le_add_of_nonneg_left (by dsimp [E]; positivity)))
      · exact (exp_le_exp.mpr (by linarith : firstAngularAmplitude μ x g ≤ 2*|X 0 g|)).trans
          ((hcase 0 g).trans (le_add_of_nonneg_right (by dsimp [E]; positivity)))
    _ ≤ _ := by rw [integral_add (hi 0) (hi 1)]; linarith [hb 0,hb 1]

theorem physical_first_deriv_sup {d N : ℕ} (μ : ℝ) (x : Site d N) (g : Field d N) (k : ℕ) :
    (⨆ s : ℝ, |iteratedDeriv k (fun u => (pinnedAngularJet g μ u).first x) s|) = firstAngularAmplitude μ x g := by
  let a := physicalResponseCoordinate μ x 0 g
  let b := physicalResponseCoordinate μ x 1 g
  let F (s : ℝ) := |iteratedDeriv k (fun u => (pinnedAngularJet g μ u).first x) s|
  have hupper (s : ℝ) : F s ≤ firstAngularAmplitude μ x g := physical_first_deriv_pointwise μ s x g k
  apply le_antisymm (ciSup_le hupper)
  have h : (fun u => (pinnedAngularJet g μ u).first x) = fun u => -a*sin u+b*cos u :=
    funext (fun u => response_trig μ u x g)
  obtain ⟨c,e,hn,hf⟩ := trig_derivative k (-a) b
  let z : ℂ := ⟨e,c⟩
  have hnorm : ‖z‖ = firstAngularAmplitude μ x g := by
    change √(e*e+c*c) = √(a^2+b^2)
    congr 1; nlinarith
  have he : F z.arg = ‖z‖ := by
    dsimp only [F]
    rw [h,hf]
    have hs : ‖z‖*sin z.arg = c := Complex.norm_mul_sin_arg z
    have hc : ‖z‖*cos z.arg = e := Complex.norm_mul_cos_arg z
    change |c*sin z.arg+e*cos z.arg| = ‖z‖
    simp only [← hs,← hc]
    rw [show ‖z‖*sin z.arg*sin z.arg+‖z‖*cos z.arg*cos z.arg = ‖z‖ by
      linear_combination ‖z‖ * Real.sin_sq_add_cos_sq z.arg, abs_of_nonneg (norm_nonneg _)]
  change firstAngularAmplitude μ x g ≤ ⨆ s, F s
  rw [← hnorm, ← he]
  exact le_ciSup ⟨firstAngularAmplitude μ x g, Set.forall_mem_range.mpr hupper⟩ _

theorem measurable_firstAngularAmplitude {d N : ℕ} (μ : ℝ) (x : Site d N) :
    Measurable (firstAngularAmplitude μ x) := by
  apply Real.continuous_sqrt.measurable.comp
  have hmeas (k : Fin 2) : Measurable (physicalResponseCoordinate μ x k) := by
    unfold physicalResponseCoordinate
    exact Finset.measurable_fun_sum _ (fun y _ => measurable_const.mul
      ((measurable_pi_apply k).comp (measurable_pi_apply y)))
  exact ((hmeas 0).pow_const 2).add ((hmeas 1).pow_const 2)

private theorem integrable_exp_amplitude {d N : ℕ} (μ : ℝ) (x : Site d N) :
    Integrable (fun g => exp (firstAngularAmplitude μ x g)) (squareFieldLaw (Site d N) 1) := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0 < (1:ℝ))
  have hm := measurable_firstAngularAmplitude μ x
  show Integrable _ _
  exact (by
    have hs := ae_field_in_square (Site d N) (by norm_num : 0 < (1:ℝ))
    let B := ∑ y, |massiveColumn d N (μ^2) x y|
    apply (integrable_const (exp (2*B))).mono' (Real.continuous_exp.measurable.comp hm).aestronglyMeasurable
    filter_upwards [hs] with g hg
    change ‖exp (firstAngularAmplitude μ x g)‖ ≤ exp (2*B)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    have hk (k : Fin 2) : |physicalResponseCoordinate μ x k g| ≤ B := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact abs_le.mpr (hg y k)
    apply (Real.sqrt_le_iff).mpr ⟨by dsimp [B]; positivity,?_⟩
    have hb : 0 ≤ B := le_trans (abs_nonneg _) (hk 0)
    nlinarith only [sq_abs (physicalResponseCoordinate μ x 0 g),sq_abs (physicalResponseCoordinate μ x 1 g),
      pow_le_pow_left₀ (abs_nonneg _) (hk 0) 2,pow_le_pow_left₀ (abs_nonneg _) (hk 1) 2,sq_nonneg B])

theorem physical_first_amplitude_moment {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) (p : ℕ) :
    (∫ g, (firstAngularAmplitude μ x g)^p ∂squareFieldLaw (Site d N) 1) ≤ p.factorial *(4*exp 10.4) := by
  have hExp := exp_amplitude_bound hd μ x
  have hI := integrable_exp_amplitude μ x
  calc
    _ ≤ ∫ g, (p.factorial:ℝ)*exp (firstAngularAmplitude μ x g) ∂squareFieldLaw (Site d N) 1 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => pow_nonneg (Real.sqrt_nonneg _) _) (hI.const_mul _) ?_
      apply Filter.Eventually.of_forall
      intro g
      have h := Real.pow_div_factorial_le_exp (firstAngularAmplitude μ x g) (Real.sqrt_nonneg _) p
      exact (div_le_iff₀' (by exact_mod_cast p.factorial_pos)).mp h
    _ ≤ _ := by rw [integral_const_mul]; gcongr

theorem physical_first_deriv_sup_moment {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) (k p : ℕ) :
    (∫ g, (⨆ s : ℝ, |iteratedDeriv k (fun u => (pinnedAngularJet g μ u).first x) s|)^p
      ∂squareFieldLaw (Site d N) 1) ≤ p.factorial*(4*exp 10.4) := by
  simpa only [physical_first_deriv_sup] using physical_first_amplitude_moment hd μ x p

/-- All real moments, with integrability included explicitly. -/
theorem physical_first_deriv_sup_real_moment {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N)
    (k : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    let F := fun g : Field d N => (⨆ s : ℝ, |iteratedDeriv k (fun u => (pinnedAngularJet g μ u).first x) s|)^p
    Integrable F (squareFieldLaw (Site d N) 1) ∧
    (∫ g, F g ∂squareFieldLaw (Site d N) 1) ≤ 1+((⌈p⌉₊.factorial:ℝ))*(4*exp 10.4) := by
  classical
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0 < (1:ℝ))
  dsimp only
  simp_rw [physical_first_deriv_sup]
  let A := firstAngularAmplitude μ x
  let m := ⌈p⌉₊
  have hA (g : Field d N) : 0 ≤ A g := Real.sqrt_nonneg _
  have hbound (g : Field d N) : (A g)^p ≤ 1+(m.factorial:ℝ)*exp (A g) := by
    have hfac := (div_le_iff₀' (by exact_mod_cast m.factorial_pos : 0 < (m.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp (A g) (hA g) m)
    by_cases h : A g ≤ 1
    · exact (Real.rpow_le_one (hA g) h hp).trans (le_add_of_nonneg_right (by positivity))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (Nat.le_ceil p)
      rw [Real.rpow_natCast] at hh
      exact (hh.trans hfac).trans (le_add_of_nonneg_left zero_le_one)
  have hm := (measurable_firstAngularAmplitude μ x).pow_const p
  have hI := (integrable_const (1:ℝ) (μ := squareFieldLaw (Site d N) 1)).add ((integrable_exp_amplitude μ x).const_mul (m.factorial:ℝ))
  have hInt : Integrable (fun g => (A g)^p) (squareFieldLaw (Site d N) 1) :=
    hI.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hA g) p)] using hbound g)
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ g, 1+(m.factorial:ℝ)*exp (A g) ∂squareFieldLaw (Site d N) 1 := integral_mono hInt hI hbound
    _ = 1+(m.factorial:ℝ)*(∫ g, exp (A g) ∂squareFieldLaw (Site d N) 1) := by
      rw [integral_add (integrable_const _) ((integrable_exp_amplitude μ x).const_mul _), integral_const_mul]
      simp [A]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_amplitude_bound hd μ x) (Nat.cast_nonneg m.factorial))

end
end RFHeisenberg
