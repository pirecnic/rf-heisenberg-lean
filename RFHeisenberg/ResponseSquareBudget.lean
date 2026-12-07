import RFHeisenberg.UniformResponseMoments

/-! # Summing absolute moment bounds for finite matrix words

The random coefficients may all depend on the same sample. A deterministic
matrix entry scales a bound by its absolute value.
-/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

structure ResponseSquareBudget (f : Field d N → ℝ) (b : ℝ) : Prop where
  continuous : Continuous f
  nonneg : 0≤b
  moment : (∫ g, |f g|^2 ∂squareFieldLaw (Site d N) 1)≤b^2

theorem HasUniformEvenMoments.square_budgets {ι : ℕ → Type*} {F : LocalObservable d ι}
    (hF : HasUniformEvenMoments F) :
    ∃ b : ℝ, 0≤b ∧ ∀ {N : ℕ} (μ s : ℝ) (i : ι N), ResponseSquareBudget (F μ s i) b := by
  obtain ⟨b,hb,h⟩ := hF.2 0
  exact ⟨sqrt b,sqrt_nonneg _,fun μ s i => ⟨hF.1 μ s i,sqrt_nonneg _,by simpa [sq_sqrt hb] using h μ s i⟩⟩

theorem ResponseSquareBudget.mono {f : Field d N → ℝ} {a b : ℝ} (h : ResponseSquareBudget f a)
    (hab : a≤b) : ResponseSquareBudget f b :=
  ⟨h.continuous,h.nonneg.trans hab,h.moment.trans (pow_le_pow_left₀ h.nonneg hab 2)⟩

theorem ResponseSquareBudget.congr {f g : Field d N → ℝ} {b : ℝ} (h : ResponseSquareBudget f b)
    (he : ∀ x, f x=g x) : ResponseSquareBudget g b := (funext he) ▸ h

theorem ResponseSquareBudget.const_mul {f : Field d N → ℝ} {b : ℝ} (h : ResponseSquareBudget f b) (c : ℝ) :
    ResponseSquareBudget (fun g => c*f g) (|c| * b) := by
  refine ⟨continuous_const.mul h.continuous,mul_nonneg (abs_nonneg _) h.nonneg,?_⟩
  simp only [abs_mul,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.moment (sq_nonneg _)

theorem ResponseSquareBudget.neg {f : Field d N → ℝ} {b : ℝ} (h : ResponseSquareBudget f b) :
    ResponseSquareBudget (fun g => -f g) b :=
  ⟨h.continuous.neg,h.nonneg,by simpa only [abs_neg] using h.moment⟩

theorem responseSquareBudget_sum {ι : Type*} [Fintype ι] (f : ι → Field d N → ℝ) (b : ι → ℝ)
    (h : ∀ i, ResponseSquareBudget (f i) (b i)) :
    ResponseSquareBudget (fun g => ∑ i, f i g) (∑ i, b i) := by
  let ν := squareFieldLaw (Site d N) 1
  have hpos : ∀ i, 0 ≤ b i := fun i => (h i).nonneg
  have hf (i) : Integrable (fun g => |f i g|^2) ν :=
    integrable_continuous_square (by norm_num) ((h i).continuous.abs.pow 2)
  have hg : Integrable (fun g => (∑ i, |f i g|)^2) ν :=
    integrable_continuous_square (by norm_num) ((continuous_finset_sum _ (fun i _ => (h i).continuous.abs)).pow 2)
  refine ⟨continuous_finset_sum _ (fun i _ => (h i).continuous),Finset.sum_nonneg (fun i _ => hpos i),?_⟩
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun g => sq_nonneg _)) hg
    (Filter.Eventually.of_forall (fun g => pow_le_pow_left₀ (abs_nonneg _)
      (Finset.abs_sum_le_sum_abs (fun i => f i g) Finset.univ) 2))).trans
  exact moment_sum_le ν 2 (by decide) (fun i g => |f i g|) b hpos (fun _ _ => abs_nonneg _)
    hf (fun i => (h i).moment)

theorem ResponseSquareBudget.add {f g : Field d N → ℝ} {a b : ℝ}
    (hf : ResponseSquareBudget f a) (hg : ResponseSquareBudget g b) :
    ResponseSquareBudget (fun x => f x+g x) (a+b) := by
  let F (i : Bool) := if i then f else g
  let B (i : Bool) := if i then a else b
  have h (i) : ResponseSquareBudget (F i) (B i) := by cases i <;> first | exact hg | exact hf
  simpa [F,B,add_comm] using responseSquareBudget_sum F B h

theorem ResponseSquareBudget.sub {f g : Field d N → ℝ} {a b : ℝ}
    (hf : ResponseSquareBudget f a) (hg : ResponseSquareBudget g b) :
    ResponseSquareBudget (fun x => f x-g x) (a+b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end
end RFHeisenberg
