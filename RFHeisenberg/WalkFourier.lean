import RFHeisenberg.KilledWalkDomination
import RFHeisenberg.WalkReturns
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! The Laurent polynomial of the actual unrestricted signed-axis words.
Its coefficients count endpoints, in particular returns to the origin. -/

namespace RFHeisenberg.KilledWalk
noncomputable section
open Finset

private def site5 (a : Grid 5) : WalkReturns.Site := ⟨a 0,a 1,a 2,a 3,a 4⟩

private theorem site5_eq_origin (a : Grid 5) : site5 a = WalkReturns.origin ↔ a = 0 := by
  constructor
  · intro h
    have ha := congrArg WalkReturns.Site.a h
    have hb := congrArg WalkReturns.Site.b h
    have hc := congrArg WalkReturns.Site.c h
    have hd := congrArg WalkReturns.Site.d h
    have he := congrArg WalkReturns.Site.e h
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    rfl

/-- Identify the concrete five-coordinate certificates with the `freeCount`
used by the physical killed-walk comparison. -/
theorem freeCount_five (n : ℕ) (a : Grid 5) :
    freeCount n a 0 = WalkReturns.count n (site5 a) := by
  induction n generalizing a with
  | zero =>
    simp only [freeCount_zero, WalkReturns.count, site5_eq_origin]
  | succ n ih =>
    rw [freeCount_succ, WalkReturns.count]
    simp only [ih, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [site5, step, WalkReturns.move, Nat.add_assoc, sub_eq_add_neg]

theorem freeProbability_short_5D :
    freeProbability 2 (0:Grid 5) 0 = 1/10 ∧
    freeProbability 4 (0:Grid 5) 0 = 27/1000 ∧
    freeProbability 6 (0:Grid 5) 0 = 109/10000 := by
  have h₂ := WalkReturns.return_two
  have h₄ := WalkReturns.return_four
  have h₆ := WalkReturns.return_six
  rw [WalkReturns.card_paths] at h₂ h₄ h₆
  simp only [freeProbability, freeCount_five, show site5 0 = WalkReturns.origin from rfl, h₂, h₄, h₆]
  norm_num

theorem step_translation {d : ℕ} (a : Grid d) (s : Direction d) :
    step a s = a + step 0 s := by
  funext i
  by_cases h : i = s.1
  · subst i; simp [step]
  · simp [step,Function.update_of_ne h]

theorem endpoint_translation {d : ℕ} (n : ℕ) (w : Word d n) (a : Grid d) :
    endpoint n w a = a + endpoint n w 0 := by
  induction n generalizing a with
  | zero => simp [endpoint]
  | succ n ih =>
    change endpoint n w.2 (step a w.1) = a + endpoint n w.2 (step 0 w.1)
    rw [ih w.2 (step a w.1), ih w.2 (step 0 w.1), step_translation a, add_assoc]

abbrev WalkLaurent (d : ℕ) := AddMonoidAlgebra ℕ (Grid d)

def walkLaurentStep (d : ℕ) : WalkLaurent d :=
  ∑ s : Direction d, Finsupp.single (step 0 s) 1

theorem walkLaurent_word_expansion (d n : ℕ) :
    (walkLaurentStep d)^n =
      ∑ w : Word d n, (Finsupp.single (endpoint n w 0) 1 : WalkLaurent d) := by
  induction n with
  | zero => simp [Word,wordFintype,endpoint,AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ', ih]
    change walkLaurentStep d * _ =
      ∑ w : Direction d × Word d n, (Finsupp.single (endpoint n w.2 (step 0 w.1)) 1 : WalkLaurent d)
    rw [Fintype.sum_prod_type]
    unfold walkLaurentStep
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [AddMonoidAlgebra.single_mul_single, endpoint_translation n w (step 0 s), one_mul]

/-- The coefficient at `z` is the number of physical words from zero to
`z`. The Laurent variables permit both positive and negative coordinates. -/
theorem walkLaurent_coeff (d n : ℕ) (z : Grid d) :
    ((walkLaurentStep d)^n) z = freeCount n 0 z := by
  classical
  rw [walkLaurent_word_expansion]
  simp only [freeCount, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.card_filter]

theorem walkLaurent_probability (d n : ℕ) :
    freeProbability n (0:Grid d) 0 = (((walkLaurentStep d)^n) 0 : ℝ)/(2*(d:ℝ))^n := by
  rw [walkLaurent_coeff, freeProbability]

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Each coordinate is a unit circle with normalized Haar measure. -/
def walkAngleLaw (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance walkAngleLaw_probability (d : ℕ) : IsProbabilityMeasure (walkAngleLaw d) := by
  unfold walkAngleLaw
  infer_instance

def walkCosineAverage (d : ℕ) (θ : UnitAddTorus (Fin d)) : ℝ :=
  (∑ i, (fourier 1 (θ i)).re) / d

private theorem monomial_integral {d : ℕ} (z : Grid d) :
    (∫ θ, mFourier z θ ∂walkAngleLaw d) = if z = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) (0:Grid d) z
  simpa [ContinuousMap.inner_toLp, mFourier_zero, eq_comm, walkAngleLaw] using h

private def stepCharacter {d : ℕ} (θ : UnitAddTorus (Fin d)) : ℂ :=
  ∑ s : Direction d, mFourier (step 0 s) θ

private theorem step_character_words {d : ℕ} (n : ℕ) (θ : UnitAddTorus (Fin d)) :
    stepCharacter θ ^ n = ∑ w : Word d n, mFourier (endpoint n w 0) θ := by
  induction n with
  | zero => simp [Word,wordFintype,endpoint,mFourier_zero]
  | succ n ih =>
    rw [pow_succ',ih]
    change stepCharacter θ * _ = ∑ w : Direction d × Word d n, mFourier (endpoint n w.2 (step 0 w.1)) θ
    rw [Fintype.sum_prod_type,stepCharacter,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [endpoint_translation n w (step 0 s),mFourier_add]

private theorem step_character_real {d : ℕ} (θ : UnitAddTorus (Fin d)) :
    stepCharacter θ = 2*(∑ i, (fourier 1 (θ i)).re : ℝ) := by
  rw [stepCharacter,Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have hpos : step (0:Grid d) (i,true) = Pi.single i 1 := by
    funext j
    by_cases h : j=i
    · subst j; simp [step]
    · simp [step,h]
  have hneg : step (0:Grid d) (i,false) = -(Pi.single i (1:ℤ)) := by
    funext j
    by_cases h : j=i
    · subst j; simp [step]
    · simp [step,h]
  rw [hpos,hneg,mFourier_neg,mFourier_single]
  apply Complex.ext
  · simp; ring
  · simp

/-- Fourier inversion for actual nearest-neighbour return probabilities. This
is the moment of the real average of the cosines of independent angles. -/
theorem freeProbability_return_moment (d n : ℕ) :
    freeProbability n (0:Grid d) 0 = ∫ θ, (walkCosineAverage d θ)^n ∂walkAngleLaw d := by
  classical
  have hint (w : Word d n) : Integrable (fun θ => mFourier (endpoint n w 0) θ) (walkAngleLaw d) :=
    (mFourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcount : (∫ θ, stepCharacter θ ^ n ∂walkAngleLaw d) = (freeCount n (0:Grid d) 0:ℂ) := by
    simp_rw [step_character_words]
    rw [integral_finset_sum _ (fun w _ => hint w)]
    simp_rw [monomial_integral]
    simp only [freeCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hr (θ : UnitAddTorus (Fin d)) : (walkCosineAverage d θ : ℂ) =
      stepCharacter θ / (2*(d:ℂ)) := by
    rw [step_character_real,walkCosineAverage]; push_cast; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow,hr,div_pow]
  rw [integral_div, hcount]
  simp [freeProbability]

theorem walkCosineAverage_abs_le_one {d : ℕ} (hd : 0 < d) (θ : UnitAddTorus (Fin d)) :
    |walkCosineAverage d θ| ≤ 1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [walkCosineAverage, abs_div, abs_of_pos hd', div_le_one hd']
  calc
    _ ≤ ∑ i, |(fourier 1 (θ i)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
    _ = _ := by simp

theorem freeProbability_even_antitone {d : ℕ} (hd : 0 < d) :
    Antitone (fun n : ℕ => freeProbability (2*n) (0:Grid d) 0) := by
  intro m n hmn
  simp only [freeProbability_return_moment]
  have hcont : Continuous (walkCosineAverage d) :=
    (continuous_finset_sum _ (fun i _ => Complex.continuous_re.comp ((fourier 1).continuous.comp
      (continuous_apply i)))).div_const _
  have hi (k : ℕ) := (hcont.pow k).integrable_of_hasCompactSupport (μ := walkAngleLaw d)
    (HasCompactSupport.of_compactSpace _)
  apply integral_mono (hi _) (hi _)
  intro θ
  change (walkCosineAverage d θ)^(2*n) ≤ (walkCosineAverage d θ)^(2*m)
  calc
    _ = |walkCosineAverage d θ|^(2*n) := ((even_two.mul_right n).pow_abs _).symm
    _ ≤ |walkCosineAverage d θ|^(2*m) :=
      pow_le_pow_of_le_one (abs_nonneg _) (walkCosineAverage_abs_le_one hd _) (by omega)
    _ = _ := (even_two.mul_right m).pow_abs _

private theorem continuous_cosine_average (d : ℕ) : Continuous (walkCosineAverage d) :=
  (continuous_finset_sum _ (fun i _ => Complex.continuous_re.comp ((fourier 1).continuous.comp
    (continuous_apply i)))).div_const _

private theorem average_of_deletions {d : ℕ} (hd : 0 < d) (θ : UnitAddTorus (Fin (d+1))) :
    ∑ i : Fin (d+1), (((d:ℝ)+1)⁻¹ * walkCosineAverage d (fun j => θ (i.succAbove j))) =
      walkCosineAverage (d+1) θ := by
  let f (i : Fin (d+1)) := (fourier 1 (θ i)).re
  have hdel (i : Fin (d+1)) : (∑ j, f (i.succAbove j)) = (∑ j, f j)-f i := by
    have h := Fin.sum_univ_succAbove f i
    linarith
  change ∑ i : Fin (d+1), (((d:ℝ)+1)⁻¹ * ((∑ j, f (i.succAbove j))/(d:ℝ))) =
    (∑ j, f j)/((d+1:ℕ):ℝ)
  simp_rw [hdel]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- Deleting one angle preserves the lower-dimensional product Haar law.
Convexity gives the dimension decrease of every even return moment. -/
theorem freeProbability_even_dimension_step {d : ℕ} (hd : 0 < d) (n : ℕ) :
    freeProbability (2*n) (0:Grid (d+1)) 0 ≤ freeProbability (2*n) (0:Grid d) 0 := by
  rw [freeProbability_return_moment,freeProbability_return_moment]
  let F (θ : UnitAddTorus (Fin d)) := walkCosineAverage d θ ^ (2*n)
  let w : ℝ := ((d:ℝ)+1)⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw₁ : ∑ _i : Fin (d+1), w = 1 := by dsimp [w]; simp [ne_of_gt (by positivity : 0 < (d:ℝ)+1)]
  let del (i : Fin (d+1)) (θ : UnitAddTorus (Fin (d+1))) := fun j => θ (i.succAbove j)
  have hcF : Continuous F := (continuous_cosine_average d).pow _
  have hcont (i) : Continuous (fun θ => w * F (del i θ)) :=
    continuous_const.mul (hcF.comp (continuous_pi (fun j => continuous_apply _)))
  have hpoint (θ : UnitAddTorus (Fin (d+1))) :
      walkCosineAverage (d+1) θ ^ (2*n) ≤ ∑ i, w * F (del i θ) := by
    have h := ((even_two.mul_right n).convexOn_pow (𝕜 := ℝ)).map_sum_le
      (fun _ _ => hw) hw₁ (fun i _ => Set.mem_univ (walkCosineAverage d (del i θ)))
    simp only [smul_eq_mul] at h
    exact (average_of_deletions hd θ) ▸ h
  have hdel (i : Fin (d+1)) :
      (∫ θ, F (del i θ) ∂walkAngleLaw (d+1)) = ∫ θ, F θ ∂walkAngleLaw d := by
    let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) i
    have hmap := measurePreserving_piFinSuccAbove
      (fun _ : Fin (d+1) => (AddCircle.haarAddCircle : Measure UnitAddCircle)) i
    have h := hmap.integral_comp' (fun x => F x.2)
    simpa [walkAngleLaw,del,integral_fun_snd] using h
  calc
    _ ≤ ∫ θ, ∑ i, w*F (del i θ) ∂walkAngleLaw (d+1) := by
      apply integral_mono _ _ hpoint
      · exact ((continuous_cosine_average _).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (continuous_finset_sum _ (fun i _ => hcont i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ => (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simp_rw [integral_const_mul,hdel]
      rw [← Finset.sum_mul,hw₁,one_mul]

theorem freeProbability_even_dimension_le {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) (n : ℕ) :
    freeProbability (2*n) (0:Grid D) 0 ≤ freeProbability (2*n) (0:Grid d) 0 := by
  induction D, hD using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (freeProbability_even_dimension_step (by omega : 0 < i) n).trans ih

end
end RFHeisenberg.KilledWalk
