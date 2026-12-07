import RFHeisenberg.PinnedIncidenceMass
import RFHeisenberg.RawAngularMajorant
import RFHeisenberg.TorqueCoefficientBudget

/-! A single random variable controlling the four site coefficients and every
incident bond coefficient at all angles. Its moments cost no power of volume. -/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

def bondJetAmplitude (a : Site d N → ℝ) (e : PinnedEdgeSlot d N) :=
  ∑ y, |pinnedIncidence d N e y| * a y

def torqueNeighborhood (A μ : ℝ) (x : Site d N) (g : Field d N) :=
  1 + rawAngleBudget A μ x g + ∑ y, incidentNeighborWeight x y * rawAngleBudget A μ y g

theorem torqueNeighborhood_continuous (hd : 5≤d) (A μ : ℝ) (x : Site d N) :
    Continuous (torqueNeighborhood A μ x) :=
  (continuous_const.add (rawAngleBudget_continuous hd A μ x)).add
    (continuous_finset_sum _ fun y _ => continuous_const.mul (rawAngleBudget_continuous hd A μ y))

theorem torqueNeighborhood_bounds {A : ℝ} (hA : 0≤A) (μ : ℝ) (x : Site d N) (g : Field d N) :
    let a := fun y => rawAngleBudget A μ y g
    let B := torqueNeighborhood A μ x g
    1≤B ∧ a x≤B ∧ ∀ e, pinnedIncidence d N e x≠0 → bondJetAmplitude a e ≤ B := by
  intro a B
  have ha y : 0≤a y := rawAngleBudget_nonneg hA μ y g
  have hs : 0 ≤ ∑ y, incidentNeighborWeight x y * a y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (incidentNeighborWeight_nonneg x y) (ha y)
  have h : ∑ y, incidentNeighborWeight x y*a y =
      ∑ e, |pinnedIncidence d N e x| * bondJetAmplitude a e := by
    simp only [incidentNeighborWeight,bondJetAmplitude,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  change 1≤1+a x+_ ∧ a x≤1+a x+_ ∧ _
  refine ⟨by linarith only [ha x,hs],by linarith only [hs],?_⟩
  intro e he
  have hp j : 0≤bondJetAmplitude a j := Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (ha y)
  have H := Finset.single_le_sum (s:=Finset.univ) (fun j _ =>
    mul_nonneg (abs_nonneg (pinnedIncidence d N j x)) (hp j)) (Finset.mem_univ e)
  rw [pinnedIncidence_unit_of_ne he,one_mul,←h] at H
  change _≤1+a x+_
  linarith only [ha x,H]

theorem torqueNeighborhood_moment (d : ℕ) (hd : 5≤d) {A : ℝ} (hA : 0≤A) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ x : Site d N,
      (∫ g, (torqueNeighborhood A μ x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  obtain ⟨b,hb,H⟩ := rawAngleBudget_moment d hd hA v
  let B := max 1 b
  have hB : 1≤B := le_max_left .. 
  have hB₀ := zero_le_one.trans hB
  have hbp : b≤B^n := (le_max_right 1 b).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hn)
  refine ⟨(1+(1+6*(d:ℝ))*B)^n,by positivity,?_⟩
  intro N μ hm hm₁ hN x
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let w (y : Site d N) := (if y=x then (1:ℝ) else 0)+incidentNeighborWeight x y
  have hw (y) : 0≤w y := add_nonneg (by split <;> norm_num) (incidentNeighborWeight_nonneg x y)
  let F : Option (Site d N) → Field d N → ℝ := fun j g => j.elim 1 (fun y => w y*rawAngleBudget A μ y g)
  let k : Option (Site d N) → ℝ := fun j => j.elim 1 (fun y => w y*B)
  have hk (i) : 0≤k i := by cases i with
    | none => exact zero_le_one
    | some j => exact mul_nonneg (hw j) hB₀
  have hf (i) (g) : 0≤F i g := by cases i with
    | none => exact zero_le_one
    | some j => exact mul_nonneg (hw j) (rawAngleBudget_nonneg hA μ j g)
  have hi (i) : Integrable (fun g => (F i g)^n) ν := by
    cases i with
    | none => exact integrable_const ((1:ℝ)^n)
    | some j =>
      exact integrable_continuous_square (t:=1) (by norm_num)
        ((continuous_const.mul (rawAngleBudget_continuous hd A μ j)).pow n)
  have hM (i) : (∫ g, (F i g)^n ∂ν) ≤ (k i)^n := by
    cases i with
    | none => simp [F,k,ν]
    | some j =>
      change (∫ g, (w j*rawAngleBudget A μ j g)^n ∂ν)≤(w j*B)^n
      simp only [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((H hm hm₁ hN j).trans hbp) (pow_nonneg (hw _) _)
  have hsum := moment_sum_le ν n hn F k hk hf hi hM
  have he (g) : ∑ i, F i g = torqueNeighborhood A μ x g := by
    simp [F,Fintype.sum_option,w,add_mul,Finset.sum_add_distrib,ite_mul,torqueNeighborhood,add_assoc]
  have htot : ∑ i, k i ≤ 1+(1+6*(d:ℝ))*B := by
    simp only [Fintype.sum_option,k,Option.elim_some,Option.elim_none,w,←Finset.sum_mul,Finset.sum_add_distrib]
    simp
    have hmass := incidentNeighborWeight_mass x
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add_left hmass 1) hB₀]
  simp only [he] at hsum
  exact hsum.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hk j) htot n)

theorem siteJet_bound :
    ∃ A : ℝ, 0≤A ∧ ∀ {d N : ℕ} (g : Field d N) (μ s : ℝ) (x : Site d N),
      let h := pinnedAngularJet g μ s
      localJetSize (h.first x) (h.second x) (h.third x) (centeredAngularFourth g μ s x) ≤
        rawAngleBudget A μ x g := by
  obtain ⟨A,hA,H⟩ := physical_response_sample_bound (j:=4) (Or.inr rfl) 0
  refine ⟨A,hA,?_⟩
  intro d N g μ s x h
  have hz : |centeredAngularFourth g μ s x|≤A*responseSampleSum 4 μ x g := by
    simpa [physicalResponseOfOrder] using H g μ x s
  exact add_le_add (add_le_add (add_le_add (physical_first_pointwise μ s x g)
    (quadratic_sample_bounds μ x g s).1) (thirdAngleBudget_bounds μ x g s).1) hz

theorem bondJet_bound (u v w z a : Site d N → ℝ)
    (h : ∀ y, localJetSize (u y) (v y) (w y) (z y) ≤ a y) (e : PinnedEdgeSlot d N) :
    localJetSize (pinnedGradient u e) (pinnedGradient v e) (pinnedGradient w e) (pinnedGradient z e) ≤
      bondJetAmplitude a e := by
  have hb (f : Site d N → ℝ) : |pinnedGradient f e| ≤ ∑ y, |pinnedIncidence d N e y| * |f y| := by
    simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct,←abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  apply (add_le_add (add_le_add (add_le_add (hb u) (hb v)) (hb w)) (hb z)).trans
  simp only [←Finset.sum_add_distrib,←mul_add,bondJetAmplitude]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (abs_nonneg _)

end
end RFHeisenberg
