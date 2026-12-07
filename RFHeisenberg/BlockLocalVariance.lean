import RFHeisenberg.LocalPotentialControl
import RFHeisenberg.SquarePolynomialMoments
import RFHeisenberg.ActualSeedGeometry
import Mathlib.Probability.Independence.Integration

/-! Finite-volume variance and higher moments of sums of centered local
polynomials. Used for the degree-four coefficient in (CB.2). -/
namespace RFHeisenberg
open MeasureTheory ProbabilityTheory KilledWalk MvPolynomial
noncomputable section
variable {d N : ℕ}

private theorem close_sites_card (P : Finset (Site d N)) (x : Site d N) (l : ℕ) :
    (P.filter (fun y => responseRadius x y≤l)).card ≤ (2*l+1)^d := by
  rw [←Seed.card_cube (gridSite x) l]
  apply Finset.card_le_card_of_injOn gridSite
  · intro y hy
    apply (Seed.mem_cube ..).mpr
    intro i
    have hh := (Finset.le_sup (s:=Finset.univ) (f:=fun j => (gridSite y j-gridSite x j).natAbs)
      (Finset.mem_univ i)).trans (Finset.mem_filter.mp hy).2
    omega
  · intro y hy z hz he
    funext i
    apply Fin.ext
    have hh := congrFun he i
    change ((y i).val:ℤ)=(z i).val at hh
    omega

set_option maxHeartbeats 600000 in
/-- Distinct far sites have exactly zero covariance under the actual product
law. Each site contributes at most the number of sites in its enlarged ball. -/
theorem block_local_sum_square (P : Finset (Site d N)) (r : ℕ) (X : Site d N → Field d N → ℝ)
    (hc : ∀ x, Continuous (X x))
    (hr : ∀ x g h, (∀ y, responseRadius x y≤r → g y=h y) → X x g=X x h)
    (hz : ∀ x, (∫ g, X x g ∂squareFieldLaw (Site d N) 1)=0)
    {b : ℝ} (hb : 0≤b) (hI : ∀ x, (∫ g, X x g^2 ∂squareFieldLaw (Site d N) 1)≤b) :
    (∫ g, (∑ x ∈ P, X x g)^2 ∂squareFieldLaw (Site d N) 1)≤P.card*(4*r+1:ℕ)^d*(b:ℝ) := by
  classical
  let ν := squareFieldLaw (Site d N) 1
  have symm (y z : Site d N) : responseRadius y z=responseRadius z y := by
    unfold responseRadius gridRadius
    congr 1
    funext i
    change (gridSite z i-gridSite y i).natAbs=(gridSite y i-gridSite z i).natAbs
    rw [←neg_sub (gridSite y i) (gridSite z i),Int.natAbs_neg]
  have cov (x y : Site d N) : (∫ g, X x g*X y g ∂ν) ≤ (if responseRadius x y≤2*r then b else 0) := by
    split_ifs with h
    · have hh := integral_mono (μ:=ν) (integrable_continuous_square (by norm_num) ((hc x).mul (hc y)))
        (integrable_continuous_square (by norm_num) (((hc x).pow 2).add ((hc y).pow 2) |>.div_const 2))
        (fun g => by nlinarith only [sq_nonneg (X x g-X y g)])
      rw [integral_div,integral_add (integrable_continuous_square (by norm_num) ((hc x).pow 2))
        (integrable_continuous_square (by norm_num) ((hc y).pow 2))] at hh
      linarith only [hh,hI x,hI y]
    · let center : Bool → Site d N := fun i => if i then x else y
      let S i := faceReadSites (center i) r
      let ext (i : Bool) (f : S i → Fin 2 → ℝ) : Field d N := fun z => if hz : z∈S i then f ⟨z,hz⟩ else 0
      have hdis : Disjoint (S true) (S false) := by
        apply Finset.disjoint_left.mpr
        intro z hx hy
        have h₁ : responseRadius x z≤r := (Finset.mem_filter.mp hx).2
        have h₂ : responseRadius y z≤r := (Finset.mem_filter.mp hy).2
        have H := responseRadius_triangle x z y
        rw [symm z y] at H
        omega
      have hj : Pairwise fun i j => Disjoint (S i) (S j) := by
        intro i j hn
        cases i <;> cases j <;> simp_all [Disjoint.symm hdis]
      have hcont (i : Bool) : Continuous (ext i) := by
        apply continuous_pi
        intro z
        by_cases H : z∈S i <;> simp [ext,H,continuous_const,continuous_apply]
      let F (i : Bool) (f : S i → Fin 2 → ℝ) := X (center i) (ext i f)
      have hfr (i : Bool) (g : Field d N) : F i (fun z => g z.val)=X (center i) g := by
        apply hr
        intro z hz
        have H : z∈S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
        simp [ext,H]
      have H := iIndepFun_disjoint_field_reads S hj F (fun i => ((hc _).comp (hcont i)).measurable)
        (by norm_num : (0:ℝ)<1)
      simp only [hfr] at H
      have hi : IndepFun (X x) (X y) ν := H.indepFun (show true≠false by decide)
      rw [hi.integral_fun_mul_eq_mul_integral (hc x).aestronglyMeasurable (hc y).aestronglyMeasurable,
        hz x,zero_mul]
  have hx (x : Site d N) : (∑ y ∈ P, ∫ g, X x g*X y g ∂ν)≤((4*r+1:ℕ)^d:ℕ)*b := by
    apply (Finset.sum_le_sum (fun y _ => cov x y)).trans
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast (by simpa [show 2*(2*r)+1=4*r+1 by omega] using close_sites_card P x (2*r))
  have he (g : Field d N) : (∑ x∈P, X x g)^2 =∑ x∈P, ∑ y∈P, X x g*X y g := by
    rw [sq,Finset.sum_mul];simp only [Finset.mul_sum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun x _ => integrable_continuous_square (by norm_num)
    (continuous_finset_sum P (fun y _ => (hc x).mul (hc y))))]
  have hrow (x : Site d N) :
      (∫ g, ∑ y∈P, X x g*X y g ∂squareFieldLaw (Site d N) 1) =
        ∑ y∈P, ∫ g, X x g*X y g ∂ν :=
    integral_finset_sum P (fun y _ => integrable_continuous_square (t:=1) (by norm_num) ((hc x).mul (hc y)))
  calc
    _ = ∑ x ∈ P, ∑ y ∈ P, ∫ g, X x g*X y g ∂ν := Finset.sum_congr rfl (fun x _ => hrow x)
    _ ≤ ∑ _x ∈ P, (((4*r+1:ℕ)^d:ℕ):ℝ)*b := Finset.sum_le_sum (fun x _ => hx x)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_pow,mul_assoc]

theorem block_local_sum_even_moment (P : Finset (Site d N)) (r v : ℕ) (X : Site d N → Field d N → ℝ)
    (hc : ∀ x, Continuous (X x))
    (hr : ∀ x g h, (∀ y, responseRadius x y≤r → g y=h y) → X x g=X x h)
    (hz : ∀ x, (∫ g, X x g ∂squareFieldLaw (Site d N) 1)=0)
    {b : ℝ} (hb : 0≤b) (hI : ∀ x, (∫ g, X x g^2 ∂squareFieldLaw (Site d N) 1)≤b)
    (p : MvPolynomial (Site d N × Fin 2) ℝ) (hp : p.totalDegree≤4)
    (he : ∀ g, evalField p g=∑ x∈P, X x g) :
    (∫ g, (∑ x∈P, X x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤
      ((coordinateDamping v)⁻¹^8*(P.card*((4*r+1:ℕ)^d:ℕ)*b))^(v+1) := by
  have H := square_polynomial_even_moment p 4 hp (le_refl 4) v
  simp only [he] at H
  apply H.trans
  have hρ := (coordinateDamping_pos v).le
  apply pow_le_pow_left₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ) _) (integral_nonneg fun g => sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hρ) _)
  simpa using block_local_sum_square P r X hc hr hz hb hI

end
end RFHeisenberg
