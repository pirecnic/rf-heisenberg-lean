import RFHeisenberg.PhysicalPotentialEstimate
import RFHeisenberg.PhysicalCurrentPayment
import RFHeisenberg.PinnedMeanAbsorption
import RFHeisenberg.PhysicalEnergyLedger
import RFHeisenberg.PhysicalCubicFlux

/-! The site potential and the physical quadratic current at the full-box
mass of the zero-label trial. -/
namespace RFHeisenberg.Wall
open MeasureTheory Metric Real
noncomputable section
variable {d N : ℕ}

private def wellCoefficient (d : ℕ) : ℝ :=
  (1 / (60*(2*(d:ℝ)+1)^3) / 4)*(32/π^2)

/-- With all sites read and mass `t²`, the force error scale is exactly
`2t⁵`. The lower bound has a well coefficient independent of the box size. -/
theorem full_box_site_potential (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∃ M : Site d N → Field d N → ℝ,
        (∀ x, Integrable (fun g => M x g^2) (squareFieldLaw (Site d N) 1)) ∧
        (∀ x, (∫ g, M x g^2 ∂squareFieldLaw (Site d N) 1)≤C) ∧
        ∀ (g : Field d N), (∀ x i, |g x i|≤1) → ∀ a : Config d N,
          c*t^4*(∑ x, infDist (a x) fourWells^2) -
              t^5*(∑ x, M x g*dist (a x) 0) ≤
            ∑ x, (sitePotential g t (fun y => acceptedLocalCorrection (t^2) t δ N y g) x (a x).toReal -
              sitePotential g t (fun y => acceptedLocalCorrection (t^2) t δ N y g) x 0) := by
  obtain ⟨C,hC,H⟩ := physical_potential_well_lower d hd hδ 0
  refine ⟨wellCoefficient d,4*C,by unfold wellCoefficient; positivity,by positivity,?_⟩
  intro N t ht ht₁ hN
  have hμ := sq_pos_of_pos ht
  have hμ₁ : t^2≤1 := pow_le_one₀ ht.le ht₁
  have hμN : 1≤t^2*N := by
    have hceil : t⁻¹^2≤(N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    calc
      1 = t^2*t⁻¹^2 := by field_simp
      _ ≤ t^2*N := mul_le_mul_of_nonneg_left hceil (sq_nonneg _)
  choose Y hY hY₀ hI hwell using H hμ hμ₁ hμN ht.le ht₁ N
  refine ⟨fun x g => 2*Y x g,fun x =>
    integrable_continuous_square (by norm_num) ((continuous_const.mul (hY x)).pow 2),?_,?_⟩
  · intro x
    simp only [mul_pow,integral_const_mul]
    rw [show (2:ℝ)^2=4 by norm_num]
    exact mul_le_mul_of_nonneg_left (hI x) (by norm_num : (0:ℝ)≤4)
  · intro g hg a
    have hs : siteTorqueErrorScale N N (t^2) t = 2*t^5 := by
      simp only [siteTorqueErrorScale,le_refl,if_true,add_zero]
      ring
    have hcoef (x : Site d N) : wellCoefficient d*t^4 ≤
        (t^4*massiveFourthCoefficient d N ((t^2)^2) x/4)*(32/π^2) := by
      have hm := KilledWalk.physical_coefficient_QS2 hd (sq_nonneg (t^2)) x
      have hden : (60:ℝ)*(2*d+(t^2)^2)^3≤60*(2*d+1)^3 := by
        gcongr
        exact pow_le_one₀ hμ.le hμ₁
      have hbase := (one_div_le_one_div_of_le (by positivity) hden).trans hm
      unfold wellCoefficient
      calc
        _ = (t^4*(1/(60*(2*(d:ℝ)+1)^3))/4)*(32/π^2) := by ring
        _ ≤ _ := by gcongr
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hh := hwell x g (hg x) (a x)
    rw [hs] at hh
    apply le_trans _ hh
    have hw := mul_le_mul_of_nonneg_right (hcoef x) (sq_nonneg (infDist (a x) fourWells))
    linarith only [hw]

/-- Young's inequality pays the deviation of the complete physical flux
from its quadratic coefficient using a common squared budget on each slot. -/
theorem full_box_flux_payment (a : Config d N) (g : Field d N) {t η : ℝ}
    (ht : 0<t) (hη : 0<η) (δ : ℝ) (B : PinnedEdgeSlot d N → ℝ)
    (hB : ∀ e, |physicalCorrectedBondFlux (t^2) t δ N e g -
      t^2*secondBondCoefficient g (t^2) e| ≤ B e) :
    |∑ e, physicalCorrectedBondFlux (t^2) t δ N e g * Seed.labelBond a e| ≤
      (((2/π)*η*(8*(d:ℝ)))+2*η)*(∑ i, ∑ x, bondCost a i x) +
      (currentPayment t (t^2) η g + (1/(4*η))*(∑ e, B e^2)) := by
  let F (e : PinnedEdgeSlot d N) := physicalCorrectedBondFlux (t^2) t δ N e g
  let Q (e : PinnedEdgeSlot d N) := t^2*secondBondCoefficient g (t^2) e
  let β := Seed.labelBond a
  have hy (e) : |(F e-Q e)*β e| ≤ η*β e^2+(1/(4*η))*B e^2 := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (hB e) (abs_nonneg (β e))).trans
    apply le_of_mul_le_mul_left (a:=4*η) _ (by positivity)
    have he : 4*η*(η*β e^2+(1/(4*η))*B e^2) = (2*η*|β e|)^2+B e^2 := by
      simp only [mul_pow,sq_abs]
      field_simp
      ring
    rw [he]
    nlinarith only [sq_nonneg (2*η*|β e|-B e)]
  have hsplit : (∑ e, F e*β e) = (∑ e, Q e*β e) + ∑ e, (F e-Q e)*β e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hy e))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,β,labelBond_square_sum] at hsum
  change |∑ e, F e*β e| ≤ _
  rw [hsplit]
  have hQ := physical_current_payment a g t (sq_pos_of_pos ht) hη
  exact (abs_add_le ..).trans ((add_le_add hQ hsum).trans_eq (by ring))

/-- The two payments have total mean of order `t⁶` per site when the
physical flux error on each slot has second moment of order `t⁶`. -/
theorem full_box_flux_payment_mean (d : ℕ) (hd : 5≤d) {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∀ (B : PinnedEdgeSlot d N → Field d N → ℝ) (A : ℝ),
      let ν := squareFieldLaw (Site d N) 1
      (∀ e, Integrable (fun g => B e g^2) ν) →
      (∀ e, (∫ g, B e g^2 ∂ν)≤A*t^6) →
      let R g := (currentPayment t (t^2) η g+(1/(4*η))*(∑ e, B e g^2))/(N:ℝ)^d
      Integrable R ν ∧ (∫ g, R g ∂ν) ≤ (C+(1/(4*η))*(2*d)*A)*t^6 := by
  obtain ⟨C,hC,H⟩ := physical_current_payment_mean d hd hη
  refine ⟨C,hC,?_⟩
  intro N t ht ht₁ hN B A ν hi hB R
  obtain ⟨hiQ,hQ⟩ := H ht ht₁ hN
  have hiB := (integrable_finset_sum Finset.univ (fun e _ => hi e)).const_mul (1/(4*η))
  refine ⟨(hiQ.add hiB).div_const _,?_⟩
  dsimp only [R]
  rw [integral_div,integral_add hiQ hiB,integral_const_mul,integral_finset_sum _ (fun e _ => hi e)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hB e)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,PinnedEdgeSlot,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Site,Fintype.card_fun,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hs
  have hvol := pow_pos (Nat.cast_pos (α:=ℝ).mpr ((wallWidth_bounds ht ht₁).1.trans_le hN)) d
  apply (div_le_iff₀ hvol).mpr
  exact (add_le_add hQ (mul_le_mul_of_nonneg_left hs (by positivity : 0≤1/(4*η)))).trans_eq (by ring)

/-- Against the physical image of the zero label, ground-state minimality,
the site well estimate and the paid flux give the normalized energy premise
of `ContinuousMeanComparison`. The remaining exchange inequality is a
one-sided comparison of two actual microscopic Hamiltonians. -/
theorem corrected_energy_from_zero_trial (a : Config d N) (g : Field d N) {t η c : ℝ}
    (ht : 0<t) (hη : 0<η) (hc : 0<c) (δ : ℝ) (M : Site d N → ℝ)
    (B : PinnedEdgeSlot d N → ℝ)
    (habsorb : c+((2/π)*η*(8*(d:ℝ))+2*η) ≤ 1/π^2)
    (hB : ∀ e, |physicalCorrectedBondFlux (t^2) t δ N e g -
      t^2*secondBondCoefficient g (t^2) e| ≤ B e) :
    let U := correctedConfig (t^2) t δ N g
    let E := ∑ i, ∑ x, bondCost a i x
    let V := ∑ x, (sitePotential g t (fun y => acceptedLocalCorrection (t^2) t δ N y g) x (a x).toReal -
      sitePotential g t (fun y => acceptedLocalCorrection (t^2) t δ N y g) x 0)
    let Q := ∑ e, physicalCorrectedBondFlux (t^2) t δ N e g * Seed.labelBond a e
    IsGroundState 1 (multiplyField t g) (U a) →
    c*t^4*(∑ x, infDist (a x) fourWells^2)-t^5*(∑ x, M x*dist (a x) 0) ≤ V →
    E/π^2 + V + Q ≤ hamiltonian 1 (multiplyField t g) (U a)-hamiltonian 1 (multiplyField t g) (U 0) →
    correctedEnergyDensity a t ≤ t^5*siteMean (fun x => (M x/c)*dist (a x) 0) +
      ((currentPayment t (t^2) η g+(1/(4*η))*(∑ e, B e^2))/(N:ℝ)^d)/c := by
  intro U E V Q hground hwell hsplit
  have hE : 0≤E := by dsimp only [E]; rw [← labelBond_square_sum]; positivity
  have hpaid := full_box_flux_payment a g ht hη δ B hB
  change |Q|≤_ at hpaid
  have hsum : c*(E+t^4*(∑ x, infDist (a x) fourWells^2)) ≤
      t^5*(∑ x, M x*dist (a x) 0)+
      (currentPayment t (t^2) η g+(1/(4*η))*(∑ e, B e^2)) := by
    change |Q| ≤ _*E+_ at hpaid
    have hcoef := mul_le_mul_of_nonneg_right habsorb hE
    rw [one_div_mul_eq_div] at hcoef
    linarith only [hwell,hsplit,hground (U 0),neg_abs_le Q,hpaid,hcoef]
  have hb := div_le_div_of_nonneg_right hsum (by positivity : 0≤(N:ℝ)^d)
  unfold correctedEnergyDensity siteMean
  change (E+_)/(N:ℝ)^d ≤ _
  apply le_of_mul_le_mul_left (a:=c) _ hc
  convert hb using 1
  · ring
  · simp only [div_mul_eq_mul_div,← Finset.sum_div]
    field_simp

/-- The full-box normal form supplies the energy errors and their moments
simultaneously for all corrected ground states of the unit-square sample. -/
theorem full_box_ground_energy_errors (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ)
    (hδ₁ : δ≤1) (hsmall : 5*δ≤1/π^2) :
    ∃ CM CR : ℝ, 0≤CM ∧ 0≤CR ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∃ (M : Site d N → Field d N → ℝ) (R : Field d N → ℝ),
        let ν := squareFieldLaw (Site d N) 1
        (∀ x, Integrable (fun g => M x g^2) ν) ∧ Integrable R ν ∧
        (∀ x, (∫ g, M x g^2 ∂ν)≤CM) ∧ (∫ g, R g ∂ν)≤CR*t^6 ∧
        ∀ᵐ g ∂ν, ∀ a : Config d N, IsGroundState 1 (multiplyField t g) (correctedConfig (t^2) t δ N g a) →
          correctedEnergyDensity a t ≤ t^5*siteMean (fun x => M x g*dist (a x) 0)+R g := by
  obtain ⟨c₀,K,hc₀,hK,HP⟩ := full_box_site_potential d hd hδ
  let c := min c₀ (1/(2*π^2))
  let η := 1/(2*π^2*((2/π)*(8*(d:ℝ))+2))
  have hc : 0<c := lt_min hc₀ (by positivity)
  have hη : 0<η := by dsimp [η]; positivity
  have hcoef : c+((2/π)*η*(8*(d:ℝ))+2*η) ≤ 1/π^2 := by
    have hf : (2/π)*η*(8*(d:ℝ))+2*η=1/(2*π^2) := by
      have hh : 0<(2/π)*(8*(d:ℝ))+2 := by positivity
      dsimp [η]
      field_simp
    rw [hf]
    have hh : 1/(2*π^2)+1/(2*π^2) = 1/π^2 := by ring
    exact (add_le_add_right (min_le_right ..) _).trans_eq hh
  obtain ⟨A,hA,HF⟩ := physical_bond_cubic d hd hδ 0
  obtain ⟨L,hL,HR⟩ := full_box_flux_payment_mean d hd hη
  let D := L+(1/(4*η))*(2*d)*A
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨K/c^2,D/c,by positivity,by positivity,?_⟩
  intro N t ht ht₁ hN
  have hμ := sq_pos_of_pos ht
  have hμ₁ := pow_le_one₀ ht.le ht₁ (n:=2)
  have hμN : 1≤t^2*N := by
    have hceil : t⁻¹^2≤(N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    calc
      1 = t^2*t⁻¹^2 := by field_simp
      _ ≤ t^2*N := mul_le_mul_of_nonneg_left hceil (sq_nonneg _)
  obtain ⟨Y,hYi,hYM,hV⟩ := HP ht ht₁ hN
  choose Z hZ hZ₀ hZM hZf using HF hμ hμ₁ hμN ht.le ht₁ N
  let B (e : PinnedEdgeSlot d N) (g : Field d N) := t^3*Z e g
  let ν := squareFieldLaw (Site d N) 1
  have hBi (e) : Integrable (fun g => B e g^2) ν :=
    integrable_continuous_square (by norm_num) ((continuous_const.mul (hZ e)).pow 2)
  have hBM (e) : (∫ g, B e g^2 ∂ν) ≤ A*t^6 := by
    simp only [B,mul_pow,integral_const_mul,← pow_mul]
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hZM e) (by positivity)
  let P (g : Field d N) := (currentPayment t (t^2) η g+(1/(4*η))*(∑ e, B e g^2))/(N:ℝ)^d
  obtain ⟨hPi,hPM⟩ := HR ht ht₁ hN B A hBi hBM
  refine ⟨fun x g => Y x g/c,fun g => P g/c,?_,hPi.div_const _,?_,?_,?_⟩
  · intro x
    simp only [div_pow]
    exact (hYi x).div_const _
  · intro x
    simp only [div_pow,integral_div]
    exact div_le_div_of_nonneg_right (hYM x) (sq_nonneg _)
  · rw [integral_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hPM hc.le
  · filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
    intro a hground
    let v := fun y => acceptedLocalCorrection (t^2) t δ N y g
    have hsmall' (x : Site d N) (s : ℝ) : |v x s|≤δ ∧ |deriv (v x) s|≤δ := by
      classical
      dsimp only [v]
      unfold acceptedLocalCorrection
      split_ifs with h
      · obtain ⟨p,q,hp,hq,hpq⟩ := h
        constructor <;> linarith only [hp s,hq s,hpq,abs_nonneg (localAngleCorrection (t^2) t N x g s),
          abs_nonneg (deriv (localAngleCorrection (t^2) t N x g) s)]
      · simpa only [abs_zero,deriv_const] using And.intro hδ.le hδ.le
    apply corrected_energy_from_zero_trial a g ht hη hc δ (fun x => Y x g) (fun e => B e g)
      hcoef (fun e => by simpa only [le_refl,if_true,add_zero,B] using hZf e g) hground
    · have hh := hV g (fun x i => abs_le.mpr (hg x i)) a
      apply le_trans _ hh
      apply sub_le_sub_right
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) (pow_nonneg ht.le 4))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have H := corrected_energy_difference (by omega : 0<d) (t^2) t δ N g a
      change hamiltonian 1 (multiplyField t g) (correctedConfig (t^2) t δ N g a) -
        hamiltonian 1 (multiplyField t g) (correctedConfig (t^2) t δ N g 0) = _ at H
      rw [H]
      have hb := Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
        (physicalBondRemainder_bounds v (fun x => acceptedLocalCorrection_C1 (by omega) ..)
          hδ.le hδ₁ hsmall hsmall' a e).1)
      rw [← Finset.sum_div,labelBond_square_sum] at hb
      change _+_+(∑ e, siteBondFlux v e*Seed.labelBond a e) ≤ _+_+∑ e, physicalBondRemainder v a e
      linarith only [hb]

end
end RFHeisenberg.Wall
