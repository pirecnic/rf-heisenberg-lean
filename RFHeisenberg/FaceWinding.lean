import RFHeisenberg.ModelLemmas

/-! # Charging the face winding in (NF.8) and (T.5)

Each principal difference is taken in a fixed positive edge direction,
and is negated on the opposite traversal, including at a tie at pi.
The estimates also apply when some face vertices are pinned to zero.
-/

namespace RFHeisenberg
noncomputable section

def principalBond (p q : Real.Angle) : ℝ := (p-q).toReal

def squareBonds (a b c d : Real.Angle) : Fin 4 → ℝ :=
  ![principalBond a b, principalBond b c, -principalBond d c, -principalBond a d]

theorem squareBonds_closed (a b c d : Real.Angle) :
    (((∑ i, squareBonds a b c d i) : ℝ) : Real.Angle) = 0 := by
  simp [squareBonds,principalBond,Fin.sum_univ_four]

theorem face_winding_charge (β : Fin 4 → ℝ)
    (hc : (((∑ i, β i) : ℝ) : Real.Angle) = 0) :
    |∑ i, β i| ≤ (2 / Real.pi)*(∑ i, (β i)^2) := by
  let w := ∑ i, β i
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp hc
  change k • (2*Real.pi) = w at hk
  have habs : |w| = |(k:ℝ)| *(2*Real.pi) := by
    rw [← hk,zsmul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  change |w| ≤ _
  by_cases h : k = 0
  · subst k
    rw [habs]
    simp only [Int.cast_zero,abs_zero,zero_mul]
    positivity
  · have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |k| by
        have := abs_pos.mpr h
        omega)
    have hmin : 2*Real.pi ≤ |w| := by
      rw [habs]
      exact le_mul_of_one_le_left (by positivity) h1
    have cs : w^2 ≤ 4*(∑ i, (β i)^2) := by
      simp only [w,Fin.sum_univ_four]
      nlinarith only [sq_nonneg (β 0-β 1),sq_nonneg (β 0-β 2),sq_nonneg (β 0-β 3),
        sq_nonneg (β 1-β 2),sq_nonneg (β 1-β 3),sq_nonneg (β 2-β 3)]
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hmin (abs_nonneg w),sq_abs w,cs]

theorem face_winding_payment (β : Fin 4 → ℝ)
    (hc : (((∑ i, β i) : ℝ) : Real.Angle) = 0) (hβ : ∀ i, |β i| ≤ Real.pi)
    (t k : ℝ) {η : ℝ} (hη : 0 < η) :
    |t^2*k*(∑ i, β i)| ≤
      (2/Real.pi)*η*(∑ i, (β i)^2) + (4*Real.pi/η^2)*t^6*|k|^3 := by
  let q := t^2*|k|
  have hq : 0 ≤ q := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hE : 0 ≤ ∑ i, (β i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcost : 0 ≤ (4*Real.pi/η^2)*t^6*|k|^3 := by positivity
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  change q*|∑ i, β i| ≤ _
  by_cases hs : q ≤ η
  · have h := mul_le_mul hs (face_winding_charge β hc) (abs_nonneg _) hη.le
    linarith only [h,hcost]
  · have hb : |∑ i, β i| ≤ 4*Real.pi := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hβ i)
    have hbig : q*η^2 ≤ q^3 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le (le_of_not_ge hs) 2) hq
      linarith only [hh]
    have hid : t^6*|k|^3=q^3 := by dsimp [q]; ring
    have hpay : q*(4*Real.pi) ≤ (4*Real.pi/η^2)*t^6*|k|^3 := by
      rw [mul_assoc (4*Real.pi/η^2), hid,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hη)]
      calc _ = (4*Real.pi)*(q*η^2) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hbig (by positivity)
    have hh := mul_le_mul_of_nonneg_left hb hq
    have hz : 0 ≤ (2/Real.pi)*η*(∑ i, (β i)^2) := by positivity
    linarith only [hh,hpay,hz]

end
end RFHeisenberg
