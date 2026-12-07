import RFHeisenberg.LocalizedBondResidual

/-! # Normalized block payment for the localized second-order bond coefficient

The block and the set of pinned edge slots are deterministic. No independence
between the slots of a block is needed for the bound. -/
namespace RFHeisenberg
open MeasureTheory Real Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

theorem localizedBondResidual_continuous {μ : ℝ} (hm : 0<μ) (r : ℕ)
    (e : PinnedEdgeSlot d N) : Continuous (localizedBondResidual μ r e) := by
  have he (g : Field d N) : localizedBondResidual μ r e g =
      edgeResidual μ g e + ∑ F : RelativeFace d N, relativeCurlMatrix d N F e *
        (currentFacePotential g μ F-localFacePotential μ F F.1.1 r g) := by
    rw [← edgeResidual_physical hm]
    simp only [localizedBondResidual,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_sub,
      Finset.sum_sub_distrib]
    ring
  simp_rw [show localizedBondResidual μ r e = _ from funext he,edgeResidual_bilinear,
    face_localization_bilinear,cartesianBilinear]
  fun_prop

def squareBondCharge (μ t : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  t^4 * |localizedBondResidual μ r e g|^2

theorem square_bond_charge_moment (d : ℕ) (hd : 5≤d) (p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : Finset (PinnedEdgeSlot d N)) (r : ℕ) (t : ℝ),
      (∫ g, (∑ e ∈ s, squareBondCharge μ t r e g)^p ∂squareFieldLaw (Site d N) 1) ≤
        (C*t^4*(μ+exp (-(μ/64)*r))^2*s.card)^p := by
  obtain ⟨a,ha,hA⟩ := localized_bond_residual_moment d hd (2*p) (by omega)
  refine ⟨a^2,by positivity,?_⟩
  intro N μ hm h₁ hN s r t
  let ν := squareFieldLaw (Site d N) 1
  let δ := μ+exp (-(μ/64)*r)
  let X (i : s) := squareBondCharge μ t r i.val
  have hX (i : s) : Continuous (X i) :=
    continuous_const.mul ((localizedBondResidual_continuous hm r i.val).abs.pow 2)
  have H (i : s) : (∫ g, (X i g)^p ∂ν) ≤ (t^4*(a*δ)^2)^p := by
    change (∫ g, (t^4*|localizedBondResidual μ r i.val g|^2)^p ∂ν) ≤ _
    simp only [mul_pow (t^4),← pow_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hA hm h₁ hN r i.val)
      (show 0≤t^(4*p) by rw [pow_mul];exact pow_nonneg (by positivity : 0≤t^4) _)
  have hs := moment_sum_le ν p hp X (fun _ => t^4*(a*δ)^2) (fun _ => by positivity)
    (fun i g => mul_nonneg (by positivity) (sq_nonneg _))
    (fun i => integrable_continuous_square (by norm_num) ((hX i).pow p)) H
  have hsum (g : Field d N) : (∑ i : s, X i g) = ∑ e ∈ s, squareBondCharge μ t r e g :=
    Finset.sum_coe_sort s (fun e => squareBondCharge μ t r e g)
  simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hs
  apply hs.trans_eq
  congr 1
  dsimp [δ]
  ring

theorem normalized_bond_charge_moment (d : ℕ) (hd : 5≤d) (p : ℕ) (hp : 0<p)
    {K : ℝ} (hK : 0<K) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : Finset (PinnedEdgeSlot d N)) (r : ℕ) (t w : ℝ), 0<w → t^2*w≤2 →
      (s.card:ℝ)≤K*w^d →
      (∫ g, ((∑ e ∈ s, squareBondCharge μ t r e g)/w^(d-2))^p ∂squareFieldLaw (Site d N) 1) ≤
        (C*(μ+exp (-(μ/64)*r))^2)^p := by
  obtain ⟨a,ha,hA⟩ := square_bond_charge_moment d hd p hp
  refine ⟨4*a*K,by positivity,?_⟩
  intro N μ hm h₁ hN s r t w hw htw hcount
  let δ := μ+exp (-(μ/64)*r)
  have hscale : (t^2*w)^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (by positivity) htw 2
  have hwp : w^d = w^(d-2)*w^2 := by rw [← pow_add];congr 1;omega
  have hnorm : a*t^4*δ^2*s.card/w^(d-2) ≤ (4*a*K)*δ^2 := by
    apply (div_le_iff₀ (pow_pos hw _)).mpr
    calc
      _ ≤ (a*t^4*δ^2)*(K*w^d) := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = ((a*K*δ^2)*w^(d-2))*((t^2*w)^2) := by rw [hwp];ring
      _ ≤ ((a*K*δ^2)*w^(d-2))*2^2 := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  simp only [div_pow,integral_div]
  apply (div_le_div_of_nonneg_right (hA hm h₁ hN s r t) (by positivity)).trans
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity) hnorm p

def edgeSlotsBasedIn (P : Finset (Site d N)) : Finset (PinnedEdgeSlot d N) :=
  P ×ˢ Finset.univ

theorem edgeSlotsBasedIn_card (P : Finset (Site d N)) :
    (edgeSlotsBasedIn P).card = P.card*(d*2) := by
  simp [edgeSlotsBasedIn]

theorem normalized_edgeSlotsBasedIn_moment (d : ℕ) (hd : 5≤d) (p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0<t → t≤1 →
      ∀ (P : Finset (Site d N)) (r : ℕ),
      let w := (⌈(t^2)⁻¹⌉₊:ℝ)
      (P.card:ℝ)≤(2*w)^d →
      (∫ g, ((∑ e ∈ edgeSlotsBasedIn P, squareBondCharge μ t r e g)/w^(d-2))^p
        ∂squareFieldLaw (Site d N) 1) ≤ (C*(μ+exp (-(μ/64)*r))^2)^p := by
  have hdp : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  obtain ⟨C,hC,H⟩ := normalized_bond_charge_moment d hd p hp
    (show 0<2^d*((d:ℝ)*2) by positivity)
  refine ⟨C,hC,?_⟩
  intro N μ t hm h₁ hN ht ht₁ P r w hP
  obtain ⟨hw,hwt⟩ := ceiling_wall_scale ht ht₁
  apply H hm h₁ hN _ _ _ _ hw hwt
  rw [edgeSlotsBasedIn_card]
  push_cast
  change (P.card:ℝ)≤(2*w)^d at hP
  exact (mul_le_mul_of_nonneg_right hP (show 0≤(d:ℝ)*2 by positivity)).trans_eq (by rw [mul_pow];ring)

end
end RFHeisenberg
