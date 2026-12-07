import RFHeisenberg.LocalFieldAnimals

/-! # High moments of the localized face charge in (NF.8)

The estimate of the sum does not require independence of neighboring faces.
It uses their uniform moment estimate before dividing by the wall energy.
-/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

private theorem local_face_nat_moment (d : ℕ) (hd : 5≤d) (q : ℕ) (hq : 0<q) :
    ∃ b : ℝ, 0<b ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (F : RelativeFace d N) (r : ℕ), (∫ g, |localFacePotential μ F F.1.1 r g|^q
        ∂squareFieldLaw (Site d N) 1) ≤ b^q := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  obtain ⟨a,ha,h⟩ := physicalCurrent_moments d hd hqr
  let b := max 1 a
  have hb : 1≤b := le_max_left _ _
  have hbq' : b≤b^q := by simpa only [pow_one] using pow_le_pow_right₀ hb (show 1≤q by omega)
  have hbq : a≤b^q := (le_max_right 1 a).trans hbq'
  refine ⟨2*b,by linarith,?_⟩
  intro N μ hm h₁ hN F r
  let ν := squareFieldLaw (Site d N) 1
  let G (g : Field d N) := currentFacePotential g μ F
  let X : Bool → Field d N → ℝ := fun i g => if i then |G g| else |G g-localFacePotential μ F F.1.1 r g|
  have hG : Continuous G := by
    simp only [G,physical_face_bilinear,cartesianBilinear]
    fun_prop
  have hX (i) : Continuous (X i) := by
    cases i
    · exact (hG.sub (local_face_continuous ..)).abs
    · exact hG.abs
  obtain ⟨HG,HR⟩ := (h hm h₁ hN).1 F
  have H := HR r
  simp only [rpow_natCast] at HG H
  have hex : exp (-(μ/64)*r*q)≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hx (i) : (∫ g, (X i g)^q ∂ν) ≤ b^q := by
    cases i
    · exact (H.trans (mul_le_of_le_one_right ha.le hex)).trans hbq
    · exact HG.trans hbq
  have hmom := moment_sum_le ν q hq X (fun _ => b) (fun _ => by linarith)
    (fun i g => by cases i <;> exact abs_nonneg _)
    (fun i => integrable_continuous_square (by norm_num) ((hX i).pow q)) hx
  have hle (g : Field d N) : |localFacePotential μ F F.1.1 r g| ≤ ∑ i, X i g := by
    rw [Fintype.sum_bool]
    change |localFacePotential μ F F.1.1 r g| ≤ |G g|+|G g-localFacePotential μ F F.1.1 r g|
    have he : localFacePotential μ F F.1.1 r g = G g-(G g-localFacePotential μ F F.1.1 r g) := by ring
    calc _ = |G g-(G g-localFacePotential μ F F.1.1 r g)| := congrArg abs he
         _ ≤ _ := abs_sub .. 
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) q)
    (integrable_continuous_square (by norm_num) ((continuous_finset_sum _ fun i _ => hX i).pow q))
    (Filter.Eventually.of_forall fun g => pow_le_pow_left₀ (abs_nonneg _) (hle g) q)).trans
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] using hmom

def cubicFaceCharge (μ η t : ℝ) (r : ℕ) (F : RelativeFace d N) (g : Field d N) :=
  (4*π/η^2)*t^6*|localFacePotential μ F F.1.1 r g|^3

theorem local_face_charge_moment (d : ℕ) (hd : 5≤d) {η : ℝ} (hη : 0<η) (p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : Finset (RelativeFace d N)) (r : ℕ) (t : ℝ),
      (∫ g, (∑ F ∈ s, cubicFaceCharge μ η t r F g)^p ∂squareFieldLaw (Site d N) 1) ≤
        (C*t^6*s.card)^p := by
  obtain ⟨b,hb,hB⟩ := local_face_nat_moment d hd (3*p) (by omega)
  let c := 4*π/η^2
  have hc : 0<c := by dsimp [c];positivity
  refine ⟨c*b^3,by positivity,?_⟩
  intro N μ hm h₁ hN s r t
  let ν := squareFieldLaw (Site d N) 1
  let X (i : s) := cubicFaceCharge μ η t r i.val
  have hX (i) : Continuous (X i) := continuous_const.mul ((local_face_continuous ..).abs.pow 3)
  have H (i : s) : (∫ g, (X i g)^p ∂ν) ≤ ((c*t^6)*b^3)^p := by
    change (∫ g, ((c*t^6)*|localFacePotential μ i.val i.val.1.1 r g|^3)^p ∂ν) ≤ _
    rw [mul_pow]
    simp_rw [mul_pow (c*t^6),← pow_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB hm h₁ hN i.val r) (pow_nonneg (mul_nonneg hc.le (by positivity)) _)
  have Hsum := moment_sum_le ν p hp X (fun _ => (c*t^6)*b^3) (fun _ => by positivity)
    (fun i g => mul_nonneg (mul_nonneg hc.le (by positivity)) (pow_nonneg (abs_nonneg _) _))
    (fun i => integrable_continuous_square (by norm_num) ((hX i).pow p)) H
  have hsum (g : Field d N) : (∑ i : s, X i g) = ∑ F ∈ s, cubicFaceCharge μ η t r F g :=
    Finset.sum_coe_sort s (fun F => cubicFaceCharge μ η t r F g)
  simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at Hsum
  exact Hsum.trans_eq (congrArg (fun a : ℝ => a^p) (by ring))

/-- Normalization by the clean wall energy for a group of at most K w^d faces.
The scale assumption holds for w = ceil(t⁻²) and 0 < t ≤ 1. -/
theorem normalized_face_charge_moment (d : ℕ) (hd : 5≤d) {η : ℝ} (hη : 0<η)
    (p : ℕ) (hp : 0<p) {K : ℝ} (hK : 0<K) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : Finset (RelativeFace d N)) (r : ℕ) (t w : ℝ), 0<w → t^2*w≤2 →
        (s.card:ℝ)≤K*w^d →
      (∫ g, ((∑ F ∈ s, cubicFaceCharge μ η t r F g)/w^(d-2))^p ∂squareFieldLaw (Site d N) 1) ≤
        (C*t^2)^p := by
  obtain ⟨A,hA,h⟩ := local_face_charge_moment d hd hη p hp
  refine ⟨4*A*K,by positivity,?_⟩
  intro N μ hm h₁ hN s r t w hw htw hcount
  have hscale : (t^2*w)^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (by positivity) htw 2
  have hwp : w^d = w^(d-2)*w^2 := by rw [← pow_add];congr 1;omega
  have hnorm : A*t^6*s.card/w^(d-2) ≤ (4*A*K)*t^2 := by
    apply (div_le_iff₀ (pow_pos hw _)).mpr
    calc
      _ ≤ (A*t^6)*(K*w^d) := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = ((A*K*t^2)*w^(d-2))*((t^2*w)^2) := by rw [hwp];ring
      _ ≤ ((A*K*t^2)*w^(d-2))*2^2 := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  simp only [div_pow,integral_div]
  apply (div_le_div_of_nonneg_right (h hm h₁ hN s r t) (by positivity)).trans
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity) hnorm p

theorem ceiling_wall_scale {t : ℝ} (ht : 0<t) (ht₁ : t≤1) :
    0 < (⌈(t^2)⁻¹⌉₊:ℝ) ∧ t^2*(⌈(t^2)⁻¹⌉₊:ℝ) ≤ 2 := by
  have ht₂ : 0<t^2 := sq_pos_of_pos ht
  have hceil := Nat.ceil_lt_add_one (by positivity : 0≤(t^2)⁻¹)
  have habs : t^2 ≤ 1 := by simpa using pow_le_one₀ ht.le ht₁ (n:=2)
  refine ⟨(inv_pos.mpr ht₂).trans_le (Nat.le_ceil _),?_⟩
  have H := mul_le_mul_of_nonneg_left hceil.le ht₂.le
  rw [mul_add,mul_inv_cancel₀ ht₂.ne',mul_one] at H
  linarith

def facesBasedIn (P : Finset (Site d N)) : Finset (RelativeFace d N) :=
  Finset.univ.filter fun F => F.val.1 ∈ P

theorem facesBasedIn_card_le (P : Finset (Site d N)) :
    (facesBasedIn P).card ≤ P.card*(2*d)^2 := by
  classical
  let f (F : facesBasedIn P) : P × (Fin d × Bool) × (Fin d × Bool) :=
    (⟨F.val.val.1,(Finset.mem_filter.mp F.property).2⟩,F.val.val.2)
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : P × (Fin d × Bool) × (Fin d × Bool) => (z.1.val,z.2)) h
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,sq,Nat.mul_comm d 2]
    using hc

theorem normalized_facesBasedIn_moment (d : ℕ) (hd : 5≤d) {η : ℝ} (hη : 0<η)
    (p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0<t → t≤1 →
      ∀ (P : Finset (Site d N)) (r : ℕ),
      let w := (⌈(t^2)⁻¹⌉₊:ℝ)
      (P.card:ℝ)≤(2*w)^d →
      (∫ g, ((∑ F ∈ facesBasedIn P, cubicFaceCharge μ η t r F g)/w^(d-2))^p
        ∂squareFieldLaw (Site d N) 1) ≤ (C*t^2)^p := by
  have hdp : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  obtain ⟨C,hC,H⟩ := normalized_face_charge_moment d hd hη p hp
    (show 0<2^d*(2*(d:ℝ))^2 by positivity)
  refine ⟨C,hC,?_⟩
  intro N μ t hm h₁ hN ht ht₁ P r w hP
  obtain ⟨hw,hwt⟩ := ceiling_wall_scale ht ht₁
  apply H hm h₁ hN _ _ _ _ hw hwt
  have hF : ((facesBasedIn P).card:ℝ) ≤ (P.card:ℝ)*(2*(d:ℝ))^2 := by exact_mod_cast facesBasedIn_card_le P
  apply hF.trans
  change (P.card:ℝ)≤(2*w)^d at hP
  exact (mul_le_mul_of_nonneg_right hP (sq_nonneg _)).trans_eq (by rw [mul_pow];ring)

end
end RFHeisenberg
