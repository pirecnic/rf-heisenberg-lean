import RFHeisenberg.LocalizedAngularMap
import RFHeisenberg.FieldSymmetry

/-! # Covariance of the local angular correction under square-law quarter turns

The equality on one read ball holds for arbitrary changes on its complement.
It therefore also holds for a prescribed rotation on the component containing
that ball, although distinct components may have different rotations. -/
namespace RFHeisenberg
open Real MeasureTheory Function
noncomputable section
variable {d N : ℕ}

def quarterSpinField (g : Field d N) (x : Site d N) : Fin 2 → ℝ := ![-g x 1,g x 0]

theorem measurePreserving_quarterSpinField {t : ℝ} (ht : 0<t) :
    MeasurePreserving (quarterSpinField (d:=d) (N:=N)) (squareFieldLaw (Site d N) t)
      (squareFieldLaw (Site d N) t) := by
  let e := Equiv.swap (0:Fin 2) 1
  let neg (i : Fin 2) := decide (i=0)
  have he : quarterSpinField (d:=d) (N:=N) =
      fun g x => signedAxisMap e neg (g x) := by
    funext g x i
    have h₀ := MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _ => ℝ) (g x) 0
    have h₁ := MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _ => ℝ) (g x) 1
    simp only [e,Equiv.swap_apply_left,Equiv.swap_apply_right] at h₀ h₁
    fin_cases i <;> simp [quarterSpinField,signedAxisMap,neg,e,h₀,h₁]
  rw [he]
  exact measurePreserving_fieldMap ht _ _

theorem rawAngleCorrection_quarter (hd : 0<d) (μ t : ℝ) (x : Site d N) (g : Field d N) (s : ℝ) :
    rawAngleCorrection μ t x (quarterSpinField g) (s+π/2) = rawAngleCorrection μ t x g s := by
  have hf : longitudinal (quarterSpinField g) (s+π/2)=longitudinal g s := by
    funext y;simp [quarterSpinField,longitudinal,cos_add_pi_div_two,sin_add_pi_div_two];ring
  have ha : transverse (quarterSpinField g) (s+π/2)=transverse g s := by
    funext y;simp [quarterSpinField,transverse,cos_add_pi_div_two,sin_add_pi_div_two];ring
  have hj : pinnedAngularJet (quarterSpinField g) μ (s+π/2)=pinnedAngularJet g μ s := by
    simp only [pinnedAngularJet,hf,ha]
  have hr : rawFourthTorque (quarterSpinField g) μ (s+π/2)=rawFourthTorque g μ s := by
    funext y;simp only [rawFourthTorque,torqueJet_fourth,hj,hf,ha]
  have hm : meanFourthTorque (d:=d) (N:=N) μ (s+π/2)=meanFourthTorque μ s := by
    funext y
    rw [meanFourthTorque,meanFourthTorque]
    simp only [rawFourthTorque,mean_fourth_torque hd,show 4*(s+π/2)=4*s+2*π by ring,sin_add_two_pi]
  simp only [rawAngleCorrection,quarticAngleAt,quarticAngleValue,centeredAngularFourth,hj,hr,hm]

theorem localAngleCorrection_quarter (hd : 0<d) (μ t : ℝ) (r : ℕ) (x : Site d N)
    (g : Field d N) (s : ℝ) :
    localAngleCorrection μ t r x (quarterSpinField g) (s+π/2) = localAngleCorrection μ t r x g s := by
  let F (h : Field d N) := rawAngleCorrection μ t x (readBallField x r (quarterSpinField g) h) (s+π/2)
  have hc : Continuous (readBallField x r (quarterSpinField g)) := by
    apply continuous_pi
    intro y;by_cases hy : responseRadius x y≤r <;> simp [readBallField,hy,continuous_const,continuous_apply]
  have hF : Measurable F := ((rawAngleCorrection_field_continuous hd μ t (s+π/2) x).comp hc).measurable
  have hp := measurePreserving_quarterSpinField (d:=d) (N:=N) (by norm_num : 0<(1:ℝ))
  have he (h : Field d N) : readBallField x r (quarterSpinField g) (quarterSpinField h) =
      quarterSpinField (readBallField x r g h) := by
    funext y;by_cases hy : responseRadius x y≤r <;> simp only [quarterSpinField,readBallField,hy,if_true,if_false]
  change (∫ h, F h ∂squareFieldLaw (Site d N) 1)=_
  calc
    _ = ∫ h, F (quarterSpinField h) ∂squareFieldLaw (Site d N) 1 := by
      conv_lhs => rw [← hp.map_eq]
      exact integral_map hp.aemeasurable hF.aestronglyMeasurable
    _ = _ := by simp only [F,he,rawAngleCorrection_quarter hd,localAngleCorrection]

private theorem cutoff_translate {v f : ℝ → ℝ} {c δ : ℝ} (h : ∀ s, v (s+c)=f s) :
    angularCutoffPasses v δ ↔ angularCutoffPasses f δ := by
  have hd (s) : deriv v (s+c)=deriv f s := by
    rw [← deriv_comp_add_const,funext h]
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    exact ⟨a,b,fun s => (h s) ▸ ha (s+c),fun s => (hd s) ▸ hb (s+c),hab⟩
  · rintro ⟨a,b,ha,hb,hab⟩
    refine ⟨a,b,fun s => ?_,fun s => ?_,hab⟩
    · simpa only [← h (s-c),sub_add_cancel] using ha (s-c)
    · simpa only [← hd (s-c),sub_add_cancel] using hb (s-c)

theorem acceptedLocalCorrection_quarter (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x : Site d N)
    (g : Field d N) (s : ℝ) :
    acceptedLocalCorrection μ t δ r x (quarterSpinField g) (s+π/2)=
      acceptedLocalCorrection μ t δ r x g s := by
  classical
  have h := localAngleCorrection_quarter hd μ t r x g
  have hc := cutoff_translate (δ:=δ) h
  simp only [acceptedLocalCorrection,hc]
  split_ifs <;> simp [h]

theorem acceptedLocalCorrection_iterate_reads (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x : Site d N)
    (g h : Field d N) (k : ℕ) (he : ∀ y, responseRadius x y≤r → h y=(quarterSpinField^[k]) g y)
    (s : ℝ) : acceptedLocalCorrection μ t δ r x h (s+k*(π/2)) =
      acceptedLocalCorrection μ t δ r x g s := by
  rw [acceptedLocalCorrection_reads μ t δ r x h _ he]
  clear he h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,show s+((k:ℝ)+1)*(π/2)=(s+k*(π/2))+π/2 by ring,
      acceptedLocalCorrection_quarter hd,ih]

theorem physical_site_quarter_covariance (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x : Site d N)
    (g h : Field d N) (k : ℕ) (he : ∀ y, responseRadius x y≤r → h y=(quarterSpinField^[k]) g y)
    (q : Real.Angle) :
    angularChange (acceptedLocalCorrection μ t δ r x h) (q+((k*(π/2):ℝ):Real.Angle)) =
      angularChange (acceptedLocalCorrection μ t δ r x g) q+((k*(π/2):ℝ):Real.Angle) := by
  have hP (b : Field d N) : Periodic (acceptedLocalCorrection μ t δ r x b) (2*π) := by
    classical
    unfold acceptedLocalCorrection
    split_ifs
    · exact localAngleCorrection_periodic μ t r x b
    · exact fun _ => rfl
  induction q using Real.Angle.induction_on with | _ s =>
    rw [← Real.Angle.coe_add,angularChange_coe _ (hP h),angularChange_coe _ (hP g),
      acceptedLocalCorrection_iterate_reads hd μ t δ r x g h k he,← Real.Angle.coe_add]
    congr 1
    ring

def correctedConfig (μ t δ : ℝ) (r : ℕ) (g : Field d N) (a : Config d N) : Config d N :=
  fun x => angularChange (acceptedLocalCorrection μ t δ r x g) (a x)

private theorem site_pair_iterate (g : Field d N) (k : ℕ) (x : Site d N) (u : Real.Angle) :
    (quarterSpinField^[k]) g x 0*(u+((k*(π/2):ℝ):Real.Angle)).cos +
      (quarterSpinField^[k]) g x 1*(u+((k*(π/2):ℝ):Real.Angle)).sin =
    g x 0*u.cos+g x 1*u.sin := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,
      show ((k:ℝ)+1)*(π/2)=k*(π/2)+π/2 by ring,Real.Angle.coe_add,← add_assoc]
    simp only [quarterSpinField,Matrix.cons_val_zero,Matrix.cons_val_one,
      Real.Angle.cos_add_pi_div_two,Real.Angle.sin_add_pi_div_two,neg_mul_neg]
    linarith only [ih]

private theorem chord_add_common (u v q : Real.Angle) :
    chordSquared (u+q) (v+q) = chordSquared u v := by
  induction u using Real.Angle.induction_on with | _ a =>
    induction v using Real.Angle.induction_on with | _ b =>
      induction q using Real.Angle.induction_on with | _ s =>
        simp only [chordSquared,← Real.Angle.coe_add,Real.Angle.cos_coe,Real.Angle.sin_coe,
          Real.cos_add,Real.sin_add]
        linear_combination ((cos a-cos b)^2+(sin a-sin b)^2)*Real.sin_sq_add_cos_sq s

/-- Exact microscopic field and exchange energy comparison on a common-rotation stencil.
The read condition is required for the two endpoints only. -/
theorem corrected_pair_energy_unchanged (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x y : Site d N)
    (g h : Field d N) (a b : Config d N) (k : ℕ)
    (hx : ∀ z, responseRadius x z≤r → h z=(quarterSpinField^[k]) g z)
    (hy : ∀ z, responseRadius y z≤r → h z=(quarterSpinField^[k]) g z)
    (ha : b x=a x+((k*(π/2):ℝ):Real.Angle)) (hb : b y=a y+((k*(π/2):ℝ):Real.Angle)) :
    let U := correctedConfig μ t δ r g a
    let V := correctedConfig μ t δ r h b
    h x 0*(V x).cos + h x 1*(V x).sin = g x 0*(U x).cos + g x 1*(U x).sin ∧
      chordSquared (V x) (V y)=chordSquared (U x) (U y) := by
  intro U V
  have hVx : V x=U x+((k*(π/2):ℝ):Real.Angle) := by
    simp only [V,U,correctedConfig,ha,physical_site_quarter_covariance hd μ t δ r x g h k hx]
  have hVy : V y=U y+((k*(π/2):ℝ):Real.Angle) := by
    simp only [V,U,correctedConfig,hb,physical_site_quarter_covariance hd μ t δ r y g h k hy]
  have hc : responseRadius x x=0 := by
    simp [responseRadius,gridRadius]
    exact Nat.le_zero.mp (Finset.sup_le (fun _ _ => le_rfl))
  rw [hVx,hVy,hx x (hc ▸ Nat.zero_le r)]
  exact ⟨site_pair_iterate g k x (U x),chord_add_common ..⟩

end
end RFHeisenberg
