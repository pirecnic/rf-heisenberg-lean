import RFHeisenberg.UniformResponseMoments
import RFHeisenberg.LowAngularInsertions

/-! # Moments of the actual local factors in the first two insertions -/
namespace RFHeisenberg
open MeasureTheory Real Matrix
noncomputable section
variable {d : ℕ}

private theorem first_value_cont {N : ℕ} (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => (pinnedAngularJet g μ s).first x) := by
  simp only [firstAngular_response,Matrix.mulVec,dotProduct]
  fun_prop

private theorem first_slope_cont {N : ℕ} (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => firstAngleSlope g μ s x) := by
  let F (g : Field d N) := (angularOperator d N μ)⁻¹ *ᵥ (fun z => g z 0)
  let A (g : Field d N) := (angularOperator d N μ)⁻¹ *ᵥ (fun z => g z 1)
  have he (g) : firstAngleSlope g μ s x = -(F g x)*cos s+(A g x)*(-sin s) := by
    unfold firstAngleSlope
    simp_rw [firstAngular_response]
    exact (((Real.hasDerivAt_sin s).const_mul (-(F g x))).add
      ((Real.hasDerivAt_cos s).const_mul (A g x))).deriv
  simp only [he,F,A,Matrix.mulVec,dotProduct]
  fun_prop

private theorem second_value_cont {N : ℕ} (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => (pinnedAngularJet g μ s).second x) := by
  obtain ⟨P,_,he⟩ := exists_homogeneous_angular_second μ s x
  simp only [← he, evalField,MvPolynomial.eval_eq']
  fun_prop

private theorem second_slope_cont {N : ℕ} (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => secondAngleSlope g μ s x) := by
  let f (g : Field d N) (a : ℝ) := (pinnedAngularJet g μ a).second x
  let A g := (f g 0 + f g (π/2))/2
  let B g := (f g 0 - f g (π/2))/2
  let C g := (2*f g (π/4)-f g 0-f g (π/2))/2
  have he (g) : secondAngleSlope g μ s x =
      2*(B g*cos (2*s+π/2)+C g*sin (2*s+π/2)) := by
    have hf : f g = fun r => A g+B g*cos (2*r)+C g*sin (2*r) := funext (physical_second_harmonic g μ x)
    change deriv (f g) s=_
    rw [← iteratedDeriv_one,hf,harmonic_deriv]
    norm_num
  simp only [he,B,C,f]
  have h (r : ℝ) := second_value_cont μ r x
  fun_prop (disch := exact h _)

private theorem first_response_family (hd : 5≤d) (j : ℕ)
    (H : ∀ {N : ℕ} (μ s : ℝ) (x : Site d N),
      Continuous (fun g : Field d N => iteratedDeriv j (fun r => (pinnedAngularJet g μ r).first x) s)) :
    HasUniformEvenMoments (d:=d) (ι:=Site d)
      (fun μ s x g => iteratedDeriv j (fun r => (pinnedAngularJet g μ r).first x) s) := by
  refine ⟨H,fun v => ⟨(2*v+2).factorial*(4*exp 10.4),by positivity,?_⟩⟩
  intro N μ s x
  let n := 2*v+2
  have hA : Continuous (firstAngularAmplitude μ x) := by
    unfold firstAngularAmplitude physicalResponseCoordinate
    fun_prop
  have hI := integrable_continuous_square (t:=1) (by norm_num) (hA.pow n)
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hI
    (Filter.Eventually.of_forall fun g => pow_le_pow_left₀ (abs_nonneg _)
      (physical_first_deriv_pointwise μ s x g j) n)).trans (physical_first_amplitude_moment hd μ x n)

theorem local_first_value_moments (hd : 5≤d) :
    HasUniformEvenMoments (d:=d) (ι:=Site d) (fun μ s x g => (pinnedAngularJet g μ s).first x) := by
  simpa only [iteratedDeriv_zero] using first_response_family hd 0
    (fun μ s x => by simpa only [iteratedDeriv_zero] using first_value_cont μ s x)

theorem local_first_slope_moments (hd : 5≤d) :
    HasUniformEvenMoments (d:=d) (ι:=Site d) (fun μ s x g => firstAngleSlope g μ s x) := by
  simpa only [iteratedDeriv_one,firstAngleSlope] using first_response_family hd 1
    (fun μ s x => by simpa only [iteratedDeriv_one,firstAngleSlope] using first_slope_cont μ s x)

theorem local_second_slope_moments (hd : 5≤d) :
    HasUniformEvenMoments (d:=d) (ι:=Site d) (fun μ s x g => secondAngleSlope g μ s x) := by
  refine ⟨second_slope_cont,?_⟩
  intro v
  let b := (4*(2:ℝ)^1)^(2*v+2) *
    (3*(6:ℝ)^(2*v+2)*((coordinateDamping v)⁻¹^4*(32*5.2^2))^(v+1))
  have hρ := (coordinateDamping_pos v).le
  refine ⟨b,by dsimp [b];positivity,?_⟩
  intro N μ s x
  have h := physical_second_deriv_sup_even_moment hd μ x 1 v
  dsimp only at h
  apply le_trans _ h.2
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) h.1
  apply Filter.Eventually.of_forall
  intro g
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [iteratedDeriv_one,secondAngleSlope] using
    le_ciSup ⟨_,Set.forall_mem_range.mpr (second_derivative_bound g μ x 1)⟩ s

theorem local_second_value_moments (hd : 5≤d) :
    HasUniformEvenMoments (d:=d) (ι:=Site d) (fun μ s x g => (pinnedAngularJet g μ s).second x) := by
  refine ⟨second_value_cont,fun v => ⟨((coordinateDamping v)⁻¹^4*(32*5.2^2))^(v+1),by positivity,?_⟩⟩
  intro N μ s x
  have h (a : ℝ) : |a|^(2*v+2)=a^(2*v+2) := by
    rw [show 2*v+2=2*(v+1) by omega,pow_mul,pow_mul,sq_abs]
  simp only [h]
  exact physical_second_even_moment hd μ s x v

private theorem edge_base_factor {F : LocalObservable d (Site d)} (hF : HasUniformEvenMoments F) :
    HasUniformEvenMoments (d:=d) (ι:=PinnedEdgeSlot d) (fun μ s e => F μ s e.1) :=
  hF.reindex (κ:=PinnedEdgeSlot d) (fun e => e.1)

private theorem edge_exterior_factor {F : LocalObservable d (Site d)} (hF : HasUniformEvenMoments F) :
    HasUniformEvenMoments (d:=d) (ι:=PinnedEdgeSlot d)
      (fun μ s e g => exteriorSlope (fun x => F μ s x g) e) := by
  let out {N} (e : PinnedEdgeSlot d N) := if e.2.2 then nextSite e.1 e.2.1 else none
  apply (hF.optional out).congr
  intro N μ s e g;cases he : e.2.2 <;> simp [exteriorSlope,out,he]

private theorem edge_gradient_factor {F : LocalObservable d (Site d)} (hF : HasUniformEvenMoments F) :
    HasUniformEvenMoments (d:=d) (ι:=PinnedEdgeSlot d)
      (fun μ s e g => pinnedGradient (fun x => F μ s x g) e) := by
  let head {N} (e : PinnedEdgeSlot d N) : Option (Site d N) :=
    if e.2.2 = true ∨ (e.1 e.2.1).val=0 then some e.1 else none
  apply ((hF.optional head).sub (edge_exterior_factor hF)).congr
  intro N μ s e g
  cases he : e.2.2 <;> by_cases h₀ : (e.1 e.2.1).val=0 <;> simp [head,he,h₀,exteriorSlope,pinnedGradient]

theorem physical_first_insertion_moments (hd : 5≤d) :
    HasUniformEvenMoments (d:=d) (ι:=AngularMassSlot d)
      (fun μ s i g => physicalInsertionCoefficient g μ s 1 i) := by
  have h := local_first_slope_moments hd
  apply (((edge_base_factor h).add (edge_exterior_factor h)).sumIndex h).congr
  intro N μ s i g
  cases i with
  | inl e => exact (physical_edge_insertions_low g μ s e).1.symm
  | inr x => exact (physical_mass_insertions_low g μ s x).1.symm

theorem physical_second_insertion_moments (hd : 5≤d) :
    HasUniformEvenMoments (d:=d) (ι:=AngularMassSlot d)
      (fun μ s i g => physicalInsertionCoefficient g μ s 2 i) := by
  have hu := local_first_slope_moments hd
  have hv := local_second_slope_moments hd
  have hw := local_first_value_moments hd
  have edge := (((edge_base_factor hv).add (edge_exterior_factor hv)).add
    ((edge_base_factor hu).mul (edge_exterior_factor hu))).sub (edge_gradient_factor hw).halfSquare
  apply (edge.sumIndex (hv.sub hw.halfSquare)).congr
  intro N μ s i g
  cases i with
  | inl e => exact (physical_edge_insertions_low g μ s e).2.symm
  | inr x => exact (physical_mass_insertions_low g μ s x).2.symm

abbrev ResponseEndIndex (d N : ℕ) := Site d N × Site d N × Fin 2

theorem physical_end_moments (hd : 5≤d) {j : ℕ} (hj : j≤2) :
    HasUniformEvenMoments (d:=d) (ι:=ResponseEndIndex d) (fun μ s i g =>
      jetCoefficient j (jetResponseEnds g μ s i.1 i.2.1 i.2.2)) := by
  let z {N} (i : ResponseEndIndex d N) := i.1
  let x {N} (i : ResponseEndIndex d N) := i.2.1
  let aa {N} (s : ℝ) (i : ResponseEndIndex d N) := if i.2.2=0 then -sin s else cos s
  let ff {N} (s : ℝ) (i : ResponseEndIndex d N) := if i.2.2=0 then cos s else sin s
  have A := local_constant_moments (d:=d) (ι:=ResponseEndIndex d) (fun _ s i => aa s i) 1
    (fun _ s i => by dsimp [aa];split <;> simp [abs_cos_le_one,abs_sin_le_one])
  have F := local_constant_moments (d:=d) (ι:=ResponseEndIndex d) (fun _ s i => ff s i) 1
    (fun _ s i => by dsimp [ff];split <;> simp [abs_cos_le_one,abs_sin_le_one])
  have Ux := (local_first_slope_moments hd).reindex x
  have Uz := (local_first_slope_moments hd).reindex z
  have Vx := (local_second_slope_moments hd).reindex x
  have Vz := (local_second_slope_moments hd).reindex z
  have h := (local_first_value_moments hd).reindex z
  have b := (local_second_value_moments hd).reindex z
  interval_cases j
  · exact A.congr (fun _ _ i _ => (physical_response_ends_low ..).1.symm)
  · exact ((A.mul (Ux.add Uz)).sub (F.mul h)).congr (fun _ _ i _ => (physical_response_ends_low ..).2.1.symm)
  · have h1 := A.mul (((Vx.add Vz).add (Ux.mul Uz)).sub h.halfSquare)
    have h2 := F.mul ((h.mul (Ux.add Uz)).add b)
    exact (h1.sub h2).congr (fun _ _ i _ => (physical_response_ends_low ..).2.2.symm)

end
end RFHeisenberg
