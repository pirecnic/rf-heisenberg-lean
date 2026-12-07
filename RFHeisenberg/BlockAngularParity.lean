import RFHeisenberg.BlockQuadraticCoefficient
import RFHeisenberg.EndpointRotation
import RFHeisenberg.LocalizedAngularMap

/-! Half-turn symmetry of the individual Taylor coefficients. This symmetry
holds before (and after) integrating out the exterior of a read ball. The
linear and cubic coefficients of the angularly averaged local energy vanish. -/
namespace RFHeisenberg
noncomputable section
open Real Function MeasureTheory Matrix
variable {d N : ℕ}

def blockReadJet (j : ℕ) (μ : ℝ) (r : ℕ) (g : Field d N) (s : ℝ) (x : Site d N) :=
  ∫ h, physicalResponseOfOrder (readBallField x r g h) μ s j x ∂squareFieldLaw (Site d N) 1

private theorem signed_gradient (f : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    pinnedGradient (-f) e= -pinnedGradient f e := by
  simp [←pinnedIncidence_mulVec,Matrix.mulVec_neg]

private theorem raw_response_half (g : Field d N) (μ s : ℝ) (x : Site d N) :
    physicalResponseOfOrder g μ (s+π) 1 x= -physicalResponseOfOrder g μ s 1 x ∧
    physicalResponseOfOrder g μ (s+π) 2 x=physicalResponseOfOrder g μ s 2 x ∧
    physicalResponseOfOrder g μ (s+π) 3 x= -physicalResponseOfOrder g μ s 3 x := by
  let f := longitudinal g s
  let a := transverse g s
  let G := (angularOperator d N μ)⁻¹
  have hf : longitudinal g (s+π) = -f := by funext y;simp [f,longitudinal,cos_add_pi,sin_add_pi];ring
  have ha : transverse g (s+π) = -a := by funext y;simp [a,transverse,cos_add_pi,sin_add_pi];ring
  let u := G *ᵥ a
  let v := G *ᵥ secondAngularSource f u
  have hsrc : secondAngularSource (-f) (-u)=secondAngularSource f u := by funext y;simp [secondAngularSource]
  have hdiv : cubicDivergence (-u)= -cubicDivergence u := by
    simp only [cubicDivergence,signed_gradient,neg_pow,Odd.neg_pow (by decide : Odd 3)]
    exact Matrix.mulVec_neg _ _
  have hthird : thirdAngularSource μ (-f) (-a) (-u) v= -thirdAngularSource μ f a u v := by
    funext y;simp only [thirdAngularSource,Pi.neg_apply,hdiv];ring
  have h1 : (pinnedAngularJet g μ (s+π)).first= -u := by
    change G *ᵥ transverse g (s+π)=_
    rw [ha,Matrix.mulVec_neg]
  have h2 : (pinnedAngularJet g μ (s+π)).second=v := by
    change G *ᵥ secondAngularSource (longitudinal g (s+π)) (pinnedAngularJet g μ (s+π)).first=_
    rw [hf,h1,hsrc]
  have h3 : (pinnedAngularJet g μ (s+π)).third= -(pinnedAngularJet g μ s).third := by
    change G *ᵥ thirdAngularSource μ (longitudinal g (s+π)) (transverse g (s+π))
      (pinnedAngularJet g μ (s+π)).first (pinnedAngularJet g μ (s+π)).second=_
    rw [hf,ha,h1,h2,hthird,Matrix.mulVec_neg]
    rfl
  exact ⟨congrFun h1 x,congrFun h2 x,congrFun h3 x⟩

theorem blockReadJet_half (g : Field d N) (μ : ℝ) (r : ℕ) (s : ℝ) :
    blockReadJet 1 μ r g (s+π)= -blockReadJet 1 μ r g s ∧
    blockReadJet 2 μ r g (s+π)=blockReadJet 2 μ r g s ∧
    blockReadJet 3 μ r g (s+π)= -blockReadJet 3 μ r g s := by
  constructor
  · funext x;simp only [blockReadJet,fun h => (raw_response_half h μ s x).1,integral_neg,Pi.neg_apply]
  constructor
  · funext x;simp only [blockReadJet,fun h => (raw_response_half h μ s x).2.1]
  · funext x;simp only [blockReadJet,fun h => (raw_response_half h μ s x).2.2,integral_neg,Pi.neg_apply]

private theorem odd_mean_zero (f : ℝ → ℝ) (hf : ∀ s, f (s+π)= -f s) : endpointMean f=0 := by
  have hp : Periodic f endpointPeriod := fun s => by
    change f (s+2*π)=_
    rw [show s+2*π=s+π+π by ring,hf,hf,neg_neg]
  have h := endpointMean_translate f hp π
  simp only [hf,endpointMean_neg] at h
  linarith

/-- The actual first and third coefficients before angular centering. The
site cubic includes both the derivative of the field and the second response. -/
theorem blockRead_odd_energy_coefficients (g : Field d N) (μ : ℝ) (r : ℕ) (P : Finset (Site d N))
    (edges : Finset (PinnedEdgeSlot d N)) :
    let u := blockReadJet 1 μ r g
    let v := blockReadJet 2 μ r g
    endpointMean (fun s => -∑ x ∈ P, longitudinal g s x)=0 ∧
    endpointMean (fun s => (∑ e ∈ edges, pinnedGradient (u s) e*pinnedGradient (v s) e)+
      ∑ x ∈ P, (longitudinal g s x*(u s x)^2/2-transverse g s x*v s x))=0 := by
  intro u v
  have hf (s : ℝ) (x) : longitudinal g (s+π) x= -longitudinal g s x := by simp [longitudinal,cos_add_pi,sin_add_pi];ring
  have ha (s : ℝ) (x) : transverse g (s+π) x= -transverse g s x := by simp [transverse,cos_add_pi,sin_add_pi];ring
  constructor
  · apply odd_mean_zero
    intro s;simp [hf,Finset.sum_neg_distrib]
  · apply odd_mean_zero
    intro s
    have hu : u (s+π)= -u s := (blockReadJet_half g μ r s).1
    have hv : v (s+π)=v s := (blockReadJet_half g μ r s).2.1
    simp only [hu,hv,hf,ha,signed_gradient,Pi.neg_apply,neg_sq,neg_mul]
    have he (x : Site d N) : -(longitudinal g s x*(u s x)^2)/2- -(transverse g s x*v s x) =
        -(longitudinal g s x*(u s x)^2/2-transverse g s x*v s x) := by ring
    simp only [he,Finset.sum_neg_distrib,neg_add_rev]
    ring

end
end RFHeisenberg
