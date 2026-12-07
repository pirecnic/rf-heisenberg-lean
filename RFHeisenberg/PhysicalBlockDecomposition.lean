import RFHeisenberg.PhysicalEnergyLedger
import RFHeisenberg.PhysicalBlockBaseline
import RFHeisenberg.PhysicalFaceAllocation
import RFHeisenberg.LocalCorrectedFlux

/-! Absolute decomposed physical block energies (Z.2). A prescribed owner is
used for each inner site and for each incident bond slot. -/
namespace RFHeisenberg
open Matrix Real MeasureTheory KilledWalk Wall
noncomputable section
variable {d N : ℕ}

def blockSites {ι : Type*} [DecidableEq ι] (owner : Site d N → ι) (i : ι) :=
  Finset.univ.filter (fun x => owner x=i)

def blockSlots {ι : Type*} [DecidableEq ι] (owner : Site d N → ι) (i : ι) :=
  Finset.univ.filter (fun e : PinnedEdgeSlot d N => owner e.1=i)

def blockLiveSlots {ι : Type*} [DecidableEq ι] (owner : Site d N → ι) (i : ι) :=
  (blockSlots owner i).filter ActivePinnedSlot

def normalBlockEnergy {ι : Type*} [DecidableEq ι] (owner : Site d N → ι) (i : ι)
    (μ t δ : ℝ) (r : ℕ) (g : Field d N) (a : Config d N) :=
  let v := fun y => acceptedLocalCorrection μ t δ r y g
  let k := fun F : RelativeFace d N => localFacePotential μ F F.1.1 r g
  (∑ x ∈ blockSites owner i, sitePotential g t v x (a x).toReal)+
  ∑ e ∈ blockSlots owner i,
    (physicalBondRemainder v a e + correctedFluxResidual μ t δ r e g*Seed.labelBond a e+
      allocatedFlux a t k e)

private theorem sum_owners {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → ι) (b : κ → ℝ) :
    (∑ i, ∑ x ∈ Finset.univ.filter (fun x => f x=i), b x) = ∑ x, b x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem allocated_curl_pairing (a : Config d N) (k : RelativeFace d N → ℝ) (t : ℝ) :
    ∑ e, allocatedFlux a t k e=∑ e, t^2*((relativeCurlMatrix d N)ᵀ *ᵥ k) e*Seed.labelBond a e := by
  rw [allocatedFlux_sum]
  have h (F : RelativeFace d N) := congrFun (relativeCurlMatrix_mulVec (Seed.labelBond a)) F
  simp only [←h,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro F _
  ring

/-- The energy is exactly the sum of the centered angular potentials, bond
remainders, redistributed curl shares and the explicit configuration-independent
constants. This holds for arbitrary assignments, even at the pinned boundary. -/
theorem physical_block_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 0<d) (owner : Site d N → ι) (μ t δ : ℝ) (r : ℕ) (g : Field d N) (a : Config d N) :
    let v := fun y => acceptedLocalCorrection μ t δ r y g
    hamiltonian 1 (fun x j => t*g x j) (correctedConfig μ t δ r g a)=
      (∑ e, exteriorPrimitive v e) + ∑ i,
        (physicalBlockBaseline (blockSites owner i) (blockLiveSlots owner i) g t v+
          normalBlockEnergy owner i μ t δ r g a) := by
  classical
  intro v
  let k (F : RelativeFace d N) := localFacePotential μ F F.1.1 r g
  let β := Seed.labelBond a
  let F (e : PinnedEdgeSlot d N) := siteBondFlux v e
  let Q (e : PinnedEdgeSlot d N) := t^2*((relativeCurlMatrix d N)ᵀ *ᵥ k) e
  have hres (e) : correctedFluxResidual μ t δ r e g = F e-Q e := rfl
  have hpair := allocated_curl_pairing a k t
  have hsplit : (∑ e, (physicalBondRemainder v a e+correctedFluxResidual μ t δ r e g*β e+
      allocatedFlux a t k e))=(∑ e, physicalBondRemainder v a e)+∑ e, F e*β e := by
    simp only [Finset.sum_add_distrib,hres,sub_mul,Finset.sum_sub_distrib]
    change (∑ e, physicalBondRemainder v a e)+((∑ e, F e*β e)-(∑ e, Q e*β e))+
      (∑ e, allocatedFlux a t k e)=_
    rw [hpair];dsimp only [Q,β];ring
  have hc : (∑ i, ∑ e ∈ blockLiveSlots owner i, endpointBondMean (siteLift v e.1) (otherLift v e))=
      ∑ e, physicalBondConstant v e := by
    change (∑ i, ∑ e ∈ (blockSlots owner i).filter ActivePinnedSlot, _)=_
    simp only [Finset.sum_filter]
    exact sum_owners (fun e : PinnedEdgeSlot d N => owner e.1) _
  have H := pinned_absolute_energy v (fun x => acceptedLocalCorrection_C1 hd μ t δ r x g)
    (fun x => acceptedCorrection_periodic μ t δ r x g) g t a
  rw [show hamiltonian 1 (fun x j => t*g x j) (correctedConfig μ t δ r g a) = _ from H]
  simp only [physicalBlockBaseline,normalBlockEnergy,Finset.sum_add_distrib,hc,blockSites,blockSlots,
    sum_owners]
  change _=(∑ e, exteriorPrimitive v e)+(((∑ x, siteAxisBaseline g t v x)+(∑ e, physicalBondConstant v e))+
    ((∑ x, sitePotential g t v x (a x).toReal)+
     ((∑ e, physicalBondRemainder v a e)+(∑ e, correctedFluxResidual μ t δ r e g*β e)+
       (∑ e, allocatedFlux a t k e))))
  simp only [Finset.sum_add_distrib] at hsplit
  dsimp only [siteAxisBaseline,F,β] at *
  linarith only [hsplit]

end
end RFHeisenberg
