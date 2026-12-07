import RFHeisenberg.PinnedSurgeryRotation
import RFHeisenberg.PhysicalBlockDecomposition
import RFHeisenberg.EnergyUnits

/-! The two different microscopic field samples used in collar surgery have
exactly the same exterior constant. This gives their blockwise energy
difference in the physical units of the observed variational comparison. -/
namespace RFHeisenberg.Collar
open Seed
noncomputable section
variable {d N w : ℕ}

def surgeryBlockTerm {ι : Type*} [DecidableEq ι] (owner : Site d N → ι) (i : ι)
    (μ t δ : ℝ) (r : ℕ) (g : Field d N) (a : Config d N) : ℝ :=
  physicalBlockBaseline (blockSites owner i) (blockLiveSlots owner i) g t
    (fun x => acceptedLocalCorrection μ t δ r x g) +
  normalBlockEnergy owner i μ t δ r g a

/-- The exact energy difference between the physical ground configuration
and any trial in the rotated sample, summed over an arbitrary finite
assignment of sites to blocks. The rotation fixes every pinned read. -/
theorem physical_surgery_block_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 0<d) (owner : Site d N → ι) (hw : 0<w) (hN : w≤N) {r : ℕ} (hr : r<w)
    (A : Finset (Cell d)) (hA : A⊆rectIndex d N w)
    (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle)
    (hext : ∀ c, c.supp.Infinite → axis c=p) {J : ℝ} (hJ : J≠0) (μ δ : ℝ)
    (g : Field d N) (a b : Config d N) :
    let h := rotatedField (componentRotation N w A p axis) g
    let t := 1/J
    (hamiltonian J g (correctedConfig μ t δ r g a)-hamiltonian J h (correctedConfig μ t δ r h b))/J =
      ∑ i, (surgeryBlockTerm owner i μ t δ r g a - surgeryBlockTerm owner i μ t δ r h b) := by
  intro h t
  let E (j : Field d N) := ∑ e, exteriorPrimitive (fun x => acceptedLocalCorrection μ t δ r x j) e
  have he : E h=E g := Finset.sum_congr rfl (fun e _ => exteriorPrimitive_surgery_eq hw hN hr A hA p axis hext μ t δ g e)
  have H (j : Field d N) (c : Config d N) : hamiltonian J j (correctedConfig μ t δ r j c) =
      J*(E j+∑ i, surgeryBlockTerm owner i μ t δ r j c) := by
    let U := correctedConfig μ t δ r j c
    have HJ := hamiltonian_in_units hJ 1 j U
    have hj : multiplyField 1 j=j := by funext x i;simp [multiplyField]
    rw [hj] at HJ
    apply HJ.trans
    apply congrArg (J*·)
    exact physical_block_decomposition hd owner μ t δ r j c
  rw [H g a,H h b,he,Finset.sum_sub_distrib]
  field_simp
  <;> ring

end
end RFHeisenberg.Collar
