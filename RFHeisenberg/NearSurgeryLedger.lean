import RFHeisenberg.FarSurgeryBlock

/-! The near-region ledger after simultaneous endpoint and face redistribution.
No far-region labels or field terms occur on the right-hand side. -/
namespace RFHeisenberg.Collar
open Seed
noncomputable section
variable {d N w : ℕ}

def wallOwner (hw : 0<w) (hN : w≤N) (x : Site d N) : Wall.Cell d N w :=
  fun i => Wall.owner hw hN (x i)

/-- The physical surgery energy difference is exactly the sum of differences
of the redistributed normal forms on the selected near tube. Includes the
geometry of terminal rectangles and the case when the tube touches a pin. -/
theorem near_surgery_block_difference (hd : 0<d) (hw : 2≤w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) {J : ℝ} (hJ : J≠0)
    (μ δ : ℝ) (r : ℕ) (hr : r<w) (g : Field d N) (a b : Config d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let B := tube (rectIndex d N w) P (j+20)
    let o := wallOwner (by omega : 0<w) hN
    let F := ownedSites (rectOwner (by omega : 0<w) hN) A
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) → (∀ c, c.supp.Infinite → axis c=p) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      let h := rotatedField (componentRotation N w A p axis) g
      let t := 1/J
      (hamiltonian J g (correctedConfig μ t δ r g a)-hamiltonian J h (correctedConfig μ t δ r h b))/J =
        ∑ i ∈ Finset.univ.filter (fun i : Wall.Cell d N w => blockIndex i∈B),
          (surgeryBlockTerm o i μ t δ r g a - surgeryBlockTerm o i μ t δ r h b) := by
  intro A B o F p axis hp' haxes hext htrace h t
  have hA : A⊆rectIndex d N w := fun y hy => (mem_tube.mp hy).1
  rw [physical_surgery_block_difference hd o (by omega) hN hr A hA p axis hext hJ μ δ g a b]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro i hi hmissing
  have hfar : blockIndex i∉B := by simpa using hmissing
  have outside (x : Site d N) (hx : o x=i) : rectOwner (by omega : 0<w) hN x∉B := by
    have hx' : rectOwner (by omega : 0<w) hN x=blockIndex i := congrArg blockIndex hx
    rwa [hx']
  exact sub_eq_zero.mpr (far_surgeryBlockTerm_eq hd o hw hN P hP hp j i outside μ t δ r hr g a b
    p axis hp' haxes htrace).symm

end
end RFHeisenberg.Collar
