import RFHeisenberg.PhysicalFarHamiltonian

/-! Samplewise application of the near-region normal-form lower and upper bounds. -/
namespace RFHeisenberg.Collar
open Seed Chaining
noncomputable section
variable {d N w : ℕ}

/-- The accepted physical change of angle gives a unique corrected label
configuration for every physical configuration of the given sample. -/
theorem correctedConfig_bijective (hd : 0<d) (μ t : ℝ) {δ : ℝ} (hδ : δ<1)
    (r : ℕ) (g : Field d N) : Function.Bijective (correctedConfig μ t δ r g) := by
  have h := fun x => acceptedLocalCorrection_bijective hd μ t hδ r x g
  constructor
  · intro a b hab
    exact funext (fun x => (h x).1 (congrFun hab x))
  · intro U
    choose a ha using fun x => (h x).2 (U x)
    exact ⟨a,funext ha⟩


/-- (W.5) for the actual corrected trial and field. The only energy comparison
inputs concern the near region in the two fields, relative to one common block
constant. Both bounds are evaluated at their actual physical configurations. -/
theorem collar_ground_gain (hd : 0<d) (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (a b : Config d N)
    {J : ℝ} (hJ : 0<J) (μ t δ : ℝ) (r : ℕ) (hr : r≤w) (g : Field d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner hw hN) A
    let B := tube (rectIndex d N w) P (j+20)
    let D := fun z : Config d N => rectCost z hw hN
    let E := ∑ c∈tube (rectIndex d N w) P j, D a c
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      let g' := rotatedField (componentRotation N w A p axis) g
      let U := correctedConfig μ t δ r g a
      let V := correctedConfig μ t δ r g' b
      IsGroundState J g U → ∀ (c C W Z M K σ mean : ℝ),
        0≤c → 0≤C → M≤E → (∑ v∈B, D b v)≤K*σ*E → C*(K*σ)≤c/2 →
        J*(mean+c*(∑ v∈B, D a v)-2*W*Z)≤regionHamiltonian J g U hw hN B →
        regionHamiltonian J g' V hw hN B≤J*(mean+C*(∑ v∈B, D b v)+2*W*Z) →
        J*((c/2)*M-4*W*Z)≤minimumEnergy Set.univ J g-minimumEnergy Set.univ J g' := by
  intro A F B D E p axis hp' haxes htrace g' U V hground c C W Z M K σ mean hc hC hM hprof hσ hlo hhi
  have he : hamiltonian J g U-hamiltonian J g' V =
      regionHamiltonian J g U hw hN B-regionHamiltonian J g' V hw hN B :=
    collar_hamiltonian_difference hd hw hN P hP hp j a b J μ t δ r hr g p axis hp' haxes htrace
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ => labelCost_nonneg ..)
  have hbound : E ≤ ∑ v∈B, D a v := Finset.sum_le_sum_of_subset_of_nonneg
    (tube_mono (rectIndex d N w) P (by omega : j≤j+20)) (fun _ _ _ => labelCost_nonneg ..)
  apply surgery_ground_gain hJ g g' U V hground hc hM
  · exact (mul_le_mul_of_nonneg_left hprof hC).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hσ hE)
  · apply (le_div_iff₀ hJ).mpr
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left hbound hc
    have h₂ := mul_le_mul_of_nonneg_left h₁ hJ.le
    nlinarith only [hlo,hhi,h₂]

/-- Sum of the actual owned site terms over the sites of one coarse block. -/
def blockHamiltonian (J : ℝ) (g : Field d N) (U : Config d N) (hw : 0<w) (hN : w≤N)
    (v : Cell d) := regionHamiltonian J g U hw hN {v}

theorem regionHamiltonian_eq_sum (J : ℝ) (g : Field d N) (U : Config d N) (hw : 0<w) (hN : w≤N)
    (B : Finset (Cell d)) :
    regionHamiltonian J g U hw hN B=∑ v∈B, blockHamiltonian J g U hw hN v := by
  classical
  simp only [regionHamiltonian,blockHamiltonian,Finset.mem_singleton]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]

/-- The two near-region inequalities for the exact physical Hamiltonians
follow from the normal-form bounds on each owned block. -/
theorem sum_near_normal_form (J c C W : ℝ) (g g' : Field d N) (U V a b : Config d N)
    (hw : 0<w) (hN : w≤N) (B : Finset (Cell d)) (mean Z : Cell d → ℝ)
    (hlo : ∀ x∈B, J*(mean x+c*rectCost a hw hN x-2*W*Z x)≤blockHamiltonian J g U hw hN x)
    (hhi : ∀ x∈B, blockHamiltonian J g' V hw hN x≤J*(mean x+C*rectCost b hw hN x+2*W*Z x)) :
    J*((∑ x∈B, mean x)+c*(∑ x∈B, rectCost a hw hN x)-2*W*(∑ x∈B, Z x))≤regionHamiltonian J g U hw hN B ∧
    regionHamiltonian J g' V hw hN B≤J*((∑ x∈B, mean x)+C*(∑ x∈B, rectCost b hw hN x)+2*W*(∑ x∈B, Z x)) := by
  rw [regionHamiltonian_eq_sum,regionHamiltonian_eq_sum]
  constructor
  · simpa only [mul_sub,mul_add,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_assoc]
      using Finset.sum_le_sum hlo
  · simpa only [mul_add,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc] using Finset.sum_le_sum hhi


end
end RFHeisenberg.Collar
