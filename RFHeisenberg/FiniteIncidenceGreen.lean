import RFHeisenberg.FiniteImageGreen

/-! Decay of the Dirichlet Green matrix with physical incidence matrices on its endpoints. -/

namespace RFHeisenberg.KilledWalk
noncomputable section
open Matrix
open scoped Matrix
variable {d N : ℕ}

/-- A forward slot is always active. A backward slot represents the lower pin exactly
when its base lies on the lower face. -/
def ActivePinnedSlot (e : PinnedEdgeSlot d N) : Prop :=
  e.2.2 = true ∨ (e.1 e.2.1).val = 0

instance (e : PinnedEdgeSlot d N) : Decidable (ActivePinnedSlot e) := by
  unfold ActivePinnedSlot
  infer_instance

private theorem mass_at_pin (z : Grid d) (i : Fin d) (hz : z i = -1 ∨ z i = N) :
    boxPointMass N z = 0 := by
  funext u
  have hne : z ≠ gridSite u := by
    intro he
    subst z
    have := gridSite_interior u i
    omega
  simp [boxPointMass, hne]

private theorem site_mass_apply (x z : Site d N) :
    boxPointMass N (gridSite x) z = if x = z then 1 else 0 := by
  rw [boxPointMass_gridSite]
  simp [Pi.single_apply, eq_comm]

/-- Every occupied incidence row is the signed difference of the interior base point
mass and its neighboring lattice point mass, including at either pinning plane. -/
theorem pinnedIncidence_row_eq (e : PinnedEdgeSlot d N) :
    pinnedIncidence d N e =
      if ActivePinnedSlot e then
        boxPointMass N (gridSite e.1) - boxPointMass N (step (gridSite e.1) e.2)
      else 0 := by
  rcases e with ⟨x, i, b⟩
  funext z
  change pinnedGradient (fun q => if q = z then 1 else 0) (x,i,b) = _
  cases b with
  | false =>
    by_cases hl : (x i).val = 0
    · have hp := mass_at_pin (N := N) (step (gridSite x) (i,false)) i
          (Or.inl (by simp [step, gridSite, hl]))
      simp [ActivePinnedSlot, pinnedGradient, hl, hp, site_mass_apply]
    · simp [ActivePinnedSlot, pinnedGradient, hl]
  | true =>
    simp only [ActivePinnedSlot, true_or, if_true, Pi.sub_apply, site_mass_apply,
      pinnedGradient]
    congr 1
    unfold nextSite
    split
    next h =>
      let y : Site d N := Function.update x i ⟨(x i).val + 1, h⟩
      have he : step (gridSite x) (i,true) = gridSite y := by
        funext j
        by_cases hj : j = i
        · subst j; simp [y, step, gridSite]
        · simp [y, step, gridSite, Function.update_of_ne hj]
      rw [he, site_mass_apply]
      rfl
    next h =>
      have hN := (x i).isLt
      have hp := mass_at_pin (N := N) (step (gridSite x) (i,true)) i
        (Or.inr (by simp [step, gridSite]; omega))
      simp [hp]

/-- One incidence factor gives minus the forward difference in the row endpoint. -/
theorem pinnedIncidence_green_eq_endpointDiff (m : ℝ) (e : PinnedEdgeSlot d N) (y : Site d N) :
    (pinnedIncidence d N * (pinnedMassive d N (2*d+m))⁻¹) e y =
      if ActivePinnedSlot e then
        -endpointDiff (boxDirichletGreen N m) [.inr e.2] (gridSite y, gridSite e.1)
      else 0 := by
  have he : (pinnedIncidence d N * (pinnedMassive d N (2*d+m))⁻¹) e y =
      pinnedIncidence d N e ⬝ᵥ ((pinnedMassive d N (2*d+m))⁻¹ *ᵥ boxPointMass N (gridSite y)) := by
    rw [boxPointMass_gridSite, Matrix.mulVec_single_one]
    rfl
  rw [he, pinnedIncidence_row_eq]
  by_cases h : ActivePinnedSlot e <;>
    simp [h, endpointDiff, moveEndpoint, boxDirichletGreen, sub_dotProduct]

/-- Two incidence factors give the mixed endpoint difference whenever both slots are active. -/
theorem pinnedIncidence_green_incidence_eq_endpointDiff (m : ℝ) (e f : PinnedEdgeSlot d N) :
    (pinnedIncidence d N * (pinnedMassive d N (2*d+m))⁻¹ * (pinnedIncidence d N)ᵀ) e f =
      if ActivePinnedSlot e ∧ ActivePinnedSlot f then
        endpointDiff (boxDirichletGreen N m) [.inl f.2, .inr e.2] (gridSite f.1, gridSite e.1)
      else 0 := by
  have he : (pinnedIncidence d N * (pinnedMassive d N (2*d+m))⁻¹ * (pinnedIncidence d N)ᵀ) e f =
      pinnedIncidence d N e ⬝ᵥ ((pinnedMassive d N (2*d+m))⁻¹ *ᵥ pinnedIncidence d N f) := by
    rw [Matrix.dotProduct_mulVec]
    rfl
  rw [he, pinnedIncidence_row_eq, pinnedIncidence_row_eq]
  by_cases ha : ActivePinnedSlot e <;> by_cases hb : ActivePinnedSlot f <;>
    simp [ha, hb, endpointDiff, moveEndpoint, boxDirichletGreen, Matrix.mulVec_sub,
      sub_dotProduct, dotProduct_sub]
  ring

/-- Uniform first- and mixed second-difference bounds for the physical incidence
matrices, including edges incident on pins and inactive lower slots. -/
theorem pinnedIncidence_green_M7 (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → 1 ≤ μ*N →
      (∀ (e : PinnedEdgeSlot d N) (y : Site d N),
        let r := ‖fun i => ((gridSite y i - gridSite e.1 i : ℤ) : ℝ)‖
        |(pinnedIncidence d N * (pinnedMassive d N (2*d+μ^2))⁻¹) e y| ≤
          C*(1+r)^(1-(d:ℝ))*Real.exp (-μ*r/64)) ∧
      (∀ e f : PinnedEdgeSlot d N,
        let r := ‖fun i => ((gridSite f.1 i - gridSite e.1 i : ℤ) : ℝ)‖
        |(pinnedIncidence d N * (pinnedMassive d N (2*d+μ^2))⁻¹ * (pinnedIncidence d N)ᵀ) e f| ≤
          C*(1+r)^(-(d:ℝ))*Real.exp (-μ*r/64)) := by
  obtain ⟨C,hC,hbound⟩ := finiteDirichletGreenDiff_M7 d hd
  refine ⟨C,hC,?_⟩
  intro N μ hμ h₁ hN
  constructor
  · intro e y
    dsimp only
    rw [pinnedIncidence_green_eq_endpointDiff]
    split
    · rw [abs_neg]
      have hb := hbound hμ h₁ hN [.inr e.2] (by simp) (gridSite y) (gridSite e.1)
        (by simp [StencilInBox, moveEndpoint, gridSite_mem_box, step_gridSite_mem_box])
      simpa [show 2-(d:ℝ)-1 = 1-d by ring] using hb
    · rw [abs_zero]
      positivity
  · intro e f
    dsimp only
    rw [pinnedIncidence_green_incidence_eq_endpointDiff]
    split
    · have hb := hbound hμ h₁ hN [.inl f.2,.inr e.2] (by simp) (gridSite f.1) (gridSite e.1)
        (by simp [StencilInBox, moveEndpoint, gridSite_mem_box, step_gridSite_mem_box])
      simpa [show 2-(d:ℝ)-2 = -(d:ℝ) by ring] using hb
    · rw [abs_zero]
      positivity

end
end RFHeisenberg.KilledWalk
