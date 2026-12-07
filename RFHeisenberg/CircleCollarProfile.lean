import RFHeisenberg.CircleCollarTrial

/-! The full cost of the collar competitor, including all retained edges and sites. -/
namespace RFHeisenberg.Collar
noncomputable section
open scoped BigOperators

theorem collarWeight_zero_iff {d : ℕ} (A : Finset (Block.LatticePoint d)) {L : ℝ} (hL : 0<L)
    (x : Block.LatticePoint d) : collarWeight A L x=0 ↔ coreDistance A x ≤ 2*L := by
  refine ⟨?_,collarWeight_zero A hL⟩
  contrapose!
  intro h
  exact (lt_min (by norm_num) ((div_pos (sub_pos.mpr h) hL).trans_le (le_max_right ..))).ne'

theorem collarWeight_one_iff {d : ℕ} (A : Finset (Block.LatticePoint d)) {L : ℝ} (hL : 0<L)
    (x : Block.LatticePoint d) : collarWeight A L x=1 ↔ 3*L ≤ coreDistance A x := by
  refine ⟨?_,collarWeight_one A hL⟩
  contrapose!
  intro h
  apply ne_of_lt
  apply (min_le_right ..).trans_lt
  exact max_lt (by norm_num) ((div_lt_iff₀ hL).mpr (by linarith))

private def exchange {d : ℕ} (u : Block.LatticePoint d → Real.Angle) (e : Block.LatticeBond d) :=
  (principalBond (u e.1) (u (Block.bondTip e)))^2

private def well (z : Real.Angle) := Metric.infDist z fourWells ^ 2

private theorem split_profile {d : ℕ} (B : Finset (Block.LatticeBond d))
    (V : Finset (Block.LatticePoint d)) (η : Block.LatticePoint d → ℝ)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (u y : Block.LatticePoint d → Real.Angle)
    (p : Real.Angle) (hp : p ∈ fourWells)
    (h₀ : ∀ x, η x=0 → y x=p) (h₁ : ∀ x, η x=1 → y x=u x) :
    (∑ e ∈ B, exchange y e) = (∑ e ∈ collarTransitionEdges B η, exchange y e) +
      ∑ e ∈ B.filter (fun e => η e.1=1 ∧ η (Block.bondTip e)=1), exchange u e ∧
    (∑ x ∈ V, well (y x)) = (∑ x ∈ V.filter (fun x => 0<η x ∧ η x<1), well (y x)) +
      ∑ x ∈ V.filter (fun x => η x=1), well (u x) := by
  classical
  constructor
  · simp only [collarTransitionEdges,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hthis : η e.1=1 ∧ η (Block.bondTip e)=1
    · simp [exchange,hthis.1,hthis.2,h₁ _ hthis.1,h₁ _ hthis.2]
    · simp only [if_neg hthis,add_zero]
      split
      · rfl
      · rename_i hn
        have hmin : min (η e.1) (η (Block.bondTip e)) < 1 := by
          by_contra! h
          exact hthis ⟨le_antisymm (hη _).2 (le_min_iff.mp h).1,le_antisymm (hη _).2 (le_min_iff.mp h).2⟩
        have hm : max (η e.1) (η (Block.bondTip e)) ≤ 0 := le_of_not_gt (fun h => hn ⟨hmin,h⟩)
        have he := max_le_iff.mp hm
        simp [exchange,h₀ _ (le_antisymm he.1 (hη _).1),h₀ _ (le_antisymm he.2 (hη _).1),principalBond]
  · simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : η x=1
    · simp [he,h₁ _ he]
    · have ht : η x<1 := lt_of_le_of_ne (hη x).2 he
      by_cases hz : 0<η x
      · simp [he,ht,hz]
      · have hflat := h₀ x (le_antisymm (le_of_not_gt hz) (hη x).1)
        simp [he,hz,hflat,well,Metric.infDist_zero_of_mem hp]

/-- The complete physical label cost of the trial retains only the outer-region input
energy and the single logarithm paid on the transition band. -/
theorem physical_full_collar_budget (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset (Block.LatticePoint d)) (L : ℝ), 2 ≤ L →
      ∀ (B : Finset (Block.LatticeBond d)) (V : Finset (Block.LatticePoint d))
        (u : Block.LatticePoint d → Real.Angle) (p : Real.Angle), p ∈ fourWells →
      let η := collarWeight A L
      let E := collarTransitionEdges B η
      let T := V.filter fun x => 0<η x ∧ η x<1
      let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
      let R := B.filter fun e => η e.1=1 ∧ η (Block.bondTip e)=1
      let V₁ := V.filter fun x => η x=1
      ∃ y : Block.LatticePoint d → Real.Angle,
        (∀ x, η x=0 → y x=p) ∧ (∀ x, η x=1 → y x=u x) ∧ (∀ x, u x=p → y x=p) ∧
        (∀ Q : Set (Block.LatticePoint d), (∀ x ∈ Q, u x=0) →
          (∀ x ∈ Q, η x=1 ∨ p=0) → ∀ x ∈ Q, y x=0) ∧
        (∑ e ∈ B, (principalBond (y e.1) (y (Block.bondTip e)))^2) +
          L⁻¹^2*∑ x ∈ V, Metric.infDist (y x) fourWells ^ 2 ≤
          (∑ e ∈ R, (principalBond (u e.1) (u (Block.bondTip e)))^2) +
          L⁻¹^2*(∑ x ∈ V₁, Metric.infDist (u x) fourWells ^ 2) +
          C*(1+Real.log L)*((∑ e ∈ E, (principalBond (u e.1) (u (Block.bondTip e)))^2) +
          L⁻¹^2*∑ x ∈ S, chordSquared (u x) p) := by
  classical
  obtain ⟨C,hC,h⟩ := physical_collar_label_budget d
  refine ⟨C,hC,?_⟩
  intro A L hL B V u p hp η E T S R V₁
  have hL' : 0<L := by linarith
  obtain ⟨y,hy₀,hy₁,hpin,hband⟩ := h A L hL B V u p hp
  have h0 (x) (hx : η x = 0) := hy₀ x ((collarWeight_zero_iff A hL' x).mp hx)
  have h1 (x) (hx : η x = 1) := hy₁ x ((collarWeight_one_iff A hL' x).mp hx)
  refine ⟨y,h0,h1,hpin,?_,?_⟩
  · intro Q hdata hfix x hx
    rcases hfix x hx with h|rfl
    · exact (h1 x h).trans (hdata x hx)
    · exact hpin x (hdata x hx)
  · obtain ⟨hE,hV⟩ := split_profile B V η (collarWeight_bounds A L) u y p hp h0 h1
    change (∑ e ∈ B, exchange y e)+L⁻¹^2*(∑ x ∈ V, well (y x)) ≤ _
    rw [hE,hV,mul_add]
    change (∑ e ∈ E, exchange y e) + (∑ e ∈ R, exchange u e) +
      (L⁻¹^2*(∑ x ∈ T, well (y x))+L⁻¹^2*(∑ x ∈ V₁, well (u x))) ≤ _
    let cost := C*(1+Real.log L)*((∑ e ∈ E, exchange u e)+L⁻¹^2*(∑ x ∈ S, chordSquared (u x) p))
    change (∑ e ∈ E, exchange y e) + L⁻¹^2*(∑ x ∈ T, well (y x)) ≤ cost at hband
    change (∑ e ∈ E, exchange y e) + (∑ e ∈ R, exchange u e) +
      (L⁻¹^2*(∑ x ∈ T, well (y x))+L⁻¹^2*(∑ x ∈ V₁, well (u x))) ≤
      (∑ e ∈ R, exchange u e)+L⁻¹^2*(∑ x ∈ V₁, well (u x))+cost
    linarith only [hband]

end
end RFHeisenberg.Collar
