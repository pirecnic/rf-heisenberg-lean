import RFHeisenberg.PhysicalCollarBlockAxis
import RFHeisenberg.RectangularCollarGeometry

/-! Charging the terms of the physical collar trial to the annular block energy. -/

namespace RFHeisenberg.Collar
open KilledWalk Seed
open scoped BigOperators
noncomputable section
variable {d N w : ℕ}

private theorem index_inj : Function.Injective (blockIndex (d:=d) (N:=N) (w:=w)) := by
  intro i j he
  funext z
  apply Fin.ext
  simpa [blockIndex] using congrFun he z

private theorem site_inj : Function.Injective (gridSite (d:=d) (N:=N)) := by
  intro x y h
  funext i
  apply Fin.ext
  simpa [gridSite] using congrFun h i

/-- The original physical energy of any subset of an annulus is paid with coefficient one. -/
theorem subset_annulus_budget (I P H : Finset (Cell d)) (D : Cell d → ℝ)
    (hD : ∀ b, 0 ≤ D b) (j k : ℕ)
    (hH : H ⊆ tube I P (j+k) \ tube I P j) :
    (∑ b ∈ H, D b) ≤ (∑ b ∈ tube I P (j+k), D b) - ∑ b ∈ tube I P j, D b := by
  rw [← eq_sub_of_add_eq (Finset.sum_sdiff (f:=D) (tube_mono I P (by omega : j≤j+k)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg hH (fun b _ _ => hD b)

/-- The interior part of any finite list of charged sites is paid once by the
blocks it meets. Only the selected-axis matching on those sites is needed. -/
theorem charged_interior_payment (a u : Config d N) (hw : 0<w) (hN : w≤N)
    (H : Finset (Seed.Cell d)) (S : Finset (Block.LatticePoint d))
    (p : Real.Angle) (axes : Wall.Cell d N w → Real.Angle)
    (howner : ∀ x : Site d N, gridSite x ∈ S → rectOwner hw hN x ∈ H)
    (hmatch : ∀ (j : Wall.Cell d N w) (k : Wall.Shape j), gridSite (Wall.embed j k) ∈ S →
      u (Wall.embed j k) = a (Wall.embed j k)-axes j+p)
    (haxis : ∀ j, (w:ℝ)⁻¹^2*∑ k : Wall.Shape j, dist (a (Wall.embed j k)) (axes j)^2 ≤
      (32*(d:ℝ)+2)*labelCost a w (rectOwner hw hN) (fun e => rectOwner hw hN e.1) (blockIndex j)) :
    (w:ℝ)⁻¹^2 * ∑ z ∈ S.filter (fun z => z ∈ Set.range (gridSite (d:=d) (N:=N))),
      dist (extendLabel u z) p^2 ≤
      (32*(d:ℝ)+2)*∑ c ∈ H, labelCost a w (rectOwner hw hN) (fun e => rectOwner hw hN e.1) c := by
  classical
  let W := (w:ℝ)⁻¹^2
  let K := 32*(d:ℝ)+2
  let D := labelCost a w (rectOwner hw hN) (fun e => rectOwner hw hN e.1)
  let J := (Finset.univ : Finset (Wall.Cell d N w)).filter (fun j => blockIndex j ∈ H)
  have him : S.filter (fun z => z ∈ Set.range (gridSite (d:=d) (N:=N))) =
      (Finset.univ.filter fun x : Site d N => gridSite x ∈ S).image gridSite := by
    ext z
    constructor
    · intro hz
      obtain ⟨hs,x,rfl⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    · intro hz
      obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,⟨x,rfl⟩⟩
  rw [him,Finset.sum_image (fun _ _ _ _ h => site_inj h),Finset.sum_filter]
  simp only [extendLabel_gridSite]
  rw [← Wall.sum_blocks hw hN]
  have hlocal (j : Wall.Cell d N w) :
      W*(∑ k : Wall.Shape j, if gridSite (Wall.embed j k) ∈ S then dist (u (Wall.embed j k)) p^2 else 0) ≤
      (if blockIndex j ∈ H then K*D (blockIndex j) else 0) := by
    by_cases h : blockIndex j ∈ H
    · rw [if_pos h]
      apply le_trans _ (haxis j)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : gridSite (Wall.embed j k) ∈ S
      · simp [hk,hmatch j k hk,dist_eq_norm]
      · simp [hk]
    · rw [if_neg h]
      have hk (k : Wall.Shape j) : gridSite (Wall.embed j k) ∉ S := by
        intro hm
        have ho := howner (Wall.embed j k) hm
        change rectangularOwner hw hN (Wall.embed j k) ∈ H at ho
        exact h (rectangularOwner_embed hw hN j k ▸ ho)
      simp [hk]
  change W*(∑ j, _) ≤ K*∑ c ∈ H, D c
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun j _ => hlocal j)).trans
  rw [← Finset.sum_filter,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
  change (∑ j ∈ J, D (blockIndex j)) ≤ _
  rw [← Finset.sum_image (fun _ _ _ _ h => index_inj h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hj).2
  · intro c _ _
    exact labelCost_nonneg .. 

/-- All retained terms and all old transition bonds in the comparison region
are charged to the annular difference, including either sort of pinned bond. -/
theorem annulus_original_costs (a : Config d N) (hw : 2≤w) (hN : w≤N)
    (P : Finset (Seed.Cell d)) (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ) :
    let o := rectOwner (d:=d) (by omega : 0<w) hN
    let I := rectIndex d N w
    let D := labelCost a w o (fun e => o e.1)
    let U := tube I P (j+20)
    let A := ownedSites o (tube I P (j+8))
    let B := ownedBonds o U
    let V := ownedSites o U
    let η := collarWeight A w
    let E := collarTransitionEdges B η
    let R := B.filter fun e => η e.1=1 ∧ η (Block.bondTip e)=1
    let V₁ := V.filter fun z => η z=1
    let exchange := fun e : Block.LatticeBond d => (principalBond (extendLabel a e.1)
      (extendLabel a (Block.bondTip e)))^2
    let well := fun z => (Metric.infDist (extendLabel a z) fourWells)^2
    let Δ := (∑ c ∈ tube I P (j+30), D c) - ∑ c ∈ tube I P j, D c
    ((∑ e ∈ R, exchange e)+(w:ℝ)⁻¹^2*∑ z ∈ V₁, well z ≤ Δ) ∧
      (∑ e ∈ E, exchange e) ≤ Δ := by
  classical
  intro o I D U A B V η E R V₁ exchange well Δ
  let H := tube I P (j+30) \ tube I P j
  have hdiff : Δ = ∑ c ∈ H, D c := by
    exact (eq_sub_of_add_eq (Finset.sum_sdiff (f:=D) (tube_mono I P (by omega : j≤j+30)))).symm
  have hcost := labelCost_eq_owned a w o H
  change (∑ c ∈ H, D c) = (∑ e ∈ ownedBonds o H, exchange e) +
    (w:ℝ)⁻¹^2*(∑ z ∈ ownedSites o H, well z) at hcost
  rw [hdiff,hcost]
  have monoB {X Y : Finset (Seed.Cell d)} (h : X ⊆ Y) : ownedBonds o X ⊆ ownedBonds o Y :=
    Finset.image_subset_image (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he).2.1,h (Finset.mem_filter.mp he).2.2⟩)
  have monoV {X Y : Finset (Seed.Cell d)} (h : X ⊆ Y) : ownedSites o X ⊆ ownedSites o Y :=
    Finset.image_subset_image (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hz).2⟩)
  have hU : U \ tube I P j ⊆ H := Finset.sdiff_subset_sdiff
    (tube_mono I P (by omega : j+20≤j+30)) (Finset.Subset.refl _)
  have hthin : tube I P (j+13) \ tube I P (j+8) ⊆ H :=
    Finset.sdiff_subset_sdiff (tube_mono I P (by omega)) (tube_mono I P (by omega))
  obtain ⟨hv,hr⟩ := retained_owned_shell (by omega : 0<w) hN P j
  have hret := hr.trans (monoB hU)
  have hsite := hv.trans (monoV hU)
  have htrans := (transition_bonds_subset_shell hw hN P hP hp j U).trans (monoB hthin)
  have sumB {F : Finset (Block.LatticeBond d)} (hF : F ⊆ ownedBonds o H) :
      (∑ e ∈ F, exchange e) ≤ ∑ e ∈ ownedBonds o H, exchange e :=
    Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => sq_nonneg _)
  have sumV := Finset.sum_le_sum_of_subset_of_nonneg (f:=well) hsite (fun _ _ _ => sq_nonneg _)
  exact ⟨add_le_add (sumB hret) (mul_le_mul_of_nonneg_left sumV (sq_nonneg _)),
    (sumB htrans).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))⟩

end
end RFHeisenberg.Collar
