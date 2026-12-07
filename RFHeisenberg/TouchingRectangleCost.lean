import RFHeisenberg.TouchingRectangle

namespace RFHeisenberg.Collar
open scoped BigOperators
noncomputable section
variable {d N w : ℕ}

abbrev rectCost (a : Config d N) (hw : 0<w) (hN : w≤N) :=
  Seed.labelCost a w (rectangularOwner hw hN) (fun e => rectangularOwner hw hN e.1)

namespace Touching

private def siteCost (a : Config d N) (w : ℕ) (x : Site d N) :=
  (∑ i, Wall.bondCost a i x)+(w:ℝ)⁻¹^2*(Metric.infDist (a x) fourWells)^2

private theorem siteCost_nonneg (a : Config d N) (w : ℕ) (x : Site d N) :
    0 ≤ siteCost a w x :=
  add_nonneg (Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (ite_nonneg (sq_nonneg _) le_rfl)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem block_siteCost (a : Config d N) (hw : 0<w) (hN : w≤N)
    (c : Seed.Cell d) (hc : c ∈ rectIndex d N w) :
    rectCost a hw hN c =
      ∑ x : Site d N, if rectangularOwner hw hN x=c then siteCost a w x else 0 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
  change rectCost a hw hN (blockIndex j) = _
  change _ = ∑ x : Site d N, if rectangularOwner hw hN x=blockIndex j then siteCost a w x else 0
  trans ∑ z : Wall.Shape j, siteCost a w (Wall.embed j z)
  swap
  · exact (sum_rectangular_block hw hN j _).symm
  rw [rectCost,rectangular_labelCost_eq]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin d))]
  simp only [siteCost,Finset.sum_add_distrib,← Finset.mul_sum]

private theorem window_siteCost (a : Config d N) (hw : 0<w) (hN : w≤N)
    (J : Finset (Seed.Cell d)) (hJ : J ⊆ rectIndex d N w) :
    ∑ b ∈ J, rectCost a hw hN b =
      ∑ x : Site d N, if rectangularOwner hw hN x ∈ J then siteCost a w x else 0 := by
  classical
  calc
    _ = ∑ b ∈ J, ∑ x : Site d N, if rectangularOwner hw hN x=b then siteCost a w x else 0 :=
      Finset.sum_congr rfl (fun b hb => block_siteCost a hw hN b (hJ hb))
    _ = _ := by rw [Finset.sum_comm]; simp

theorem sum_embedding_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Injective f) (g : β → ℝ) (hg : ∀ b, 0≤g b) :
    ∑ a : α, g (f a) ≤ ∑ b : β, g b := by
  classical
  rw [← Finset.sum_image (s:=Finset.univ) (f:=g) (g:=f) (fun _ _ _ _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun b _ _ => hg b)

/-- Actual exchange on the enclosing rectangle plus its full normalized potential is
paid by the radius-three seed cost centered at either touching block. -/
theorem rectangle_energy_le (a : Config d N) (hw : 0<w) (hN : w≤N) (j k : Wall.Cell d N w)
    (h : blockIndex k ∈ Seed.cube (blockIndex j) 1) :
    (∑ i, ∑ z : Block.Rect (side j k), Block.edgeSq (fun x => a (embed j k x)) i z) +
      (w:ℝ)⁻¹^2*(∑ z : Block.Rect (side j k), Metric.infDist (a (embed j k z)) fourWells^2) ≤
      Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) := by
  classical
  let J := rectIndex d N w ∩ Seed.cube (blockIndex j) 3
  let g (x : Site d N) := if rectangularOwner hw hN x ∈ J then siteCost a w x else 0
  have hg (x) : 0≤g x := ite_nonneg (siteCost_nonneg a w x) le_rfl
  have he (z) : g (embed j k z)=siteCost a w (embed j k z) :=
    if_pos (owner_mem j k hw hN h z)
  have hi := sum_embedding_le (embed j k) (embed_inj j k) g hg
  simp_rw [he] at hi
  unfold siteCost at hi
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm] at hi
  have hx := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun z _ => internal_edge_le j k a i z))
  apply (add_le_add_right hx _).trans
  apply hi.trans
  exact (window_siteCost a hw hN J Finset.inter_subset_left).symm.le

end Touching
end
end RFHeisenberg.Collar
