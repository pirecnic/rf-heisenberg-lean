import RFHeisenberg.TouchingRectangleCost

/-! Agreement of selected four-well axes on touching physical blocks. -/

namespace RFHeisenberg.Collar
open scoped BigOperators
noncomputable section
variable {d N w : ℕ}

namespace Touching

theorem shape_volume (hw : 0<w) (j : Wall.Cell d N w) :
    (w:ℝ)^d ≤ (Fintype.card (Wall.Shape j):ℝ) := by
  have h : (∏ _i : Fin d, w) ≤ ∏ i, Wall.width N w (j i) :=
    Finset.prod_le_prod' (fun i _ => (Wall.width_bounds hw (j i)).1)
  change _ ≤ (Fintype.card ((i : Fin d) → Fin (Wall.width N w (j i))):ℝ)
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact_mod_cast (by simpa using h : w^d ≤ ∏ i, Wall.width N w (j i))

theorem block_cost_le (a : Config d N) (hw : 0<w) (hN : w≤N) (j t : Wall.Cell d N w)
    (ht : blockIndex t ∈ Seed.cube (blockIndex j) 3) :
    rectCost a hw hN (blockIndex t) ≤
      Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) := by
  apply Finset.single_le_sum (f:=rectCost a hw hN)
  · intro b _
    exact Seed.labelCost_nonneg ..
  · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,ht⟩

theorem enclosing_axis (a : Config d N) (hw : 0<w) (hN : w≤N) (j k : Wall.Cell d N w)
    (h : blockIndex k ∈ Seed.cube (blockIndex j) 1) :
    ∃ q ∈ fourWells, (w:ℝ)⁻¹^2*(∑ z : Block.Rect (side j k), dist (a (embed j k z)) q^2) ≤
      (72*(d:ℝ)+2)*Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) := by
  classical
  letI : Nonempty (Block.Rect (side j k)) := ⟨fun i => ⟨0,side_pos j k hw i⟩⟩
  obtain ⟨q,hq,he⟩ := Seed.exists_block_axis (fun z => a (embed j k z))
    (3*w) (side_le j k hw h)
  refine ⟨q,hq,?_⟩
  let E := ∑ i, ∑ z, Block.edgeSq (fun x => a (embed j k x)) i z
  let V := ∑ z, Metric.infDist (a (embed j k z)) fourWells^2
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg ((w:ℝ)⁻¹))
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hV : 0≤V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwR := (Nat.cast_pos (α:=ℝ)).mpr hw
  apply he'.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rectangle_energy_le a hw hN j k h) (by positivity))
  change (w:ℝ)⁻¹^2*(8*(d:ℝ)*((3*w:ℕ):ℝ)^2*E+2*V) ≤ (72*(d:ℝ)+2)*(E+(w:ℝ)⁻¹^2*V)
  push_cast
  field_simp [hwR.ne']
  nlinarith only [mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) hV,mul_nonneg hE (sq_nonneg (w:ℝ))]

/-- At the stated scale two block-average errors cannot bridge the well separation. -/
theorem agree_of_small (hd : 2≤d) (hw : 0<w) (j : Wall.Cell d N w)
    (a : Config d N) {p q : Real.Angle} (hp : p∈fourWells) (hq : q∈fourWells)
    {δ : ℝ} (hδ : 0<δ) (sep : ∀ p∈fourWells, ∀ q∈fourWells, p≠q → δ≤dist p q)
    {e : ℝ} (hsmall : e < δ^2/(2*(104*(d:ℝ)+4))*(w:ℝ)^(d-2))
    (h₁ : (w:ℝ)⁻¹^2*(∑ x : Wall.Shape j, dist (a (Wall.embed j x)) p^2) ≤ (32*(d:ℝ)+2)*e)
    (h₂ : (w:ℝ)⁻¹^2*(∑ x : Wall.Shape j, dist (a (Wall.embed j x)) q^2) ≤ (72*(d:ℝ)+2)*e) :
    p=q := by
  apply Seed.axis_agreement_on_subblock Finset.univ (fun x => a (Wall.embed j x)) hδ sep hp hq
  let P := ∑ x : Wall.Shape j, dist (a (Wall.embed j x)) p^2
  let Q := ∑ x : Wall.Shape j, dist (a (Wall.embed j x)) q^2
  change (w:ℝ)⁻¹^2*P ≤ _ at h₁
  change (w:ℝ)⁻¹^2*Q ≤ _ at h₂
  have hwR := (Nat.cast_pos (α:=ℝ)).mpr hw
  have hc : 0 < 2*(104*(d:ℝ)+4) := by positivity
  have hs := mul_lt_mul_of_pos_left hsmall hc
  have hid : 2*(104*(d:ℝ)+4)*(δ^2/(2*(104*(d:ℝ)+4))*(w:ℝ)^(d-2)) = δ^2*(w:ℝ)^(d-2) := by
    field_simp [hc.ne']
  rw [hid] at hs
  have hscaled : (w:ℝ)⁻¹^2*(2*(P+Q)) < δ^2*(w:ℝ)^(d-2) := by linarith only [h₁,h₂,hs]
  have ht := mul_lt_mul_of_pos_left hscaled (sq_pos_of_pos hwR)
  have hcanc : (w:ℝ)^2*((w:ℝ)⁻¹^2*(2*(P+Q)))=2*(P+Q) := by field_simp
  have hpows : (w:ℝ)^2*(δ^2*(w:ℝ)^(d-2))=(w:ℝ)^d*δ^2 := by
    rw [mul_left_comm,← pow_add,show 2+(d-2)=d by omega,mul_comm]
  rw [hcanc,hpows] at ht
  simpa only [Finset.card_univ] using ht.trans_le (mul_le_mul_of_nonneg_right (shape_volume hw j) (sq_nonneg δ))

end Touching

/-- A fixed dimensional coefficient for the threshold on the physical seed cost. -/
def axisThreshold (d : ℕ) : ℝ :=
  (Classical.choose Seed.fourWells_separated)^2/(2*(104*(d:ℝ)+4))

theorem axisThreshold_pos (d : ℕ) : 0<axisThreshold d := by
  have hp := (Classical.choose_spec Seed.fourWells_separated).1
  unfold axisThreshold
  positivity

/-- One good radius-three seed window forces agreement of any selected axes on the
two touching physical blocks, including corner contacts and enlarged last intervals. -/
theorem actual_touching_axes_at (hd : 2≤d) (a : Config d N) (hw : 0<w) (hN : w≤N)
    (axes : Wall.Cell d N w → Real.Angle) (haxes : ∀ b, axes b∈fourWells)
    (hcost : ∀ b, (w:ℝ)⁻¹^2*(∑ x : Wall.Shape b, dist (a (Wall.embed b x)) (axes b)^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex b)) (j k : Wall.Cell d N w)
    (h : blockIndex k ∈ Seed.cube (blockIndex j) 1)
    (hsmall : Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) <
      axisThreshold d*(w:ℝ)^(d-2)) : axes j=axes k := by
  obtain ⟨hδ,sep⟩ := Classical.choose_spec Seed.fourWells_separated
  obtain ⟨q,hq,he⟩ := Touching.enclosing_axis a hw hN j k h
  have agree (t : Wall.Cell d N w) (ht : t=j ∨ t=k) : axes t=q := by
    apply Touching.agree_of_small hd hw t a (haxes t) hq hδ sep hsmall
    · apply (hcost t).trans
      apply mul_le_mul_of_nonneg_left (Touching.block_cost_le a hw hN j t _) (by positivity)
      apply (Seed.mem_cube ..).2
      intro i
      have hc := (Seed.mem_cube ..).1 h i
      rcases ht with rfl|rfl <;> omega
    · have hr := Touching.sum_embedding_le (Touching.inclusion ht) (Touching.inclusion_inj ht)
        (fun z => dist (a (Touching.embed j k z)) q^2) (fun z => sq_nonneg _)
      simp only [Touching.embed_inclusion] at hr
      exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans he
  exact (agree j (Or.inl rfl)).trans (agree k (Or.inr rfl)).symm

theorem actual_touching_axes (hd : 2≤d) :
    ∃ κ : ℝ, 0<κ ∧ ∀ {N w : ℕ} (a : Config d N) (hw : 0<w) (hN : w≤N)
      (axes : Wall.Cell d N w → Real.Angle) (_ : ∀ b, axes b∈fourWells)
      (_ : ∀ b, (w:ℝ)⁻¹^2*(∑ x : Wall.Shape b, dist (a (Wall.embed b x)) (axes b)^2) ≤
        (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex b)) (j k : Wall.Cell d N w),
      blockIndex k ∈ Seed.cube (blockIndex j) 1 →
      Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) < κ*(w:ℝ)^(d-2) →
      axes j=axes k := ⟨axisThreshold d,axisThreshold_pos d,fun a => actual_touching_axes_at hd a⟩

end
end RFHeisenberg.Collar
