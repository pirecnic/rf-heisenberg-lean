import RFHeisenberg.CoarseFaces
import RFHeisenberg.FaceRecovery

/-! # Projection of an actual finitely supported field-change map

The support that anchors a contour need not include its holes. The geometric
condition used here is that every positively oriented change has at least one
endpoint on the support. All comparisons use the same fine coloring.
-/

open scoped BigOperators
namespace RFHeisenberg.Block
variable {d s : ℕ} {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {ext : C}

noncomputable def projectedColor (u : Grid d → C) (s : ℕ) (b : Grid d) : C :=
  modalLabel (cubeColor u s b)

private theorem modal_const {α : Type*} [Fintype α] [Nonempty α] (c : C) :
    modalLabel (fun _ : α => c) = c := by
  by_contra hn
  have h := modalLabel_max (fun _ : α => c) c
  have hne := Ne.symm hn
  simp [frequency, hne] at h

theorem owner_cube (hs : 0 < s) (b : Grid d) (x : Cube d s) :
    ownerCell s (placed (w := fun _ => s) s b x) = b := by
  funext j
  change ((s : ℤ) * b j + (x j).val) / s = b j
  rw [Int.mul_add_ediv_left _ _ (by exact_mod_cast hs.ne'),
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (x j).isLt), add_zero]

noncomputable def projectedMap (u : FiniteColoring d ext) (s : ℕ) (hs : 0 < s) :
    FiniteColoring d ext := by
  refine ⟨projectedColor u.val s, (u.property.image (ownerCell s)).subset ?_⟩
  intro b hb
  haveI : Nonempty (Cube d s) := ⟨fun _ => ⟨0,hs⟩⟩
  by_contra h
  have hconst : cubeColor u.val s b = fun _ => ext := by
    funext x
    by_contra hbad
    exact h ⟨placed (w := fun _ => s) s b x, hbad, owner_cube hs b x⟩
  exact hb (show projectedColor u.val s b = ext by rw [projectedColor, hconst, modal_const])

noncomputable def discordantBonds (u : FiniteColoring d ext) : Finset (LatticeBond d) := by
  classical
  exact (decoratedFaceCode u).image Prod.fst

omit [Fintype C] [Nonempty C] [DecidableEq C] in
@[simp] theorem mem_discordantBonds (u : FiniteColoring d ext) (e : LatticeBond d) :
    e ∈ discordantBonds u ↔ u.val e.1 ≠ u.val (bondTip e) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨f,c⟩, hmem, rfl⟩ := Finset.mem_image.mp h
    exact ((decoratedFaces_finite u).mem_toFinset.mp hmem).1
  · intro h
    exact Finset.mem_image.mpr ⟨(e,u.val e.1,u.val (bondTip e)),
      (decoratedFaces_finite u).mem_toFinset.mpr ⟨h,rfl⟩, rfl⟩

/-- (F.4) for the complete set of coarse changes, including holes. -/
theorem projected_boundary_bound (u : FiniteColoring d ext) (hs : 0 < s) :
    ((discordantBonds (projectedMap u s hs)).card : ℝ) * (s : ℝ)^(d-1) ≤
      4 * (Fintype.card C : ℝ) * d * (discordantBonds u).card := by
  apply coarse_face_count u.val hs
  · intro f hf
    exact (mem_discordantBonds _ _).mp hf
  · intro e he
    exact (mem_discordantBonds _ _).mpr he

omit [Fintype C] [Nonempty C] [DecidableEq C] in
/-- If every change has an endpoint in S, there are at most 2d |S|
changed fine bonds, irrespective of the volumes of the holes. -/
theorem supported_boundary_count (u : FiniteColoring d ext) (support : Finset (Grid d))
    (hsup : ∀ e ∈ discordantBonds u, e.1 ∈ support ∨ bondTip e ∈ support) :
    (discordantBonds u).card ≤ 2*d*support.card := by
  classical
  let star := support ×ˢ (Finset.univ : Finset (Fin d))
  let prev (e : LatticeBond d) : LatticeBond d := (e.1 - axisStep e.2,e.2)
  have hsub : discordantBonds u ⊆ star ∪ star.image prev := by
    intro e he
    rcases hsup e he with h|h
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(bondTip e,e.2),
        Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, by simp [prev,bondTip]⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  have him : (star.image prev).card ≤ star.card := Finset.card_image_le
  have hs : star.card = support.card*d := by simp [star]
  calc
    _ ≤ star.card + star.card := h.trans (Nat.add_le_add_left him _)
    _ = _ := by rw [hs]; ring

/-- Every projected change supplies an actual support point within a box
of radius 2s about the lower corner. This supplies the anchors in (F.5). -/
theorem exists_face_anchor (u : FiniteColoring d ext) (hs : 0 < s)
    (support : Finset (Grid d))
    (hsup : ∀ e ∈ discordantBonds u, e.1 ∈ support ∨ bondTip e ∈ support)
    (f : LatticeBond d) (hf : f ∈ discordantBonds (projectedMap u s hs)) :
    ∃ z ∈ support, ∀ k, (z k - (s : ℤ)*f.1 k).natAbs ≤ 2*s := by
  have hdif := (mem_discordantBonds _ _).mp hf
  have hcost := discordant_face_cost u.val hs f.1 f.2 hdif
  rw [← internalChanges_card] at hcost
  have hn : (internalChanges u.val s f).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hcost
    simp at hcost
    exact (not_le_of_gt (pow_pos (by exact_mod_cast hs : (0:ℝ)<s) d)) hcost
  obtain ⟨e,he⟩ := hn
  obtain ⟨⟨j,x⟩, hmem, rfl⟩ := Finset.mem_map.mp he
  let base := placed s f.1 x
  have hdiff : (base,j) ∈ discordantBonds u :=
    (mem_discordantBonds _ _).mpr (internalChanges_spec u.val hs f _ he).2
  have hcoord (k) : (x k).val < 2*s := lt_of_lt_of_le (x k).isLt
    (by unfold mergedWidth; split <;> omega)
  rcases hsup _ hdiff with hlo | hhi
  · refine ⟨base,hlo,fun k => ?_⟩
    simp [base,placed]
    exact (hcoord k).le
  · refine ⟨bondTip (base,j),hhi,fun k => ?_⟩
    by_cases h : k = j
    · subst k
      simp [bondTip_apply,base,placed,add_assoc]
      have he : ((x j).val : ℤ) + 1 = (((x j).val+1 : ℕ) : ℤ) := by push_cast; rfl
      rw [he, Int.natAbs_natCast]
      exact hcoord j
    · simpa [bondTip_apply,base,placed,h] using (hcoord k).le

end RFHeisenberg.Block
