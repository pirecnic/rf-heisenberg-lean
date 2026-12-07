import RFHeisenberg.ContourGeometry
import RFHeisenberg.OrderedFaces
import RFHeisenberg.EnclosingTour
import RFHeisenberg.EntropyEstimate

/-! # Entropy of actual projections of anchored contour colorings (F.5)

Colors can vary arbitrarily on the connected support and are constant within
each complementary component. The component containing the origin can be a hole.
The finite exterior condition is part of the domain of the coloring.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block

variable {d n s : ℕ} {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {ext : C}

/-- Every positive bond with unequal endpoint colors touches the support. -/
def IsContourColoring (n : ℕ) (u : FiniteColoring d ext) : Prop :=
  ∃ S : Finset (LatticePoint d), S.card ≤ n ∧ AnchoredSupport S ∧
    ((latticeGraph d).induce (S : Set _)).Connected ∧
    ∀ e ∈ discordantBonds u, e.1 ∈ S ∨ bondTip e ∈ S

omit [Fintype C] [Nonempty C] [DecidableEq C] in
theorem decoratedFaceCode_card (u : FiniteColoring d ext) :
    (decoratedFaceCode u).card = (discordantBonds u).card := by
  classical
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ha' := ((decoratedFaces_finite u).mem_toFinset.mp ha).2
  have hb' := ((decoratedFaces_finite u).mem_toFinset.mp hb).2
  exact Prod.ext hab (by rw [ha', hb', hab])

theorem contour_projection_face_budget (u : FiniteColoring d ext) (hu : IsContourColoring n u)
    (hs : 0 < s) :
    ((decoratedFaceCode (projectedMap u s hs)).card : ℝ) * (s : ℝ)^(d-1) ≤
      8 * (Fintype.card C : ℝ) * d^2 * n := by
  obtain ⟨S, hcard, _, _, ht⟩ := hu
  rw [decoratedFaceCode_card]
  have hp := (supported_boundary_count u S ht).trans (Nat.mul_le_mul_left _ hcard)
  calc
    _ ≤ _ := projected_boundary_bound u hs
    _ ≤ 4 * (Fintype.card C : ℝ) * d * (2*d*n) := by gcongr; exact_mod_cast hp
    _ = _ := by ring

theorem contour_projection_tour (u : FiniteColoring d ext) (hu : IsContourColoring n u)
    (hs : 0 < s) :
    let f := decoratedFaceCode (projectedMap u s hs)
    ∃ v : FaceEnumeration d f.card C, Set.range v = decoratedFaces (projectedMap u s hs).val ∧
      faceTourLength v ≤ 4*d*f.card + 3*n/s := by
  classical
  obtain ⟨S, hn, ha, hc, ht⟩ := hu
  obtain ⟨_, _, p, hvis, hlen⟩ := exists_anchored_lattice_tour S hc ha
  let F := decoratedFaceCode (projectedMap u s hs)
  have hanchor (f : ↥F) : ∃ z ∈ S,
      latticeL1 (scaleLatticePoint s f.val.1.1) z ≤ 2*d*s := by
    have hf : f.val.1 ∈ discordantBonds (projectedMap u s hs) :=
      Finset.mem_image.mpr ⟨f.val, f.property, rfl⟩
    obtain ⟨z, hz, hcoord⟩ := exists_face_anchor u hs S ht _ hf
    refine ⟨z, hz, ?_⟩
    rw [latticeL1_comm]
    calc
      latticeL1 z (scaleLatticePoint s f.val.1.1) ≤ ∑ _ : Fin d, 2*s :=
        Finset.sum_le_sum (fun i _ => hcoord i)
      _ = _ := by simp; ring
  choose a ha hclose using hanchor
  obtain ⟨v, he, _, hl⟩ := exists_face_enumeration_of_walk_anchors F p hs
    (hlen.trans (Nat.mul_le_mul_left _ hn)) a (fun f => hvis _ (ha f)) hclose
  exact ⟨v, he.trans (coe_decoratedFaceCode _), hl⟩

/-- The number of distinct projected maps in any finite subfamily. Keeping all
possible face counts, including zero, pays one extra dimension-dependent constant. -/
theorem contour_projection_entropy (hd : 2 ≤ d) (hs : 0 < s) (hC : Fintype.card C = 8)
    (family : Finset (FiniteColoring d ext))
    (hfamily : ∀ v ∈ family, ∃ u, IsContourColoring n u ∧ projectedMap u s hs = v) :
    (family.card : ℝ) ≤ Real.exp
      ((codeEntropyConstant d (64*d^2)+64*d^2) * (n/(s:ℝ)^(d-1)) * (1+Real.log s)) := by
  classical
  let Q := 64*d^2*n / s^(d-1)
  let T (q : ℕ) := 4*d*q + 3*n/s
  let count (v : FiniteColoring d ext) := (decoratedFaceCode v).card
  have hden : 0 < s^(d-1) := pow_pos hs _
  have hm (v) (hv : v ∈ family) : count v ≤ Q := by
    obtain ⟨u, hu, rfl⟩ := hfamily v hv
    apply (Nat.le_div_iff_mul_le hden).mpr
    have h := contour_projection_face_budget u hu hs
    rw [hC] at h
    have : ((count (projectedMap u s hs) : ℕ) : ℝ) * (s : ℝ)^(d-1) ≤ 64*d^2*n := by
      dsimp [count]; norm_num at h; linarith
    exact_mod_cast this
  have hQ : (Q:ℝ) ≤ (64*(d:ℝ)^2) * (n/(s:ℝ)^(d-1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (64*d^2*n) (s^(d-1))
  have hT (q : ℕ) (_ : q ≤ Q) : (T q:ℝ) ≤ 4*d*q+3*n/s := by
    unfold T
    push_cast
    gcongr
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (3*n) s
  have hfib (q : ℕ) : (family.filter (fun v => count v = q)).card ≤ fixedCodeCount d q (T q) := by
    have hh := card_coloring_family_le_of_face_tours (C := C) (by omega : 0 < d)
      (family.filter (fun v => count v = q)) q (T q)
    rw [hC] at hh
    apply hh
    intro v hv
    obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
    obtain ⟨u,hu,rfl⟩ := hfamily _ hv
    subst q
    exact contour_projection_tour u hu hs
  have hmap : family.toSet.MapsTo count (Finset.range (Q+1)) :=
    fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (hm v hv))
  calc
    _ = ∑ q ∈ Finset.range (Q+1), ((family.filter (fun v => count v = q)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ q ∈ Finset.range (Q+1), (fixedCodeCount d q (T q) : ℝ) :=
      Finset.sum_le_sum (fun q _ => by exact_mod_cast hfib q)
    _ ≤ _ := codeCount_sum_le_exp T hd (by positivity) (by positivity)
      (by exact_mod_cast hs : (1:ℝ) ≤ s) hQ hT

end RFHeisenberg.Chaining
