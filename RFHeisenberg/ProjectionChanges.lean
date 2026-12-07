import RFHeisenberg.ContourGeometry

/-! # Counting sites changed by modal projection (F.3)

Local rectangle mismatches are charged to internal positive bonds. Since
each starting site has exactly one owner cube, the charges from distinct
cubes are disjoint. The support of the fine coloring may enclose holes.
-/

namespace RFHeisenberg.Block
open scoped BigOperators
variable {d s : ℕ} {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {ext : C}

/-- Euclidean remainder in a lattice cell, including negative sites. -/
def cellRemainder (hs : 0 < s) (z : Grid d) : Cube d s := fun i =>
  ⟨(z i % (s : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos (z i) (by exact_mod_cast hs : 0 < (s : ℤ))
    omega⟩

theorem placed_owner_remainder (hs : 0 < s) (z : Grid d) :
    placed (w := fun _ => s) s (ownerCell s z) (cellRemainder hs z) = z := by
  funext i
  change (s : ℤ)*(z i / s) + ((z i % s).toNat : ℤ) = z i
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hs.ne'))]
  exact Int.mul_ediv_add_emod _ _

noncomputable def cubeBadCoords (u : Grid d → C) (s : ℕ) (b : Grid d) : Finset (Cube d s) :=
  Finset.univ.filter (fun x => cubeColor u s b x ≠ projectedColor u s b)

def cubeChangeEdges (u : Grid d → C) (s : ℕ) (b : Grid d) : Finset (LatticeBond d) :=
  (Finset.univ.filter (changedInRect (cubeColor u s b))).map (bondChart s b)

omit [Fintype C] [Nonempty C] in
private theorem bad_count_eq {α : Type*} [Fintype α] (f : α → C) (a : C) :
    ((Finset.univ.filter (fun x => f x ≠ a)).card : ℝ) = ∑ x, mismatch (f x) a := by
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = a <;> simp [mismatch,h]

private theorem mode_minimizes {α : Type*} [Fintype α] (f : α → C) (a : C) :
    (∑ x, mismatch (f x) (modalLabel f)) ≤ ∑ x, mismatch (f x) a := by
  rw [← bad_count_eq, ← bad_count_eq]
  exact_mod_cast (show (Finset.univ.filter (fun x => f x ≠ modalLabel f)).card ≤
      (Finset.univ.filter (fun x => f x ≠ a)).card by
    have hm := modalLabel_max f a
    unfold frequency at hm
    have h₁ := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
      (p := fun x => f x = a)
    have h₂ := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
      (p := fun x => f x = modalLabel f)
    change _ + (Finset.univ.filter (fun x => f x ≠ a)).card = _ at h₁
    change _ + (Finset.univ.filter (fun x => f x ≠ modalLabel f)).card = _ at h₂
    omega)

theorem cube_projection_error (u : Grid d → C) (hs : 0 < s) (b : Grid d) :
    (cubeBadCoords u s b).card ≤ s*(cubeChangeEdges u s b).card := by
  letI : Nonempty (Rect (fun _ : Fin d => s)) := ⟨fun _ => ⟨0,hs⟩⟩
  let f := cubeColor u s b
  have h := majority_error_le f (modalLabel f) (fun y => mode_minimizes f (f y)) s (fun _ => le_rfl)
  have hedges : ((cubeChangeEdges u s b).card : ℝ) = ∑ j, ∑ x, discordantEdge f j x := by
    rw [cubeChangeEdges, Finset.card_map, Finset.natCast_card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    simp [f, discordantEdge, mismatch, changedInRect, ite_not]
  rw [← hedges, ← bad_count_eq] at h
  exact_mod_cast h

omit [Fintype C] [Nonempty C] in
theorem cubeChangeEdges_spec (u : FiniteColoring d ext) (hs : 0 < s)
    (b : Grid d) (e : LatticeBond d) (he : e ∈ cubeChangeEdges u.val s b) :
    e ∈ discordantBonds u ∧ ownerCell s e.1 = b := by
  obtain ⟨⟨j,x⟩,hm,rfl⟩ := Finset.mem_map.mp he
  have hc := (Finset.mem_filter.mp hm).2
  have hinside : (x j).val + 1 < s := by
    by_contra h
    apply hc
    simp only [next,dif_neg h,Function.update_eq_self]
  refine ⟨(mem_discordantBonds _ _).mpr ?_,owner_cube hs b x⟩
  have htip : bondTip (placed (w := fun _ => s) s b x,j) =
      placed s b (Function.update x j (next (x j))) := by
    funext k
    by_cases h : k = j
    · subst k
      simp [placed, bondTip_apply, next, hinside]
      ring
    · simp [placed,bondTip_apply,h]
  change u.val (placed (w := fun _ => s) s b x) ≠ u.val (bondTip (placed s b x,j))
  rw [htip]
  exact hc

private noncomputable def badSitesInCube (u : Grid d → C) (s : ℕ) (b : Grid d) : Finset (Grid d) := by
  classical
  exact (cubeBadCoords u s b).image (placed (w := fun _ => s) s b)

/-- Sufficient cells are the owners of fine positive changes. The definition
therefore directly supplies a finite error set on the entire integer lattice. -/
noncomputable def projectionErrorSites (u : FiniteColoring d ext) (s : ℕ) : Finset (Grid d) := by
  classical
  exact ((discordantBonds u).image (fun e => ownerCell s e.1)).biUnion (badSitesInCube u.val s)

theorem mem_projectionErrorSites (u : FiniteColoring d ext) (hs : 0 < s) (z : Grid d) :
    z ∈ projectionErrorSites u s ↔ u.val z ≠ projectedColor u.val s (ownerCell s z) := by
  classical
  constructor
  · intro hz
    obtain ⟨b,_,h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rw [owner_cube hs b x]
    exact (Finset.mem_filter.mp hx).2
  · intro hz
    let b := ownerCell s z
    let x := cellRemainder hs z
    have hplaced : placed (w := fun _ => s) s b x = z := placed_owner_remainder hs z
    have hx : x ∈ cubeBadCoords u.val s b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change u.val (placed (w := fun _ => s) s b x) ≠ _
      rwa [hplaced]⟩
    have hc := cube_projection_error u.val hs b
    have hn : (cubeChangeEdges u.val s b).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, mul_zero] at hc
      exact (Nat.not_lt_of_ge hc) (Finset.card_pos.mpr ⟨x,hx⟩)
    obtain ⟨e,he⟩ := hn
    have hspec := cubeChangeEdges_spec u hs b e he
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_image.mpr ⟨e,hspec.1,hspec.2⟩,
      Finset.mem_image.mpr ⟨x,hx,hplaced⟩⟩

/-- The full lattice error bound (F.3), with constant one. -/
theorem projectionErrorSites_card (u : FiniteColoring d ext) (hs : 0 < s) :
    (projectionErrorSites u s).card ≤ s*(discordantBonds u).card := by
  classical
  let E := discordantBonds u
  let B := E.image (fun e => ownerCell s e.1)
  have hlocal (b : Grid d) :
      (badSitesInCube u.val s b).card ≤ s*(E.filter (fun e => ownerCell s e.1 = b)).card := by
    refine (Finset.card_image_le (f := placed (w := fun _ => s) s b) (s := cubeBadCoords u.val s b)).trans ?_
    refine (cube_projection_error u.val hs b).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro e he
    exact Finset.mem_filter.mpr (cubeChangeEdges_spec u hs b e he)
  calc
    _ ≤ ∑ b ∈ B, (badSitesInCube u.val s b).card := Finset.card_biUnion_le
    _ ≤ ∑ b ∈ B, s*(E.filter (fun e => ownerCell s e.1 = b)).card :=
      Finset.sum_le_sum (fun b _ => hlocal b)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_image]

/-- Consecutive dyadic projections, evaluated at fine sites, disagree only
where at least one projection differs from the original coloring. -/
noncomputable def dyadicDisagreement (u : FiniteColoring d ext) (s : ℕ) : Finset (Grid d) := by
  classical
  exact ((projectionErrorSites u s) ∪ (projectionErrorSites u (2*s))).filter
    (fun z => projectedColor u.val s (ownerCell s z) ≠ projectedColor u.val (2*s) (ownerCell (2*s) z))

theorem mem_dyadicDisagreement (u : FiniteColoring d ext) (hs : 0 < s) (z : Grid d) :
    z ∈ dyadicDisagreement u s ↔
      projectedColor u.val s (ownerCell s z) ≠ projectedColor u.val (2*s) (ownerCell (2*s) z) := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  by_cases h₁ : u.val z = projectedColor u.val s (ownerCell s z)
  · exact Finset.mem_union_right _ ((mem_projectionErrorSites u (by positivity : 0 < 2*s) z).mpr
      (fun hh => h (h₁.symm.trans hh)))
  · exact Finset.mem_union_left _ ((mem_projectionErrorSites u hs z).mpr h₁)

theorem dyadicDisagreement_card (u : FiniteColoring d ext) (hs : 0 < s) :
    (dyadicDisagreement u s).card ≤ 3*s*(discordantBonds u).card := by
  classical
  have hc := (Finset.card_le_card (Finset.filter_subset _ _ :
    dyadicDisagreement u s ⊆ projectionErrorSites u s ∪ projectionErrorSites u (2*s))).trans
      (Finset.card_union_le ..)
  change (dyadicDisagreement u s).card ≤
    (projectionErrorSites u s).card + (projectionErrorSites u (2*s)).card at hc
  have h₁ := projectionErrorSites_card u hs
  have h₂ := projectionErrorSites_card u (by positivity : 0 < 2*s)
  nlinarith only [hc,h₁,h₂]

/-- Restrict the adjacent-scale disagreement to any microscopic observation
box. Several microscopic sites may share one coarse cell. Only the upper
bound on occupancy enters the estimate. -/
theorem microscopic_dyadic_disagreement_card {ι : Type*} [Fintype ι]
    (u : FiniteColoring d ext) (hs : 0 < s) (cell : ι → Grid d) (m : ℕ)
    (hocc : ∀ z : Grid d, (Finset.univ.filter (fun i : ι => cell i = z)).card ≤ m) :
    (Finset.univ.filter (fun i : ι =>
      projectedColor u.val s (ownerCell s (cell i)) ≠
        projectedColor u.val (2*s) (ownerCell (2*s) (cell i)))).card ≤
      m*(3*s*(discordantBonds u).card) := by
  classical
  let I := Finset.univ.filter (fun i : ι =>
    projectedColor u.val s (ownerCell s (cell i)) ≠
      projectedColor u.val (2*s) (ownerCell (2*s) (cell i)))
  let B := dyadicDisagreement u s
  have mapIn : I.toSet.MapsTo cell B := fun i hi =>
    (mem_dyadicDisagreement u hs (cell i)).mpr (Finset.mem_filter.mp hi).2
  change I.card ≤ _
  calc
    _ = ∑ z ∈ B, (I.filter (fun i => cell i = z)).card :=
      Finset.card_eq_sum_card_fiberwise mapIn
    _ ≤ ∑ _z ∈ B, m := by
      apply Finset.sum_le_sum
      intro z _
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))).trans (hocc z)
    _ = m*B.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left m (dyadicDisagreement_card u hs)

end RFHeisenberg.Block
