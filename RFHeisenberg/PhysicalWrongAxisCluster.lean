import RFHeisenberg.WrongAxisCluster

/-! Observed physical blocks, their enclosing seed components, and the associated collar trials. -/

namespace RFHeisenberg.Collar
open Chaining Seed SimpleGraph
noncomputable section
variable {d N w : ℕ}

/-- A single global choice of physical quarter-turn axes with the rectangular error
bound used to decide whether a physical block has a nonzero axis. -/
def physicalAxes (a : Config d N) (hw : 0<w) (hN : w≤N) (b : Wall.Cell d N w) : Real.Angle :=
  (exists_rectangular_block_axis a hw hN b).choose

theorem physicalAxes_spec (a : Config d N) (hw : 0<w) (hN : w≤N) (b : Wall.Cell d N w) :
    physicalAxes a hw hN b∈fourWells ∧
    (w:ℝ)⁻¹^2*(∑ z : Wall.Shape b, dist (a (Wall.embed b z)) (physicalAxes a hw hN b)^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex b) :=
  (exists_rectangular_block_axis a hw hN b).choose_spec

/-- The global extension by the exterior pin has equal labels on every touching
pair that avoids the actual physical seed set. -/
theorem physical_good_axes_agree (hd : 2≤d) (a : Config d N) (hw : 0<w) (hN : w≤N)
    (axes : Wall.Cell d N w → Real.Angle) (haxes : ∀ b, axes b∈fourWells)
    (hcost : ∀ b, (w:ℝ)⁻¹^2*(∑ z : Wall.Shape b, dist (a (Wall.embed b z)) (axes b)^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex b)) (t : ℝ)
    (ht : t≤axisThreshold d*(w:ℝ)^(d-2)) {u v : Cell d} (huv : v∈cube u 1) :
    let Q := seedSet (rectIndex d N w) (rectCost a hw hN) t
    u∉Q → v∉Q → coarseAxis axes u=coarseAxis axes v := by
  intro Q hqu hqv
  let I := rectIndex d N w
  have small (x : Cell d) (hx : x∈I) (hn : x∉Q) :
      seedCost I (rectCost a hw hN) x < axisThreshold d*(w:ℝ)^(d-2) :=
    (lt_of_not_ge (fun hh => hn (Finset.mem_filter.mpr ⟨hx,hh⟩))).trans_le ht
  by_cases hu : u∈I
  · obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hu
    change blockIndex b=u at hb
    by_cases hv : v∈I
    · obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hv
      change blockIndex c=v at hc
      rw [← hb,← hc,coarseAxis_at,coarseAxis_at]
      exact actual_touching_axes_at hd a hw hN axes haxes hcost b c
        (by simpa only [hb,hc] using huv) (hb ▸ small u hu hqu)
    · rw [← hb,coarseAxis_at,coarseAxis_out axes hv]
      exact actual_exterior_contact_axis_zero hd a hw hN b v hv (hb ▸ huv)
        (haxes b) (hcost b) (hb ▸ small u hu hqu)
  · by_cases hv : v∈I
    · obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hv
      change blockIndex c=v at hc
      rw [← hc,coarseAxis_at,coarseAxis_out axes hu]
      exact (actual_exterior_contact_axis_zero hd a hw hN c u hu
        (hc ▸ (cube_symm u v 1).1 huv) (haxes c) (hcost c) (hc ▸ small v hv hqv)).symm
    · rw [coarseAxis_out axes hu,coarseAxis_out axes hv]

private theorem adjacent_in_cube {x y : Cell d} (h : (latticeGraph d).Adj x y) : y∈cube x 1 := by
  apply (mem_cube ..).2
  intro i
  obtain ⟨k,h|h⟩ := h <;> have he := congrFun h i
  · change y i=x i+(if i=k then 1 else 0) at he
    split at he <;> omega
  · change x i=y i+(if i=k then 1 else 0) at he
    split at he <;> omega

/-- A seed block or an observed nonzero selected axis produces an actual long-range
seed component which contains the block or separates it from infinity. -/
theorem physical_wrong_axis_cluster (hd : 2≤d) (a : Config d N) (hw : 0<w) (hN : w≤N)
    (axes : Wall.Cell d N w → Real.Angle) (haxes : ∀ b, axes b∈fourWells)
    (hcost : ∀ b, (w:ℝ)⁻¹^2*(∑ z : Wall.Shape b, dist (a (Wall.embed b z)) (axes b)^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex b)) (t : ℝ)
    (ht : t≤axisThreshold d*(w:ℝ)^(d-2)) (b : Wall.Cell d N w) (k : ℕ) :
    let Q := seedSet (rectIndex d N w) (rectCost a hw hN) t
    blockIndex b∈Q ∨ axes b≠0 → ∃ s : (Q:Set (Cell d)), enclosesSite (seedCluster k Q s) (blockIndex b) := by
  intro Q hobs
  apply wrong_label_seed_cluster 0 hd (rectIndex d N w) Q (coarseAxis axes)
    (fun _ hv => coarseAxis_out axes hv)
    (fun _ _ h => physical_good_axes_agree hd a hw hN axes haxes hcost t ht (adjacent_in_cube h))
  simpa only [coarseAxis_at] using hobs

/-- At sufficiently large widths, observing a seed or a wrong selected axis produces
the enclosing component, its connected spanning set, the outer tube and the actual
cheap-ring trial, with the observation enclosed at each stage. -/
theorem eventual_wrong_axis_trial (hd : 2≤d) :
    ∃ K : ℝ, 0<K ∧ ∀ {σ : ℝ}, 0<σ → ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ}
      (hw : 2≤w) (hN : w≤N) (a : Config d N) (t : ℝ),
    let I := rectIndex d N w
    let D := fun z : Config d N => rectCost z (by omega : 0<w) hN
    let k := shellLayers w
    let Q := seedSet I (D a) t
    0<t → t≤axisThreshold d*(w:ℝ)^(d-2) → ∀ b : Wall.Cell d N w,
    let x := blockIndex b
    x∈Q ∨ physicalAxes a (by omega : 0<w) hN b≠0 →
    ∃ s : (Q:Set (Cell d)), let S := seedCluster k Q s
      enclosesSite S x ∧ ∃ P : Finset (Cell d),
        enclosesSite P x ∧ S⊆P ∧ P⊆I ∧ ((latticeGraph d).induce (P:Set _)).Connected ∧
        P.card≤(200*d+1)*(k+1)*S.card ∧
        ∃ i : ℕ, let j := 3+30*i
          let A := tube I P (j+8)
          let U := tube I P (j+20)
          let η := collarWeight (ownedSites (rectOwner (by omega : 0<w) hN) A) w
          let E := fun l => ∑ c∈tube I P l, D a c
          enclosesSite U x ∧ j+30≤k ∧ E (j+30)-E j≤σ/(1+Real.log w)*E j ∧
          (7:ℝ)⁻¹^d*(t*S.card)≤E j ∧
          ∃ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (Y : Config d N),
            p∈fourWells ∧ (∀ c, axis c∈fourWells) ∧
            (∀ c : (CoarseComplement A).ConnectedComponent, c.supp.Infinite → axis c=p) ∧
            (∀ z, η z=0 → extendLabel Y z=p) ∧
            (∀ z, η z=1 → extendLabel Y z=extendLabel a z+componentRotation N w A p axis z) ∧
            (∑ c∈U, D Y c) ≤ K*σ*E j := by
  obtain ⟨K,hK,H⟩ := eventual_seed_component_trial hd
  refine ⟨K,hK,?_⟩
  intro σ hσ
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [H hσ,hlog] with w hwTrial hwlog
  intro N hw hN a t I D k Q ht ht' b x hobs
  have hk : 3≤k := by
    change 2≤Real.log (w:ℝ) at hwlog
    have hh := Nat.le_ceil ((1+Real.log (w:ℝ))^2)
    change _ ≤ (k:ℝ) at hh
    exact_mod_cast (by nlinarith only [hh,hwlog,sq_nonneg (Real.log (w:ℝ))] : (3:ℝ)≤k)
  have hw' : 0<w := by omega
  obtain ⟨s,hs⟩ := physical_wrong_axis_cluster hd a hw' hN (physicalAxes a hw' hN)
    (fun b => (physicalAxes_spec a hw' hN b).1) (fun b => (physicalAxes_spec a hw' hN b).2)
    t ht' b k hobs
  obtain ⟨P,hSP,hPI,hconn,hsize,i,hj,hcheap,hlow,htrial⟩ := hwTrial hw hN a t ht ht' hk s
  let j := 3+30*i
  have hPU : P⊆tube I P (j+20) := fun z hz =>
    mem_tube.mpr ⟨hPI hz,z,hz,(mem_cube ..).2 (fun _ => by omega)⟩
  have heP := enclosesSite_mono hSP hs
  exact ⟨s,hs,P,heP,hSP,hPI,hconn,hsize,i,enclosesSite_mono hPU heP,hj,hcheap,hlow,htrial⟩

end
end RFHeisenberg.Collar
