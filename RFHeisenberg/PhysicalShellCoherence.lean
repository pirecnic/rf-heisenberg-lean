import RFHeisenberg.LatticeThickSide
import RFHeisenberg.ActualBoundaryAxes
import RFHeisenberg.RectangularCoreConnected
import RFHeisenberg.CollarCoarseComponents

/-! The physical axes determine a common well on each complete six-layer hole side. -/
namespace RFHeisenberg.Collar
open Seed Chaining SimpleGraph
noncomputable section
variable {d N w : ℕ}

def coarseAxis (axes : Wall.Cell d N w → Real.Angle) (v : Cell d) : Real.Angle :=
  if h : ∃ t, blockIndex t=v then axes h.choose else 0

theorem coarseAxis_at (axes : Wall.Cell d N w → Real.Angle) (t : Wall.Cell d N w) :
    coarseAxis axes (blockIndex t)=axes t := by
  have h : ∃ b : Wall.Cell d N w, blockIndex b=blockIndex t := ⟨t,rfl⟩
  simp [coarseAxis,h,blockIndex_inj h.choose_spec]

theorem coarseAxis_out (axes : Wall.Cell d N w → Real.Angle) {v : Cell d}
    (h : v∉rectIndex d N w) : coarseAxis axes v=0 := by
  have hn : ¬∃ t : Wall.Cell d N w, blockIndex t=v := by
    rintro ⟨t,rfl⟩
    exact h (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  simp [coarseAxis,hn]

private theorem cube_tube_decompose {P : Finset (Cell d)} (hp : P⊆rectIndex d N w)
    {v : Cell d} {j : ℕ} (hv : v∈tube (rectIndex d N w) P (j+13)) :
    ∃ a∈tube (rectIndex d N w) P (j+8), v∈cube a 6 := by
  obtain ⟨hvi,p,hp',hvp⟩ := mem_tube.mp hv
  let a := fun i => max (p i-((j:ℤ)+8)) (min (p i+((j:ℤ)+8)) (v i))
  have bounds (i : Fin d) : min (p i) (v i)≤a i ∧ a i≤max (p i) (v i) := by
    dsimp [a]; omega
  have hc (i : Fin d) := (mem_cube ..).1 hvp i
  refine ⟨a,mem_tube.mpr ⟨(mem_rectIndex_iff ..).2 ?_,p,hp',(mem_cube ..).2 ?_⟩,(mem_cube ..).2 ?_⟩
  · intro i
    have := bounds i
    have := (mem_rectIndex_iff ..).1 (hp hp') i
    have := (mem_rectIndex_iff ..).1 hvi i
    omega
  · intro i; dsimp [a]; omega
  · intro i; have := hc i; dsimp [a]; push_cast at *; omega

private theorem const_of_walk {V M : Type*} {G : SimpleGraph V} (f : V → M)
    (hl : ∀ a b, G.Adj a b → f a=f b) {a b : V} (w : G.Walk a b) : f a=f b := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hl _ _ h).trans ih

/-- All sites of every shell component carry its selected physical axis or, outside
the rectangular domain, the physical pin value zero. -/
theorem exists_coherent_axes (hd : 2≤d) (a : Config d N) (hw : 0<w) (hN : w≤N)
    (P : Finset (Cell d)) (hp : P⊆rectIndex d N w)
    (hconn : ((latticeGraph d).induce (P:Set _)).Connected) (j : ℕ)
    (axes : Wall.Cell d N w → Real.Angle) (haxes : ∀ b, axes b∈fourWells)
    (hcost : ∀ b, (w:ℝ)⁻¹^2*(∑ x : Wall.Shape b, dist (a (Wall.embed b x)) (axes b)^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex b)) :
    let I := rectIndex d N w
    let A := tube I P (j+8)
    (∀ v∈tube I P (j+14) \ A, seedCost I (rectCost a hw hN) v < axisThreshold d*(w:ℝ)^(d-2)) →
    ∃ axis : (CoarseComplement A).ConnectedComponent → Real.Angle, (∀ c, axis c∈fourWells) ∧
      (∀ (v : Cell d) (hv : v∉A), v∉I → (∃ b∈A, v∈cube b 6) →
        axis ((CoarseComplement A).connectedComponentMk ⟨v,hv⟩)=0) ∧
      ∀ (t : Wall.Cell d N w) (ht : blockIndex t∉A), blockIndex t∈tube I P (j+13) →
        axis ((CoarseComplement A).connectedComponentMk ⟨blockIndex t,ht⟩)=axes t := by
  classical
  intro I A hgood
  have hA := rectangular_tube_connected P hp hconn (j+8)
  let D (c : (CoarseComplement A).ConnectedComponent) : Set (Cell d) :=
    thickSide (d:=d) (A : Set (Cell d)) c 6
  let pick := fun c : (CoarseComplement A).ConnectedComponent =>
    if h : (D c).Nonempty then coarseAxis axes h.choose else 0
  have hz : (0:Real.Angle) ∈ fourWells := ⟨0,by simp⟩
  have hwell (c) : pick c∈fourWells := by
    dsimp only [pick]; split
    · unfold coarseAxis
      split
      · exact haxes _
      · exact hz
    · exact hz
  have hsmall (c) (v : Cell d) (hv : v∈D c) (hin : v∈I) :
      seedCost I (rectCost a hw hN) v < axisThreshold d*(w:ℝ)^(d-2) := by
    obtain ⟨hs,b,hb,hnear⟩ := hv
    exact hgood v (Finset.mem_sdiff.mpr ⟨tube_near (r:=j+8) (t:=6) hb hin hnear,side_outside hs⟩)
  have nearby {x y : Cell d} (h : (starGraph d).Adj x y) : y∈cube x 1 := by
    apply (mem_cube ..).2
    intro i
    have := h.2 i
    omega
  have hloc (c) (u v : D c) (h : ((starGraph d).induce (D c)).Adj u v) :
      coarseAxis axes u.val=coarseAxis axes v.val := by
    have ht : (starGraph d).Adj u.val v.val := h
    by_cases hu : u.val∈I
    · obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hu
      change blockIndex b=u.val at hb
      by_cases hv : v.val∈I
      · obtain ⟨t,_,ht'⟩ := Finset.mem_image.mp hv
        change blockIndex t=v.val at ht'
        rw [← hb,← ht',coarseAxis_at,coarseAxis_at]
        exact actual_touching_axes_at hd a hw hN axes haxes hcost b t
          (by rw [hb,ht']; exact nearby ht) (hb ▸ hsmall c u.val u.property hu)
      · rw [← hb,coarseAxis_at,coarseAxis_out axes hv]
        exact actual_exterior_contact_axis_zero hd a hw hN b v.val hv
          (by rw [hb]; exact nearby ht) (haxes b) (hcost b) (hb ▸ hsmall c u.val u.property hu)
    · by_cases hv : v.val∈I
      · obtain ⟨t,_,ht'⟩ := Finset.mem_image.mp hv
        change blockIndex t=v.val at ht'
        rw [← ht',coarseAxis_at,coarseAxis_out axes hu]
        exact (actual_exterior_contact_axis_zero hd a hw hN t u.val hu
          (by rw [ht']; exact nearby ht.symm) (haxes t) (hcost t) (ht' ▸ hsmall c v.val v.property hv)).symm
      · rw [coarseAxis_out axes hu,coarseAxis_out axes hv]
  have hval (c) (v : Cell d) (hv : v∈D c) : pick c=coarseAxis axes v := by
    have hn : (D c).Nonempty := ⟨v,hv⟩
    change (if h : (D c).Nonempty then coarseAxis axes h.choose else 0)=_
    rw [dif_pos hn]
    obtain ⟨w⟩ := thick_side_preconnected (A:Set _) hA c 6 (by decide) ⟨hn.choose,hn.choose_spec⟩ ⟨v,hv⟩
    exact const_of_walk (fun x : D c => coarseAxis axes x.val) (hloc c) w
  refine ⟨pick,hwell,?_,?_⟩
  · intro v hv hvI hvA
    exact (hval _ v ⟨⟨hv,rfl⟩,hvA⟩).trans (coarseAxis_out axes hvI)
  · intro t ht h13
    exact (hval _ _ ⟨⟨ht,rfl⟩,cube_tube_decompose hp h13⟩).trans (coarseAxis_at axes t)

end
end RFHeisenberg.Collar
