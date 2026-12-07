import RFHeisenberg.SeedSpanningPath
import RFHeisenberg.IsolatedClusterCollar

/-! The cheap-ring trial for an actual connected component of physical seeds. -/
namespace RFHeisenberg.Collar
open Chaining Seed SimpleGraph
noncomputable section
variable {d : ℕ}

/-- Seeds reached from a chosen seed by steps of the manuscript's coarse radius. -/
def seedCluster (k : ℕ) (Q : Finset (Cell d)) (s : (Q:Set (Cell d))) : Finset (Cell d) :=
  open Classical in Q.filter fun v => ∃ hv : v∈Q,
    ((seedRangeGraph d k).induce (Q:Set (Cell d))).connectedComponentMk ⟨v,hv⟩ =
    ((seedRangeGraph d k).induce (Q:Set (Cell d))).connectedComponentMk s

theorem seedCluster_properties (k : ℕ) (Q : Finset (Cell d)) (s : (Q:Set (Cell d))) :
    let S := seedCluster k Q s
    s.val∈S ∧ S⊆Q ∧ ((seedRangeGraph d k).induce (S:Set _)).Connected ∧
      ∀ u∈S, ∀ v∈Q, v∈cube u (100*k+100) → v∈S := by
  classical
  intro S
  let G := (seedRangeGraph d k).induce (Q:Set (Cell d))
  let c := G.connectedComponentMk s
  have hm (x : Cell d) : x∈S ↔ ∃ hx : x∈Q, G.connectedComponentMk ⟨x,hx⟩=c := by
    change x∈seedCluster k Q s ↔ _
    simp only [seedCluster,Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨h.choose,h⟩⟩
  have hself := (hm _).2 ⟨s.property,rfl⟩
  let m : c.toSimpleGraph →g (seedRangeGraph d k).induce (S:Set (Cell d)) :=
    { toFun := fun z => ⟨z.val.val,(hm _).2 ⟨z.val.property,z.property⟩⟩, map_rel' := fun h => h }
  refine ⟨hself,fun x hx => ((hm x).1 hx).choose,
    { preconnected := ?_, nonempty := ⟨⟨s.val,hself⟩⟩ },?_⟩
  · rintro ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨huQ,huc⟩ := (hm u).1 hu
    obtain ⟨hvQ,hvc⟩ := (hm v).1 hv
    exact (c.reachable_toSimpleGraph (u:=⟨u,huQ⟩) (v:=⟨v,hvQ⟩) huc hvc).map m
  · intro u hu v hv hnear
    by_cases he : u=v
    · exact he ▸ hu
    obtain ⟨huQ,huc⟩ := (hm u).1 hu
    have ha : G.Adj ⟨u,huQ⟩ ⟨v,hv⟩ := ⟨he,hnear⟩
    exact (hm v).2 ⟨hv,(ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm.trans huc⟩

/-- The ring and physical trial are constructed from just a seed and its threshold.
Both the original and trial energies are evaluated with their physical rectangular owners. -/
theorem eventual_seed_component_trial (hd : 2≤d) :
    ∃ K : ℝ, 0<K ∧ ∀ {σ : ℝ}, 0<σ → ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ}
      (hw : 2≤w) (hN : w≤N) (a : Config d N) (t : ℝ),
    let I := rectIndex d N w
    let D := fun z : Config d N => rectCost z (by omega : 0<w) hN
    let k := shellLayers w
    let Q := seedSet I (D a) t
    0<t → t≤axisThreshold d*(w:ℝ)^(d-2) → 3≤k → ∀ s : (Q:Set (Cell d)),
    let S := seedCluster k Q s
    ∃ P : Finset (Cell d), S⊆P ∧ P⊆I ∧ ((latticeGraph d).induce (P:Set _)).Connected ∧
      P.card≤(200*d+1)*(k+1)*S.card ∧
      ∃ i : ℕ, let j := 3+30*i
        let A := tube I P (j+8)
        let η := collarWeight (ownedSites (rectOwner (by omega : 0<w) hN) A) w
        let E := fun l => ∑ c∈tube I P l, D a c
        j+30≤k ∧ E (j+30)-E j≤σ/(1+Real.log w)*E j ∧ (7:ℝ)⁻¹^d*(t*S.card)≤E j ∧
        ∃ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (b : Config d N),
          p∈fourWells ∧ (∀ c, axis c∈fourWells) ∧
          (∀ c : (CoarseComplement A).ConnectedComponent, c.supp.Infinite → axis c=p) ∧
          (∀ z, η z=0 → extendLabel b z=p) ∧
          (∀ z, η z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) ∧
          (∑ c∈tube I P (j+20), D b c) ≤ K*σ*E j := by
  obtain ⟨K,hK,h⟩ := eventual_isolated_cluster_trial hd (200*d+1)
  refine ⟨K,hK,?_⟩
  intro σ hσ
  filter_upwards [h hσ] with w hwTrial
  intro N hw hN a t I D k Q ht ht' hk s S
  obtain ⟨hs,hSQ,hconn,hclosed⟩ := seedCluster_properties k Q s
  have hI : S⊆I := fun v hv => (Finset.mem_filter.mp (hSQ hv)).1
  obtain ⟨P,hSP,hPI,hP,hcard,hnear⟩ := exists_seed_spanning_path k S hI hconn
  obtain ⟨i,hj,hcheap,htrial⟩ := hwTrial hw hN a P S t ht ht' hk hPI hP ⟨s.val,hs⟩ hcard hSQ hSP hnear hclosed
  have hD (x : Cell d) : 0≤D a x := labelCost_nonneg ..
  have hlow := seed_lower_budget I P S (D a) t (fun x _ => hD x) hSQ hSP
  refine ⟨P,hSP,hPI,hP,hcard,i,hj,hcheap,hlow.trans ?_,htrial⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (tube_mono I P (by omega : 3≤3+30*i))
    (fun x _ _ => hD x)

end
end RFHeisenberg.Collar
