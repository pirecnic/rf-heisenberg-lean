import RFHeisenberg.PhysicalShellCoherence
import RFHeisenberg.LatticeInfiniteComponent

/-! The physical four-well competitor on the annulus of an isolated seed cluster. -/
namespace RFHeisenberg.Collar
open Seed Chaining
noncomputable section

/-- (W.4) with the rotations on every actual hole and the trial constructed
from a connected coarse path. The isolation hypotheses involve only the
physical seed set, the prescribed cluster, and the path through it. -/
theorem isolated_cluster_collar_surgery {d : ℕ} (hd : 2≤d) :
    ∃ K : ℝ, 0<K ∧ ∀ {N w : ℕ} (hw : 2≤w) (hN : w≤N) (a : Config d N)
      (P S : Finset (Cell d)) (hp : P⊆rectIndex d N w)
      (hconn : ((latticeGraph d).induce (P:Set _)).Connected) (j k : ℕ) (t : ℝ),
    let I := rectIndex d N w
    let A := tube I P (j+8)
    let U := tube I P (j+20)
    let o := rectOwner (d:=d) (by omega : 0<w) hN
    let η := collarWeight (ownedSites o A) w
    let D := fun z : Config d N => rectCost z (by omega : 0<w) hN
    t ≤ axisThreshold d*(w:ℝ)^(d-2) → j+14≤k → S⊆P →
    (∀ p∈P, ∃ s∈S, p∈cube s (50*k+52)) →
    (∀ s∈S, ∀ z∈seedSet I (D a) t, z∈cube s (100*k+100) → z∈S) →
    ∃ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (b : Config d N),
      p∈fourWells ∧ (∀ c, axis c∈fourWells) ∧
      (∀ c : (CoarseComplement A).ConnectedComponent, c.supp.Infinite → axis c=p) ∧
      (∀ z, η z=0 → extendLabel b z=p) ∧
      (∀ z, η z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) ∧
      (∑ c∈U, D b c) ≤ K*(1+Real.log w)*
        ((∑ c∈tube I P (j+30), D a c)-∑ c∈tube I P j, D a c) := by
  classical
  obtain ⟨K,hK,h⟩ := coarse_component_collar_surgery d
  refine ⟨K,hK,?_⟩
  intro N w hw hN a P S hp hconn j k t I A U o η D ht hj hSP hnear hclosed
  obtain ⟨⟨v,hv⟩⟩ := hconn.nonempty
  have hP : P.Nonempty := ⟨v,hv⟩
  obtain ⟨axes,haxes,hcost,htrial⟩ := h hw hN a P hP hp j
  have hgood (x) (hx : x∈tube I P (j+14) \ A) :
      seedCost I (D a) x < axisThreshold d*(w:ℝ)^(d-2) := by
    obtain ⟨h14,hnA⟩ := Finset.mem_sdiff.mp hx
    apply lt_of_lt_of_le _ ht
    by_contra! hlarge
    have hIx := (mem_tube.mp h14).1
    have hxs := tube_seed_isolation I P S (D a) t k hnear hclosed
      ((tube_mono I P hj) h14) (Finset.mem_filter.mpr ⟨hIx,hlarge⟩)
    exact hnA (mem_tube.mpr ⟨hIx,x,hSP hxs,(mem_cube ..).2 (fun i => by omega)⟩)
  obtain ⟨axis,hax,hext,hphys⟩ := exists_coherent_axes hd a (by omega : 0<w) hN P hp hconn j
    axes haxes hcost hgood
  obtain ⟨exterior,_,hunique⟩ := existsUnique_infinite_lattice_component hd A
  let p := axis exterior
  have hi (c : (CoarseComplement A).ConnectedComponent) (hc : c.supp.Infinite) : axis c=p :=
    congrArg axis (hunique c hc)
  obtain ⟨b,hb₀,hb₁,hb⟩ := htrial p axis (hax exterior) hax hi hext hphys
  exact ⟨p,axis,b,hax exterior,hax,hi,hb₀,hb₁,hb⟩

/-- For sufficiently large physical widths the chosen seed ring and the physical trial
simultaneously satisfy the logarithmic shell estimate and the reduced energy budget. -/
theorem eventual_isolated_cluster_trial {d : ℕ} (hd : 2≤d) (L : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ {σ : ℝ}, 0<σ → ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ}
      (hw : 2≤w) (hN : w≤N) (a : Config d N) (P S : Finset (Cell d)) (t : ℝ),
    let I := rectIndex d N w
    let D := fun z : Config d N => rectCost z (by omega : 0<w) hN
    let E := fun j => ∑ c∈tube I P j, D a c
    let k := shellLayers w
    0<t → t≤axisThreshold d*(w:ℝ)^(d-2) → 3≤k → P⊆I →
    ((latticeGraph d).induce (P:Set _)).Connected → S.Nonempty →
    P.card≤L*(k+1)*S.card → S⊆seedSet I (D a) t → S⊆P →
    (∀ p∈P, ∃ s∈S, p∈cube s (50*k+52)) →
    (∀ s∈S, ∀ z∈seedSet I (D a) t, z∈cube s (100*k+100) → z∈S) →
    ∃ i : ℕ, let j := 3+30*i
      let A := tube I P (j+8)
      let η := collarWeight (ownedSites (rectOwner (by omega : 0<w) hN) A) w
      j+30≤k ∧ E (j+30)-E j≤σ/(1+Real.log w)*E j ∧
      ∃ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (b : Config d N),
        p∈fourWells ∧ (∀ c, axis c∈fourWells) ∧
        (∀ c : (CoarseComplement A).ConnectedComponent, c.supp.Infinite → axis c=p) ∧
        (∀ z, η z=0 → extendLabel b z=p) ∧
        (∀ z, η z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) ∧
        (∑ c∈tube I P (j+20), D b c) ≤ K*σ*E j := by
  obtain ⟨K,hK,htrial⟩ := isolated_cluster_collar_surgery hd
  refine ⟨K,hK,?_⟩
  intro σ hσ
  filter_upwards [eventual_label_cheap_ring d L hσ] with w hring
  intro N hw hN a P S t I D E k ht ht' hk hp hconn hS hcard hseed hSP hnear hclosed
  obtain ⟨i,hi,hcheap⟩ := hring a (rectOwner (by omega : 0<w) hN)
    (fun e => rectOwner (by omega : 0<w) hN e.1) I P S t ht hS hk hcard hseed hSP hnear hclosed
  let j := 3+30*i
  have hj : j+30≤k := hi
  change E (j+30)-E j≤σ/(1+Real.log w)*E j at hcheap
  obtain ⟨p,axis,b,hp',ha,hinf,h₀,h₁,hD⟩ := htrial hw hN a P S hp hconn j k t ht' (by omega) hSP hnear hclosed
  refine ⟨i,hj,hcheap,p,axis,b,hp',ha,hinf,h₀,h₁,hD.trans ?_⟩
  have hwR : (1:ℝ)≤w := by exact_mod_cast (show 1≤w by omega)
  have hl : 0<1+Real.log w := by linarith [Real.log_nonneg hwR]
  calc
    K*(1+Real.log w)*(E (j+30)-E j) ≤ K*(1+Real.log w)*(σ/(1+Real.log w)*E j) :=
      mul_le_mul_of_nonneg_left hcheap (mul_nonneg hK.le hl.le)
    _ = K*σ*E j := by field_simp

end
end RFHeisenberg.Collar
