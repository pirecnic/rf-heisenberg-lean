import RFHeisenberg.PhysicalWrongAxisCluster
import RFHeisenberg.PhysicalSurgeryGain

/-! Exclusion of an observed seed or nonzero physical axis by the mark sum or
the all-sizes event for the actual optimized energy at the observed block. -/

namespace RFHeisenberg.Collar
open Seed Chaining
noncomputable section
variable {d N w : ℕ}

/-- Maximum cardinality per seed of the tubes surrounding the selected spanning set. -/
def seedTubeFactor (d k : ℕ) := (200*d+1)*(k+1)*(2*k+1)^d

private theorem tube_size (I P : Finset (Cell d)) {k m l : ℕ} (hl : l≤k)
    (hsize : P.card≤(200*d+1)*(k+1)*m) : (tube I P l).card≤seedTubeFactor d k*m := by
  calc
    _ ≤ P.card*(2*l+1)^d := card_tube_le I P l
    _ ≤ ((200*d+1)*(k+1)*m)*(2*k+1)^d :=
      Nat.mul_le_mul hsize (Nat.pow_le_pow_left (by omega) d)
    _ = _ := by unfold seedTubeFactor; ring

/-- Physical energy difference paid on the near tube. This form permits
endpoint primitives and face currents to be reassigned across block boundaries
before canceling the far blocks. Both configurations use the same mark sum. -/
def trialNearBounds (hw : 0<w) (hN : w≤N) (a b : Config d N) (J μ t δ : ℝ) (r : ℕ)
    (g g' : Field d N) (c C W : ℝ) (Z : Cell d → ℝ) (B : Finset (Cell d)) : Prop :=
  c*(∑ v ∈ B, rectCost a hw hN v)-C*(∑ v ∈ B, rectCost b hw hN v)-4*W*(∑ v ∈ B, Z v) ≤
    (hamiltonian J g (correctedConfig μ t δ r g a)-
      hamiltonian J g' (correctedConfig μ t δ r g' b))/J

private theorem strict_gain {J c M W Z Δ : ℝ} (hJ : 0<J) (hc : 0<c) (hM : 0<M)
    (hmark : W*Z ≤ c*M/32) (hgain : J*((c/2)*M-4*W*Z)≤Δ) :
    J*(c*M/4)<Δ := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left _ hJ) hgain
  nlinarith only [hmark,mul_pos hc hM]

/-- For sufficiently large widths the observed block determines a single seed
component, a connected spanning set and two anchored connected tubes. Either
the weighted mark sum on that precise outer tube exceeds its allowance, or
the actual optimized energy lies in the all-sizes event at the observed block. -/
theorem eventual_observed_surgery_exclusion (hd : 2≤d) (c C : ℝ) (hc : 0<c) (hC : 0≤C) :
    ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ} (hw : 2≤w) (hN : w≤N)
      (a : Config d N) (o : Wall.Cell d N w) (t : ℝ) (_ : 0<t)
      (_ : t≤axisThreshold d*(w:ℝ)^(d-2)) (J μ ε δ : ℝ) (_ : 0<J) (r : ℕ) (_ : r≤w)
      (g : Field d N) (W : ℝ) (Z : Cell d → ℝ),
    let hw' : 0<w := by omega
    let I := rectIndex d N w
    let k := shellLayers w
    let F := seedTubeFactor d k
    let Q := seedSet I (rectCost a hw' hN) t
    let x := blockIndex o
    x∈Q ∨ physicalAxes a hw' hN o≠0 →
    IsGroundState J g (correctedConfig μ ε δ r g a) →
    (∀ (P : Finset (Cell d)) (j : ℕ), P⊆I → ((latticeGraph d).induce (P:Set _)).Connected →
      enclosesSite P x → j+30≤k →
      let A := tube I P (j+8)
      let η := collarWeight (ownedSites (rectOwner hw' hN) A) w
      ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (b : Config d N),
        p∈fourWells → (∀ u, axis u∈fourWells) →
        (∀ u : (CoarseComplement A).ConnectedComponent, u.supp.Infinite → axis u=p) →
        (∀ z, η z=0 → extendLabel b z=p) →
        (∀ z, η z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
        trialNearBounds hw' hN a b J μ ε δ r g (rotatedField (componentRotation N w A p axis) g)
          c C W Z (tube I P (j+20))) →
    ∃ s : (Q:Set (Cell d)), let S := seedCluster k Q s
      enclosesSite S x ∧ ∃ (P : Finset (Cell d)) (i : ℕ), let j := 3+30*i
        let A := tube I P (j+8)
        let U := tube I P (j+20)
        S⊆P ∧ P⊆I ∧ ((latticeGraph d).induce (P:Set _)).Connected ∧ enclosesSite P x ∧
        P.card≤(200*d+1)*(k+1)*S.card ∧ j+30≤k ∧
        enclosesSite A x ∧ ((latticeGraph d).induce (A:Set _)).Connected ∧ A.card≤F*S.card ∧
        enclosesSite U x ∧ ((latticeGraph d).induce (U:Set _)).Connected ∧ U.card≤F*S.card ∧
        (c*((7:ℝ)⁻¹^d*(t*S.card))/32<W*(∑ v∈U, Z v) ∨
          g∈physicalAllSizesEvent Set.univ J (Wall.translatedCell hw' hN o) F
            (J*(c*((7:ℝ)⁻¹^d*t)/4))) := by
  obtain ⟨K,hK,H⟩ := eventual_wrong_axis_trial hd
  let σ := c/(2*(C+1)*K)
  have hσ : 0<σ := by dsimp [σ]; positivity
  have hpay : C*(K*σ)≤c/2 := by
    calc
      _ ≤ (C+1)*(K*σ) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK.le hσ.le)
      _ = _ := by dsimp [σ]; field_simp [hK.ne',show C+1≠0 by linarith]
  filter_upwards [H hσ] with w Htrial
  intro N hw hN a o t ht hthreshold J μ ε δ hJ r hr g W Z hw' I k F Q x hobs hground hnear
  obtain ⟨s,henc,P,hencP,hSP,hPI,hconn,hsize,i,hencU,hj,_,hlow,p,axis,b,hp,haxis,hext,hcore,htrace,htrial⟩ :=
    Htrial hw hN a t ht hthreshold o hobs
  let S := seedCluster k Q s
  let j := 3+30*i
  let A := tube I P (j+8)
  let U := tube I P (j+20)
  let g' := rotatedField (componentRotation N w A p axis) g
  have hs : s.val∈S := (seedCluster_properties k Q s).1
  have hSne : S.Nonempty := ⟨s.val,hs⟩
  have hPne : P.Nonempty := ⟨s.val,hSP hs⟩
  have hA := rectangular_tube_connected P hPI hconn (j+8)
  have hU := rectangular_tube_connected P hPI hconn (j+20)
  have hPA : P⊆A := fun v hv => mem_tube.mpr ⟨hPI hv,v,hv,(mem_cube ..).2 (fun _ => by omega)⟩
  have hencA := enclosesSite_mono hPA hencP
  change j+30≤k at hj
  have hsizeA : A.card≤F*S.card := tube_size I P (by omega : j+8≤k) hsize
  have hsizeU : U.card≤F*S.card := tube_size I P (by omega : j+20≤k) hsize
  refine ⟨s,henc,P,i,hSP,hPI,hconn,hencP,hsize,hj,hencA,hA,hsizeA,hencU,hU,hsizeU,?_⟩
  let M := (7:ℝ)⁻¹^d*(t*S.card)
  have hS : 0<(S.card:ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hM : 0<M := by dsimp only [M]; positivity
  by_cases hmark : c*M/32<W*(∑ v∈U, Z v)
  · exact Or.inl hmark
  right
  have hledger := hnear P j hPI hconn hencP hj p axis b hp haxis hext hcore htrace
  let E := ∑ v∈tube I P j, rectCost a hw' hN v
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ => labelCost_nonneg ..)
  have hEU : E≤∑ v∈U, rectCost a hw' hN v := Finset.sum_le_sum_of_subset_of_nonneg
    (tube_mono I P (by omega : j≤j+20)) (fun _ _ _ => labelCost_nonneg ..)
  have hgain := surgery_ground_gain hJ g g' (correctedConfig μ ε δ r g a)
    (correctedConfig μ ε δ r g' b) hground hc.le hlow
    ((mul_le_mul_of_nonneg_left htrial hC).trans (by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hpay hE))
    ((sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left hEU hc.le) _) _).trans hledger)
  apply physical_rotation_bad_event hd hw' hN o A hA hencA p axis hext Set.univ J _ g F S.card hSne.card_pos hsizeA
  convert strict_gain hJ hc hM (le_of_not_gt hmark) hgain using 1
  dsimp only [M]
  ring

end
end RFHeisenberg.Collar
