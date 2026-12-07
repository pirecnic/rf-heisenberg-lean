import RFHeisenberg.NearSurgeryLedger
import RFHeisenberg.ObservedMarkRotation
import RFHeisenberg.ObservedBadProbability

/-! Actual physical local block inequalities imply the samplewise surgery
premise. The random mark need only be bounded on the two samples through its
finite envelope of signed blockwise axis permutations. -/
namespace RFHeisenberg.Collar
open Seed Chaining
noncomputable section
variable {d N w : ℕ}

private theorem rotated_square (ρ : Cell d → Real.Angle) (g : Field d N)
    (hg : ∀ x j, |g x j|≤1) (x : Site d N) (j : Fin 2) : |rotatedField ρ g x j|≤1 := by
  let e := (angleColor (ρ (KilledWalk.gridSite x))).1
  let fl := (angleColor (ρ (KilledWalk.gridSite x))).2
  change |signedAxisMap e fl (g x) j|≤1
  obtain ⟨i,rfl⟩ := e.surjective j
  unfold signedAxisMap
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  split <;> simpa using hg x i

/-- The finite wall-cell owner and its integer lattice index select the
same physical sites, live edges, and baseline terms. -/
theorem wallOwner_blockTerm (hw : 0<w) (hN : w≤N) (o : Wall.Cell d N w)
    (μ t δ : ℝ) (r : ℕ) (g : Field d N) (a : Config d N) :
    surgeryBlockTerm (wallOwner hw hN) o μ t δ r g a=
      surgeryBlockTerm (rectangularOwner hw hN) (blockIndex o) μ t δ r g a := by
  have hs : blockSites (wallOwner hw hN) o=blockSites (rectangularOwner hw hN) (blockIndex o) := by
    ext x; simp [blockSites,rectangularOwner,blockIndex_inj.eq_iff];rfl
  have he : blockSlots (wallOwner hw hN) o=blockSlots (rectangularOwner hw hN) (blockIndex o) := by
    ext e; simp [blockSlots,rectangularOwner,blockIndex_inj.eq_iff];rfl
  simp only [surgeryBlockTerm,normalBlockEnergy,blockLiveSlots,hs,he]

/-- It suffices to bound each actual one-sample centered block energy for
all configurations and unit-square inputs. The local field mark is enlarged
automatically over all patterns used in a sample-dependent surgery. -/
theorem observed_near_of_block_bounds (hd : 0<d) (hw : 2≤w) (hN : w≤N) {J : ℝ} (hJ : J≠0)
    (μ δ : ℝ) (r k : ℕ) (hr : r<w) (c C W : ℝ) (hW : 0≤W)
    (m : Cell d → ℝ) (Z : Cell d → Field d N → ℝ)
    (hZ : ∀ v g h, (∀ y∈rectMarkReads (by omega : 0<w) hN v k, g y=h y) → Z v g=Z v h)
    (hblock : ∀ g : Field d N, (∀ x i, |g x i|≤1) → ∀ (a : Config d N) (v : Cell d),
      m v+c*rectCost a (by omega) hN v-2*W*Z v g ≤
        surgeryBlockTerm (rectangularOwner (by omega) hN) v μ (1/J) δ r g a ∧
      surgeryBlockTerm (rectangularOwner (by omega) hN) v μ (1/J) δ r g a ≤
        m v+C*rectCost a (by omega) hN v+2*W*Z v g)
    (g : Field d N) (hg : ∀ x i, |g x i|≤1) (o : Wall.Cell d N w) :
    observedNearBounds (by omega) hN o J μ (1/J) δ r c C W (rotatedMarkEnvelope (by omega) hN k Z) g := by
  intro a _ P j hP hconn _ _ A η p axis b hp haxes hext _ htrace
  obtain ⟨⟨z,hz⟩⟩ := hconn.nonempty
  let B := tube (rectIndex d N w) P (j+20)
  let I := Finset.univ.filter (fun i : Wall.Cell d N w => blockIndex i∈B)
  let h := rotatedField (componentRotation N w A p axis) g
  let M := rotatedMarkEnvelope (by omega : 0<w) hN k Z
  have hB : B⊆rectIndex d N w := fun _ hv => (mem_tube.mp hv).1
  have hI : I.image blockIndex=B := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hB hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  let term (v : Cell d) := c*rectCost a (by omega) hN v-C*rectCost b (by omega) hN v-4*W*M v g
  have hstep (v : Cell d) :
      term v ≤ surgeryBlockTerm (rectangularOwner (by omega) hN) v μ (1/J) δ r g a -
        surgeryBlockTerm (rectangularOwner (by omega) hN) v μ (1/J) δ r h b := by
    have hl := (hblock g hg a v).1
    have hu := (hblock h (rotated_square _ _ hg) b v).2
    have h₁ := original_le_rotatedMarkEnvelope (by omega) hN k Z hZ v g
    have h₂ := surgery_le_rotatedMarkEnvelope (by omega) hN k Z hZ A p axis v g
    change Z v g≤M v g at h₁
    change Z v h≤M v g at h₂
    dsimp only [term]
    nlinarith only [hl,hu,mul_le_mul_of_nonneg_left h₁ hW,mul_le_mul_of_nonneg_left h₂ hW]
  change _ ≤ (hamiltonian J g _-hamiltonian J h _)/J
  rw [near_surgery_block_difference hd hw hN P ⟨z,hz⟩ hP j hJ μ δ r hr g a b p axis hp haxes hext htrace]
  have hleft : (∑ v∈B,term v)=∑ i∈I,term (blockIndex i) := by
    rw [←hI,Finset.sum_image (fun _ _ _ _ H => blockIndex_inj H)]
  calc
    _ = ∑ v∈B, term v := by simp only [term,Finset.sum_sub_distrib,←Finset.mul_sum,B,M]
    _ = ∑ i∈I,term (blockIndex i) := hleft
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [wallOwner_blockTerm,wallOwner_blockTerm]
      exact hstep (blockIndex i)

end
end RFHeisenberg.Collar
