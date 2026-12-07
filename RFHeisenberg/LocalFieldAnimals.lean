import RFHeisenberg.LocalFieldIndependence
import RFHeisenberg.AnimalBound

/-! # Product-site realization of the range hypothesis in (G.1)

An observable at an arbitrary integer lattice point may read all physical
sites in its sup-norm ball, clipped to the finite box. This also covers
measurements based outside a boundary face. The only probabilistic
estimate needed in the resulting animal theorem is the one-site norm.
-/
namespace RFHeisenberg.Chaining
open MeasureTheory ProbabilityTheory RFHeisenberg.Block RFHeisenberg.KilledWalk
noncomputable section
variable {d N : ℕ}

def boxReadSites (z : LatticePoint d) (r : ℕ) : Finset (Site d N) :=
  Finset.univ.filter fun y => ∀ i : Fin d, ((gridSite y i)-(z i)).natAbs ≤ r

theorem boxed_reads_rangeIndependent (r : ℕ)
    (f : (z : LatticePoint d) → (boxReadSites (N:=N) z r → Fin 2 → ℝ) → ℝ)
    (hf : ∀ z, Measurable (f z)) {t : ℝ} (ht : 0<t) :
    RangeIndependent (squareFieldLaw (Site d N) t) (fun z g => f z (fun y => g y.val)) (2*r) := by
  intro L hdist
  apply iIndepFun_disjoint_field_reads (fun (z : L) => boxReadSites z.val r) _ (fun z => f z.val)
    (fun z => hf z.val) ht
  intro x y hne
  apply Finset.disjoint_left.mpr
  intro v hx hy
  obtain ⟨i,hsep⟩ := hdist x x.property y y.property (fun he => hne (Subtype.ext he))
  have h₁ := (Finset.mem_filter.mp hx).2 i
  have h₂ := (Finset.mem_filter.mp hy).2 i
  have he : x.val i - y.val i = -(gridSite v i - x.val i) + (gridSite v i - y.val i) := by abel
  rw [he] at hsep
  have h := Int.natAbs_add_le (-(gridSite v i - x.val i)) (gridSite v i - y.val i)
  rw [Int.natAbs_neg] at h
  omega

theorem boxed_reads_anchored_animal_mean (hd : 2≤d) (r : ℕ)
    (f : (z : LatticePoint d) → (boxReadSites (N:=N) z r → Fin 2 → ℝ) → ℝ)
    (hf : ∀ z, Measurable (f z)) {t : ℝ} (ht : 0<t)
    {p ε : ℝ} (hp : (d:ℝ)<p) (hε : 0<ε)
    (hsite : ∀ z, eLpNorm (fun g : Field d N => f z (fun y => g y.val)) (ENNReal.ofReal p)
      (squareFieldLaw (Site d N) t) ≤ ENNReal.ofReal ε) :
    let W := fun z (g : Field d N) => f z (fun y => g y.val)
    (∫⁻ g, ⨆ S : {S : Finset (LatticePoint d) // IsAnchoredAnimal S}, animalWeightAverage S.val W g
      ∂squareFieldLaw (Site d N) t) ≤ ENNReal.ofReal (((2*r+1:ℕ):ℝ)^d*animalBoundCoeff d p*ε) := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) ht
  exact anchored_animal_mean hd _ _ (fun z => (hf z).comp
    (measurable_pi_lambda _ (fun y => measurable_pi_apply y.val))) (boxed_reads_rangeIndependent r f hf ht)
    hp hε hsite

end
end RFHeisenberg.Chaining
