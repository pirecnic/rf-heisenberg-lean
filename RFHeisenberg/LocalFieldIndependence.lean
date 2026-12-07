import RFHeisenberg.LocalizedFacePayment

/-! # Joint independence of observables with disjoint read regions

The finite-product square law is used at the sites. The index set of
observables itself can be infinite. The localized face observable is
instantiated with its actual field integral.
-/
namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Set
noncomputable section
variable {d N : ℕ}

theorem iIndepFun_disjoint_field_reads {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : κ → Finset ι) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (f : (i : κ) → ((S i) → Fin 2 → ℝ) → ℝ) (hf : ∀ i, Measurable (f i))
    {t : ℝ} (ht : 0<t) :
    iIndepFun (fun i (g : ι → Fin 2 → ℝ) => f i (fun y => g y.val)) (squareFieldLaw ι t) := by
  classical
  let ν := squareFieldLaw ι t
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ ht
  let Y := fun i (g : ι → Fin 2 → ℝ) => f i (fun y => g y.val)
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s sets hs
  change ν (⋂ i ∈ s, Y i ⁻¹' sets i) = ∏ i ∈ s, ν (Y i ⁻¹' sets i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let T := s.biUnion S
    have hdis : Disjoint (S i) T := by
      apply Finset.disjoint_left.mpr
      intro x hx hxT
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hxT
      have hne : i≠j := by rintro rfl;exact hi hj
      exact Finset.disjoint_left.mp (hS hne) hx hxj
    let incl (j : κ) (hj : j ∈ s) (x : S j) : T := ⟨x.val,Finset.mem_biUnion.mpr ⟨j,hj,x.property⟩⟩
    let H (u : T → Fin 2 → ℝ) := ∀ j (hj : j∈s), f j (fun x => u (incl j hj x)) ∈ sets j
    have hH : MeasurableSet {u | H u} := by
      have he : {u | H u} = ⋂ j : s, (fun u => f j.val (fun x => u (incl j j.property x))) ⁻¹' sets j := by
        ext u
        simp [H]
      rw [he]
      apply MeasurableSet.iInter
      intro j
      exact (hf j.val).comp (measurable_pi_lambda _ fun x => measurable_pi_apply (incl j j.property x))
        (hs j.val (Finset.mem_insert_of_mem j.property))
    have hI := iIndepFun.indepFun_finset (S i) T hdis (iIndepFun_fieldSites ι ht) (fun j => measurable_pi_apply j)
    have hfac := hI.measure_inter_preimage_eq_mul (f i ⁻¹' sets i) {u | H u}
      ((hf i) (hs i (Finset.mem_insert_self ..))) hH
    have he : (fun (g : ι → Fin 2 → ℝ) (x : T) => g x.val) ⁻¹' {u | H u} =
        ⋂ j ∈ s, Y j ⁻¹' sets j := by ext g; simp [H,Y,incl]
    change ν (Y i ⁻¹' sets i ∩ ((fun (g : ι → Fin 2 → ℝ) (x : T) => g x.val) ⁻¹' {u | H u})) =
      ν (Y i ⁻¹' sets i)*ν ((fun (g : ι → Fin 2 → ℝ) (x : T) => g x.val) ⁻¹' {u | H u}) at hfac
    rw [he] at hfac
    rw [Finset.prod_insert hi,Finset.set_biInter_insert,hfac,ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))]

def faceReadSites (x : Site d N) (r : ℕ) := Finset.univ.filter (fun y => responseRadius x y ≤ r)

theorem localFace_joint_independence {κ : Type*} (face : κ → RelativeFace d N) (μ : ℝ) (r : ℕ)
    (hdis : Pairwise fun i j => Disjoint (faceReadSites (face i).1.1 r) (faceReadSites (face j).1.1 r)) :
    iIndepFun (fun i => localFacePotential μ (face i) (face i).1.1 r) (squareFieldLaw (Site d N) 1) := by
  let S i := faceReadSites (face i).1.1 r
  let ext (i : κ) (u : S i → Fin 2 → ℝ) : Field d N := fun y => if hy : y∈S i then u ⟨y,hy⟩ else 0
  have hc (i) : Continuous (ext i) := by
    apply continuous_pi
    intro y
    by_cases hy : y∈S i <;> simp [ext,hy,continuous_const,continuous_apply]
  let f i u := localFacePotential μ (face i) (face i).1.1 r (ext i u)
  have h := iIndepFun_disjoint_field_reads S hdis f (fun i => ((local_face_continuous ..).comp (hc i)).measurable)
    (by norm_num : 0<(1:ℝ))
  have he (i) (g : Field d N) : f i (fun y => g y.val)=localFacePotential μ (face i) (face i).1.1 r g := by
    have eq (w : Field d N) : readBallField (face i).1.1 r (ext i (fun y => g y.val)) w =
        readBallField (face i).1.1 r g w := by
      funext y
      by_cases hy : responseRadius (face i).1.1 y≤r <;> simp [readBallField,ext,S,faceReadSites,hy]
    simp only [f,localFacePotential,eq]
  simpa only [he] using h

/-- Pairwise separation of the physical bases is sufficient for *joint*
independence, with no restriction on the set indexing the selected faces. -/
theorem localFace_independent_at_distance {κ : Type*} (face : κ → RelativeFace d N) (μ : ℝ) (r : ℕ)
    (hsep : Pairwise fun i j => 2*r < responseRadius (face i).1.1 (face j).1.1) :
    iIndepFun (fun i => localFacePotential μ (face i) (face i).1.1 r) (squareFieldLaw (Site d N) 1) := by
  apply localFace_joint_independence face μ r
  intro i j hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hi := (Finset.mem_filter.mp hx).2
  have hj := (Finset.mem_filter.mp hy).2
  have hsymm : responseRadius x (face j).1.1 = responseRadius (face j).1.1 x := by
    unfold responseRadius gridRadius
    congr 1
    funext k
    let a := KilledWalk.gridSite (face j).1.1 k
    let b := KilledWalk.gridSite x k
    change (a-b).natAbs=(b-a).natAbs
    rw [show a-b = -(b-a) by abel,Int.natAbs_neg]
  have hl := responseRadius_triangle (face i).1.1 x (face j).1.1
  rw [hsymm] at hl
  have hr := hsep hne
  omega

end
end RFHeisenberg
