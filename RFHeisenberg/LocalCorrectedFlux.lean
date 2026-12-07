import RFHeisenberg.LocalPotentialControl
import RFHeisenberg.PhysicalCubicFlux
import RFHeisenberg.LocalizedBondCharge

/-! A finite-read majorant for the actual corrected endpoint flux after
subtracting the localized curl. Its second-order massive remainder is
retained at the scale t² μ. -/
namespace RFHeisenberg
open Real Function MeasureTheory Matrix
noncomputable section
variable {d N : ℕ}

def correctedFluxResidual (μ t δ : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  physicalCorrectedBondFlux μ t δ r e g - t^2*
    ((relativeCurlMatrix d N)ᵀ *ᵥ fun F => localFacePotential μ F F.1.1 r g) e

private theorem base_of_incident_face (e : PinnedEdgeSlot d N) (F : RelativeFace d N)
    (hn : relativeCurlMatrix d N F e≠0) : responseRadius e.1 F.1.1≤1 := by
  by_contra! h
  have hne : F.1.1≠e.1 := by
    intro he;rw [he,readRadius_self] at h;omega
  have hbase (i : Fin d × Bool) : (F.1.1,i)≠e := fun h => hne (congrArg Prod.fst h)
  have hs (i j : Fin d × Bool) :
      sideRead (fun e' : PinnedEdgeSlot d N => if e'=e then (1:ℝ) else 0) (sideEnd F.1.1 i) j=0 := by
    unfold sideEnd
    split
    · cases he : nextSite F.1.1 i.1 with
      | none => rfl
      | some y =>
        have h' : (y,j)≠e := by
          intro eq
          have hh := (readRadius_adjacent he).2
          rw [show y=e.1 from congrArg Prod.fst eq] at hh
          omega
        simp [sideRead,h']
    · rfl
  exact hn (by simp [relativeCurlMatrix,relativeCurl,hs,hbase])

theorem correctedFluxResidual_reads (μ t δ : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g h : Field d N)
    (he : ∀ z, responseRadius e.1 z≤r+1 → g z=h z) :
    correctedFluxResidual μ t δ r e g=correctedFluxResidual μ t δ r e h := by
  have hu (y : Site d N) (hy : responseRadius e.1 y≤1) :=
    acceptedLocalCorrection_reads μ t δ r y g h (fun z hz => he z (by
      have := responseRadius_triangle e.1 y z;omega))
  have hb := hu e.1 (by rw [readRadius_self];omega)
  have hF : physicalCorrectedBondFlux μ t δ r e g=physicalCorrectedBondFlux μ t δ r e h := by
    let T (x : Site d N) := acceptedLocalCorrection μ t δ r x g
    let S (x : Site d N) := acceptedLocalCorrection μ t δ r x h
    have hg (s : ℝ) : pinnedGradient (fun x => T x s) e=pinnedGradient (fun x => S x s) e := by
      rcases e with ⟨x,i,b⟩
      have h₀ : T x=S x := hb
      cases b <;> cases H : nextSite x i <;> simp [pinnedGradient,H,h₀]
      exact congrFun (hu _ (readRadius_adjacent H).1) s
    apply congrArg endpointMean
    funext s
    change (1+deriv (T e.1) s)*sin _=(1+deriv (S e.1) s)*sin _
    rw [hg,show T e.1=S e.1 from hb]
  unfold correctedFluxResidual
  rw [hF]
  apply congrArg (fun q : ℝ => physicalCorrectedBondFlux μ t δ r e h-t^2*q)
  change ∑ F, relativeCurlMatrix d N F e*localFacePotential μ F F.1.1 r g =
    ∑ F, relativeCurlMatrix d N F e*localFacePotential μ F F.1.1 r h
  apply Finset.sum_congr rfl
  intro F _
  by_cases hz : relativeCurlMatrix d N F e=0
  · simp [hz]
  · have near := base_of_incident_face e F hz
    have eq (k : Field d N) : readBallField F.1.1 r g k=readBallField F.1.1 r h k := by
      funext y
      by_cases hy : responseRadius F.1.1 y≤r
      · rw [readBallField,readBallField,if_pos hy,if_pos hy]
        apply he
        have := responseRadius_triangle e.1 F.1.1 y;omega
      · simp [readBallField,hy]
    simp only [localFacePotential,eq]

def localFluxScale (μ t : ℝ) (r : ℕ) :=
  t^3+t*exp (-(μ/256*r))+t^2*(μ+exp (-(μ/64)*r))

theorem correctedFluxResidual_moment (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
      ∀ (r : ℕ) (e : PinnedEdgeSlot d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∀ g h, (∀ z, responseRadius e.1 z≤r+1 → g z=h z) → Y g=Y h) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
        ∀ g, |correctedFluxResidual μ t δ r e g|≤localFluxScale μ t r*Y g := by
  let n := 2*v+2
  obtain ⟨a,ha,H⟩ := physical_bond_cubic d hd hδ v
  obtain ⟨b,hb,B⟩ := localized_bond_residual_moment d hd n (by dsimp [n];omega)
  refine ⟨2^n*(a+b^n),by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r e
  obtain ⟨X,hX,X₀,hI,HX⟩ := H hm hμ hN ht ht₁ r e
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let E := μ+exp (-(μ/64)*r)
  have hE : 0<E := by dsimp [E];positivity
  let W (g : Field d N) := |localizedBondResidual μ r e g|/E
  have hW : Continuous W := (localizedBondResidual_continuous hm ..).abs.div_const _
  have W₀ (g) : 0≤W g := div_nonneg (abs_nonneg _) hE.le
  have WI : (∫ g, (W g)^n ∂ν)≤b^n := by
    simp only [W,div_pow,integral_div]
    apply (div_le_iff₀ (pow_pos hE n)).mpr
    simpa only [mul_pow,E] using B hm hμ hN r e
  let V (g : Field d N) := X g+W g
  have hV := hX.add hW
  have V₀ (g) : 0≤V g := add_nonneg (X₀ g) (W₀ g)
  have VI := budget_sum_moment v ha (pow_nonneg hb.le n) X₀ W₀
    (integrable_continuous_square (by norm_num) (hX.pow n)) (integrable_continuous_square (by norm_num) (hW.pow n)) hI WI
  let A := t^3+t*exp (-(μ/256*r))
  have hA : 0≤A := by dsimp [A];positivity
  let L := localFluxScale μ t r
  have hh (g : Field d N) : |correctedFluxResidual μ t δ r e g|≤L*V g := by
    have hs : correctedFluxResidual μ t δ r e g =
        (physicalCorrectedBondFlux μ t δ r e g-t^2*secondBondCoefficient g μ e)+t^2*localizedBondResidual μ r e g := by
      unfold correctedFluxResidual localizedBondResidual;ring
    have hW' : |localizedBondResidual μ r e g|=E*W g := by dsimp [W]; field_simp
    have h₁ : |physicalCorrectedBondFlux μ t δ r e g-t^2*secondBondCoefficient g μ e|≤A*X g := by
      apply (HX g).trans
      apply mul_le_mul_of_nonneg_right _ (X₀ g)
      dsimp [A]
      split <;> first | positivity | linarith only [mul_nonneg ht (exp_pos (-(μ/256*r))).le]
    rw [hs]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),hW']
    apply (add_le_add_right h₁ _).trans
    change _ ≤ (A+t^2*E)*(X g+W g)
    nlinarith only [mul_nonneg hA (W₀ g),mul_nonneg (mul_nonneg (sq_nonneg t) hE.le) (X₀ g)]
  let mix := readBallField e.1 (r+1)
  let Y (g : Field d N) := ∫ k, V (mix g k) ∂ν
  refine ⟨Y,readBall_mean_continuous _ _ _ hV,fun _ => integral_nonneg (fun _ => V₀ _),?_,
    (readBall_nonnegative_moment _ _ n V hV V₀).trans VI,?_⟩
  · intro g h he
    have eq k : mix g k=mix h k := by
      funext y
      by_cases hy : responseRadius e.1 y≤r+1 <;> simp [mix,readBallField,hy,he]
    simp only [Y,eq]
  · intro g
    have hi k : |correctedFluxResidual μ t δ r e g|≤L*V (mix g k) := by
      apply le_trans _ (hh (mix g k))
      rw [correctedFluxResidual_reads μ t δ r e (mix g k) g (fun z hz => by simp [mix,readBallField,hz])]
    have hc : Continuous (fun k => V (mix g k)) := by
      apply hV.comp
      apply continuous_pi
      intro z
      by_cases hz : responseRadius e.1 z≤r+1 <;> simp [mix,readBallField,hz,continuous_const,continuous_apply]
    have I := integral_mono (μ:=ν) (integrable_const _) ((integrable_continuous_square (by norm_num) hc).const_mul L) hi
    simpa [Y,integral_const_mul] using I

end
end RFHeisenberg
