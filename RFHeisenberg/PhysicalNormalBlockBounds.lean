import RFHeisenberg.PhysicalBlockDecomposition
import RFHeisenberg.WallLocalizationScales

/-! Both inequalities of NF.8 for the label-dependent energy, before the
independent centering of the block constant. All marks are common to all labels. -/
namespace RFHeisenberg
open Real MeasureTheory Metric KilledWalk Wall
noncomputable section
variable {d N : ℕ}

private theorem accepted_small {δ : ℝ} (hδ : 0≤δ) (μ t : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) (s : ℝ) :
    |acceptedLocalCorrection μ t δ r x g s|≤δ ∧ |deriv (acceptedLocalCorrection μ t δ r x g) s|≤δ := by
  classical
  unfold acceptedLocalCorrection
  split_ifs with h
  · obtain ⟨a,b,ha,hb,hh⟩ := h
    constructor <;> linarith only [ha s,hb s,hh,abs_nonneg (localAngleCorrection μ t r x g s),
      abs_nonneg (deriv (localAngleCorrection μ t r x g) s)]
  · simpa using And.intro hδ hδ

def edgeTolerance (d : ℕ) := 1/(2*π^2*(1+8*d*(2/π)))
theorem edgeTolerance_pos (d : ℕ) : 0<edgeTolerance d := by unfold edgeTolerance;positivity

def normalEdgeCharge (μ t η : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (Y : Field d N → ℝ) (g : Field d N) :=
  (localFluxScale μ t r*Y g)^2/(4*η) +
    ∑ F : RelativeFace d N, ∑ i : Fin 4, if faceSlot F i=some e then cubicFaceCharge μ η t r F g else 0

private theorem normal_edge_bounds (hd : 0<d) (μ t : ℝ) {δ : ℝ} (hδ : 0≤δ) (h₁ : δ≤1)
    (hsmall : 5*δ≤1/π^2) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) (a : Config d N)
    (Y : Field d N → ℝ) (hY : |correctedFluxResidual μ t δ r e g|≤localFluxScale μ t r*Y g) :
    let β := Seed.labelBond a e
    let η := edgeTolerance d
    let v := fun y => acceptedLocalCorrection μ t δ r y g
    let k := fun F : RelativeFace d N => localFacePotential μ F F.1.1 r g
    let E := physicalBondRemainder v a e+correctedFluxResidual μ t δ r e g*β+allocatedFlux a t k e
    let Z := normalEdgeCharge μ t η r e Y g
    β^2/(2*π^2)-Z ≤ E ∧ E ≤ (1/2+5*δ+1/(2*π^2))*β^2+Z := by
  intro β η v k E Z
  have hη : 0<η := edgeTolerance_pos d
  have H := physicalBondRemainder_bounds v (fun y => acceptedLocalCorrection_C1 hd μ t δ r y g)
    hδ h₁ hsmall (fun y s => accepted_small hδ μ t r y g s) a e
  let R := localFluxScale μ t r*Y g
  have hR : 0≤R := (abs_nonneg _).trans hY
  have hy : |correctedFluxResidual μ t δ r e g*β|≤η*β^2+R^2/(4*η) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right hY (abs_nonneg β)).trans
    apply (le_of_mul_le_mul_left (a:=4*η) _ (by positivity))
    have he : 4*η*(η*β^2+R^2/(4*η))=(2*η*|β|)^2+R^2 := by
      rw [mul_add,mul_div_cancel₀ _ (ne_of_gt (by positivity : 0<4*η))] <;> simp [mul_pow,sq_abs] <;> ring
    rw [he]
    nlinarith only [sq_nonneg (2*η*|β|-R)]
  have hface := allocatedFlux_bound a t k hη e
  let F := ∑ j : RelativeFace d N, ∑ i : Fin 4, if faceSlot j i=some e then cubicFaceCharge μ η t r j g else 0
  change |allocatedFlux a t k e|≤(8*d)*((2/π)*η)*β^2+F at hface
  have hcoef : η*β^2+(8*d)*((2/π)*η)*β^2 = β^2/(2*π^2) := by
    dsimp only [η,edgeTolerance]
    have hz : 0<1+8*(d:ℝ)*(2/π) := by positivity
    field_simp [Real.pi_ne_zero,hz.ne']
  change β^2/π^2≤_ ∧ _≤(1/2+5*δ)*β^2 at H
  change _-(R^2/(4*η)+F) ≤ _ ∧ _ ≤ _+(R^2/(4*η)+F)
  dsimp only [E]
  constructor <;> linarith only [H.1,H.2,(abs_le.mp hy).1,(abs_le.mp hy).2,
    (abs_le.mp hface).1,(abs_le.mp hface).2,hcoef,
    show β^2/π^2=2*(β^2/(2*π^2)) by ring,
    show (1/2+5*δ+1/(2*π^2))*β^2=(1/2+5*δ)*β^2+β^2/(2*π^2) by ring]

/-- A pair of actual local majorants with bounded even moments controls every
configuration on every assigned block of the same field. -/
theorem normal_block_bounds (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (h₁ : δ≤1) (hsmall : 5*δ≤1/π^2) (p : ℕ) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
      ∀ r : ℕ, ∃ (X : Site d N → Field d N → ℝ) (Y : PinnedEdgeSlot d N → Field d N → ℝ),
      (∀ x, Continuous (X x) ∧ (∀ g, 0≤X x g) ∧
        (∀ g h, (∀ z, responseRadius x z≤r+1 → g z=h z) → X x g=X x h) ∧
        (∫ g, (X x g)^(2*p+2) ∂squareFieldLaw (Site d N) 1)≤A) ∧
      (∀ e, Continuous (Y e) ∧ (∀ g, 0≤Y e g) ∧
        (∀ g h, (∀ z, responseRadius e.1 z≤r+1 → g z=h z) → Y e g=Y e h) ∧
        (∫ g, (Y e g)^(2*p+2) ∂squareFieldLaw (Site d N) 1)≤B) ∧
      ∀ (g : Field d N), (∀ x i, |g x i|≤1) → ∀ (a : Config d N)
        (owner : Site d N → Seed.Cell d) (j : Seed.Cell d),
        let S := blockSites owner j
        let T := blockSlots owner j
        let Z := (∑ x ∈ S, siteTorqueErrorScale N r μ t*X x g)+
          ∑ e ∈ T, normalEdgeCharge μ t (edgeTolerance d) r e (Y e) g
        let G := ∑ e ∈ T, (Seed.labelBond a e)^2
        let V := ∑ x ∈ S, axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x) (a x).toReal
        G/(2*π^2)+V-Z ≤ normalBlockEnergy owner j μ t δ r g a ∧
        normalBlockEnergy owner j μ t δ r g a ≤ (1/2+5*δ+1/(2*π^2))*G+V+Z := by
  obtain ⟨A,hA,HA⟩ := local_potential_value d hd hδ p
  obtain ⟨B,hB,HB⟩ := correctedFluxResidual_moment d hd hδ p
  refine ⟨A,B,hA,hB,?_⟩
  intro N μ t hm hμ hN ht ht₁ r
  choose X hXc hX₀ hXr hXI HX using HA hm hμ hN ht ht₁ r
  choose Y hYc hY₀ hYr hYI HY using HB hm hμ hN ht ht₁ r
  refine ⟨X,Y,fun x => ⟨hXc x,hX₀ x,hXr x,hXI x⟩,fun e => ⟨hYc e,hY₀ e,hYr e,hYI e⟩,?_⟩
  intro g hg a owner j S T Z G V
  let v y := acceptedLocalCorrection μ t δ r y g
  let k (F : RelativeFace d N) := localFacePotential μ F F.1.1 r g
  have Hx x := abs_le.mp (HX x g (hg x) (a x).toReal)
  have He (e : PinnedEdgeSlot d N) := normal_edge_bounds (by omega) μ t hδ.le h₁ hsmall r e g a (Y e) (HY e g)
  have hs₁ := Finset.sum_le_sum (s:=S) (fun x _ => (Hx x).1)
  have hs₂ := Finset.sum_le_sum (s:=S) (fun x _ => (Hx x).2)
  have he₁ := Finset.sum_le_sum (s:=T) (fun e _ => (He e).1)
  have he₂ := Finset.sum_le_sum (s:=T) (fun e _ => (He e).2)
  dsimp only [normalBlockEnergy,G,V,Z,S,T] at *
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.sum_div,←Finset.mul_sum] at *
  constructor <;> linarith only [hs₁,hs₂,he₁,he₂]

end
end RFHeisenberg
