import RFHeisenberg.CircleCollarProjection
import RFHeisenberg.CircleCollarAverage
import RFHeisenberg.Model
import RFHeisenberg.FaceOverlap
import RFHeisenberg.SelectedWell
import RFHeisenberg.FaceWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A circle-valued competitor on a finite graph, with exact inner and outer traces. -/

namespace RFHeisenberg.Collar
noncomputable section
open MeasureTheory Metric Real Set

private theorem choose_center {ι : Type*} (E : Finset ι) (z : ι → ℂ) (b : ι → ℝ)
    (hz : ∀ e ∈ E, ‖z e‖ ≤ 1) (hb : ∀ e ∈ E, 0 ≤ b e)
    {a : ℝ} (ha : 0<a) (ha' : a ≤ 1) :
    ∃ c ∈ centers,
      (∑ e ∈ E, b e*((a+‖z e-c‖)^2)⁻¹) ≤
        (volume.real centers)⁻¹ * (2*volume.real (ball (0:ℂ) 1)) *
          (Real.log 3 + Real.log a⁻¹) * (∑ e ∈ E, b e) := by
  let f (e : ι) (c : ℂ) := b e*((a+‖z e-c‖)^2)⁻¹
  have hi (e : ι) : IntegrableOn (f e) centers := by
    have hc : Continuous (f e) := by
      apply continuous_const.mul
      apply Continuous.inv₀
      · fun_prop
      · intro c; positivity
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) (1/4))).mono_set ball_subset_closedBall
  have hsum : IntegrableOn (fun c => ∑ e ∈ E, f e c) centers :=
    integrable_finset_sum E (fun e _ => hi e)
  obtain ⟨c,hc,hmin⟩ := exists_le_setAverage (μ:=volume) (s:=centers)
    (measure_ball_pos _ _ (by norm_num)).ne' (measure_ball_lt_top.ne) hsum
  refine ⟨c,hc,hmin.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul, integral_finset_sum E (fun e _ => hi e)]
  have hI (e) (he : e ∈ E) : (∫ c in centers, f e c) ≤
      b e*(2*volume.real (ball (0:ℂ) 1)*(Real.log 3 + Real.log a⁻¹)) := by
    dsimp [f]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (center_kernel_integral ha ha' (hz e he)) (hb e he)
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hI) (by positivity : 0 ≤ (volume.real centers)⁻¹)).trans_eq
  rw [← Finset.sum_mul]; ring

private theorem weight_pay {p c z w : ℂ} (hp : ‖p‖=1) (hc : ‖c‖ ≤ 1/4)
    (hz : ‖z‖ ≤ 1) {a : ℝ} (ha : 0<a) (ha' : a ≤ 1/2) :
    ‖project c z-project c w‖^2 ≤ 2048*(‖z-w‖^2+a^2*‖z-p‖^2)*((a+‖z-c‖)^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  simpa only [mul_pow,mul_comm] using project_edge_weight (w:=w) hp hc hz a ha.le ha'

/-- First-moment construction for an arbitrary finite list of collar bonds. Endpoint errors
are counted at their incident bonds, so the dimension plays no role in the constant here. -/
theorem circle_trial_bonds :
    ∃ K : ℝ, 0 < K ∧ ∀ {V E : Type*} (edges : Finset E) (s t : E → V)
      (p : ℂ) (u : V → ℂ) (η : V → ℝ) (L : ℝ), ‖p‖=1 → (∀ x, ‖u x‖=1) →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 2 ≤ L →
      (∀ e ∈ edges, |η (s e)-η (t e)| ≤ L⁻¹) →
      ∃ y : V → ℂ, (∀ x, ‖y x‖=1) ∧ (∀ x, η x=0 → y x=p) ∧
        (∀ x, η x=1 → y x=u x) ∧ (∀ x, ‖y x-p‖ ≤ 16*‖u x-p‖) ∧
        (∑ e ∈ edges, ‖y (s e)-y (t e)‖^2) ≤
          K*(1+Real.log L)*((∑ e ∈ edges, ‖u (s e)-u (t e)‖^2) +
            L⁻¹^2*(∑ e ∈ edges, (‖u (s e)-p‖^2+‖u (t e)-p‖^2))) := by
  let A := (volume.real centers)⁻¹*(2*volume.real (ball (0:ℂ) 1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨8192*(A+1),by positivity,?_⟩
  intro V E edges s t p u η L hp hu hη hL hd
  let z (x : V) := blend p (u x) (η x)
  let b (e : E) := ‖z (s e)-z (t e)‖^2+L⁻¹^2*‖z (s e)-p‖^2
  have hL0 : 0 < L := by linarith
  have ha := inv_pos.mpr hL0
  have ha' : L⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL
  have hz (x : V) : ‖z x‖ ≤ 1 := blend_mem hp (hu _) (hη x).1 (hη x).2
  obtain ⟨c,hc,havg⟩ := choose_center edges (fun e => z (s e)) b (fun _ _ => hz _)
    (fun _ _ => by dsimp [b]; positivity) ha (by linarith)
  have hcn : ‖c‖ ≤ 1/4 := (mem_ball_zero_iff.mp hc).le
  refine ⟨fun x => project c (z x),fun x => norm_project ..,?_,?_,?_,?_⟩
  · intro x hx; simpa [z,blend,hx] using project_on_circle c p hp
  · intro x hx; simpa [z,blend,hx] using project_on_circle c (u x) (hu x)
  · intro x
    have he := project_outer_lipschitz hcn hp.le (by rw [hp]; norm_num) (z x)
    rw [project_on_circle c p hp,norm_sub_rev p,norm_sub_rev p] at he
    exact he.trans (mul_le_mul_of_nonneg_left (blend_dist p (u x) (hη x).1 (hη x).2) (by norm_num))
  · let G := ∑ e ∈ edges, ‖u (s e)-u (t e)‖^2
    let R := ∑ e ∈ edges, (‖u (s e)-p‖^2+‖u (t e)-p‖^2)
    have hB : (∑ e ∈ edges, b e) ≤ 2*(G+L⁻¹^2*R) := by
      have he (e) (he : e ∈ edges) : b e ≤
          2*(‖u (s e)-u (t e)‖^2+L⁻¹^2*(‖u (s e)-p‖^2+‖u (t e)-p‖^2)) := by
        have h1 := blend_edge (p:=p) (u:=u (s e)) (v:=u (t e)) (hη (s e)).1 (hη (s e)).2 (hd e he)
        have h2 := blend_dist p (u (s e)) (hη (s e)).1 (hη (s e)).2
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg L⁻¹)
        dsimp only [b,z]
        nlinarith only [h3,h4,sq_nonneg (‖u (s e)-u (t e)‖-L⁻¹*‖u (t e)-p‖),
          sq_nonneg (L⁻¹*‖u (s e)-p‖)]
      apply (Finset.sum_le_sum he).trans_eq
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s:=edges) (fun e _ =>
      weight_pay (w:=z (t e)) hp hcn (hz (s e)) ha ha')
    change (∑ e ∈ edges, ‖project c (z (s e))-project c (z (t e))‖^2) ≤ _
    have hlog := Real.log_nonneg (by linarith : 1 ≤ L)
    have hl3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    have hG : 0 ≤ G := Finset.sum_nonneg (fun e _ => sq_nonneg _)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun e _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hbudget := add_nonneg hG (mul_nonneg (sq_nonneg L⁻¹) hR)
    have hcoef : 2048*(A*(Real.log 3+Real.log L))*2 ≤ 8192*(A+1)*(1+Real.log L) := by
      nlinarith only [mul_nonneg hA hlog,mul_le_mul_of_nonneg_left hl3 hA,hA,hlog]
    change (∑ e ∈ edges, b e*((L⁻¹+‖z (s e)-c‖)^2)⁻¹) ≤ A*(Real.log 3+Real.log (L⁻¹)⁻¹)*_ at havg
    rw [inv_inv] at havg
    calc
      _ ≤ ∑ e ∈ edges, 2048*(b e*((L⁻¹+‖z (s e)-c‖)^2)⁻¹) := by simpa only [b,mul_assoc] using hsum
      _ ≤ 2048*(A*(Real.log 3+Real.log L)*(∑ e ∈ edges, b e)) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left havg (by norm_num)
      _ ≤ 2048*(A*(Real.log 3+Real.log L))*(2*(G+L⁻¹^2*R)) := by
        rw [← mul_assoc]
        have hlog3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hbudget

private theorem spin_chord (a b : Real.Angle) :
    ‖(a.toCircle:ℂ)-(b.toCircle:ℂ)‖^2 = chordSquared a b := by
  simp [Complex.sq_norm,Complex.normSq_apply,Real.Angle.coe_toCircle,chordSquared]
  ring

private theorem endpoint_charges {d : ℕ} (E : Finset (Block.LatticeBond d))
    (S : Finset (Block.LatticePoint d)) (w : Block.LatticePoint d → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ e ∈ E, e.1 ∈ S ∧ Block.bondTip e ∈ S) :
    (∑ e ∈ E, (w e.1+w (Block.bondTip e))) ≤ (2*(d:ℝ))*∑ x ∈ S, w x := by
  classical
  have hne (e : Block.LatticeBond d) : e.1 ≠ Block.bondTip e := by
    intro he; have h := congrFun he e.2; simp [Block.bondTip_apply] at h
  have hb := Block.sum_face_charges_le E S (fun e => {e.1,Block.bondTip e}) id w
    (fun x _ => hw x) (fun e he x hx => by
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact (hs e he).1
      · simpa only [Finset.mem_singleton.mp h] using (hs e he).2)
    (fun e _ x hx => by simpa [Block.Incident] using hx)
  simpa only [Finset.sum_insert (fun h => hne _ (Finset.mem_singleton.mp h)),Finset.sum_singleton] using hb

/-- The thick-shell trial on actual lattice bonds, using circle angles and physical squared
chord energy. Both traces and every site with exterior input `p` are fixed exactly. The
right-hand site sum only uses the listed shell sites `S`, each charged at most `2d` times. -/
theorem lattice_circle_collar (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset (Block.LatticeBond d)) (S : Finset (Block.LatticePoint d))
      (p : Real.Angle) (u : Block.LatticePoint d → Real.Angle) (η : Block.LatticePoint d → ℝ)
      (L : ℝ), 2 ≤ L → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ e ∈ E, e.1 ∈ S ∧ Block.bondTip e ∈ S) →
      (∀ e ∈ E, |η e.1-η (Block.bondTip e)| ≤ L⁻¹) →
      ∃ y : Block.LatticePoint d → Real.Angle,
        (∀ x, η x=0 → y x=p) ∧ (∀ x, η x=1 → y x=u x) ∧
        (∀ x, u x=p → y x=p) ∧ (∀ x, chordSquared (y x) p ≤ 256*chordSquared (u x) p) ∧
        (∑ e ∈ E, chordSquared (y e.1) (y (Block.bondTip e))) ≤
          C*(1+Real.log L)*((∑ e ∈ E, chordSquared (u e.1) (u (Block.bondTip e)))+
            L⁻¹^2*∑ x ∈ S, chordSquared (u x) p) := by
  obtain ⟨K,hK,hgen⟩ := circle_trial_bonds
  refine ⟨K*(1+2*d),by positivity,?_⟩
  intro E S p u η L hL hη hS hstep
  obtain ⟨v,hunit,h0,h1,hpin,henergy⟩ := hgen E Prod.fst Block.bondTip (p.toCircle:ℂ)
    (fun x => ((u x).toCircle:ℂ)) η L p.toCircle.norm_coe (fun x => (u x).toCircle.norm_coe) hη hL hstep
  let y (x : Block.LatticePoint d) : Real.Angle := (v x).arg
  have hy (x) : ((y x).toCircle:ℂ) = v x := by
    let v' : Circle := ⟨v x,mem_sphere_zero_iff_norm.mpr (hunit x)⟩
    exact congrArg Subtype.val (Circle.exp_arg v')
  have hdev (x) : chordSquared (y x) p ≤ 256*chordSquared (u x) p := by
    rw [← spin_chord,← spin_chord,hy]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hpin x) 2
    nlinarith only [hh]
  refine ⟨y,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_,hdev,?_⟩
  · simp [y,h0 x hx]
  · simp [y,h1 x hx]
  · have h := hpin x
    rw [hx,sub_self,norm_zero,mul_zero] at h
    have he := sub_eq_zero.mp (norm_le_zero_iff.mp h)
    simp [y,he]
  · have hv (x w) : ‖v x-v w‖^2 = chordSquared (y x) (y w) := by rw [← hy x,← hy w,spin_chord]
    simp only [hv,spin_chord] at henergy
    let G := ∑ e ∈ E, chordSquared (u e.1) (u (Block.bondTip e))
    let P := ∑ x ∈ S, chordSquared (u x) p
    have hG : 0 ≤ G := Finset.sum_nonneg fun x _ => by dsimp [chordSquared]; positivity
    have hP : 0 ≤ P := Finset.sum_nonneg fun x _ => by dsimp [chordSquared]; positivity
    have hinc := endpoint_charges E S (fun x => chordSquared (u x) p)
      (fun x => by unfold chordSquared; positivity) hS
    have hlog := Real.log_nonneg (by linarith : 1 ≤ L)
    have hcoef : 0 ≤ K*(1+Real.log L) := by positivity
    have hP' := mul_nonneg (sq_nonneg L⁻¹) hP
    have hsum : G+L⁻¹^2*((2*(d:ℝ))*P) ≤ (1+2*d)*(G+L⁻¹^2*P) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg d) hG,hP']
    exact henergy.trans <| (mul_le_mul_of_nonneg_left
      ((add_le_add_left (mul_le_mul_of_nonneg_left hinc (sq_nonneg L⁻¹)) G).trans hsum) hcoef).trans_eq (by ring)

private theorem chord_formula (a b : Real.Angle) :
    chordSquared a b = 2*(1-Real.cos (a-b).toReal) := by
  rw [Real.Angle.cos_toReal]
  induction a using Real.Angle.induction_on with
  | h a =>
    induction b using Real.Angle.induction_on with
    | h b =>
      rw [← Real.Angle.coe_sub,Real.Angle.cos_coe,Real.cos_sub]
      simp only [chordSquared,Real.Angle.cos_coe,Real.Angle.sin_coe]
      nlinarith only [Real.cos_sq_add_sin_sq a,Real.cos_sq_add_sin_sq b]

theorem principalBond_sq_dist (a b : Real.Angle) : (principalBond a b)^2 = dist a b^2 := by
  rw [show dist a b = |(a-b).toReal| by rw [← dist_zero_eq_abs_toReal,dist_zero_right,dist_eq_norm],sq_abs]
  rfl

theorem chord_le_principalBond_sq (a b : Real.Angle) : chordSquared a b ≤ (principalBond a b)^2 := by
  rw [chord_formula,principalBond]
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=(a-b).toReal)]

/-- The geodesic cost defining the physical label budget is controlled by squared chord length. -/
theorem angle_cost_le_chord (a b : Real.Angle) : dist a b ^ 2 ≤ (Real.pi^2/4)*chordSquared a b := by
  have hb := Real.cos_le_one_sub_mul_cos_sq (Real.Angle.abs_toReal_le_pi (a-b))
  rw [← principalBond_sq_dist,principalBond,chord_formula]
  have hπ : 0 < Real.pi^2 := by positivity
  field_simp at hb
  nlinarith only [hb]

/-- On every transition site the actual four-well potential is paid by the discrepancy
from the chosen axis. The bound holds for the same trial as the Dirichlet estimate. -/
theorem trial_well_cost {ι : Type*} (S : Finset ι) {p : Real.Angle} (hp : p ∈ fourWells)
    (u y : ι → Real.Angle) (hnear : ∀ x ∈ S, chordSquared (y x) p ≤ 256*chordSquared (u x) p) :
    (∑ x ∈ S, Metric.infDist (y x) fourWells ^ 2) ≤ 64*Real.pi^2*∑ x ∈ S, chordSquared (u x) p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have h₁ := pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (x:=y x) hp) 2
  have h₂ := angle_cost_le_chord (y x) p
  have h₃ := mul_le_mul_of_nonneg_left (hnear x hx) (by positivity : (0:ℝ) ≤ Real.pi^2/4)
  linarith only [h₁,h₂,h₃]

private def coordinates {d : ℕ} (x : Block.LatticePoint d) : Fin d → ℝ := fun i => (x i : ℝ)

/-- Distance to the physical core in the maximum-coordinate metric. -/
def coreDistance {d : ℕ} (A : Finset (Block.LatticePoint d)) (x : Block.LatticePoint d) : ℝ :=
  Metric.infDist (coordinates x) (coordinates '' (A : Set _))

theorem coreDistance_zero {d : ℕ} (A : Finset (Block.LatticePoint d))
    {x : Block.LatticePoint d} (hx : x ∈ A) : coreDistance A x = 0 :=
  Metric.infDist_zero_of_mem ⟨x,hx,rfl⟩

theorem coreDistance_bond {d : ℕ} (A : Finset (Block.LatticePoint d))
    (e : Block.LatticeBond d) : |coreDistance A e.1-coreDistance A (Block.bondTip e)| ≤ 1 := by
  have he : dist (coordinates e.1) (coordinates (Block.bondTip e)) ≤ 1 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    by_cases h : i=e.2 <;> simp [coordinates,Block.bondTip_apply,h]
  have h₁ := Metric.infDist_le_infDist_add_dist (x:=coordinates e.1)
    (y:=coordinates (Block.bondTip e)) (s:=coordinates '' (A : Set _))
  have h₂ := Metric.infDist_le_infDist_add_dist (y:=coordinates e.1)
    (x:=coordinates (Block.bondTip e)) (s:=coordinates '' (A : Set _))
  rw [dist_comm] at h₂
  unfold coreDistance
  rw [abs_le]; constructor <;> linarith

private def clamp (t : ℝ) := min 1 (max 0 t)

private theorem clamp_lip (s t : ℝ) : |clamp s-clamp t| ≤ |s-t| := by
  unfold clamp
  have hh := abs_le.mp (le_refl |s-t|)
  simp only [min_def,max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [abs_nonneg (s-t)]

/-- The cutoff used in (W.4), with transition between distances `2L` and `3L`. -/
def collarWeight {d : ℕ} (A : Finset (Block.LatticePoint d)) (L : ℝ) (x : Block.LatticePoint d) :=
  clamp ((coreDistance A x-2*L)/L)

theorem collarWeight_bounds {d : ℕ} (A : Finset (Block.LatticePoint d)) (L : ℝ)
    (x : Block.LatticePoint d) : 0 ≤ collarWeight A L x ∧ collarWeight A L x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem collarWeight_zero {d : ℕ} (A : Finset (Block.LatticePoint d)) {L : ℝ} (hL : 0<L)
    {x : Block.LatticePoint d} (h : coreDistance A x ≤ 2*L) : collarWeight A L x = 0 := by
  simp [collarWeight,clamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hL.le)]

theorem collarWeight_one {d : ℕ} (A : Finset (Block.LatticePoint d)) {L : ℝ} (hL : 0<L)
    {x : Block.LatticePoint d} (h : 3*L ≤ coreDistance A x) : collarWeight A L x = 1 := by
  have he : 1 ≤ (coreDistance A x-2*L)/L := (le_div_iff₀ hL).mpr (by linarith)
  exact min_eq_left (he.trans (le_max_right ..))

theorem collarWeight_bond {d : ℕ} (A : Finset (Block.LatticePoint d)) {L : ℝ} (hL : 0<L)
    (e : Block.LatticeBond d) : |collarWeight A L e.1-collarWeight A L (Block.bondTip e)| ≤ L⁻¹ := by
  apply (clamp_lip ..).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hL,inv_eq_one_div]
  exact div_le_div_of_nonneg_right (coreDistance_bond A e) hL.le

/-- All changed bonds, including bonds crossing either trace of the interpolation layer. -/
def collarTransitionEdges {d : ℕ} (B : Finset (Block.LatticeBond d))
    (η : Block.LatticePoint d → ℝ) :=
  B.filter fun e => min (η e.1) (η (Block.bondTip e)) < 1 ∧ 0 < max (η e.1) (η (Block.bondTip e))

/-- The physical distance-to-core collar. The finite bond set may include every pin-crossing
bond. The site set contains their transition endpoints and each listed intermediate site.
The selected competitor jointly satisfies the trace, exchange and four-well estimates. -/
theorem physical_distance_collar (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset (Block.LatticePoint d)) (L : ℝ), 2 ≤ L →
      ∀ (B : Finset (Block.LatticeBond d)) (V : Finset (Block.LatticePoint d))
        (u : Block.LatticePoint d → Real.Angle) (p : Real.Angle), p ∈ fourWells →
      let η := collarWeight A L
      let E := collarTransitionEdges B η
      let T := V.filter fun x => 0 < η x ∧ η x < 1
      let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
      ∃ y : Block.LatticePoint d → Real.Angle,
        (∀ x, coreDistance A x ≤ 2*L → y x=p) ∧
        (∀ x, 3*L ≤ coreDistance A x → y x=u x) ∧ (∀ x, u x=p → y x=p) ∧
        (∑ x ∈ T, Metric.infDist (y x) fourWells ^ 2) ≤ 64*Real.pi^2*∑ x ∈ T, chordSquared (u x) p ∧
        (∑ e ∈ E, chordSquared (y e.1) (y (Block.bondTip e))) ≤
          C*(1+Real.log L)*((∑ e ∈ E, chordSquared (u e.1) (u (Block.bondTip e))) +
            L⁻¹^2*∑ x ∈ S, chordSquared (u x) p) := by
  classical
  obtain ⟨C,hC,h⟩ := lattice_circle_collar d
  refine ⟨C,hC,?_⟩
  intro A L hL B V u p hp η E T S
  have hL' : 0<L := by linarith
  have hS (e) (he : e ∈ E) : e.1 ∈ S ∧ Block.bondTip e ∈ S :=
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
     Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
  obtain ⟨y,hy₀,hy₁,hpin,hdev,hgrad⟩ := h E S p u η L hL (collarWeight_bounds A L) hS
    (fun e _ => collarWeight_bond A hL' e)
  exact ⟨y,fun x hx => hy₀ x (collarWeight_zero A hL' hx),
    fun x hx => hy₁ x (collarWeight_one A hL' hx),hpin,trial_well_cost T hp u y (fun x _ => hdev x),hgrad⟩

/-- Exchange and four-well parts of the physical label cost for the *same* trial.
Outside the transition band, inner bonds are flat and outer bonds retain their inputs. -/
theorem physical_collar_label_budget (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset (Block.LatticePoint d)) (L : ℝ), 2 ≤ L →
      ∀ (B : Finset (Block.LatticeBond d)) (V : Finset (Block.LatticePoint d))
        (u : Block.LatticePoint d → Real.Angle) (p : Real.Angle), p ∈ fourWells →
      let η := collarWeight A L
      let E := collarTransitionEdges B η
      let T := V.filter fun x => 0 < η x ∧ η x < 1
      let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
      ∃ y : Block.LatticePoint d → Real.Angle,
        (∀ x, coreDistance A x ≤ 2*L → y x=p) ∧
        (∀ x, 3*L ≤ coreDistance A x → y x=u x) ∧ (∀ x, u x=p → y x=p) ∧
        (∑ e ∈ E, (principalBond (y e.1) (y (Block.bondTip e)))^2) +
          L⁻¹^2*∑ x ∈ T, Metric.infDist (y x) fourWells ^ 2 ≤
          C*(1+Real.log L)*((∑ e ∈ E, (principalBond (u e.1) (u (Block.bondTip e)))^2) +
            L⁻¹^2*∑ x ∈ S, chordSquared (u x) p) := by
  classical
  obtain ⟨K,hK,hh⟩ := physical_distance_collar d
  let k := Real.pi^2/4
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hπ : 0 ≤ 64*Real.pi^2 := by positivity
  refine ⟨k*K+64*Real.pi^2,by dsimp [k]; positivity,?_⟩
  intro A L hL B V u p hp η E T S
  obtain ⟨y,h0,h1,hpin,hpot,hgrad⟩ := hh A L hL B V u p hp
  refine ⟨y,h0,h1,hpin,?_⟩
  let G := ∑ e ∈ E, (principalBond (u e.1) (u (Block.bondTip e)))^2
  let P := L⁻¹^2*∑ x ∈ S, chordSquared (u x) p
  let F := (1+Real.log L)*(G+P)
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by unfold chordSquared; positivity)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ L)
  have hPF : P ≤ F := (le_add_of_nonneg_left hG).trans
    (le_mul_of_one_le_left (add_nonneg hG hP) (by linarith))
  have hnew : (∑ e ∈ E, (principalBond (y e.1) (y (Block.bondTip e)))^2) ≤ k*(K*F) := by
    calc
      _ ≤ ∑ e ∈ E, k*chordSquared (y e.1) (y (Block.bondTip e)) := by
        exact Finset.sum_le_sum fun e _ => (principalBond_sq_dist ..).le.trans (angle_cost_le_chord ..)
      _ ≤ k*(K*(1+Real.log L)*((∑ e ∈ E, chordSquared (u e.1) (u (Block.bondTip e)))+P)) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgrad hk
      _ ≤ _ := by
        dsimp only [F]
        rw [← mul_assoc K]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add_right (Finset.sum_le_sum (fun e _ => chord_le_principalBond_sq ..)) P) (by positivity)) hk
  have hT : T ⊆ S := Finset.subset_union_right
  have hp' := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x => chordSquared (u x) p) hT
    (fun _ _ _ => by unfold chordSquared; positivity)
  have hV : L⁻¹^2 * (∑ x ∈ T, Metric.infDist (y x) fourWells ^ 2) ≤ (64*Real.pi^2)*F := by
    apply (mul_le_mul_of_nonneg_left hpot (sq_nonneg L⁻¹)).trans
    calc
      _ = (64*Real.pi^2)*(L⁻¹^2*∑ x ∈ T, chordSquared (u x) p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp' (sq_nonneg L⁻¹)).trans hPF) hπ
  apply (add_le_add hnew hV).trans_eq
  dsimp only [F,G,P]
  ring

end
end RFHeisenberg.Collar
