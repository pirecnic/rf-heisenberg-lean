import RFHeisenberg.ModelLemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # Inverting the sample-dependent corrected angle in (NF.1) -/

namespace RFHeisenberg
noncomputable section

def angularChange (v : ℝ → ℝ) (q : Real.Angle) : Real.Angle := q + (v q.toReal : ℝ)

theorem angularChange_coe (v : ℝ → ℝ) (hp : Function.Periodic v (2*Real.pi)) (x : ℝ) :
    angularChange v (x : Real.Angle) = ((x+v x : ℝ) : Real.Angle) := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.coe_toReal (x : Real.Angle))
  have hx : (x : Real.Angle).toReal = x+(k:ℝ)*(2*Real.pi) := by linarith
  simp [angularChange,hx,hp.int_mul k x]

theorem angularChange_bijective (v : ℝ → ℝ) {δ : ℝ} (hδ : δ < 1)
    (hp : Function.Periodic v (2*Real.pi)) (hd : Differentiable ℝ v)
    (h0 : ∀ x, |v x| ≤ δ) (h1 : ∀ x, |deriv v x| ≤ δ) :
    Function.Bijective (angularChange v) := by
  let T (x : ℝ) := x+v x
  have hder (x : ℝ) : HasDerivAt T (1+deriv v x) x := (hasDerivAt_id x).add (hd x).hasDerivAt
  have hmono : StrictMono T := strictMono_of_deriv_pos (fun x => by
    rw [(hder x).deriv]
    linarith only [(abs_le.mp (h1 x)).1,hδ])
  have honto : Function.Surjective T := by
    intro y
    apply mem_range_of_exists_le_of_exists_ge (continuous_id.add hd.continuous)
    · exact ⟨y-δ,by dsimp; linarith only [(abs_le.mp (h0 (y-δ))).2]⟩
    · exact ⟨y+δ,by dsimp; linarith only [(abs_le.mp (h0 (y+δ))).1]⟩
  constructor
  · intro a b hab
    induction a using Real.Angle.induction_on with | _ x =>
      induction b using Real.Angle.induction_on with | _ y =>
        rw [angularChange_coe v hp,angularChange_coe v hp] at hab
        obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hab
        have hxy : T x = T (y+(k:ℝ)*(2*Real.pi)) := by
          dsimp [T]
          rw [hp.int_mul k y]
          linarith only [hk]
        exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
          ⟨k,by linarith only [hmono.injective hxy]⟩
  · intro a
    induction a using Real.Angle.induction_on with | _ y =>
      obtain ⟨x,hx⟩ := honto y
      exact ⟨(x:Real.Angle),(angularChange_coe v hp x).trans (congrArg (fun r : ℝ => (r:Real.Angle)) hx)⟩

/-- Failing the local smallness test replaces the correction by the identity.
Both branches define bijections on the same physical circle. -/
def angularCutoffPasses (v : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ a b : ℝ, (∀ x, |v x| ≤ a) ∧ (∀ x, |deriv v x| ≤ b) ∧ a+b ≤ δ

theorem angularCutoffPasses_iff (v : ℝ → ℝ) (δ : ℝ)
    (hv : BddAbove (Set.range (fun x => |v x|)))
    (hd : BddAbove (Set.range (fun x => |deriv v x|))) :
    angularCutoffPasses v δ ↔ (⨆ x, |v x|) + (⨆ x, |deriv v x|) ≤ δ := by
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    exact (add_le_add (ciSup_le ha) (ciSup_le hb)).trans hab
  · intro h
    exact ⟨_,_,fun x => le_ciSup hv x,fun x => le_ciSup hd x,h⟩

def checkedAngularChange (v : ℝ → ℝ) (δ : ℝ) : Real.Angle → Real.Angle := by
  classical
  exact if angularCutoffPasses v δ then angularChange v else id

theorem checkedAngularChange_bijective (v : ℝ → ℝ) {δ : ℝ} (hδ : δ < 1)
    (hp : Function.Periodic v (2*Real.pi)) (hd : Differentiable ℝ v) :
    Function.Bijective (checkedAngularChange v δ) := by
  classical
  unfold checkedAngularChange
  split_ifs with h
  · obtain ⟨a,b,ha,hb,hab⟩ := h
    apply angularChange_bijective v hδ hp hd
    · intro x
      linarith only [ha x,hb x,hab,abs_nonneg (deriv v x)]
    · intro x
      linarith only [ha x,hb x,hab,abs_nonneg (v x)]
  · exact Function.bijective_id

end
end RFHeisenberg
