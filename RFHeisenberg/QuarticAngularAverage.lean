import RFHeisenberg.AngularMeanMoments
import RFHeisenberg.BlockTaylorMean

/-! Joint continuity of the fourth local energy coefficient and its actual
angular mean under finite field reads. -/
namespace RFHeisenberg
open MeasureTheory Real Set KilledWalk
noncomputable section
variable {d N : ℕ}

theorem readJet_joint_continuous (hd : 5≤d) {j : ℕ} (hj : 1≤j ∧ j≤4) (μ : ℝ) (r : ℕ)
    (x : Site d N) : Continuous (fun gs : Field d N × ℝ => blockReadJet j μ r gs.1 gs.2 x) := by
  have sp : (j=1 ∨ j=2) ∨ (j=3 ∨ j=4) := by omega
  have hc (s : ℝ) : Continuous (fun g : Field d N => blockReadJet j μ r g s x) := by
    exact readBall_mean_continuous x r (fun h : Field d N => physicalResponseOfOrder h μ s j x) (by
      rcases sp with h|h
      · exact lowResponse_field_cont hd h ..
      · exact fixedResponse_continuous h ..)
  have eq := funext (fun gs : Field d N × ℝ => blockReadJet_angular_interpolation hd hj μ r gs.1 x gs.2)
  rw [eq]
  exact continuous_finset_sum _ (fun i _ => ((hc _).comp continuous_fst).mul
    ((angularCardinal_smooth (v:=1) j i).continuous.comp continuous_snd))

theorem readEnergyFourthAt_joint_continuous (hd : 5≤d) (μ : ℝ) (r : ℕ)
    (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)) :
    Continuous (fun gs : Field d N × ℝ => readEnergyFourthAt μ r P E gs.1 gs.2) := by
  let u j x (gs : Field d N × ℝ) := blockReadJet j μ r gs.1 gs.2 x
  let b j (e : PinnedEdgeSlot d N) (gs : Field d N × ℝ) := pinnedGradient (blockReadJet j μ r gs.1 gs.2) e
  have cu j (hj : 1≤j ∧ j≤4) x : Continuous (u j x) := readJet_joint_continuous hd hj μ r x
  have cb j (hj : 1≤j ∧ j≤4) e : Continuous (b j e) := by
    dsimp only [b];simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ fun x _ => continuous_const.mul (cu j hj x)
  have cu₁ := cu 1 (by decide); have cu₂ := cu 2 (by decide); have cu₃ := cu 3 (by decide)
  have cb₁ := cb 1 (by decide); have cb₂ := cb 2 (by decide); have cb₃ := cb 3 (by decide)
  have cf (x : Site d N) : Continuous (fun gs : Field d N × ℝ => longitudinal gs.1 gs.2 x) := by
    unfold longitudinal;fun_prop
  have ca (x : Site d N) : Continuous (fun gs : Field d N × ℝ => transverse gs.1 gs.2 x) := by
    unfold transverse;fun_prop
  apply Continuous.add
  · exact continuous_finset_sum _ (fun e _ => ((((cb₂ e).pow 2).div_const 2).add
      ((cb₁ e).mul (cb₃ e))).sub (((cb₁ e).pow 4).div_const 24))
  · exact continuous_finset_sum _ (fun x _ => ((((cf x).mul (cu₁ x)).mul (cu₂ x)).add
      (((ca x).mul ((cu₁ x).pow 3)).div_const 6)).sub ((ca x).mul (cu₃ x)))

theorem readFourthMean_continuous (hd : 5≤d) (μ : ℝ) (r : ℕ)
    (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)) :
    Continuous (fun g => endpointMean (readEnergyFourthAt μ r P E g)) := by
  have H := continuous_parametric_integral_of_continuous (μ:=volume) (f:=readEnergyFourthAt μ r P E)
    (readEnergyFourthAt_joint_continuous hd ..) (show IsCompact (Icc (0:ℝ) endpointPeriod) from isCompact_Icc)
  have hp : 0≤endpointPeriod := by unfold endpointPeriod;positivity
  simpa only [endpointMean,intervalIntegral.integral_of_le hp,integral_Icc_eq_integral_Ioc] using H.div_const endpointPeriod

end
end RFHeisenberg
