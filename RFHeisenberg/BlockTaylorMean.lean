import RFHeisenberg.BlockDiagonalExpansion
import RFHeisenberg.BlockReadQuadratic

/-! Averaging the actual finite-read Taylor polynomial. Its first and third
coefficients integrate to zero for each sample before disorder averaging. -/
namespace RFHeisenberg
open Real MeasureTheory KilledWalk
noncomputable section
variable {d N : ℕ}

def readEnergyFourthAt (μ : ℝ) (r : ℕ) (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N))
    (g : Field d N) (s : ℝ) : ℝ :=
  let u (j : ℕ) := blockReadJet j μ r g s
  let b (j : ℕ) := pinnedGradient (u j)
  (∑ e∈E, ((b 2 e)^2/2+b 1 e*b 3 e-(b 1 e)^4/24))+
    ∑ x∈P, (longitudinal g s x*u 1 x*u 2 x+transverse g s x*(u 1 x)^3/6-transverse g s x*u 3 x)

def readEnergyTaylorAt (μ t : ℝ) (r : ℕ) (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N))
    (g : Field d N) (s : ℝ) : ℝ :=
  (∑ e∈E,readBondTaylor t (fun j => pinnedGradient (blockReadJet j μ r g s) e))+
    ∑ x∈P,readSiteTaylor t (longitudinal g s x) (transverse g s x) (fun j => blockReadJet j μ r g s x)

theorem blockReadJet_angular_interpolation (hd : 5≤d) {j : ℕ} (hj : 1≤j ∧ j≤4)
    (μ : ℝ) (r : ℕ) (g : Field d N) (x : Site d N) (s : ℝ) : blockReadJet j μ r g s x =
      ∑ i : Fin (j+1), blockReadJet j μ r g (angularNode i) x*angularCardinal j i s := by
  have splitj : (j=1 ∨ j=2) ∨ (j=3 ∨ j=4) := by omega
  have interp (s : ℝ) : blockReadJet j μ r g s x =
      ∑ i : Fin (j+1), blockReadJet j μ r g (angularNode i) x*angularCardinal j i s := by
    let F (s : ℝ) := physicalResponseOfOrder g μ s j x
    let R (s : ℝ) := higherReadError j μ s x r g
    have hF : F s = ∑ i : Fin (j+1), F (angularNode i)*angularCardinal j i s := by
      rcases splitj with h|h
      · exact lowResponse_interpolation h .. 
      · exact physical_response_interpolation h ..
    have hR : R s = ∑ i : Fin (j+1), R (angularNode i)*angularCardinal j i s := by
      rcases splitj with h|h
      · exact lowRead_interpolation hd h .. 
      · exact higherReadError_interpolation h ..
    have he (s) : blockReadJet j μ r g s x = F s-R s := by dsimp [F,R,higherReadError,blockReadJet];ring
    simp only [he,hF,hR,sub_mul,Finset.sum_sub_distrib]
  exact interp s

theorem blockReadJet_angular_continuous (hd : 5≤d) {j : ℕ} (hj : 1≤j ∧ j≤4)
    (μ : ℝ) (r : ℕ) (g : Field d N) (x : Site d N) :
    Continuous (fun s => blockReadJet j μ r g s x) := by
  have eq := funext (blockReadJet_angular_interpolation hd hj μ r g x)
  rw [eq]
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (angularCardinal_smooth (v:=1) j i).continuous)

theorem readEnergyTaylorAt_continuous (hd : 5≤d) (μ t : ℝ) (r : ℕ)
    (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)) (g : Field d N) :
    Continuous (readEnergyTaylorAt μ t r P E g) := by
  have hu (j : ℕ) (hj : 1≤j ∧ j≤4) (x : Site d N) := blockReadJet_angular_continuous hd hj μ r g x
  have hb (j : ℕ) (hj : 1≤j ∧ j≤4) (e : PinnedEdgeSlot d N) :
      Continuous (fun s => pinnedGradient (blockReadJet j μ r g s) e) := by
    simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ (fun x _ => continuous_const.mul (hu j hj x))
  unfold readEnergyTaylorAt
  apply Continuous.add
  · apply continuous_finset_sum;intro e _
    have hb₁ := hb 1 (by decide) e;have hb₂ := hb 2 (by decide) e;have hb₃ := hb 3 (by decide) e
    dsimp only [readBondTaylor];fun_prop (disch := decide)
  · apply continuous_finset_sum;intro x _
    have hu₁ := hu 1 (by decide) x;have hu₂ := hu 2 (by decide) x;have hu₃ := hu 3 (by decide) x
    dsimp only [readSiteTaylor,longitudinal,transverse];fun_prop (disch := decide)

theorem readEnergyTaylorAt_mean (hd : 5≤d) (μ t : ℝ) (r : ℕ)
    (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)) (g : Field d N) :
    endpointMean (readEnergyTaylorAt μ t r P E g) =
      t^2*readBlockQuadratic μ r P E g+t^4*endpointMean (readEnergyFourthAt μ r P E g) := by
  let u (j : ℕ) (x : Site d N) s := blockReadJet j μ r g s x
  let b (j : ℕ) (e : PinnedEdgeSlot d N) s := pinnedGradient (blockReadJet j μ r g s) e
  let f (x : Site d N) s := longitudinal g s x
  let a (x : Site d N) s := transverse g s x
  let F s := -∑ x∈P, f x s
  let Q s := (∑ e∈E,(b 1 e s)^2/2)-∑ x∈P,a x s*u 1 x s
  let T s := (∑ e∈E,b 1 e s*b 2 e s)+∑ x∈P,(f x s*(u 1 x s)^2/2-a x s*u 2 x s)
  let B := readEnergyFourthAt μ r P E g
  have he s : readEnergyTaylorAt μ t r P E g s = t*F s+t^2*Q s+t^3*T s+t^4*B s := by
    dsimp only [readEnergyTaylorAt,F,Q,T,B,readEnergyFourthAt,readSiteTaylor,readBondTaylor,u,b,f,a]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,neg_mul,
      Finset.sum_neg_distrib];ring
  have cu (j : ℕ) (hj : 1≤j ∧ j≤4) x : Continuous (u j x) := blockReadJet_angular_continuous hd hj ..
  have cb (j : ℕ) (hj : 1≤j ∧ j≤4) e : Continuous (b j e) := by
    dsimp only [b];simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ (fun x _ => continuous_const.mul (cu j hj x))
  have cu₁ := cu 1 (by decide);have cu₂ := cu 2 (by decide);have cu₃ := cu 3 (by decide)
  have cb₁ := cb 1 (by decide);have cb₂ := cb 2 (by decide);have cb₃ := cb 3 (by decide)
  have cf (x : Site d N) : Continuous (f x) := by dsimp [f,longitudinal];fun_prop
  have ca (x : Site d N) : Continuous (a x) := by dsimp [a,transverse];fun_prop
  have hF : Continuous F := (continuous_finset_sum _ (fun x _ => cf x)).neg
  have hQ : Continuous Q := (continuous_finset_sum _ (fun e _ => ((cb₁ e).pow 2).div_const 2)).sub
    (continuous_finset_sum _ (fun x _ => (ca x).mul (cu₁ x)))
  have hT : Continuous T := (continuous_finset_sum _ (fun e _ => (cb₁ e).mul (cb₂ e))).add
    (continuous_finset_sum _ (fun x _ => (((cf x).mul ((cu₁ x).pow 2)).div_const 2).sub ((ca x).mul (cu₂ x))))
  have hB : Continuous B := by
    apply Continuous.add
    · exact continuous_finset_sum _ (fun e _ => ((((cb₂ e).pow 2).div_const 2).add
        ((cb₁ e).mul (cb₃ e))).sub (((cb₁ e).pow 4).div_const 24))
    · exact continuous_finset_sum _ (fun x _ => ((((cf x).mul (cu₁ x)).mul (cu₂ x)).add
        (((ca x).mul ((cu₁ x).pow 3)).div_const 6)).sub ((ca x).mul (cu₃ x)))
  have hadd (l m : ℝ → ℝ) (hl : Continuous l) (hm : Continuous m) :
      endpointMean (fun s => l s+m s)=endpointMean l+endpointMean m := by
    simp only [endpointMean,intervalIntegral.integral_add (hl.intervalIntegrable _ _) (hm.intervalIntegrable _ _),add_div]
  have hmul (k : ℝ) (m : ℝ → ℝ) : endpointMean (fun s => k*m s)=k*endpointMean m := by
    simp only [endpointMean,intervalIntegral.integral_const_mul];ring
  obtain ⟨h₁,h₃⟩ := blockRead_odd_energy_coefficients g μ r P E
  change endpointMean F=0 at h₁
  change endpointMean T=0 at h₃
  change _=t^2*endpointMean Q+t^4*endpointMean B
  rw [funext he,hadd _ _ (by fun_prop) (continuous_const.mul hB),hadd _ _ (by fun_prop)
    (continuous_const.mul hT),hadd _ _ (continuous_const.mul hF) (continuous_const.mul hQ)]
  simp only [hmul,h₁,h₃,mul_zero,add_zero,zero_add]

end
end RFHeisenberg
