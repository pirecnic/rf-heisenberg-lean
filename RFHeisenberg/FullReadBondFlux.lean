import RFHeisenberg.CutoffBondFlux
import RFHeisenberg.CorrectedSiteTorque

/-! Cutoff and read replacement of the physical angular mean bond flux in (NF.7). -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section
variable {d N : ℕ}

/-- The conditional read introduces exactly zero error when its radius covers
the box. Both localization and rejection use the actual sample on the bond. -/
theorem physical_full_read_bond_flux_error (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ)
    (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
      ∀ (r : ℕ) (e : PinnedEdgeSlot d N), ∃ Y : Field d N → ℝ,
        Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∀ g, |physicalCorrectedBondFlux μ t δ r e g-
          correctionBondFlux (fun x => rawAngleCorrection μ t x g) e| ≤
          (t^5+if N≤r then 0 else t*exp (-(μ/256*r)))*Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨b,hb,Hb⟩ := full_read_correction_error d hd v
  obtain ⟨c,hc,Hc⟩ := physical_fifth_cutoff_error d hd hδ v
  let a := 2^(2*v+2)*(c+b)
  have ha : 0≤a := by dsimp [a]; positivity
  refine ⟨((1+2*(1+δ))*max 1 a)^(2*v+2),by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r e
  have hC (x : Site d N) (g : Field d N) : ContDiff ℝ 1 (rawAngleCorrection μ t x g) := by
    rw [← localAngleCorrection_full_box μ t x (le_refl N) g]
    exact localAngleCorrection_C1 (by omega) μ t N x g
  apply physical_flux_replacement_moment (by omega) μ t hδ.le r e v a _ _ hC
  intro x
  obtain ⟨U,hU,U₀,HU,IU⟩ := Hb hm hμ hN ht ht₁ r x
  obtain ⟨W,hW,W₀,HW,IW⟩ := Hc hm hμ hN ht ht₁ r x
  refine ⟨fun g => W g+U g,hW.add hU,fun g => add_nonneg (W₀ g) (U₀ g),?_,?_⟩
  · intro g s
    by_cases hr : N≤r
    · have h := HW g s
      rw [localAngleCorrection_full_box μ t x hr g] at h
      have hscale := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (U₀ g) : W g≤_)
        (pow_nonneg ht 5)
      simpa only [if_pos hr,add_zero] using And.intro (h.1.trans hscale) (h.2.trans hscale)
    · rw [if_neg hr]
      have join {A B C : ℝ} (h₁ : |A-B|≤t^5*W g) (h₂ : |C-B|≤t*exp (-(μ/256*r))*U g) :
          |A-C|≤(t^5+t*exp (-(μ/256*r)))*(W g+U g) := by
        rw [abs_sub_comm C B] at h₂
        have h := (abs_sub_le A B C).trans (add_le_add h₁ h₂)
        have hp := mul_nonneg (pow_nonneg ht 5) (U₀ g)
        have hq := mul_nonneg (mul_nonneg ht (exp_pos (-(μ/256*r))).le) (W₀ g)
        exact h.trans (by linarith only [hp,hq])
      exact ⟨join (HW g s).1 (HU g s).1, join (HW g s).2 (HU g s).2⟩
  · exact budget_sum_moment v hc hb W₀ U₀ (integrable_continuous_square (by norm_num) (hW.pow _))
      (integrable_continuous_square (by norm_num) (hU.pow _)) IW IU

end
end RFHeisenberg
