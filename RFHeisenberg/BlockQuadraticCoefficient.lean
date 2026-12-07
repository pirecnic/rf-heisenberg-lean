import RFHeisenberg.PhysicalBlockBaseline
import RFHeisenberg.CurrentAverage

/-! The untruncated coefficient (CB.1), including the angular factors 1/2
and 1/4, for actual pinned Green responses and arbitrary assigned live bonds. -/
namespace RFHeisenberg
noncomputable section
open Real MeasureTheory Matrix
variable {d N : ℕ}

def blockQuadraticField (μ : ℝ) (g : Field d N) (P : Finset (Site d N)) :=
  let Z (j : Fin 2) := (angularOperator d N μ)⁻¹ *ᵥ (fun y => g y j)
  0-(∑ x ∈ P, (g x 0*Z 0 x + g x 1*Z 1 x))/2

def blockQuadraticExchange (μ : ℝ) (g : Field d N) (edges : Finset (PinnedEdgeSlot d N)) :=
  let Z (j : Fin 2) := (angularOperator d N μ)⁻¹ *ᵥ (fun y => g y j)
  (∑ e ∈ edges, ((pinnedGradient (Z 0) e)^2+(pinnedGradient (Z 1) e)^2))/4

private theorem transverse_product_mean (a b c d : ℝ) :
    endpointMean (fun s => (-a*sin s+b*cos s)*(-c*sin s+d*cos s))=(a*c+b*d)/2 := by
  have H := angular_cross_mean b (-a) c d
  convert H using 1
  · congr 1;funext s;ring
  · ring

theorem blockQuadraticCoefficient_of_modes (g : Field d N) (P : Finset (Site d N))
    (edges : Finset (PinnedEdgeSlot d N)) (h : ℝ → Site d N → ℝ) (Z : Fin 2 → Site d N → ℝ)
    (hz : ∀ s x,h s x= -(Z 0 x)*sin s+(Z 1 x)*cos s) :
    endpointMean (fun s => (∑ e ∈ edges, (pinnedGradient (h s) e)^2/2)-
      ∑ x ∈ P, transverse g s x*h s x)=
      (0-(∑ x∈P,(g x 0*Z 0 x+g x 1*Z 1 x))/2)+
      (∑ e∈edges,((pinnedGradient (Z 0) e)^2+(pinnedGradient (Z 1) e)^2))/4 := by
  have hb (s : ℝ) (e : PinnedEdgeSlot d N) : pinnedGradient (h s) e =
      -(pinnedGradient (Z 0) e)*sin s+(pinnedGradient (Z 1) e)*cos s := by
    rcases e with ⟨x,i,b⟩
    cases b <;> cases H : nextSite x i <;> by_cases hl : (x i).val=0 <;>
      simp [pinnedGradient,H,hl,hz] <;> ring
  let f (x : Site d N) s := transverse g s x*h s x
  let b (e : PinnedEdgeSlot d N) s := (pinnedGradient (h s) e)^2/2
  have hfc x : Continuous (f x) := by simp only [f,transverse,hz];fun_prop
  have hbc e : Continuous (b e) := by simp only [b,hb];fun_prop
  have hf x : endpointMean (f x)=(g x 0*Z 0 x+g x 1*Z 1 x)/2 := by
    simp only [f,transverse,hz]
    exact transverse_product_mean ..
  have hB e : endpointMean (b e) = ((pinnedGradient (Z 0) e)^2+(pinnedGradient (Z 1) e)^2)/4 := by
    simp only [b,hb,endpointMean,intervalIntegral.integral_div]
    have H := transverse_product_mean (pinnedGradient (Z 0) e) (pinnedGradient (Z 1) e)
      (pinnedGradient (Z 0) e) (pinnedGradient (Z 1) e)
    simp only [endpointMean,←sq] at H
    linarith only [H,show
      (∫ x in 0..endpointPeriod, (-(pinnedGradient (Z 0) e)*sin x+(pinnedGradient (Z 1) e)*cos x)^2)/2/endpointPeriod =
      ((∫ x in 0..endpointPeriod, (-(pinnedGradient (Z 0) e)*sin x+(pinnedGradient (Z 1) e)*cos x)^2)/endpointPeriod)/2 by ring]
  change endpointMean (fun s => (∑ e ∈ edges, b e s)-(∑ x ∈ P, f x s))=_
  have hsum {ι : Type} (I : Finset ι) (v : ι → ℝ → ℝ) (hv : ∀ i, Continuous (v i)) :
      endpointMean (fun s => ∑ i ∈ I, v i s) = ∑ i ∈ I, endpointMean (v i) := by
    simp only [endpointMean,intervalIntegral.integral_finset_sum (fun i _ => (hv i).intervalIntegrable _ _),Finset.sum_div]
  have hs {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
      endpointMean (fun s => u s-v s)=endpointMean u-endpointMean v := by
    simp only [endpointMean,intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),sub_div]
  rw [hs (continuous_finset_sum edges (fun e _ => hbc e)) (continuous_finset_sum P (fun x _ => hfc x))]
  change endpointMean (fun s => ∑ e ∈ edges, b e s)-endpointMean (fun s => ∑ x ∈ P, f x s)=_
  rw [hsum edges b hbc,hsum P f hfc]
  simp only [hB,hf,←Finset.sum_div]
  ring

theorem blockQuadraticCoefficient_eq (μ : ℝ) (g : Field d N) (P : Finset (Site d N))
    (edges : Finset (PinnedEdgeSlot d N)) :
    let h (s : ℝ) := (pinnedAngularJet g μ s).first
    endpointMean (fun s => (∑ e ∈ edges, (pinnedGradient (h s) e)^2/2)-
      ∑ x ∈ P, transverse g s x*h s x)=
      blockQuadraticField μ g P+blockQuadraticExchange μ g edges := by
  intro h
  let Z (j : Fin 2) := (angularOperator d N μ)⁻¹ *ᵥ (fun y => g y j)
  exact blockQuadraticCoefficient_of_modes g P edges h Z (fun s x => firstAngular_response ..)

end
end RFHeisenberg
