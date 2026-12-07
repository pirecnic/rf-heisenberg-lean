import RFHeisenberg.ImageDecay
import RFHeisenberg.ImageResolvent

/-! Spatial differences of the actual massive Dirichlet inverse on the closed pinned box. -/

namespace RFHeisenberg.KilledWalk
noncomputable section
open scoped BigOperators
variable {d N : ℕ}

/-- A step in either endpoint of a two-point kernel. -/
abbrev EndpointStep (d : ℕ) := Direction d ⊕ Direction d

def moveEndpoint : EndpointStep d → Grid d × Grid d → Grid d × Grid d
  | .inl s, (x,y) => (step x s,y)
  | .inr s, (x,y) => (x,step y s)

/-- Iterated forward differences in the specified physical directions and endpoints. -/
def endpointDiff (f : Grid d → Grid d → ℝ) :
    List (EndpointStep d) → Grid d × Grid d → ℝ
  | [], p => f p.1 p.2
  | s :: ss, p => endpointDiff f ss (moveEndpoint s p) - endpointDiff f ss p

/-- Every vertex used to evaluate this stencil lies in the closed box, including the pin planes. -/
def StencilInBox (N : ℕ) : List (EndpointStep d) → Grid d × Grid d → Prop
  | [], p => InPinnedBox N p.1 ∧ InPinnedBox N p.2
  | s :: ss, p => StencilInBox N ss (moveEndpoint s p) ∧ StencilInBox N ss p

private theorem stencil_mem {p : Grid d × Grid d} {ss : List (EndpointStep d)}
    (h : StencilInBox N ss p) : InPinnedBox N p.1 ∧ InPinnedBox N p.2 := by
  induction ss with
  | nil => exact h
  | cons s ss ih => exact ih h.2

private def directionFor (σ : Fin d → Bool) : EndpointStep d → Direction d
  | .inl s => s
  | .inr s => imageDirection σ s

private theorem move_offset (s : EndpointStep d) (p : Grid d × Grid d) (σ : Fin d → Bool)
    (k : Grid d) : imageOffset N (moveEndpoint s p).1 (moveEndpoint s p).2 σ k =
      imageOffset N p.1 p.2 σ k + step 0 (directionFor σ s) := by
  rcases p with ⟨x,y⟩
  cases s <;> simp only [moveEndpoint,directionFor,imageOffset_step_left,imageOffset_step_right] <;>
    exact step_translation _ _

private theorem image_summable (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1) :
    ImageSummable d N (μ^2) := by
  intro x y _ _ σ
  exact (imageGreenDiff_summable hd N hμ h₁ x y σ [] (by simp)).of_abs

/-- An unconditioned image formula for the true physical inverse throughout the closed box. -/
theorem finiteDirichlet_image_formula (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (x y : Grid d) (hx : InPinnedBox N x) (hy : InPinnedBox N y) :
    boxDirichletGreen N (μ^2) x y = imageGreen N (μ^2) x y :=
  (imageGreen_eq_boxDirichletGreen (by omega) (sq_pos_of_pos hμ) (image_summable hd hμ h₁) x y hx hy).symm

private theorem image_diff_formula (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (ss : List (EndpointStep d)) (hn : ss.length ≤ 2) (p : Grid d × Grid d) :
    endpointDiff (imageGreen N (μ^2)) ss p =
      ∑ σ : Fin d → Bool, imageSign σ * ∑' k : Grid d,
        latticeGreenDiff (μ^2) ((ss.map (directionFor σ)).map (step 0)) (imageOffset N p.1 p.2 σ k) := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih =>
    have hn' : ss.length ≤ 2 := by simp at hn; omega
    have hs (p : Grid d × Grid d) (σ : Fin d → Bool) :
        Summable (fun k => latticeGreenDiff (μ^2) ((ss.map (directionFor σ)).map (step 0))
          (imageOffset N p.1 p.2 σ k)) :=
      (imageGreenDiff_summable hd N hμ h₁ _ _ _ _ (by simpa)).of_abs
    rw [endpointDiff,ih hn',ih hn',← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← mul_sub,← (hs (moveEndpoint s p) σ).tsum_sub (hs p σ)]
    congr 1
    apply tsum_congr
    intro k
    simp [latticeGreenDiff,move_offset]

private theorem box_diff_formula (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (ss : List (EndpointStep d)) (p : Grid d × Grid d) (hp : StencilInBox N ss p) :
    endpointDiff (boxDirichletGreen N (μ^2)) ss p = endpointDiff (imageGreen N (μ^2)) ss p := by
  induction ss generalizing p with
  | nil => exact finiteDirichlet_image_formula hd hμ h₁ _ _ hp.1 hp.2
  | cons s ss ih => exact congrArg₂ (· - ·) (ih _ hp.1) (ih _ hp.2)

/-- Uniform finite-volume M.7 for signed spatial differences through order two. Any
combination of source and target directions is allowed, including stencils incident on pins. -/
theorem finiteDirichletGreenDiff_M7 (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → 1 ≤ μ*N →
      ∀ (ss : List (EndpointStep d)), ss.length ≤ 2 → ∀ x y : Grid d,
      StencilInBox N ss (x,y) → let r := ‖fun i => ((x i - y i : ℤ) : ℝ)‖
      |endpointDiff (boxDirichletGreen N (μ^2)) ss (x,y)| ≤
        C*(1+r)^(2-(d:ℝ)-ss.length)*Real.exp (-μ*r/64) := by
  obtain ⟨C,hC,hb⟩ := imageGreenDiff_sum d hd
  refine ⟨C,hC,?_⟩
  intro N μ hμ h₁ hm ss hn x y hp
  dsimp only
  rw [box_diff_formula hd hμ h₁ ss _ hp,image_diff_formula hd hμ h₁ ss hn]
  have hmemb := stencil_mem hp
  apply le_trans _ (hb hμ h₁ hm x y hmemb.1 hmemb.2 ss.length hn
    (fun σ _ => ss.map (directionFor σ)) (by simp))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [abs_mul,abs_imageSign,one_mul]
  let F (k : Grid d) := latticeGreenDiff (μ^2) ((ss.map (directionFor σ)).map (step 0))
    (imageOffset N x y σ k)
  change |∑' k, F k| ≤ ∑' k, |F k|
  have hF : Summable (fun k => |F k|) :=
    imageGreenDiff_summable hd N hμ h₁ x y σ (ss.map (directionFor σ)) (by simpa)
  exact norm_tsum_le_tsum_norm (f := F) hF

end
end RFHeisenberg.KilledWalk
