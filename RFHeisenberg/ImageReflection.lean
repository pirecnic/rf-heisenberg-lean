import RFHeisenberg.ImageGeometry
import RFHeisenberg.HeatGreenDifference
import RFHeisenberg.WalkGreenMoments

namespace RFHeisenberg.KilledWalk
noncomputable section
open scoped BigOperators
variable {d N : ℕ}

def imageSign (σ : Fin d → Bool) : ℝ := ∏ i, if σ i then -1 else 1

theorem abs_imageSign (σ : Fin d → Bool) : |imageSign σ| = 1 := by
  rw [imageSign, Finset.abs_prod]
  simp [apply_ite abs]

def imageGreen (N : ℕ) (m : ℝ) (x y : Grid d) : ℝ :=
  ∑ σ : Fin d → Bool, imageSign σ * ∑' k : Grid d,
    latticeMassiveGreen m 0 (imageOffset N x y σ k)

private def flipImage (j : Fin d) (σ : Fin d → Bool) : Fin d → Bool :=
  Function.update σ j (!(σ j))

private theorem flip_involutive (j : Fin d) : Function.Involutive (flipImage j) := by
  intro σ
  funext i
  by_cases h : i = j
  · subst i; simp [flipImage]
  · simp [flipImage,Function.update_of_ne h]

private theorem sign_flip (j : Fin d) (σ : Fin d → Bool) :
    imageSign (flipImage j σ) = -imageSign σ := by
  classical
  unfold imageSign
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hprod : (∏ i ∈ Finset.univ.erase j, (if flipImage j σ i then (-1:ℝ) else 1)) =
      ∏ i ∈ Finset.univ.erase j, (if σ i then (-1:ℝ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [flipImage,Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  cases h : σ j <;> simp [flipImage,h]

private theorem offset_flip (x y : Grid d) (j : Fin d) (hy : y j = -1 ∨ y j = N)
    (σ : Fin d → Bool) (k : Grid d) :
    imageOffset N x y (flipImage j σ)
      (k + Pi.single j (if y j = -1 then 0 else if σ j then -1 else 1)) =
      imageOffset N x y σ k := by
  funext i
  by_cases h : i = j
  · subst i
    rcases hy with hy | hy
    · simp [imageOffset,flipImage,hy]
    · have hn : (N : ℤ) ≠ -1 := by omega
      cases hs : σ j <;> simp [imageOffset,flipImage,hy,hs,hn] <;> ring
  · simp [imageOffset,flipImage,Function.update_of_ne h,Pi.single_eq_of_ne h]

/-- Opposite image signs enforce either physical pin, including all intersections of faces. -/
theorem imageGreen_pin (m : ℝ) (x y : Grid d) (j : Fin d) (hy : y j = -1 ∨ y j = N) :
    imageGreen N m x y = 0 := by
  classical
  let F (σ : Fin d → Bool) := ∑' k : Grid d, latticeMassiveGreen m 0 (imageOffset N x y σ k)
  have hf (σ) : F (flipImage j σ) = F σ := by
    let t : Grid d := Pi.single j (if y j = -1 then 0 else if σ j then -1 else 1)
    unfold F
    rw [← (Equiv.addRight t).tsum_eq (fun k => latticeMassiveGreen m 0
      (imageOffset N x y (flipImage j σ) k))]
    exact tsum_congr fun k => congrArg _ (offset_flip x y j hy σ k)
  have he := Equiv.sum_comp (flip_involutive j).toPerm (fun σ => imageSign σ * F σ)
  change (∑ σ, imageSign (flipImage j σ) * F (flipImage j σ)) = ∑ σ, imageSign σ * F σ at he
  simp_rw [sign_flip,hf,neg_mul,Finset.sum_neg_distrib] at he
  change ∑ σ, imageSign σ * F σ = 0
  linarith

/-- Reflect the direction of a step in the second endpoint. -/
def imageDirection (σ : Fin d → Bool) (s : Direction d) : Direction d :=
  (s.1, if σ s.1 then s.2 else !s.2)

theorem imageDirection_involutive (σ : Fin d → Bool) : Function.Involutive (imageDirection σ) := by
  rintro ⟨i,b⟩
  cases h : σ i <;> simp [imageDirection,h]

theorem imageOffset_step_right (N : ℕ) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d)
    (s : Direction d) :
    imageOffset N x (step y s) σ k = step (imageOffset N x y σ k) (imageDirection σ s) := by
  rcases s with ⟨i,b⟩
  funext j
  by_cases h : j = i
  · subst j
    cases hs : σ i <;> cases b <;> simp [imageOffset,step,imageDirection,hs] <;> ring
  · simp [imageOffset,step,imageDirection,Function.update_of_ne h]

theorem imageOffset_step_left (N : ℕ) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d)
    (s : Direction d) :
    imageOffset N (step x s) y σ k = step (imageOffset N x y σ k) s := by
  funext j
  by_cases h : j = s.1
  · subst j; simp [imageOffset,step]; ring
  · simp [imageOffset,step,Function.update_of_ne h]

private lemma scalar_image_zero (n : ℕ) (x y k : ℤ) (b : Bool)
    (hx : -1 ≤ x ∧ x ≤ n) (hy : 0 ≤ y ∧ y < n)
    (he : x - ((if b then -(y+1) else y+1) - 1 + 2*((n:ℤ)+1)*k) = 0) :
    x = y ∧ b = false ∧ k = 0 := by
  have hp : 0 ≤ 2*((n:ℤ)+1) := by omega
  have hk : k = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hle := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> omega
    · have hle := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hp
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> omega
  subst k
  cases b <;> simp_all <;> omega

theorem imageOffset_zero_iff (x y : Grid d) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ N)
    (hy : ∀ i, 0 ≤ y i ∧ y i < N) (σ : Fin d → Bool) (k : Grid d) :
    imageOffset N x y σ k = 0 ↔ x = y ∧ σ = (fun _ => false) ∧ k = 0 := by
  constructor
  · intro h
    have ha i := scalar_image_zero N (x i) (y i) (k i) (σ i) (hx i) (hy i) (congrFun h i)
    exact ⟨funext fun i => (ha i).1,funext fun i => (ha i).2.1,funext fun i => (ha i).2.2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    funext i; simp [imageOffset]

theorem latticeMassiveGreen_symm (m : ℝ) (a c : Grid d) :
    latticeMassiveGreen m a c = latticeMassiveGreen m c a := by
  unfold latticeMassiveGreen
  congr 1
  exact tsum_congr fun n => congrArg _ (freeProbability_symm n a c)

end
end RFHeisenberg.KilledWalk
