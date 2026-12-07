import RFHeisenberg.RelativeImageDecay

/-! The mixed image sum solves the local massive equation on a normal bond component. -/

namespace RFHeisenberg.KilledWalk
noncomputable section
open scoped BigOperators
variable {d N : ℕ}

/-- Positions of oriented positive bonds, including the bond from -1 to 0
in the normal coordinate. -/
def InBondBox (N : ℕ) (j : Fin d) (x : Grid d) : Prop :=
  ∀ i, (if i=j then -1 else 0) ≤ x i ∧ x i < N

theorem InBondBox.mem_box {j : Fin d} {x : Grid d} (hx : InBondBox N j x) : InPinnedBox N x := by
  intro i; have hi := hx i
  split at hi <;> omega

theorem InBondBox.step_mem_box {j : Fin d} {x : Grid d} (hx : InBondBox N j x) :
    InPinnedBox N (step x (j,true)) := by
  intro i
  by_cases he : i=j
  · subst i; have h := hx j; simp [step] at *; omega
  · simpa [step,Function.update_of_ne he] using hx.mem_box i

private theorem mixed_coordinate (j i : Fin d) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d) :
    mixedImageOffset N j x y σ k i = x i - y i
      + (if σ i then 2*(y i+1)+(if i=j then 1 else 0) else 0) - 2*((N:ℤ)+1)*k i := by
  by_cases he : i=j
  · subst i; cases hs : σ j <;> simp [mixedImageOffset,imageOffset,step,hs] <;> ring
  · cases hs : σ j <;> cases hs' : σ i <;>
      simp [mixedImageOffset,imageOffset,step,he,hs,hs'] <;> ring

theorem mixedImageOffset_zero_iff (j : Fin d) (x y : Grid d) (hx : InBondBox N j x)
    (hy : InBondBox N j y) (σ : Fin d → Bool) (k : Grid d) :
    mixedImageOffset N j x y σ k = 0 ↔ x=y ∧ σ=(fun _ => false) ∧ k=0 := by
  constructor
  · intro h
    have one (i : Fin d) : x i=y i ∧ σ i=false ∧ k i=0 := by
      have hc : mixedImageOffset N j x y σ k i = 0 := congrFun h i
      rw [mixed_coordinate] at hc
      have hi := hx i
      have hj := hy i
      have hp : 0 ≤ 2*((N:ℤ)+1) := by omega
      have hk : k i=0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hn | hn
        · have hl := mul_le_mul_of_nonneg_left (show k i ≤ -1 by omega) hp
          by_cases e : i=j <;> cases hs : σ i <;>
            simp only [e,hs,if_true,if_false,Bool.false_eq_true,mul_neg,mul_one] at hi hj hc hl <;> omega
        · have hl := mul_le_mul_of_nonneg_left (show 1 ≤ k i by omega) hp
          by_cases e : i=j <;> cases hs : σ i <;>
            simp only [e,hs,if_true,if_false,Bool.false_eq_true,mul_one] at hi hj hc hl <;> omega
      by_cases e : i=j <;> cases hs : σ i <;> simp_all <;> omega
    exact ⟨funext fun i => (one i).1,funext fun i => (one i).2.1,funext fun i => (one i).2.2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    funext i
    simp [mixed_coordinate]

/-- Massive lattice recurrence of the periodized image kernel before imposing
the odd tangential and even normal boundary identifications. -/
theorem mixedImageGreen_equation (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (j : Fin d) (x y : Grid d) (hx : InBondBox N j x) (hy : InBondBox N j y) :
    (2*(d:ℝ)+μ^2)*mixedImageGreen N j (μ^2) x y -
      ∑ s : Direction d, mixedImageGreen N j (μ^2) x (step y s) = if x=y then 1 else 0 := by
  classical
  let b := 2*(d:ℝ)+μ^2
  let G (σ : Fin d → Bool) (v : Grid d) (k : Grid d) :=
    latticeMassiveGreen (μ^2) 0 (mixedImageOffset N j x v σ k)
  have hs (σ : Fin d → Bool) (v : Grid d) : Summable (G σ v) :=
    (imageGreenDiff_summable hd N hμ h₁ _ v σ [] (by simp)).of_abs
  have hterm (σ : Fin d → Bool) (k : Grid d) :
      b*G σ y k - ∑ s : Direction d, G σ (step y s) k =
        if mixedImageOffset N j x y σ k = 0 then 1 else 0 := by
    dsimp only [G]
    simp_rw [mixedImageOffset_step_right]
    have he := Equiv.sum_comp (imageDirection_involutive σ).toPerm (fun s =>
      latticeMassiveGreen (μ^2) 0 (step (mixedImageOffset N j x y σ k) s))
    change (∑ s, latticeMassiveGreen (μ^2) 0 (step _ (imageDirection σ s))) = _ at he
    rw [he]
    simp_rw [latticeMassiveGreen_symm (μ^2) 0]
    exact latticeMassiveGreen_equation (by omega) (sq_pos_of_pos hμ) _ _
  have hsingle (σ : Fin d → Bool) :
      b*(∑' k, G σ y k) - ∑ s : Direction d, ∑' k, G σ (step y s) k =
        if x=y ∧ σ=(fun _ => false) then 1 else 0 := by
    rw [← tsum_mul_left,← Summable.tsum_finsetSum (fun s _ => hs σ (step y s)),
      ← ((hs σ y).mul_left b).tsum_sub (summable_sum (fun s _ => hs σ (step y s)))]
    simp_rw [hterm,mixedImageOffset_zero_iff j x y hx hy]
    by_cases hxy : x=y <;> by_cases hσ : σ=(fun _ => false) <;> simp [hxy,hσ]
  change b*(∑ σ, mixedImageSign j σ * ∑' k, G σ y k) -
    ∑ s : Direction d, ∑ σ, mixedImageSign j σ * ∑' k, G σ (step y s) k = _
  rw [Finset.mul_sum,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ),← Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  calc _ = ∑ σ : Fin d → Bool, mixedImageSign j σ *
      (b*(∑' k, G σ y k) - ∑ s : Direction d, ∑' k, G σ (step y s) k) := by
          apply Finset.sum_congr rfl; intros; ring
       _ = _ := by
          simp_rw [hsingle]
          by_cases he : x=y <;> simp [he,mul_ite,mixedImageSign,imageSign]

private def toggle (i : Fin d) (σ : Fin d → Bool) := Function.update σ i (!(σ i))

private theorem toggle_inv (i : Fin d) : Function.Involutive (toggle i) := by
  intro σ; funext l
  by_cases h : l=i
  · subst l; simp [toggle]
  · simp [toggle,h]

private theorem dirichlet_toggle (i : Fin d) (σ : Fin d → Bool) :
    imageSign (toggle i σ) = -imageSign σ := by
  classical
  unfold imageSign
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : (∏ l ∈ Finset.univ.erase i, if toggle i σ l then (-1:ℝ) else 1) =
      ∏ l ∈ Finset.univ.erase i, if σ l then (-1:ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [toggle, Finset.ne_of_mem_erase hl]
  rw [he]
  cases h : σ i <;> simp [toggle,h]

private theorem mixed_toggle (i j : Fin d) (σ : Fin d → Bool) :
    mixedImageSign j (toggle i σ) = (if i=j then 1 else -1)*mixedImageSign j σ := by
  simp only [mixedImageSign,dirichlet_toggle]
  by_cases e : i=j
  · subst i; cases h : σ j <;> simp [toggle,h]
  · simp [toggle,Ne.symm e,e]

/-- Reflection in a normal midplane is even. Reflection in a transverse pin plane
is odd. The integer period parameter selects the lower or upper mirror. -/
theorem mixedImageGreen_reflection (j i : Fin d) (m : ℝ) (x y : Grid d) (b : ℤ) :
    let v := Function.update y i (-2 - (if i=j then 1 else 0) - y i + 2*((N:ℤ)+1)*b)
    mixedImageGreen N j m x v = (if i=j then 1 else -1)*mixedImageGreen N j m x y := by
  classical
  let v := Function.update y i (-2 - (if i=j then 1 else 0) - y i + 2*((N:ℤ)+1)*b)
  let F (w : Grid d) (σ : Fin d → Bool) := ∑' k, latticeMassiveGreen m 0 (mixedImageOffset N j x w σ k)
  have hF (σ : Fin d → Bool) : F v (toggle i σ) = F y σ := by
    let t : Grid d := Pi.single i (if σ i then -b else b)
    unfold F
    rw [← (Equiv.addRight t).tsum_eq (fun k => latticeMassiveGreen m 0
      (mixedImageOffset N j x v (toggle i σ) k))]
    apply tsum_congr
    intro k
    congr 1
    funext l
    rw [mixed_coordinate,mixed_coordinate]
    by_cases el : l=i
    · subst l
      by_cases e : i=j
      · subst j; cases h : σ i <;> simp [toggle,v,t,h] <;> ring
      · cases h : σ i <;> simp [toggle,v,t,h,e] <;> ring
    · simp [toggle,v,t,el]
  change (∑ σ, mixedImageSign j σ * F v σ) = (if i=j then 1 else -1)*∑ σ, mixedImageSign j σ * F y σ
  rw [← (Equiv.sum_comp (toggle_inv i).toPerm (fun σ => mixedImageSign j σ * F v σ)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change mixedImageSign j (toggle i σ)*F v (toggle i σ) = _
  rw [mixed_toggle,hF,mul_assoc]

theorem mixedImageGreen_transverse_pin (j i : Fin d) (hij : i≠j) (m : ℝ) (x y : Grid d)
    (hy : y i = -1 ∨ y i = N) : mixedImageGreen N j m x y = 0 := by
  let b : ℤ := if y i = -1 then 0 else 1
  have he : -2-(if i=j then 1 else 0)-y i+2*((N:ℤ)+1)*b = y i := by
    rcases hy with hy | hy
    · simp [b,hij,hy]
    · have hn : (N:ℤ)≠ -1 := by omega
      simp [b,hij,hy,hn]; ring
  have h := mixedImageGreen_reflection (N:=N) j i m x y b
  dsimp only at h
  rw [he,Function.update_eq_self,if_neg hij,neg_one_mul] at h
  linarith

theorem mixedImageGreen_normal_lower (j : Fin d) (m : ℝ) (x y : Grid d) (hy : y j = -1) :
    mixedImageGreen N j m x (step y (j,false)) = mixedImageGreen N j m x y := by
  have h := mixedImageGreen_reflection (N:=N) j j m x y 0
  dsimp only at h
  have he : -2-(if j=j then 1 else 0)-y j+2*((N:ℤ)+1)*0 = y j + -1 := by simp [hy]
  rw [he,if_pos rfl,one_mul] at h
  exact h

theorem mixedImageGreen_normal_upper (j : Fin d) (m : ℝ) (x y : Grid d) (hy : y j = (N:ℤ)-1) :
    mixedImageGreen N j m x (step y (j,true)) = mixedImageGreen N j m x y := by
  have h := mixedImageGreen_reflection (N:=N) j j m x y 1
  have he : -2-(if j=j then 1 else 0)-y j+2*((N:ℤ)+1)*1 = y j+1 := by simp [hy]; ring
  dsimp only at h
  rw [he,if_pos rfl,one_mul] at h
  exact h

end
end RFHeisenberg.KilledWalk
