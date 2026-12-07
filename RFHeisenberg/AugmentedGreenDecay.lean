import RFHeisenberg.FiniteIncidenceGreen
import RFHeisenberg.AngularInverseJet
import RFHeisenberg.LocalFirstResponse

/-! # Decay for both kinds of rows of the augmented gradient

The extra site rows carry the factor μ. Half of the exponential bound
pays for one such factor and converts it to a further power of distance.
-/
namespace RFHeisenberg
open Matrix Real KilledWalk
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def rowSite : AngularMassSlot d N → Site d N := Sum.elim Prod.fst id

def massiveEnvelope (j : ℕ) (h μ : ℝ) (x y : Site d N) :=
  spatialKernel j (gridSite y-gridSite x)*exp (-μ*(responseRadius x y:ℝ)/h)

private theorem radius_symm (x y : Site d N) : responseRadius x y=responseRadius y x := by
  unfold responseRadius gridRadius
  congr 1
  funext i
  change (gridSite y i-gridSite x i).natAbs = (gridSite x i-gridSite y i).natAbs
  rw [← neg_sub (gridSite x i) (gridSite y i),Int.natAbs_neg]

theorem massiveEnvelope_symm (j : ℕ) (h μ : ℝ) (x y : Site d N) :
    massiveEnvelope j h μ x y=massiveEnvelope j h μ y x := by
  change (1+(responseRadius x y:ℝ))^((j:ℝ)-d)*_ = (1+(responseRadius y x:ℝ))^((j:ℝ)-d)*_
  simp only [radius_symm x y]

private theorem envelope_mono (j : ℕ) {h : ℝ} (hh : 0<h) {μ : ℝ} (hm : 0≤μ) (x y : Site d N) :
    massiveEnvelope j h μ x y ≤ massiveEnvelope j (2*h) μ x y := by
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by positivity) _)
  apply exp_le_exp.mpr
  have hv : 0≤μ*(responseRadius x y:ℝ) := by positivity
  field_simp [hh.ne']
  linarith

theorem envelope_mass (j : ℕ) {h : ℝ} (hh : 0<h) {μ : ℝ} (hm : 0≤μ) (hμ : μ≤1)
    (x y : Site d N) :
    μ*massiveEnvelope (j+1) h μ x y ≤ (1+2*h)*massiveEnvelope j (2*h) μ x y := by
  let r : ℝ := responseRadius x y
  have hr : 0≤r := Nat.cast_nonneg _
  let v := μ*r/(2*h)
  have hv : 0≤v := by dsimp [v]; positivity
  have h1 : μ*(1+r) ≤ (1+2*h)*exp v := by
    have hh1 := one_le_exp hv
    have hh2 := add_one_le_exp v
    have he : (2*h)*v=μ*r := by dsimp [v]; field_simp
    nlinarith only [he,hh1,hμ,mul_le_mul_of_nonneg_left (show v≤exp v by linarith) (show 0≤2*h by positivity)]
  have he : -μ*r/h = -v+-v := by dsimp [v]; ring
  have he' : -μ*r/(2*h) = -v := by dsimp [v]; ring
  have hbase : 0<1+r := by positivity
  change μ*((1+r)^((↑(j+1):ℝ)-d)*exp (-μ*r/h)) ≤ (1+2*h)*((1+r)^((j:ℝ)-d)*exp (-μ*r/(2*h)))
  rw [show (↑(j+1):ℝ)-d=((j:ℝ)-d)+1 by push_cast;ring,rpow_add_one hbase.ne',he,he',exp_add]
  have heprod : exp v*exp (-v)=1 := by rw [← exp_add];simp
  have H := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1+r)^((j:ℝ)-d)*exp (-v)*exp (-v))
  calc
    _ ≤ (1+2*h)*exp v*((1+r)^((j:ℝ)-d)*exp (-v)*exp (-v)) := by convert H using 1 <;> ring
    _ = _ := by linear_combination (1+2*h)*(1+r)^((j:ℝ)-d)*exp (-v)*(heprod)

private theorem angularGreen_symmetric (hd : 0<d) (μ : ℝ) :
    (angularOperator d N μ)⁻¹ᵀ=(angularOperator d N μ)⁻¹ := by
  ext x y
  exact massiveColumn_symm hd (sq_nonneg μ) y x

private theorem augmentedRow (μ : ℝ) (G : Matrix (Site d N) (Site d N) ℝ)
    (i : AngularMassSlot d N) (x : Site d N) :
    (angularMassGradient d N μ * G) i x = i.elim
      (fun e => (pinnedIncidence d N * G) e x) (fun y => μ*G y x) := by
  cases i with
  | inl e => rfl
  | inr y => simp [angularMassGradient,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

private theorem augmentedRows (μ : ℝ) (G : Matrix (Site d N) (Site d N) ℝ) (hG : Gᵀ=G)
    (i j : AngularMassSlot d N) :
    let D := angularMassGradient d N μ
    (D*G*Dᵀ) i j = i.elim
      (fun e => j.elim (fun f => (pinnedIncidence d N * G * (pinnedIncidence d N)ᵀ) e f)
        (fun y => μ*(pinnedIncidence d N * G) e y))
      (fun x => j.elim (fun e => μ*(pinnedIncidence d N * G) e x) (fun y => μ^2*G x y)) := by
  dsimp only
  have hsym (x y) : G x y=G y x := congrFun (congrFun hG y) x
  cases i with
  | inl e =>
    cases j with
    | inl f => rfl
    | inr y => simp [Matrix.mul_apply,angularMassGradient,Matrix.one_apply,mul_ite]
               <;> ring
  | inr x =>
    cases j with
    | inl f =>
      rw [Matrix.mul_apply]
      simp only [augmentedRow,Sum.elim_inr,Sum.elim_inl,Matrix.transpose_apply]
      change (∑ k, (μ*G x k)*pinnedIncidence d N f k) = μ*(∑ k, pinnedIncidence d N f k*G k x)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [hsym x k]; ring
    | inr y =>
      simp [Matrix.mul_apply,angularMassGradient,Matrix.one_apply,mul_ite,ite_mul,pow_two,mul_assoc,mul_comm,mul_left_comm]

theorem physical_augmented_green_bounds (d : ℕ) (hd : 2<d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      let G := (angularOperator d N μ)⁻¹
      let D := angularMassGradient d N μ
      (∀ x y, |G x y| ≤ C*massiveEnvelope 2 256 μ x y) ∧
      (∀ i y, |(D*G) i y| ≤ C*massiveEnvelope 1 256 μ (rowSite i) y) ∧
      (∀ i j, |(D*G*Dᵀ) i j| ≤ C*massiveEnvelope 0 256 μ (rowSite i) (rowSite j)) := by
  obtain ⟨b,hb,h⟩ := finiteDirichletGreenDiff_M7 d hd
  obtain ⟨a,ha,h'⟩ := pinnedIncidence_green_M7 d hd
  let B := max a b
  have hB : 0<B := ha.trans_le (le_max_left ..)
  refine ⟨B*129*257,by positivity,?_⟩
  intro N μ hm hμ hN
  let G := (angularOperator d N μ)⁻¹
  have major {v : ℝ} (j : ℕ) (x y : Site d N) (hv : |v|≤B*massiveEnvelope j 64 μ x y) :
      |v| ≤ B*129*257*massiveEnvelope j 256 μ x y := by
    have h₁ := envelope_mono j (by norm_num : 0<(64:ℝ)) hm.le x y
    have h₂ := envelope_mono j (by norm_num : 0<(128:ℝ)) hm.le x y
    norm_num at h₁ h₂
    exact hv.trans (mul_le_mul (by linarith : B≤B*129*257) (h₁.trans h₂)
      (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le) (by positivity))
  have pay {v : ℝ} (j : ℕ) (x y : Site d N) (hv : |v|≤B*massiveEnvelope (j+1) 64 μ x y) :
      |μ*v| ≤ B*129*massiveEnvelope j 128 μ x y := by
    rw [abs_mul,abs_of_pos hm]
    have H := envelope_mass j (by norm_num : 0<(64:ℝ)) hm.le hμ x y
    norm_num at H
    calc _ ≤ B*(μ*massiveEnvelope (j+1) 64 μ x y) := by
           exact (mul_le_mul_of_nonneg_left hv hm.le).trans_eq (by ring)
         _ ≤ _ := (mul_le_mul_of_nonneg_left H hB.le).trans_eq (by ring)
  have widen {v : ℝ} (j : ℕ) (x y : Site d N) (hv : |v|≤B*129*massiveEnvelope j 128 μ x y) :
      |v| ≤ B*129*257*massiveEnvelope j 256 μ x y := by
    have H := envelope_mono j (by norm_num : 0<(128:ℝ)) hm.le x y
    norm_num at H
    exact hv.trans (mul_le_mul (by linarith : B*129≤B*129*257) H
      (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le) (by positivity))
  have hg (x y : Site d N) : |G x y| ≤ B*massiveEnvelope 2 64 μ x y := by
    have he := h hm hμ hN [] (by simp) (gridSite y) (gridSite x) ⟨gridSite_mem_box y,gridSite_mem_box x⟩
    simp only [endpointDiff,boxDirichletGreen_gridSite (by omega : 0<d) (sq_nonneg μ),List.length_nil,
      Nat.cast_zero,sub_zero] at he
    let off := gridSite y-gridSite x
    change |massiveColumn d N (μ^2) y x| ≤ b*(1+‖fun i => (off i:ℝ)‖)^(2-(d:ℝ))*exp (-μ*‖fun i => (off i:ℝ)‖/64) at he
    rw [← gridRadius_eq_norm (z:=off) (by omega)] at he
    rw [← massiveColumn_symm (by omega : 0<d) (sq_nonneg μ) x y]
      at he
    have ht : |G x y| ≤ b*massiveEnvelope 2 64 μ x y := by
      simpa only [massiveEnvelope,spatialKernel,responseRadius,off,Nat.cast_ofNat,mul_assoc] using he
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right a b)
      (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le))
  have he (e : PinnedEdgeSlot d N) (y : Site d N) :
      |(pinnedIncidence d N*G) e y|≤ B*massiveEnvelope 1 64 μ e.1 y := by
    have H := (h' hm hμ hN).1 e y
    let off := gridSite y-gridSite e.1
    change |(pinnedIncidence d N*G) e y| ≤ a*(1+‖fun i => (off i:ℝ)‖)^(1-(d:ℝ))*exp (-μ*‖fun i => (off i:ℝ)‖/64) at H
    rw [← gridRadius_eq_norm (z:=off) (by omega)] at H
    have ht : |(pinnedIncidence d N*G) e y| ≤ a*massiveEnvelope 1 64 μ e.1 y := by
      simpa only [massiveEnvelope,spatialKernel,responseRadius,off,Nat.cast_one,mul_assoc] using H
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left a b)
      (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le))
  have hf (e f : PinnedEdgeSlot d N) :
      |(pinnedIncidence d N*G*(pinnedIncidence d N)ᵀ) e f|≤ B*massiveEnvelope 0 64 μ e.1 f.1 := by
    have H := (h' hm hμ hN).2 e f
    let off := gridSite f.1-gridSite e.1
    change |(pinnedIncidence d N*G*(pinnedIncidence d N)ᵀ) e f| ≤ a*(1+‖fun i => (off i:ℝ)‖)^(-(d:ℝ))*exp (-μ*‖fun i => (off i:ℝ)‖/64) at H
    rw [← gridRadius_eq_norm (z:=off) (by omega)] at H
    have ht : |(pinnedIncidence d N*G*(pinnedIncidence d N)ᵀ) e f| ≤
        a*massiveEnvelope 0 64 μ e.1 f.1 := by
      simpa only [massiveEnvelope,spatialKernel,responseRadius,off,Nat.cast_zero,zero_sub,mul_assoc] using H
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left a b)
      (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le))
  refine ⟨fun x y => major 2 x y (hg x y),?_,?_⟩
  · intro i y
    rw [augmentedRow]
    cases i with
    | inl e => exact major 1 _ _ (he e y)
    | inr x => exact widen 1 _ _ (pay 1 _ _ (hg x y))
  · intro i j
    rw [augmentedRows _ _ (angularGreen_symmetric (by omega) μ)]
    cases i with
    | inl e =>
      cases j with
      | inl f => exact major 0 _ _ (hf e f)
      | inr y => exact widen 0 _ _ (pay 0 _ _ (he e y))
    | inr x =>
      cases j with
      | inl e => simpa only [rowSite,Sum.elim_inl,Sum.elim_inr,id_eq,massiveEnvelope_symm 0 256 μ x e.1] using
                   widen 0 _ _ (pay 0 _ _ (he e x))
      | inr y =>
        have H := pay 1 x y (hg x y)
        have hm₂ := envelope_mass 0 (by norm_num : 0<(128:ℝ)) hm.le hμ x y
        norm_num at hm₂
        change |μ^2*G x y| ≤ B*129*257*massiveEnvelope 0 256 μ x y
        rw [sq,mul_assoc,abs_mul,abs_of_pos hm]
        calc _ ≤ (B*129)*(μ*massiveEnvelope 1 128 μ x y) :=
                 (mul_le_mul_of_nonneg_left H hm.le).trans_eq (by ring)
             _ ≤ _ := (mul_le_mul_of_nonneg_left hm₂ (by positivity : 0≤B*129)).trans_eq (by ring)

end
end RFHeisenberg
