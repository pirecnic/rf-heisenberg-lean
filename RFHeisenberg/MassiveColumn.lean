import RFHeisenberg.FourthOrder
import RFHeisenberg.PinnedNeighbors

/-! # Single-source Green bounds for (QD.2) and (QS.2)

The physical Dirichlet inverse is evaluated at `b = 2*d + μ²`. The source
maximum principle and the fourth-energy bound also cover zero mass.
-/

namespace RFHeisenberg
noncomputable section
open Matrix
open scoped Matrix
variable {d N : ℕ} {m : ℝ}

/-- `m` denotes the squared mass `μ²`, including zero. -/
def massiveColumn (d N : ℕ) (m : ℝ) (x : Site d N) : Site d N → ℝ :=
  (pinnedMassive d N (2*d+m))⁻¹ x

private theorem massive_posDef (hd : 0 < d) (hm : 0 ≤ m) :
    (pinnedMassive d N (2*d+m)).PosDef := by
  rw [pinnedMassive_eq, add_sub_cancel_left]
  exact (pinnedLaplacian_posDef hd).add_posSemidef (Matrix.PosSemidef.one.smul hm)

theorem massiveColumn_symm (hd : 0 < d) (hm : 0 ≤ m) (x y : Site d N) :
    massiveColumn d N m x y = massiveColumn d N m y x := by
  simpa only [massiveColumn,star_trivial] using (massive_posDef hd hm).inv.isHermitian.apply y x

/-- Weak point-source equation with physical edge differences and a mass term. -/
theorem massiveColumn_weak (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N) (f : Site d N → ℝ) :
    (∑ e, pinnedGradient (massiveColumn d N m x) e * pinnedGradient f e) +
      m * (∑ z, massiveColumn d N m x z * f z) = f x := by
  let A := pinnedMassive d N (2*d+m)
  let u := massiveColumn d N m x
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (massive_posDef hd hm).det_pos.ne')
  have hr : u ᵥ* A = Pi.single x 1 := by
    funext z
    change (A⁻¹ * A) x z = _
    rw [hinv]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have h := congrArg (fun w : Site d N → ℝ => w ⬝ᵥ f) hr
  simp only [A, pinnedMassive_eq, add_sub_cancel_left, Matrix.vecMul_add, Matrix.vecMul_smul,
    Matrix.vecMul_one, add_dotProduct, smul_dotProduct, smul_eq_mul, single_one_dotProduct] at h
  rw [pinnedGradient_pairing]
  exact h

theorem massiveColumn_energy (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N) :
    (∑ e, (pinnedGradient (massiveColumn d N m x) e)^2) +
      m * (∑ z, (massiveColumn d N m x z)^2) = massiveColumn d N m x x := by
  simpa only [pow_two] using massiveColumn_weak hd hm x (massiveColumn d N m x)

private theorem gradient_comp_mono (c : ℝ → ℝ) (hc : Monotone c) (hc0 : c 0 = 0)
    (u : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    0 ≤ pinnedGradient u e * pinnedGradient (c ∘ u) e := by
  have h (a b : ℝ) : 0 ≤ (a-b)*(c a-c b) := by
    rcases le_total a b with hab|hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (hc hab))
    · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hc hba))
  obtain ⟨z,i,slot⟩ := e
  cases slot <;> by_cases hz : (z i).val = 0 <;> cases hnext : nextSite z i <;>
    simp [pinnedGradient,hz,hnext,Function.comp_def] <;> first | exact h _ _ | simpa [hc0] using h (u z) 0

private theorem energy_comp_zero (c : ℝ → ℝ)
    (hc0 : c 0 = 0) (u : Site d N → ℝ) (hd : 0 < d)
    (he : ∀ e, pinnedGradient u e * pinnedGradient (c ∘ u) e = 0) : c ∘ u = 0 := by
  have hz : pinnedGradient (c ∘ u) = 0 := by
    funext e
    obtain ⟨z,i,slot⟩ := e
    have h := he (z,i,slot)
    cases slot <;> by_cases hh : (z i).val = 0 <;> cases hn : nextSite z i <;>
      simp [pinnedGradient,hh,hn,Function.comp_def] at h ⊢ <;>
      grind
  apply pinnedIncidence_injective hd
  rw [pinnedIncidence_mulVec, hz, Matrix.mulVec_zero]

private theorem cut_vanishes (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N)
    (c : ℝ → ℝ) (hc : Monotone c)
    (hc0 : c 0 = 0) (hsrc : c (massiveColumn d N m x x) ≤ 0) :
    c ∘ massiveColumn d N m x = 0 := by
  let u := massiveColumn d N m x
  have hweak := massiveColumn_weak hd hm x (c ∘ u)
  have hmass : 0 ≤ m*(∑ z, u z * c (u z)) := by
    apply mul_nonneg hm (Finset.sum_nonneg _)
    intro z _
    by_cases h : 0 ≤ u z
    · exact mul_nonneg h (hc0 ▸ hc h)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (hc0 ▸ hc (le_of_not_ge h))
  apply energy_comp_zero c hc0 u hd
  intro e
  have hn := gradient_comp_mono c hc hc0 u
  have hs := Finset.single_le_sum (s := Finset.univ) (fun j _ => hn j) (Finset.mem_univ e)
  change (∑ e, pinnedGradient u e * pinnedGradient (c ∘ u) e) + m*(∑ z, u z*c (u z)) = c (u x) at hweak
  change c (u x) ≤ 0 at hsrc
  linarith [hn e]

theorem massiveColumn_nonneg (hd : 0 < d) (hm : 0 ≤ m) (x y : Site d N) :
    0 ≤ massiveColumn d N m x y := by
  let c := fun t : ℝ => min t 0
  have h := cut_vanishes hd hm x c (fun _ _ h => min_le_min_right _ h)
    (by simp [c]) (min_le_right _ _)
  have hy := congrFun h y
  change min (massiveColumn d N m x y) 0 = 0 at hy
  exact min_eq_right_iff.mp hy

theorem massiveColumn_le_source (hd : 0 < d) (hm : 0 ≤ m) (x y : Site d N) :
    massiveColumn d N m x y ≤ massiveColumn d N m x x := by
  let a := massiveColumn d N m x x
  let c := fun t : ℝ => max (t-a) 0
  have ha : 0 ≤ a := massiveColumn_nonneg hd hm x x
  have h := cut_vanishes hd hm x c (fun _ _ h => max_le_max_right _ (sub_le_sub_right h _))
    (by simp [c,ha]) (by simp [c,a])
  have hy := congrFun h y
  change max (massiveColumn d N m x y-a) 0 = 0 at hy
  exact sub_nonpos.mp ((le_max_left _ _).trans hy.le)

/-- `W_x` in (QD.2), with zero extension on crossing bonds. -/
def massiveColumnFourth (d N : ℕ) (m : ℝ) (x : Site d N) : ℝ :=
  (∑ e, (pinnedGradient (massiveColumn d N m x) e)^4) + m* ∑ z, (massiveColumn d N m x z)^4

theorem massiveColumnFourth_le (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N) :
    massiveColumnFourth d N m x ≤ (massiveColumn d N m x x)^3 := by
  let u := massiveColumn d N m x
  let a := u x
  have hb (t : Option (Site d N)) : 0 ≤ t.elim 0 u ∧ t.elim 0 u ≤ a := by
    cases t with
    | none => exact ⟨le_rfl, massiveColumn_nonneg hd hm x x⟩
    | some y => exact ⟨massiveColumn_nonneg hd hm x y, massiveColumn_le_source hd hm x y⟩
  have hedge (e : PinnedEdgeSlot d N) : |pinnedGradient u e| ≤ a := by
    obtain ⟨y,i,b⟩ := e
    have hy := hb (some y)
    change 0 ≤ u y ∧ u y ≤ a at hy
    have hz := hb (nextSite y i)
    cases b <;> by_cases h : (y i).val = 0 <;> simp [pinnedGradient,h,abs_le] <;> grind
  let w : PinnedEdgeSlot d N ⊕ Site d N → ℝ := Sum.elim (fun _ => 1) (fun _ => m)
  let v : PinnedEdgeSlot d N ⊕ Site d N → ℝ := Sum.elim (pinnedGradient u) u
  have he := massiveColumn_energy hd hm x
  have hw := FourthOrder.fourth_energy_le w v a
    (fun i => by cases i <;> simp [w,hm])
    (fun i => by cases i with
                 | inl e => exact sq_le_sq.mpr ((hedge e).trans (le_abs_self a))
                 | inr z => exact pow_le_pow_left₀ (massiveColumn_nonneg hd hm x z) (massiveColumn_le_source hd hm x z) 2)
    (by simpa [w,v,a,u,Fintype.sum_sum_type,← Finset.mul_sum] using he)
  simpa [w,v,a,u,massiveColumnFourth,Fintype.sum_sum_type,← Finset.mul_sum] using hw

/-- The physical nonlinear source `P_x = Bᵀ (Bu_x)³ + m u_x³` in (QD.2). -/
def massiveCubicSource (d N : ℕ) (m : ℝ) (x : Site d N) : Site d N → ℝ :=
  let u := massiveColumn d N m x
  (pinnedIncidence d N)ᵀ *ᵥ (fun e => (pinnedGradient u e)^3) + m • (fun z => (u z)^3)

/-- The inverse applied to the cubic source, evaluated back at the pole, is
exactly the quartic energy. This is discrete integration by parts. -/
theorem massiveColumn_cubicSource_at_pole (m : ℝ) (x : Site d N) :
    ((pinnedMassive d N (2*d+m))⁻¹ *ᵥ massiveCubicSource d N m x) x = massiveColumnFourth d N m x := by
  let u := massiveColumn d N m x
  change u ⬝ᵥ ((pinnedIncidence d N)ᵀ *ᵥ (fun e => (pinnedGradient u e)^3) +
    m • (fun z => (u z)^3)) = _
  rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, pinnedIncidence_mulVec,
    dotProduct_smul]
  simp [dotProduct,massiveColumnFourth,u,pow_succ, mul_comm]

private theorem cubic_incoming (u : Site d N → ℝ) (x : Site d N) (i : Fin d) :
    (∑ y : Site d N, (if nextSite y i = some x then (1:ℝ) else 0) *
      (u y-(nextSite y i).elim 0 u)^3) = (prevSite x i).elim 0 (fun y => (u y-u x)^3) := by
  simp_rw [ite_mul, one_mul, zero_mul, nextSite_inverse]
  cases hp : prevSite x i with
  | none => simp
  | some y => simp [(nextSite_inverse (x := x) (y := y) i).mpr hp]

private theorem cubic_direction (u : Site d N → ℝ) (x : Site d N) (i : Fin d) :
    (∑ y : Site d N, ∑ k : Bool, pinnedIncidence d N (y,i,k) x * (pinnedGradient u (y,i,k))^3) =
      (u x-(nextSite x i).elim 0 u)^3 + (u x-(prevSite x i).elim 0 u)^3 := by
  classical
  let δ (y : Site d N) : ℝ := if y=x then 1 else 0
  have pos (y : Site d N) : pinnedIncidence d N (y,i,true) x = δ y -
      (if nextSite y i = some x then (1:ℝ) else 0) := by
    change (if y=x then (1:ℝ) else 0) - (nextSite y i).elim 0
      (fun z => if z=x then 1 else 0) = _
    cases nextSite y i <;> simp [δ]
  have neg (y : Site d N) : pinnedIncidence d N (y,i,false) x =
      δ y * (if (y i).val=0 then 1 else 0) := by
    change (if (y i).val = 0 then δ y else 0) = _
    by_cases h : (y i).val=0 <;> simp [h]
  simp only [Fintype.sum_bool,pos,neg,pinnedGradient,Bool.false_eq_true,↓reduceIte,
    sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,cubic_incoming]
  simp only [δ,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ]
  by_cases h : (x i).val=0
  · simp [prevSite,h]
  · have hh : 0 < (x i).val := Nat.pos_of_ne_zero h
    simp [prevSite,hh,h]
    ring

/-- Pointwise source bound used to reduce the nonlocal coefficient term to a
sum of cubes of the nonnegative Green entries. -/
theorem massiveCubicSource_le (hd : 0 < d) (hm : 0 ≤ m) (x y : Site d N) :
    massiveCubicSource d N m y x ≤ (2*d+m)*(massiveColumn d N m y x)^3 := by
  let u := massiveColumn d N m y
  have hopt (q : Option (Site d N)) : 0 ≤ q.elim 0 u := by
    cases q with
    | none => exact le_rfl
    | some z => exact massiveColumn_nonneg hd hm y z
  have hterm (q : Option (Site d N)) : (u x-q.elim 0 u)^3 ≤ (u x)^3 :=
    (show Odd 3 by decide).pow_le_pow.mpr (sub_le_self _ (hopt _))
  change (∑ e, pinnedIncidence d N e x * (pinnedGradient u e)^3) + m*(u x)^3 ≤ _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [cubic_direction]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    add_le_add (hterm (nextSite x i)) (hterm (prevSite x i)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change _ ≤ (2*(d:ℝ)+m)*(u x)^3
  linarith

theorem massiveColumn_diag_lower (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N) :
    1/(2*d+m) ≤ massiveColumn d N m x x := by
  let A := pinnedMassive d N (2*d+m)
  let u := massiveColumn d N m x
  have hinv : A*A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (massive_posDef hd hm).det_pos.ne')
  have hsource : (A *ᵥ u) x = 1 := by
    have hu : u = (fun z => A⁻¹ z x) := funext (massiveColumn_symm hd hm x)
    rw [hu]
    change (A*A⁻¹) x x = 1
    simp [hinv]
  have hpos : 0 ≤ (pinnedAdjacency d N *ᵥ u) x := Finset.sum_nonneg (fun z _ =>
    mul_nonneg (pinnedAdjacency_nonneg x z) (massiveColumn_nonneg hd hm x z))
  change (((2*(d:ℝ)+m) • (1 : Matrix (Site d N) _ ℝ) - pinnedAdjacency d N) *ᵥ u) x = 1 at hsource
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hsource
  change (2*(d:ℝ)+m)*u x - _ = 1 at hsource
  apply (div_le_iff₀ (show 0 < 2*(d:ℝ)+m by positivity)).mpr
  change 1 ≤ u x * (2*(d:ℝ)+m)
  linarith

/-- Green expression multiplying `sin(4s)` in (QD.2), using the square-field
fourth cumulant in microscopic units. -/
def massiveFourthCoefficient (d N : ℕ) (m : ℝ) (x : Site d N) : ℝ :=
  (-(2/15:ℝ)) * (-(2/3:ℝ)*(massiveColumn d N m x x)^3 + massiveColumnFourth d N m x/24 +
    (∑ y, massiveColumn d N m y y * massiveCubicSource d N m y x)/8)

/-- The remaining cubic-source estimate in (QS.1) gives the lower bound
on the concrete fourth-order coefficient. -/
theorem massiveFourthCoefficient_lower (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N)
    (hz : (∑ y, massiveColumn d N m y y * massiveCubicSource d N m y x) ≤
      4 * (massiveColumn d N m x x)^3) :
    (massiveColumn d N m x x)^3/60 ≤ massiveFourthCoefficient d N m x :=
  FourthOrder.coefficient_lower_bound _ _ _ (massiveColumnFourth_le hd hm x) hz

/-- (QS.2) reduced to the normalized cubic Green bound from (QS.1). Here
`B` is a uniform bound on the normalized Green diagonal `(2d+m) a_y`. -/
theorem massiveFourthCoefficient_of_cube_bound (hd : 0 < d) (hm : 0 ≤ m) (x : Site d N) (B : ℝ)
    (hdiag : ∀ y, (2*d+m)*massiveColumn d N m y y ≤ B)
    (hcube : B * (∑ y, ((2*d+m)*massiveColumn d N m y x)^3) ≤ 4) :
    1/(60*(2*d+m)^3) ≤ massiveFourthCoefficient d N m x := by
  let b : ℝ := 2*d+m
  let u := massiveColumn d N m
  have hb : 0 < b := by dsimp [b]; positivity
  have hl : 1/b ≤ u x x := massiveColumn_diag_lower hd hm x
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1/b) hl 3
  have hscaled : b^3*(∑ y, u y y * massiveCubicSource d N m y x) ≤ 4 := by
    calc
      _ = ∑ y, b^3*(u y y * massiveCubicSource d N m y x) := Finset.mul_sum ..
      _ ≤ ∑ y, B*(b*u y x)^3 := by
        apply Finset.sum_le_sum
        intro y _
        have hp := mul_le_mul_of_nonneg_left (massiveCubicSource_le hd hm x y)
          (massiveColumn_nonneg hd hm y y)
        calc
          _ ≤ b^3*(u y y*(b*(u y x)^3)) := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (b*u y y)*(b*u y x)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hdiag y) (pow_nonneg (mul_nonneg hb.le (massiveColumn_nonneg hd hm y x)) _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact hcube
  have hs : (∑ y, u y y * massiveCubicSource d N m y x) ≤ 4*(1/b)^3 := by
    rw [div_pow,one_pow,mul_one_div]
    exact (le_div_iff₀ (pow_pos hb 3)).mpr (by simpa only [mul_comm] using hscaled)
  calc
    1/(60*(2*d+m)^3) = (1/b)^3/60 := by
      change 1/(60*b^3) = (1/b)^3/60
      field_simp [hb.ne']
    _ ≤ (u x x)^3/60 := by linarith
    _ ≤ _ := massiveFourthCoefficient_lower hd hm x (hs.trans (by linarith))

end
end RFHeisenberg
