import RFHeisenberg.ImageReflection
import RFHeisenberg.MassiveColumn

namespace RFHeisenberg.KilledWalk
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {d N : ℕ}

/-- Lattice points between the physical pinning planes (inclusive). -/
def InPinnedBox (N : ℕ) (x : Grid d) : Prop := ∀ i, -1 ≤ x i ∧ x i ≤ N

theorem gridSite_interior (x : Site d N) (i : Fin d) :
    0 ≤ gridSite x i ∧ gridSite x i < N := by
  simp only [gridSite, Nat.cast_nonneg, Nat.cast_lt, true_and, Fin.is_lt]

theorem gridSite_mem_box (x : Site d N) : InPinnedBox N (gridSite x) := by
  intro i; have := gridSite_interior x i; omega

theorem step_gridSite_mem_box (x : Site d N) (s : Direction d) :
    InPinnedBox N (step (gridSite x) s) := by
  intro i
  have := gridSite_interior x i
  by_cases he : i=s.1
  · subst i; cases h : s.2 <;> simp [step,h] <;> omega
  · simp [step,Function.update_of_ne he]; omega

private theorem gridSite_inj' : Function.Injective (gridSite (d:=d) (N:=N)) := by
  intro x y h; funext i; apply Fin.ext
  have he := congrFun h i
  change ((x i).val:ℤ) = ((y i).val:ℤ) at he
  exact_mod_cast he

def boxPointMass (N : ℕ) (x : Grid d) (u : Site d N) : ℝ := if x = gridSite u then 1 else 0

theorem boxPointMass_gridSite (x : Site d N) : boxPointMass N (gridSite x) = Pi.single x 1 := by
  funext u
  simp [boxPointMass,Pi.single_apply,gridSite_inj'.eq_iff,eq_comm]

/-- Evaluate the actual reciprocal Dirichlet matrix between two lattice point masses.
The point mass of a pin (or any exterior point) is zero. -/
def boxDirichletGreen (N : ℕ) (m : ℝ) (x y : Grid d) : ℝ :=
  boxPointMass N y ⬝ᵥ ((pinnedMassive d N (2*d+m))⁻¹ *ᵥ boxPointMass N x)

theorem boxDirichletGreen_gridSite (hd : 0 < d) {m : ℝ} (hm : 0 ≤ m) (x y : Site d N) :
    boxDirichletGreen N m (gridSite x) (gridSite y) = (pinnedMassive d N (2*d+m))⁻¹ x y := by
  rw [boxDirichletGreen,boxPointMass_gridSite,boxPointMass_gridSite,Matrix.mulVec_single_one,
    single_one_dotProduct]
  exact massiveColumn_symm hd hm y x

/-- Absolute convergence required to apply the finite-difference operator termwise. -/
def ImageSummable (d N : ℕ) (m : ℝ) : Prop :=
  ∀ (x y : Grid d), InPinnedBox N x → InPinnedBox N y → ∀ σ : Fin d → Bool,
    Summable (fun k : Grid d => latticeMassiveGreen m 0 (imageOffset N x y σ k))

private theorem imageGreen_equation (hd : 0 < d) {m : ℝ} (hm : 0 < m)
    (hs : ImageSummable d N m) (x : Grid d) (hx : InPinnedBox N x) (u : Site d N) :
    (2*(d:ℝ)+m)*imageGreen N m x (gridSite u) -
      ∑ s : Direction d, imageGreen N m x (step (gridSite u) s) = boxPointMass N x u := by
  classical
  let b := 2*(d:ℝ)+m
  let G (σ : Fin d → Bool) (y : Grid d) (k : Grid d) := latticeMassiveGreen m 0 (imageOffset N x y σ k)
  have hterm (σ : Fin d → Bool) (k : Grid d) :
      b*G σ (gridSite u) k - ∑ s : Direction d, G σ (step (gridSite u) s) k =
        if imageOffset N x (gridSite u) σ k = 0 then 1 else 0 := by
    dsimp only [G]
    simp_rw [imageOffset_step_right]
    have he := Equiv.sum_comp (imageDirection_involutive σ).toPerm (fun s =>
      latticeMassiveGreen m 0 (step (imageOffset N x (gridSite u) σ k) s))
    change (∑ s, latticeMassiveGreen m 0 (step _ (imageDirection σ s))) = _ at he
    rw [he]
    simp_rw [latticeMassiveGreen_symm m 0]
    exact latticeMassiveGreen_equation hd hm _ _
  have hsingle (σ : Fin d → Bool) :
      b*(∑' k, G σ (gridSite u) k) - ∑ s : Direction d, ∑' k, G σ (step (gridSite u) s) k =
        if σ = (fun _ => false) then boxPointMass N x u else 0 := by
    have h₀ : Summable (G σ (gridSite u)) := hs x _ hx (gridSite_mem_box u) σ
    have hstep (s : Direction d) : Summable (G σ (step (gridSite u) s)) :=
      hs x _ hx (step_gridSite_mem_box u s) σ
    rw [← tsum_mul_left,← Summable.tsum_finsetSum (fun s _ => hstep s),
      ← (h₀.mul_left b).tsum_sub (summable_sum (fun s _ => hstep s))]
    simp_rw [hterm, imageOffset_zero_iff x _ hx (gridSite_interior u)]
    by_cases he : x = gridSite u <;> by_cases hf : σ = fun _ => false <;>
      simp [he,hf,boxPointMass]
  change b*(∑ σ, imageSign σ * ∑' k, G σ (gridSite u) k) -
    ∑ s : Direction d, ∑ σ, imageSign σ * ∑' k, G σ (step (gridSite u) s) k = _
  rw [Finset.mul_sum,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ),
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ σ : Fin d → Bool, imageSign σ *
        (b*(∑' k, G σ (gridSite u) k) - ∑ s : Direction d, ∑' k, G σ (step (gridSite u) s) k) := by
          apply Finset.sum_congr rfl; intros; ring
    _ = _ := by simp [hsingle,mul_ite,imageSign]

private theorem option_neighbors (f : Grid d → ℝ)
    (hp : ∀ (z : Grid d) (j : Fin d), z j = -1 ∨ z j = N → f z = 0)
    (u : Site d N) (i : Fin d) :
    (nextSite u i).elim 0 (fun v => f (gridSite v)) + (prevSite u i).elim 0 (fun v => f (gridSite v)) =
    f (step (gridSite u) (i,true)) + f (step (gridSite u) (i,false)) := by
  congr 1
  · unfold nextSite
    split
    next h =>
      simp only [Option.elim_some]
      congr 1; funext j; by_cases e : j=i
      · subst j; simp [step,gridSite]
      · simp [step,gridSite,Function.update_of_ne e]
    next h =>
      apply (hp _ i (Or.inr ?_)).symm
      have := (u i).isLt; simp [step,gridSite]; omega
  · unfold prevSite
    split
    next h =>
      simp only [Option.elim_some]
      congr 1; funext j; by_cases e : j=i
      · subst j; simp [step,gridSite]; omega
      · simp [step,gridSite,Function.update_of_ne e]
    next h =>
      apply (hp _ i (Or.inl ?_)).symm
      simp [step,gridSite]; omega

/-- The signed image series is the actual zero-extended Dirichlet resolvent on the closed box. -/
theorem imageGreen_eq_boxDirichletGreen (hd : 0 < d) {m : ℝ} (hm : 0 < m)
    (hs : ImageSummable d N m) (x y : Grid d) (hx : InPinnedBox N x) (hy : InPinnedBox N y) :
    imageGreen N m x y = boxDirichletGreen N m x y := by
  classical
  let A := pinnedMassive d N (2*d+m)
  let v (u : Site d N) := imageGreen N m x (gridSite u)
  have hA : A *ᵥ v = boxPointMass N x := by
    funext u
    simp only [A,pinnedMassive,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul,pinnedAdjacency_mulVec]
    have he := imageGreen_equation hd hm hs x hx u
    rw [Fintype.sum_prod_type] at he
    simpa only [Fintype.sum_bool,v,option_neighbors _ (imageGreen_pin m x)] using he
  have hi : A⁻¹ * A = 1 := by
    dsimp [A]
    rw [pinnedMassive_inv_neumann (by linarith : 2*(d:ℝ)<2*d+m)]
    exact pinnedNeumann_mul_massive (by linarith)
  have hv : A⁻¹ *ᵥ boxPointMass N x = v := by
    rw [← hA,Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
  by_cases hy' : ∀ i, 0 ≤ y i ∧ y i < N
  · let u : Site d N := fun i => ⟨(y i).toNat,by have := hy' i; omega⟩
    have hu : gridSite u = y := by funext i; simp [gridSite,u,(hy' i).1]
    rw [← hu,boxDirichletGreen,boxPointMass_gridSite,single_one_dotProduct]
    exact (congrFun hv u).symm
  · push_neg at hy'
    obtain ⟨i,hi'⟩ := hy'
    have hyi := hy i
    have hpin : y i = -1 ∨ y i = N := by omega
    have hzero : boxPointMass N y = 0 := by
      funext u
      have hn : y ≠ gridSite u := by
        intro he; have := congrFun he i; have := gridSite_interior u i; omega
      simp [boxPointMass,hn]
    rw [imageGreen_pin m x y i hpin,boxDirichletGreen,hzero,zero_dotProduct]

end
end RFHeisenberg.KilledWalk
