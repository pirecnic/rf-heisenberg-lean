import RFHeisenberg.LowFactorMoments
import RFHeisenberg.ResponseSquareBudget
import RFHeisenberg.FiniteInsertionPaths

/-! # Matrix entries and joint moments in the third field sensitivity

Each coefficient product is bounded before summing its deterministic
Green kernels. The entries at both ends use the same physical box.
-/
namespace RFHeisenberg
open Matrix MeasureTheory
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def firstInsertionEntry (D : Matrix (AngularMassSlot d N) (Site d N) ℝ)
    (G : Matrix (Site d N) (Site d N) ℝ) (c : AngularMassSlot d N → ℝ) (x z : Site d N) :=
  ∑ i, (D*G) i x * (D*G) i z * c i

def secondInsertionEntry (D : Matrix (AngularMassSlot d N) (Site d N) ℝ)
    (G : Matrix (Site d N) (Site d N) ℝ) (c b : AngularMassSlot d N → ℝ) (x z : Site d N) :=
  ∑ j, ∑ i, (D*G) i x * (D*G*Dᵀ) i j * (D*G) j z * (c i*b j)

theorem physical_first_insertion_entry (hd : 0<d) (μ : ℝ) (c : AngularMassSlot d N → ℝ)
    (x z : Site d N) :
    let G := (angularOperator d N μ)⁻¹
    (G*angularInsertion μ c*G) x z=firstInsertionEntry (angularMassGradient d N μ) G c x z := by
  let G := (angularOperator d N μ)⁻¹
  let D := angularMassGradient d N μ
  have hg : Gᵀ=G := by ext y w;exact massiveColumn_symm hd (sq_nonneg μ) w y
  have ht : G*Dᵀ=(D*G)ᵀ := by rw [Matrix.transpose_mul,hg]
  have he : G*angularInsertion μ c*G=(G*Dᵀ)*diagonal c*(D*G) := by simp only [angularInsertion,D,Matrix.mul_assoc]
  change (G*angularInsertion μ c*G) x z=_
  rw [he,ht,firstInsertionEntry,Matrix.mul_apply]
  apply Finset.sum_congr rfl;intro i _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply];ring

theorem physical_second_insertion_entry (hd : 0<d) (μ : ℝ) (c b : AngularMassSlot d N → ℝ)
    (x z : Site d N) :
    let G := (angularOperator d N μ)⁻¹
    (G*angularInsertion μ c*G*angularInsertion μ b*G) x z =
      secondInsertionEntry (angularMassGradient d N μ) G c b x z := by
  let G := (angularOperator d N μ)⁻¹
  let D := angularMassGradient d N μ
  have hg : Gᵀ=G := by ext y w;exact massiveColumn_symm hd (sq_nonneg μ) w y
  have ht : G*Dᵀ=(D*G)ᵀ := by rw [Matrix.transpose_mul,hg]
  have he : G*angularInsertion μ c*G*angularInsertion μ b*G =
      (G*Dᵀ)*diagonal c*(D*G*Dᵀ)*diagonal b*(D*G) := by simp only [angularInsertion,D,Matrix.mul_assoc]
  change (G*angularInsertion μ c*G*angularInsertion μ b*G) x z=_
  rw [he,ht,secondInsertionEntry,Matrix.mul_apply]
  apply Finset.sum_congr rfl;intro j _
  rw [Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply];ring

def derivativeEnd (j : ℕ) (μ s : ℝ) (e : ResponseEndIndex d N) (g : Field d N) :=
  jetCoefficient j (jetResponseEnds g μ s e.1 e.2.1 e.2.2)

def randomInsertion (j : ℕ) (μ s : ℝ) (i : AngularMassSlot d N) (g : Field d N) :=
  physicalInsertionCoefficient g μ s j i

theorem third_sensitivity_product_budgets (d : ℕ) (hd : 5≤d) :
    ∃ b : ℝ, 0≤b ∧ ∀ {N : ℕ} (μ s : ℝ) (e : ResponseEndIndex d N) (i j : AngularMassSlot d N),
    ResponseSquareBudget (derivativeEnd 2 μ s e) b ∧
    ResponseSquareBudget (fun g => derivativeEnd 1 μ s e g*randomInsertion 1 μ s i g) b ∧
    ResponseSquareBudget (fun g => derivativeEnd 0 μ s e g*randomInsertion 2 μ s i g) b ∧
    ResponseSquareBudget (fun g => derivativeEnd 0 μ s e g*randomInsertion 1 μ s i g*randomInsertion 1 μ s j g) b := by
  let I := fun N => ResponseEndIndex d N × AngularMassSlot d N × AngularMassSlot d N
  let f {N} (u : I N) := u.1
  let l {N} (u : I N) := u.2.1
  let r {N} (u : I N) := u.2.2
  have E0 := (physical_end_moments hd (by decide : 0≤2)).reindex f
  have E1 := (physical_end_moments hd (by decide : 1≤2)).reindex f
  have E2 := (physical_end_moments hd (by decide : 2≤2)).reindex f
  have A := (physical_first_insertion_moments hd).reindex l
  have B := (physical_first_insertion_moments hd).reindex r
  have T := (physical_second_insertion_moments hd).reindex l
  obtain ⟨b₀,h₀,e₀⟩ := E2.square_budgets
  obtain ⟨b₁,h₁,e₁⟩ := (E1.mul A).square_budgets
  obtain ⟨b₂,h₂,e₂⟩ := (E0.mul T).square_budgets
  obtain ⟨b₃,h₃,e₃⟩ := ((E0.mul A).mul B).square_budgets
  refine ⟨b₀+b₁+b₂+b₃,by positivity,?_⟩
  intro N μ s e i j
  exact ⟨(e₀ μ s (e,i,j)).mono (by linarith),(e₁ μ s (e,i,j)).mono (by linarith),
    (e₂ μ s (e,i,j)).mono (by linarith),(e₃ μ s (e,i,j)).mono (by linarith)⟩

end
end RFHeisenberg
