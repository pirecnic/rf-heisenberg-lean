import RFHeisenberg.BlockReadJetBudget

/-! Uniform-angle moment of the actual block Taylor remainder, with no
independence requirement among the sites and edges in the block. -/
namespace RFHeisenberg
noncomputable section
open MeasureTheory KilledWalk
variable {d N : ℕ}

def readDiagonalBlockResidual (μ t : ℝ) (r : ℕ) (g : Field d N) (s : ℝ)
    (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N)) :=
  let v := fun y => localAngleCorrection μ t r y g
  ((∑ e ∈ edges, transformedBond (siteLift v e.1) (otherLift v e) s s)
    + ∑ x ∈ P,-t*longitudinal g (siteLift v x s) x) -
    ((∑ e ∈ edges, readBondTaylor t (fun j => pinnedGradient (blockReadJet j μ r g s) e))+
      ∑ x ∈ P, readSiteTaylor t (longitudinal g s x) (transverse g s x) (fun j => blockReadJet j μ r g s x))

theorem readDiagonalBlockResidual_moment (d : ℕ) (hd : 5 ≤ d) (v : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N)),
      (∀ e ∈ edges, ActivePinnedSlot e) → ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ (C*((P.card:ℝ)+edges.card))^(2*v+2) ∧
      ∀ᵐ g ∂squareFieldLaw (Site d N) 1, ∀ s, |readDiagonalBlockResidual μ t r g s P edges| ≤ t^5*Y g := by
  obtain ⟨c,hc,H⟩ := readDiagonalTaylor_uniform_moments d hd v
  let K := max 1 c
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  have hk : 1≤K := le_max_left ..
  have hk₀ : 0≤K := zero_le_one.trans hk
  have hcK : c≤K^n := (le_max_right 1 c).trans (by simpa only [pow_one] using pow_le_pow_right₀ hk hn)
  refine ⟨K,hk₀,?_⟩
  intro N μ t hm hμ hN ht ht₁ r P edges he
  obtain ⟨hP,hE⟩ := H hm hμ hN r
  choose S hSc hS₀ hSm hS using hP
  choose E hEc hE₀ hEm hE using hE
  let ν := squareFieldLaw (Site d N) 1
  let X (i : edges ⊕ P) : Field d N → ℝ := i.elim (fun e => E e.val) (fun x => S x.val)
  have hX (i : edges ⊕ P) : Continuous (X i) := by cases i with
    | inl e => exact hEc e.val
    | inr x => exact hSc x.val
  have h₀ (i : edges ⊕ P) g : 0≤X i g := by cases i with
    | inl e => exact hE₀ e.val g
    | inr x => exact hS₀ x.val g
  have hM (i : edges ⊕ P) : (∫ g,(X i g)^n ∂ν)≤K^n := by cases i with
    | inl e => exact (hEm e.val).trans hcK
    | inr x => exact (hSm x.val).trans hcK
  let Y (g : Field d N) := ∑ i, X i g
  refine ⟨Y,continuous_finset_sum _ (fun i _ => hX i),
    fun g => Finset.sum_nonneg (fun i _ => h₀ i g),?_,?_⟩
  · have hs := moment_sum_le ν n hn X (fun _ => K) (fun _ => hk₀) h₀
      (fun i => integrable_continuous_square (by norm_num) ((hX i).pow n)) hM
    simpa only [Y,Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_coe,nsmul_eq_mul,Nat.cast_add,
      mul_comm K,add_comm (edges.card:ℝ)] using hs
  · filter_upwards [ae_all_iff.mpr hS] with g hg
    intro s
    apply (readDiagonalBlockTaylor_error hd μ s ht ht₁ r g P edges he).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
    have hYe (g : Field d N) : (∑ i : edges,E i.val g)=∑ e ∈ edges,E e g :=
      Finset.sum_coe_sort edges (fun e => E e g)
    have hYs (g : Field d N) : (∑ i : P,S i.val g)=∑ x ∈ P,S x g :=
      Finset.sum_coe_sort P (fun x => S x g)
    simp only [Y,Fintype.sum_sum_type,X,Sum.elim_inl,Sum.elim_inr,hYe,hYs]
    exact add_le_add (Finset.sum_le_sum fun e _ => hE e g s) (Finset.sum_le_sum fun x _ => hg x s)

end
end RFHeisenberg
