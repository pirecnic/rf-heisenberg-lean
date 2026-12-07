import RFHeisenberg.FaceMomentDecay
import RFHeisenberg.BlockQuadraticVariance
import RFHeisenberg.WallLocalizationScales

/-! The absolute squared row inner products of the physical pinned matrix BG,
restricted to assigned bonds. Dimension five makes the squared k₂ kernel
summable on the infinite grid. -/
namespace RFHeisenberg
noncomputable section
open Real MeasureTheory Matrix KilledWalk
variable {d N : ℕ}

private theorem spatial_flip (j : ℕ) (a b : Grid d) :
    spatialKernel j (a-b) = spatialKernel j (b-a) := by
  have hr : gridRadius (a-b) = gridRadius (b-a) := by
    unfold gridRadius
    congr 1
    funext i
    change (a i-b i).natAbs=(b i-a i).natAbs
    rw [←neg_sub (b i) (a i),Int.natAbs_neg]
  simp only [spatialKernel,hr]

/-- Pointwise correlation estimate for the two physical rows. -/
theorem block_exchange_row_pair_bound (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ e f : PinnedEdgeSlot d N,
        let K := pinnedIncidence d N*(angularOperator d N μ)⁻¹
        |∑ j, K e j*K f j| ≤ C*spatialKernel 2 (gridSite f.1-gridSite e.1) := by
  obtain ⟨a,ha,H⟩ := pinnedIncidence_green_M7 d (by omega)
  obtain ⟨b,hb,B⟩ := spatialKernel_one_convolution d (by omega)
  refine ⟨(a*a)*b,by positivity,?_⟩
  intro N μ hm hμ hN e f K
  have pos (j : ℕ) (x : Grid d) : 0≤spatialKernel j x := rpow_nonneg (by positivity) _
  have HK (k : PinnedEdgeSlot d N) (j : Site d N) :
      |K k j| ≤ a*spatialKernel 1 (gridSite j-gridSite k.1) := by
    let off := gridSite j-gridSite k.1
    have h := (H hm hμ hN).1 k j
    change _ ≤ a*(1+‖fun i => (off i:ℝ)‖)^(1-(d:ℝ))*exp (-μ*‖fun i => (off i:ℝ)‖/64) at h
    rw [←gridRadius_eq_norm (z:=off) (by omega)] at h
    have hh : (1+(gridRadius off:ℝ))^(1-(d:ℝ))=spatialKernel 1 off := by simp [spatialKernel]
    rw [hh] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg ha.le (pos 1 off)) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (Nat.cast_nonneg _)) (by norm_num))))
  let R := gridSite f.1-gridSite e.1
  let off (y : Site d N) := gridSite y-gridSite e.1
  let h (y : Grid d) := spatialKernel 1 y*spatialKernel 1 (R-y)
  have inj : Function.Injective off := by
    intro x y hxy
    have eq : gridSite x=gridSite y := sub_left_inj.mp hxy
    funext i;apply Fin.ext
    have hh := congrFun eq i
    change ((x i).val:ℤ)=(y i).val at hh
    exact_mod_cast hh
  have HS := Summable.tsum_le_tsum_of_inj (f:=fun y => h (off y)) (g:=h) off inj
    (fun _ _ => mul_nonneg (pos ..) (pos ..)) (fun _ => le_rfl) (hasSum_fintype _).summable (B R).1
  rw [tsum_fintype] at HS
  have ht : (∑ j, h (off j)) ≤ b*spatialKernel 2 R := HS.trans (B R).2
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, (a*a)*h (off j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply (mul_le_mul (HK e j) (HK f j) (abs_nonneg _) (mul_nonneg ha.le (pos ..))).trans_eq
      have hdiff : R-off j=gridSite f.1-gridSite j := by dsimp [R,off];abel
      simp only [h,hdiff,off,spatial_flip 1 (gridSite j) (gridSite f.1)]
      ring
    _ ≤ _ := by rw [←Finset.mul_sum];exact (mul_le_mul_of_nonneg_left ht (mul_nonneg ha.le ha.le)).trans_eq (by ring)

/-- The uniform Hilbert–Schmidt estimate for the exchange term in (CB.1).
Every set of physical bond slots is allowed, including the lower and upper
Dirichlet pins. -/
theorem block_exchange_hilbert_schmidt (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ edges : Finset (PinnedEdgeSlot d N),
        let K := pinnedIncidence d N*(angularOperator d N μ)⁻¹
        (∑ e∈edges, ∑ f∈edges, (∑ j,K e j*K f j)^2) ≤ C*edges.card := by
  obtain ⟨b,hb,H⟩ := block_exchange_row_pair_bound d hd
  let S := ∑' z : Grid d, (spatialKernel 2 z)^2
  have hS : 0≤S := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨b^2*(2*d)*S,by positivity,?_⟩
  intro N μ hm hμ hN edges K
  let k (x y : Site d N) := (spatialKernel 2 (gridSite y-gridSite x))^2
  have hrow (x : Site d N) : (∑ f : PinnedEdgeSlot d N, k x f.1) ≤ (2*d)*S := by
    have he : (∑ f : PinnedEdgeSlot d N, k x f.1) = (2*d)*∑ j, k x j := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,←Finset.mul_sum]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (spatialKernel_square_row hd x) (by positivity)
  have hr (e : PinnedEdgeSlot d N) : (∑ f∈edges, (∑ j, K e j*K f j)^2) ≤ b^2*(2*d)*S := by
    have hs := Finset.sum_le_sum (s:=edges) fun f _ => pow_le_pow_left₀
      (abs_nonneg _) (H hm hμ hN e f) 2
    simp only [sq_abs,mul_pow,←Finset.mul_sum] at hs
    apply hs.trans
    have hbnd := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ edges) (f:=fun f => k e.1 f.1) (fun _ _ _ => sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hbnd.trans (hrow e.1)) (sq_nonneg _)).trans_eq (by ring)
  exact (Finset.sum_le_sum (s:=edges) fun e _ => hr e).trans_eq (by simp [mul_comm,nsmul_eq_mul])

/-- Sample centering and the full even moment estimate for the physical sum
of the field term and the exchange term in (CB.1). -/
theorem block_quadratic_centered_even_moment (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N)) (v : ℕ),
        let ν := squareFieldLaw (Site d N) 1
        let Q (g : Field d N) := blockQuadraticField μ g P+blockQuadraticExchange μ g edges
        (∫ g, (Q g-∫ h, Q h ∂ν)^(2*v+2) ∂ν) ≤
          ((coordinateDamping v)⁻¹^4*(7*P.card+C*edges.card))^(v+1) := by
  obtain ⟨C,hC,H⟩ := block_exchange_hilbert_schmidt d hd
  refine ⟨C/3,by positivity,?_⟩
  intro N μ hm hμ hN P edges v ν Q
  apply (blockQuadraticCoefficient_hilbert_moment hd μ P edges v).trans
  have hρ := (coordinateDamping_pos v).le
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [H hm hμ hN edges]

/-- The centered quadratic coefficient, multiplied by the physical coupling
squared and divided by the wall cost. The resulting random variable has all
fixed even moments bounded at scale t², uniformly in the physical box. -/
theorem normalized_block_quadratic_moment (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∀ (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N)),
        (P.card:ℝ)≤(2*(wallWidth t:ℝ))^d → edges⊆edgeSlotsBasedIn P →
        let w := (wallWidth t:ℝ)
        let ν := squareFieldLaw (Site d N) 1
        let Q (g : Field d N) := blockQuadraticField (wallMass t) g P+blockQuadraticExchange (wallMass t) g edges
        (∫ g, (t^2*(Q g-∫ h, Q h ∂ν)/w^(d-2))^(2*v+2) ∂ν) ≤ C*(t^2)^(2*v+2) := by
  obtain ⟨B,hB,H⟩ := block_quadratic_centered_even_moment d hd
  let A := (coordinateDamping v)⁻¹^4*(7+B*(2*d))*(2:ℝ)^d
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨A^(v+1),by positivity,?_⟩
  intro N t ht ht₁ hN P edges hP he w ν Q
  have hwN : 0<wallWidth t := by
    unfold wallWidth
    exact Nat.ceil_pos.mpr (sq_pos_of_pos (inv_pos.mpr ht))
  have hwOne : 1≤wallWidth t := hwN
  have hw : 1≤w := by dsimp [w];exact_mod_cast hwOne
  have hw₀ := zero_lt_one.trans_le hw
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  have h := H hm hm₁ hmN P edges v
  have he' : (edges.card:ℝ)≤(P.card:ℝ)*(2*d) := by
    have hz := Finset.card_le_card he
    rw [edgeSlotsBasedIn_card] at hz
    exact_mod_cast (by simpa [Nat.mul_comm d 2] using hz : edges.card≤P.card*(2*d))
  have hwPow : w^d≤(w^(d-2))^2 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ hw (by omega)
  have hcoef : ((coordinateDamping v)⁻¹^4*(7*P.card+B*edges.card)) ≤ A*(w^(d-2))^2 := by
    have hpw : (P.card:ℝ)≤(2:ℝ)^d*w^d := by simpa only [mul_pow,w] using hP
    have hez := mul_le_mul_of_nonneg_left he' hB
    have hs : 7*P.card+B*edges.card≤(7+B*(2*d))*(2:ℝ)^d*w^d := by
      have hh := mul_le_mul_of_nonneg_left hpw (by positivity : 0≤7+B*(2*(d:ℝ)))
      linarith only [hez,hh]
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0≤(coordinateDamping v)⁻¹^4)).trans
    exact (show _ = A*w^d by dsimp [A];ring).le.trans (mul_le_mul_of_nonneg_left hwPow hA)
  let n := 2*v+2
  have hM : (∫ g, (Q g-∫ h, Q h ∂ν)^n ∂ν) ≤ A^(v+1)*(w^(d-2))^n := by
    apply h.trans
    have hpow := pow_le_pow_left₀ (by positivity : 0≤(coordinateDamping v)⁻¹^4*(7*P.card+B*edges.card)) hcoef (v+1)
    apply hpow.trans_eq
    rw [mul_pow,←pow_mul (w^(d-2)) 2 (v+1)]
    rw [show 2*(v+1)=n by dsimp [n];omega]
  simp only [div_pow,mul_pow,integral_div,integral_const_mul]
  apply (div_le_iff₀ (pow_pos (pow_pos hw₀ _) _)).mpr
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by dsimp [n];ring)

end
end RFHeisenberg
