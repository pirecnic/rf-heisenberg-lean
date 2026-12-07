import RFHeisenberg.BlockAngularParity
import RFHeisenberg.BlockExchangeHilbertSchmidt

/-! The site-dependent sharp truncation of the pinned Green matrix gives
the actual conditional first jet. Bounds on the omitted exchange rows use
both endpoints of each live bond. -/
namespace RFHeisenberg
noncomputable section
open Real MeasureTheory Matrix KilledWalk
variable {d N : ℕ}

/-- Each site reads the square field only on its own ball. -/
def blockReadGreen (μ : ℝ) (r : ℕ) : Matrix (Site d N) (Site d N) ℝ :=
  fun x y => if responseRadius x y≤r then (angularOperator d N μ)⁻¹ x y else 0

theorem blockReadJet_one_matrix (μ : ℝ) (r : ℕ) (g : Field d N) (s : ℝ) (x : Site d N) :
    blockReadJet 1 μ r g s x = (blockReadGreen μ r *ᵥ transverse g s) x := by
  change localFirstResponse μ x r g s=_
  rw [localFirstResponse_eq]
  change (∑ y,(angularOperator d N μ)⁻¹ x y*transverse (readBallField x r g 0) s y)=_
  apply Finset.sum_congr rfl
  intro y _
  by_cases hr : responseRadius x y≤r <;> simp [blockReadGreen,hr,readBallField,transverse]

/-- The actual locally conditioned angular integral equals the two-coordinate
quadratic form of the sharply truncated Green matrix. -/
theorem blockReadQuadraticCoefficient_eq (μ : ℝ) (r : ℕ) (g : Field d N)
    (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N)) :
    let h := blockReadJet 1 μ r g
    let Z (j : Fin 2) := blockReadGreen μ r *ᵥ (fun y => g y j)
    endpointMean (fun s => (∑ e∈edges,(pinnedGradient (h s) e)^2/2)-
        ∑ x∈P,transverse g s x*h s x)=
      (0-(∑ x∈P,(g x 0*Z 0 x+g x 1*Z 1 x))/2)+
      (∑ e∈edges,((pinnedGradient (Z 0) e)^2+(pinnedGradient (Z 1) e)^2))/4 := by
  intro h Z
  apply blockQuadraticCoefficient_of_modes
  intro s x
  rw [show h s x=(blockReadGreen μ r *ᵥ transverse g s) x from blockReadJet_one_matrix ..]
  simp only [Z,Matrix.mulVec,dotProduct,transverse,Finset.sum_mul,Finset.sum_neg_distrib,
    ←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem edge_row_square {F : Matrix (Site d N) (Site d N) ℝ} {C : ℝ}
    (hC : 0≤C) (H : ∀ x, ∑ y,(F x y)^2≤C) (e : PinnedEdgeSlot d N) :
    (∑ y, ((pinnedIncidence d N * F) e y)^2) ≤ 4*C := by
  have hcol y : (pinnedIncidence d N * F) e y = pinnedGradient (fun x => F x y) e :=
    congrFun (pinnedIncidence_mulVec (fun x => F x y)) e
  simp_rw [hcol]
  rcases e with ⟨x,i,b⟩
  cases b with
  | false =>
    by_cases hp : (x i).val=0
    · simpa [pinnedGradient,hp] using (H x).trans (by linarith : C≤4*C)
    · simp [pinnedGradient,hp,hC]
  | true =>
    cases hn : nextSite x i with
    | none => simpa [pinnedGradient,hn] using (H x).trans (by linarith : C≤4*C)
    | some z =>
      simp only [pinnedGradient,if_true,hn,Option.elim_some]
      have hxy y : (F x y-F z y)^2≤2*((F x y)^2+(F z y)^2) := by nlinarith [sq_nonneg (F x y+F z y)]
      have hs := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hxy y)
      simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hs
      linarith only [hs,H x,H z]

/-- Restoring the omitted field uses the same exponential for every row,
including both endpoints of the pinned incidence. -/
theorem read_exchange_difference_square (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 →
      ∀ (r : ℕ) (e : PinnedEdgeSlot d N),
        let K := pinnedIncidence d N*(angularOperator d N μ)⁻¹
        let U := pinnedIncidence d N*blockReadGreen μ r
        (∑ y,(K e y-U e y)^2) ≤ C*(exp (-(μ*r/8)))^2 := by
  obtain ⟨C,hC,HC⟩ := tailGreenWeight_square d hd
  refine ⟨4*C,by positivity,?_⟩
  intro N μ hm hμ r e K U
  let T : Matrix (Site d N) (Site d N) ℝ := fun x => tailGreenWeight μ x r
  let G := (angularOperator d N μ)⁻¹
  let q := exp (-(μ*r/8))
  have ht : G-blockReadGreen μ r=q • T := by
    ext x y
    by_cases h : responseRadius x y≤r
    · simp [G,T,Matrix.sub_apply,blockReadGreen,h,tailGreenWeight]
    · simp only [G,T,Matrix.sub_apply,blockReadGreen,h,if_false,sub_zero,
        Matrix.smul_apply,smul_eq_mul,tailGreenWeight,q,exp_neg]
      change _= (exp (μ*r/8))⁻¹*(exp (μ*r/8)*_)
      rw [←mul_assoc,inv_mul_cancel₀ (exp_ne_zero _),one_mul]
      rfl
  have hentry y : K e y-U e y=q*(pinnedIncidence d N*T) e y := by
    change ((pinnedIncidence d N*G-pinnedIncidence d N*blockReadGreen μ r : Matrix _ _ ℝ) e y)=_
    rw [←Matrix.mul_sub,ht,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  simp only [hentry,mul_pow,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (edge_row_square hC.le (HC hm hμ · r) e) (sq_nonneg q)).trans_eq (by ring)

private theorem gram_perturbation {ι κ : Type*} [Fintype ι] (K U : κ → ι → ℝ)
    (E : Finset κ) {A H : ℝ} (ha : 0≤A) (hh : 0≤H)
    (hk : ∀ e, (∑ i,(K e i)^2)≤A) (hu : ∀ e, (∑ i,(U e i)^2)≤A)
    (hδ : ∀ e, (∑ i,(K e i-U e i)^2)≤H) :
    (∑ e∈E,∑ f∈E,(∑ i,U e i*U f i)^2) ≤
      3*(∑ e∈E,∑ f∈E,(∑ i,K e i*K f i)^2)+6*A*H*(E.card:ℝ)^2 := by
  have hd1 e f : (∑ i,(K e i-U e i)*U f i)^2 ≤ H*A :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
      (mul_le_mul (hδ e) (hu f) (Finset.sum_nonneg fun i _ => sq_nonneg _) hh)
  have hd2 e f : (∑ i,K e i*(K f i-U f i))^2 ≤ A*H :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
      (mul_le_mul (hk e) (hδ f) (Finset.sum_nonneg fun i _ => sq_nonneg _) ha)
  have hp e f : (∑ i,U e i*U f i)^2≤3*(∑ i,K e i*K f i)^2+6*A*H := by
    let F := ∑ i,K e i*K f i
    let a := ∑ i,(K e i-U e i)*U f i
    let b := ∑ i,K e i*(K f i-U f i)
    have hid : (∑ i,U e i*U f i)=F-a-b := by
      simp only [F,a,b,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hid]
    change (F-a-b)^2≤3*F^2+6*A*H
    have h1 : a^2≤H*A := hd1 e f
    have h2 : b^2≤A*H := hd2 e f
    nlinarith only [h1,h2,sq_nonneg (F+a),sq_nonneg (F+b),sq_nonneg (a-b)]
  apply (Finset.sum_le_sum (s:=E) (fun e _ => Finset.sum_le_sum (s:=E) (fun f _ => hp e f))).trans_eq
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  ring

/-- The truncation error is quadratic in the number of assigned slots but
exponentially small in the read radius; no independence of rows is assumed. -/
theorem read_exchange_gram_square (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (r : ℕ) (E : Finset (PinnedEdgeSlot d N)),
        let U := pinnedIncidence d N*blockReadGreen μ r
        (∑ e∈E,∑ f∈E,(∑ j,U e j*U f j)^2) ≤
          C*(E.card+(exp (-(μ*r/8)))^2*(E.card:ℝ)^2) := by
  obtain ⟨C,hC,HC⟩ := block_exchange_hilbert_schmidt d hd
  obtain ⟨D,hD,HD⟩ := read_exchange_difference_square d hd
  refine ⟨3*C+6*21*D,by positivity,?_⟩
  intro N μ hm hμ hN r E U
  let G := (angularOperator d N μ)⁻¹
  let K := pinnedIncidence d N*G
  let q := exp (-(μ*r/8))
  have hg x : (∑ y,(G x y)^2)≤5.2 := physical_weights_square hd (sq_nonneg μ) x
  have htr (x : Site d N) : (∑ y,(blockReadGreen μ r x y)^2)≤5.2 := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun y => (G x y)^2) _).trans (hg x)
    intro y _
    by_cases h : responseRadius x y≤r <;> simp [blockReadGreen,G,h,sq_nonneg]
  have hk e : (∑ i,(K e i)^2)≤21 := (edge_row_square (by norm_num) hg e).trans (by norm_num)
  have hu e : (∑ i,(U e i)^2)≤21 := (edge_row_square (by norm_num) htr e).trans (by norm_num)
  have h := gram_perturbation K U E (by norm_num) (mul_nonneg hD.le (sq_nonneg q)) hk hu (HD hm hμ r)
  apply h.trans
  have hbase := HC hm hμ hN E
  change (∑ e∈E,∑ f∈E,(∑ i,K e i*K f i)^2)≤_ at hbase
  change _≤(3*C+6*21*D)*((E.card:ℝ)+q^2*(E.card:ℝ)^2)
  nlinarith only [hbase,mul_nonneg hD.le (Nat.cast_nonneg (α:=ℝ) E.card),
    mul_nonneg hC (mul_nonneg (sq_nonneg q) (sq_nonneg (E.card:ℝ)))]

/-- At the wall scale, each factor exp(-μ r/8) pays two powers of
the wall width, including the rounding in its definition. -/
theorem wall_read_exchange_volume {t : ℝ} (ht : 0<t) (ht₁ : t≤1) :
    exp (-(wallMass t*wallReadRadius t/8))*(wallWidth t:ℝ)^2 ≤ 4 := by
  have hm : 0<wallMass t := rpow_pos_of_pos ht _
  have hp : 0≤wallMass t*(wallReadRadius t:ℝ) := by positivity
  have hq : exp (-(wallMass t*wallReadRadius t/8))≤t^4 :=
    (exp_le_exp.mpr (by linarith only [hp] :
      -(wallMass t*wallReadRadius t/8)≤-(wallMass t/256)*wallReadRadius t)).trans (wall_read_response_exponential ht)
  have hw : (wallWidth t:ℝ)≤(t⁻¹)^2+1 := (Nat.ceil_lt_add_one (sq_nonneg (t⁻¹))).le
  have ht₂ : t^2≤1 := by simpa using pow_le_pow_left₀ ht.le ht₁ 2
  have hsize : (wallWidth t:ℝ)*t^2≤2 := by
    apply (mul_le_mul_of_nonneg_right hw (sq_nonneg t)).trans
    rw [add_mul,one_mul,←mul_pow,inv_mul_cancel₀ ht.ne',one_pow]
    linarith only [ht₂]
  calc
    _ ≤ t^4*(wallWidth t:ℝ)^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _ = ((wallWidth t:ℝ)*t^2)^2 := by ring
    _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ (by positivity) hsize 2
    _ = 4 := by norm_num

/-- The squared Hilbert--Schmidt norm needed by the actual finite-read
wall coefficient, divided by the square of the wall cost, is bounded. -/
theorem wall_read_exchange_gram_square (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∀ (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)),
        (P.card:ℝ)≤(2*(wallWidth t:ℝ))^d → E⊆edgeSlotsBasedIn P →
        let w := (wallWidth t:ℝ)
        let U := pinnedIncidence d N*blockReadGreen (wallMass t) (wallReadRadius t)
        (∑ e∈E,∑ f∈E,(∑ j,U e j*U f j)^2)≤C*(w^(d-2))^2 := by
  obtain ⟨C,hC,HC⟩ := read_exchange_gram_square d hd
  let A := (2*d:ℝ)*2^d
  have ha : 0≤A := by dsimp [A];positivity
  refine ⟨C*(A+(4*A)^2),by positivity,?_⟩
  intro N t ht ht₁ hN P E hP he w U
  obtain ⟨hm,hμ,hNm⟩ := wall_mass_window ht ht₁ hN
  have hwOne : 1≤wallWidth t := Nat.ceil_pos.mpr (sq_pos_of_pos (inv_pos.mpr ht))
  have hw : 1≤w := by dsimp [w];exact_mod_cast hwOne
  have hw₀ := zero_lt_one.trans_le hw
  have he' : (E.card:ℝ)≤A*w^d := by
    have hz := Finset.card_le_card he
    rw [edgeSlotsBasedIn_card] at hz
    have hh : (E.card:ℝ)≤(P.card:ℝ)*(d*2) := by exact_mod_cast hz
    have hp : (P.card:ℝ)≤(2:ℝ)^d*w^d := by simpa only [mul_pow,w] using hP
    exact (hh.trans (mul_le_mul_of_nonneg_right hp (by positivity))).trans_eq (by dsimp [A];ring)
  let q := exp (-(wallMass t*wallReadRadius t/8))
  have hq : 0≤q := (exp_pos _).le
  have hg := HC hm hμ hNm (wallReadRadius t) E
  apply hg.trans
  have h₁ : (E.card:ℝ)≤A*(w^(d-2))^2 := by
    apply he'.trans
    rw [←pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) ha
  have h₂ : q*(E.card:ℝ)≤4*A*w^(d-2) := by
    apply (mul_le_mul_of_nonneg_left he' hq).trans
    have hwid : w^d=w^(d-2)*w^2 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [hwid]
    have H := mul_le_mul_of_nonneg_right (wall_read_exchange_volume ht ht₁) (mul_nonneg ha (pow_nonneg hw₀.le (d-2)))
    change q*w^2*(A*w^(d-2))≤4*(A*w^(d-2)) at H
    linarith only [H]
  have hs := pow_le_pow_left₀ (mul_nonneg hq (Nat.cast_nonneg _)) h₂ 2
  have hmom := add_le_add h₁ hs
  rw [mul_pow] at hmom
  apply (mul_le_mul_of_nonneg_left hmom hC).trans_eq
  ring

/-- The coefficient defined by the physical conditional first jet,
before subtraction of its square-field expectation. -/
def readBlockQuadratic (μ : ℝ) (r : ℕ) (P : Finset (Site d N))
    (E : Finset (PinnedEdgeSlot d N)) (g : Field d N) : ℝ :=
  let h := blockReadJet 1 μ r g
  endpointMean (fun s => (∑ e∈E,(pinnedGradient (h s) e)^2/2)-
    ∑ x∈P,transverse g s x*h s x)

theorem readBlockQuadratic_continuous (μ : ℝ) (r : ℕ) (P : Finset (Site d N))
    (E : Finset (PinnedEdgeSlot d N)) : Continuous (readBlockQuadratic μ r P E) := by
  let G := blockReadGreen (d:=d) (N:=N) μ r
  let K := pinnedIncidence d N*G
  let A (i j : Site d N) := (if i∈P then -G i j/2 else 0)+(∑ e∈E,K e i*K e j)/4
  have eq : readBlockQuadratic μ r P E=planarQuadratic A := by
    funext g
    apply (blockReadQuadraticCoefficient_eq μ r g P E).trans
    rw [block_field_eq_matrix G P g,block_exchange_eq_matrix G E g]
    simp only [A,K,planarQuadratic,add_mul,Finset.sum_add_distrib]
  rw [eq]
  unfold planarQuadratic
  fun_prop

/-- The centered variable has a finite read set: each assigned physical
bond extends the block by one lattice step before cutoff at radius r. -/
theorem readBlockQuadratic_reads (μ : ℝ) (r : ℕ) (P : Finset (Site d N))
    (E : Finset (PinnedEdgeSlot d N)) (he : E⊆edgeSlotsBasedIn P) (g h : Field d N)
    (hr : ∀ x∈P,∀ y,responseRadius x y≤r+1 → g y=h y) :
    readBlockQuadratic μ r P E g=readBlockQuadratic μ r P E h := by
  have local_eq (x : Site d N) (hx : ∀ y,responseRadius x y≤r → g y=h y) (s : ℝ) :
      blockReadJet 1 μ r g s x=blockReadJet 1 μ r h s x := by
    rw [blockReadJet_one_matrix,blockReadJet_one_matrix]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : responseRadius x y≤r
    · simp only [transverse,hx y hy]
    · simp [blockReadGreen,hy]
  have base x (hx : x∈P) : ∀ s,blockReadJet 1 μ r g s x=blockReadJet 1 μ r h s x :=
    local_eq x (fun y hy => hr x hx y (by omega))
  have bond e (hh : e∈E) (s : ℝ) : pinnedGradient (blockReadJet 1 μ r g s) e=
      pinnedGradient (blockReadJet 1 μ r h s) e := by
    rcases e with ⟨x,i,b⟩
    have hx : x∈P := (Finset.mem_product.mp (he hh)).1
    have hb := base x hx s
    cases b <;> cases hn : nextSite x i <;> simp [pinnedGradient,hn,hb]
    rename_i z
    exact local_eq z (fun y hy => hr x hx y (by
      have hh := (readRadius_adjacent hn).1
      have ht := responseRadius_triangle x z y
      omega)) s
  let F (a : Field d N) (s : ℝ) := (∑ e∈E,(pinnedGradient (blockReadJet 1 μ r a s) e)^2/2)-
    ∑ x∈P,transverse a s x*blockReadJet 1 μ r a s x
  change endpointMean (F g)=endpointMean (F h)
  apply congrArg (fun f : ℝ → ℝ => endpointMean f)
  funext s
  dsimp only [F]
  apply congrArg₂ (·-·)
  · apply Finset.sum_congr rfl
    intro e hh
    rw [bond e hh s]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [base x hx s]
    simp only [transverse,hr x hx x (by rw [readRadius_self];omega)]

/-- Centered moment of the actual finite-read coefficient at the wall
scale. The constant is independent of the field sample and the box. -/
theorem normalized_read_block_quadratic_moment (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∀ (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)),
        (P.card:ℝ)≤(2*(wallWidth t:ℝ))^d → E⊆edgeSlotsBasedIn P →
        let w := (wallWidth t:ℝ)
        let ν := squareFieldLaw (Site d N) 1
        let Q := readBlockQuadratic (wallMass t) (wallReadRadius t) P E
        (∫ g, (t^2*(Q g-∫ h,Q h ∂ν)/w^(d-2))^(2*v+2) ∂ν) ≤ C*(t^2)^(2*v+2) := by
  classical
  obtain ⟨D,hD,HD⟩ := wall_read_exchange_gram_square d hd
  let B := (coordinateDamping v)⁻¹^4*(8:ℝ)/3*(2*((5.2/4)*(2:ℝ)^d+D/16))
  have hB : 0≤B := by dsimp [B];positivity
  refine ⟨B^(v+1),by positivity,?_⟩
  intro N t ht ht₁ hN P E hP he w ν Q
  let G := blockReadGreen (wallMass t) (wallReadRadius t) (d:=d) (N:=N)
  let K := pinnedIncidence d N*G
  let A (i j : Site d N) := if i∈P then -(G i j)/2 else 0
  let F i j := (∑ e∈E,K e i*K e j)/4
  have hq g : Q g=planarQuadratic (fun i j => A i j+F i j) g := by
    apply (blockReadQuadraticCoefficient_eq (wallMass t) (wallReadRadius t) g P E).trans
    change _=planarQuadratic (fun i j => A i j+F i j) g
    rw [block_field_eq_matrix G P g,block_exchange_eq_matrix G E g]
    simp only [A,F,K,planarQuadratic,add_mul,Finset.sum_add_distrib]
  have hwOne : 1≤wallWidth t := Nat.ceil_pos.mpr (sq_pos_of_pos (inv_pos.mpr ht))
  have hw : 1≤w := by dsimp [w];exact_mod_cast hwOne
  have hw₀ := zero_lt_one.trans_le hw
  have hwd : w^d≤(w^(d-2))^2 := by rw [←pow_mul];exact pow_le_pow_right₀ hw (by omega)
  have hpc : (P.card:ℝ)≤(2:ℝ)^d*(w^(d-2))^2 := by
    have hp : (P.card:ℝ)≤(2:ℝ)^d*w^d := by simpa only [mul_pow,w] using hP
    exact hp.trans (mul_le_mul_of_nonneg_left hwd (by positivity))
  have hs (x : Site d N) : (∑ y,(G x y)^2)≤5.2 := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun y => (massiveColumn d N ((wallMass t)^2) x y)^2) _).trans
      (physical_weights_square hd (sq_nonneg _) x)
    intro y _
    by_cases h : responseRadius x y≤wallReadRadius t
    · simp [G,blockReadGreen,h,massiveColumn,angularOperator]
    · simp [G,blockReadGreen,h,sq_nonneg]
  have hA : (∑ i,∑ j,(A i j)^2)≤(5.2/4)*((2:ℝ)^d*(w^(d-2))^2) := by
    have hp : (∑ i∈P,∑ j,(G i j)^2)≤(P.card:ℝ)*5.2 := by
      convert Finset.sum_le_sum (s:=P) (fun i _ => hs i) using 1
      simp [nsmul_eq_mul]
    have hf : (Finset.univ.filter fun i => i∈P)=P := by ext;simp
    simp only [A,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_irrel,Finset.sum_const_zero,
      ←Finset.sum_filter,hf,div_pow,neg_sq,←Finset.sum_div]
    linarith only [hp,hpc]
  have hF : (∑ i,∑ j,(F i j)^2)≤(D/16)*(w^(d-2))^2 := by
    have H := HD ht ht₁ hN P E hP he
    change (∑ e∈E,∑ f∈E,(∑ i,K e i*K f i)^2)≤D*(w^(d-2))^2 at H
    simp only [F,div_pow,←Finset.sum_div,quadratic_outer_square_sum]
    linarith only [H]
  have hAF := Finset.sum_le_sum (s:=Finset.univ) fun (i : Site d N) _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun (j : Site d N) _ =>
      (show (A i j+F i j)^2≤2*((A i j)^2+(F i j)^2) by nlinarith only [sq_nonneg (A i j-F i j)])
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hAF
  have hterms : (∑ i,∑ j,(A i j+F i j)^2) ≤ (2*((5.2/4)*(2:ℝ)^d+D/16))*(w^(d-2))^2 := by
    linarith only [hAF,hA,hF]
  let n := 2*v+2
  have hM : (∫ g,(Q g-∫ h,Q h ∂ν)^n ∂ν) ≤ B^(v+1)*(w^(d-2))^n := by
    simp_rw [hq]
    apply (planarQuadratic_even_moment (fun i j => A i j+F i j) v).trans
    have hterm := mul_le_mul_of_nonneg_left hterms (by positivity : 0≤(coordinateDamping v)⁻¹^4*((8:ℝ)/3))
    have hh : (coordinateDamping v)⁻¹^4*((8/3:ℝ)*∑ i,∑ j,(A i j+F i j)^2)≤ B*(w^(d-2))^2 := by
      dsimp [B];linarith only [hterm]
    apply (pow_le_pow_left₀ (by positivity) hh (v+1)).trans_eq
    rw [mul_pow,←pow_mul (w^(d-2)) 2 (v+1),show 2*(v+1)=n by dsimp [n];omega]
  simp only [div_pow,mul_pow,integral_div,integral_const_mul]
  apply (div_le_iff₀ (pow_pos (pow_pos hw₀ _) _)).mpr
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by dsimp [n];ring)

end
end RFHeisenberg
