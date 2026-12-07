import RFHeisenberg.SpatialEnvelope

/-! # Square summability of the finite convolution chains in (M.8) -/

namespace RFHeisenberg
open KilledWalk Real
noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ}

def radialWeight (a : ℝ) (x : Grid d) : ℝ := (1+(gridRadius x:ℝ))^(a-d)

def spatialConvolution (f g : Grid d → ℝ) (x : Grid d) : ℝ := ∑' y, f y*g (x-y)

private theorem radius_add_le (x y : Grid d) : gridRadius (x+y) ≤ gridRadius x + gridRadius y := by
  apply Finset.sup_le
  intro i _
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
    (Finset.le_sup (s:=Finset.univ) (f:=fun i => (x i).natAbs) (Finset.mem_univ i))
    (Finset.le_sup (s:=Finset.univ) (f:=fun i => (y i).natAbs) (Finset.mem_univ i)))

/-- On the half where Y≤Z the gain R^(-d+a+b+ε) leaves an absolutely
summable factor Y^(-d-ε). Here R,Y,Z are one plus the three distances. -/
private theorem radial_close {R Y Z a b δ D : ℝ} (hR : 0 < R) (hY : 0 < Y) (hZ : 0 < Z)
    (hyz : Y ≤ Z) (hrz : R ≤ 2*Z) (ha : 0 ≤ a+δ) (hq : 0 ≤ D-a-b-δ) :
    Y^(a-D) * Z^(b-D) ≤ 2^(D-a-b-δ) * R^(a+b+δ-D) * Y^(-D-δ) := by
  let q := D-a-b-δ
  have he₁ : Z^(b-D) = Z^(-(a+δ))*Z^(-q) := by
    rw [← rpow_add hZ]; congr 1; dsimp [q]; ring
  have he₂ : Y^(a-D)*Y^(-(a+δ)) = Y^(-D-δ) := by rw [← rpow_add hY]; congr 1; ring
  have h₁ := rpow_le_rpow_of_nonpos hY hyz (neg_nonpos.mpr ha)
  have h₂ : Z^(-q) ≤ 2^q*R^(-q) := by
    have h := rpow_le_rpow_of_nonpos (half_pos hR) (by linarith : R/2 ≤ Z) (neg_nonpos.mpr hq)
    apply h.trans_eq
    rw [Real.div_rpow hR.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  calc
    Y^(a-D)*Z^(b-D) = (Y^(a-D)*Z^(-(a+δ)))*Z^(-q) := by rw [he₁]; ring
    _ ≤ (Y^(a-D)*Y^(-(a+δ)))*(2^q*R^(-q)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hY.le _)) h₂
        (rpow_nonneg hZ.le _) (mul_nonneg (rpow_nonneg hY.le _) (rpow_nonneg hY.le _))
    _ = _ := by rw [he₂,show -q = a+b+δ-D by dsimp [q]; ring]; ring

private def reflectGrid (x : Grid d) : Grid d ≃ Grid d where
  toFun y := x-y
  invFun y := x-y
  left_inv _ := sub_sub_cancel ..
  right_inv _ := sub_sub_cancel ..

/-- A dimension-dependent spatial envelope, with arbitrary positive slack.
Both the absolute convergence and the actual sum are controlled. -/
theorem radial_convolution_bound (hd : 0 < d) {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hs : a+b+δ ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Grid d,
      Summable (fun y => radialWeight a y*radialWeight b (x-y)) ∧
      spatialConvolution (radialWeight a) (radialWeight b) x ≤ C*radialWeight (a+b+δ) x := by
  let h (y : Grid d) := (1+(gridRadius y:ℝ))^(-(d:ℝ)-δ)
  have hsum : Summable h := by
    simpa only [h,show -((d:ℝ)+δ) = -(d:ℝ)-δ by ring] using
      gridRadius_summable hd (show (d:ℝ)<d+δ by linarith)
  let q := (d:ℝ)-a-b-δ
  let C := (2:ℝ)^q * (2*∑' y, h y)
  have hh (y) : 0 ≤ h y := rpow_nonneg (by positivity) _
  refine ⟨C,mul_nonneg (rpow_nonneg (by norm_num) _) (mul_nonneg (by norm_num) (tsum_nonneg hh)),?_⟩
  intro x
  let K := (2:ℝ)^q*radialWeight (a+b+δ) x
  have hK : 0 ≤ K := mul_nonneg (rpow_nonneg (by norm_num) _) (rpow_nonneg (by positivity) _)
  have hshift : Summable (fun y => h (x-y)) := (reflectGrid x).summable_iff.mpr hsum
  have hupper := ((hsum.add hshift).mul_left K)
  have hpoint (y : Grid d) : radialWeight a y*radialWeight b (x-y) ≤ K*(h y+h (x-y)) := by
    let Y := 1+(gridRadius y : ℝ)
    let Z := 1+(gridRadius (x-y) : ℝ)
    let R := 1+(gridRadius x : ℝ)
    have hY : 0 < Y := by dsimp [Y]; positivity
    have hZ : 0 < Z := by dsimp [Z]; positivity
    have hR : 0 < R := by dsimp [R]; positivity
    have hdist : R ≤ Y+Z := by
      have hrad := radius_add_le y (x-y)
      rw [add_sub_cancel] at hrad
      have hc : (gridRadius x:ℝ) ≤ (gridRadius y:ℝ)+(gridRadius (x-y):ℝ) := by exact_mod_cast hrad
      dsimp [R,Y,Z]; linarith
    rcases le_total Y Z with hle|hle
    · have H := radial_close (D:=(d:ℝ)) (a:=a) (b:=b) (δ:=δ) hR hY hZ hle
        (by linarith) (by linarith) (by linarith)
      exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hh _)) hK)
    · have H := radial_close (D:=(d:ℝ)) (a:=b) (b:=a) (δ:=δ) hR hZ hY hle
        (by linarith) (by linarith) (by linarith)
      rw [mul_comm (Z^_),add_comm b a,show (d:ℝ)-b-a-δ=q by dsimp [q]; ring] at H
      exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hh _)) hK)
  have hpos (y : Grid d) : 0 ≤ radialWeight a y*radialWeight b (x-y) :=
    mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg (by positivity) _)
  have hactual := hupper.of_nonneg_of_le hpos hpoint
  refine ⟨hactual,(hactual.tsum_le_tsum hpoint hupper).trans_eq ?_⟩
  have hs' : (∑' y, h (x-y))=∑' y, h y := (reflectGrid x).tsum_eq h
  rw [tsum_mul_left,hsum.tsum_add hshift,hs']
  dsimp [K,C]; ring

/-- The intermediate chains start at k₁ and append n copies of k₀.
Their final factor k₁ is kept separate. -/
def spatialInsertion (d : ℕ) : ℕ → Grid d → ℝ
  | 0 => spatialKernel 1
  | n+1 => spatialConvolution (spatialInsertion d n) (spatialKernel 0)

def sensitivitySpatialKernel (d n : ℕ) :=
  spatialConvolution (spatialInsertion d n) (spatialKernel 1)

private theorem positivity_spatial (j : ℕ) (x : Grid d) : 0 ≤ spatialKernel j x :=
  rpow_nonneg (by positivity) _

theorem spatialInsertion_nonneg (d n : ℕ) (x : Grid d) : 0 ≤ spatialInsertion d n x := by
  induction n generalizing x with
  | zero => exact positivity_spatial _ _
  | succ n ih => exact tsum_nonneg (fun y => mul_nonneg (ih y) (positivity_spatial 0 _))

private theorem spatialConvolution_dominate (hd : 0 < d) (f : Grid d → ℝ) (a : ℝ) (j : ℕ)
    (δ C : ℝ) (hδ : 0 < δ) (ha : 0 ≤ a) (hC : 0 ≤ C) (hs : a+j+δ ≤ d)
    (hf : ∀ x, 0 ≤ f x) (hmax : ∀ x, f x ≤ C*radialWeight a x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, Summable (fun y => f y*spatialKernel j (x-y)) ∧
      spatialConvolution f (spatialKernel j) x ≤ B*radialWeight (a+j+δ) x := by
  obtain ⟨D,hD,h⟩ := radial_convolution_bound hd ha (Nat.cast_nonneg j) hδ hs
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  intro x
  obtain ⟨hi,hb⟩ := h x
  have hmajor := hi.mul_left C
  have hp (y) : 0 ≤ f y*spatialKernel j (x-y) := mul_nonneg (hf _) (positivity_spatial j _)
  have hpt (y) : f y*spatialKernel j (x-y) ≤ C*(radialWeight a y*radialWeight j (x-y)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmax y) (positivity_spatial j _)
  have hfinit := hmajor.of_nonneg_of_le hp hpt
  refine ⟨hfinit,(hfinit.tsum_le_tsum hpt hmajor).trans ?_⟩
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hC

private theorem spatialInsertion_bound (hd : 5 ≤ d) (n : ℕ) (hn : n ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Grid d,
      spatialInsertion d n x ≤ C*radialWeight (1+n/16) x := by
  induction n with
  | zero => exact ⟨1,zero_le_one,fun x => by simp [spatialInsertion,radialWeight,spatialKernel]⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih (by omega)
    have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
    have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    obtain ⟨D,hD,hx⟩ := spatialConvolution_dominate (by omega : 0<d)
      (spatialInsertion d n) (1+n/16) 0 (1/16) C (by norm_num) (by positivity) hC
      (by push_cast; linarith) (spatialInsertion_nonneg d n) h
    refine ⟨D,hD,fun x => ?_⟩
    have he := (hx x).2
    change spatialConvolution _ _ x ≤ _
    convert he using 3 <;> push_cast <;> ring

theorem spatialInsertion_step_summable (d n : ℕ) (hd : 5 ≤ d) (hn : n≤2) (x : Grid d) :
    Summable (fun y => spatialInsertion d n y*spatialKernel 0 (x-y)) := by
  obtain ⟨C,hC,h⟩ := spatialInsertion_bound hd n hn
  have hd' : (5:ℝ)≤d := by exact_mod_cast hd
  have hn' : (n:ℝ)≤2 := by exact_mod_cast hn
  obtain ⟨D,hD,hx⟩ := spatialConvolution_dominate (by omega : 0<d)
    (spatialInsertion d n) (1+n/16) 0 (1/16) C (by norm_num) (by positivity) hC
    (by push_cast;linarith) (spatialInsertion_nonneg d n) h
  exact (hx x).1

/-- For l=n+1=1,2,3 this is precisely the kernel
k₁*k₀^(l−1)*k₁ of (M.8). Its square sum is uniform under restriction
to any physical finite box. The endpoint convolution also converges absolutely. -/
theorem sensitivitySpatialKernel_sq_summable (d n : ℕ) (hd : 5 ≤ d) (hn : n ≤ 2) :
    (∀ x : Grid d, Summable (fun y => spatialInsertion d n y*spatialKernel 1 (x-y))) ∧
      Summable (fun x => (sensitivitySpatialKernel d n x)^2) := by
  obtain ⟨C,hC,h⟩ := spatialInsertion_bound hd n hn
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  let b := 1+(n:ℝ)/16+(1:ℝ)+1/16
  obtain ⟨D,hD,hf⟩ := spatialConvolution_dominate (by omega : 0<d)
    (spatialInsertion d n) (1+n/16) 1 (1/16) C (by norm_num) (by positivity) hC
    (by push_cast; linarith) (spatialInsertion_nonneg d n) h
  refine ⟨fun x => (hf x).1,?_⟩
  have hrad : Summable (fun x : Grid d => (radialWeight b x)^2) := by
    have H := gridRadius_summable (by omega : 0<d)
      (p:=((d:ℝ)-b)*2) (by dsimp [b]; linarith)
    apply H.congr
    intro x
    rw [radialWeight,← rpow_natCast,← rpow_mul (by positivity : (0:ℝ) ≤ 1+gridRadius x)]
    congr 1
    push_cast
    ring
  apply (hrad.mul_left (D^2)).of_nonneg_of_le (fun x => sq_nonneg _)
  intro x
  rw [← mul_pow]
  have hx : 0 ≤ sensitivitySpatialKernel d n x := tsum_nonneg (fun y =>
    mul_nonneg (spatialInsertion_nonneg d n y) (positivity_spatial 1 _))
  simpa only [b,Nat.cast_one] using pow_le_pow_left₀ hx (hf x).2 2

/-- The full parenthesis in (M.8), including the direct point-source term.
For j = 1, 2, 3, 4 there are j−1 additional convolutions. -/
def coordinateSensitivityEnvelope (d j : ℕ) (x : Grid d) : ℝ :=
  spatialKernel 2 x + ∑ n ∈ Finset.range (j-1), sensitivitySpatialKernel d n x

theorem coordinateSensitivityEnvelope_sq_summable (d j : ℕ) (hd : 5 ≤ d) (hj : j ≤ 4) :
    Summable (fun x : Grid d => (coordinateSensitivityEnvelope d j x)^2) := by
  let S := Finset.range (j-1)
  have hs (n) (hn : n ∈ S) : Summable (fun x : Grid d => (sensitivitySpatialKernel d n x)^2) := by
    have hn' := Finset.mem_range.mp hn
    exact (sensitivitySpatialKernel_sq_summable d n hd (by omega)).2
  have hsum : Summable (fun x => ∑ n ∈ S, (sensitivitySpatialKernel d n x)^2) := summable_sum hs
  have head := spatialKernel_two_square hd
  apply ((head.mul_left 2).add (hsum.mul_left (2*S.card:ℝ))).of_nonneg_of_le (fun x => sq_nonneg _)
  intro x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) S (fun _ => 1) (fun n => sensitivitySpatialKernel d n x)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hcs
  change (spatialKernel 2 x+∑ n ∈ S, sensitivitySpatialKernel d n x)^2 ≤
    2*(spatialKernel 2 x)^2 + (2*S.card:ℝ)*(∑ n ∈ S, (sensitivitySpatialKernel d n x)^2)
  nlinarith only [hcs,sq_nonneg (spatialKernel 2 x-∑ n ∈ S, sensitivitySpatialKernel d n x)]

theorem coordinateSensitivityEnvelope_nonneg (d j : ℕ) (x : Grid d) :
    0 ≤ coordinateSensitivityEnvelope d j x := add_nonneg (positivity_spatial ..)
      (Finset.sum_nonneg (fun n _ => tsum_nonneg (fun y =>
        mul_nonneg (spatialInsertion_nonneg d n y) (positivity_spatial 1 _))))

/-- Once (M.8) is available, the exterior sum in product Poincaré has an
exponentially small squared budget. Offset injection into the whole lattice
keeps the constant independent of the size and position of the box. -/
theorem sensitivity_exterior_square {d N j : ℕ} (hd : 5 ≤ d) (hj : j ≤ 4)
    (x : Site d N) (s : ℝ) (hs : 0 ≤ s) (r : ℕ) (u : Site d N → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ y, |u y| ≤ C*exp (-s*gridRadius (gridSite y-gridSite x))*
        coordinateSensitivityEnvelope d j (gridSite y-gridSite x)) :
    (∑ y, if r < gridRadius (gridSite y-gridSite x) then (exp (s*r)*u y)^2 else 0) ≤
      C^2*(∑' z : Grid d, (coordinateSensitivityEnvelope d j z)^2) := by
  classical
  let δ (y : Site d N) := gridSite y-gridSite x
  have inj : Function.Injective δ := by
    intro y z he
    have hgrid : gridSite y=gridSite z := sub_left_inj.mp he
    funext i
    apply Fin.ext
    have hi := congrFun hgrid i
    change ((y i).val:ℤ)=((z i).val:ℤ) at hi
    exact_mod_cast hi
  have ht := Summable.tsum_le_tsum_of_inj
    (f:=fun y => (coordinateSensitivityEnvelope d j (δ y))^2)
    (g:=fun z => (coordinateSensitivityEnvelope d j z)^2) δ inj (fun _ _ => sq_nonneg _)
    (fun _ => le_rfl) (hasSum_fintype _).summable (coordinateSensitivityEnvelope_sq_summable d j hd hj)
  rw [tsum_fintype] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hn := coordinateSensitivityEnvelope_nonneg d j (δ y)
  split_ifs with hy
  · have h₁ : exp (s*r)*exp (-s*gridRadius (δ y)) ≤ 1 := by
      rw [← exp_add,exp_le_one_iff]
      have hdist : (r:ℝ) ≤ gridRadius (δ y) := by exact_mod_cast hy.le
      linarith only [mul_le_mul_of_nonneg_left hdist hs]
    have h₂ := mul_le_mul_of_nonneg_left (h y) (exp_pos (s*r)).le
    have h₃ := mul_le_of_le_one_right (mul_nonneg hC hn) h₁
    change exp (s*r)*|u y| ≤ exp (s*r)*(C*exp (-s*gridRadius (δ y))*coordinateSensitivityEnvelope d j (δ y)) at h₂
    have hh : exp (s*r)*|u y| ≤ C*coordinateSensitivityEnvelope d j (δ y) := by
      calc
        _ ≤ _ := h₂
        _ = (C*coordinateSensitivityEnvelope d j (δ y))*(exp (s*r)*exp (-s*gridRadius (δ y))) := by ring
        _ ≤ _ := h₃
    rw [← mul_pow,← sq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (abs_nonneg _)) hh 2
  · positivity

end
end RFHeisenberg
