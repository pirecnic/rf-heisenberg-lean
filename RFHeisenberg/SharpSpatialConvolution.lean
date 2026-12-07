import RFHeisenberg.SpatialConvolution
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Ring.Abs

/-! # Sharp convolution estimate for the two first-difference kernels -/

namespace RFHeisenberg
open KilledWalk Real
noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ}

private def latticeBall (d m : ℕ) : Finset (Grid d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m:ℤ)) (m:ℤ))

private theorem mem_latticeBall (x : Grid d) (m : ℕ) : x ∈ latticeBall d m ↔ gridRadius x ≤ m := by
  simp only [latticeBall,Fintype.mem_piFinset,Finset.mem_Icc,gridRadius,Finset.sup_le_iff]
  constructor
  · intro h i _
    have hh := abs_le.mpr (h i)
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  · intro h i
    have hh : ((x i).natAbs:ℤ) ≤ m := by exact_mod_cast h i (Finset.mem_univ i)
    exact abs_le.mp (Int.natCast_natAbs _ ▸ hh)

private theorem card_latticeBall (d m : ℕ) : (latticeBall d m).card=(2*m+1)^d := by
  have h : ((m:ℤ)+1+(m:ℤ)).toNat=2*m+1 := by omega
  simp [latticeBall,Fintype.card_piFinset,Int.card_Icc,h]

private def latticeShell (d : ℕ) : ℕ → Finset (Grid d)
  | 0 => latticeBall d 0
  | n+1 => latticeBall d (n+1) \ latticeBall d n

private theorem mem_latticeShell (x : Grid d) (m : ℕ) : x ∈ latticeShell d m ↔ gridRadius x=m := by
  cases m with
  | zero => simp [latticeShell,mem_latticeBall]
  | succ n => simp only [latticeShell,Finset.mem_sdiff,mem_latticeBall]; omega

theorem integer_shell_card (d : ℕ) (hd : 0 < d) (m : ℕ) :
    ((latticeShell d m).card:ℝ) ≤ (2*d*3^(d-1):ℝ)*(1+m)^(d-1) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  cases m with
  | zero =>
    simp only [latticeShell,card_latticeBall,Nat.mul_zero,zero_add,one_pow,Nat.cast_one,
      Nat.cast_zero,add_zero,mul_one]
    have h3 : (1:ℝ) ≤ 3^(d-1) := one_le_pow₀ (by norm_num)
    nlinarith
  | succ m =>
    have hsub : latticeBall d m ⊆ latticeBall d (m+1) := fun x hx =>
      (mem_latticeBall x _).mpr (Nat.le_succ_of_le ((mem_latticeBall x _).mp hx))
    have hc : (latticeBall d m).card ≤ (latticeBall d (m+1)).card := Finset.card_le_card hsub
    rw [latticeShell,Finset.card_sdiff_of_subset hsub,Nat.cast_sub hc,
      card_latticeBall,card_latticeBall]
    push_cast
    let a : ℝ := 2*((m:ℝ)+1)+1
    let b : ℝ := 2*(m:ℝ)+1
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hba : b ≤ a := by dsimp [a,b]; linarith
    have he := (le_abs_self (a^d-b^d)).trans (abs_pow_sub_pow_le a b d)
    rw [abs_of_nonneg ha,abs_of_nonneg hb,max_eq_left hba,
      show a-b=2 by dsimp [a,b]; ring,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    change a^d-b^d ≤ _
    apply he.trans
    rw [mul_assoc (2*(d:ℝ)),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by dsimp [a]; linarith) _) (by positivity)

private theorem kernel_inv {j : ℕ} (hj : j ≤ d) (x : Grid d) :
    spatialKernel j x = 1/(1+gridRadius x:ℝ)^(d-j) := by
  unfold spatialKernel
  rw [show (j:ℝ)-d = -((d-j:ℕ):ℝ) by rw [Nat.cast_sub hj]; ring,
    rpow_neg (by positivity),rpow_natCast,one_div]

private def shellProfile (d K n : ℕ) : ℝ :=
  if n ≤ K then (2/(1+K:ℝ))^(d-1) else 1/(1+n:ℝ)^(d-1)

private theorem inverse_step (e : ℕ) (he : 0 < e) (m : ℝ) (hm : 0 < m) :
    1/(m+1)^(e+1) ≤ 1/m^e - 1/(m+1)^e := by
  have hm' : 0 < m+1 := by linarith
  have hratio : 1 ≤ (m+1)/m := (one_le_div hm).mpr (by linarith)
  have hpow := pow_le_pow_right₀ hratio (show 1 ≤ e from he)
  rw [pow_one,div_pow] at hpow
  have hmixed := (div_le_div_iff₀ hm (pow_pos hm e)).mp hpow
  have hdiff : m^e ≤ (m+1)^e := pow_le_pow_left₀ hm.le (by linarith) e
  rw [pow_succ]
  field_simp
  nlinarith only [hmixed,hdiff]

private theorem sum_shellProfile (hd : 3 ≤ d) (K M : ℕ) :
    ∑ n ∈ Finset.range M, shellProfile d K n ≤ (2^(d-1)+1)/(1+K:ℝ)^(d-2) := by
  have hd₁ : d-1=(d-2)+1 := by omega
  let a := (2/(1+K:ℝ))^(d-1)
  have hK : (0:ℝ) < 1+K := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hbase : (∑ n ∈ Finset.range (K+1), shellProfile d K n) = (K+1:ℝ)*a := by
    calc _ = ∑ _ ∈ Finset.range (K+1), a := Finset.sum_congr rfl fun n hn =>
           if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
         _ = _ := by simp
  have htail (q : ℕ) :
      (∑ n ∈ Finset.range (K+1+q), shellProfile d K n) + 1/(K+1+q:ℝ)^(d-2) ≤
        (K+1:ℝ)*a+1/(1+K:ℝ)^(d-2) := by
    induction q with
    | zero => simp [hbase,add_comm]
    | succ q ih =>
      rw [Nat.add_succ,Finset.sum_range_succ,show shellProfile d K (K+1+q) =
        1/(1+(K+1+q:ℕ):ℝ)^(d-1) by unfold shellProfile; rw [if_neg (by omega)]]
      push_cast
      have hh := inverse_step (d-2) (by omega) (K+1+q:ℝ) (by positivity)
      rw [← hd₁] at hh
      rw [show (1+(K+1+q:ℝ)) = (K+1+q:ℝ)+1 by ring,
        show (K+1+(q+1):ℝ) = (K+1+q:ℝ)+1 by ring]
      linarith only [ih,hh]
  have hsum : ∑ n ∈ Finset.range M, shellProfile d K n ≤ (K+1:ℝ)*a+1/(1+K:ℝ)^(d-2) := by
    by_cases h : M ≤ K+1
    · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) _)
      · rw [hbase]; exact le_add_of_nonneg_right (by positivity)
      · intro n _ _; unfold shellProfile; split_ifs <;> positivity
    · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_not_ge h))
      rw [hq]
      exact (le_add_of_nonneg_right (by positivity)).trans (htail q)
  apply hsum.trans_eq
  dsimp [a]
  rw [div_pow,hd₁,pow_succ (1+(K:ℝ)),pow_succ (2:ℝ)]
  field_simp
  ring

private def sharpMajorant (d K : ℕ) (y : Grid d) : ℝ :=
  (1/(1+gridRadius y:ℝ)^(d-1))*shellProfile d K (gridRadius y)

private theorem sharpMajorant_sum (hd : 3 ≤ d) (K : ℕ) :
    Summable (sharpMajorant d K) ∧
    (∑' y, sharpMajorant d K y) ≤ (2*d*3^(d-1):ℝ)*((2^(d-1)+1)/(1+K:ℝ)^(d-2)) := by
  classical
  let C := (2*d*3^(d-1):ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp (n) : 0 ≤ shellProfile d K n := by unfold shellProfile; split_ifs <;> positivity
  have hn (y) : 0 ≤ sharpMajorant d K y := mul_nonneg (by positivity) (hp _)
  have hbound (S : Finset (Grid d)) :
      ∑ y ∈ S, sharpMajorant d K y ≤ C*((2^(d-1)+1)/(1+K:ℝ)^(d-2)) := by
    let M := (S.sup gridRadius)+1
    have hmem (y) (hy : y ∈ S) : gridRadius y ∈ Finset.range M :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hy))
    rw [← Finset.sum_fiberwise_of_maps_to hmem]
    calc
      _ ≤ ∑ n ∈ Finset.range M, C*shellProfile d K n := by
        apply Finset.sum_le_sum
        intro n _
        let A := S.filter (fun y => gridRadius y=n)
        have hsub : A ⊆ latticeShell d n := fun y hy =>
          (mem_latticeShell y n).mpr (Finset.mem_filter.mp hy).2
        have hc : (A.card:ℝ) ≤ C*(1+n:ℝ)^(d-1) :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (integer_shell_card d (by omega) n)
        calc
          _ = ∑ _ ∈ A, (1/(1+n:ℝ)^(d-1))*shellProfile d K n :=
            Finset.sum_congr rfl (fun y hy => by rw [sharpMajorant,(Finset.mem_filter.mp hy).2])
          _ = (A.card/(1+n:ℝ)^(d-1))*shellProfile d K n := by simp [div_eq_mul_inv,mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (hp n)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_shellProfile hd K M) hC
  have H := summable_of_sum_le hn hbound
  exact ⟨H,H.tsum_le_of_sum_le hbound⟩

private theorem sharp_half {R Y Z : ℝ} {d : ℕ} (hR : 0 < R) (hY : 0 < Y) (hZ : 0 < Z)
    (h : R ≤ Y+Z) (hYZ : Y ≤ Z) :
    1/Z^(d-1) ≤ if Y ≤ R then (2/R)^(d-1) else 1/Y^(d-1) := by
  split_ifs
  · rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hZ hR).mpr (by linarith)) _
  · rw [← one_div_pow,← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hY hYZ) _

private def radiusOne (x : Grid d) : ℝ := 1+(gridRadius x:ℝ)

private theorem radiusOne_pos (x : Grid d) : 0 < radiusOne x := by
  dsimp [radiusOne]; positivity

private theorem radiusOne_triangle (x y : Grid d) :
    radiusOne x ≤ radiusOne y + radiusOne (x-y) := by
  have hrad : gridRadius x ≤ gridRadius y + gridRadius (x-y) := by
    apply Finset.sup_le
    intro i _
    have h := Int.natAbs_add_le (y i) ((x-y) i)
    have he : y i+(x-y) i = x i := by simp
    rw [he] at h
    exact h.trans (Nat.add_le_add
      (Finset.le_sup (s:=Finset.univ) (f:=fun i => (y i).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (s:=Finset.univ) (f:=fun i => ((x-y) i).natAbs) (Finset.mem_univ i)))
  have hc : (gridRadius x:ℝ) ≤ (gridRadius y:ℝ)+(gridRadius (x-y):ℝ) := by exact_mod_cast hrad
  dsimp [radiusOne]; linarith

private theorem sharpMajorant_nonneg (K : ℕ) (y : Grid d) : 0 ≤ sharpMajorant d K y := by
  unfold sharpMajorant shellProfile
  split_ifs <;> positivity

private theorem sharp_half_kernel (hd : 3 ≤ d) (x w z : Grid d)
    (ht : radiusOne x ≤ radiusOne w + radiusOne z) (hle : radiusOne w ≤ radiusOne z) :
    spatialKernel 1 w*spatialKernel 1 z ≤ sharpMajorant d (gridRadius x) w := by
  rw [kernel_inv (by omega : 1 ≤ d) w,kernel_inv (by omega : 1 ≤ d) z]
  change 1/(radiusOne w)^(d-1)*(1/(radiusOne z)^(d-1)) ≤
    1/(radiusOne w)^(d-1)*shellProfile d (gridRadius x) (gridRadius w)
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (pow_nonneg (radiusOne_pos w).le _))
  have hh := sharp_half (d:=d) (radiusOne_pos x) (radiusOne_pos w) (radiusOne_pos z) ht hle
  have heq : radiusOne w ≤ radiusOne x ↔ gridRadius w ≤ gridRadius x := by simp [radiusOne]
  by_cases hnear : gridRadius w ≤ gridRadius x
  · rw [if_pos (heq.mpr hnear)] at hh
    simpa only [shellProfile,if_pos hnear] using hh
  · rw [if_neg (fun hle => hnear (heq.mp hle))] at hh
    simpa only [shellProfile,if_neg hnear] using hh

private theorem spatial_pair_majorant (hd : 3 ≤ d) (x y : Grid d) :
    spatialKernel 1 y*spatialKernel 1 (x-y) ≤
      sharpMajorant d (gridRadius x) y + sharpMajorant d (gridRadius x) (x-y) := by
  rcases le_total (radiusOne y) (radiusOne (x-y)) with hl|hl
  · exact (sharp_half_kernel hd x y (x-y) (radiusOne_triangle x y) hl).trans
      (le_add_of_nonneg_right (sharpMajorant_nonneg _ _))
  · rw [mul_comm]
    exact (sharp_half_kernel hd x (x-y) y (by rw [add_comm]; exact radiusOne_triangle x y) hl).trans
      (le_add_of_nonneg_left (sharpMajorant_nonneg _ _))

private def spatialReflection (x : Grid d) : Grid d ≃ Grid d where
  toFun y := x-y
  invFun y := x-y
  left_inv _ := sub_sub_cancel ..
  right_inv _ := sub_sub_cancel ..

private theorem convolution_le_two_sums (x : Grid d) (f G : Grid d → ℝ)
    (hG : Summable G) (hf : ∀ y, 0 ≤ f y) (h : ∀ y, f y*f (x-y) ≤ G y+G (x-y)) :
    Summable (fun y => f y*f (x-y)) ∧ spatialConvolution f f x ≤ 2*∑' y, G y := by
  have hshift : Summable (fun y => G (x-y)) := (spatialReflection x).summable_iff.mpr hG
  have hn (y) : 0 ≤ f y*f (x-y) := mul_nonneg (hf _) (hf _)
  have major : Summable (fun y => G y+G (x-y)) := hG.add hshift
  have H := major.of_nonneg_of_le hn h
  refine ⟨H,(H.tsum_le_tsum h major).trans_eq ?_⟩
  have he : (∑' y, G (x-y)) = ∑' y, G y := (spatialReflection x).tsum_eq G
  rw [hG.tsum_add hshift,he,two_mul]

private theorem convolution_majorant_scale (d : ℕ) (hd : 3 ≤ d) (x : Grid d) :
    (∑' y, sharpMajorant d (gridRadius x) y) ≤
      ((2*d*3^(d-1):ℝ)*(2^(d-1)+1))*spatialKernel 2 x := by
  rw [kernel_inv (by omega : 2 ≤ d) x]
  exact (sharpMajorant_sum hd (gridRadius x)).2.trans_eq (by ring)

/-- The exact k₁*k₁ ≤ C k₂ estimate of (QD.5c). -/
theorem spatialKernel_one_convolution (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Grid d,
      Summable (fun y : Grid d => spatialKernel 1 y*spatialKernel 1 (x-y)) ∧
      spatialConvolution (spatialKernel 1) (spatialKernel 1) x ≤ C*spatialKernel 2 x := by
  let C := (2*d*3^(d-1):ℝ)*(2^(d-1)+1)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro x
  obtain ⟨hs,hb⟩ := convolution_le_two_sums x (spatialKernel 1)
    (sharpMajorant d (gridRadius x)) (sharpMajorant_sum hd (gridRadius x)).1
    (fun y => rpow_nonneg (by positivity : (0:ℝ) ≤ 1+gridRadius y) _)
    (spatial_pair_majorant hd x)
  refine ⟨hs,hb.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (convolution_majorant_scale d hd x) (by norm_num)

end
end RFHeisenberg
