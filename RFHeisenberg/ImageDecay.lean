import RFHeisenberg.HeatGreenDifference
import RFHeisenberg.SpatialEnvelope
import RFHeisenberg.ImageGeometry

/-! # Uniform summation over reflected Dirichlet images

For closed-box coordinates, every image is at least as far away as the
original point. Separating half the mass exponential controls the sum over
periods uniformly when the box width is at least one correlation length.
-/

namespace RFHeisenberg.KilledWalk
open Real
noncomputable section
variable {d N : ℕ}

private abbrev rad (z : Grid d) := ‖fun i => (z i : ℝ)‖

private theorem rad_eq_radius (hd : 0 < d) (z : Grid d) :
    rad z = (gridRadius z : ℝ) := by
  have h (i : Fin d) : ((z i).natAbs : ℝ) = ‖(z i : ℝ)‖ := by
    rw [Real.norm_eq_abs,← Int.cast_abs]
    have hh := congrArg (fun a : ℤ => (a:ℝ)) (Int.natCast_natAbs (z i))
    simpa only [Int.cast_natCast] using hh
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro i
    rw [← h]
    exact_mod_cast Finset.le_sup (s := Finset.univ) (f := fun i => (z i).natAbs) (Finset.mem_univ i)
  · obtain ⟨i,_,hi⟩ := Finset.sup_mem_of_nonempty (f := fun i => (z i).natAbs)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
    change ((Finset.univ.sup (fun i => (z i).natAbs) : ℕ) : ℝ) ≤ _
    rw [← hi,h]
    exact norm_le_pi_norm (fun j => (z j : ℝ)) i

private theorem exp_radius_summable (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Grid d => exp (-a*rad z)) := by
  let n := d+1
  have hs := gridRadius_summable (p := (n:ℝ)) hd (by dsimp [n]; push_cast; linarith)
  let C := exp a * (n.factorial : ℝ) / a^n
  apply (hs.mul_left C).of_nonneg_of_le (fun z => (exp_pos _).le)
  intro z
  let r := 1+(gridRadius z : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have he := Real.pow_div_factorial_le_exp (a*r) (by positivity) n
  rw [mul_pow] at he
  have hp : r^n ≤ ((n.factorial:ℝ)/a^n)*exp (a*r) := by
    rw [show ((n.factorial:ℝ)/a^n)*exp (a*r) = ((n.factorial:ℝ)*exp (a*r))/a^n by ring]
    exact (le_div_iff₀' (pow_pos ha n)).mpr ((div_le_iff₀' (by positivity : 0 < (n.factorial:ℝ))).mp he)
  rw [rad_eq_radius hd z]
  change exp (-a*(gridRadius z:ℝ)) ≤ C*r^(-(n:ℝ))
  rw [Real.rpow_neg hr.le,Real.rpow_natCast,← div_eq_mul_inv]
  apply (le_div_iff₀' (pow_pos hr n)).mpr
  apply (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add,show a*r + -a*(gridRadius z : ℝ) = a by dsimp [r]; ring]
  dsimp [C]
  ring

private theorem coord_separation (L X Y k : ℤ) (hL : 0 ≤ L) (hx : 0 ≤ X ∧ X ≤ L)
    (hy : 0 ≤ Y ∧ Y ≤ L) (s : Bool) :
    |X-Y| ≤ |X-(if s then -Y else Y)-2*L*k| := by
  by_cases hk : k = 0
  · subst k
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true,mul_zero,sub_zero,sub_neg_eq_add]
    · exact le_rfl
    · rw [abs_of_nonneg (by linarith : 0 ≤ X+Y),abs_le]
      constructor <;> omega
  · by_cases hp : 0 < k
    · have h : L ≤ L*k := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hL
      cases s <;> simp only [Bool.false_eq_true,if_false,if_true,sub_neg_eq_add] <;>
        apply le_trans _ (neg_le_abs _) <;> rw [abs_le] <;> constructor <;> linarith
    · have h : L*k ≤ -L := by
        simpa using mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hL
      cases s <;> simp only [Bool.false_eq_true,if_false,if_true,sub_neg_eq_add] <;>
        apply le_trans _ (le_abs_self _) <;> rw [abs_le] <;> constructor <;> linarith

private def shifted (y : Grid d) (σ : Fin d → Bool) (i : Fin d) :=
  if σ i then -(y i+1) else y i+1

private theorem offset_coord (x y : Grid d) (σ : Fin d → Bool) (k : Grid d) (i : Fin d) :
    imageOffset N x y σ k i = (x i+1)-shifted y σ i-2*((N:ℤ)+1)*k i := by
  simp only [imageOffset,shifted]
  ring

/-- All the reflected and translated displacements dominate the original
closed-box separation in the supremum norm. -/
theorem imageOffset_separation (x y : Grid d) (σ : Fin d → Bool) (k : Grid d)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ N) (hy : ∀ i, -1 ≤ y i ∧ y i ≤ N) :
    rad (x-y) ≤ rad (imageOffset N x y σ k) := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply le_trans _ (norm_le_pi_norm (fun l => ((imageOffset N x y σ k l):ℝ)) i)
  simp only [Real.norm_eq_abs,← Int.cast_abs]
  apply Int.cast_le.mpr
  rw [offset_coord]
  have hh := coord_separation ((N:ℤ)+1) (x i+1) (y i+1) (k i) (by omega)
    (by have h := hx i; omega) (by have h := hy i; omega) (σ i)
  simpa only [add_sub_add_right_eq_sub,Pi.sub_apply,shifted] using hh

private theorem period_length (hd : 0 < d) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ N) (hy : ∀ i, -1 ≤ y i ∧ y i ≤ N) :
    2*((N:ℝ)+1)*(rad k-1) ≤ rad (imageOffset N x y σ k) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun l => |(k l : ℝ)|)
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  have hki : rad k = |(k i:ℝ)| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun l => hi l (Finset.mem_univ _)))
    (norm_le_pi_norm (fun l => (k l:ℝ)) i)
  have hxy : |(x i+1)-shifted y σ i| ≤ 2*((N:ℤ)+1) := by
    have hh := hx i
    have hh' := hy i
    unfold shifted
    cases σ i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [abs_le] <;> omega
  have he : 2*((N:ℤ)+1)*|k i| ≤ 2*((N:ℤ)+1) + |imageOffset N x y σ k i| := by
    have h := abs_sub_le ((x i+1)-shifted y σ i) (0:ℤ) (imageOffset N x y σ k i)
    rw [sub_zero,zero_sub,abs_neg] at h
    rw [show (x i+1)-shifted y σ i-imageOffset N x y σ k i = 2*((N:ℤ)+1)*k i by rw [offset_coord]; ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((N:ℤ)+1))] at h
    linarith
  have hc : 2*((N:ℝ)+1)*|(k i:ℝ)| ≤ 2*((N:ℝ)+1)+|(imageOffset N x y σ k i : ℝ)| := by
    exact_mod_cast he
  rw [hki]
  apply le_trans _ (norm_le_pi_norm (fun l => (imageOffset N x y σ k l : ℝ)) i)
  rw [Real.norm_eq_abs]
  linarith

private theorem offset_injective (N : ℕ) (x y : Grid d) (σ : Fin d → Bool) :
    Function.Injective (imageOffset N x y σ) := by
  intro k l h
  funext i
  have hi := congrFun h i
  rw [offset_coord,offset_coord] at hi
  exact mul_left_cancel₀ (by positivity : (2*((N:ℤ)+1)) ≠ 0) (sub_right_inj.mp hi)

/-- The M.7 envelope at a lattice displacement, with a free exponent
for applications to all three difference orders. -/
def imageEnvelope (μ e : ℝ) (z : Grid d) :=
  (1+rad z)^e * exp (-μ*rad z/32)

/-- Absolute summability at fixed endpoints needs no restriction on their
locations and no mass-width assumption. -/
theorem imageEnvelope_summable (hd : 0 < d) (N : ℕ) {μ e : ℝ} (hμ : 0 < μ) (he : e ≤ 0)
    (x y : Grid d) (σ : Fin d → Bool) :
    Summable (fun k => imageEnvelope μ e (imageOffset N x y σ k)) := by
  have h : Summable (fun z : Grid d => imageEnvelope μ e z) := by
    apply (exp_radius_summable hd (a := μ/32) (by positivity)).of_nonneg_of_le
    · intro z
      unfold imageEnvelope
      positivity
    · intro z
      unfold imageEnvelope
      rw [show -μ*rad z/32 = -(μ/32)*rad z by ring]
      apply mul_le_of_le_one_left (exp_pos _).le
      exact rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (fun i => (z i:ℝ))]) he
  exact h.comp_injective (offset_injective N x y σ)

private theorem imageEnvelope_bound (hd : 0 < d) {μ e : ℝ} (hμ : 0 < μ) (he : e ≤ 0)
    (hm : 1 ≤ μ*N) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ N) (hy : ∀ i, -1 ≤ y i ∧ y i ≤ N) :
    imageEnvelope μ e (imageOffset N x y σ k) ≤
      ((1+rad (x-y))^e * exp (-μ*rad (x-y)/64)) * (exp (1/32) * exp (-(1/32)*rad k)) := by
  let D := rad (imageOffset N x y σ k)
  let R := rad (x-y)
  have hDR : R ≤ D := imageOffset_separation x y σ k hx hy
  have hdk := period_length hd x y σ k hx hy
  change 2*((N:ℝ)+1)*(rad k-1) ≤ D at hdk
  have hD0 : 0 ≤ D := norm_nonneg _
  have hm' : 1 ≤ μ*((N:ℝ)+1) := by linarith
  have htail : 2*(rad k-1) ≤ μ*D := by
    by_cases h : 0 ≤ rad k-1
    · have h1 := mul_le_mul_of_nonneg_right hm' h
      have h2 := mul_le_mul_of_nonneg_left hdk hμ.le
      nlinarith only [h1,h2]
    · exact le_trans (by linarith) (mul_nonneg hμ.le hD0)
  have he' : -μ*D/32 ≤ -μ*R/64+(1/32-(1/32)*rad k) := by
    nlinarith only [htail,mul_le_mul_of_nonneg_left hDR hμ.le]
  calc
    _ ≤ (1+R)^e * exp (-μ*R/64+(1/32-(1/32)*rad k)) :=
      mul_le_mul (rpow_le_rpow_of_nonpos (by dsimp [R]; positivity) (by linarith only [hDR]) he)
        (exp_le_exp.mpr he') (exp_pos _).le (by dsimp [R]; positivity)
    _ = _ := by
      rw [exp_add,show 1/32-(1/32)*rad k = 1/32+(-(1/32))*rad k by ring,exp_add]
      dsimp [R]; ring

/-- Uniform absolute envelope sum, with normalized fourth-order and
lower-order weights covered simultaneously. The constant is independent
of box size, endpoints, sign choice, mass, and nonpositive exponent. -/
theorem imageEnvelope_sum (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ e : ℝ}, 0 < μ → e ≤ 0 → 1 ≤ μ*N →
      ∀ (x y : Grid d), (∀ i, -1 ≤ x i ∧ x i ≤ N) → (∀ i, -1 ≤ y i ∧ y i ≤ N) →
      ∑ σ : Fin d → Bool, ∑' k, imageEnvelope μ e (imageOffset N x y σ k) ≤
        C * (1+rad (x-y))^e * exp (-μ*rad (x-y)/64) := by
  let g (k : Grid d) := exp (1/32)*exp (-(1/32)*rad k)
  have hs : Summable g := (exp_radius_summable hd (a := 1/32) (by norm_num)).mul_left _
  have hsum : 0 ≤ ∑' k, g k := tsum_nonneg (fun _ => by dsimp [g]; positivity)
  let c := (Fintype.card (Fin d → Bool) : ℝ)*(∑' k, g k)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c+1,by positivity,?_⟩
  intro N μ e hμ he hm x y hx hy
  let H := (1+rad (x-y))^e*exp (-μ*rad (x-y)/64)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hf (σ : Fin d → Bool) := (imageEnvelope_summable hd N hμ he x y σ).tsum_le_tsum
    (fun k => imageEnvelope_bound hd hμ he hm x y σ k hx hy) (hs.mul_left H)
  calc
    _ ≤ ∑ _ : Fin d → Bool, (∑' k, H*g k) := Finset.sum_le_sum (fun i _ => hf i)
    _ = c*H := by rw [tsum_mul_left,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; dsimp [c]; ring
    _ ≤ (c+1)*H := mul_le_mul_of_nonneg_right (by linarith : c ≤ c+1) hH
    _ = _ := by dsimp [H]; ring

/-- Absolute convergence for the actual massive Green differences, even
when the endpoints lie outside the closed physical box. -/
theorem imageGreenDiff_summable (hd : 2 < d) (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (x y : Grid d) (σ : Fin d → Bool) (ss : List (Direction d)) (hs : ss.length ≤ 2) :
    Summable (fun k => |latticeGreenDiff (μ^2) (ss.map (step 0)) (imageOffset N x y σ k)|) := by
  obtain ⟨C,hC,hG⟩ := latticeGreenDiff_M7 d hd
  have hd' : (2:ℝ)<d := by exact_mod_cast hd
  have he : 2-(d:ℝ)-ss.length ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) ss.length]
  apply ((imageEnvelope_summable (by omega) N hμ he x y σ).mul_left C).of_nonneg_of_le
    (fun _ => abs_nonneg _)
  intro k
  simpa only [imageEnvelope,mul_assoc] using hG hμ h₁ ss hs (imageOffset N x y σ k)

/-- Summation over all signs and periods preserves the differentiated
Green decay through order two, allowing the endpoint shifts and signed
axes to depend on the reflected image. -/
theorem imageGreenDiff_sum (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → 1 ≤ μ*N →
      ∀ (x y : Grid d), (∀ i, -1 ≤ x i ∧ x i ≤ N) → (∀ i, -1 ≤ y i ∧ y i ≤ N) →
      ∀ (m : ℕ), m ≤ 2 → ∀ (ss : (Fin d → Bool) → Grid d → List (Direction d)),
      (∀ σ k, (ss σ k).length = m) →
      ∑ σ : Fin d → Bool, ∑' k, |latticeGreenDiff (μ^2) ((ss σ k).map (step 0))
        (imageOffset N x y σ k)| ≤ C*(1+rad (x-y))^(2-(d:ℝ)-m)*exp (-μ*rad (x-y)/64) := by
  obtain ⟨G,hG,hfull⟩ := latticeGreenDiff_M7 d hd
  obtain ⟨C,hC,himage⟩ := imageEnvelope_sum d (by omega)
  refine ⟨G*C,mul_pos hG hC,?_⟩
  intro N μ hμ h₁ hm x y hx hy m hm' ss hlen
  let e := 2-(d:ℝ)-m
  have hd' : (2:ℝ)<d := by exact_mod_cast hd
  have he : e ≤ 0 := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let F (σ : Fin d → Bool) (k : Grid d) :=
    |latticeGreenDiff (μ^2) ((ss σ k).map (step 0)) (imageOffset N x y σ k)|
  let E (σ : Fin d → Bool) (k : Grid d) := imageEnvelope μ e (imageOffset N x y σ k)
  have hb (σ k) : F σ k ≤ G*E σ k := by
    simpa only [F,E,imageEnvelope,e,hlen,mul_assoc] using
      hfull hμ h₁ (ss σ k) ((hlen σ k).trans_le hm') (imageOffset N x y σ k)
  have hs (σ : Fin d → Bool) : Summable (fun k => G*E σ k) :=
    (imageEnvelope_summable (by omega) N hμ he x y σ).mul_left G
  calc
    _ ≤ ∑ σ : Fin d → Bool, ∑' k, G*E σ k :=
      Finset.sum_le_sum (fun σ _ => ((hs σ).of_nonneg_of_le (fun _ => abs_nonneg _) (hb σ)).tsum_le_tsum (hb σ) (hs σ))
    _ = G * (∑ σ : Fin d → Bool, ∑' k, E σ k) := by simp_rw [tsum_mul_left]; rw [Finset.mul_sum]
    _ ≤ G * (C*(1+rad (x-y))^e * exp (-μ*rad (x-y)/64)) :=
      mul_le_mul_of_nonneg_left (himage hμ he hm x y hx hy) hG.le
    _ = _ := by dsimp [e]; ring

end
end RFHeisenberg.KilledWalk
