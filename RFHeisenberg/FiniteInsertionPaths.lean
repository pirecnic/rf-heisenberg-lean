import RFHeisenberg.AugmentedGreenDecay
import RFHeisenberg.SpatialConvolution

/-! # Majorizing finite insertion paths in the physical augmented gradient

Each lattice site contributes exactly 2d edge slots and one mass slot.
All spatial sums below include every slot, including those on the pins.
-/
namespace RFHeisenberg
open KilledWalk Real
noncomputable section
variable {d N : ℕ}

def envelopeAt (f : Grid d → ℝ) (s : ℝ) (x y : Site d N) :=
  f (gridSite y-gridSite x) * exp (-s*(responseRadius x y:ℝ))

theorem massiveEnvelope_eq (j : ℕ) (h μ : ℝ) (x y : Site d N) :
    massiveEnvelope j h μ x y=envelopeAt (spatialKernel j) (μ/h) x y := by
  unfold massiveEnvelope envelopeAt
  ring_nf

theorem sum_over_augmented_rows (u : Site d N → ℝ) :
    (∑ i : AngularMassSlot d N, u (rowSite i)) = (2*(d:ℝ)+1)*(∑ y, u y) := by
  simp only [Fintype.sum_sum_type,rowSite,Sum.elim_inl,Sum.elim_inr,id_eq,Fintype.sum_prod_type,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← Finset.mul_sum]
  ring

theorem finite_convolution_rows (s : ℝ) (hs : 0≤s) (f g : Grid d → ℝ)
    (hf : ∀ y, 0≤f y) (hg : ∀ y, 0≤g y) (x z : Site d N)
    (he : Summable (fun y => f y*g (gridSite z-gridSite x-y))) :
    (∑ i : AngularMassSlot d N, envelopeAt f s x (rowSite i) * envelopeAt g s (rowSite i) z) ≤
      (2*(d:ℝ)+1)*envelopeAt (spatialConvolution f g) s x z := by
  let R := gridSite z-gridSite x
  let a (y : Site d N) := gridSite y-gridSite x
  let F (j : Grid d) := f j*g (R-j)
  have hinj : Function.Injective a := by
    intro v w hv
    have he : gridSite v=gridSite w := sub_left_inj.mp hv
    funext i
    apply Fin.ext
    have h := congrFun he i
    change ((v i).val:ℤ)=((w i).val:ℤ) at h
    exact_mod_cast h
  have hsum := Summable.tsum_le_tsum_of_inj (f:=fun y => F (a y)) (g:=F) a hinj
    (fun y _ => mul_nonneg (hf _) (hg _)) (fun _ => le_rfl) (hasSum_fintype _).summable he
  rw [tsum_fintype] at hsum
  have hp (y : Site d N) : envelopeAt f s x y * envelopeAt g s y z ≤ F (a y)*exp (-s*responseRadius x z) := by
    have ht : responseRadius x z ≤ responseRadius x y + responseRadius y z := by
      unfold responseRadius gridRadius
      apply Finset.sup_le
      intro i _
      have h : (gridSite z-gridSite x) i = (gridSite y-gridSite x) i + (gridSite z-gridSite y) i := by simp
      rw [h]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (Finset.le_sup (s:=Finset.univ)
        (f:=fun j => ((gridSite y-gridSite x) j).natAbs) (Finset.mem_univ i)) (Finset.le_sup (s:=Finset.univ)
        (f:=fun j => ((gridSite z-gridSite y) j).natAbs) (Finset.mem_univ i)))
    have htr : (responseRadius x z:ℝ)≤(responseRadius x y:ℝ)+(responseRadius y z:ℝ) := by exact_mod_cast ht
    have he' : exp (-s*responseRadius x y)*exp (-s*responseRadius y z)≤exp (-s*responseRadius x z) := by
      rw [← exp_add,exp_le_exp]; nlinarith only [mul_le_mul_of_nonneg_left htr hs]
    have hpos := mul_nonneg (hf (a y)) (hg (gridSite z-gridSite y))
    have hr : R-a y=gridSite z-gridSite y := by dsimp [R,a];abel
    apply le_trans _ (show (f (a y)*g (gridSite z-gridSite y)) *
      (exp (-s*responseRadius x y)*exp (-s*responseRadius y z)) ≤ _ by
        simpa only [F,hr] using mul_le_mul_of_nonneg_left he' hpos)
    dsimp [envelopeAt,a];ring_nf; exact le_rfl
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hp y)
  rw [← Finset.sum_mul] at h
  rw [sum_over_augmented_rows (fun y => envelopeAt f s x y*envelopeAt g s y z)]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hsum (exp_pos _).le)) (by positivity)

def finiteInsertionPath (s : ℝ) : ℕ → Site d N → AngularMassSlot d N → ℝ
  | 0, x, i => envelopeAt (spatialKernel 1) s x (rowSite i)
  | n+1, x, i => ∑ j, finiteInsertionPath s n x j * envelopeAt (spatialKernel 0) s (rowSite j) (rowSite i)

theorem finiteInsertionPath_upper (hd : 5≤d) (s : ℝ) (hs : 0≤s) (n : ℕ) (hn : n≤2)
    (x : Site d N) (i : AngularMassSlot d N) :
    finiteInsertionPath s n x i ≤ (2*(d:ℝ)+1)^n * envelopeAt (spatialInsertion d n) s x (rowSite i) := by
  induction n generalizing i with
  | zero => simp [finiteInsertionPath,spatialInsertion]
  | succ n ih =>
    have he := finite_convolution_rows s hs (spatialInsertion d n) (spatialKernel 0)
      (spatialInsertion_nonneg d n) (fun y => rpow_nonneg (by positivity) _) x (rowSite i)
      (spatialInsertion_step_summable d n hd (by omega) _)
    rw [finiteInsertionPath]
    calc
      _ ≤ ∑ j, (2*(d:ℝ)+1)^n*(envelopeAt (spatialInsertion d n) s x (rowSite j)*
            envelopeAt (spatialKernel 0) s (rowSite j) (rowSite i)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (ih (by omega) j) (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le)
      _ = _ := Finset.mul_sum .. |>.symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : 0≤(2*(d:ℝ)+1)^n)).trans_eq
        (by rw [pow_succ,mul_assoc];rfl)

theorem finiteInsertionPath_close (hd : 5≤d) (s : ℝ) (hs : 0≤s) (n : ℕ) (hn : n≤2)
    (x z : Site d N) :
    (∑ i, finiteInsertionPath s n x i * envelopeAt (spatialKernel 1) s (rowSite i) z) ≤
      (2*(d:ℝ)+1)^(n+1)*envelopeAt (sensitivitySpatialKernel d n) s x z := by
  have he := finite_convolution_rows s hs (spatialInsertion d n) (spatialKernel 1)
    (spatialInsertion_nonneg d n) (fun y => rpow_nonneg (by positivity) _) x z
    ((sensitivitySpatialKernel_sq_summable d n hd hn).1 _)
  calc
    _ ≤ ∑ i, (2*(d:ℝ)+1)^n*(envelopeAt (spatialInsertion d n) s x (rowSite i)*
        envelopeAt (spatialKernel 1) s (rowSite i) z) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (finiteInsertionPath_upper hd s hs n hn x i)
        (mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le)
    _ = _ := Finset.mul_sum .. |>.symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : 0≤(2*(d:ℝ)+1)^n)).trans_eq
      (by rw [pow_succ,mul_assoc];rfl)
end
end RFHeisenberg
