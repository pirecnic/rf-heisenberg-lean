import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! A disk-to-circle projection fixing the boundary, with its center moving only in the inner disk. -/

namespace RFHeisenberg.Collar
noncomputable section

def unitDir (z : ℂ) : ℂ := if z = 0 then 1 else (‖z‖⁻¹ : ℝ) • z

@[simp] theorem norm_unitDir (z : ℂ) : ‖unitDir z‖ = 1 := by
  by_cases h : z = 0
  · simp [unitDir,h]
  · simp [unitDir,h]

theorem scale_unitDir (z : ℂ) : ‖z‖ • unitDir z = z := by
  by_cases h : z = 0
  · simp [h]
  · simp [unitDir,h]

private theorem unitDir_difference (v w : ℂ) :
    ‖v‖ * ‖unitDir v-unitDir w‖ ≤ 2*‖v-w‖ := by
  have he : ‖v‖ • (unitDir v-unitDir w) =
      (v-w)+(‖w‖-‖v‖) • unitDir w := by
    rw [smul_sub,sub_smul,scale_unitDir,scale_unitDir]; abel
  calc
    _ = ‖‖v‖ • (unitDir v-unitDir w)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖v-w‖+‖(‖w‖-‖v‖) • unitDir w‖ := he ▸ norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,Real.norm_eq_abs,norm_unitDir,mul_one,abs_sub_comm]
      linarith only [abs_norm_sub_norm_le v w]

/-- This cutoff is one in the half-disk and vanishes on the unit circle. -/
def centerWeight (z : ℂ) : ℝ := min 1 (2*(1-‖z‖))

theorem centerWeight_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ centerWeight z :=
  le_min (by norm_num) (by linarith)

private theorem centerWeight_lip (z w : ℂ) :
    |centerWeight z-centerWeight w| ≤ 2*‖z-w‖ := by
  have hn := abs_le.mp (abs_norm_sub_norm_le z w)
  unfold centerWeight
  simp only [min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

def offset (c z : ℂ) : ℂ := z-centerWeight z • c

/-- Projection to the circle; the value at the single possible singular point is one. -/
def project (c z : ℂ) : ℂ := unitDir (offset c z)

@[simp] theorem norm_project (c z : ℂ) : ‖project c z‖ = 1 := norm_unitDir _

theorem project_on_circle (c z : ℂ) (hz : ‖z‖ = 1) : project c z = z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  simp [project,offset,centerWeight,hz,unitDir,hn]

private theorem offset_lipschitz {c : ℂ} (hc : ‖c‖ ≤ 1/4) (z w : ℂ) :
    ‖offset c z-offset c w‖ ≤ 2*‖z-w‖ := by
  have he : offset c z-offset c w = (z-w)-(centerWeight z-centerWeight w) • c := by
    rw [sub_smul]; unfold offset; abel
  rw [he]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  have hm := mul_le_mul (centerWeight_lip z w) hc (norm_nonneg c)
    (by positivity : 0 ≤ 2*‖z-w‖)
  linarith [norm_nonneg (z-w)]

private theorem offset_outer {c z : ℂ} (hc : ‖c‖ ≤ 1/4) (hz : ‖z‖ ≤ 1)
    (hz' : 1/2 ≤ ‖z‖) : 1/4 ≤ ‖offset c z‖ := by
  have h := norm_sub_norm_le z (centerWeight z • c)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (centerWeight_nonneg hz)] at h
  have hm := mul_le_mul (min_le_left 1 (2*(1-‖z‖))) hc (norm_nonneg c) (by norm_num : (0:ℝ) ≤ 1)
  change centerWeight z*‖c‖ ≤ _ at hm
  change _ ≤ ‖offset c z‖ at h
  linarith

theorem project_outer_lipschitz {c z : ℂ} (hc : ‖c‖ ≤ 1/4) (hz : ‖z‖ ≤ 1)
    (hz' : 1/2 ≤ ‖z‖) (w : ℂ) : ‖project c z-project c w‖ ≤ 16*‖z-w‖ := by
  have hu := unitDir_difference (offset c z) (offset c w)
  have ho := offset_lipschitz hc z w
  have hm := mul_le_mul_of_nonneg_right (offset_outer hc hz hz') (norm_nonneg (project c z-project c w))
  change ‖offset c z‖*‖project c z-project c w‖ ≤ _ at hu
  linarith

def blend (p u : ℂ) (t : ℝ) : ℂ := p+t • (u-p)

theorem blend_mem {p u : ℂ} (hp : ‖p‖=1) (hu : ‖u‖=1) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ‖blend p u t‖ ≤ 1 := by
  have he : blend p u t = ((1:ℝ)-t) • p+t • u := by unfold blend; rw [sub_smul,one_smul,smul_sub]; abel
  rw [he]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht'),hp,hu,mul_one]
  linarith

theorem blend_dist (p u : ℂ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖blend p u t-p‖ ≤ ‖u-p‖ := by
  simp only [blend,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'

theorem blend_edge {p u v : ℂ} {t s a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : |t-s| ≤ a) : ‖blend p u t-blend p v s‖ ≤ ‖u-v‖+a*‖v-p‖ := by
  have he : blend p u t-blend p v s = t • (u-v)+(t-s) • (v-p) := by
    unfold blend; simp only [sub_smul,smul_sub]; abel
  rw [he]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht')
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The regularized reciprocal-square kernel charges a cutoff error only when the input
is a definite distance from the selected axis. -/
theorem project_edge_weight {p c z w : ℂ} (hp : ‖p‖=1) (hc : ‖c‖ ≤ 1/4)
    (hz : ‖z‖ ≤ 1) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    ((a+‖z-c‖)*‖project c z-project c w‖)^2 ≤
      2048*(‖z-w‖^2+a^2*‖z-p‖^2) := by
  let e := ‖project c z-project c w‖
  have he : e ≤ 2 := by simpa [e,show (1:ℝ)+1=2 by norm_num] using norm_sub_le (project c z) (project c w)
  have he0 : 0 ≤ e := norm_nonneg _
  have hzp := norm_sub_norm_le p z
  rw [hp,norm_sub_rev p z] at hzp
  have hε : (a+‖z-c‖)*e ≤ 32*‖z-w‖ + 4*a*‖z-p‖ := by
    by_cases ho : 1/2 ≤ ‖z‖
    · have hden := norm_sub_le z c
      have hprod := mul_le_mul (show a+‖z-c‖ ≤ 2 by linarith) (project_outer_lipschitz hc hz ho w)
        he0 (by norm_num : (0:ℝ) ≤ 2)
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ha) (norm_nonneg (z-p))]
    · have hoff : offset c z = z-c := by simp [offset,centerWeight,min_eq_left (by linarith : 1 ≤ 2*(1-‖z‖))]
      have hh := unitDir_difference (offset c z) (offset c w)
      change ‖offset c z‖*e ≤ _ at hh
      rw [hoff] at hh
      have hL := offset_lipschitz hc z w
      rw [hoff] at hL
      rw [add_mul]
      have hb := mul_le_mul_of_nonneg_left (show 2 ≤ 4*‖z-p‖ by linarith) ha
      nlinarith only [hh,hL,hb,mul_le_mul_of_nonneg_left he ha,norm_nonneg (z-w)]
  have hs := pow_le_pow_left₀ (mul_nonneg (add_nonneg ha (norm_nonneg _)) he0) hε 2
  change ((a+‖z-c‖)*e)^2 ≤ _
  nlinarith only [hs,sq_nonneg (32*‖z-w‖-4*a*‖z-p‖),sq_nonneg (a*‖z-p‖)]

end
end RFHeisenberg.Collar
