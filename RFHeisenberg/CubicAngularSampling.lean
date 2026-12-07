import RFHeisenberg.HomogeneousAngularResponse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Recovery of the entire third angular response and its first derivative
from four fixed angular samples. The denominator at the diagonal samples is
`(cos (π/4))³`, independent of every physical parameter. -/
namespace RFHeisenberg
open Real MvPolynomial
noncomputable section
variable {d N : ℕ}

def cubicSamples : Fin 4 → ℝ := ![0,π/2,π/4,-(π/4)]
def cubicSampleSum (f : ℝ → ℝ) := ∑ i, |f (cubicSamples i)|

private theorem sample_le (f : ℝ → ℝ) (i : Fin 4) : |f (cubicSamples i)| ≤ cubicSampleSum f :=
  Finset.single_le_sum (s:=Finset.univ) (fun j _ => abs_nonneg (f (cubicSamples j))) (Finset.mem_univ i)

private theorem cubic_coefficients {f : ℝ → ℝ} (b : Fin 4 → ℝ)
    (hf : ∀ s, f s = b 0*cos s^3+b 1*cos s^2*sin s+b 2*cos s*sin s^2+b 3*sin s^3) :
    ∀ i, |b i| ≤ 9*cubicSampleSum f := by
  let B := cubicSampleSum f
  let h := sqrt 2 / 2
  have hpos : 1/2 ≤ h := by dsimp [h]; linarith only [Real.one_le_sqrt.mpr (by norm_num : (1:ℝ)≤2)]
  have hpow : (1/8:ℝ) ≤ h^3 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hpos 3
    norm_num at H; exact H
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have b₀ := sample_le f 0
  have b₃ := sample_le f 1
  change |f 0| ≤ B at b₀
  change |f (π/2)| ≤ B at b₃
  simp only [hf, cos_zero,sin_zero,cos_pi_div_two,sin_pi_div_two,one_pow,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,mul_one,zero_add,add_zero] at b₀ b₃
  have bp := sample_le f 2
  have bn := sample_le f 3
  change |f (π/4)| ≤ B at bp
  change |f (-(π/4))| ≤ B at bn
  have ep : f (π/4) = h^3*(b 0+b 1+b 2+b 3) := by
    rw [hf,cos_pi_div_four,sin_pi_div_four]; dsimp [h];ring
  have en : f (-(π/4)) = h^3*(b 0-b 1+b 2-b 3) := by
    rw [hf,cos_neg,sin_neg,cos_pi_div_four,sin_pi_div_four];dsimp [h];ring
  rw [ep,abs_mul,abs_of_nonneg (by positivity : 0≤h^3)] at bp
  rw [en,abs_mul,abs_of_nonneg (by positivity : 0≤h^3)] at bn
  have scale (z : ℝ) (hz : h^3*|z| ≤ B) : |z| ≤ 8*B := by
    linarith only [mul_le_mul_of_nonneg_right hpow (abs_nonneg z),hz]
  obtain ⟨pLo,pHi⟩ := abs_le.mp (scale _ bp)
  obtain ⟨nLo,nHi⟩ := abs_le.mp (scale _ bn)
  obtain ⟨aLo,aHi⟩ := abs_le.mp b₀
  obtain ⟨dLo,dHi⟩ := abs_le.mp b₃
  intro i
  fin_cases i
  all_goals first | change |b 0| ≤ 9*B | change |b 1| ≤ 9*B |
    change |b 2| ≤ 9*B | change |b 3| ≤ 9*B
  all_goals apply abs_le.mpr; constructor <;>
    linarith only [aLo,aHi,dLo,dHi,pLo,pHi,nLo,nHi,hB]

private theorem cubicJet_mul {f g : ℝ → ℝ} {s f' g' : ℝ} {a b : ℕ}
    (hf : HasDerivAt f f' s ∧ |f s|≤1 ∧ |f'|≤a)
    (hg : HasDerivAt g g' s ∧ |g s|≤1 ∧ |g'|≤b) :
    HasDerivAt (fun r => f r*g r) (f'*g s+f s*g') s ∧
      |f s*g s|≤1 ∧ |f'*g s+f s*g'|≤(a+b:ℕ) := by
  refine ⟨hf.1.mul hg.1,?_,?_⟩
  · rw [abs_mul]; exact (mul_le_mul hf.2.1 hg.2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,Nat.cast_add]
    have h₁ := mul_le_mul hf.2.2 hg.2.1 (abs_nonneg _) (Nat.cast_nonneg a)
    have h₂ := mul_le_mul hf.2.1 hg.2.2 (abs_nonneg _) zero_le_one
    simpa using add_le_add h₁ h₂

theorem physical_third_angle_samples (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    let f := fun u => (pinnedAngularJet g μ u).third x
    |f s| ≤ 36*cubicSampleSum f ∧ |deriv f s| ≤ 108*cubicSampleSum f := by
  let f (s : ℝ) := (pinnedAngularJet g μ s).third x
  obtain ⟨P,hP,hrep⟩ := angular_cubic_form g μ x
  obtain ⟨b,hb⟩ := angular_cubic_monomials P hP
  have hf (t : ℝ) := (hrep t).symm.trans (hb (cos t) (sin t))
  change ∀ s, f s = _ at hf
  let B := cubicSampleSum f
  have hB : 0≤B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcoef := cubic_coefficients b hf
  have co : HasDerivAt cos (-sin s) s ∧ |cos s|≤1 ∧ |-sin s|≤(1:ℕ) :=
    ⟨hasDerivAt_cos _, abs_cos_le_one _,by simpa using abs_sin_le_one s⟩
  have si : HasDerivAt sin (cos s) s ∧ |sin s|≤1 ∧ |cos s|≤(1:ℕ) :=
    ⟨hasDerivAt_sin _, abs_sin_le_one _,by simpa using abs_cos_le_one s⟩
  have a := cubicJet_mul (cubicJet_mul co co) co
  have c := cubicJet_mul (cubicJet_mul co co) si
  have e := cubicJet_mul (cubicJet_mul co si) si
  have h := cubicJet_mul (cubicJet_mul si si) si
  have he : f = fun t => b 0*(cos t*cos t*cos t)+b 1*(cos t*cos t*sin t)+
      b 2*(cos t*sin t*sin t)+b 3*(sin t*sin t*sin t) := by
    funext t;rw [hf];ring
  have hd := ((((a.1.const_mul (b 0)).add (c.1.const_mul (b 1))).add
    (e.1.const_mul (b 2))).add (h.1.const_mul (b 3))).deriv
  change deriv (fun t => b 0*(cos t*cos t*cos t)+b 1*(cos t*cos t*sin t)+
    b 2*(cos t*sin t*sin t)+b 3*(sin t*sin t*sin t)) s = _ at hd
  have bound {z A : ℝ} (i : Fin 4) (hz : |z|≤A) : |b i*z|≤9*B*A := by
    rw [abs_mul];exact mul_le_mul (hcoef i) hz (abs_nonneg _) (by positivity)
  have four {y₁ y₂ y₃ y₄ H : ℝ} (h₁ : |y₁|≤H) (h₂ : |y₂|≤H) (h₃ : |y₃|≤H) (h₄ : |y₄|≤H) :
      |y₁+y₂+y₃+y₄| ≤ 4*H := by
    linarith only [abs_add_le (y₁+y₂+y₃) y₄,abs_add_le (y₁+y₂) y₃,abs_add_le y₁ y₂,h₁,h₂,h₃,h₄]
  change |f s| ≤ 36*B ∧ |deriv f s| ≤ 108*B
  rw [he]
  constructor
  · exact (four (bound 0 a.2.1) (bound 1 c.2.1) (bound 2 e.2.1) (bound 3 h.2.1)).trans_eq (by ring)
  · rw [hd]
    exact (four (bound 0 a.2.2) (bound 1 c.2.2) (bound 2 e.2.2) (bound 3 h.2.2)).trans_eq (by norm_num;ring)

end
end RFHeisenberg
