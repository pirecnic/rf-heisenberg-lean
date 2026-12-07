import RFHeisenberg.SecondResponseMoments
import RFHeisenberg.PhysicalFirstMoment

/-! # Volume-independent moment bookkeeping for local response factors

Products may use exactly the same sample of the physical square field.
Doubling the exponent controls each product with no independence assumption.
-/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d : ℕ} {ι κ : ℕ → Type*}

abbrev LocalObservable (d : ℕ) (ι : ℕ → Type*) := ∀ {N : ℕ}, ℝ → ℝ → ι N → Field d N → ℝ

def HasUniformEvenMoments (F : LocalObservable d ι) : Prop :=
  (∀ {N : ℕ} (μ s : ℝ) (i : ι N), Continuous (F μ s i)) ∧
  ∀ v : ℕ, ∃ b : ℝ, 0 ≤ b ∧ ∀ {N : ℕ} (μ s : ℝ) (i : ι N),
    (∫ g, |F μ s i g|^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ b

theorem HasUniformEvenMoments.reindex {F : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (f : ∀ {N}, κ N → ι N) :
    HasUniformEvenMoments (d:=d) (ι:=κ) (fun μ s i => F μ s (f i)) :=
  ⟨fun μ s i => hF.1 μ s (f i),fun v => by
    obtain ⟨b,hb,h⟩ := hF.2 v;exact ⟨b,hb,fun μ s i => h μ s (f i)⟩⟩

theorem HasUniformEvenMoments.congr {F G : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (h : ∀ {N} (μ s : ℝ) (i : ι N) g, F μ s i g=G μ s i g) : HasUniformEvenMoments G := by
  have he : @F=@G := by funext N μ s i g;exact h μ s i g
  simpa only [← he] using hF

theorem local_constant_moments (F : ∀ {N : ℕ}, ℝ → ℝ → ι N → ℝ) (b : ℝ)
    (H : ∀ {N : ℕ} (μ s : ℝ) (i : ι N), |F μ s i|≤b) :
    HasUniformEvenMoments (d:=d) (ι:=ι) (fun μ s i _ => F μ s i) := by
  refine ⟨fun _ _ _ => continuous_const, fun v => ⟨|b|^(2*v+2),by positivity,?_⟩⟩
  intro N μ s i
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0<(1:ℝ))
  simpa using pow_le_pow_left₀ (abs_nonneg _) ((H μ s i).trans (le_abs_self _)) (2*v+2)

theorem HasUniformEvenMoments.add {F G : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (hG : HasUniformEvenMoments G) :
    HasUniformEvenMoments (d:=d) (ι:=ι) (fun μ s i g => F μ s i g+G μ s i g) := by
  refine ⟨fun μ s i => (hF.1 μ s i).add (hG.1 μ s i),?_⟩
  intro v
  let n := 2*v+2
  obtain ⟨b,hb,h⟩ := hF.2 v
  obtain ⟨c,hc,k⟩ := hG.2 v
  refine ⟨2^n*(b+c),by positivity,?_⟩
  intro N μ s i
  let ν := squareFieldLaw (Site d N) 1
  have hf := integrable_continuous_square (t:=1) (by norm_num) ((hF.1 μ s i).abs.pow n)
  have hg := integrable_continuous_square (t:=1) (by norm_num) ((hG.1 μ s i).abs.pow n)
  have pt (a b : ℝ) : |a+b|^n ≤ 2^n*(|a|^n+|b|^n) := by
    have hm : |a+b| ≤ 2*max |a| |b| := (abs_add_le ..).trans (by linarith [le_max_left |a| |b|,le_max_right |a| |b|])
    have ht := pow_le_pow_left₀ (abs_nonneg _) hm n
    rw [mul_pow] at ht
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total |a| |b| with h|h
    · rw [max_eq_right h];exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h];exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  calc _ ≤ ∫ g, 2^n*(|F μ s i g|^n+|G μ s i g|^n) ∂ν :=
         integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
           ((hf.add hg).const_mul _) (Filter.Eventually.of_forall (fun _ => pt ..))
       _ ≤ _ := by rw [integral_const_mul,integral_add hf hg];gcongr;exact h μ s i;exact k μ s i

theorem HasUniformEvenMoments.mul {F G : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (hG : HasUniformEvenMoments G) :
    HasUniformEvenMoments (d:=d) (ι:=ι) (fun μ s i g => F μ s i g*G μ s i g) := by
  refine ⟨fun μ s i => (hF.1 μ s i).mul (hG.1 μ s i),?_⟩
  intro v
  let n := 2*v+2
  obtain ⟨b,hb,h⟩ := hF.2 (2*v+1)
  obtain ⟨c,hc,k⟩ := hG.2 (2*v+1)
  have H : 2*(2*v+1)+2=n*2 := by dsimp [n];omega
  simp only [H] at h k
  refine ⟨b+c,by positivity,?_⟩
  intro N μ s i
  let ν := squareFieldLaw (Site d N) 1
  have hf := integrable_continuous_square (t:=1) (by norm_num) ((hF.1 μ s i).abs.pow (n*2))
  have hg := integrable_continuous_square (t:=1) (by norm_num) ((hG.1 μ s i).abs.pow (n*2))
  have pt (a b : ℝ) : |a*b|^n ≤ |a|^(n*2)+|b|^(n*2) := by
    rw [abs_mul,mul_pow,pow_mul,pow_mul]
    nlinarith only [sq_nonneg (|a|^n-|b|^n),sq_nonneg (|a|^n+|b|^n)]
  calc _ ≤ ∫ g, |F μ s i g|^(n*2)+|G μ s i g|^(n*2) ∂ν :=
         integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity)) (hf.add hg)
           (Filter.Eventually.of_forall fun _ => pt ..)
       _ ≤ _ := by rw [integral_add hf hg];exact add_le_add (h μ s i) (k μ s i)

theorem HasUniformEvenMoments.neg {F : LocalObservable d ι} (hF : HasUniformEvenMoments F) :
    HasUniformEvenMoments (d:=d) (ι:=ι) (fun μ s i g => -F μ s i g) := by
  refine ⟨fun μ s i => (hF.1 μ s i).neg, fun v => ?_⟩
  simpa only [abs_neg] using hF.2 v

theorem HasUniformEvenMoments.sub {F G : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (hG : HasUniformEvenMoments G) :
    HasUniformEvenMoments (d:=d) (ι:=ι) (fun μ s i g => F μ s i g-G μ s i g) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem HasUniformEvenMoments.halfSquare {F : LocalObservable d ι} (hF : HasUniformEvenMoments F) :
    HasUniformEvenMoments (d:=d) (ι:=ι) (fun μ s i g => (F μ s i g)^2/2) := by
  have hc := local_constant_moments (d:=d) (ι:=ι) (fun _ _ _ => (1/2:ℝ)) 1
    (fun _ _ _ => by norm_num)
  exact (hc.mul (hF.mul hF)).congr (fun _ _ _ _ => by ring)

theorem HasUniformEvenMoments.sumIndex {F : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    {G : LocalObservable d κ} (hG : HasUniformEvenMoments G) :
    HasUniformEvenMoments (d:=d) (ι:=fun n => ι n ⊕ κ n) (fun μ s i => i.elim (F μ s) (G μ s)) := by
  constructor
  · intro N μ s i;cases i with
    | inl i => exact hF.1 μ s i
    | inr i => exact hG.1 μ s i
  · intro v
    obtain ⟨b,hb,h⟩ := hF.2 v
    obtain ⟨c,hc,k⟩ := hG.2 v
    refine ⟨max b c,hb.trans (le_max_left ..),?_⟩
    intro N μ s i
    cases i with
    | inl i => exact (h μ s i).trans (le_max_left ..)
    | inr i => exact (k μ s i).trans (le_max_right ..)

theorem HasUniformEvenMoments.optional {F : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (a : ∀ {N : ℕ}, κ N → Option (ι N)) :
    HasUniformEvenMoments (d:=d) (ι:=κ)
      (fun μ s i g => (a i).elim 0 (fun j => F μ s j g)) := by
  constructor
  · intro N μ s i
    cases he : a i with
    | none => simpa only [he,Option.elim_none] using (continuous_const : Continuous (fun _ : Field d N => (0:ℝ)))
    | some j => simpa only [he,Option.elim_some] using hF.1 μ s j
  · intro v
    obtain ⟨b,hb,h⟩ := hF.2 v
    refine ⟨b,hb,?_⟩
    intro N μ s i
    cases he : a i <;> simp only [he,Option.elim_none,Option.elim_some]
    · simpa using hb
    · apply h

end
end RFHeisenberg
