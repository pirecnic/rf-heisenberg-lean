import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Multiset.Replicate

/-! # Counting the signed steps in the contour encoding (F.5) -/

namespace RFHeisenberg.Chaining

/-- Integer step vectors of length `k` with an ℓ¹ budget `T`. -/
def SignedStepVector (k T : ℕ) := {x : Fin k → ℤ // ∑ i, (x i).natAbs ≤ T}

/-- The multiplicity of `some i` records the length of step `i`. The unused
part of the budget is assigned to `none`, making the multiset size exactly `T`. -/
private def stepMagnitudes {k T : ℕ} (x : SignedStepVector k T) : Sym (Option (Fin k)) T :=
  ⟨Multiset.replicate (T - ∑ i, (x.val i).natAbs) none +
    ∑ i, Multiset.replicate (x.val i).natAbs (some i), by
    simp [Multiset.card_sum, Nat.sub_add_cancel x.property]⟩

private theorem count_stepMagnitudes {k T : ℕ} (x : SignedStepVector k T) (i : Fin k) :
    (stepMagnitudes x).val.count (some i) = (x.val i).natAbs := by
  simp [stepMagnitudes, Multiset.count_sum', Multiset.count_replicate]

/-- One sign per coordinate together with the multiset of step magnitudes
determines the signed vector. -/
def signedStepVectorEncoding (k T : ℕ) :
    SignedStepVector k T ↪ (Fin k → Bool) × Sym (Option (Fin k)) T where
  toFun x := (fun i => decide (0 ≤ x.val i), stepMagnitudes x)
  inj' := by
    intro x y h
    apply Subtype.ext
    funext i
    have hsign := congrArg (fun p : (Fin k → Bool) × Sym (Option (Fin k)) T => p.1 i) h
    have hmag := congrArg (fun p : (Fin k → Bool) × Sym (Option (Fin k)) T =>
      p.2.val.count (some i)) h
    change decide (0 ≤ x.val i) = decide (0 ≤ y.val i) at hsign
    change (stepMagnitudes x).val.count (some i) = (stepMagnitudes y).val.count (some i) at hmag
    rw [count_stepMagnitudes, count_stepMagnitudes, Int.natAbs_eq_natAbs_iff] at hmag
    have hnonneg : 0 ≤ x.val i ↔ 0 ≤ y.val i := decide_eq_decide.mp hsign
    omega

noncomputable instance (k T : ℕ) : Fintype (SignedStepVector k T) :=
  Fintype.ofInjective _ (signedStepVectorEncoding k T).injective

/-- The signed step count in (F.5), including zero lengths and zero budget. -/
theorem card_signedStepVector_le (k T : ℕ) :
    Fintype.card (SignedStepVector k T) ≤ 2 ^ k * (T + k).choose k := by
  calc
    _ ≤ Fintype.card ((Fin k → Bool) × Sym (Option (Fin k)) T) :=
      Fintype.card_le_of_injective _ (signedStepVectorEncoding k T).injective
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_fun, Sym.card_sym_eq_choose]
      simp only [Fintype.card_bool, Fintype.card_fin, Fintype.card_option]
      rw [show k + 1 + T - 1 = T + k by omega, Nat.choose_symm_add]

end RFHeisenberg.Chaining
