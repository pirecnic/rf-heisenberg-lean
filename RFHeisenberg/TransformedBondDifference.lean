import RFHeisenberg.EndpointPrimitives

/-! Exact energy difference from the endpoint decomposition. The endpoint
flux term is explicit and generally remains in the difference. -/

namespace RFHeisenberg
noncomputable section

theorem transformed_bond_difference
    (T S T' : ℝ → ℝ)
    (hT : Continuous T) (hS : Continuous S) (hT' : Continuous T')
    (v u : ℝ) :
    transformedBond T S v u - transformedBond T S 0 0 =
      (leftEndpointPrimitive T S T' v-leftEndpointPrimitive T S T' 0) +
      (rightEndpointPrimitive T S T' u-rightEndpointPrimitive T S T' 0) +
      endpointFlux T S T'*(v-u) +
      (bondRemainder T S T' v u-bondRemainder T S T' 0 0) := by
  rw [transformed_bond_split T S T' hT hS hT' v u,
    transformed_bond_split T S T' hT hS hT' 0 0]
  ring

/-- Even constant endpoint offsets can give a nonzero endpoint flux, so this
term cannot be dropped from the general bond difference identity. -/
theorem endpointFlux_constant_lifts (a b : ℝ) :
    endpointFlux (fun s => s+a) (fun s => s+b) (fun _ => (1:ℝ)) =
      Real.sin (a-b) := by
  unfold endpointFlux endpointMean endpointSlope endpointPeriod
  simp only [one_mul]
  have hconst : (fun s : ℝ => Real.sin (s+a-(s+b))) = fun _ => Real.sin (a-b) := by
    funext s
    congr 1
    ring
  rw [hconst, intervalIntegral.integral_const]
  simp

end
end RFHeisenberg
