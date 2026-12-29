import StatLean.ExperimentalDesign.Core.Design

/-!
# Information in a survey sample

The sample itself and the responses of its members are observed. This condition
is imposed on the support of the design, independently of the loss or target.
-/

namespace StatLean.ExperimentalDesign

variable {U : Type*}

/-- At each possible sample the rule depends only on the responses in that sample. -/
def IsSampleObservable (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ) : Prop :=
  ∀ s ∈ D.support, ∀ y z, (∀ i ∈ s, y i = z i) → T y s = T z s

end StatLean.ExperimentalDesign
