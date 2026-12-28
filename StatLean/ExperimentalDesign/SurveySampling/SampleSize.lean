import StatLean.ExperimentalDesign.Core.Design

/-!
# Fixed-size sampling designs

The support condition concerns the number of distinct individuals in a draw.
-/

namespace StatLean.ExperimentalDesign

variable {U : Type*}

/-- Every sample with positive mass has exactly the requested size. -/
def HasSampleSize (D : SamplingDesign U) (m : ℕ) : Prop :=
  ∀ s ∈ D.support, s.card = m

end StatLean.ExperimentalDesign
