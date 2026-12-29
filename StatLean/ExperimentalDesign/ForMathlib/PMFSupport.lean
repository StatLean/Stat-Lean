import StatLean.ExperimentalDesign.ForMathlib.PMFExpectation

/-!
# Finite expectations on the support

A finite PMF gives zero weight to every value outside its support. The statement
uses the project's real-valued finite expectation, so no measurability or
integrability assumptions are needed.
-/

namespace StatLean.ExperimentalDesign

/-- Values outside the support do not affect a finite PMF expectation. -/
lemma pmfExpect_congr_on_support {Ω : Type*} [Fintype Ω] (D : PMF Ω) {f g : Ω → ℝ}
    (he : ∀ w ∈ D.support, f w = g w) : pmfExpect D f = pmfExpect D g := by
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : D w = 0
  · simp [hw]
  rw [he w hw]

end StatLean.ExperimentalDesign
