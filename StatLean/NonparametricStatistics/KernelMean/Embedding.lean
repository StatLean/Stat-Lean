import StatLean.NonparametricStatistics.RKHS.Continuity
import StatLean.NonparametricStatistics.RKHS.IntegralOperator

/-!
# Kernel means and maximum mean discrepancy

The kernel mean is the Bochner integral of the kernel section. Differences of these mean
vectors represent differences of expectations on the RKHS. The supremum on its closed unit
ball is attained, including when the means agree. No characteristic-kernel assumption is used.

References: Muandet, Fukumizu, Sriperumbudur and Schölkopf, *Kernel Mean Embedding of
Distributions: A Review and Beyond* (2017), Definition 3.1, Lemma 3.1 and §3.5. See also
Gretton et al., *A Kernel Two-Sample Test*, JMLR 13 (2012), Lemma 4.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace StatLean.NonparametricStatistics

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H X ℝ]

variable (H) in
/-- The Bochner mean of the kernel section, used under integrability of that section. -/
noncomputable def kernelMean (P : Measure X) : H :=
  ∫ x, kernelFun H x ∂P

variable (H) in
/-- The RKHS distance between two kernel means. It may vanish for distinct laws. -/
noncomputable def kernelDiscrepancy (P Q : Measure X) : ℝ :=
  ‖kernelMean H P - kernelMean H Q‖

variable {P Q : Measure X}

/-- A finite expected kernel diagonal suffices for square integrability of the sections. -/
theorem kernelFun_memLp_two
    -- USER-INPUT: strong measurability of the kernel section
    (hφ : AEStronglyMeasurable (kernelFun H) P)
    -- USER-INPUT: finite expected kernel diagonal
    (hd : Integrable (fun x => scalarKernel H x x) P) :
    MemLp (kernelFun H) 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hφ]
  simpa only [scalarKernel_self, RCLike.ofReal_real_eq_id, id_eq] using hd

/-- The kernel mean represents integration of all RKHS functions. -/
theorem inner_kernelMean
    -- USER-INPUT: integrability of the kernel section
    (hP : Integrable (kernelFun H) P) (f : H) :
    ⟪f, kernelMean H P⟫ = ∫ x, f x ∂P := by
  rw [kernelMean, ← integral_inner hP]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪f, kernelFun H x⟫ = f x
  rw [real_inner_comm, inner_kernelFun]

/-- Inner products of kernel means are iterated kernel integrals. -/
theorem inner_kernelMean_kernelMean
    -- USER-INPUT: integrability under the first law
    (hP : Integrable (kernelFun H) P)
    -- USER-INPUT: integrability under the second law
    (hQ : Integrable (kernelFun H) Q) :
    ⟪kernelMean H P, kernelMean H Q⟫ =
      ∫ x, ∫ y, scalarKernel H x y ∂Q ∂P := by
  rw [real_inner_comm, inner_kernelMean hP]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [← inner_kernelFun x, inner_kernelMean hQ]
  exact integral_congr_ae (ae_of_all _ fun y => by
    rw [scalarKernel_eq_inner, real_inner_comm, inner_kernelFun])

omit [CompleteSpace H] in
private lemma max_inner (d : H) :
    IsGreatest {z : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ ⟪f, d⟫ = z} ‖d‖ := by
  refine ⟨?_, ?_⟩
  · by_cases hd : d = 0
    · exact ⟨0, by simp, by simp [hd]⟩
    · have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
      refine ⟨‖d‖⁻¹ • d, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hp.ne', one_mul]
  · rintro _ ⟨f, hf, rfl⟩
    exact (real_inner_le_norm f d).trans
      ((mul_le_mul_of_nonneg_right hf (norm_nonneg d)).trans_eq (one_mul _))

/-- Maximum mean discrepancy is the largest expectation gap over the closed unit ball. -/
theorem kernelDiscrepancy_isGreatest
    -- USER-INPUT: integrability under the first law
    (hP : Integrable (kernelFun H) P)
    -- USER-INPUT: integrability under the second law
    (hQ : Integrable (kernelFun H) Q) :
    IsGreatest {z : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧
      (∫ x, f x ∂P) - (∫ x, f x ∂Q) = z}
      (kernelDiscrepancy H P Q) := by
  simp_rw [← inner_kernelMean hP, ← inner_kernelMean hQ, ← inner_sub_right]
  exact max_inner _

/-- Squared discrepancy as two independent within-law terms and a cross term. -/
theorem kernelDiscrepancy_sq
    -- USER-INPUT: integrability under the first law
    (hP : Integrable (kernelFun H) P)
    -- USER-INPUT: integrability under the second law
    (hQ : Integrable (kernelFun H) Q) :
    kernelDiscrepancy H P Q ^ 2 =
      (∫ x, ∫ y, scalarKernel H x y ∂P ∂P) -
      2 * (∫ x, ∫ y, scalarKernel H x y ∂Q ∂P) +
      (∫ x, ∫ y, scalarKernel H x y ∂Q ∂Q) := by
  rw [kernelDiscrepancy, norm_sub_sq_real, ← inner_kernelMean_kernelMean hP hP,
    ← inner_kernelMean_kernelMean hP hQ, ← inner_kernelMean_kernelMean hQ hQ,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end StatLean.NonparametricStatistics
