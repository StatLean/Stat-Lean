import StatLean.TimeSeries.PointProcess.Poisson.LaplaceFunctional

/-!
# The superposition theorem

**Last–Penrose Theorem 3.3 (superposition theorem).** If `η₁, η₂, …` are independent Poisson
processes on `X` with intensity measures `λ₁, λ₂, …`, then `η := η₁ + η₂ + ⋯` is a Poisson
process with intensity measure `λ := λ₁ + λ₂ + ⋯`.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §3.2, Theorem 3.3 and equation
(3.1). (`LP §3.2 Thm 3.3`.)

**Proof formalization notes.**
* The book checks the two defining properties directly, through the continuity of Poisson
  probabilities in the parameter and the grouping property of independence. Here the theorem
  is a consequence of the Laplace functional characterisation (Theorem 3.9): the Laplace
  functional of the sum of independent random measures is the infinite product of the Laplace
  functionals (`iIndepFun.laplaceFunctional_sum`), and
  `∏ᵢ exp(-∫ (1 - e^{-u}) dλᵢ) = exp(-∫ (1 - e^{-u}) d(∑ᵢ λᵢ))`.
* The sum `∑ᵢ λᵢ` may fail to be σ-finite even when every `λᵢ` is finite; this is why the
  theory is developed for s-finite intensity measures. No finiteness assumption is needed in
  this file.
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X} {P : Measure Ω}

/-- **Superposition theorem** (Last–Penrose Theorem 3.3). The sum of a sequence of independent
Poisson processes with intensity measures `Λ i` is a Poisson process with intensity measure
`∑ᵢ Λ i`. -/
theorem IsPoissonProcess.sum {η : ℕ → Ω → Measure X} {Λ : ℕ → Measure X}
    -- USER-INPUT: each `η i` is a Poisson process with intensity measure `Λ i`; LP Thm 3.3
    (hη : ∀ i, IsPoissonProcess (η i) (Λ i) P)
    -- USER-INPUT: the processes `η i` are independent; LP Thm 3.3
    (hindep : iIndepFun η P) :
    IsPoissonProcess (fun ω => Measure.sum fun i => η i ω) (Measure.sum Λ) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine isPoissonProcess_of_laplaceFunctional
    (IsPointProcess.sum fun i => (hη i).isPointProcess) fun u hu => ?_
  rw [iIndepFun.laplaceFunctional_sum hindep (fun i => (hη i).measurable) hu,
    lintegral_sum_measure, expNeg_tsum]
  exact iInf_congr fun n => Finset.prod_congr rfl fun i _ => (hη i).laplaceFunctional_eq hu

/-- **Superposition theorem** for a family of independent Poisson processes indexed by an
arbitrary countable type. (For an empty family the conclusion is that the zero process is a
Poisson process with intensity measure `0`; `P` is a probability measure because `iIndepFun`
forces it.) -/
theorem IsPoissonProcess.sum_of_countable {ι : Type*}
    -- USER-INPUT: the family of processes is countable; LP Thm 3.3
    [Countable ι] {η : ι → Ω → Measure X} {Λ : ι → Measure X}
    -- USER-INPUT: each `η i` is a Poisson process with intensity measure `Λ i`; LP Thm 3.3
    (hη : ∀ i, IsPoissonProcess (η i) (Λ i) P)
    -- USER-INPUT: the processes `η i` are independent; LP Thm 3.3
    (hindep : iIndepFun η P) :
    IsPoissonProcess (fun ω => Measure.sum fun i => η i ω) (Measure.sum Λ) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmeas : ∀ i, Measurable (η i) := fun i => (hη i).measurable
  refine isPoissonProcess_of_laplaceFunctional
    (IsPointProcess.sum fun i => (hη i).isPointProcess) fun u hu => ?_
  have hfac := (iIndepFun_iff_laplaceFunctional_sum hmeas).1 hindep
  have hfin : ∀ s : Finset ι, ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u x ∂η i ω) ∂P =
      expNeg (∑ i ∈ s, ∫⁻ x, (1 - expNeg (u x)) ∂Λ i) := by
    intro s
    have h1 : ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u x ∂η i ω) ∂P =
        ∏ i ∈ s, laplaceFunctional (η i) P u := hfac s (fun _ => u) (fun _ => hu)
    rw [h1, expNeg_sum]
    exact Finset.prod_congr rfl fun i _ => (hη i).laplaceFunctional_eq hu
  calc laplaceFunctional (fun ω => Measure.sum fun i => η i ω) P u
      = ∫⁻ ω, ⨅ s : Finset ι, expNeg (∑ i ∈ s, ∫⁻ x, u x ∂η i ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        change expNeg (∫⁻ x, u x ∂Measure.sum fun i => η i ω) = _
        rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_sum, expNeg_iSup]
    _ = ⨅ s : Finset ι, ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u x ∂η i ω) ∂P := by
        refine lintegral_iInf_directed_of_measurable (IsProbabilityMeasure.ne_zero P)
          (fun s => ?_) (fun s => ?_) ?_
        · exact measurable_expNeg.comp
            (Finset.measurable_sum _ fun i _ => (Measure.measurable_lintegral hu).comp (hmeas i))
        · rw [hfin s]
          exact expNeg_ne_top _
        · refine directed_of_isDirected_le fun s t hst ω => ?_
          exact expNeg_antitone (Finset.sum_le_sum_of_subset hst)
    _ = ⨅ s : Finset ι, expNeg (∑ i ∈ s, ∫⁻ x, (1 - expNeg (u x)) ∂Λ i) := iInf_congr hfin
    _ = expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Measure.sum Λ) := by
        rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_sum, expNeg_iSup]

/-- **Superposition theorem** for two independent Poisson processes. -/
theorem IsPoissonProcess.add {η ξ : Ω → Measure X} {Λ Λ' : Measure X}
    -- USER-INPUT: `η` and `ξ` are Poisson processes; LP Thm 3.3
    (hη : IsPoissonProcess η Λ P) (hξ : IsPoissonProcess ξ Λ' P)
    -- USER-INPUT: `η` and `ξ` are independent; LP Thm 3.3
    (hindep : IndepFun η ξ P) :
    IsPoissonProcess (fun ω => η ω + ξ ω) (Λ + Λ') P := by
  have hP : IsProbabilityMeasure P := hη.isProbabilityMeasure
  refine isPoissonProcess_of_laplaceFunctional (hη.isPointProcess.add hξ.isPointProcess)
    fun u hu => ?_
  rw [IndepFun.laplaceFunctional_add hindep hη.measurable hξ.measurable hu,
    hη.laplaceFunctional_eq hu, hξ.laplaceFunctional_eq hu, lintegral_add_measure, expNeg_add]

/-- **Superposition theorem** for finitely many independent Poisson processes. -/
theorem IsPoissonProcess.finset_sum {ι : Type*} [Fintype ι]
    {η : ι → Ω → Measure X} {Λ : ι → Measure X}
    -- USER-INPUT: each `η i` is a Poisson process with intensity measure `Λ i`; LP Thm 3.3
    (hη : ∀ i, IsPoissonProcess (η i) (Λ i) P)
    -- USER-INPUT: the processes `η i` are independent; LP Thm 3.3
    (hindep : iIndepFun η P) :
    IsPoissonProcess (fun ω => ∑ i, η i ω) (∑ i, Λ i) P := by
  simpa only [Measure.sum_fintype] using IsPoissonProcess.sum_of_countable hη hindep

end StatLean.TimeSeries.PointProcess
