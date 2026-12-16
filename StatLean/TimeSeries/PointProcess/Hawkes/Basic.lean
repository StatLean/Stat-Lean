import StatLean.TimeSeries.PointProcess.StochasticIntensity

/-!
# Hawkes processes: the intensity functional and the definition

A **Hawkes process** with baseline (immigration) rate `ν` and fertility rate `h` is a point
process `N` on the half-line `(0, ∞)` whose stochastic intensity is

`λ(t) = ν(t) + ∫_{(-∞, t)} h(t - s) N(ds)`

(Brémaud (12.3), and (12.63) with `φ` the identity). The right-hand side is a functional of the
past of `N`, `hawkesIntensity ν h N t`, and `IsHawkesProcess N ν h 𝓕 P` says that `N` is a point
process without points in `(-∞, 0]` that admits this functional as its stochastic intensity with
respect to the history `𝓕`. A **non-linear Hawkes process** (Kerstan process, Brémaud §12.6)
has the intensity `φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))` for a function `φ : [0, ∞] → [0, ∞]`.

This file contains the definitions and the elementary properties of the intensity functional:
it is monotone in the measure, it depends on the measure only through its restriction to
`(-∞, t)`, and it is measurable in `t` and adapted to the internal history.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §12.1, Example 12.1.3;
§12.2, equation (12.3); §12.6, equation (12.63) and Example 12.6.10. (`Br §12.1`, `Br §12.2`,
`Br §12.6`.)

**Proof formalization notes.**
* *Scope.* The processes are unmarked and univariate, and they are *transient*: empty on
  `(-∞, 0]`, as in Brémaud §12.2 and in the "transient dynamics" of Example 12.6.10. Marked and
  multivariate Hawkes processes and the stationary processes on the whole line
  (Theorem 12.6.9) are not covered.
* *Values in `[0, ∞]`.* The rates `ν`, `h` and the intensity take values in `[0, ∞]`. The
  fertility rate is therefore non-negative (no inhibition), and for the non-linear process `φ`
  maps `[0, ∞]` to itself; the book allows a signed `h` and a Lipschitz `φ : ℝ → ℝ₊`.
* *Definition by the intensity.* The book introduces the Hawkes process as a branching point
  process (Definition 12.1.2 with a Poisson progeny, Example 12.1.3) and uses the stochastic
  intensity (12.3) from §12.2 on. Here the stochastic intensity is the definition; the
  generations of the branching construction appear in
  `StatLean/TimeSeries/PointProcess/Hawkes/Construction.lean`.

**Bibliographic comments.** A. G. Hawkes, *Spectra of some self-exciting and mutually exciting
point processes*, Biometrika 58 (1971); A. G. Hawkes and D. Oakes, *A cluster process
representation of a self-exciting process*, J. Appl. Probab. 11 (1974); J. Kerstan,
*Teilprozesse Poissonscher Prozesse*, Trans. Third Prague Conf. (1964).
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **Hawkes intensity functional** (Brémaud (12.3)): for a measure `N` on the line, a
baseline rate `ν` and a fertility rate `h`,
`hawkesIntensity ν h N t = ν(t) + ∫_{(-∞, t)} h(t - s) N(ds)`. The integral is over the points
strictly before `t`; the value is `∞` when the integral diverges. -/
noncomputable def hawkesIntensity (ν h : ℝ → ℝ≥0∞) (N : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ν t + ∫⁻ s in Iio t, h (t - s) ∂N

/-- The **non-linear Hawkes intensity functional** (Brémaud (12.63) and Example 12.6.10):
`φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))`. For `φ` the identity it is `hawkesIntensity`. -/
noncomputable def nonlinearHawkesIntensity (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (N : Measure ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  φ (hawkesIntensity ν h N t)

/-- **Hawkes process** (Brémaud §12.2, (12.3)): a point process `N` on the line, empty on
`(-∞, 0]`, with stochastic intensity `λ(t) = ν(t) + ∫_{(-∞, t)} h(t - s) N(ds)` with respect to
the history `𝓕` under `P`. -/
structure IsHawkesProcess (N : Ω → Measure ℝ) (ν h : ℝ → ℝ≥0∞) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop where
  /-- Constitutive (Br §12.2): `N` is a point process on the line. -/
  isPointProcess : IsPointProcess N
  /-- Constitutive (Br §12.2: "point processes that are empty on `(-∞, 0)`"): almost surely
  there is no point in `(-∞, 0]`. The origin is excluded as well, so that the process is carried
  by `(0, ∞)`, the set on which the stochastic intensity describes it. -/
  ae_apply_Iic_zero : ∀ᵐ ω ∂P, N ω (Iic 0) = 0
  /-- Constitutive (Br §12.2, eq. (12.3)): the stochastic intensity of `N` with respect to `𝓕`
  is the Hawkes functional of its own past. -/
  hasStochasticIntensity :
    HasStochasticIntensity N (fun t ω => hawkesIntensity ν h (N ω) t) 𝓕 P

/-- **Non-linear Hawkes process** (Kerstan process; Brémaud §12.6, (12.63) and the transient
dynamics of Example 12.6.10): a point process `N` on the line, empty on `(-∞, 0]`, with
stochastic intensity `λ(t) = φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))`. -/
structure IsNonlinearHawkesProcess (N : Ω → Measure ℝ) (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop where
  /-- Constitutive (Br §12.6): `N` is a point process on the line. -/
  isPointProcess : IsPointProcess N
  /-- Constitutive (Br §12.6, Example 12.6.10): almost surely there is no point in
  `(-∞, 0]`. -/
  ae_apply_Iic_zero : ∀ᵐ ω ∂P, N ω (Iic 0) = 0
  /-- Constitutive (Br §12.6, eq. (12.63)): the stochastic intensity of `N` with respect to `𝓕`
  is the non-linear Hawkes functional of its own past. -/
  hasStochasticIntensity :
    HasStochasticIntensity N (fun t ω => nonlinearHawkesIntensity φ ν h (N ω) t) 𝓕 P

section Functional

variable {φ : ℝ≥0∞ → ℝ≥0∞} {ν h : ℝ → ℝ≥0∞} {N N' : Measure ℝ} {t : ℝ}

@[simp] lemma hawkesIntensity_zero_measure (ν h : ℝ → ℝ≥0∞) (t : ℝ) :
    hawkesIntensity ν h 0 t = ν t := by
  simp [hawkesIntensity]

@[simp] lemma nonlinearHawkesIntensity_id (ν h : ℝ → ℝ≥0∞) (N : Measure ℝ) (t : ℝ) :
    nonlinearHawkesIntensity id ν h N t = hawkesIntensity ν h N t := rfl

lemma le_hawkesIntensity (ν h : ℝ → ℝ≥0∞) (N : Measure ℝ) (t : ℝ) :
    ν t ≤ hawkesIntensity ν h N t :=
  le_self_add

/-- The Hawkes intensity is monotone in the configuration. -/
lemma hawkesIntensity_mono (ν h : ℝ → ℝ≥0∞) (hle : N ≤ N') (t : ℝ) :
    hawkesIntensity ν h N t ≤ hawkesIntensity ν h N' t :=
  add_le_add le_rfl (lintegral_mono' (Measure.restrict_mono subset_rfl hle) le_rfl)

/-- The Hawkes intensity is monotone in the baseline rate and in the fertility rate. -/
lemma hawkesIntensity_mono_left {ν ν' h h' : ℝ → ℝ≥0∞} (hν : ν ≤ ν') (hh : h ≤ h')
    (N : Measure ℝ) (t : ℝ) : hawkesIntensity ν h N t ≤ hawkesIntensity ν' h' N t :=
  add_le_add (hν t) (lintegral_mono fun s => hh (t - s))

/-- The Hawkes intensity at time `t` only depends on the configuration strictly before `t`. -/
lemma hawkesIntensity_restrict_Iio (ν h : ℝ → ℝ≥0∞) (N : Measure ℝ) (t : ℝ) :
    hawkesIntensity ν h (N.restrict (Iio t)) t = hawkesIntensity ν h N t := by
  unfold hawkesIntensity
  rw [Measure.restrict_restrict measurableSet_Iio, inter_self]

lemma hawkesIntensity_congr_restrict_Iio (ν h : ℝ → ℝ≥0∞)
    (heq : N.restrict (Iio t) = N'.restrict (Iio t)) :
    hawkesIntensity ν h N t = hawkesIntensity ν h N' t := by
  unfold hawkesIntensity
  rw [heq]

lemma nonlinearHawkesIntensity_congr_restrict_Iio (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (heq : N.restrict (Iio t) = N'.restrict (Iio t)) :
    nonlinearHawkesIntensity φ ν h N t = nonlinearHawkesIntensity φ ν h N' t := by
  unfold nonlinearHawkesIntensity
  rw [hawkesIntensity_congr_restrict_Iio ν h heq]

lemma hawkesIntensity_add_measure (ν h : ℝ → ℝ≥0∞) (N N' : Measure ℝ) (t : ℝ) :
    hawkesIntensity ν h (N + N') t = hawkesIntensity ν h N t + ∫⁻ s in Iio t, h (t - s) ∂N' := by
  unfold hawkesIntensity
  rw [Measure.restrict_add, lintegral_add_measure, add_assoc]

/-- For a configuration without points in `(-∞, 0]` the integral in the Hawkes intensity is
over `(0, t)`. -/
lemma hawkesIntensity_of_apply_Iic_zero (ν h : ℝ → ℝ≥0∞) (hN : N (Iic 0) = 0) (t : ℝ) :
    hawkesIntensity ν h N t = ν t + ∫⁻ s in Ioo 0 t, h (t - s) ∂N := by
  have h0 : N.restrict (Ioi 0) = N := by
    have hadd := Measure.restrict_add_restrict_compl (μ := N)
      (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))
    rwa [Measure.restrict_eq_zero.mpr hN, zero_add, compl_Iic] at hadd
  have h1 : N.restrict (Ioo 0 t) = N.restrict (Iio t) :=
    calc N.restrict (Ioo 0 t) = (N.restrict (Ioi 0)).restrict (Iio t) := by
          rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      _ = N.restrict (Iio t) := by rw [h0]
  unfold hawkesIntensity
  rw [h1]

/-- The Hawkes intensity of an s-finite configuration is a measurable function of time. -/
lemma measurable_hawkesIntensity (hν : Measurable ν) (hh : Measurable h) (N : Measure ℝ)
    [SFinite N] : Measurable (hawkesIntensity ν h N) := by
  have hF : Measurable fun p : ℝ × ℝ => (Iio p.1).indicator (fun s => h (p.1 - s)) p.2 := by
    have heq : (fun p : ℝ × ℝ => (Iio p.1).indicator (fun s => h (p.1 - s)) p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator fun p => h (p.1 - p.2) := by
      funext p
      simp only [indicator, mem_Iio, mem_ofPred_eq]
    rw [heq]
    exact (hh.comp (measurable_fst.sub measurable_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hint : ∀ t : ℝ, ∫⁻ s in Iio t, h (t - s) ∂N =
      ∫⁻ s, (Iio t).indicator (fun s => h (t - s)) s ∂N :=
    fun t => (lintegral_indicator measurableSet_Iio _).symm
  change Measurable fun t => ν t + ∫⁻ s in Iio t, h (t - s) ∂N
  simp_rw [hint]
  exact hν.add (hF.lintegral_prod_right' (ν := N))

lemma measurable_nonlinearHawkesIntensity (hφ : Measurable φ) (hν : Measurable ν)
    (hh : Measurable h) (N : Measure ℝ) [SFinite N] :
    Measurable (nonlinearHawkesIntensity φ ν h N) :=
  hφ.comp (measurable_hawkesIntensity hν hh N)

/-- For fixed `t` the Hawkes intensity is a measurable function of the configuration. -/
lemma measurable_hawkesIntensity_left (ν : ℝ → ℝ≥0∞) (hh : Measurable h) (t : ℝ) :
    Measurable fun N : Measure ℝ => hawkesIntensity ν h N t := by
  have hf : Measurable ((Iio t).indicator fun s => h (t - s)) :=
    (hh.comp (measurable_const.sub measurable_id)).indicator measurableSet_Iio
  have hint := Measure.measurable_lintegral hf
  simp only [lintegral_indicator measurableSet_Iio] at hint
  exact measurable_const.add hint

end Functional

section Process

variable {φ : ℝ≥0∞ → ℝ≥0∞} {ν h : ℝ → ℝ≥0∞} {N : Ω → Measure ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- The Hawkes intensity of a random measure is adapted to its internal history. -/
lemma measurable_hawkesIntensity_internalHistory (ν : ℝ → ℝ≥0∞) (hh : Measurable h)
    (hN : Measurable N) (t : ℝ≥0) :
    Measurable[internalHistory N hN t] fun ω => hawkesIntensity ν h (N ω) t := by
  rw [internalHistory_eq_comap hN t]
  have heq : (fun ω => hawkesIntensity ν h (N ω) t) =
      (fun M : Measure ℝ => hawkesIntensity ν h M t) ∘
        fun ω => (N ω).restrict (Iic (t : ℝ)) := by
    funext ω
    change hawkesIntensity ν h (N ω) t = hawkesIntensity ν h ((N ω).restrict (Iic (t : ℝ))) t
    refine hawkesIntensity_congr_restrict_Iio ν h ?_
    rw [Measure.restrict_restrict measurableSet_Iio,
      inter_eq_self_of_subset_left Iio_subset_Iic_self]
  rw [heq]
  exact (measurable_hawkesIntensity_left ν hh t).comp (comap_measurable _)

lemma measurable_nonlinearHawkesIntensity_internalHistory (hφ : Measurable φ) (ν : ℝ → ℝ≥0∞)
    (hh : Measurable h) (hN : Measurable N) (t : ℝ≥0) :
    Measurable[internalHistory N hN t] fun ω => nonlinearHawkesIntensity φ ν h (N ω) t :=
  hφ.comp (measurable_hawkesIntensity_internalHistory ν hh hN t)

/-- A Hawkes process is the non-linear Hawkes process with `φ` the identity. -/
theorem isNonlinearHawkesProcess_id_iff :
    IsNonlinearHawkesProcess N id ν h 𝓕 P ↔ IsHawkesProcess N ν h 𝓕 P :=
  ⟨fun hN => ⟨hN.isPointProcess, hN.ae_apply_Iic_zero, hN.hasStochasticIntensity⟩,
    fun hN => ⟨hN.isPointProcess, hN.ae_apply_Iic_zero, hN.hasStochasticIntensity⟩⟩

lemma IsHawkesProcess.measurable (hN : IsHawkesProcess N ν h 𝓕 P) : Measurable N :=
  hN.isPointProcess.measurable

lemma IsNonlinearHawkesProcess.measurable (hN : IsNonlinearHawkesProcess N φ ν h 𝓕 P) :
    Measurable N :=
  hN.isPointProcess.measurable

end Process

end StatLean.TimeSeries.PointProcess
