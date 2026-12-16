import StatLean.TimeSeries.PointProcess.ForMathlib.RenewalEquation
import StatLean.TimeSeries.PointProcess.Hawkes.Basic

/-!
# Hawkes processes: mean intensity, mean number of points, extinction

Let `N` be a Hawkes process with baseline rate `ν` and fertility rate `h`, of first order
(`E N((0, t]) < ∞` for all `t`), and write `ρ = ∫₀^∞ h` for the mean number of children of a
point. This file derives the first-moment theory of Brémaud §12.1–12.2 from the stochastic
intensity alone:

* `IsHawkesProcess.meanHawkesIntensity_eq`: the mean intensity `m(t) = E[λ(t)]` solves the
  **renewal equation** `m = ν + h ⋆ m` (Brémaud (12.12));
* `IsHawkesProcess.lintegral_apply_Ioc_le`, `IsHawkesProcess.lintegral_apply_Ioi`: if `ρ < 1`
  then `E N((0, T]) ≤ (∫₀ᵀ ν) / (1 - ρ)` and `E N((0, ∞)) = (∫₀^∞ ν) / (1 - ρ)`;
* `IsHawkesProcess.one_add_lintegral_apply_Ioi`: the total progeny of one ancestor has mean
  `1 / (1 - ρ)` (Brémaud §12.1, the remark after Definition 12.1.1);
* `IsHawkesProcess.ae_exists_apply_Ioi_eq_zero`: **extinction** — if `∫ ν < ∞` and `ρ < 1`
  the process has almost surely finitely many points;
* `IsHawkesProcess.measure_apply_Ioi_ne_zero_le`: **exponential rate of extinction** under a
  light-tail condition (Brémaud Theorem 12.2.1, in non-asymptotic form);
* `IsHawkesProcess.tendsto_meanHawkesIntensity`: for a constant baseline rate `c` the mean
  intensity increases to the stationary value `c / (1 - ρ)` (Brémaud §12.1, the remark after
  Definition 12.1.2).

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §12.1, Definitions 12.1.1 and
12.1.2; §12.2, equations (12.5), (12.8), (12.12), Theorem 12.2.1 and the displays following it.
(`Br §12.1`, `Br §12.2`.)

**Proof formalization notes.**
* *Renewal equation.* `E λ(t) = ν(t) + E ∫_{(0, t)} h(t - s) N(ds)`, and Campbell's formula
  for a point process with a stochastic intensity turns the last term into
  `∫_{(0, t)} h(t - s) m(s) ds`. The first-order hypothesis is what makes the intensity measure
  of `N` absolutely continuous with density `m`; all consequences are then read off the renewal
  equation in `[0, ∞]`
  (`StatLean/TimeSeries/PointProcess/ForMathlib/RenewalEquation.lean`).
* *Rate of extinction.* Brémaud's Theorem 12.2.1 takes for `β` the root of
  `∫ e^{βt} h(t) dt = 1` and uses the key renewal theorem to obtain `P(T > t) ≤ K e^{-βt}` for
  large `t`, with a sharp asymptotic constant. Here `β ≥ 0` is any exponent with
  `ρ_β = ∫ e^{βt} h(t) dt < 1`, and the bound
  `P(N((t, ∞)) ≠ 0) ≤ e^{-βt} (∫ e^{βs} ν(s) ds) / (1 - ρ_β)` holds for every `t ≥ 0`: it only
  uses Markov's inequality and the exponentially tilted renewal equation. The key renewal
  theorem is not formalised.
* *Marks.* The book allows a random fertility rate `h(·, Z)`; the mean theory only involves
  `E[h(·, Z)]`, which plays the role of the deterministic `h` here.
-/

open MeasureTheory ProbabilityTheory ENNReal Set Filter

open scoped ENNReal NNReal Topology

namespace StatLean.TimeSeries.PointProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : Ω → Measure ℝ} {ν h : ℝ → ℝ≥0∞}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- The **mean intensity** `m(t) = E[ν(t) + ∫_{(-∞, t)} h(t - s) N(ds)]` of a point process `N`
on the line with the Hawkes intensity functional (Brémaud §12.2: `λ(t)` in (12.12)). -/
noncomputable def meanHawkesIntensity (ν h : ℝ → ℝ≥0∞) (N : Ω → Measure ℝ) (P : Measure Ω)
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, hawkesIntensity ν h (N ω) t ∂P

/-! ### The intensity measure and the renewal equation -/

lemma IsHawkesProcess.measurable_meanHawkesIntensity [SFinite P]
    (hN : IsHawkesProcess N ν h 𝓕 P) : Measurable (meanHawkesIntensity ν h N P) := by
  exact hN.hasStochasticIntensity.measurable_intensity.lintegral_prod_right' (ν := P)

/-- The mean number of points of a Hawkes process in `(s, t]` is the integral of the mean
intensity. -/
theorem IsHawkesProcess.lintegral_apply_Ioc
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P) {s t : ℝ≥0}
    -- USER-INPUT: `s ≤ t`
    (hst : s ≤ t) :
    ∫⁻ ω, N ω (Ioc (s : ℝ) t) ∂P = ∫⁻ u in Ioc (s : ℝ) t, meanHawkesIntensity ν h N P u := by
  exact hN.hasStochasticIntensity.lintegral_apply_Ioc hst

/-- The mean number of points in `(0, T]`, for a real `T`. -/
private lemma IsHawkesProcess.lintegral_apply_Ioc_zero [SFinite P]
    (hN : IsHawkesProcess N ν h 𝓕 P) (T : ℝ) :
    ∫⁻ ω, N ω (Ioc 0 T) ∂P = ∫⁻ u in Ioc 0 T, meanHawkesIntensity ν h N P u := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Ioc_eq_empty (not_lt.mpr hT.le)]
  · lift T to ℝ≥0 using hT
    have key := hN.lintegral_apply_Ioc (s := 0) (t := T) zero_le
    simpa only [NNReal.coe_zero] using key

/-- The first-order hypothesis, for a real time horizon. -/
private lemma lintegral_apply_Ioc_ne_top_real
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞) (T : ℝ) :
    ∫⁻ ω, N ω (Ioc 0 T) ∂P ≠ ∞ := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Ioc_eq_empty (not_lt.mpr hT.le)]
  · lift T to ℝ≥0 using hT
    exact hfin T

/-- The integral over `(0, t)` as an integral over `(0, ∞)` of an indicator. -/
private lemma setLIntegral_Ioi_indicator_Iio (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioi 0, (Iio t).indicator f s ∂μ = ∫⁻ s in Ioo 0 t, f s ∂μ := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]

/-- A non-zero count of a counting measure is at least `1`. -/
private lemma one_le_apply_of_ne_zero {μ : Measure ℝ} (hμ : IsCountingMeasure μ) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : μ B ≠ 0) : 1 ≤ μ B := by
  rcases hμ.apply_eq_top_or_natCast hB with htop | ⟨k, hk⟩
  · rw [htop]
    exact le_top
  · rw [hk] at h0 ⊢
    have hk0 : k ≠ 0 := fun hk0 => h0 (by rw [hk0, Nat.cast_zero])
    exact Nat.one_le_cast_iff_ne_zero.mpr hk0

/-- The intensity measure of a first-order Hawkes process has the density `m` (the mean
intensity) with respect to Lebesgue measure on `(0, ∞)`. -/
theorem IsHawkesProcess.intensity_eq
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞) :
    intensity N P =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (meanHawkesIntensity ν h N P) := by
  have h0 : intensity N P (Iic 0) = 0 := by
    rw [hN.isPointProcess.intensity_apply P (B := Iic 0) measurableSet_Iic,
      lintegral_congr_ae hN.ae_apply_Iic_zero, lintegral_zero]
  have hset : {x : ℝ | ¬x ∈ Ioi (0 : ℝ)} = Iic 0 := by
    ext x
    simp
  have hr : (intensity N P).restrict (Ioi 0) = intensity N P := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, hset]
    exact h0
  exact hr.symm.trans (hN.hasStochasticIntensity.intensity_restrict_Ioi hfin)

/-- The mean number of points after time `t ≥ 0` is the integral of the mean intensity. -/
private lemma IsHawkesProcess.lintegral_apply_Ioi_eq_setLIntegral [SFinite P]
    (hN : IsHawkesProcess N ν h 𝓕 P)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, N ω (Ioi t) ∂P = ∫⁻ s in Ioi t, meanHawkesIntensity ν h N P s := by
  rw [← hN.isPointProcess.intensity_apply P (B := Ioi t) measurableSet_Ioi, hN.intensity_eq hfin,
    withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi ht)]

/-- **Renewal equation for the mean intensity** (Brémaud (12.12)). The mean intensity of a
first-order Hawkes process satisfies `m(t) = ν(t) + ∫_{(0, t)} h(t - s) m(s) ds`. -/
theorem IsHawkesProcess.meanHawkesIntensity_eq
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞) (t : ℝ) :
    meanHawkesIntensity ν h N P t = ν t + halfConv h (meanHawkesIntensity ν h N P) t := by
  have hsub : Measurable fun s : ℝ => t - s := measurable_const.sub measurable_id
  have hg : Measurable ((Iio t).indicator fun s => h (t - s)) :=
    (hh.comp hsub).indicator measurableSet_Iio
  -- no points on `(-∞, 0]`: the intensity is `ν(t) + ∫_{(0, t)} h(t - s) N(ds)`
  have h1 : meanHawkesIntensity ν h N P t =
      ν t + ∫⁻ ω, ∫⁻ s in Ioi 0, (Iio t).indicator (fun s => h (t - s)) s ∂(N ω) ∂P := by
    have hae : (fun ω => hawkesIntensity ν h (N ω) t) =ᵐ[P]
        fun ω => ν t + ∫⁻ s in Ioi 0, (Iio t).indicator (fun s => h (t - s)) s ∂(N ω) := by
      filter_upwards [hN.ae_apply_Iic_zero] with ω hω
      rw [hawkesIntensity_of_apply_Iic_zero ν h hω t, setLIntegral_Ioi_indicator_Iio]
    rw [meanHawkesIntensity, lintegral_congr_ae hae, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one]
  -- Campbell's formula for the stochastic intensity
  have h2 : ∫⁻ ω, ∫⁻ s in Ioi 0, (Iio t).indicator (fun s => h (t - s)) s ∂(N ω) ∂P =
      ∫⁻ s in Ioi 0,
        (Iio t).indicator (fun s => h (t - s)) s * meanHawkesIntensity ν h N P s :=
    hN.hasStochasticIntensity.lintegral_lintegral_Ioi hfin hg
  have h3 : (fun s => (Iio t).indicator (fun s => h (t - s)) s *
      meanHawkesIntensity ν h N P s) =
      (Iio t).indicator fun s => h (t - s) * meanHawkesIntensity ν h N P s := by
    funext s
    by_cases hs : s ∈ Iio t
    · simp only [indicator_of_mem hs]
    · simp only [indicator_of_notMem hs, zero_mul]
  rw [h1, h2, h3, setLIntegral_Ioi_indicator_Iio]
  rfl

/-- **Uniqueness of the mean intensity.** When `∫₀^∞ h < 1`, the mean intensity of a
first-order Hawkes process is the minimal solution `∑_{k ≥ 0} h^{⋆k} ⋆ ν` of the renewal
equation. -/
theorem IsHawkesProcess.meanHawkesIntensity_eq_renewalSol
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) (t : ℝ) :
    meanHawkesIntensity ν h N P t = renewalSol ν h t := by
  have hm : Measurable (meanHawkesIntensity ν h N P) := hN.measurable_meanHawkesIntensity
  rcases le_or_gt t 0 with ht | ht
  · rw [hN.meanHawkesIntensity_eq hh hfin t, renewalSol_eq hν hh t, halfConv_of_nonpos _ _ ht,
      halfConv_of_nonpos _ _ ht]
  · refine eq_renewalSol_of_eq_add_halfConv hν hh hm
      (fun s _ => hN.meanHawkesIntensity_eq hh hfin s) (fun T => ?_) hρ t ht
    rw [← hN.lintegral_apply_Ioc_zero T]
    exact lintegral_apply_Ioc_ne_top_real hfin T

/-! ### Mean number of points -/

/-- **Mean number of points in a bounded interval.** For a first-order Hawkes process with
`ρ = ∫₀^∞ h < 1`, `E N((0, T]) ≤ (∫₀ᵀ ν) / (1 - ρ)`. -/
theorem IsHawkesProcess.lintegral_apply_Ioc_le
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) (T : ℝ) :
    ∫⁻ ω, N ω (Ioc 0 T) ∂P ≤ (∫⁻ t in Ioc 0 T, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  have hm : Measurable (meanHawkesIntensity ν h N P) := hN.measurable_meanHawkesIntensity
  rw [hN.lintegral_apply_Ioc_zero T]
  refine setLIntegral_Ioc_le_div_of_le_add_halfConv hh hm
    (fun s _ => (hN.meanHawkesIntensity_eq hh hfin s).le) ?_ hρ
  rw [← hN.lintegral_apply_Ioc_zero T]
  exact lintegral_apply_Ioc_ne_top_real hfin T

/-- **Mean total number of points** (Brémaud §12.2, the display after Theorem 12.2.1). For a
first-order Hawkes process with `ρ = ∫₀^∞ h < 1`, `E N((0, ∞)) = (∫₀^∞ ν) / (1 - ρ)`. -/
theorem IsHawkesProcess.lintegral_apply_Ioi
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∫⁻ ω, N ω (Ioi 0) ∂P = (∫⁻ t in Ioi 0, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  have hm : Measurable (meanHawkesIntensity ν h N P) := hN.measurable_meanHawkesIntensity
  rw [hN.lintegral_apply_Ioi_eq_setLIntegral hfin le_rfl]
  refine setLIntegral_Ioi_eq_div_of_eq_add_halfConv hh hm
    (fun s _ => hN.meanHawkesIntensity_eq hh hfin s) (fun T => ?_) hρ
  rw [← hN.lintegral_apply_Ioc_zero T]
  exact lintegral_apply_Ioc_ne_top_real hfin T

/-- **Mean total progeny of one ancestor** (Brémaud §12.1, the remark after Definition 12.1.1:
`E[Z(E)] = 1 / (1 - E[α(E)])`). The descendants of an ancestor at time `0` form a Hawkes
process whose baseline rate is the fertility rate `h` of the ancestor; counting the ancestor,
the mean size of the family is `1 / (1 - ρ)`. -/
theorem IsHawkesProcess.one_add_lintegral_apply_Ioi
    -- USER-INPUT: `P` is a probability measure; Br §12.1
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is the process of descendants of one ancestor; Br Def 12.1.1
    (hN : IsHawkesProcess N h h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br Def 12.1.1
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    1 + ∫⁻ ω, N ω (Ioi 0) ∂P = (1 - ∫⁻ u in Ioi 0, h u)⁻¹ := by
  rw [hN.lintegral_apply_Ioi hh hfin hρ]
  generalize ∫⁻ u in Ioi 0, h u = ρ at hρ ⊢
  have h1 : 1 - ρ ≠ 0 := (tsub_pos_of_lt hρ).ne'
  have h2 : 1 - ρ ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  calc 1 + ρ / (1 - ρ) = (1 - ρ) / (1 - ρ) + ρ / (1 - ρ) := by rw [ENNReal.div_self h1 h2]
    _ = (1 - ρ + ρ) / (1 - ρ) := ENNReal.add_div.symm
    _ = (1 - ρ)⁻¹ := by rw [tsub_add_cancel_of_le hρ.le, one_div]

/-! ### Extinction -/

/-- If the baseline rate is integrable and `ρ < 1`, a first-order Hawkes process has almost
surely finitely many points. -/
theorem IsHawkesProcess.ae_apply_Ioi_lt_top
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the baseline rate is integrable; Br §12.2
    (hνint : ∫⁻ t in Ioi 0, ν t ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∀ᵐ ω ∂P, N ω (Ioi 0) < ∞ := by
  refine ae_lt_top (hN.isPointProcess.measurable_apply measurableSet_Ioi) ?_
  rw [hN.lintegral_apply_Ioi hh hfin hρ]
  exact ENNReal.div_ne_top hνint (tsub_pos_of_lt hρ).ne'

/-- **Extinction** (Brémaud §12.2, conditions (12.5)–(12.6), under which the book studies the
time `T` to extinction). If the baseline rate is integrable and `ρ < 1`, almost surely a
first-order Hawkes process has no point after some finite time. -/
theorem IsHawkesProcess.ae_exists_apply_Ioi_eq_zero
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the baseline rate is integrable; Br §12.2
    (hνint : ∫⁻ t in Ioi 0, ν t ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∀ᵐ ω ∂P, ∃ T : ℝ, N ω (Ioi T) = 0 := by
  filter_upwards [hN.ae_apply_Ioi_lt_top hh hfin hνint hρ] with ω hω
  have hanti : Antitone fun n : ℕ => Ioi (n : ℝ) :=
    fun m n hmn => Ioi_subset_Ioi (Nat.cast_le.mpr hmn)
  have hinter : ⋂ n : ℕ, Ioi (n : ℝ) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact absurd (mem_iInter.mp hx n) (not_lt.mpr hn)
  -- continuity from above along `(n, ∞) ↓ ∅`, the count on `(0, ∞)` being finite
  have hlim : Tendsto (fun n : ℕ => N ω (Ioi (n : ℝ))) atTop (𝓝 0) := by
    have key := tendsto_measure_iInter_atTop (μ := N ω) (s := fun n : ℕ => Ioi (n : ℝ))
      (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
      ⟨0, by simpa only [Nat.cast_zero] using hω.ne⟩
    rw [hinter, measure_empty] at key
    exact key
  -- an `ℕ ∪ {∞}`-valued sequence tending to `0` is eventually `0`
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨n, ?_⟩
  by_contra h0
  exact absurd (one_le_apply_of_ne_zero (hN.isPointProcess.isCountingMeasure ω)
    measurableSet_Ioi h0) (not_le.mpr hn)

/-- **Mean number of points after time `t` under a light-tail condition.** With
`ρ_β = ∫₀^∞ e^{βu} h(u) du < 1` for some `β ≥ 0`,
`E N((t, ∞)) ≤ e^{-βt} (∫₀^∞ e^{βs} ν(s) ds) / (1 - ρ_β)` for every `t ≥ 0`. -/
theorem IsHawkesProcess.lintegral_apply_Ioi_le_exp
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞) {β : ℝ}
    -- USER-INPUT: the exponent is non-negative; Br (12.8)
    (hβ : 0 ≤ β)
    -- USER-INPUT: light tail of the fertility rate, `∫ e^{βu} h(u) du < 1`; Br (12.8)
    (hρ : ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (β * u)) * h u < 1) {t : ℝ}
    -- USER-INPUT: `t ≥ 0`
    (ht : 0 ≤ t) :
    ∫⁻ ω, N ω (Ioi t) ∂P ≤ ENNReal.ofReal (Real.exp (-(β * t))) *
      ((∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (β * s)) * ν s) /
        (1 - ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (β * u)) * h u)) := by
  have hm : Measurable (meanHawkesIntensity ν h N P) := hN.measurable_meanHawkesIntensity
  have hlin : Measurable fun u : ℝ => β * u := measurable_const.mul measurable_id
  have he : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (β * u)) :=
    hlin.exp.ennreal_ofReal
  have hhβ : Measurable fun u => ENNReal.ofReal (Real.exp (β * u)) * h u := he.mul hh
  have hmβ : Measurable fun s =>
      ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s := he.mul hm
  -- the tilted mean intensity solves the tilted renewal equation
  have heq : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s =
        ENNReal.ofReal (Real.exp (β * s)) * ν s +
          halfConv (fun u => ENNReal.ofReal (Real.exp (β * u)) * h u)
            (fun s => ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s) s := by
    intro s _
    rw [halfConv_exp_mul, ← mul_add, ← hN.meanHawkesIntensity_eq hh hfin s]
  -- and it is locally integrable
  have hloc : ∀ T : ℝ, ∫⁻ s in Ioc 0 T,
      ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s ≠ ∞ := by
    intro T
    have hle : ∫⁻ s in Ioc 0 T,
        ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s ≤
        ENNReal.ofReal (Real.exp (β * T)) *
          ∫⁻ s in Ioc 0 T, meanHawkesIntensity ν h N P s := by
      rw [← lintegral_const_mul _ hm]
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hβ))) le_rfl
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hle
    rw [← hN.lintegral_apply_Ioc_zero T]
    exact lintegral_apply_Ioc_ne_top_real hfin T
  have htot : ∫⁻ s in Ioi 0,
      ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s =
      (∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (β * s)) * ν s) /
        (1 - ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (β * u)) * h u) :=
    setLIntegral_Ioi_eq_div_of_eq_add_halfConv hhβ hmβ heq hloc hρ
  -- `1 ≤ e^{β (s - t)}` on `(t, ∞)`
  have hpt : ∀ s ∈ Ioi t, meanHawkesIntensity ν h N P s ≤
      ENNReal.ofReal (Real.exp (-(β * t))) *
        (ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s) := by
    intro s hs
    have hexp : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (-(β * t))) * ENNReal.ofReal (Real.exp (β * s)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have hts : β * t ≤ β * s := mul_le_mul_of_nonneg_left (le_of_lt hs) hβ
      linarith
    calc meanHawkesIntensity ν h N P s = 1 * meanHawkesIntensity ν h N P s := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp (-(β * t))) * ENNReal.ofReal (Real.exp (β * s)) *
          meanHawkesIntensity ν h N P s := mul_le_mul' hexp le_rfl
      _ = ENNReal.ofReal (Real.exp (-(β * t))) *
          (ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s) := mul_assoc _ _ _
  calc ∫⁻ ω, N ω (Ioi t) ∂P
      = ∫⁻ s in Ioi t, meanHawkesIntensity ν h N P s :=
        hN.lintegral_apply_Ioi_eq_setLIntegral hfin ht
    _ ≤ ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(β * t))) *
          (ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-(β * t))) *
          (ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s) :=
        lintegral_mono_set (Ioi_subset_Ioi ht)
    _ = ENNReal.ofReal (Real.exp (-(β * t))) * ∫⁻ s in Ioi 0,
          ENNReal.ofReal (Real.exp (β * s)) * meanHawkesIntensity ν h N P s :=
        lintegral_const_mul _ hmβ
    _ = ENNReal.ofReal (Real.exp (-(β * t))) *
          ((∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (β * s)) * ν s) /
            (1 - ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (β * u)) * h u)) := by rw [htot]

/-- **Exponential rate of extinction** (Brémaud Theorem 12.2.1, in non-asymptotic form). With
`ρ_β = ∫₀^∞ e^{βu} h(u) du < 1` for some `β ≥ 0`, the probability that a first-order Hawkes
process still has a point after time `t` is at most
`e^{-βt} (∫₀^∞ e^{βs} ν(s) ds) / (1 - ρ_β)`, for every `t ≥ 0`. -/
theorem IsHawkesProcess.measure_apply_Ioi_ne_zero_le
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with rates `ν` and `h`; Br (12.3)
    (hN : IsHawkesProcess N ν h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞) {β : ℝ}
    -- USER-INPUT: the exponent is non-negative; Br (12.8)
    (hβ : 0 ≤ β)
    -- USER-INPUT: light tail of the fertility rate, `∫ e^{βu} h(u) du < 1`; Br (12.8)
    (hρ : ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (β * u)) * h u < 1) {t : ℝ}
    -- USER-INPUT: `t ≥ 0`
    (ht : 0 ≤ t) :
    P {ω | N ω (Ioi t) ≠ 0} ≤ ENNReal.ofReal (Real.exp (-(β * t))) *
      ((∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (β * s)) * ν s) /
        (1 - ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (β * u)) * h u)) := by
  refine le_trans ?_ (hN.lintegral_apply_Ioi_le_exp hh hfin hβ hρ ht)
  have hmeas : Measurable fun ω => N ω (Ioi t) :=
    hN.isPointProcess.measurable_apply measurableSet_Ioi
  have hsub : {ω | N ω (Ioi t) ≠ 0} ⊆ {ω | 1 ≤ N ω (Ioi t)} := fun ω hω =>
    one_le_apply_of_ne_zero (hN.isPointProcess.isCountingMeasure ω) measurableSet_Ioi hω
  calc P {ω | N ω (Ioi t) ≠ 0} ≤ P {ω | 1 ≤ N ω (Ioi t)} := measure_mono hsub
    _ = 1 * P {ω | 1 ≤ N ω (Ioi t)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, N ω (Ioi t) ∂P := mul_meas_ge_le_lintegral hmeas 1

/-! ### Constant baseline rate -/

/-- For a constant baseline rate `c` the mean intensity of a first-order Hawkes process with
`ρ < 1` is at most `c / (1 - ρ)`. -/
theorem IsHawkesProcess.meanHawkesIntensity_const_le {c : ℝ≥0∞}
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with constant baseline rate `c`; Br Ex 12.1.3
    (hN : IsHawkesProcess N (fun _ => c) h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) (t : ℝ) :
    meanHawkesIntensity (fun _ => c) h N P t ≤ c / (1 - ∫⁻ u in Ioi 0, h u) := by
  rw [hN.meanHawkesIntensity_eq_renewalSol measurable_const hh hfin hρ t]
  exact renewalSol_const_le hh c t

/-- **Convergence to the stationary intensity** (Brémaud Definition 12.1.2:
`λ = λ₀ / (1 - ν_α(E))`; Example 12.1.3). For a constant baseline rate `c` and `ρ < 1`, the
mean intensity of a first-order Hawkes process started from the empty configuration converges
to `c / (1 - ρ)`, the intensity of the stationary Hawkes process. -/
theorem IsHawkesProcess.tendsto_meanHawkesIntensity {c : ℝ≥0∞}
    -- USER-INPUT: `P` is a probability measure; Br §12.2
    [IsProbabilityMeasure P]
    -- USER-INPUT: `N` is a Hawkes process with constant baseline rate `c`; Br Ex 12.1.3
    (hN : IsHawkesProcess N (fun _ => c) h 𝓕 P)
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `N` is of first order (`λ` is locally integrable); Br §12.2
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, N ω (Ioc 0 (t : ℝ)) ∂P ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    Tendsto (meanHawkesIntensity (fun _ => c) h N P) atTop
      (𝓝 (c / (1 - ∫⁻ u in Ioi 0, h u))) := by
  have heq : meanHawkesIntensity (fun _ => c) h N P = renewalSol (fun _ => c) h :=
    funext fun t => hN.meanHawkesIntensity_eq_renewalSol measurable_const hh hfin hρ t
  rw [heq]
  exact tendsto_renewalSol_const hh c

end StatLean.TimeSeries.PointProcess
