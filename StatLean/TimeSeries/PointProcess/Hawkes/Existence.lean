import StatLean.TimeSeries.PointProcess.ForMathlib.RenewalEquation
import StatLean.TimeSeries.PointProcess.Hawkes.Causality
import StatLean.TimeSeries.PointProcess.Hawkes.Measurability
import StatLean.TimeSeries.PointProcess.Poisson.Homogeneous
import StatLean.TimeSeries.PointProcess.Simple

/-!
# Hawkes processes: existence by Poisson embedding

Let `Φ` be a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity (`drivingIntensity`). The
process `hawkesOfPoisson φ ν h Φ`, obtained by solving the embedding equation pathwise with `Φ` as
the driving configuration, is a (non-linear) Hawkes process:

* `isNonlinearHawkesProcess_hawkesOfPoisson`: for a monotone, sequentially continuous `φ` it
  is a point process on `(0, ∞)` with stochastic intensity
  `φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))` with respect to its internal history;
* `isHawkesProcess_hawkesOfPoisson`: in particular, for `φ` the identity, it is a Hawkes
  process with baseline rate `ν` and fertility rate `h`;
* `intensity_hawkesOfPoisson`: in the linear case its intensity measure has the density
  `renewalSol ν h = ∑_{k ≥ 0} h^{⋆k} ⋆ ν`, the minimal solution of the renewal equation (12.12);
  hence `E N((0, ∞)) = (∫ ν) / (1 - ∫ h)` (`lintegral_hawkesOfPoisson_apply_Ioi`), an identity
  in `[0, ∞]` with no assumption on `ν` and `h`;
* `isLocallyFinite_hawkesOfPoisson`: when `ν` is locally integrable and `∫ h < 1` the process
  has almost surely finitely many points in every bounded set (no explosion);
* `exists_isHawkesProcess`, `exists_isNonlinearHawkesProcess`: existence theorems.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §12.6, equations
(12.63)–(12.64), Theorem 12.6.9 and Example 12.6.10; §12.2, equations (12.3), (12.5), (12.12)
and the displays after Theorem 12.2.1; §12.1, Definitions 12.1.1 and 12.1.2; §5.7,
Theorem 5.7.3. (`Br §12.6`, `Br §12.2`, `Br §12.1`, `Br §5.7`.)

**Proof formalization notes.**
* *Stochastic intensity from the Mecke equation.* The book derives the stochastic intensity of
  `N(dt) = Φ(dt × [0, λ(t)])` from the predictability of `λ` and the smoothing formula for the
  driving Poisson process (Theorem 5.7.3). Here the identity
  `E[1_A N((s, t])] = E[1_A ∫_s^t λ(u) du]`, `A ∈ 𝓕ᴺ_s`, is an instance of the smoothing formula
  for embedded processes (`IsPoissonProcess.lintegral_lintegral_embed`), which is proved from
  the Mecke equation: the integrand `1_A 1_{(s, t]}(x)` and the intensity at `x` are unchanged
  when a point at time `x` is added to the driving configuration
  (`StatLean/TimeSeries/PointProcess/Hawkes/Causality.lean`).
* *No stability assumption for existence.* The construction always yields a point process (in
  the sense of the library: a random counting measure, possibly with accumulation points) with
  the required stochastic intensity. The condition `∫ h < 1` of (12.5) is only used for
  non-explosion. Theorem 12.6.9 of the book is about *stationary* solutions on the whole line
  under the Lipschitz-type condition (12.65), which for the univariate dynamics of
  Example 12.6.10 reads "`φ` is `α`-Lipschitz and `α ∫ |h| < 1`"; here the dynamics are transient
  (Example 12.6.10) and `φ` is monotone, and uniqueness of the solution is not addressed.
* *Mean intensity.* The Picard iterate `Nₙ` has intensity measure with density
  `renewalIter ν h n = ∑_{k < n} h^{⋆k} ⋆ ν` (the paragraph after Definition 12.1.2:
  `ν_k = ν_{k-1} ∗ ν_α`); the
  limit follows by monotone convergence.
* *Cutoff.* The driving configuration is passed through `boundedCutoff` to obtain a
  measurable construction; a Poisson process with intensity `drivingIntensity` is almost surely
  unchanged by it.

**Bibliographic comments.** A. G. Hawkes and D. Oakes, *A cluster process representation of a
self-exciting process*, J. Appl. Probab. 11 (1974), for the linear case; P. Brémaud and
L. Massoulié, *Stability of nonlinear Hawkes processes*, Ann. Probab. 24 (1996), for the
Poisson-embedding construction of non-linear Hawkes processes.
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

/-- The **intensity measure of the driving Poisson process**: Lebesgue measure on
`ℝ × [0, ∞)` (Brémaud Theorem 5.7.3 and (12.64): a homogeneous Poisson process on `ℝ × ℝ₊` with
intensity `1`). -/
noncomputable def drivingIntensity : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ici (0 : ℝ)))

/-- The **Hawkes process driven by a point process `Φ` on `ℝ × ℝ`**: for each `ω`, the smallest
solution of the embedding equation (12.64) driven by the realisation `Φ ω`, cut off to zero when
`Φ ω` is not finite on bounded sets. For a Poisson process `Φ` with intensity
`drivingIntensity` this is a non-linear Hawkes process with data `(φ, ν, h)`
(`isNonlinearHawkesProcess_hawkesOfPoisson`). -/
noncomputable def hawkesOfPoisson {Ω : Type*} (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Ω → Measure (ℝ × ℝ)) (ω : Ω) : Measure ℝ :=
  hawkesSolution φ ν h (boundedCutoff (Φ ω))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Φ : Ω → Measure (ℝ × ℝ)}
  {φ : ℝ≥0∞ → ℝ≥0∞} {ν h : ℝ → ℝ≥0∞}

/-! ### The driving process -/

instance sigmaFinite_drivingIntensity : SigmaFinite drivingIntensity := by
  unfold drivingIntensity
  infer_instance

lemma isBoundedlyFinite_drivingIntensity : IsBoundedlyFinite drivingIntensity := by
  intro B _ hBb
  unfold drivingIntensity
  exact hBb.measure_lt_top

/-- A Poisson process with intensity `drivingIntensity` is almost surely finite on bounded
sets, hence unchanged by the cutoff. -/
lemma ae_boundedCutoff_eq (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    ∀ᵐ ω ∂P, boundedCutoff (Φ ω) = Φ ω := by
  filter_upwards [isLocallyFinite_iff_ae_isBoundedlyFinite.1
    (hΦ.isLocallyFinite isBoundedlyFinite_drivingIntensity)] with ω hω
  exact boundedCutoff_of_isBoundedlyFinite hω

/-! ### The process is a point process solving the embedding equation -/

lemma measurable_hawkesOfPoisson (hφ : Monotone φ) (hν : Measurable ν) (hh : Measurable h)
    (hΦ : Measurable Φ) : Measurable (hawkesOfPoisson φ ν h Φ) := by
  exact (measurable_hawkesSolution_boundedCutoff hφ hν hh).comp hΦ

/-- The Hawkes process driven by a point process is a point process. -/
theorem isPointProcess_hawkesOfPoisson
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the driving process is a point process; Br (12.64)
    (hΦ : IsPointProcess Φ) :
    IsPointProcess (hawkesOfPoisson φ ν h Φ) := by
  exact ⟨measurable_hawkesOfPoisson hφ hν hh hΦ.measurable, fun ω =>
    isCountingMeasure_hawkesSolution φ ν h
      (isCountingMeasure_boundedCutoff (hΦ.isCountingMeasure ω))⟩

@[simp] lemma hawkesOfPoisson_apply_Iic_zero (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Ω → Measure (ℝ × ℝ)) (ω : Ω) : hawkesOfPoisson φ ν h Φ ω (Iic 0) = 0 := by
  exact hawkesSolution_apply_Iic_zero φ ν h (boundedCutoff (Φ ω))

/-- **The embedding equation** (Brémaud (12.64)): almost surely, the points of the process are the
points of the driving Poisson process in `(0, ∞) × ℝ` under the graph of its intensity. -/
theorem ae_hawkesOfPoisson_eq_hawkesStep
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    ∀ᵐ ω ∂P, hawkesOfPoisson φ ν h Φ ω =
      hawkesStep φ ν h (Φ ω) (hawkesOfPoisson φ ν h Φ ω) := by
  filter_upwards [ae_boundedCutoff_eq hΦ] with ω hω
  have h1 : hawkesOfPoisson φ ν h Φ ω =
      hawkesStep φ ν h (boundedCutoff (Φ ω)) (hawkesOfPoisson φ ν h Φ ω) :=
    hawkesSolution_eq_hawkesStep hφ hφc hh
  rw [hω] at h1
  exact h1

/-! ### The stochastic intensity -/

/-- A functional of the driving configuration that is unchanged when the point `p` is added
remains so after the cutoff. -/
private lemma comp_boundedCutoff_add_dirac {α : Type*} (F : Measure (ℝ × ℝ) → α) (p : ℝ × ℝ)
    (hF : ∀ Ψ, F (Ψ + Measure.dirac p) = F Ψ) (Ψ : Measure (ℝ × ℝ)) :
    F (boundedCutoff (Ψ + Measure.dirac p)) = F (boundedCutoff Ψ) := by
  classical
  rw [boundedCutoff_add_dirac]
  split_ifs with hΨ
  · exact hF _
  · rw [boundedCutoff_of_not_isBoundedlyFinite hΨ]

/-- Adding a point `(x, z)` to the driving configuration does not change the intensity computed
from a Picard iterate at time `x`. -/
private lemma nonlinearHawkesIntensity_hawkesIterate_add_dirac (φ : ℝ≥0∞ → ℝ≥0∞)
    (ν h : ℝ → ℝ≥0∞) (Ψ : Measure (ℝ × ℝ)) (n : ℕ) (x z : ℝ) :
    nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h (Ψ + Measure.dirac (x, z)) n) x =
      nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Ψ n) x :=
  nonlinearHawkesIntensity_congr_restrict_Iio φ ν h
    (hawkesIterate_restrict_Iio_congr φ ν h (restrict_Iio_prod_add_dirac Ψ x z) n)

/-- The smoothing formula for the points on `(0, ∞)` of the driving Poisson process under the
graph of a non-anticipating intensity, with the driving configuration passed through the
cutoff. -/
private lemma lintegral_lintegral_embed_cutoff (hΦ : IsPoissonProcess Φ drivingIntensity P)
    {lam C : ℝ × Measure (ℝ × ℝ) → ℝ≥0∞} (hlam : Measurable lam) (hC : Measurable C)
    (hlam' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)),
      lam (x, Ψ + Measure.dirac (x, z)) = lam (x, Ψ))
    (hC' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)), C (x, Ψ + Measure.dirac (x, z)) = C (x, Ψ)) :
    ∫⁻ ω, ∫⁻ x in Ioi (0 : ℝ), C (x, Φ ω)
        ∂(embed (boundedCutoff (Φ ω)) (fun x => lam (x, Φ ω))) ∂P =
      ∫⁻ ω, (∫⁻ x in Ioi (0 : ℝ), C (x, Φ ω) * lam (x, Φ ω)) ∂P := by
  have hΦ' : IsPoissonProcess Φ
      ((volume : Measure ℝ).prod (volume.restrict (Ici (0 : ℝ)))) P := hΦ
  let C₀ : ℝ × Measure (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * C p
  have hC₀ : Measurable C₀ :=
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).mul hC
  have key := hΦ'.lintegral_lintegral_embed hlam hC₀ hlam'
    (fun x z Ψ => by simp only [C₀, hC' x z Ψ])
  have hL : ∀ᵐ ω ∂P, ∫⁻ x in Ioi (0 : ℝ), C (x, Φ ω)
      ∂(embed (boundedCutoff (Φ ω)) (fun x => lam (x, Φ ω))) =
      ∫⁻ x, C₀ (x, Φ ω) ∂(embed (Φ ω) (fun x => lam (x, Φ ω))) := by
    filter_upwards [ae_boundedCutoff_eq hΦ] with ω hω
    rw [hω, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [C₀, Set.indicator_of_mem hx, one_mul]
    · simp only [C₀, Set.indicator_of_notMem hx, zero_mul]
  have hR : ∀ ω, ∫⁻ x, C₀ (x, Φ ω) * lam (x, Φ ω) =
      ∫⁻ x in Ioi (0 : ℝ), C (x, Φ ω) * lam (x, Φ ω) := by
    intro ω
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [C₀, Set.indicator_of_mem hx, one_mul]
    · simp only [C₀, Set.indicator_of_notMem hx, zero_mul]
  rw [lintegral_congr_ae hL, key]
  exact lintegral_congr hR

/-- **Smoothing formula for the Hawkes process driven by a Poisson process** (Brémaud
Theorems 5.1.11 and 5.7.3). For a measurable integrand `C(x, Φ)` that is non-anticipating —
unchanged when a point at time `x` is added to the driving configuration —
`E ∫ C(x, Φ) N(dx) = E ∫_0^∞ C(x, Φ) λ(x) dx`, where `λ` is the intensity computed from the
past of `N`. -/
theorem lintegral_lintegral_hawkesOfPoisson
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) {C : ℝ × Measure (ℝ × ℝ) → ℝ≥0∞}
    -- USER-INPUT: the integrand is measurable; Br Thm 5.1.11
    (hC : Measurable C)
    -- USER-INPUT: the integrand is non-anticipating (the book: predictable); Br Thm 5.1.11
    (hC' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)), C (x, Ψ + Measure.dirac (x, z)) = C (x, Ψ)) :
    ∫⁻ ω, ∫⁻ x, C (x, Φ ω) ∂(hawkesOfPoisson φ ν h Φ ω) ∂P =
      ∫⁻ ω, (∫⁻ x in Ioi (0 : ℝ),
        C (x, Φ ω) * nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) x) ∂P := by
  have h0 := (measurable_hawkesLimitIntensity_boundedCutoff hφ hν hh).comp measurable_swap
  have hlam : Measurable fun p : ℝ × Measure (ℝ × ℝ) =>
      hawkesLimitIntensity φ ν h (boundedCutoff p.2) p.1 := h0
  have hlam' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)),
      hawkesLimitIntensity φ ν h (boundedCutoff (Ψ + Measure.dirac (x, z))) x =
        hawkesLimitIntensity φ ν h (boundedCutoff Ψ) x := fun x z Ψ =>
    comp_boundedCutoff_add_dirac (fun Ψ => hawkesLimitIntensity φ ν h Ψ x) (x, z)
      (fun Ψ => hawkesLimitIntensity_add_dirac φ ν h Ψ x z) Ψ
  have key := lintegral_lintegral_embed_cutoff hΦ hlam hC hlam' hC'
  refine Eq.trans ?_ (key.trans (lintegral_congr fun ω => lintegral_congr fun x => ?_))
  · rfl
  · change C (x, Φ ω) * hawkesLimitIntensity φ ν h (boundedCutoff (Φ ω)) x = _
    rw [hawkesLimitIntensity_eq hφ hφc hh]
    rfl

/-- Restriction to a measurable set is a measurable map on the space of measures. -/
private lemma measurable_restrict_measure {X : Type*} [MeasurableSpace X] {B : Set X}
    (hB : MeasurableSet B) : Measurable fun μ : Measure X => μ.restrict B := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hB)

/-- The defining identity of the stochastic intensity: for an event `A` of the internal history
at time `s`, `E[1_A N((s, t])] = E[1_A ∫_s^t λ(u) du]`. The indicator of `A` is a function of
the restriction of `N` to `(-∞, s]`, which does not change when a point at a time `x > s` is
added to the driving configuration. -/
private lemma setLIntegral_hawkesOfPoisson_apply_Ioc (hφ : Monotone φ)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    (hν : Measurable ν) (hh : Measurable h) (hΦ : IsPoissonProcess Φ drivingIntensity P)
    (hN : Measurable (hawkesOfPoisson φ ν h Φ)) {s t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[internalHistory (hawkesOfPoisson φ ν h Φ) hN s] A) :
    ∫⁻ ω in A, hawkesOfPoisson φ ν h Φ ω (Ioc (s : ℝ) t) ∂P =
      ∫⁻ ω in A, (∫⁻ u in Ioc (s : ℝ) t,
        nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) u) ∂P := by
  have hAm : MeasurableSet A := (internalHistory _ hN).le s A hA
  rw [internalHistory_eq_comap hN s] at hA
  obtain ⟨S, hS, hSA⟩ := MeasurableSpace.measurableSet_comap.1 hA
  let R : Measure (ℝ × ℝ) → Measure ℝ := fun Ψ =>
    (hawkesSolution φ ν h (boundedCutoff Ψ)).restrict (Iic (s : ℝ))
  have hR : Measurable R := (measurable_restrict_measure measurableSet_Iic).comp
    (measurable_hawkesSolution_boundedCutoff hφ hν hh)
  have hRA : ∀ ω, R (Φ ω) ∈ S ↔ ω ∈ A := fun ω => by
    rw [← hSA]
    rfl
  let C : ℝ × Measure (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    (Ioc (s : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
      S.indicator (fun _ => (1 : ℝ≥0∞)) (R p.2)
  have hC : Measurable C :=
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
      ((measurable_const.indicator hS).comp (hR.comp measurable_snd))
  have hC' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)),
      C (x, Ψ + Measure.dirac (x, z)) = C (x, Ψ) := by
    intro x z Ψ
    by_cases hx : x ∈ Ioc (s : ℝ) t
    · have hRx : R (Ψ + Measure.dirac (x, z)) = R Ψ :=
        comp_boundedCutoff_add_dirac
          (fun Ψ => (hawkesSolution φ ν h Ψ).restrict (Iic (s : ℝ))) (x, z)
          (fun Ψ => hawkesSolution_add_dirac_restrict_Iic φ ν h Ψ hx.1 z) Ψ
      simp only [C, hRx]
    · simp only [C, Set.indicator_of_notMem hx, zero_mul]
  have key := lintegral_lintegral_hawkesOfPoisson hφ hφc hν hh hΦ hC hC'
  have hsub : Ioc (s : ℝ) t ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt s.coe_nonneg hx.1
  have hL : ∀ ω, ∫⁻ x, C (x, Φ ω) ∂(hawkesOfPoisson φ ν h Φ ω) =
      A.indicator (fun ω => hawkesOfPoisson φ ν h Φ ω (Ioc (s : ℝ) t)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · have hS' : R (Φ ω) ∈ S := (hRA ω).2 hω
      simp only [C, Set.indicator_of_mem hS', mul_one, Set.indicator_of_mem hω]
      rw [lintegral_indicator_const measurableSet_Ioc, one_mul]
    · have hS' : R (Φ ω) ∉ S := fun h' => hω ((hRA ω).1 h')
      simp only [C, Set.indicator_of_notMem hS', mul_zero, Set.indicator_of_notMem hω,
        lintegral_zero]
  have hRt : ∀ ω, ∫⁻ x in Ioi (0 : ℝ), C (x, Φ ω) *
        nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) x =
      A.indicator (fun ω => ∫⁻ u in Ioc (s : ℝ) t,
        nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) u) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · have hS' : R (Φ ω) ∈ S := (hRA ω).2 hω
      have hfun : ∀ x, C (x, Φ ω) *
            nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) x =
          (Ioc (s : ℝ) t).indicator
            (fun u => nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) u) x := by
        intro x
        by_cases hx : x ∈ Ioc (s : ℝ) t
        · simp only [C, Set.indicator_of_mem hx, Set.indicator_of_mem hS', one_mul]
        · simp only [C, Set.indicator_of_notMem hx, zero_mul]
      rw [lintegral_congr hfun, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 hsub,
        Set.indicator_of_mem hω]
    · have hS' : R (Φ ω) ∉ S := fun h' => hω ((hRA ω).1 h')
      simp only [C, Set.indicator_of_notMem hS', mul_zero, zero_mul, Set.indicator_of_notMem hω,
        lintegral_zero]
  calc ∫⁻ ω in A, hawkesOfPoisson φ ν h Φ ω (Ioc (s : ℝ) t) ∂P
      = ∫⁻ ω, ∫⁻ x, C (x, Φ ω) ∂(hawkesOfPoisson φ ν h Φ ω) ∂P := by
        rw [← lintegral_indicator hAm]
        exact (lintegral_congr hL).symm
    _ = ∫⁻ ω, (∫⁻ x in Ioi (0 : ℝ), C (x, Φ ω) *
          nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) x) ∂P := key
    _ = ∫⁻ ω in A, (∫⁻ u in Ioc (s : ℝ) t,
          nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) u) ∂P := by
        rw [← lintegral_indicator hAm]
        exact lintegral_congr hRt

/-- The intensity of the process driven by a measurable family of configurations is a
measurable process. -/
private lemma measurable_uncurry_intensity_hawkesOfPoisson (hφ : Monotone φ)
    (hν : Measurable ν) (hh : Measurable h) (hΦ : Measurable Φ) :
    Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) =>
      nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) t) := by
  have h1 : Measurable fun q : ℝ × Ω => ((Φ q.2, q.1) : Measure (ℝ × ℝ) × ℝ) :=
    (hΦ.comp measurable_snd).prodMk measurable_fst
  have h2 := (measurable_nonlinearHawkesIntensity_hawkesSolution_boundedCutoff hφ hν hh).comp h1
  exact h2

/-- The process driven by a Poisson process has the stochastic intensity computed from its own
past, with respect to its internal history. -/
private lemma hasStochasticIntensity_hawkesOfPoisson (hφ : Monotone φ)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    (hν : Measurable ν) (hh : Measurable h) (hΦ : IsPoissonProcess Φ drivingIntensity P)
    (hN : Measurable (hawkesOfPoisson φ ν h Φ)) :
    HasStochasticIntensity (hawkesOfPoisson φ ν h Φ)
      (fun t ω => nonlinearHawkesIntensity φ ν h (hawkesOfPoisson φ ν h Φ ω) t)
      (internalHistory (hawkesOfPoisson φ ν h Φ) hN) P := by
  constructor
  · intro t B hB hBt
    exact measurable_internalHistory_apply hN t hB hBt
  · exact measurable_uncurry_intensity_hawkesOfPoisson hφ hν hh hΦ.measurable
  · intro t
    exact measurable_nonlinearHawkesIntensity_internalHistory hφ.measurable ν hh hN t
  · intro s t _ A hA
    exact setLIntegral_hawkesOfPoisson_apply_Ioc hφ hφc hν hh hΦ hN hA

/-- **Existence of non-linear Hawkes processes by Poisson embedding** (Brémaud (12.63)–(12.64)
and Theorem 5.7.3; the transient dynamics of Example 12.6.10). The process driven by a Poisson
process on `ℝ × ℝ₊` with Lebesgue intensity has the stochastic intensity
`φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))` with respect to its internal history. -/
theorem isNonlinearHawkesProcess_hawkesOfPoisson
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    IsNonlinearHawkesProcess (hawkesOfPoisson φ ν h Φ) φ ν h
      (internalHistory (hawkesOfPoisson φ ν h Φ)
        (measurable_hawkesOfPoisson hφ hν hh hΦ.measurable)) P := by
  exact ⟨isPointProcess_hawkesOfPoisson hφ hν hh hΦ.isPointProcess,
    ae_of_all _ fun ω => hawkesOfPoisson_apply_Iic_zero φ ν h Φ ω,
    hasStochasticIntensity_hawkesOfPoisson hφ hφc hν hh hΦ _⟩

/-- **Existence of Hawkes processes by Poisson embedding** (Brémaud (12.3) and (12.64)). The
process driven by a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity, with `φ` the identity,
is a Hawkes process with baseline rate `ν` and fertility rate `h` with respect to its internal
history. -/
theorem isHawkesProcess_hawkesOfPoisson
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    IsHawkesProcess (hawkesOfPoisson id ν h Φ) ν h
      (internalHistory (hawkesOfPoisson id ν h Φ)
        (measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable)) P := by
  exact isNonlinearHawkesProcess_id_iff.1
    (isNonlinearHawkesProcess_hawkesOfPoisson monotone_id (fun _ _ => rfl) hν hh hΦ)

/-! ### Mean intensity of the linear Hawkes process -/

/-- If the intensity measure of a random measure `N` has the density `m` on `(0, ∞)`, the mean
of its Hawkes intensity at time `t` is `ν(t) + (h ⋆ m)(t)`. -/
private lemma lintegral_hawkesIntensity_of_intensity [IsProbabilityMeasure P]
    {N : Ω → Measure ℝ} (hN : Measurable N) (hh : Measurable h) {m : ℝ → ℝ≥0∞}
    (hm : Measurable m)
    (hint : intensity N P = (volume.restrict (Ioi (0 : ℝ))).withDensity m) (t : ℝ) :
    ∫⁻ ω, hawkesIntensity ν h (N ω) t ∂P = ν t + halfConv h m t := by
  have hg : Measurable fun s : ℝ => h (t - s) := hh.comp (measurable_const.sub measurable_id)
  have h1 : ∫⁻ ω, (∫⁻ s in Iio t, h (t - s) ∂(N ω)) ∂P = halfConv h m t := by
    have h2 : ∀ ω, ∫⁻ s in Iio t, h (t - s) ∂(N ω) =
        ∫⁻ s, (Iio t).indicator (fun s => h (t - s)) s ∂(N ω) :=
      fun ω => (lintegral_indicator measurableSet_Iio _).symm
    rw [lintegral_congr h2,
      lintegral_lintegral_eq_lintegral_intensity hN.aemeasurable (hg.indicator measurableSet_Iio),
      lintegral_indicator measurableSet_Iio, hint,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hm hg measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
    unfold halfConv
    refine lintegral_congr fun s => ?_
    rw [Pi.mul_apply, mul_comm]
  unfold hawkesIntensity
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, h1]

/-- The mean number of points in `B ∩ (0, ∞)` of the process embedded under a non-anticipating
intensity is the integral over `B ∩ (0, ∞)` of the mean intensity. -/
private lemma lintegral_embed_cutoff_apply (hΦ : IsPoissonProcess Φ drivingIntensity P)
    {lam : ℝ × Measure (ℝ × ℝ) → ℝ≥0∞} (hlam : Measurable lam)
    (hlam' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)),
      lam (x, Ψ + Measure.dirac (x, z)) = lam (x, Ψ))
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, (embed (boundedCutoff (Φ ω)) (fun x => lam (x, Φ ω))).restrict (Ioi 0) B ∂P =
      ∫⁻ x in B, (∫⁻ ω, lam (x, Φ ω) ∂P) ∂(volume.restrict (Ioi (0 : ℝ))) := by
  have := hΦ.isProbabilityMeasure
  have hC : Measurable fun p : ℝ × Measure (ℝ × ℝ) => B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 :=
    (measurable_const.indicator hB).comp measurable_fst
  have key := lintegral_lintegral_embed_cutoff hΦ hlam hC hlam' (fun _ _ _ => rfl)
  have hL : ∀ ω, ∫⁻ x in Ioi (0 : ℝ), B.indicator (fun _ => (1 : ℝ≥0∞)) x
      ∂(embed (boundedCutoff (Φ ω)) (fun x => lam (x, Φ ω))) =
      (embed (boundedCutoff (Φ ω)) (fun x => lam (x, Φ ω))).restrict (Ioi 0) B := by
    intro ω
    rw [lintegral_indicator_const hB, one_mul]
  have hm : Measurable (Function.uncurry fun (ω : Ω) (x : ℝ) =>
      B.indicator (fun _ => (1 : ℝ≥0∞)) x * lam (x, Φ ω)) :=
    ((measurable_const.indicator hB).comp measurable_snd).mul
      (hlam.comp (measurable_snd.prodMk (hΦ.measurable.comp measurable_fst)))
  rw [← lintegral_congr hL]
  refine key.trans ?_
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx, one_mul]
  · simp only [Set.indicator_of_notMem hx, zero_mul, lintegral_zero]

/-- **Mean intensity of the first generations** (Brémaud §12.1, the paragraph after
Definition 12.1.2: `ν_k = ν_{k-1} ∗ ν_α`). The `n`-th Picard iterate — the generations
`0, …, n - 1` of the linear Hawkes process — has an intensity measure with density
`∑_{k < n} h^{⋆k} ⋆ ν`, the `n`-th Picard iterate of the renewal equation. -/
theorem intensity_hawkesIterate
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) (n : ℕ) :
    intensity (fun ω => hawkesIterate id ν h (boundedCutoff (Φ ω)) n) P =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (renewalIter ν h n) := by
  have := hΦ.isProbabilityMeasure
  have hNm : ∀ n, Measurable fun ω => hawkesIterate id ν h (boundedCutoff (Φ ω)) n := fun n =>
    (measurable_hawkesIterate_boundedCutoff monotone_id hν hh n).comp hΦ.measurable
  induction n with
  | zero =>
    have h0 : (fun ω => hawkesIterate id ν h (boundedCutoff (Φ ω)) 0) = fun _ => 0 := rfl
    rw [h0, intensity, Measure.bind_zero_right', renewalIter_zero]
    exact (withDensity_zero).symm
  | succ n ih =>
    have h0 :=
      (measurable_nonlinearHawkesIntensity_hawkesIterate_boundedCutoff monotone_id hν hh n).comp
        measurable_swap
    have hlam : Measurable fun p : ℝ × Measure (ℝ × ℝ) =>
        nonlinearHawkesIntensity id ν h (hawkesIterate id ν h (boundedCutoff p.2) n) p.1 := h0
    have hlam' : ∀ (x z : ℝ) (Ψ : Measure (ℝ × ℝ)),
        nonlinearHawkesIntensity id ν h
          (hawkesIterate id ν h (boundedCutoff (Ψ + Measure.dirac (x, z))) n) x =
        nonlinearHawkesIntensity id ν h (hawkesIterate id ν h (boundedCutoff Ψ) n) x :=
      fun x z Ψ => comp_boundedCutoff_add_dirac
        (fun Ψ => nonlinearHawkesIntensity id ν h (hawkesIterate id ν h Ψ n) x) (x, z)
        (fun Ψ => nonlinearHawkesIntensity_hawkesIterate_add_dirac id ν h Ψ n x z) Ψ
    have hmean : ∀ x, ∫⁻ ω, nonlinearHawkesIntensity id ν h
        (hawkesIterate id ν h (boundedCutoff (Φ ω)) n) x ∂P = renewalIter ν h (n + 1) x :=
      fun x => lintegral_hawkesIntensity_of_intensity (hNm n) hh
        (measurable_renewalIter hν hh n) ih x
    ext B hB
    rw [intensity_apply (hNm (n + 1)).aemeasurable hB, withDensity_apply _ hB]
    have key := lintegral_embed_cutoff_apply hΦ hlam hlam' hB
    refine Eq.trans ?_ (key.trans (lintegral_congr fun x => hmean x))
    rfl

/-- The intensity measure of the linear Hawkes process, by monotone convergence from the
Picard iterates (`intensity_hawkesOfPoisson` below). -/
private lemma intensity_hawkesOfPoisson_aux (hν : Measurable ν) (hh : Measurable h)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    intensity (hawkesOfPoisson id ν h Φ) P =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (renewalSol ν h) := by
  have hN : Measurable (hawkesOfPoisson id ν h Φ) :=
    measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable
  have hNm : ∀ n, Measurable fun ω => hawkesIterate id ν h (boundedCutoff (Φ ω)) n := fun n =>
    (measurable_hawkesIterate_boundedCutoff monotone_id hν hh n).comp hΦ.measurable
  ext B hB
  rw [intensity_apply hN.aemeasurable hB, withDensity_apply _ hB]
  have h1 : ∀ ω, hawkesOfPoisson id ν h Φ ω B =
      ⨆ n, hawkesIterate id ν h (boundedCutoff (Φ ω)) n B :=
    fun ω => hawkesSolution_apply monotone_id hB
  have h2 : ∀ n, ∫⁻ ω, hawkesIterate id ν h (boundedCutoff (Φ ω)) n B ∂P =
      ∫⁻ t in B, renewalIter ν h n t ∂(volume.restrict (Ioi (0 : ℝ))) := fun n => by
    rw [← intensity_apply (hNm n).aemeasurable hB, intensity_hawkesIterate hν hh hΦ n,
      withDensity_apply _ hB]
  rw [lintegral_congr h1,
    lintegral_iSup (f := fun n ω => hawkesIterate id ν h (boundedCutoff (Φ ω)) n B)
      (fun n => (Measure.measurable_coe hB).comp (hNm n))
      (fun i j hij ω => Measure.le_iff'.1 (monotone_hawkesIterate monotone_id ν h _ hij) B)]
  simp_rw [h2]
  rw [← lintegral_iSup (fun n => measurable_renewalIter hν hh n) (monotone_renewalIter ν h)]
  rfl

/-- **The mean intensity solves the renewal equation** (Brémaud (12.12)): the mean of the
stochastic intensity of the linear Hawkes process at time `t` is the minimal solution
`∑_{k ≥ 0} h^{⋆k} ⋆ ν` of `m = ν + h ⋆ m`. The identity holds in `[0, ∞]`, without any
assumption on `ν` and `h`. -/
theorem lintegral_hawkesIntensity_hawkesOfPoisson
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) (t : ℝ) :
    ∫⁻ ω, hawkesIntensity ν h (hawkesOfPoisson id ν h Φ ω) t ∂P = renewalSol ν h t := by
  have := hΦ.isProbabilityMeasure
  rw [lintegral_hawkesIntensity_of_intensity
    (measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable) hh
    (measurable_renewalSol hν hh) (intensity_hawkesOfPoisson_aux hν hh hΦ) t]
  exact (renewalSol_eq hν hh t).symm

/-- **Intensity measure of the linear Hawkes process**: it has the density
`∑_{k ≥ 0} h^{⋆k} ⋆ ν` with respect to Lebesgue measure on `(0, ∞)`. -/
theorem intensity_hawkesOfPoisson
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    intensity (hawkesOfPoisson id ν h Φ) P =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (renewalSol ν h) := by
  exact intensity_hawkesOfPoisson_aux hν hh hΦ

/-- The mean number of points of the linear Hawkes process in `(0, T]` is at most
`(∫₀ᵀ ν) / (1 - ∫₀^∞ h)`. -/
theorem lintegral_hawkesOfPoisson_apply_Ioc_le
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) (T : ℝ) :
    ∫⁻ ω, hawkesOfPoisson id ν h Φ ω (Ioc 0 T) ∂P ≤
      (∫⁻ t in Ioc 0 T, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  have hN : Measurable (hawkesOfPoisson id ν h Φ) :=
    measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable
  rw [← intensity_apply hN.aemeasurable measurableSet_Ioc, intensity_hawkesOfPoisson hν hh hΦ,
    withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self]
  exact setLIntegral_Ioc_renewalSol_le hν hh T

/-- **Mean total number of points** (Brémaud §12.2, the display after Theorem 12.2.1:
`E[N(0, ∞)] = ∫ ν / (1 - ∫ h)`; Definition 12.1.1: `E[Z(E)] = 1 / (1 - E[α(E)])`). For the
linear Hawkes process the identity holds in `[0, ∞]` without any assumption: both sides are
infinite when `∫ h ≥ 1` and `∫ ν > 0`. -/
theorem lintegral_hawkesOfPoisson_apply_Ioi
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    ∫⁻ ω, hawkesOfPoisson id ν h Φ ω (Ioi 0) ∂P =
      (∫⁻ t in Ioi 0, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  have hN : Measurable (hawkesOfPoisson id ν h Φ) :=
    measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable
  rw [← intensity_apply hN.aemeasurable measurableSet_Ioi, intensity_hawkesOfPoisson hν hh hΦ,
    withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_self]
  exact setLIntegral_Ioi_renewalSol hν hh

/-! ### Non-explosion -/

/-- **Non-explosion of the linear Hawkes process** (under condition (12.5) of Brémaud §12.2;
the book's point processes are locally finite by definition, so it has no such statement). If
the baseline rate is locally integrable and `∫₀^∞ h < 1`, the process has almost surely
finitely many points in every bounded set. -/
theorem isLocallyFinite_hawkesOfPoisson
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P)
    -- USER-INPUT: the baseline rate is locally integrable; Br §12.2
    (hνint : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, ν t ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    IsLocallyFinite (hawkesOfPoisson id ν h Φ) P := by
  intro B _ hBb
  obtain ⟨T, hT⟩ := hBb.subset_closedBall (0 : ℝ)
  have hN : Measurable (hawkesOfPoisson id ν h Φ) :=
    measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable
  have hfin : ∫⁻ ω, hawkesOfPoisson id ν h Φ ω (Ioc 0 T) ∂P ≠ ∞ :=
    ((lintegral_hawkesOfPoisson_apply_Ioc_le hν hh hΦ T).trans_lt
      (ENNReal.div_lt_top (hνint T) (tsub_pos_of_lt hρ).ne')).ne
  have hae : ∀ᵐ ω ∂P, hawkesOfPoisson id ν h Φ ω (Ioc 0 T) < ∞ :=
    ae_lt_top ((Measure.measurable_coe measurableSet_Ioc).comp hN) hfin
  filter_upwards [hae] with ω hω
  refine lt_of_le_of_lt ?_ hω
  have hsub : B ⊆ Iic 0 ∪ Ioc 0 T := by
    intro x hx
    have hxT : x ≤ T := by
      have h1 := hT hx
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
      exact (le_abs_self x).trans h1
    rcases le_or_gt x 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, hxT⟩
  calc hawkesOfPoisson id ν h Φ ω B
      ≤ hawkesOfPoisson id ν h Φ ω (Iic 0 ∪ Ioc 0 T) := measure_mono hsub
    _ ≤ hawkesOfPoisson id ν h Φ ω (Iic 0) + hawkesOfPoisson id ν h Φ ω (Ioc 0 T) :=
        measure_union_le _ _
    _ = hawkesOfPoisson id ν h Φ ω (Ioc 0 T) := by
        rw [hawkesOfPoisson_apply_Iic_zero, zero_add]

/-- A non-linear Hawkes process with `φ(x) ≤ a + L x` is dominated, realisation by
realisation, by the linear Hawkes process with baseline rate `a + L ν` and fertility rate
`L h` driven by the same Poisson process. -/
theorem hawkesOfPoisson_le_of_le_add_mul {a L : ℝ≥0∞}
    -- USER-INPUT: `φ` grows at most linearly; Br Ex 12.6.10 (`φ` is `α`-Lipschitz)
    (hφ : ∀ x, φ x ≤ a + L * x) (ν h : ℝ → ℝ≥0∞) (Φ : Ω → Measure (ℝ × ℝ)) (ω : Ω) :
    hawkesOfPoisson φ ν h Φ ω ≤
      hawkesOfPoisson id (fun t => a + L * ν t) (fun u => L * h u) Φ ω := by
  exact hawkesSolution_le_of_le_add_mul hφ ν h (boundedCutoff (Φ ω))

/-- **Non-explosion of the non-linear Hawkes process** (the scalar stability condition
`α ∫ |h| < 1` of Brémaud Example 12.6.10, the univariate case of Theorem 12.6.9). If
`φ(x) ≤ a + L x`, the rate `a + L ν` is locally integrable and `L ∫₀^∞ h < 1`, the process has
almost surely finitely many points in every bounded set. -/
theorem isLocallyFinite_hawkesOfPoisson_of_le_add_mul {a L : ℝ≥0∞}
    -- USER-INPUT: `φ` grows at most linearly; Br Ex 12.6.10 (`φ` is `α`-Lipschitz)
    (hφ : ∀ x, φ x ≤ a + L * x)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P)
    -- USER-INPUT: the dominating baseline rate is locally integrable; Br Thm 12.6.9
    (hνint : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, (a + L * ν t) ≠ ∞)
    -- USER-INPUT: the stability condition `L ∫ h < 1`; Br Ex 12.6.10
    (hρ : ∫⁻ u in Ioi 0, L * h u < 1) :
    IsLocallyFinite (hawkesOfPoisson φ ν h Φ) P := by
  intro B hB hBb
  have hlin := isLocallyFinite_hawkesOfPoisson (ν := fun t => a + L * ν t)
    (h := fun u => L * h u) (measurable_const.add (measurable_const.mul hν))
    (measurable_const.mul hh) hΦ hνint hρ B hB hBb
  filter_upwards [hlin] with ω hω
  exact lt_of_le_of_lt
    (Measure.le_iff'.1 (hawkesOfPoisson_le_of_le_add_mul hφ ν h Φ ω) B) hω

/-! ### Simplicity -/

/-- The first-coordinate image of the driving intensity restricted to the strip
`ℝ × (-∞, k)` is `k` times Lebesgue measure. -/
private lemma map_fst_restrict_drivingIntensity (k : ℕ) :
    (drivingIntensity.restrict (univ ×ˢ Iio (k : ℝ))).map Prod.fst =
      ENNReal.ofReal ((k : ℝ) - 0) • (volume : Measure ℝ) := by
  unfold drivingIntensity
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.map_fst_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iio, Set.inter_comm,
    Set.Ici_inter_Iio, Real.volume_Ico]

/-- **The Hawkes process driven by a Poisson process is simple**: almost surely no two of its
points coincide (Brémaud's stochastic intensity is defined for simple point processes,
Definition 5.1.1; for the embedded process the proof of Theorem 5.7.3 leaves simplicity as an
exercise). This holds for all `φ`, `ν` and `h`, because almost surely no two points of the
driving Poisson process have the same first coordinate. -/
theorem ae_isSimple_hawkesOfPoisson (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    -- USER-INPUT: `Φ` is a Poisson process on `ℝ × ℝ₊` with Lebesgue intensity; Br (12.64)
    (hΦ : IsPoissonProcess Φ drivingIntensity P) :
    ∀ᵐ ω ∂P, IsSimple (hawkesOfPoisson φ ν h Φ ω) := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P,
      IsSimple (((Φ ω).restrict (univ ×ˢ Iio (k : ℝ))).map Prod.fst) := by
    intro k
    have hP := (hΦ.restrict (B := univ ×ˢ Iio (k : ℝ))
      (MeasurableSet.univ.prod measurableSet_Iio)).map measurable_fst
    rw [map_fst_restrict_drivingIntensity k] at hP
    have : IsFiniteMeasureOnCompacts (ENNReal.ofReal ((k : ℝ) - 0) • (volume : Measure ℝ)) :=
      IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
    exact hP.ae_isSimple fun a => by
      rw [Measure.smul_apply, Real.volume_singleton, smul_zero]
  filter_upwards [ae_all_iff.2 hk] with ω hω
  have hsimple : IsSimple ((Φ ω).map Prod.fst) := by
    intro a
    have hma : MeasurableSet (Prod.fst ⁻¹' {a} : Set (ℝ × ℝ)) :=
      measurable_fst (measurableSet_singleton a)
    have hU : (Prod.fst ⁻¹' {a} : Set (ℝ × ℝ)) =
        ⋃ k : ℕ, Prod.fst ⁻¹' {a} ∩ univ ×ˢ Iio (k : ℝ) := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_prod, mem_univ,
        true_and, mem_Iio]
      constructor
      · intro hp
        obtain ⟨k, hk⟩ := exists_nat_gt p.2
        exact ⟨k, hp, hk⟩
      · rintro ⟨k, hp, -⟩
        exact hp
    have hmono : Monotone fun k : ℕ => (Prod.fst ⁻¹' {a} ∩ univ ×ˢ Iio (k : ℝ) : Set (ℝ × ℝ)) :=
      fun i j hij p hp => ⟨hp.1, hp.2.1,
        lt_of_lt_of_le (mem_Iio.1 hp.2.2) (Nat.cast_le.2 hij)⟩
    rw [Measure.map_apply measurable_fst (measurableSet_singleton a), hU, hmono.measure_iUnion]
    refine iSup_le fun k => ?_
    have h1 := hω k a
    rwa [Measure.map_apply measurable_fst (measurableSet_singleton a),
      Measure.restrict_apply hma] at h1
  exact hsimple.mono ((hawkesSolution_le_map_fst φ ν h _).trans
    (Measure.map_mono (boundedCutoff_le _) measurable_fst))

/-! ### Existence theorems -/

/-- **Existence of Hawkes processes.** For all measurable `ν, h : ℝ → [0, ∞]` there is a
probability space carrying a Hawkes process `N` with baseline rate `ν` and fertility rate `h`
(with respect to its internal history), whose intensity measure has the density
`∑_{k ≥ 0} h^{⋆k} ⋆ ν` on `(0, ∞)`. -/
theorem exists_isHawkesProcess
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure ℝ)
      (hN : Measurable N), IsProbabilityMeasure P ∧
        IsHawkesProcess N ν h (internalHistory N hN) P ∧
        intensity N P = (volume.restrict (Ioi (0 : ℝ))).withDensity (renewalSol ν h) := by
  obtain ⟨Ω, mΩ, P, Φ, hΦ⟩ := exists_isPoissonProcess drivingIntensity
  exact ⟨Ω, mΩ, P, hawkesOfPoisson id ν h Φ,
    measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable, hΦ.isProbabilityMeasure,
    isHawkesProcess_hawkesOfPoisson hν hh hΦ, intensity_hawkesOfPoisson hν hh hΦ⟩

/-- **Existence of non-exploding Hawkes processes** (Brémaud §12.2 under (12.5)). If `ν` is
locally integrable and `∫₀^∞ h < 1`, there is a Hawkes process with baseline rate `ν` and
fertility rate `h` that is locally finite and of first order, with
`E N((0, T]) ≤ (∫₀ᵀ ν) / (1 - ∫₀^∞ h)`. -/
theorem exists_isHawkesProcess_isLocallyFinite
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the baseline rate is locally integrable; Br §12.2
    (hνint : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, ν t ≠ ∞)
    -- USER-INPUT: the mean number of children of a point is less than `1`; Br (12.5)
    (hρ : ∫⁻ u in Ioi 0, h u < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure ℝ)
      (hN : Measurable N), IsProbabilityMeasure P ∧
        IsHawkesProcess N ν h (internalHistory N hN) P ∧ IsLocallyFinite N P ∧
        ∀ T : ℝ, ∫⁻ ω, N ω (Ioc 0 T) ∂P ≤
          (∫⁻ t in Ioc 0 T, ν t) / (1 - ∫⁻ u in Ioi 0, h u) := by
  obtain ⟨Ω, mΩ, P, Φ, hΦ⟩ := exists_isPoissonProcess drivingIntensity
  exact ⟨Ω, mΩ, P, hawkesOfPoisson id ν h Φ,
    measurable_hawkesOfPoisson monotone_id hν hh hΦ.measurable, hΦ.isProbabilityMeasure,
    isHawkesProcess_hawkesOfPoisson hν hh hΦ,
    isLocallyFinite_hawkesOfPoisson hν hh hΦ hνint hρ,
    fun T => lintegral_hawkesOfPoisson_apply_Ioc_le hν hh hΦ T⟩

/-- **Existence of non-linear Hawkes processes** (Kerstan processes; Brémaud §12.6, transient
dynamics). For a non-decreasing `φ : [0, ∞] → [0, ∞]` that is continuous along increasing
sequences and measurable `ν, h` there is a probability space carrying a non-linear Hawkes
process with data `(φ, ν, h)`. -/
theorem exists_isNonlinearHawkesProcess
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure ℝ)
      (hN : Measurable N), IsProbabilityMeasure P ∧
        IsNonlinearHawkesProcess N φ ν h (internalHistory N hN) P := by
  obtain ⟨Ω, mΩ, P, Φ, hΦ⟩ := exists_isPoissonProcess drivingIntensity
  exact ⟨Ω, mΩ, P, hawkesOfPoisson φ ν h Φ,
    measurable_hawkesOfPoisson hφ hν hh hΦ.measurable, hΦ.isProbabilityMeasure,
    isNonlinearHawkesProcess_hawkesOfPoisson hφ hφc hν hh hΦ⟩

/-- **Existence of non-exploding non-linear Hawkes processes** (Brémaud Theorem 12.6.9 and
Example 12.6.10, for transient dynamics). If moreover `φ(x) ≤ a + L x`, the rate `a + L ν` is
locally integrable and `L ∫₀^∞ h < 1`, the non-linear Hawkes process can be taken locally
finite. -/
theorem exists_isNonlinearHawkesProcess_isLocallyFinite {a L : ℝ≥0∞}
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: `φ` grows at most linearly; Br Ex 12.6.10 (`φ` is `α`-Lipschitz)
    (hφL : ∀ x, φ x ≤ a + L * x)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the dominating baseline rate is locally integrable; Br Thm 12.6.9
    (hνint : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, (a + L * ν t) ≠ ∞)
    -- USER-INPUT: the stability condition `L ∫ h < 1`; Br Ex 12.6.10
    (hρ : ∫⁻ u in Ioi 0, L * h u < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure ℝ)
      (hN : Measurable N), IsProbabilityMeasure P ∧
        IsNonlinearHawkesProcess N φ ν h (internalHistory N hN) P ∧ IsLocallyFinite N P := by
  obtain ⟨Ω, mΩ, P, Φ, hΦ⟩ := exists_isPoissonProcess drivingIntensity
  exact ⟨Ω, mΩ, P, hawkesOfPoisson φ ν h Φ,
    measurable_hawkesOfPoisson hφ hν hh hΦ.measurable, hΦ.isProbabilityMeasure,
    isNonlinearHawkesProcess_hawkesOfPoisson hφ hφc hν hh hΦ,
    isLocallyFinite_hawkesOfPoisson_of_le_add_mul hφL hν hh hΦ hνint hρ⟩

end StatLean.TimeSeries.PointProcess
