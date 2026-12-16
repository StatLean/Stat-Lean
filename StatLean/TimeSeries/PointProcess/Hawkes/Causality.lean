import StatLean.TimeSeries.PointProcess.Hawkes.Construction

/-!
# Hawkes processes: causality of the Poisson-embedding construction

The Hawkes configuration `hawkesSolution φ ν h Φ` driven by a configuration `Φ` on `ℝ × ℝ` is a
**causal** (non-anticipating) functional of `Φ`: its restriction to `(-∞, t)` — and its
intensity at time `t` — only depend on the restriction of `Φ` to `(-∞, t) × ℝ`
(`hawkesSolution_restrict_Iio_congr`, `hawkesLimitIntensity_congr`); likewise with `(-∞, t]`
(`hawkesSolution_restrict_Iic_congr`).

In particular, adding to `Φ` a point `(x, z)` at time `x` changes neither the intensity at
time `x` (`hawkesLimitIntensity_add_dirac`) nor the configuration up to any time `s < x`
(`hawkesSolution_add_dirac_restrict_Iic`). This invariance is what the Mecke equation needs in
order to show that the intensity computed from the past is the stochastic intensity of the
process (`StatLean/TimeSeries/PointProcess/Hawkes/Existence.lean`); it replaces the
predictability of the intensity in Brémaud's argument.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §12.6, equation (12.64) and
the proof of Theorem 12.6.9 (Step 1: the iterates `λₙ` are predictable); §5.7, Theorem 5.7.3.
(`Br §12.6`, `Br §5.7`.)

**Proof formalization notes.** All statements are deterministic and hold for arbitrary `φ`,
`ν`, `h` and arbitrary measures `Φ`: they are proved by induction along the Picard iteration,
using that the intensity functional at time `s` only depends on the configuration on `(-∞, s)`
(`nonlinearHawkesIntensity_congr_restrict_Iio`) and that the embedded measure on a set `B` only
depends on the driving measure on `B × ℝ` and on the curve on `B` (`embed_restrict`,
`embed_restrict_congr`).
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {φ : ℝ≥0∞ → ℝ≥0∞} {ν h : ℝ → ℝ≥0∞} {Φ Φ' : Measure (ℝ × ℝ)} {t : ℝ}

/-! ### Auxiliary facts on restrictions -/

/-- Two measures that agree on `B` agree on every subset of `B`. -/
private lemma restrict_congr_of_subset {α : Type*} [MeasurableSpace α] {μ μ' : Measure α}
    {A B : Set α} (hAB : A ⊆ B) (hμ : μ.restrict B = μ'.restrict B) :
    μ.restrict A = μ'.restrict A :=
  calc μ.restrict A = (μ.restrict B).restrict A :=
        (Measure.restrict_restrict_of_subset hAB).symm
    _ = (μ'.restrict B).restrict A := by rw [hμ]
    _ = μ'.restrict A := Measure.restrict_restrict_of_subset hAB

/-- A Dirac mass at a point outside a measurable set is not seen on that set. -/
private lemma restrict_add_dirac_of_notMem {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α} {s : Set α} (hs : MeasurableSet s) (ha : a ∉ s) :
    (μ + Measure.dirac a).restrict s = μ.restrict s := by
  have h0 : (Measure.dirac a).restrict s = 0 := by
    rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hs, indicator_of_notMem ha]
  rw [Measure.restrict_add, h0, add_zero]

/-- The points of the embedded measure in `B ∩ (0, ∞)` only depend on the driving measure on
`B × ℝ` and on the curve on `B`. -/
private lemma embed_restrict_Ioi_restrict_congr {f g : ℝ → ℝ≥0∞} {B : Set ℝ}
    (hB : MeasurableSet B) (hΦ : Φ.restrict (B ×ˢ univ) = Φ'.restrict (B ×ˢ univ))
    (hfg : ∀ x ∈ B, f x = g x) :
    ((embed Φ f).restrict (Ioi 0)).restrict B = ((embed Φ' g).restrict (Ioi 0)).restrict B :=
  calc ((embed Φ f).restrict (Ioi 0)).restrict B
      = ((embed Φ f).restrict B).restrict (Ioi 0) := Measure.restrict_comm hB
    _ = ((embed Φ g).restrict B).restrict (Ioi 0) := by
        rw [embed_restrict_congr (f := f) (g := g) Φ hB hfg]
    _ = (embed (Φ.restrict (B ×ˢ univ)) g).restrict (Ioi 0) := by rw [embed_restrict Φ g hB]
    _ = (embed (Φ'.restrict (B ×ˢ univ)) g).restrict (Ioi 0) := by rw [hΦ]
    _ = ((embed Φ' g).restrict B).restrict (Ioi 0) := by rw [embed_restrict Φ' g hB]
    _ = ((embed Φ' g).restrict (Ioi 0)).restrict B := (Measure.restrict_comm hB).symm

/-! ### Dependence on the past of the driving configuration -/

/-- The Picard iterates before time `t` only depend on the driving configuration before `t`. -/
lemma hawkesIterate_restrict_Iio_congr (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (hΦ : Φ.restrict (Iio t ×ˢ univ) = Φ'.restrict (Iio t ×ˢ univ)) (n : ℕ) :
    (hawkesIterate φ ν h Φ n).restrict (Iio t) = (hawkesIterate φ ν h Φ' n).restrict (Iio t) := by
  induction n with
  | zero => simp only [hawkesIterate_zero]
  | succ n ih =>
    rw [hawkesIterate_succ, hawkesIterate_succ]
    unfold hawkesStep
    refine embed_restrict_Ioi_restrict_congr measurableSet_Iio hΦ fun u hu => ?_
    exact nonlinearHawkesIntensity_congr_restrict_Iio φ ν h
      (restrict_congr_of_subset (Iio_subset_Iio (mem_Iio.1 hu).le) ih)

/-- The intensity at time `t` only depends on the driving configuration strictly before `t`. -/
theorem hawkesLimitIntensity_congr (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    -- USER-INPUT: the driving configurations agree strictly before time `t`; Br §12.6
    (hΦ : Φ.restrict (Iio t ×ˢ univ) = Φ'.restrict (Iio t ×ˢ univ)) :
    hawkesLimitIntensity φ ν h Φ t = hawkesLimitIntensity φ ν h Φ' t := by
  unfold hawkesLimitIntensity
  exact iSup_congr fun n => nonlinearHawkesIntensity_congr_restrict_Iio φ ν h
    (hawkesIterate_restrict_Iio_congr φ ν h hΦ n)

/-- The Hawkes configuration on a measurable set `B` of times that contains the past of each
of its points only depends on the driving configuration on `B × ℝ`. -/
private lemma hawkesSolution_restrict_congr_of_Iio_subset (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    {B : Set ℝ} (hB : MeasurableSet B) (hsub : ∀ u ∈ B, Iio u ⊆ B)
    (hΦ : Φ.restrict (B ×ˢ univ) = Φ'.restrict (B ×ˢ univ)) :
    (hawkesSolution φ ν h Φ).restrict B = (hawkesSolution φ ν h Φ').restrict B := by
  unfold hawkesSolution
  refine embed_restrict_Ioi_restrict_congr hB hΦ fun u hu => ?_
  exact hawkesLimitIntensity_congr φ ν h
    (restrict_congr_of_subset (prod_mono (hsub u hu) Subset.rfl) hΦ)

/-- **Causality.** The Hawkes configuration strictly before time `t` only depends on the driving
configuration strictly before `t`. -/
theorem hawkesSolution_restrict_Iio_congr (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    -- USER-INPUT: the driving configurations agree strictly before time `t`; Br §12.6
    (hΦ : Φ.restrict (Iio t ×ˢ univ) = Φ'.restrict (Iio t ×ˢ univ)) :
    (hawkesSolution φ ν h Φ).restrict (Iio t) = (hawkesSolution φ ν h Φ').restrict (Iio t) :=
  hawkesSolution_restrict_congr_of_Iio_subset φ ν h measurableSet_Iio
    (fun _ hu => Iio_subset_Iio (mem_Iio.1 hu).le) hΦ

/-- **Causality, closed form.** The Hawkes configuration up to and including time `t` only
depends on the driving configuration up to and including `t`. -/
theorem hawkesSolution_restrict_Iic_congr (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    -- USER-INPUT: the driving configurations agree up to time `t`; Br §12.6
    (hΦ : Φ.restrict (Iic t ×ˢ univ) = Φ'.restrict (Iic t ×ˢ univ)) :
    (hawkesSolution φ ν h Φ).restrict (Iic t) = (hawkesSolution φ ν h Φ').restrict (Iic t) :=
  hawkesSolution_restrict_congr_of_Iio_subset φ ν h measurableSet_Iic
    (fun _ hu => Iio_subset_Iic (mem_Iic.1 hu)) hΦ

/-- The intensity of the Hawkes configuration at time `t` only depends on the driving
configuration strictly before `t`. -/
theorem nonlinearHawkesIntensity_hawkesSolution_congr (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    -- USER-INPUT: the driving configurations agree strictly before time `t`; Br §12.6
    (hΦ : Φ.restrict (Iio t ×ˢ univ) = Φ'.restrict (Iio t ×ˢ univ)) :
    nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h Φ) t =
      nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h Φ') t :=
  nonlinearHawkesIntensity_congr_restrict_Iio φ ν h (hawkesSolution_restrict_Iio_congr φ ν h hΦ)

/-- The Hawkes configuration before time `t` is the one driven by the configuration before
`t`. -/
theorem hawkesSolution_restrict_Iio (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ))
    (t : ℝ) :
    (hawkesSolution φ ν h Φ).restrict (Iio t) =
      (hawkesSolution φ ν h (Φ.restrict (Iio t ×ˢ univ))).restrict (Iio t) :=
  hawkesSolution_restrict_Iio_congr φ ν h (Measure.restrict_restrict_of_subset Subset.rfl).symm

/-! ### Adding a point to the driving configuration -/

/-- A point at time `x` is not seen strictly before `x`. -/
lemma restrict_Iio_prod_add_dirac (Φ : Measure (ℝ × ℝ)) (x z : ℝ) :
    (Φ + Measure.dirac (x, z)).restrict (Iio x ×ˢ univ) = Φ.restrict (Iio x ×ˢ univ) :=
  restrict_add_dirac_of_notMem Φ (measurableSet_Iio.prod MeasurableSet.univ)
    fun hmem => lt_irrefl x (mem_Iio.1 (mem_prod.1 hmem).1)

/-- A point at time `x` is not seen up to a time `s < x`. -/
lemma restrict_Iic_prod_add_dirac (Φ : Measure (ℝ × ℝ)) {s x : ℝ} (hsx : s < x) (z : ℝ) :
    (Φ + Measure.dirac (x, z)).restrict (Iic s ×ˢ univ) = Φ.restrict (Iic s ×ˢ univ) :=
  restrict_add_dirac_of_notMem Φ (measurableSet_Iic.prod MeasurableSet.univ)
    fun hmem => not_le_of_gt hsx (mem_Iic.1 (mem_prod.1 hmem).1)

/-- **The intensity is non-anticipating.** Adding a point `(x, z)` to the driving configuration
does not change the intensity at time `x`. -/
theorem hawkesLimitIntensity_add_dirac (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Measure (ℝ × ℝ)) (x z : ℝ) :
    hawkesLimitIntensity φ ν h (Φ + Measure.dirac (x, z)) x = hawkesLimitIntensity φ ν h Φ x :=
  hawkesLimitIntensity_congr φ ν h (restrict_Iio_prod_add_dirac Φ x z)

/-- Adding a point `(x, z)` to the driving configuration does not change the intensity of the
Hawkes configuration at time `x`. -/
theorem nonlinearHawkesIntensity_hawkesSolution_add_dirac (φ : ℝ≥0∞ → ℝ≥0∞)
    (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) (x z : ℝ) :
    nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h (Φ + Measure.dirac (x, z))) x =
      nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h Φ) x :=
  nonlinearHawkesIntensity_hawkesSolution_congr φ ν h (restrict_Iio_prod_add_dirac Φ x z)

/-- Adding a point `(x, z)` to the driving configuration does not change the Hawkes
configuration up to a time `s < x`. -/
theorem hawkesSolution_add_dirac_restrict_Iic (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Measure (ℝ × ℝ)) {s x : ℝ}
    -- USER-INPUT: the added point is after time `s`
    (hsx : s < x) (z : ℝ) :
    (hawkesSolution φ ν h (Φ + Measure.dirac (x, z))).restrict (Iic s) =
      (hawkesSolution φ ν h Φ).restrict (Iic s) :=
  hawkesSolution_restrict_Iic_congr φ ν h (restrict_Iic_prod_add_dirac Φ hsx z)

end StatLean.TimeSeries.PointProcess
