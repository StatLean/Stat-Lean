import StatLean.TimeSeries.PointProcess.ForMathlib.MeasureCutoff
import StatLean.TimeSeries.PointProcess.Hawkes.Construction
import StatLean.TimeSeries.PointProcess.LocallyFinite

/-!
# Hawkes processes: measurability of the Poisson-embedding construction

The Hawkes configuration `hawkesSolution φ ν h Φ` and its intensity are measurable functionals
of the driving configuration `Φ`, jointly with the time variable — provided `Φ` ranges over the
measures that are finite on bounded sets. To have statements about all measures, a driving
measure is first passed through `boundedCutoff`, which leaves the measures that are finite on
bounded sets unchanged and replaces every other measure by zero. The results:

* `measurable_hawkesLimitIntensity_boundedCutoff`,
  `measurable_nonlinearHawkesIntensity_hawkesSolution_boundedCutoff`: the intensity is a
  measurable function of the pair (driving measure, time);
* `measurable_hawkesSolution_boundedCutoff`: the Hawkes configuration is a measurable function
  of the driving measure.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §12.6, proof of
Theorem 12.6.9 (Step 1: the iterates are measurable processes); §1.1 (the canonical space of
locally finite measures). (`Br §12.6`, `Br §1.1`.)

**Proof formalization notes.**
* On the space of *all* measures the map `(Ψ, t) ↦ ∫ f(t, p) Ψ(dp)` need not be jointly
  measurable, because `Ψ ↦ Ψ` is not an s-finite kernel. After the cutoff it is
  (`Measure.measurable_lintegral_cutoff`). The measurability of the intensities of the Picard
  iterates then follows by induction: the `(n + 1)`-st intensity is an integral, against the
  driving measure, of a function of the `n`-th intensity.
* The cutoff is global in time, hence not causal. This is harmless: the Mecke equation only
  requires invariance under adding one point to the driving configuration, and the cutoff
  commutes with adding a point (`boundedCutoff_add_dirac`).
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

/-- The **bounded cutoff** of a measure on the plane: the measure itself if it is finite on
bounded sets, and the zero measure otherwise. A locally finite point process on the plane is
almost surely left unchanged (Brémaud §1.1: the canonical space of locally finite measures). -/
noncomputable def boundedCutoff (Ψ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  Measure.cutoff (fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n) Ψ

variable {φ : ℝ≥0∞ → ℝ≥0∞} {ν h : ℝ → ℝ≥0∞} {Ψ : Measure (ℝ × ℝ)}

/-! ### The bounded cutoff -/

lemma boundedCutoff_of_isBoundedlyFinite (hΨ : IsBoundedlyFinite Ψ) : boundedCutoff Ψ = Ψ := by
  unfold boundedCutoff
  exact Measure.cutoff_of_forall_lt_top ((isBoundedlyFinite_iff_forall_closedBall 0).1 hΨ)

lemma boundedCutoff_of_not_isBoundedlyFinite (hΨ : ¬ IsBoundedlyFinite Ψ) :
    boundedCutoff Ψ = 0 := by
  unfold boundedCutoff
  exact Measure.cutoff_of_not_forall_lt_top
    fun hfin => hΨ ((isBoundedlyFinite_iff_forall_closedBall 0).2 hfin)

lemma isBoundedlyFinite_boundedCutoff (Ψ : Measure (ℝ × ℝ)) :
    IsBoundedlyFinite (boundedCutoff Ψ) := by
  refine (isBoundedlyFinite_iff_forall_closedBall 0).2 fun n => ?_
  exact Measure.cutoff_apply_lt_top (fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n) Ψ n

lemma boundedCutoff_le (Ψ : Measure (ℝ × ℝ)) : boundedCutoff Ψ ≤ Ψ := by
  exact Measure.cutoff_le _ Ψ

instance sigmaFinite_boundedCutoff (Ψ : Measure (ℝ × ℝ)) : SigmaFinite (boundedCutoff Ψ) := by
  exact Measure.sigmaFinite_cutoff (Metric.iUnion_closedBall_nat (0 : ℝ × ℝ)) Ψ

lemma measurable_boundedCutoff : Measurable boundedCutoff := by
  exact Measure.measurable_cutoff (D := fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n)
    fun n => Metric.isClosed_closedBall.measurableSet

lemma isCountingMeasure_boundedCutoff (hΨ : IsCountingMeasure Ψ) :
    IsCountingMeasure (boundedCutoff Ψ) := by
  by_cases hfin : IsBoundedlyFinite Ψ
  · rw [boundedCutoff_of_isBoundedlyFinite hfin]
    exact hΨ
  · rw [boundedCutoff_of_not_isBoundedlyFinite hfin]
    exact isCountingMeasure_zero

/-- Adding a point does not change whether a measure is finite on bounded sets. -/
lemma isBoundedlyFinite_add_dirac_iff (Ψ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsBoundedlyFinite (Ψ + Measure.dirac p) ↔ IsBoundedlyFinite Ψ := by
  refine (isBoundedlyFinite_iff_forall_closedBall 0).trans (Iff.trans ?_
    (isBoundedlyFinite_iff_forall_closedBall 0).symm)
  exact Measure.forall_add_dirac_apply_lt_top_iff
    (fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n) Ψ p

open Classical in
/-- The bounded cutoff commutes with adding a point to a measure that is finite on bounded
sets; a measure that is not finite on bounded sets is sent to zero with or without the
point. -/
lemma boundedCutoff_add_dirac (Ψ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :
    boundedCutoff (Ψ + Measure.dirac p) =
      if IsBoundedlyFinite Ψ then boundedCutoff Ψ + Measure.dirac p else 0 := by
  split_ifs with hfin
  · unfold boundedCutoff
    exact Measure.cutoff_add_dirac_of_forall_lt_top
      ((isBoundedlyFinite_iff_forall_closedBall 0).1 hfin) p
  · unfold boundedCutoff
    exact Measure.cutoff_add_dirac_of_not_forall_lt_top
      (fun hall => hfin ((isBoundedlyFinite_iff_forall_closedBall 0).2 hall)) p

/-! ### Measurability of the intensity and of the Hawkes configuration -/

/-- The region under the graph of a jointly measurable family of curves is a measurable subset
of the product of the parameter space and the plane. -/
private lemma measurableSet_setOf_mem_underGraph {A : Type*} [MeasurableSpace A]
    {lam : A × ℝ → ℝ≥0∞} (hlam : Measurable lam) :
    MeasurableSet {q : A × (ℝ × ℝ) | q.2 ∈ underGraph (fun s => lam (q.1, s))} := by
  have hm : Measurable fun q : A × (ℝ × ℝ) => ((q.1, q.2.1), q.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  exact hm (measurableSet_underGraph hlam)

/-- Integrals against the measure embedded from a cut-off driving measure under a jointly
measurable family of curves depend measurably on the parameter: the integral is an integral
against the cut-off driving measure of a jointly measurable function. -/
private lemma measurable_lintegral_embed_boundedCutoff {A : Type*} [MeasurableSpace A]
    {κ : A → Measure (ℝ × ℝ)} (hκ : Measurable κ) {lam : A × ℝ → ℝ≥0∞} (hlam : Measurable lam)
    {g : A × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun a => ∫⁻ s, g (a, s) ∂(embed (boundedCutoff (κ a)) (fun s => lam (a, s))) := by
  let U : Set (A × (ℝ × ℝ)) := {q | q.2 ∈ underGraph (fun s => lam (q.1, s))}
  have hU : MeasurableSet U := measurableSet_setOf_mem_underGraph hlam
  let G : A × (ℝ × ℝ) → ℝ≥0∞ := fun q => g (q.1, q.2.1)
  have hG : Measurable G := hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hF : Measurable (U.indicator G) := hG.indicator hU
  have key := Measure.measurable_lintegral_cutoff
    (D := fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n)
    (fun n => Metric.isClosed_closedBall.measurableSet) (Metric.iUnion_closedBall_nat 0) hκ hF
  have heq : (fun a => ∫⁻ s, g (a, s) ∂(embed (boundedCutoff (κ a)) (fun s => lam (a, s)))) =
      fun a => ∫⁻ x, U.indicator G (a, x)
        ∂(Measure.cutoff (fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n) (κ a)) := by
    funext a
    have hf : Measurable fun s => lam (a, s) := hlam.comp measurable_prodMk_left
    have hu : Measurable fun s => g (a, s) := hg.comp measurable_prodMk_left
    rw [lintegral_embed hu, ← lintegral_indicator (measurableSet_underGraph hf)]
    rfl
  rw [heq]
  exact key

/-- The Hawkes intensity of the configuration embedded from a cut-off driving measure under a
jointly measurable family of curves is jointly measurable in the driving measure and the
time. -/
private lemma measurable_hawkesIntensity_embed_boundedCutoff (hν : Measurable ν)
    (hh : Measurable h) {lam : Measure (ℝ × ℝ) × ℝ → ℝ≥0∞} (hlam : Measurable lam) :
    Measurable fun p : Measure (ℝ × ℝ) × ℝ =>
      hawkesIntensity ν h
        ((embed (boundedCutoff p.1) (fun s => lam (p.1, s))).restrict (Ioi 0)) p.2 := by
  let W : Set ((Measure (ℝ × ℝ) × ℝ) × ℝ) := {x | x.2 < x.1.2} ∩ {x | 0 < x.2}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)).inter
      (measurableSet_lt measurable_const measurable_snd)
  let g : (Measure (ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞ := W.indicator fun x => h (x.1.2 - x.2)
  have hg : Measurable g :=
    (hh.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).indicator hW
  have hlam' : Measurable fun x : (Measure (ℝ × ℝ) × ℝ) × ℝ => lam (x.1.1, x.2) :=
    hlam.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have key := measurable_lintegral_embed_boundedCutoff
    (κ := fun p : Measure (ℝ × ℝ) × ℝ => p.1) measurable_fst hlam' hg
  have heq : (fun p : Measure (ℝ × ℝ) × ℝ => hawkesIntensity ν h
      ((embed (boundedCutoff p.1) (fun s => lam (p.1, s))).restrict (Ioi 0)) p.2) =
      fun p => ν p.2 + ∫⁻ s, g (p, s) ∂(embed (boundedCutoff p.1) (fun s => lam (p.1, s))) := by
    funext p
    have hI : MeasurableSet (Iio p.2) := measurableSet_Iio
    have hB : MeasurableSet (Iio p.2 ∩ Ioi (0 : ℝ)) := hI.inter measurableSet_Ioi
    unfold hawkesIntensity
    rw [Measure.restrict_restrict hI, ← lintegral_indicator hB]
    rfl
  rw [heq]
  exact (hν.comp measurable_snd).add key

/-- The configuration embedded from a cut-off driving measure under a jointly measurable family
of curves is a measurable function of the driving measure. -/
private lemma measurable_embed_restrict_boundedCutoff {lam : Measure (ℝ × ℝ) × ℝ → ℝ≥0∞}
    (hlam : Measurable lam) :
    Measurable fun Ψ : Measure (ℝ × ℝ) =>
      (embed (boundedCutoff Ψ) (fun s => lam (Ψ, s))).restrict (Ioi 0) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hg : Measurable fun x : Measure (ℝ × ℝ) × ℝ =>
      (B ∩ Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x.2 :=
    (measurable_one.indicator (hB.inter measurableSet_Ioi)).comp measurable_snd
  have key := measurable_lintegral_embed_boundedCutoff
    (κ := fun Ψ : Measure (ℝ × ℝ) => Ψ) measurable_id hlam hg
  have heq : (fun Ψ : Measure (ℝ × ℝ) =>
      (embed (boundedCutoff Ψ) (fun s => lam (Ψ, s))).restrict (Ioi 0) B) =
      fun Ψ => ∫⁻ s, (B ∩ Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) s
        ∂(embed (boundedCutoff Ψ) (fun s => lam (Ψ, s))) := by
    funext Ψ
    rw [Measure.restrict_apply hB, lintegral_indicator_one (hB.inter measurableSet_Ioi)]
  change Measurable fun Ψ : Measure (ℝ × ℝ) =>
    (embed (boundedCutoff Ψ) (fun s => lam (Ψ, s))).restrict (Ioi 0) B
  rw [heq]
  exact key

/-- The intensities computed from the Picard iterates are jointly measurable in the driving
measure and the time. -/
theorem measurable_nonlinearHawkesIntensity_hawkesIterate_boundedCutoff
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) (n : ℕ) :
    Measurable fun p : Measure (ℝ × ℝ) × ℝ =>
      nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h (boundedCutoff p.1) n) p.2 := by
  induction n with
  | zero =>
    simp only [hawkesIterate_zero, nonlinearHawkesIntensity, hawkesIntensity_zero_measure]
    exact hφ.measurable.comp (hν.comp measurable_snd)
  | succ n ih =>
    have key := measurable_hawkesIntensity_embed_boundedCutoff hν hh ih
    exact hφ.measurable.comp key

/-- The limit intensity is jointly measurable in the driving measure and the time. -/
theorem measurable_hawkesLimitIntensity_boundedCutoff
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) :
    Measurable fun p : Measure (ℝ × ℝ) × ℝ =>
      hawkesLimitIntensity φ ν h (boundedCutoff p.1) p.2 := by
  unfold hawkesLimitIntensity
  exact Measurable.iSup fun n =>
    measurable_nonlinearHawkesIntensity_hawkesIterate_boundedCutoff hφ hν hh n

/-- The Picard iterates are measurable functions of the driving measure. -/
theorem measurable_hawkesIterate_boundedCutoff
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) (n : ℕ) :
    Measurable fun Ψ : Measure (ℝ × ℝ) => hawkesIterate φ ν h (boundedCutoff Ψ) n := by
  cases n with
  | zero =>
    simp only [hawkesIterate_zero]
    exact measurable_const
  | succ n =>
    exact measurable_embed_restrict_boundedCutoff
      (measurable_nonlinearHawkesIntensity_hawkesIterate_boundedCutoff hφ hν hh n)

/-- **The Hawkes configuration is a measurable function of the driving measure.** -/
theorem measurable_hawkesSolution_boundedCutoff
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) :
    Measurable fun Ψ : Measure (ℝ × ℝ) => hawkesSolution φ ν h (boundedCutoff Ψ) := by
  unfold hawkesSolution
  exact measurable_embed_restrict_boundedCutoff
    (measurable_hawkesLimitIntensity_boundedCutoff hφ hν hh)

/-- **The intensity of the Hawkes configuration is a measurable process**: it is jointly
measurable in the driving measure and the time. -/
theorem measurable_nonlinearHawkesIntensity_hawkesSolution_boundedCutoff
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h) :
    Measurable fun p : Measure (ℝ × ℝ) × ℝ =>
      nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h (boundedCutoff p.1)) p.2 := by
  have key := measurable_hawkesIntensity_embed_boundedCutoff hν hh
    (measurable_hawkesLimitIntensity_boundedCutoff hφ hν hh)
  exact hφ.measurable.comp key

end StatLean.TimeSeries.PointProcess
