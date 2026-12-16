import StatLean.TimeSeries.PointProcess.Hawkes.Basic
import StatLean.TimeSeries.PointProcess.Poisson.Embedding

/-!
# Hawkes processes: the Poisson-embedding construction

Let `Φ` be a configuration of points in `ℝ × ℝ₊` (a realisation of the driving Poisson
process). A (non-linear) Hawkes process driven by `Φ` is a solution `N` of the **embedding
equation** (Brémaud (12.64))

`N(dt) = Φ(dt × [0, λ(t)))` on `(0, ∞)`,  `λ(t) = φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))`:

the points of `N` are the first coordinates of the points of `Φ` under the graph of the
intensity, which itself depends on the earlier points of `N`. In this file the equation is
solved pathwise, for a monotone `φ`, by the monotone Picard iteration

`N₀ = 0`,  `N_{n+1}(dt) = Φ(dt × [0, λₙ(t)))`,  `λₙ = φ(ν + h ⋆ Nₙ)`

(`hawkesIterate`), whose limit `hawkesSolution` is the *smallest* solution. The main results:

* `monotone_hawkesIterate`, `hawkesSolution_apply`: the iterates increase to the solution;
* `hawkesSolution_eq_hawkesStep`: the limit solves the embedding equation, when `φ` is monotone
  and continuous along increasing sequences;
* `hawkesSolution_le_of_hawkesStep_le`: it is the smallest (super-)solution;
* `hawkesSolution_eq_sum`: the solution is the superposition of its *generations*
  `hawkesGeneration`, the points picked up at the successive steps of the iteration. In the
  linear case generation `0` consists of the immigrants and generation `n + 1` of the children
  of generation `n`: this is the branching description of Brémaud Definition 12.1.2;
* `hawkesSolution_le_of_intensity_le`: a comparison principle, and its consequence
  `hawkesSolution_le_of_le_add_mul`: a non-linear Hawkes process with `φ(x) ≤ a + L x` is
  dominated by a linear one.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §12.6, equations (12.63),
(12.64), Theorem 12.6.9 (Step 1 of the proof) and Example 12.6.10; §12.1, Definition 12.1.2.
(`Br §12.6`, `Br §12.1`.)

**Proof formalization notes.**
* *Transient dynamics.* The equation is solved on `(0, ∞)` starting from the empty
  configuration on `(-∞, 0]` (Example 12.6.10), not on the whole line.
* *Monotone instead of Lipschitz.* The book takes `φ` Lipschitz (possibly non-monotone, with
  a signed `h`) and obtains the solution as the limit of a Picard iteration that converges
  because of the Lipschitz bound. Here `h ≥ 0` and `φ` is monotone, so the iteration is
  monotone and converges without any quantitative assumption; the price is that inhibition is
  not covered. The limit may explode (infinitely many points in a bounded interval); whether it
  does is a probabilistic question, answered in
  `StatLean/TimeSeries/PointProcess/Hawkes/Existence.lean`.
* *Strict inequality.* The points with `0 ≤ z < λ(t)` are retained (see
  `StatLean/TimeSeries/PointProcess/Poisson/Embedding.lean`), so that the region under the
  limit intensity is the union of the regions under the `λₙ`, and the limit is an exact
  solution.

**Bibliographic comments.** The representation of a point process with a given intensity as
the points of a planar Poisson process under the intensity curve is due to B. Grigelionis, *On
the representation of integer-valued random measures by means of stochastic integrals with
respect to a Poisson measure*, Litovsk. Mat. Sb. 11 (1971). Point processes whose intensity is a
function of a linear functional of the past go back to J. Kerstan, *Teilprozesse Poissonscher
Prozesse*, Trans. Third Prague Conf. (1964); the embedding was used for non-linear Hawkes
processes by P. Brémaud and L. Massoulié, *Stability of nonlinear Hawkes processes*,
Ann. Probab. 24 (1996).
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

/-- One step of the Picard iteration for the embedding equation (Brémaud (12.64)): the points of
`Φ` in `(0, ∞) × ℝ` under the graph of the intensity `φ(ν + h ⋆ N)` computed from the
configuration `N`. -/
noncomputable def hawkesStep (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ))
    (N : Measure ℝ) : Measure ℝ :=
  (embed Φ (nonlinearHawkesIntensity φ ν h N)).restrict (Ioi 0)

/-- The **Picard iterates** for the embedding equation (Brémaud, proof of Theorem 12.6.9, Step 1):
`N₀ = 0` and `N_{n+1}` consists of the points of `Φ` under the graph of the intensity computed
from `Nₙ`. -/
noncomputable def hawkesIterate (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => hawkesStep φ ν h Φ (hawkesIterate φ ν h Φ n)

/-- The supremum over `n` of the intensities computed from the Picard iterates. It is the
intensity of the limit, `hawkesLimitIntensity_eq`. -/
noncomputable def hawkesLimitIntensity (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ n, nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n) t

/-- The **Hawkes configuration driven by `Φ`**: the points of `Φ` in `(0, ∞) × ℝ` under the
graph of the limit intensity. It is the limit of the Picard iterates and the smallest solution
of the embedding equation (12.64). The value is meaningful for a monotone `φ`; it may have
infinitely many points in a bounded interval. -/
noncomputable def hawkesSolution (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    Measure ℝ :=
  (embed Φ (hawkesLimitIntensity φ ν h Φ)).restrict (Ioi 0)

/-- The **`n`-th generation** of the Hawkes configuration driven by `Φ`: the points picked up
at step `n + 1` of the Picard iteration and not before. Generation `0` consists of the points
under the graph of `φ ∘ ν` (the immigrants); in the linear case generation `n + 1` consists of
the points in the strip of height `∫ h(t - s) Gₙ(ds)` above the previous intensity, where `Gₙ`
is generation `n` (the children of generation `n`; Brémaud Definition 12.1.2). -/
noncomputable def hawkesGeneration (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ))
    (n : ℕ) : Measure ℝ :=
  ((Φ.restrict (disjointed (fun k =>
    underGraph (nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ k))) n)).map
      Prod.fst).restrict (Ioi 0)

variable {φ φ' : ℝ≥0∞ → ℝ≥0∞} {ν ν' h h' : ℝ → ℝ≥0∞} {Φ Φ' : Measure (ℝ × ℝ)}
  {N N' : Measure ℝ}

/-! ### The Picard iteration -/

@[simp] lemma hawkesIterate_zero (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    hawkesIterate φ ν h Φ 0 = 0 := rfl

lemma hawkesIterate_succ (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) (n : ℕ) :
    hawkesIterate φ ν h Φ (n + 1) = hawkesStep φ ν h Φ (hawkesIterate φ ν h Φ n) := rfl

instance sFinite_hawkesStep [SFinite Φ] : SFinite (hawkesStep φ ν h Φ N) := by
  unfold hawkesStep
  infer_instance

instance sFinite_hawkesIterate [SFinite Φ] (n : ℕ) : SFinite (hawkesIterate φ ν h Φ n) := by
  cases n with
  | zero => rw [hawkesIterate_zero]; infer_instance
  | succ n => rw [hawkesIterate_succ]; infer_instance

instance sFinite_hawkesSolution [SFinite Φ] : SFinite (hawkesSolution φ ν h Φ) := by
  unfold hawkesSolution
  infer_instance

/-- The Picard step is monotone in the configuration. -/
lemma hawkesStep_mono (hφ : Monotone φ) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ))
    (hle : N ≤ N') : hawkesStep φ ν h Φ N ≤ hawkesStep φ ν h Φ N' := by
  have hfg : nonlinearHawkesIntensity φ ν h N ≤ nonlinearHawkesIntensity φ ν h N' := by
    intro t
    exact hφ (hawkesIntensity_mono ν h hle t)
  unfold hawkesStep
  exact Measure.restrict_mono_measure (embed_mono Φ hfg) _

/-- The Picard iterates are non-decreasing. -/
theorem monotone_hawkesIterate
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    Monotone (hawkesIterate φ ν h Φ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => rw [hawkesIterate_zero]; exact Measure.zero_le _
  | succ n ih => exact hawkesStep_mono hφ ν h Φ ih

/-- The intensities computed from the Picard iterates are non-decreasing. -/
private lemma monotone_nonlinearHawkesIntensity_hawkesIterate (hφ : Monotone φ)
    (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    Monotone fun n => nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n) := by
  intro m n hmn t
  exact hφ (hawkesIntensity_mono ν h (monotone_hawkesIterate hφ ν h Φ hmn) t)

lemma hawkesIterate_le_hawkesSolution (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Measure (ℝ × ℝ)) (n : ℕ) : hawkesIterate φ ν h Φ n ≤ hawkesSolution φ ν h Φ := by
  cases n with
  | zero => rw [hawkesIterate_zero]; exact Measure.zero_le _
  | succ n =>
    have hfg : nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n) ≤
        hawkesLimitIntensity φ ν h Φ := by
      intro t
      exact le_iSup (fun k => nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ k) t) n
    rw [hawkesIterate_succ]
    unfold hawkesStep hawkesSolution
    exact Measure.restrict_mono_measure (embed_mono Φ hfg) _

/-- A measure restricted to `(0, ∞)` has no mass on `(-∞, 0]`. -/
private lemma restrict_Ioi_apply_Iic_zero (μ : Measure ℝ) : μ.restrict (Ioi 0) (Iic 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iic,
    Set.disjoint_iff_inter_eq_empty.1 (Iic_disjoint_Ioi le_rfl), measure_empty]

/-- There is no point in `(-∞, 0]`. -/
@[simp] lemma hawkesSolution_apply_Iic_zero (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Measure (ℝ × ℝ)) : hawkesSolution φ ν h Φ (Iic 0) = 0 :=
  restrict_Ioi_apply_Iic_zero _

@[simp] lemma hawkesIterate_apply_Iic_zero (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (Φ : Measure (ℝ × ℝ)) (n : ℕ) : hawkesIterate φ ν h Φ n (Iic 0) = 0 := by
  cases n with
  | zero => simp
  | succ n => exact restrict_Ioi_apply_Iic_zero _

/-- The points of the Hawkes configuration are first coordinates of points of `Φ`. -/
lemma hawkesSolution_le_map_fst (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    hawkesSolution φ ν h Φ ≤ Φ.map Prod.fst := by
  unfold hawkesSolution embed
  exact Measure.restrict_le_self.trans (Measure.map_mono Measure.restrict_le_self measurable_fst)

@[simp] lemma hawkesSolution_zero (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞) :
    hawkesSolution φ ν h 0 = 0 := by
  unfold hawkesSolution
  rw [embed_zero_left, Measure.restrict_zero]

/-- The Hawkes configuration driven by a counting measure is a counting measure. -/
lemma isCountingMeasure_hawkesSolution (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (hΦ : IsCountingMeasure Φ) : IsCountingMeasure (hawkesSolution φ ν h Φ) :=
  (isCountingMeasure_embed hΦ _).restrict _

lemma isCountingMeasure_hawkesIterate (φ : ℝ≥0∞ → ℝ≥0∞) (ν h : ℝ → ℝ≥0∞)
    (hΦ : IsCountingMeasure Φ) (n : ℕ) : IsCountingMeasure (hawkesIterate φ ν h Φ n) := by
  cases n with
  | zero => rw [hawkesIterate_zero]; exact isCountingMeasure_zero
  | succ n => exact (isCountingMeasure_embed hΦ _).restrict _

/-- The intensities computed from the Picard iterates are measurable functions of time. -/
lemma measurable_nonlinearHawkesIntensity_hawkesIterate (hφ : Monotone φ) (hν : Measurable ν)
    (hh : Measurable h) (Φ : Measure (ℝ × ℝ)) [SFinite Φ] (n : ℕ) :
    Measurable (nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n)) :=
  measurable_nonlinearHawkesIntensity hφ.measurable hν hh _

lemma measurable_hawkesLimitIntensity (hφ : Monotone φ) (hν : Measurable ν) (hh : Measurable h)
    (Φ : Measure (ℝ × ℝ)) [SFinite Φ] : Measurable (hawkesLimitIntensity φ ν h Φ) := by
  change Measurable fun t => ⨆ n, nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n) t
  exact Measurable.iSup fun n => measurable_nonlinearHawkesIntensity_hawkesIterate hφ hν hh Φ n

/-- An integral against a measure embedded under a curve and restricted to `(0, ∞)`, as an
integral against the driving measure over the region under the curve. -/
private lemma lintegral_embed_restrict_Ioi {f u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ t, u t ∂((embed Φ f).restrict (Ioi 0)) =
      ∫⁻ p in underGraph f, (Ioi (0 : ℝ)).indicator u p.1 ∂Φ := by
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_embed (hu.indicator measurableSet_Ioi)]

/-! ### The limit solves the embedding equation -/

/-- The Picard iterates increase to the Hawkes configuration. -/
theorem hawkesSolution_apply
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ) {B : Set ℝ}
    -- LEAN-ONLY: `B` is measurable
    (hB : MeasurableSet B) :
    hawkesSolution φ ν h Φ B = ⨆ n, hawkesIterate φ ν h Φ n B := by
  have hmono := monotone_nonlinearHawkesIntensity_hawkesIterate hφ ν h Φ
  have h1 : hawkesSolution φ ν h Φ B = ⨆ n, hawkesIterate φ ν h Φ (n + 1) B := by
    unfold hawkesSolution
    rw [Measure.restrict_apply hB]
    change embed Φ (fun t => ⨆ n, nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n) t)
      (B ∩ Ioi 0) = _
    rw [embed_iSup_apply hmono (hB.inter measurableSet_Ioi)]
    refine iSup_congr fun n => ?_
    rw [hawkesIterate_succ, hawkesStep, Measure.restrict_apply hB]
  rw [h1]
  exact Monotone.iSup_nat_add (f := fun n => hawkesIterate φ ν h Φ n B)
    (fun m n hmn => Measure.le_iff'.1 (monotone_hawkesIterate hφ ν h Φ hmn) B) 1

/-- Integrals against the Hawkes configuration are the suprema of the integrals against the
Picard iterates. -/
theorem lintegral_hawkesSolution
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ) {u : ℝ → ℝ≥0∞}
    -- LEAN-ONLY: `u` is measurable
    (hu : Measurable u) :
    ∫⁻ t, u t ∂(hawkesSolution φ ν h Φ) = ⨆ n, ∫⁻ t, u t ∂(hawkesIterate φ ν h Φ n) := by
  have hmono := monotone_nonlinearHawkesIntensity_hawkesIterate hφ ν h Φ
  have h1 : ∫⁻ t, u t ∂(hawkesSolution φ ν h Φ) =
      ⨆ n, ∫⁻ t, u t ∂(hawkesIterate φ ν h Φ (n + 1)) := by
    have hL : underGraph (hawkesLimitIntensity φ ν h Φ) =
        ⋃ n, underGraph (nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n)) :=
      underGraph_iSup fun n => nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n)
    unfold hawkesSolution
    rw [lintegral_embed_restrict_Ioi hu, hL,
      setLIntegral_iUnion_of_directed _
        (directed_of_isDirected_le fun i j hij => underGraph_mono (hmono hij))]
    refine iSup_congr fun n => ?_
    rw [hawkesIterate_succ, hawkesStep, lintegral_embed_restrict_Ioi hu]
  rw [h1]
  exact Monotone.iSup_nat_add (f := fun n => ∫⁻ t, u t ∂(hawkesIterate φ ν h Φ n))
    (fun m n hmn => lintegral_mono' (monotone_hawkesIterate hφ ν h Φ hmn) le_rfl) 1

/-- The limit of the intensities of the Picard iterates is the intensity of the limit. -/
theorem hawkesLimitIntensity_eq
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h) (t : ℝ) :
    hawkesLimitIntensity φ ν h Φ t =
      nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h Φ) t := by
  have hmono : Monotone fun n => hawkesIntensity ν h (hawkesIterate φ ν h Φ n) t :=
    fun m n hmn => hawkesIntensity_mono ν h (monotone_hawkesIterate hφ ν h Φ hmn) t
  have hk : Measurable fun s => h (t - s) := hh.comp (measurable_const.sub measurable_id)
  have hsup : hawkesIntensity ν h (hawkesSolution φ ν h Φ) t =
      ⨆ n, hawkesIntensity ν h (hawkesIterate φ ν h Φ n) t := by
    unfold hawkesIntensity
    rw [← lintegral_indicator measurableSet_Iio,
      lintegral_hawkesSolution hφ (hk.indicator measurableSet_Iio), ENNReal.add_iSup]
    refine iSup_congr fun n => ?_
    rw [lintegral_indicator measurableSet_Iio]
  unfold hawkesLimitIntensity nonlinearHawkesIntensity
  rw [hsup]
  exact (hφc _ hmono).symm

/-- **The embedding equation** (Brémaud (12.64), in the transient form of Example 12.6.10). The
Hawkes configuration driven by `Φ` consists of the points of `Φ` in `(0, ∞) × ℝ` under the
graph of its own intensity:
`N(dt) = Φ(dt × [0, λ(t)))` with `λ(t) = φ(ν(t) + ∫_{(-∞, t)} h(t - s) N(ds))`. -/
theorem hawkesSolution_eq_hawkesStep
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `φ` is continuous along increasing sequences; Br Ex 12.6.10 (`φ` Lipschitz)
    (hφc : ∀ x : ℕ → ℝ≥0∞, Monotone x → φ (⨆ n, x n) = ⨆ n, φ (x n))
    -- USER-INPUT: the fertility rate is measurable; Br §12.2
    (hh : Measurable h) :
    hawkesSolution φ ν h Φ = hawkesStep φ ν h Φ (hawkesSolution φ ν h Φ) := by
  have hfun : hawkesLimitIntensity φ ν h Φ =
      nonlinearHawkesIntensity φ ν h (hawkesSolution φ ν h Φ) :=
    funext fun t => hawkesLimitIntensity_eq hφ hφc hh t
  exact congrArg (fun f => (embed Φ f).restrict (Ioi 0)) hfun

/-- **Minimality.** The Hawkes configuration driven by `Φ` lies below every super-solution of
the embedding equation, in particular below every solution. -/
theorem hawkesSolution_le_of_hawkesStep_le
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: `N` is a super-solution of the embedding equation; Br (12.64)
    (hN : hawkesStep φ ν h Φ N ≤ N) :
    hawkesSolution φ ν h Φ ≤ N := by
  have hiter : ∀ n, hawkesIterate φ ν h Φ n ≤ N := by
    intro n
    induction n with
    | zero => rw [hawkesIterate_zero]; exact Measure.zero_le _
    | succ n ih => exact (hawkesStep_mono hφ ν h Φ ih).trans hN
  refine Measure.le_iff.2 fun B hB => ?_
  rw [hawkesSolution_apply hφ hB]
  exact iSup_le fun n => Measure.le_iff'.1 (hiter n) B

/-! ### Generations -/

/-- For an increasing sequence of measurable regions, the projection of the restriction to the
`(n + 1)`-st region is that for the `n`-th region plus that for the `(n + 1)`-st disjointed
region. -/
private lemma map_fst_restrict_succ_eq_add (Φ : Measure (ℝ × ℝ)) {R : ℕ → Set (ℝ × ℝ)}
    (hR : Monotone R) (hm : ∀ k, MeasurableSet (R k)) (n : ℕ) :
    (Φ.restrict (R (n + 1))).map Prod.fst =
      (Φ.restrict (R n)).map Prod.fst + (Φ.restrict (disjointed R (n + 1))).map Prod.fst := by
  have hd : disjointed R (n + 1) = R (n + 1) \ R n := hR.disjointed_succ (not_isMax n)
  have hsup : disjointed R (n + 1) ∪ R n = R (n + 1) := hR.disjointed_succ_sup n
  have hdisj : Disjoint (R n) (disjointed R (n + 1)) := by
    rw [hd]
    exact disjoint_sdiff_right
  have hunion : R (n + 1) = R n ∪ disjointed R (n + 1) := by
    rw [union_comm]
    exact hsup.symm
  calc (Φ.restrict (R (n + 1))).map Prod.fst
      = (Φ.restrict (R n ∪ disjointed R (n + 1))).map Prod.fst := by rw [← hunion]
    _ = _ := by
      rw [Measure.restrict_union hdisj (MeasurableSet.disjointed hm _),
        Measure.map_add _ _ measurable_fst]

/-- Each step of the Picard iteration adds one generation. -/
theorem hawkesIterate_succ_eq_add_hawkesGeneration
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the driving configuration is s-finite (e.g. a counting measure); Br (12.64)
    [SFinite Φ] (n : ℕ) :
    hawkesIterate φ ν h Φ (n + 1) =
      hawkesIterate φ ν h Φ n + hawkesGeneration φ ν h Φ n := by
  cases n with
  | zero =>
    rw [hawkesIterate_zero]
    refine Eq.trans ?_ (zero_add _).symm
    unfold hawkesGeneration
    rw [disjointed_zero]
    rfl
  | succ n =>
    have hR : Monotone fun k =>
        underGraph (nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ k)) :=
      fun i j hij => underGraph_mono (monotone_nonlinearHawkesIntensity_hawkesIterate hφ ν h Φ hij)
    have key := map_fst_restrict_succ_eq_add Φ hR (fun k => measurableSet_underGraph
      (measurable_nonlinearHawkesIntensity_hawkesIterate hφ hν hh Φ k)) n
    exact (congrArg (fun μ : Measure ℝ => μ.restrict (Ioi 0)) key).trans
      (Measure.restrict_add _ _ _)

/-- The `(n + 1)`-st Picard iterate consists of the generations `0, …, n`. -/
theorem hawkesIterate_eq_sum_hawkesGeneration
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the driving configuration is s-finite (e.g. a counting measure); Br (12.64)
    [SFinite Φ] (n : ℕ) :
    hawkesIterate φ ν h Φ n = ∑ k ∈ Finset.range n, hawkesGeneration φ ν h Φ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact hawkesIterate_succ_eq_add_hawkesGeneration hφ hν hh n

/-- **Decomposition into generations** (Brémaud Definition 12.1.2: `N = ∑ₙ Nₙ`). The Hawkes
configuration is the superposition of its generations. -/
theorem hawkesSolution_eq_sum
    -- USER-INPUT: `φ` is non-decreasing; replaces the Lipschitz condition of Br Thm 12.6.9
    (hφ : Monotone φ)
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the driving configuration is s-finite (e.g. a counting measure); Br (12.64)
    [SFinite Φ] :
    hawkesSolution φ ν h Φ = Measure.sum (hawkesGeneration φ ν h Φ) := by
  refine Measure.ext fun B hB => ?_
  rw [hawkesSolution_apply hφ hB, Measure.sum_apply _ hB, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun n => ?_
  rw [hawkesIterate_eq_sum_hawkesGeneration hφ hν hh n, Measure.finsetSum_apply]

/-- **Branching structure of the linear Hawkes configuration** (Brémaud Definition 12.1.2 and
Example 12.1.3). The intensity after `n + 1` steps exceeds the intensity after `n` steps by the
fertility field `t ↦ ∫ h(t - s) Gₙ(ds)` of generation `n`: generation `n + 1` consists of the
points of `Φ` in the strip of that height, i.e. of the children of generation `n`. -/
theorem hawkesIntensity_hawkesIterate_succ
    -- USER-INPUT: the baseline rate and the fertility rate are measurable; Br §12.2
    (hν : Measurable ν) (hh : Measurable h)
    -- USER-INPUT: the driving configuration is s-finite (e.g. a counting measure); Br (12.64)
    [SFinite Φ] (n : ℕ) (t : ℝ) :
    hawkesIntensity ν h (hawkesIterate id ν h Φ (n + 1)) t =
      hawkesIntensity ν h (hawkesIterate id ν h Φ n) t +
        ∫⁻ s in Iio t, h (t - s) ∂(hawkesGeneration id ν h Φ n) := by
  rw [hawkesIterate_succ_eq_add_hawkesGeneration monotone_id hν hh n,
    hawkesIntensity_add_measure]

/-! ### Comparison -/

/-- **Comparison principle.** If the intensity functional of one dynamics is dominated by that
of another on ordered configurations, and the driving configurations are ordered, then so are
the Hawkes configurations. -/
theorem hawkesSolution_le_of_intensity_le
    -- USER-INPUT: the driving configurations are ordered
    (hΦ : Φ ≤ Φ')
    -- USER-INPUT: the intensity functionals are ordered on ordered configurations
    (hle : ∀ N N' : Measure ℝ, N ≤ N' → ∀ t,
      nonlinearHawkesIntensity φ ν h N t ≤ nonlinearHawkesIntensity φ' ν' h' N' t) :
    hawkesSolution φ ν h Φ ≤ hawkesSolution φ' ν' h' Φ' := by
  have hiter : ∀ n, hawkesIterate φ ν h Φ n ≤ hawkesIterate φ' ν' h' Φ' n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hfg : nonlinearHawkesIntensity φ ν h (hawkesIterate φ ν h Φ n) ≤
          nonlinearHawkesIntensity φ' ν' h' (hawkesIterate φ' ν' h' Φ' n) := hle _ _ ih
      rw [hawkesIterate_succ, hawkesIterate_succ]
      unfold hawkesStep
      exact Measure.restrict_mono_measure
        ((embed_mono Φ hfg).trans (embed_mono_left hΦ _)) _
  have hlim : hawkesLimitIntensity φ ν h Φ ≤ hawkesLimitIntensity φ' ν' h' Φ' := by
    intro t
    exact iSup_mono fun n => hle _ _ (hiter n) t
  unfold hawkesSolution
  exact Measure.restrict_mono_measure ((embed_mono Φ hlim).trans (embed_mono_left hΦ _)) _

/-- The Hawkes configuration is non-decreasing in `φ`, in the baseline rate, in the fertility
rate and in the driving configuration. -/
theorem hawkesSolution_mono
    -- USER-INPUT: the larger `φ'` is non-decreasing
    (hφ' : Monotone φ')
    -- USER-INPUT: the parameters and the driving configurations are ordered
    (hφ : φ ≤ φ') (hν : ν ≤ ν') (hh : h ≤ h') (hΦ : Φ ≤ Φ') :
    hawkesSolution φ ν h Φ ≤ hawkesSolution φ' ν' h' Φ' := by
  refine hawkesSolution_le_of_intensity_le hΦ fun N N' hNN t => ?_
  unfold nonlinearHawkesIntensity
  exact (hφ _).trans (hφ' ((hawkesIntensity_mono_left hν hh N t).trans
    (hawkesIntensity_mono ν' h' hNN t)))

/-- **Domination by a linear Hawkes process.** If `φ(x) ≤ a + L x` (for instance if `φ` is
`L`-Lipschitz with `φ(0) = a`, as in Brémaud Theorem 12.6.9), the non-linear Hawkes
configuration with data `(φ, ν, h)` lies below the linear one with baseline rate `a + L ν` and
fertility rate `L h`, driven by the same `Φ`. -/
theorem hawkesSolution_le_of_le_add_mul {a L : ℝ≥0∞}
    -- USER-INPUT: `φ` grows at most linearly; Br Ex 12.6.10 (`φ` is `α`-Lipschitz)
    (hφ : ∀ x, φ x ≤ a + L * x) (ν h : ℝ → ℝ≥0∞) (Φ : Measure (ℝ × ℝ)) :
    hawkesSolution φ ν h Φ ≤
      hawkesSolution id (fun t => a + L * ν t) (fun u => L * h u) Φ := by
  refine hawkesSolution_le_of_intensity_le le_rfl fun N N' hNN t => ?_
  rw [nonlinearHawkesIntensity_id]
  refine le_trans ?_ (hawkesIntensity_mono _ _ hNN t)
  unfold nonlinearHawkesIntensity hawkesIntensity
  calc φ (ν t + ∫⁻ s in Iio t, h (t - s) ∂N)
      ≤ a + L * (ν t + ∫⁻ s in Iio t, h (t - s) ∂N) := hφ _
    _ = a + L * ν t + L * ∫⁻ s in Iio t, h (t - s) ∂N := by rw [mul_add, add_assoc]
    _ ≤ a + L * ν t + ∫⁻ s in Iio t, L * h (t - s) ∂N :=
      add_le_add le_rfl (lintegral_const_mul_le _ _)

end StatLean.TimeSeries.PointProcess
