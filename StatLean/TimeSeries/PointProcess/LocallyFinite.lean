import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import StatLean.TimeSeries.PointProcess.LaplaceFunctional

/-!
# Locally finite point processes on metric spaces

On a metric space `X`, a measure is *locally finite* in the sense of Last–Penrose if it is
finite on every bounded measurable set (Definition 2.11), and a point process `η` is locally
finite if `P(η(B) < ∞) = 1` for every bounded measurable `B` (Definition 2.13). This file
contains these definitions and their basic properties, and **Last–Penrose Proposition 2.12**:
the distribution of a point process on a metric space is determined by the distributions of
the integrals `∫ u dη` over measurable `u ≥ 0` with bounded support `{u > 0}`.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §2.4, Definitions 2.11 and 2.13,
Proposition 2.12. (`LP §2.4 Def 2.11, Prop 2.12, Def 2.13`.)

**Proof formalization notes.**
* The book's "locally finite" (finite on bounded sets) is not Mathlib's
  `MeasureTheory.IsLocallyFiniteMeasure` (every point has a neighbourhood of finite measure);
  the two notions agree in proper metric spaces. To avoid confusion the predicate on measures
  is called `IsBoundedlyFinite`.
* Boundedness is `Bornology.IsBounded`; in a metric space this is the book's "empty or of
  finite diameter". The definitions only need a bornology on `X`; the results are stated for
  a pseudo-metric space in which open sets are measurable.
-/

open MeasureTheory ProbabilityTheory ENNReal Bornology

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω Ω' X : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mX : MeasurableSpace X}

/-- A measure on `X` is **boundedly finite** — "locally finite" in Last–Penrose
Definition 2.11 — if it is finite on every bounded measurable set. -/
def IsBoundedlyFinite [Bornology X] (μ : Measure X) : Prop :=
  ∀ B : Set X, MeasurableSet B → IsBounded B → μ B < ∞

/-- A random measure `η` is a **locally finite point process** (Last–Penrose Definition 2.13)
if `P(η(B) < ∞) = 1` for every bounded measurable set `B`. -/
def IsLocallyFinite [Bornology X] (η : Ω → Measure X) (P : Measure Ω) : Prop :=
  ∀ B : Set X, MeasurableSet B → IsBounded B → ∀ᵐ ω ∂P, η ω B < ∞

section Metric

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

/-- A measure is boundedly finite iff it is finite on the closed balls `B(x₀, n)`, `n ∈ ℕ`,
around a fixed point (Last–Penrose §2.4). -/
lemma isBoundedlyFinite_iff_forall_closedBall {μ : Measure X} (x₀ : X) :
    IsBoundedlyFinite μ ↔ ∀ n : ℕ, μ (Metric.closedBall x₀ n) < ∞ := by
  constructor
  · intro h n
    exact h _ Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
  · intro h B _ hBb
    obtain ⟨r, hr⟩ := hBb.subset_closedBall x₀
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (h n)

/-- Any boundedly finite measure is σ-finite (Last–Penrose §2.4). -/
lemma IsBoundedlyFinite.sigmaFinite {μ : Measure X} (hμ : IsBoundedlyFinite μ) :
    SigmaFinite μ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty μ]
    infer_instance
  · exact ⟨⟨⟨fun n => Metric.closedBall x₀ n, fun _ => trivial,
      fun n => (isBoundedlyFinite_iff_forall_closedBall x₀).1 hμ n,
      Metric.iUnion_closedBall_nat x₀⟩⟩⟩

/-- The set `N_l(X)` of boundedly finite measures is measurable (Last–Penrose §2.4). -/
lemma measurableSet_setOf_isBoundedlyFinite :
    MeasurableSet {μ : Measure X | IsBoundedlyFinite μ} := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : {μ : Measure X | IsBoundedlyFinite μ} = Set.univ := by
      refine Set.eq_univ_of_forall fun μ => ?_
      change IsBoundedlyFinite μ
      intro B _ _
      rw [Set.eq_empty_of_isEmpty B, measure_empty]
      exact ENNReal.zero_lt_top
    rw [this]
    exact MeasurableSet.univ
  · have : {μ : Measure X | IsBoundedlyFinite μ} =
        ⋂ n : ℕ, {μ : Measure X | μ (Metric.closedBall x₀ n) < ∞} := by
      ext μ
      rw [Set.mem_iInter]
      exact isBoundedlyFinite_iff_forall_closedBall x₀
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_lt
      (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet) measurable_const

/-- A random measure is a locally finite point process iff almost every realisation is
boundedly finite. -/
lemma isLocallyFinite_iff_ae_isBoundedlyFinite {η : Ω → Measure X} {P : Measure Ω} :
    IsLocallyFinite η P ↔ ∀ᵐ ω ∂P, IsBoundedlyFinite (η ω) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hall : ∀ μ : Measure X, IsBoundedlyFinite μ := fun μ B _ _ => by
      rw [Set.eq_empty_of_isEmpty B, measure_empty]
      exact ENNReal.zero_lt_top
    exact ⟨fun _ => ae_of_all _ fun ω => hall _,
      fun _ B hB hBb => ae_of_all _ fun ω => hall _ B hB hBb⟩
  · constructor
    · intro h
      have : ∀ᵐ ω ∂P, ∀ n : ℕ, η ω (Metric.closedBall x₀ n) < ∞ := ae_all_iff.2 fun n =>
        h _ Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
      exact this.mono fun ω hω => (isBoundedlyFinite_iff_forall_closedBall x₀).2 hω
    · intro h B hB hBb
      exact h.mono fun ω hω => hω B hB hBb

/-- A locally finite point process can be modified on a null set so that every realisation is
boundedly finite (Last–Penrose, the remark after Definition 2.13). -/
theorem IsPointProcess.exists_isBoundedlyFinite_ae_eq {η : Ω → Measure X} {P : Measure Ω}
    -- USER-INPUT: `η` is a locally finite point process; LP Def 2.13
    (hη : IsPointProcess η) (h : IsLocallyFinite η P) :
    ∃ η' : Ω → Measure X, IsPointProcess η' ∧ (∀ ω, IsBoundedlyFinite (η' ω)) ∧
      ∀ᵐ ω ∂P, η' ω = η ω := by
  classical
  have hA : MeasurableSet {ω | IsBoundedlyFinite (η ω)} :=
    hη.measurable measurableSet_setOf_isBoundedlyFinite
  refine ⟨fun ω => if IsBoundedlyFinite (η ω) then η ω else 0, ?_, ?_, ?_⟩
  · refine ⟨Measurable.ite hA hη.measurable measurable_const, fun ω => ?_⟩
    split_ifs
    · exact hη.isCountingMeasure ω
    · exact isCountingMeasure_zero
  · intro ω
    dsimp only
    split_ifs with hω
    · exact hω
    · exact fun B _ _ => by simp
  · filter_upwards [isLocallyFinite_iff_ae_isBoundedlyFinite.1 h] with ω hω
    simp only [hω, ↓reduceIte]

/-- Proof of the Laplace-functional form of Proposition 2.12 (stated below as
`map_eq_map_of_forall_laplaceFunctional_isBounded_support`); placed first so that the
distributional form can use it. -/
private lemma map_eq_map_of_laplaceFunctional_aux {η : Ω → Measure X}
    {P : Measure Ω} {η' : Ω' → Measure X} {P' : Measure Ω'} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] (hη : Measurable η) (hη' : Measurable η')
    (h : ∀ u : X → ℝ≥0∞, Measurable u → IsBounded {a | u a ≠ 0} →
      laplaceFunctional η P u = laplaceFunctional η' P' u) :
    P.map η = P'.map η' := by
  rw [map_eq_map_iff_laplaceFunctional hη hη']
  intro u hu
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact h u hu (Bornology.isBounded_empty.subset fun a _ => isEmptyElim a)
  · let v : ℕ → X → ℝ≥0∞ := fun n => (Metric.closedBall x₀ n).indicator u
    have hv : ∀ n, Measurable (v n) := fun n =>
      hu.indicator Metric.isClosed_closedBall.measurableSet
    have hmono : Monotone v := fun m n hmn =>
      Set.indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) (fun _ => zero_le)
    have hsup : (fun x => ⨆ n, v n x) = u := by
      funext x
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
      refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ x) ?_
      exact le_iSup_of_le n (Set.indicator_of_mem (Metric.mem_closedBall.2 hn) u).ge
    have hbd : ∀ n, IsBounded {a | v n a ≠ 0} := fun n =>
      Metric.isBounded_closedBall.subset fun a ha => by
        have ha' : v n a ≠ 0 := ha
        by_contra hna
        exact ha' (Set.indicator_of_notMem hna u)
    have heq : (fun n => laplaceFunctional η P (v n)) =
        fun n => laplaceFunctional η' P' (v n) :=
      funext fun n => h _ (hv n) (hbd n)
    have h1 := tendsto_laplaceFunctional_of_monotone (P := P) hη.aemeasurable hv hmono
    have h2 := tendsto_laplaceFunctional_of_monotone (P := P') hη'.aemeasurable hv hmono
    rw [hsup] at h1 h2
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

/-- **Last–Penrose Proposition 2.12.** Let `η` and `η'` be point processes on a metric space.
If `∫ u dη` and `∫ u dη'` have the same distribution for every measurable `u ≥ 0` such that
`{u > 0}` is bounded, then `η` and `η'` have the same distribution. -/
theorem map_eq_map_of_forall_isBounded_support {η : Ω → Measure X} {P : Measure Ω}
    {η' : Ω' → Measure X} {P' : Measure Ω'}
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η`, `η'` are random measures (in particular: point processes); LP Prop 2.12
    (hη : Measurable η) (hη' : Measurable η')
    -- USER-INPUT: equality in distribution of `∫ u dη` and `∫ u dη'`, `{u > 0}` bounded
    (h : ∀ u : X → ℝ≥0∞, Measurable u → IsBounded {a | u a ≠ 0} →
      P.map (fun ω => ∫⁻ a, u a ∂(η ω)) = P'.map (fun ω' => ∫⁻ a, u a ∂(η' ω'))) :
    P.map η = P'.map η' := by
  refine map_eq_map_of_laplaceFunctional_aux hη hη' fun u hu hb => ?_
  have hm : Measurable fun ω => ∫⁻ a, u a ∂(η ω) := (Measure.measurable_lintegral hu).comp hη
  have hm' : Measurable fun ω' => ∫⁻ a, u a ∂(η' ω') :=
    (Measure.measurable_lintegral hu).comp hη'
  have e1 : laplaceFunctional η P u =
      ∫⁻ t, expNeg t ∂(P.map fun ω => ∫⁻ a, u a ∂(η ω)) :=
    (lintegral_map measurable_expNeg hm).symm
  have e2 : laplaceFunctional η' P' u =
      ∫⁻ t, expNeg t ∂(P'.map fun ω' => ∫⁻ a, u a ∂(η' ω')) :=
    (lintegral_map measurable_expNeg hm').symm
  rw [e1, e2, h u hu hb]

/-- The Laplace-functional form of Proposition 2.12: equality of the Laplace functionals on
functions with bounded support implies equality in distribution. -/
theorem map_eq_map_of_forall_laplaceFunctional_isBounded_support {η : Ω → Measure X}
    {P : Measure Ω} {η' : Ω' → Measure X} {P' : Measure Ω'}
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η`, `η'` are random measures (in particular: point processes); LP Prop 2.12
    (hη : Measurable η) (hη' : Measurable η')
    -- USER-INPUT: equal Laplace functionals at every `u` with `{u > 0}` bounded; LP Prop 2.12
    (h : ∀ u : X → ℝ≥0∞, Measurable u → IsBounded {a | u a ≠ 0} →
      laplaceFunctional η P u = laplaceFunctional η' P' u) :
    P.map η = P'.map η' := by
  exact map_eq_map_of_laplaceFunctional_aux hη hη' h

end Metric

end StatLean.TimeSeries.PointProcess
