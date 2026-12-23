import StatLean.TimeSeries.PointProcess.ForMathlib.MeasureCutoff
import StatLean.TimeSeries.PointProcess.Poisson.Mecke

/-!
# Simple point processes

A counting measure is **simple** if no point has multiplicity greater than one,
`μ({a}) ≤ 1` for every `a` (Brémaud Definition 1.1.4). This file defines the notion and proves
that a Poisson process with a σ-finite intensity measure `Λ` is almost surely simple if and only
if `Λ` is diffuse, i.e. `Λ({a}) = 0` for every `a`
(`IsPoissonProcess.ae_isSimple_iff`).

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §1.1, Definition 1.1.4; §1.2,
Theorems 1.2.4 and 1.2.5. G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS
Textbooks 7, Cambridge University Press, 2018: §6.2, Proposition 6.9. (`Br §1.1`, `Br §1.2`,
`LP §6.2`.)

**Proof formalization notes.**
* The book characterises simplicity of a second-order point process by the vanishing of the
  second factorial moment measure on the diagonal (Theorem 1.2.5). For a Poisson process the
  same computation is one application of the Mecke equation: with
  `f(x, μ) = 1{μ({x}) ≥ 2}`,
  `E ∫ f(x, η) η(dx) = ∫ P(η({x}) + 1 ≥ 2) Λ(dx) = ∫ P(η({x}) ≥ 1) Λ(dx) = 0` when `Λ` is
  diffuse, since `E η({x}) = Λ({x}) = 0`.
* The function `(x, μ) ↦ μ({x})` is jointly measurable on the measures that are finite on the
  sets of a covering sequence, by `Measure.measurable_cutoff_apply_prodMk` applied to the
  diagonal; this is why the diagonal of `X × X` is assumed measurable (`MeasurableEq X`) and
  `Λ` σ-finite.
* Conversely, if `Λ({a}) > 0` then `η({a})` is Poisson with a positive parameter and takes a
  value `≥ 2` with positive probability.
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}

/-- A measure `μ` on `X` is **simple** (Brémaud Definition 1.1.4) if `μ({a}) ≤ 1` for every
point `a`; for a counting measure on a space with measurable singletons this says that
`μ({a})` is `0` or `1`, i.e. that the points of `μ` are pairwise distinct. -/
def IsSimple (μ : Measure X) : Prop :=
  ∀ a : X, μ {a} ≤ 1

section Deterministic

variable {μ ν : Measure X}

lemma isSimple_zero : IsSimple (0 : Measure X) := by
  intro a
  simp

lemma isSimple_dirac (a : X) : IsSimple (Measure.dirac a) := by
  intro b
  exact prob_le_one

lemma IsSimple.mono (hν : IsSimple ν) (hle : μ ≤ ν) : IsSimple μ := by
  intro a
  exact (Measure.le_iff'.1 hle {a}).trans (hν a)

lemma IsSimple.restrict (hμ : IsSimple μ) (B : Set X) : IsSimple (μ.restrict B) := by
  exact hμ.mono Measure.restrict_le_self

/-- A simple counting measure gives mass `0` or `1` to every point. -/
lemma IsSimple.apply_singleton_eq_zero_or_one [MeasurableSingletonClass X] (hμ : IsSimple μ)
    (hc : IsCountingMeasure μ) (a : X) : μ {a} = 0 ∨ μ {a} = 1 := by
  rcases hc.apply_eq_top_or_natCast (measurableSet_singleton a) with h | ⟨n, hn⟩
  · have h1 := hμ a
    rw [h] at h1
    exact absurd h1 (by simp)
  · have h1 := hμ a
    rw [hn] at h1
    have h2 : n ≤ 1 := by exact_mod_cast h1
    rw [hn]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact Or.inl Nat.cast_zero
    · exact Or.inr Nat.cast_one

/-- The counting measure `∑_{n < k} δ_{x n}` is simple iff the points `x n`, `n < k`, are
pairwise distinct. -/
theorem isSimple_sumDirac_iff
    -- LEAN-ONLY: singletons are measurable; true in every Borel space of the book (Br §1.1)
    [MeasurableSingletonClass X] {k : ℕ∞} {x : ℕ → X} :
    IsSimple (sumDirac k x) ↔
      ∀ m n : ℕ, (m : ℕ∞) < k → (n : ℕ∞) < k → x m = x n → m = n := by
  constructor
  · intro h m n hm hn hxy
    by_contra hmn
    have h1 := h (x m)
    rw [sumDirac_apply k x (measurableSet_singleton (x m))] at h1
    have h2 := (ENNReal.sum_le_tsum (f := fun i : ℕ => if (i : ℕ∞) < k then
      ({x m} : Set X).indicator (1 : X → ℝ≥0∞) (x i) else 0) {m, n}).trans h1
    rw [Finset.sum_pair hmn] at h2
    simp only [hm, hn, ite_true, ← hxy, Set.indicator_of_mem (Set.mem_singleton (x m)),
      Pi.one_apply, one_add_one_eq_two] at h2
    exact absurd h2 (not_le.2 ENNReal.one_lt_two)
  · intro h a
    rw [sumDirac_apply k x (measurableSet_singleton a)]
    by_cases hex : ∃ n : ℕ, (n : ℕ∞) < k ∧ x n = a
    · obtain ⟨n₀, hn₀, rfl⟩ := hex
      rw [tsum_eq_single n₀]
      · simp [hn₀]
      · intro n hn
        by_cases hnk : (n : ℕ∞) < k
        · have hne : x n ≠ x n₀ := fun hx => hn (h n n₀ hnk hn₀ hx)
          simp [hnk, hne]
        · simp [hnk]
    · have h0 : ∀ n : ℕ, (if (n : ℕ∞) < k then
          ({a} : Set X).indicator (1 : X → ℝ≥0∞) (x n) else 0) = 0 := by
        intro n
        by_cases hnk : (n : ℕ∞) < k
        · have hne : x n ≠ a := fun hx => hex ⟨n, hnk, hx⟩
          simp [hnk, hne]
        · simp [hnk]
      simp [h0]

end Deterministic

section Poisson

variable {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}

/-- **A Poisson process with a diffuse intensity measure is simple** (Last–Penrose
Proposition 6.9; Brémaud Theorem 1.2.5 for the Poisson process). -/
theorem IsPoissonProcess.ae_isSimple
    -- LEAN-ONLY: the diagonal of `X × X` is measurable (e.g. `X` is a separable metric space)
    [MeasurableEq X]
    -- USER-INPUT: the intensity measure is σ-finite; LP Prop 6.9
    [SigmaFinite Λ]
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Prop 6.9
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: `Λ` is diffuse; LP Prop 6.9
    (hΛ : ∀ a : X, Λ {a} = 0) :
    ∀ᵐ ω ∂P, IsSimple (η ω) := by
  have hD : ∀ n, MeasurableSet (spanningSets Λ n) := measurableSet_spanningSets Λ
  have hcov : ⋃ n, spanningSets Λ n = Set.univ := iUnion_spanningSets Λ
  -- the mass of the atom at `x` is jointly measurable in `(x, μ)` after the cutoff
  have hS : MeasurableSet {q : (X × Measure X) × X | q.2 = q.1.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst.fst
  have hpre : ∀ p : X × Measure X,
      Prod.mk p ⁻¹' {q : (X × Measure X) × X | q.2 = q.1.1} = {p.1} := by
    intro p
    ext y
    simp
  have hg : Measurable fun p : X × Measure X =>
      Measure.cutoff (spanningSets Λ) p.2 {p.1} := by
    have h := Measure.measurable_cutoff_apply_prodMk hD hcov
      (κ := fun p : X × Measure X => p.2) measurable_snd hS
    simpa only [hpre] using h
  -- the integrand of the Mecke equation: the indicator of `{(x, μ) | 2 ≤ μ {x}}`
  let f : X × Measure X → ℝ≥0∞ := fun p =>
    (Set.Ici (2 : ℝ≥0∞)).indicator 1 (Measure.cutoff (spanningSets Λ) p.2 {p.1})
  have hind : Measurable ((Set.Ici (2 : ℝ≥0∞)).indicator (1 : ℝ≥0∞ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ici
  have hf : Measurable f := hind.comp hg
  -- the right-hand side of the Mecke equation vanishes because `Λ` is diffuse
  have hrhs : ∀ x, ∫⁻ ω, f (x, η ω + Measure.dirac x) ∂P = 0 := by
    intro x
    have h1 : (fun ω => f (x, η ω + Measure.dirac x)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hη.ae_apply_eq_zero (measurableSet_singleton x) (hΛ x)] with ω hω
      have hle : Measure.cutoff (spanningSets Λ) (η ω + Measure.dirac x) {x} ≤ 1 := by
        calc Measure.cutoff (spanningSets Λ) (η ω + Measure.dirac x) {x}
            ≤ (η ω + Measure.dirac x) {x} :=
              Measure.le_iff'.1 (Measure.cutoff_le _ _) {x}
          _ = 1 := by
              rw [Measure.add_apply, hω, zero_add,
                Measure.dirac_apply_of_mem (Set.mem_singleton x)]
      have hnot : Measure.cutoff (spanningSets Λ) (η ω + Measure.dirac x) {x} ∉
          Set.Ici (2 : ℝ≥0∞) := fun h2 =>
        absurd ((Set.mem_Ici.1 h2).trans hle) (not_le.2 ENNReal.one_lt_two)
      change (Set.Ici (2 : ℝ≥0∞)).indicator 1
        (Measure.cutoff (spanningSets Λ) (η ω + Measure.dirac x) {x}) = 0
      exact Set.indicator_of_notMem hnot _
    rw [lintegral_congr_ae h1, lintegral_zero]
  have hlhs : ∫⁻ ω, ∫⁻ x, f (x, η ω) ∂(η ω) ∂P = 0 := by
    rw [hη.mecke hf]
    simp only [hrhs, lintegral_zero]
  have hae := (lintegral_eq_zero_iff' (hη.aemeasurable_lintegral_prodMk hf)).1 hlhs
  have hfin : ∀ᵐ ω ∂P, ∀ n, η ω (spanningSets Λ n) < ∞ :=
    ae_all_iff.2 fun n => hη.ae_apply_lt_top (hD n) (measure_spanningSets_lt_top Λ n).ne
  filter_upwards [hae, hfin] with ω hω hωfin
  intro a
  by_contra hcon
  rw [not_le] at hcon
  -- the masses of a counting measure are integers: `1 < η ω {a}` gives `2 ≤ η ω {a}`
  have h2le : 2 ≤ η ω {a} := by
    rcases (hη.isPointProcess.isCountingMeasure ω).apply_eq_top_or_natCast
      (measurableSet_singleton a) with h | ⟨n, hn⟩
    · rw [h]
      exact le_top
    · rw [hn] at hcon ⊢
      have hn1 : 1 < n := by exact_mod_cast hcon
      have hn2 : 2 ≤ n := by omega
      exact_mod_cast hn2
  have hcut : Measure.cutoff (spanningSets Λ) (η ω) = η ω :=
    Measure.cutoff_of_forall_lt_top hωfin
  have hfx : Measurable fun x => f (x, η ω) := hf.comp (measurable_id.prodMk measurable_const)
  have h1 : ∀ᵐ x ∂(η ω), f (x, η ω) = 0 := (lintegral_eq_zero_iff hfx).1 hω
  have h3 : f (a, η ω) = 1 := by
    change (Set.Ici (2 : ℝ≥0∞)).indicator 1
      (Measure.cutoff (spanningSets Λ) (η ω) {a}) = 1
    rw [hcut, Set.indicator_of_mem (Set.mem_Ici.2 h2le), Pi.one_apply]
  have hmem : a ∈ {x | ¬ f (x, η ω) = 0} := by
    change ¬ f (a, η ω) = 0
    rw [h3]
    exact one_ne_zero
  have h2 : η ω {a} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 hmem) (ae_iff.1 h1)
  rw [h2] at hcon
  exact ENNReal.not_lt_zero hcon

/-- If the intensity measure has an atom at `a`, the Poisson process has a multiple point at
`a` with positive probability. -/
theorem IsPoissonProcess.measure_two_le_apply_singleton_pos
    -- LEAN-ONLY: singletons are measurable
    [MeasurableSingletonClass X]
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Prop 6.9
    (hη : IsPoissonProcess η Λ P) {a : X}
    -- USER-INPUT: `a` is an atom of `Λ`; LP Prop 6.9
    (ha : Λ {a} ≠ 0) :
    0 < P {ω | 2 ≤ η ω {a}} := by
  have hs : MeasurableSet ({a} : Set X) := measurableSet_singleton a
  rcases eq_or_ne (Λ {a}) ∞ with htop | hfin
  · -- infinite mass at `a`: almost surely infinitely many points at `a`
    have := hη.isProbabilityMeasure
    rw [pos_iff_ne_zero]
    intro h0
    obtain ⟨ω, hω, hω'⟩ :=
      ((hη.ae_apply_eq_top hs htop).and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
    refine hω' ?_
    change 2 ≤ η ω {a}
    rw [hω]
    exact le_top
  · -- finite positive mass at `a`: exactly two points at `a` with positive probability
    have hpos : 0 < P {ω | η ω {a} = ((2 : ℕ) : ℝ≥0∞)} := by
      rw [hη.measure_apply_eq_natCast hs hfin 2]
      exact ENNReal.ofReal_pos.2 (div_pos (mul_pos (Real.exp_pos _)
        (pow_pos (ENNReal.toReal_pos ha hfin) 2)) (Nat.cast_pos.2 (Nat.factorial_pos 2)))
    refine hpos.trans_le (measure_mono fun ω hω => ?_)
    change 2 ≤ η ω {a}
    have hω2 : η ω {a} = ((2 : ℕ) : ℝ≥0∞) := hω
    rw [hω2]
    simp

/-- **Simple Poisson processes** (Last–Penrose Proposition 6.9). A Poisson process with a
σ-finite intensity measure `Λ` is almost surely simple if and only if `Λ` is diffuse. -/
theorem IsPoissonProcess.ae_isSimple_iff
    -- LEAN-ONLY: the diagonal of `X × X` is measurable (e.g. `X` is a separable metric space)
    [MeasurableEq X]
    -- USER-INPUT: the intensity measure is σ-finite; LP Prop 6.9
    [SigmaFinite Λ]
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Prop 6.9
    (hη : IsPoissonProcess η Λ P) :
    (∀ᵐ ω ∂P, IsSimple (η ω)) ↔ ∀ a : X, Λ {a} = 0 := by
  refine ⟨fun h a => ?_, hη.ae_isSimple⟩
  by_contra ha
  refine (hη.measure_two_le_apply_singleton_pos ha).ne' ?_
  refine measure_eq_zero_iff_ae_notMem.2 (h.mono fun ω hω h2 => ?_)
  have h2' : 2 ≤ η ω {a} := h2
  exact absurd (h2'.trans (hω a)) (not_le.2 ENNReal.one_lt_two)

end Poisson

end StatLean.TimeSeries.PointProcess
