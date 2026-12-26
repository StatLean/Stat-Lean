import StatLean.ComputationalStatistics.Resampling.MultinomialMoments

/-!
# Squared error of empirical frequencies under heterogeneous sampling

For pairwise independent categorical observations, the empirical frequency vector
estimates the average marginal law. At a fixed average, the risk reduction relative
to i.i.d. sampling is the sum of squared marginal deviations divided by `n²`.

**Reference.** W. Tang and F. Tang, *The Poisson Binomial Distribution – Old & New*,
arXiv:1908.10024v1 (2019), §2, p. 2, (2.1), gives the scalar variance formula for
independent Bernoulli trials. We derive the vector risk and equality criterion here.
Only indicators of a fixed category across observations need to be pairwise independent.
-/

open MeasureTheory ProbabilityTheory

namespace StatLean.ComputationalStatistics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m n : ℕ} {X : Fin n → Ω → Fin m} {q : Fin n → Fin m → ℝ} {b : Fin m → ℝ}

private lemma marginal_sum_one (hX : ∀ i, Measurable (X i))
    (hq : ∀ i j, P.real {ω | X i ω = j} = q i j) (i : Fin n) :
    ∑ j, q i j = 1 := by
  let A (j : Fin m) := {ω | X i ω = j}
  have hd : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint A := by
    intro j _ k _ hjk
    exact Set.disjoint_left.mpr fun _ hj hk => hjk (Eq.trans (Eq.symm hj) hk)
  have hu : (⋃ j ∈ Finset.univ, A j) = Set.univ := by ext; simp [A]
  simp_rw [← hq]
  rw [← measureReal_biUnion_finset (μ := P) hd (fun j _ => hX i (measurableSet_singleton j)),
    hu, probReal_univ]

private lemma categoricalCounts_sq_error (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i k => IndepFun (X i) (X k) P)
    (hq : ∀ i j, P.real {ω | X i ω = j} = q i j)
    (hb : ∀ j, (∑ i, q i j) / n = b j) (j : Fin m) :
    Integrable (fun ω => ((categoricalCounts (fun i => X i ω) j : ℝ) / n - b j) ^ 2) P ∧
    (∫ ω, ((categoricalCounts (fun i => X i ω) j : ℝ) / n - b j) ^ 2 ∂P) =
      (∑ i, (q i j - q i j ^ 2)) / n ^ 2 := by
  let A (i : Fin n) := {ω | X i ω = j}
  let Z (i : Fin n) : Ω → ℝ := (A i).indicator 1
  have hA (i) : MeasurableSet (A i) := hX i (measurableSet_singleton j)
  have hZ (i) : MemLp (Z i) 2 P :=
    (memLp_const (1 : ℝ)).indicator (hA i).nullMeasurableSet
  have he (i) : ∫ ω, Z i ω ∂P = q i j := (integral_indicator_one (hA i)).trans (hq i j)
  have hv (i) : Var[Z i; P] = q i j - q i j ^ 2 := by
    have hs : Z i ^ 2 = Z i := by
      funext ω
      by_cases h : ω ∈ A i <;> simp [Z, h]
    rw [variance_eq_sub (hZ i), hs, he]
  have hp : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      fun i k => IndepFun (Z i) (Z k) P := by
    intro i _ k _ hik
    have hm : Measurable (fun x : Fin m => if x = j then (1 : ℝ) else 0) :=
      measurable_of_finite _
    have hz (l) : Z l = (fun x => if x = j then (1 : ℝ) else 0) ∘ X l := by
      funext ω
      simp [Z, A, Set.indicator]
    rw [hz, hz]
    exact (hind hik).comp hm hm
  have hc : (fun ω => (categoricalCounts (fun i => X i ω) j : ℝ)) = ∑ i, Z i := by
    funext ω
    simp only [categoricalCounts, Finset.card_filter, Nat.cast_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [Z, A, Set.indicator]
  have hm : MemLp (∑ i, Z i) 2 P := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => hZ i)
  have hmean : (∫ ω, (∑ i, Z i) ω ∂P) / n = b j := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hZ i).integrable (by norm_num))]
    simp_rw [he]
    exact hb j
  simp_rw [show ∀ ω, (categoricalCounts (fun i => X i ω) j : ℝ) = (∑ i, Z i) ω from
    congrFun hc]
  constructor
  · simp_rw [div_eq_mul_inv]
    exact ((hm.mul_const _).sub (memLp_const _)).integrable_sq
  · rw [← hmean]
    simp_rw [← sub_div, div_pow]
    rw [integral_div, ← variance_eq_integral hm.aestronglyMeasurable.aemeasurable,
      IndepFun.variance_sum (fun i _ => hZ i) hp]
    simp_rw [hv]

/-- Exact squared error risk of empirical frequencies about the average marginal law
of pairwise independent observations, allowing different laws and zero probabilities. -/
theorem integral_sq_error_heterogeneousFrequency [NeZero n]
    (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i k => IndepFun (X i) (X k) P)
    (hq : ∀ i j, P.real {ω | X i ω = j} = q i j)
    (hb : ∀ j, (∑ i, q i j) / n = b j) :
    (∫ ω, ∑ j, ((categoricalCounts (fun i => X i ω) j : ℝ) / n - b j) ^ 2 ∂P) =
      (∑ i, (1 - ∑ j, q i j ^ 2)) / n ^ 2 := by
  have h := categoricalCounts_sq_error hX hind hq hb
  rw [integral_finsetSum _ (fun j _ => (h j).1)]
  simp_rw [fun j => (h j).2]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib, marginal_sum_one hX hq]

private lemma sum_sq_marginal_deviation [NeZero n]
    (hb : ∀ j, (∑ i, q i j) / n = b j) :
    ∑ i, ∑ j, (q i j - b j) ^ 2 = (∑ i, ∑ j, q i j ^ 2) - n * ∑ j, b j ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => q i j ^ 2),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, (div_eq_iff hn).mp (hb j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- At a fixed average marginal law, heterogeneity reduces risk from the i.i.d. benchmark
by the total squared deviation of the marginal laws divided by the squared sample size. -/
theorem integral_sq_error_heterogeneousFrequency_add_deviation [NeZero n]
    (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i k => IndepFun (X i) (X k) P)
    (hq : ∀ i j, P.real {ω | X i ω = j} = q i j)
    (hb : ∀ j, (∑ i, q i j) / n = b j) :
    (∫ ω, ∑ j, ((categoricalCounts (fun i => X i ω) j : ℝ) / n - b j) ^ 2 ∂P) +
      (∑ i, ∑ j, (q i j - b j) ^ 2) / n ^ 2 = (1 - ∑ j, b j ^ 2) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [integral_sq_error_heterogeneousFrequency hX hind hq hb, sum_sq_marginal_deviation hb,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Risk is bounded by the i.i.d. benchmark, with equality exactly when all marginal
laws coincide with their average. Equality does not imply joint independence. -/
theorem integral_sq_error_heterogeneousFrequency_le_and_eq_iff [NeZero n]
    (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i k => IndepFun (X i) (X k) P)
    (hq : ∀ i j, P.real {ω | X i ω = j} = q i j)
    (hb : ∀ j, (∑ i, q i j) / n = b j) :
    (∫ ω, ∑ j, ((categoricalCounts (fun i => X i ω) j : ℝ) / n - b j) ^ 2 ∂P) ≤
      (1 - ∑ j, b j ^ 2) / n ∧
    ((∫ ω, ∑ j, ((categoricalCounts (fun i => X i ω) j : ℝ) / n - b j) ^ 2 ∂P) =
      (1 - ∑ j, b j ^ 2) / n ↔ ∀ i j, q i j = b j) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [← integral_sq_error_heterogeneousFrequency_add_deviation hX hind hq hb]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [left_eq_add, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hn),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]

end StatLean.ComputationalStatistics
