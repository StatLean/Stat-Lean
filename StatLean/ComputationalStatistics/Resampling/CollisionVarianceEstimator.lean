import StatLean.ComputationalStatistics.Resampling.MultinomialMoments

/-!
# Unbiased estimation of the sampling variance of Simpson's index

The count-based estimator uses only the observed sample. It is the square of the
matching-pair fraction minus the average product of matches over two disjoint pairs.
The latter estimates the squared mean, even under four-wise independence. The
variance estimate can be negative on individual samples.

**Reference.** A. Tiffeau-Mayer, *Unbiased estimation of sampling variance for
Simpson's diversity index*, arXiv:2310.03439v3 (2024), p. 2, (2)–(6). We give a
direct disjoint-pairs proof and allow four-wise independent observations.
-/

open MeasureTheory ProbabilityTheory Finset

namespace StatLean.ComputationalStatistics

variable {m n : ℕ}

/-- The fraction of matching pairs, computed from category counts. -/
noncomputable def simpsonEstimate (x : Fin n → Fin m) : ℝ :=
  (∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ)) / (n * (n - 1) : ℝ)

/-- Fraction of triples of distinct positions whose three labels coincide. -/
noncomputable def tripleMatchFraction (x : Fin n → Fin m) : ℝ :=
  (∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ) *
    (categoricalCounts x a - 2 : ℝ)) / (n * (n - 1) * (n - 2) : ℝ)

/-- Unbiased variance estimator for the matching-pair fraction, for samples of size
at least four. This is equation (4) after clearing the common coefficient denominator. -/
noncomputable def collisionVarianceEstimate (x : Fin n → Fin m) : ℝ :=
  (4 * (n - 2) * tripleMatchFraction x - (4 * n - 6) * simpsonEstimate x ^ 2 +
    2 * simpsonEstimate x) / ((n - 2) * (n - 3))

/-- Indicator that `i` and `j` are distinct positions with the same label. -/
private noncomputable def matchAt (x : Fin n → Fin m) (i j : Fin n) : ℝ :=
  if i = j then 0 else if x i = x j then 1 else 0

/-- Number of positions other than `i` whose label agrees with `x i`. -/
private noncomputable def degree (x : Fin n → Fin m) (i : Fin n) : ℝ :=
  ∑ j, matchAt x i j

/-- Number of ordered pairs of distinct positions in `s` with matching labels. -/
private noncomputable def pairTotal (x : Fin n → Fin m) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, matchAt x i j

/-- Fraction of ordered quadruples of distinct positions for which the first two
labels agree and the last two labels agree. No inequality of the two labels is required. -/
noncomputable def disjointMatchFraction (x : Fin n → Fin m) : ℝ :=
  (∑ i, ∑ j, matchAt x i j * pairTotal x ((univ.erase i).erase j)) /
    (n * (n - 1) * (n - 2) * (n - 3) : ℝ)

private lemma matchAt_self (x : Fin n → Fin m) (i : Fin n) : matchAt x i i = 0 := by
  simp [matchAt]

private lemma matchAt_comm (x : Fin n → Fin m) (i j : Fin n) :
    matchAt x i j = matchAt x j i := by
  simp only [matchAt, eq_comm (a := i), eq_comm (a := x i)]

private lemma degree_eq (x : Fin n → Fin m) (i : Fin n) :
    degree x i = (categoricalCounts x (x i) : ℝ) - 1 := by
  unfold degree
  rw [← sum_erase univ (matchAt_self x i)]
  calc
    _ = ∑ j ∈ univ.erase i, if x j = x i then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [matchAt_comm, matchAt, ite_eq_right (mem_erase.mp hj).1]
    _ = _ := by
      rw [sum_erase_eq_sub (mem_univ i)]
      simp [categoricalCounts]

private lemma group_by_label (x : Fin n → Fin m) (f : ℝ → ℝ) :
    ∑ i, f (degree x i) =
      ∑ a, (categoricalCounts x a : ℝ) * f (categoricalCounts x a - 1 : ℝ) := by
  rw [← sum_fiberwise univ x (fun i => f (degree x i))]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => x i = a), f (categoricalCounts x a - 1 : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [degree_eq, (mem_filter.mp hi).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

private lemma pair_sum (x : Fin n → Fin m) :
    pairTotal x univ = ∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ) :=
  group_by_label x (fun z => z)

private lemma triple_sum (x : Fin n → Fin m) :
    ∑ i, degree x i * (degree x i - 1) =
      ∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ) *
        (categoricalCounts x a - 2 : ℝ) := by
  rw [group_by_label x (fun z => z * (z - 1))]
  exact sum_congr rfl fun _ _ => by ring

private lemma erase_matches (x : Fin n → Fin m) {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    pairTotal x (s.erase i) = pairTotal x s - 2 * ∑ j ∈ s, matchAt x i j := by
  unfold pairTotal
  simp_rw [sum_erase_eq_sub hi, matchAt_self]
  rw [sum_sub_distrib]
  have h : ∑ j ∈ s, matchAt x j i = ∑ j ∈ s, matchAt x i j :=
    sum_congr rfl fun j _ => matchAt_comm x j i
  rw [h]
  ring

private lemma remaining_matches (x : Fin n → Fin m) {i j : Fin n} (hij : i ≠ j) :
    pairTotal x ((univ.erase i).erase j) =
      pairTotal x univ - 2 * degree x i - 2 * degree x j + 2 * matchAt x i j := by
  rw [erase_matches x (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
    erase_matches x (mem_univ _), sum_erase_eq_sub (mem_univ i), matchAt_comm x j i]
  unfold degree
  ring

private lemma disjoint_sum (x : Fin n → Fin m) :
    (∑ i, ∑ j, matchAt x i j * pairTotal x ((univ.erase i).erase j)) =
      pairTotal x univ ^ 2 - 4 * (∑ i, degree x i * (degree x i - 1)) -
        2 * pairTotal x univ := by
  have h (i j : Fin n) :
      matchAt x i j * pairTotal x ((univ.erase i).erase j) =
        matchAt x i j * (pairTotal x univ + 2) -
          2 * (matchAt x i j * degree x i) - 2 * (matchAt x i j * degree x j) := by
    by_cases hij : i = j
    · simp [hij, matchAt_self]
    rw [remaining_matches x hij]
    have hsq : matchAt x i j ^ 2 = matchAt x i j := by
      unfold matchAt
      split_ifs <;> norm_num
    linear_combination 2 * hsq
  have rows : (∑ i, ∑ j, matchAt x i j * degree x i) = ∑ i, degree x i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sq]
    rfl
  have cols : (∑ i, ∑ j, matchAt x i j * degree x j) = ∑ i, degree x i ^ 2 := by
    rw [sum_comm, ← rows]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [matchAt_comm]
  have ht : (∑ i, degree x i * (degree x i - 1)) =
      (∑ i, degree x i ^ 2) - pairTotal x univ := by
    simp_rw [mul_sub, mul_one, ← sq, sum_sub_distrib]
    rfl
  simp_rw [h, sum_sub_distrib, ← mul_sum]
  rw [rows, cols, ht]
  simp_rw [← sum_mul]
  change pairTotal x univ * (pairTotal x univ + 2) - 2 * (∑ i, degree x i ^ 2) -
    2 * (∑ i, degree x i ^ 2) = _
  ring

private lemma normalize_disjoint {d s t : ℝ} (hd : 4 ≤ d) :
    (4 * (d - 2) * (t / (d * (d - 1) * (d - 2))) -
      (4 * d - 6) * (s / (d * (d - 1))) ^ 2 + 2 * (s / (d * (d - 1)))) /
        ((d - 2) * (d - 3)) =
    (s / (d * (d - 1))) ^ 2 -
      (s ^ 2 - 4 * t - 2 * s) / (d * (d - 1) * (d - 2) * (d - 3)) := by
  have h0 : 0 < d := by linarith
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d - 2 := by linarith
  have h3 : 0 < d - 3 := by linarith
  field_simp
  ring

/-- A sample-wise identity expressing the count-based estimator via disjoint pairs. -/
theorem collisionVarianceEstimate_eq_disjoint (hn : 4 ≤ n) (x : Fin n → Fin m) :
    collisionVarianceEstimate x = simpsonEstimate x ^ 2 - disjointMatchFraction x := by
  unfold collisionVarianceEstimate simpsonEstimate tripleMatchFraction disjointMatchFraction
  rw [disjoint_sum, pair_sum, triple_sum]
  exact normalize_disjoint (by exact_mod_cast hn)

private lemma sum_off_diag (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (c : ℝ)
    (hd : ∀ i ∈ s, f i i = 0) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = c) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) = (s.card : ℝ) * (s.card - 1 : ℝ) * c := by
  have row (i) (hi : i ∈ s) : (∑ j ∈ s, f i j) = (s.card - 1 : ℝ) * c := by
    rw [← sum_erase s (hd i hi)]
    calc
      _ = ∑ _j ∈ s.erase i, c := sum_congr rfl fun j hj =>
        ho i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi,
          Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul, mul_assoc]

variable {P : Measure (Fin n → Fin m)} [IsProbabilityMeasure P] {μ : Measure (Fin m)}

/-- Probability of a match for two independent draws when `μ` is a probability measure. -/
private noncomputable def pairChance (μ : Measure (Fin m)) : ℝ :=
  ∫ z : Fin m × Fin m, if z.1 = z.2 then (1 : ℝ) else 0 ∂μ.prod μ

private lemma mean_match
    (hm : ∀ i, P.map (fun x => x i) = μ)
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 →
      iIndepFun (fun i : s => fun x : Fin n → Fin m => x i) P)
    {i j : Fin n} (hij : i ≠ j) :
    (∫ x, matchAt x i j ∂P) = pairChance μ := by
  let s : Finset (Fin n) := {i, j}
  have hind : IndepFun (fun x => x i) (fun x => x j) P :=
    (h4 s (card_le_two.trans (by decide))).indepFun
      (i := ⟨i, by simp [s]⟩) (j := ⟨j, by simp [s]⟩)
      (fun e => hij (congrArg Subtype.val e))
  have he := hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  rw [hm i, hm j] at he
  unfold pairChance
  rw [← he, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simp [matchAt, hij]

omit [IsProbabilityMeasure P] in
private lemma mean_match_product
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 →
      iIndepFun (fun i : s => fun x : Fin n → Fin m => x i) P)
    {c : ℝ} (hc : ∀ i j, i ≠ j → (∫ x, matchAt x i j ∂P) = c)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    (∫ x, matchAt x i j * matchAt x k l ∂P) = c ^ 2 := by
  let s : Finset (Fin n) := {i, j, k, l}
  have h := (h4 s card_le_four).indepFun_prodMk_prodMk (fun t => measurable_pi_apply t.val)
    ⟨i, by simp [s]⟩ ⟨j, by simp [s]⟩ ⟨k, by simp [s]⟩ ⟨l, by simp [s]⟩
    (fun e => hki (congrArg Subtype.val e.symm)) (fun e => hli (congrArg Subtype.val e.symm))
    (fun e => hkj (congrArg Subtype.val e.symm)) (fun e => hlj (congrArg Subtype.val e.symm))
  have meas (a b : Fin n) : Measurable (fun z : Fin m × Fin m =>
      if a = b then (0 : ℝ) else if z.1 = z.2 then 1 else 0) := measurable_of_finite _
  have hi : IndepFun (fun x => matchAt x i j) (fun x => matchAt x k l) P :=
    h.comp (meas i j) (meas k l)
  have e := hi.integral_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
    (measurable_of_finite _).aestronglyMeasurable
  rw [hc i j hij, hc k l hkl, ← sq] at e
  exact e

private lemma mean_total (s : Finset (Fin n)) (f : Fin n → Fin n → (Fin n → Fin m) → ℝ)
    (c : ℝ) (hd : ∀ i ∈ s, ∀ x, f i i x = 0)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ x, f i j x ∂P) = c) :
    (∫ x, ∑ i ∈ s, ∑ j ∈ s, f i j x ∂P) = (s.card : ℝ) * (s.card - 1 : ℝ) * c := by
  simp_rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_off_diag s (fun i j => ∫ x, f i j x ∂P) c
    (fun i hi => by simp [hd i hi]) ho

private lemma mean_simpson (hn : 4 ≤ n)
    {c : ℝ} (hc : ∀ i j, i ≠ j → (∫ x, matchAt x i j ∂P) = c) :
    (∫ x, simpsonEstimate x ∂P) = c := by
  have h := mean_total (P := P) univ (fun i j x => matchAt x i j) c
    (fun i _ x => matchAt_self x i) (fun i _ j _ => hc i j)
  rw [card_univ, Fintype.card_fin] at h
  simp_rw [simpsonEstimate, ← pair_sum, pairTotal]
  rw [integral_div, h]
  have h1 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n * (n - 1) : ℝ) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  exact mul_div_cancel_left₀ c h2

private lemma mean_disjoint (hn : 4 ≤ n)
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 →
      iIndepFun (fun i : s => fun x : Fin n → Fin m => x i) P)
    {c : ℝ} (hc : ∀ i j, i ≠ j → (∫ x, matchAt x i j ∂P) = c) :
    (∫ x, disjointMatchFraction x ∂P) = c ^ 2 := by
  have inner (i j : Fin n) (hij : i ≠ j) :
      (∫ x, matchAt x i j * pairTotal x ((univ.erase i).erase j) ∂P) =
        (n - 2 : ℝ) * (n - 3) * c ^ 2 := by
    let s := (univ.erase i).erase j
    have hs : (s.card : ℝ) = n - 2 := by
      unfold s
      rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have off (k) (hk : k ∈ s) (l) (hl : l ∈ s) (hkl : k ≠ l) :
        (∫ x, matchAt x i j * (matchAt x k l) ∂P) = c ^ 2 := by
      obtain ⟨hkj, hk'⟩ := mem_erase.mp hk
      obtain ⟨hlj, hl'⟩ := mem_erase.mp hl
      exact mean_match_product h4 hc hij hkl (mem_erase.mp hk').1 hkj (mem_erase.mp hl').1 hlj
    simp_rw [pairTotal, mul_sum]
    rw [mean_total s (fun k l x => matchAt x i j * matchAt x k l) (c ^ 2)
      (fun k _ x => by simp [matchAt_self]) off, hs]
    ring
  unfold disjointMatchFraction
  rw [integral_div, mean_total univ
    (fun i j x => matchAt x i j * pairTotal x ((univ.erase i).erase j))
    ((n - 2 : ℝ) * (n - 3) * c ^ 2) (fun i _ x => by simp [matchAt_self])
    (fun i _ j _ => inner i j), card_univ, Fintype.card_fin]
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h2 : (0 : ℝ) < n - 2 := by linarith
  have h3 : (0 : ℝ) < n - 3 := by linarith
  field_simp

/-- Under a common marginal law and independence within each set of at most four
positions, the count-based estimator is unbiased for the sampling variance. -/
theorem integral_collisionVarianceEstimate
    (hn : 4 ≤ n) (hm : ∀ i, P.map (fun x => x i) = μ)
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 →
      iIndepFun (fun i : s => fun x : Fin n → Fin m => x i) P) :
    (∫ x, collisionVarianceEstimate x ∂P) = variance simpsonEstimate P := by
  have hc : ∀ i j, i ≠ j → (∫ x, matchAt x i j ∂P) = pairChance μ :=
    fun _ _ hij => mean_match hm h4 hij
  have hs : MemLp simpsonEstimate 2 P := (memLp_two_iff_integrable_sq
    (Integrable.of_finite (f := simpsonEstimate)).aestronglyMeasurable).mpr Integrable.of_finite
  simp_rw [collisionVarianceEstimate_eq_disjoint hn]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, variance_eq_sub hs,
    mean_simpson hn hc, mean_disjoint hn h4 hc]
  rfl

/-- Unbiased estimation of the variance of Simpson's index under multinomial sampling.
The common category probabilities may include zeros. -/
theorem integral_collisionVarianceEstimate_pi
    (hn : 4 ≤ n) {q : Fin m → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    (∫ x, collisionVarianceEstimate x ∂(Measure.pi fun _ : Fin n => categorical q)) =
      variance simpsonEstimate (Measure.pi fun _ : Fin n => categorical q) := by
  have : IsProbabilityMeasure (categorical q) := isProbabilityMeasure_categorical hq0 hq1
  have hi : iIndepFun (fun i : Fin n => (fun x : Fin n → Fin m => x i))
      (Measure.pi fun _ : Fin n => categorical q) :=
    iIndepFun_pi (X := fun _ : Fin n => (id : Fin m → Fin m)) fun _ => aemeasurable_id
  exact integral_collisionVarianceEstimate (μ := categorical q) hn
    (fun i => (measurePreserving_eval (fun _ : Fin n => categorical q) i).map_eq)
    (fun s _ => iIndepFun_iff_finset.mp hi s)

end StatLean.ComputationalStatistics
