import StatLean.ComputationalStatistics.Resampling.MultinomialMoments

/-!
# Matching pairs and the collision probability

Counting by ordered positions or by the sizes of the label classes gives the same
statistic, including when some classes are empty. With at least two observations,
pairwise independence and common label probabilities suffice for unbiasedness.

See Tiffeau-Mayer (2024), p. 2, (2) for the count statistic, and Skorski (2020),
p. 1, (1)–(2) for the ordered pairs. We use the count form to define
the target of the small-sample bias problem below.
-/

open MeasureTheory ProbabilityTheory Finset

namespace StatLean.ComputationalStatistics

variable {m n : ℕ}

/-- Proportion of ordered pairs of distinct sample indices with equal labels.
The statistical interpretation requires at least two observations. -/
noncomputable def collisionFrequency (x : Fin n → Fin m) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, if x i = x j then (1 : ℝ) else 0) /
    (n * (n - 1) : ℝ)

/-- The fraction of matching pairs, computed from category counts. -/
noncomputable def simpsonEstimate (x : Fin n → Fin m) : ℝ :=
  (∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ)) / (n * (n - 1) : ℝ)

/-- Regroup an additive statistic by the label of each observation. -/
lemma sum_by_categoricalCounts (x : Fin n → Fin m) (f : Fin m → ℝ) :
    ∑ i, f (x i) = ∑ a, (categoricalCounts x a : ℝ) * f a := by
  rw [← sum_fiberwise univ x (fun i => f (x i))]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => x i = a), f a :=
      sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

/-- One occurrence is excluded from its own class of matching partners. -/
lemma sum_matching_partners (x : Fin n → Fin m) (i : Fin n) :
    (∑ j ∈ univ.erase i, if x i = x j then (1 : ℝ) else 0) =
      (categoricalCounts x (x i) : ℝ) - 1 := by
  rw [sum_erase_eq_sub (mem_univ i)]
  simp [categoricalCounts, eq_comm (a := x i)]

/-- Count the ordered pairs of different positions with equal labels. -/
lemma matchingPairs_eq_sum_categoricalCounts (x : Fin n → Fin m) :
    (∑ i, ∑ j ∈ univ.erase i, if x i = x j then (1 : ℝ) else 0) =
      ∑ a, (categoricalCounts x a : ℝ) * (categoricalCounts x a - 1 : ℝ) := by
  simp_rw [sum_matching_partners]
  exact sum_by_categoricalCounts x (fun a => (categoricalCounts x a : ℝ) - 1)

/-- The position and count versions agree even when the denominator is zero. -/
lemma collisionFrequency_eq_simpsonEstimate (x : Fin n → Fin m) :
    collisionFrequency x = simpsonEstimate x := by
  rw [collisionFrequency, simpsonEstimate, matchingPairs_eq_sum_categoricalCounts]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin n → Ω → Fin m} {q : Fin m → ℝ} {i j k l : Fin n}

/-- Indicator that observations at positions `i` and `j` have the same label. -/
noncomputable def Collision.hit (X : Fin n → Ω → Fin m) (i j : Fin n) (ω : Ω) : ℝ :=
  if X i ω = X j ω then 1 else 0

open Collision

lemma Collision.hit_memLp (hX : ∀ i, Measurable (X i)) (i j : Fin n) :
    MemLp (hit X i j) 2 P := by
  have he : hit X i j = {ω | X i ω = X j ω}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp [hit, Set.indicator]
  rw [he]
  exact (memLp_const _).indicator (measurableSet_eq_fun (hX i) (hX j)).nullMeasurableSet

private lemma split_by_label (hX : Measurable (X i)) {A : Set Ω} (hA : MeasurableSet A) :
    P.real A = ∑ a, P.real ({ω | X i ω = a} ∩ A) := by
  let E (a : Fin m) := {ω | X i ω = a} ∩ A
  have hd : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint E := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (Eq.trans (Eq.symm ha.1) hb.1)
  have hu : (⋃ a ∈ Finset.univ, E a) = A := by ext; simp [E]
  have hm (a) : MeasurableSet (E a) := (hX (measurableSet_singleton a)).inter hA
  have h := measureReal_biUnion_finset (μ := P) hd (fun a _ => hm a)
  rw [hu] at h
  exact h

omit [IsProbabilityMeasure P] in
private lemma pair_mass (hp : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) (hij : i ≠ j) (a : Fin m) :
    P.real {ω | X i ω = a ∧ X j ω = a} = q a ^ 2 := by
  have h := (hp hij).measure_inter_preimage_eq_mul {a} {a}
    (measurableSet_singleton a) (measurableSet_singleton a)
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at e
  change P.real {ω | X i ω = a ∧ X j ω = a} =
    P.real {ω | X i ω = a} * P.real {ω | X j ω = a} at e
  rw [e, hq, hq, sq]

lemma Collision.integral_hit (hX : ∀ i, Measurable (X i))
    (hp : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) (hij : i ≠ j) :
    ∫ ω, hit X i j ω ∂P = ∑ a, q a ^ 2 := by
  have he : hit X i j = {ω | X i ω = X j ω}.indicator 1 := by
    funext ω
    simp [hit, Set.indicator]
  have hm := measurableSet_eq_fun (hX i) (hX j)
  rw [he, integral_indicator_one hm, split_by_label (hX i) hm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pair_mass hp hq hij a]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  grind

/-- Number of other observations with the same label as observation `i`. -/
noncomputable def Collision.collisionRow (X : Fin n → Ω → Fin m) (i : Fin n) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, hit X i j ω

lemma Collision.row_memLp (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    MemLp (collisionRow X i) 2 P :=
  memLp_finsetSum _ fun j _ => hit_memLp hX i j

/-- Pairwise independent observations with a common marginal law give an unbiased
estimate of the probability that two independent draws from that law coincide. -/
lemma integral_collisionFrequency
    (hn : 2 ≤ n) (hX : ∀ i, Measurable (X i))
    (hp : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) :
    (∫ ω, collisionFrequency (fun i => X i ω) ∂P) = ∑ a, q a ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n * (n - 1) : ℝ) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hrow (i : Fin n) :
      (∫ ω, collisionRow X i ω ∂P) = (n - 1 : ℝ) * ∑ a, q a ^ 2 := by
    unfold collisionRow
    rw [integral_finsetSum _ (fun j _ => (hit_memLp (P := P) hX i j).integrable (by norm_num))]
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, ∑ a, q a ^ 2 :=
        Finset.sum_congr rfl fun _ hj =>
          integral_hit hX hp hq (Finset.mem_erase.mp hj).1.symm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  change (∫ ω, (∑ i, collisionRow X i ω) / (n * (n - 1) : ℝ) ∂P) = _
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    (row_memLp (P := P) hX i).integrable (by norm_num))]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_iff hd]
  ring

/-- The coordinate marginal of the categorical product, including zero cells. -/
lemma Collision.coordinate (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (i : Fin n) (a : Fin m) :
    (Measure.pi fun _ : Fin n => categorical q).real {x | x i = a} = q a := by
  have : IsProbabilityMeasure (categorical q) := isProbabilityMeasure_categorical hq0 hq1
  have hm := measurePreserving_eval (fun _ : Fin n => categorical q) i
  change (Measure.pi fun _ : Fin n => categorical q).real (Function.eval i ⁻¹' {a}) = _
  rw [measureReal_def, hm.measure_preimage (measurableSet_singleton a).nullMeasurableSet,
    ← measureReal_def, ← integral_indicator_one (measurableSet_singleton a),
    integral_categorical _ hq0]
  simp [Set.indicator]

/-- The count-based collision estimate under independent categorical sampling. -/
lemma Collision.integral_simpson_pi (hn : 2 ≤ n) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    (∫ x, simpsonEstimate x ∂(Measure.pi fun _ : Fin n => categorical q)) =
      ∑ a, q a ^ 2 := by
  have : IsProbabilityMeasure (categorical q) := isProbabilityMeasure_categorical hq0 hq1
  have hi : iIndepFun (fun i : Fin n => (fun x : Fin n → Fin m => x i))
      (Measure.pi fun _ : Fin n => categorical q) :=
    iIndepFun_pi (X := fun _ : Fin n => (id : Fin m → Fin m)) fun _ => aemeasurable_id
  simp_rw [← collisionFrequency_eq_simpsonEstimate]
  exact integral_collisionFrequency (X := fun i (x : Fin n → Fin m) => x i)
    hn (fun i => measurable_pi_apply i) (fun _ _ h => hi.indepFun h) (coordinate hq0 hq1)

/-- Signed bias of a statistic of the ordered sample for the variance of the fraction
of distinct-index pairs with equal labels. The law is the i.i.d. product of `q`. -/
noncomputable def collisionVarianceBias (q : Fin m → ℝ) (T : (Fin n → Fin m) → ℝ) : ℝ :=
  (∫ x, T x ∂(Measure.pi fun _ : Fin n => categorical q)) -
    variance simpsonEstimate (Measure.pi fun _ : Fin n => categorical q)

end StatLean.ComputationalStatistics
