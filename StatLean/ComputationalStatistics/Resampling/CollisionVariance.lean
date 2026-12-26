import StatLean.ComputationalStatistics.Resampling.MultinomialMoments

/-!
# Sampling variance of the collision frequency

The fraction of pairs of equal labels estimates the collision probability of their
common marginal law. Pairwise independence gives unbiasedness. Independence within
each set of at most four observations suffices for the exact variance, since each
term in the second moment involves at most four labels.

**References.** A. Tiffeau-Mayer, *Unbiased estimation of sampling variance for Simpson's
diversity index*, arXiv:2310.03439v3 (2024), p. 2, (2), (6), (8) and (9), gives the
multinomial formula. M. Skorski, *Concentration Bounds for the Collision Estimator*,
arXiv:2006.07366v4, p. 1, (1) and (2), uses ordered pairs. Here we derive the formulas
under limited independence by counting ordered pairs according to their overlap.
-/

open MeasureTheory ProbabilityTheory

namespace StatLean.ComputationalStatistics

variable {m n : ℕ}

/-- Proportion of ordered pairs of distinct sample indices with equal labels.
The statistical interpretation requires at least two observations. -/
noncomputable def collisionFrequency (x : Fin n → Fin m) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, if x i = x j then (1 : ℝ) else 0) /
    (n * (n - 1) : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin n → Ω → Fin m} {q : Fin m → ℝ} {i j k l : Fin n}

/-- Indicator that observations at positions `i` and `j` have the same label. -/
private noncomputable def hit (X : Fin n → Ω → Fin m) (i j : Fin n) (ω : Ω) : ℝ :=
  if X i ω = X j ω then 1 else 0

omit [MeasurableSpace Ω] in
private lemma hit_symm (X : Fin n → Ω → Fin m) (i j : Fin n) :
    hit X i j = hit X j i := by
  funext ω
  simp [hit, eq_comm]

private lemma hit_memLp (hX : ∀ i, Measurable (X i)) (i j : Fin n) :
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

private lemma integral_hit (hX : ∀ i, Measurable (X i))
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

private lemma integral_hit_mul (hX : ∀ i, Measurable (X i))
    (hp : Pairwise fun i j => IndepFun (X i) (X j) P)
    (ht : IndepFun (fun ω => (X i ω, X j ω)) (X k) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) (hij : i ≠ j) :
    ∫ ω, (hit X i j * hit X i k) ω ∂P = ∑ a, q a ^ 3 := by
  let A := {ω | X i ω = X j ω} ∩ {ω | X i ω = X k ω}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (hX i) (hX j)).inter (measurableSet_eq_fun (hX i) (hX k))
  have he : hit X i j * hit X i k = A.indicator 1 := by
    funext ω
    by_cases h : X i ω = X j ω <;> by_cases g : X i ω = X k ω <;>
      simp [hit, Set.indicator, A, h, g]
  rw [he, integral_indicator_one hA, split_by_label (hX i) hA]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := ht.measure_inter_preimage_eq_mul {(a, a)} {a}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hs : {ω | X i ω = a} ∩ A =
      (fun ω => (X i ω, X j ω)) ⁻¹' {(a, a)} ∩ X k ⁻¹' {a} := by
    ext ω
    simp [A]
    grind
  have hd : (fun ω => (X i ω, X j ω)) ⁻¹' {(a, a)} =
      {ω | X i ω = a ∧ X j ω = a} := by ext; simp
  rw [hs, measureReal_def, h, ENNReal.toReal_mul, hd, ← measureReal_def,
    pair_mass hp hq hij a, ← measureReal_def]
  change q a ^ 2 * P.real {ω | X k ω = a} = _
  rw [hq, pow_succ _ 2]

/-- Number of other observations with the same label as observation `i`. -/
private noncomputable def collisionRow (X : Fin n → Ω → Fin m) (i : Fin n) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, hit X i j ω

private lemma row_memLp (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    MemLp (collisionRow X i) 2 P :=
  memLp_finsetSum _ fun j _ => hit_memLp hX i j

/-- Pairwise independent observations with a common marginal law give an unbiased
estimate of the probability that two independent draws from that law coincide. -/
theorem integral_collisionFrequency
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

omit [IsProbabilityMeasure P] in
private lemma pairwise_of_four
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P) :
    Pairwise fun i j => IndepFun (X i) (X j) P := by
  intro i j hij
  let s : Finset (Fin n) := {i, j}
  have h := h4 s (Finset.card_le_two.trans (by decide))
  exact h.indepFun (i := ⟨i, by simp [s]⟩) (j := ⟨j, by simp [s]⟩)
    (fun e => hij (congrArg Subtype.val e))

private lemma disjoint_hit_cov (hX : ∀ i, Measurable (X i))
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    cov[hit X i j, hit X k l; P] = 0 := by
  let s : Finset (Fin n) := {i, j, k, l}
  have h := (h4 s Finset.card_le_four).indepFun_prodMk_prodMk (fun t => hX t)
    ⟨i, by simp [s]⟩ ⟨j, by simp [s]⟩ ⟨k, by simp [s]⟩ ⟨l, by simp [s]⟩
    (fun e => hik (congrArg Subtype.val e)) (fun e => hil (congrArg Subtype.val e))
    (fun e => hjk (congrArg Subtype.val e)) (fun e => hjl (congrArg Subtype.val e))
  have hm : Measurable (fun z : Fin m × Fin m => if z.1 = z.2 then (1 : ℝ) else 0) :=
    measurable_of_finite _
  have hi : IndepFun (hit X i j) (hit X k l) P := h.comp hm hm
  exact hi.covariance_eq_zero (hit_memLp hX i j) (hit_memLp hX k l)

private lemma overlap_hit_cov (hX : ∀ i, Measurable (X i))
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cov[hit X i j, hit X i k; P] = (∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2 := by
  let s : Finset (Fin n) := {i, j, k}
  have ht := (h4 s (Finset.card_le_three.trans (by decide))).indepFun_prodMk (fun t => hX t)
    ⟨i, by simp [s]⟩ ⟨j, by simp [s]⟩ ⟨k, by simp [s]⟩
    (fun e => hik (congrArg Subtype.val e)) (fun e => hjk (congrArg Subtype.val e))
  have hp := pairwise_of_four h4
  rw [covariance_eq_sub (hit_memLp hX i j) (hit_memLp hX i k),
    integral_hit_mul hX hp ht hq hij, integral_hit hX hp hq hij, integral_hit hX hp hq hik,
    sq (∑ a, q a ^ 2)]

private lemma same_hit_cov (hX : ∀ i, Measurable (X i))
    (hp : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) (hij : i ≠ j) :
    cov[hit X i j, hit X i j; P] = (∑ a, q a ^ 2) - (∑ a, q a ^ 2) ^ 2 := by
  have he : hit X i j * hit X i j = hit X i j := by
    funext ω
    simp [hit]
  rw [covariance_eq_sub (hit_memLp hX i j) (hit_memLp hX i j), he,
    integral_hit hX hp hq hij, sq (∑ a, q a ^ 2)]

/-- Sum over a row with one exceptional off-diagonal entry. -/
private lemma sum_erase_one_exception (hn : 2 ≤ n) (hij : i ≠ j)
    {f : Fin n → ℝ} {c : ℝ} (hf : ∀ k, i ≠ k → j ≠ k → f k = c) :
    ∑ k ∈ Finset.univ.erase i, f k = f j + (n - 2 : ℝ) * c := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hj]
  congr 1
  calc
    _ = ∑ _k ∈ (Finset.univ.erase i).erase j, c := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact hf k hk.2.symm hk.1.symm
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hj,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega)]
      norm_num

-- In a row indexed by one endpoint, the reverse or identical pair contributes
-- its own variance. All other entries share exactly one index.
private lemma endpoint_cov (hn : 2 ≤ n) (hX : ∀ i, Measurable (X i))
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) (hij : i ≠ j) :
    cov[hit X i j, collisionRow X i; P] =
      ((∑ a, q a ^ 2) - (∑ a, q a ^ 2) ^ 2) +
        (n - 2 : ℝ) * ((∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2) := by
  unfold collisionRow
  rw [covariance_fun_sum_right' (fun k _ => hit_memLp hX i k) (hit_memLp hX i j)]
  rw [sum_erase_one_exception hn hij (fun k hik hjk => overlap_hit_cov hX h4 hq hij hik hjk),
    same_hit_cov hX (pairwise_of_four h4) hq hij]

-- A row indexed outside the fixed pair contains exactly two overlapping pairs.
private lemma other_row_cov (hX : ∀ i, Measurable (X i))
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cov[hit X i j, collisionRow X k; P] =
      2 * ((∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2) := by
  let c := (∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2
  unfold collisionRow
  rw [covariance_fun_sum_right' (fun l _ => hit_memLp hX k l) (hit_memLp hX i j)]
  calc
    _ = ∑ l ∈ Finset.univ.erase k, ((if l = i then c else 0) + if l = j then c else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hil : i = l
      · subst l
        rw [hit_symm X k i, overlap_hit_cov hX h4 hq hij hik hjk]
        simp [hij, c]
      by_cases hjl : j = l
      · subst l
        rw [hit_symm X k j, hit_symm X i j, overlap_hit_cov hX h4 hq hij.symm hjk hik]
        simp [hij.symm, c]
      rw [disjoint_hit_cov hX h4 hik hil hjk hjl]
      simp [Ne.symm hil, Ne.symm hjl]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hik, hjk, c, two_mul]

private lemma hit_total_cov (hn : 2 ≤ n) (hX : ∀ i, Measurable (X i))
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) (hij : i ≠ j) :
    cov[hit X i j, fun ω => ∑ k, collisionRow X k ω; P] =
      (2 * ((∑ a, q a ^ 2) - (∑ a, q a ^ 2) ^ 2) +
        4 * (n - 2 : ℝ) * ((∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2)) := by
  rw [covariance_fun_sum_right (row_memLp hX) (hit_memLp hX i j)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    sum_erase_one_exception hn hij (fun k hik hjk => other_row_cov hX h4 hq hij hik hjk),
    endpoint_cov hn hX h4 hq hij, hit_symm X i j, endpoint_cov hn hX h4 hq hij.symm]
  ring

/-- Exact sampling variance of the collision frequency for a common marginal law,
assuming joint independence within every set of at most four observations. -/
theorem variance_collisionFrequency
    (hn : 2 ≤ n) (hX : ∀ i, Measurable (X i))
    (h4 : ∀ s : Finset (Fin n), s.card ≤ 4 → iIndepFun (fun i : s => X i) P)
    (hq : ∀ i a, P.real {ω | X i ω = a} = q a) :
    Var[fun ω => collisionFrequency (fun i => X i ω); P] =
      (2 * ((∑ a, q a ^ 2) - (∑ a, q a ^ 2) ^ 2) +
        4 * (n - 2 : ℝ) * ((∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2)) / (n * (n - 1) : ℝ) := by
  let S (ω : Ω) := ∑ i, collisionRow X i ω
  let v := 2 * ((∑ a, q a ^ 2) - (∑ a, q a ^ 2) ^ 2) +
    4 * (n - 2 : ℝ) * ((∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2)
  have hs : MemLp S 2 P := memLp_finsetSum _ fun i _ => row_memLp hX i
  have hrow (i : Fin n) : cov[collisionRow X i, S; P] = (n - 1 : ℝ) * v := by
    unfold collisionRow
    rw [covariance_fun_sum_left' (fun j _ => hit_memLp hX i j) hs]
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, v :=
        Finset.sum_congr rfl fun _ hj =>
          hit_total_cov hn hX h4 hq (Finset.mem_erase.mp hj).1.symm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hvar : Var[S; P] = (n * (n - 1) : ℝ) * v := by
    rw [← covariance_self hs.aestronglyMeasurable.aemeasurable]
    change cov[fun ω => ∑ i, collisionRow X i ω, S; P] = _
    rw [covariance_fun_sum_left (row_memLp hX) hs]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n * (n - 1) : ℝ) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  change Var[fun ω => S ω / (n * (n - 1) : ℝ); P] = v / (n * (n - 1) : ℝ)
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const, hvar]
  generalize (n * (n - 1) : ℝ) = d at hd ⊢
  field_simp

/-- Exact sampling variance for independent draws from a categorical distribution.
Zero-probability categories are allowed. -/
theorem variance_collisionFrequency_pi
    (hn : 2 ≤ n) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    variance collisionFrequency (Measure.pi fun _ : Fin n => categorical q) =
      (2 * ((∑ a, q a ^ 2) - (∑ a, q a ^ 2) ^ 2) +
        4 * (n - 2 : ℝ) * ((∑ a, q a ^ 3) - (∑ a, q a ^ 2) ^ 2)) / (n * (n - 1) : ℝ) := by
  have : IsProbabilityMeasure (categorical q) := isProbabilityMeasure_categorical hq0 hq1
  have hi : iIndepFun (fun i : Fin n => (fun x : Fin n → Fin m => x i))
      (Measure.pi fun _ : Fin n => categorical q) :=
    iIndepFun_pi (X := fun _ : Fin n => (id : Fin m → Fin m)) fun _ => aemeasurable_id
  have hq (i : Fin n) (a : Fin m) :
      (Measure.pi fun _ : Fin n => categorical q).real {x | x i = a} = q a := by
    have hm := measurePreserving_eval (fun _ : Fin n => categorical q) i
    change (Measure.pi fun _ : Fin n => categorical q).real (Function.eval i ⁻¹' {a}) = _
    rw [measureReal_def, hm.measure_preimage (measurableSet_singleton a).nullMeasurableSet,
      ← measureReal_def, ← integral_indicator_one (measurableSet_singleton a),
      integral_categorical _ hq0]
    simp [Set.indicator]
  exact variance_collisionFrequency (X := fun i (x : Fin n → Fin m) => x i)
    (P := Measure.pi fun _ : Fin n => categorical q) (q := q) hn
    (fun i => measurable_pi_apply i) (fun s _ => iIndepFun_iff_finset.mp hi s) hq

end StatLean.ComputationalStatistics
