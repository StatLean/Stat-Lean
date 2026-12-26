import StatLean.ExperimentalDesign.SurveySampling.SimpleRandomSampling

/-!
# Minimax estimation of a bounded finite-population mean

With responses in the unit interval, how much can we gain by varying the sample
size, or by using a biased rule? We put an integer bound on the **expected**
number of distinct units observed. A design is fixed before seeing the responses.

Simple random sampling with affine shrinkage attains the minimax risk. We also
characterize *all* designs attaining it. They must use a fixed sample size and,
unless they omit just one unit, match the first two inclusion probabilities of
simple random sampling. In the one-omission case a design may even omit the
same unit every time.

The proof uses a positive finite prior on binary populations. A single-coordinate
flip gives the conditional mean and the Bayes risk at each sample size. The
remainder above its tangent controls random sample sizes, except when one unit
is omitted. There a constant response vector supplies the missing constraint.

See O. P. Aggarwal (1959), *Bayes and Minimax Procedures in Sampling From Finite
and Infinite Populations I*, pp. 209–211, for the classical shrinkage calculation.
For fixed-size design optimality see also the discussion preceding (3) in
T. Sudijono, E. Dobriban and E. Tchetgen Tchetgen, arXiv:2608.13822v2, pp. 4–5.
-/

namespace StatLean.ExperimentalDesign

/-- The finite-population correction expressed as the weight on the midpoint. -/
noncomputable def meanShrinkage (N n : ℕ) : ℝ :=
  Real.sqrt (n * ((N : ℝ) - n) / (N - 1 : ℝ))

/-- The sharp worst-case squared risk under an expected sample size budget. -/
noncomputable def minimaxMeanValue (N n : ℕ) : ℝ :=
  meanShrinkage N n ^ 2 / (4 * (n + meanShrinkage N n) ^ 2)

/-- A lower bound to average over the design's sample sizes. Here `m` is the
actual size and `n` the budget. At `m = n` this is the minimax value. -/
noncomputable def meanSizeBound (N n m : ℕ) : ℝ :=
  let d := meanShrinkage N n
  d ^ 2 * (N - m : ℝ) / (4 * (n + d) * (N * d + (N - n - d : ℝ) * m))

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A rule may depend on sample labels but has access only to sampled responses
on every sample that can be drawn. No unbiasedness or linearity is required. -/
def UsesSampleResponses (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ) : Prop :=
  ∀ s ∈ D.support, ∀ y z, (∀ i ∈ s, y i = z i) → T y s = T z s

/-- Mean squared error for the population mean under a sampling design. -/
noncomputable def surveyMeanRisk (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ)
    (y : U → ℝ) : ℝ :=
  pmfExpect D fun s => (T y s - populationMean y) ^ 2

/-- Add the midpoint with weight `meanShrinkage N n` to a sample of size `n`. -/
noncomputable def shrunkenSampleMean (n : ℕ) (y : U → ℝ) (s : Finset U) : ℝ :=
  let d := meanShrinkage (Fintype.card U) n
  ((∑ i ∈ s, y i) + d / 2) / (n + d)

/-- First- and second-order inclusion probabilities of a simple random sample.
No restriction on higher-order inclusions is imposed. -/
def MatchesSRSInclusions (D : SamplingDesign U) (n : ℕ) : Prop :=
  (∀ i, inclusionProb D i = (n : ℝ) / Fintype.card U) ∧
    ∀ i j, i ≠ j → pairInclusionProb D i j =
      n * (n - 1 : ℝ) / (Fintype.card U * (Fintype.card U - 1 : ℝ))

omit [DecidableEq U] in
/-- The affine shrinkage rule uses only the responses that were sampled. -/
theorem usesSampleResponses_shrunkenSampleMean
    (D : SamplingDesign U) (n : ℕ) :
    UsesSampleResponses D (shrunkenSampleMean n) := by
  intro s _ y z h
  simp only [shrunkenSampleMean, Finset.sum_congr rfl h]

section Constants

variable {N n : ℕ}

private lemma shrink_sq (hn : 0 < n) (h : n < N) :
    meanShrinkage N n ^ 2 * ((N : ℝ) - 1) = n * (N - n : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hn' : (n : ℝ) < N := by exact_mod_cast h
  unfold meanShrinkage
  rw [Real.sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ (sub_pos.mpr hN).ne'

private lemma one_le_shrink (hn : 0 < n) (h : n < N) :
    1 ≤ meanShrinkage N n := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℝ) + 1 ≤ N := by exact_mod_cast h
  have he := shrink_sq hn h
  by_contra! hl
  have hs : (meanShrinkage N n) ^ 2 < 1 ^ 2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mpr hl
  have : (meanShrinkage N n) ^ 2 * (N - 1 : ℝ) < 1 ^ 2 * (N - 1 : ℝ) :=
    mul_lt_mul_of_pos_right hs (by linarith)
  nlinarith only [he, this, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private lemma shrink_pos (hn : 0 < n) (h : n < N) : 0 < meanShrinkage N n :=
  lt_of_lt_of_le zero_lt_one (one_le_shrink hn h)

private lemma shrink_lt_gap (hn : 0 < n) (h : n + 1 < N) :
    meanShrinkage N n < (N : ℝ) - n := by
  have h' : n < N := by omega
  have hN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hn' : (n : ℝ) + 1 < N := by exact_mod_cast h
  have hp : (0 : ℝ) < N - (n : ℝ) := by linarith
  apply (sq_lt_sq₀ (shrink_pos hn h').le hp.le).mp
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hN).le
  rw [shrink_sq hn h']
  have hh : (n : ℝ) < (N - n : ℝ) * (N - 1 : ℝ) := by nlinarith
  nlinarith only [mul_lt_mul_of_pos_right hh hp]

private lemma shrink_one (hn : 0 < n) :
    meanShrinkage (n + 1) n = 1 := by
  have he := shrink_sq hn (Nat.lt_succ_self n)
  push_cast at he
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : meanShrinkage (n + 1) n ^ 2 = 1 := by
    apply mul_right_cancel₀ hn'.ne'
    linarith only [he]
  nlinarith only [hsq, shrink_pos hn (Nat.lt_succ_self n)]

private lemma gap_nonneg (hn : 0 < n) (h : n < N) :
    0 ≤ (N : ℝ) - n - meanShrinkage N n := by
  rcases eq_or_lt_of_le (show n + 1 ≤ N from h) with he | hl
  · subst N
    rw [shrink_one hn]
    push_cast
    linarith
  exact (sub_pos.mpr (shrink_lt_gap hn hl)).le

private lemma size_denom_pos (hn : 0 < n) (h : n < N) (m : ℕ) :
    0 < N * meanShrinkage N n + (N - n - meanShrinkage N n : ℝ) * m := by
  have hd := shrink_pos hn h
  have hv := gap_nonneg hn h
  have : 0 < N := hn.trans h
  positivity

end Constants

/-! ## A finite prior and its one-coordinate identity -/

/-- Binary populations are indexed by the set of units with response one. -/
def binaryPopulation (x : Finset U) (i : U) : ℝ := inclusionIndicator i x

/-- The centered binary response, scaled to a sign. -/
private noncomputable def bitSign (x : Finset U) (i : U) : ℝ := 2 * binaryPopulation x i - 1

/-- Sum of the signs over the entire population. -/
private noncomputable def signTotal (x : Finset U) : ℝ := ∑ i, bitSign x i

private lemma sign_total_card (x : Finset U) :
    signTotal x = 2 * x.card - (Fintype.card U : ℝ) := by
  simp only [signTotal, bitSign, binaryPopulation, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← card_sample_eq_sum_indicator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

omit [Fintype U] in
private lemma binary_mem (x : Finset U) (i : U) :
    binaryPopulation x i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : i ∈ x <;> simp [binaryPopulation, inclusionIndicator, h]

/-- Flip a single bit of the population. -/
private def flipBit (i : U) : Equiv.Perm (Finset U) :=
  let f := fun x : Finset U => if i ∈ x then x.erase i else insert i x
  have h : Function.Involutive f := by
    intro x
    by_cases hi : i ∈ x
    · simp [f, hi]
    · simp [f, hi]
  ⟨f, f, h, h⟩

omit [Fintype U] in
private lemma flip_preserves {i j : U} (h : j ≠ i) (x : Finset U) :
    binaryPopulation (flipBit i x) j = binaryPopulation x j := by
  by_cases hi : i ∈ x <;> simp [flipBit, binaryPopulation, inclusionIndicator, hi, h]

/-- Both the successes and the failures contribute a rising product. -/
private noncomputable def risingWeight (u v : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (u + 2 * v * j)

/-- Unnormalized mass of a binary population. When `v = 0` this is uniform. -/
private noncomputable def binaryWeight (u v : ℝ) (x : Finset U) : ℝ :=
  risingWeight u v x.card * risingWeight u v (Fintype.card U - x.card)

private lemma weight_flip_insert (u v : ℝ) (i : U) (x : Finset U) (hi : i ∉ x) :
    binaryWeight u v (insert i x) *
        ((u + v * Fintype.card U) * bitSign (insert i x) i - v * signTotal (insert i x)) =
      -(binaryWeight u v x * ((u + v * Fintype.card U) * bitSign x i - v * signTotal x)) := by
  have hc := (insert i x).card_le_univ
  rw [Finset.card_insert_of_notMem hi] at hc
  have hh : Fintype.card U - x.card = Fintype.card U - (x.card + 1) + 1 := by omega
  rw [sign_total_card, sign_total_card, show bitSign (insert i x) i = 1 by
        norm_num [bitSign, binaryPopulation, inclusionIndicator],
      show bitSign x i = -1 by simp [bitSign, binaryPopulation, inclusionIndicator, hi]]
  simp only [binaryWeight, Finset.card_insert_of_notMem hi, hh, risingWeight,
    Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_sub hc]
  ring

/-- The prior score has mean zero against every function that ignores unit `i`. -/
private def BitBalance (p : PMF (Finset U)) (u v : ℝ) : Prop :=
  ∀ (i : U) (f : Finset U → ℝ), (∀ x, f (flipBit i x) = f x) →
    pmfExpect p (fun x =>
      ((u + v * Fintype.card U) * bitSign x i - v * signTotal x) * f x) = 0

private lemma exists_bit_balance (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
    ∃ p : PMF (Finset U), (∀ x, x ∈ p.support) ∧ BitBalance p u v := by
  have hw (x : Finset U) : 0 < binaryWeight u v x := by
    have hr (k : ℕ) : 0 < risingWeight u v k := Finset.prod_pos fun _ _ => by positivity
    exact mul_pos (hr _) (hr _)
  let q := fun x : Finset U => ENNReal.ofReal (binaryWeight u v x)
  have hq (x : Finset U) : 0 < q x := ENNReal.ofReal_pos.mpr (hw x)
  have h0 : ∑' x, q x ≠ 0 := by
    rw [tsum_fintype]
    exact (lt_of_lt_of_le (hq ∅) (Finset.single_le_sum (fun x _ => (hq x).le)
      (Finset.mem_univ ∅))).ne'
  have ht : ∑' x, q x ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  let p := PMF.normalize q h0 ht
  refine ⟨p, fun x => (PMF.mem_support_normalize_iff h0 ht x).mpr (hq x).ne', ?_⟩
  intro i f hf
  let score := fun x : Finset U =>
    (u + v * Fintype.card U) * bitSign x i - v * signTotal x
  let g := fun x => (p x).toReal * (score x * f x)
  have mass (x) : (p x).toReal = binaryWeight u v x * ((∑' y, q y)⁻¹).toReal := by
    dsimp only [p]
    rw [PMF.normalize_apply, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.toReal_ofReal (hw x).le)
  have he (x : Finset U) (hx : i ∉ x) : g (insert i x) = -g x := by
    have hf' : f (insert i x) = f x := by simpa [flipBit, hx] using hf x
    have hs : binaryWeight u v (insert i x) * score (insert i x) =
        -(binaryWeight u v x * score x) := weight_flip_insert u v i x hx
    dsimp only [g]
    rw [mass, mass, hf']
    have e := congrArg (fun t => ((∑' y, q y)⁻¹).toReal * f x * t) hs
    linarith only [e]
  have hg (x : Finset U) : g (flipBit i x) = -g x := by
    by_cases hx : i ∈ x
    · have e := he (x.erase i) (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hx] at e
      simpa [flipBit, hx] using (show g (x.erase i) = -g x by linarith only [e])
    simpa [flipBit, hx] using he x hx
  have h := Equiv.sum_comp (flipBit i) g
  simp_rw [hg, Finset.sum_neg_distrib] at h
  change (∑ x, g x) = 0
  linarith only [h]

private lemma sign_moment {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (p : PMF (Finset U))
    (hp : BitBalance p u v) (j : U) :
    pmfExpect p (fun x => signTotal x * bitSign x j) =
      (u + v * Fintype.card U) / (u + v) := by
  let A := u + v * Fintype.card U
  let K := pmfExpect p (fun x => signTotal x * bitSign x j)
  let C := fun i => pmfExpect p fun x => bitSign x i * bitSign x j
  have hsum : ∑ i, C i = K := by
    dsimp only [C, K, signTotal]
    simp_rw [Finset.sum_mul]
    exact (pmfExpect_sum p Finset.univ fun i x => bitSign x i * bitSign x j).symm
  have pair (i : U) : A * C i = (if i = j then A - v * K else 0) + v * K := by
    by_cases he : i = j
    · subst i
      have e : C j = 1 := by
        change pmfExpect p _ = 1
        rw [← pmfExpect_const p 1]
        congr 1
        funext x
        by_cases h : j ∈ x <;> norm_num [bitSign, binaryPopulation, inclusionIndicator, h]
      rw [e, ite_eq_left rfl]
      ring
    have e := hp i (fun x => bitSign x j) (fun x => by
      simp only [bitSign, flip_preserves (Ne.symm he)])
    simp only [sub_mul, mul_assoc, pmfExpect_sub, pmfExpect_smul] at e
    rw [ite_eq_right he, zero_add]
    exact sub_eq_zero.mp e
  have eq : A * K = (A - v * K) + Fintype.card U * (v * K) := by
    calc
      A * K = ∑ i, A * C i := by rw [← Finset.mul_sum, hsum]
      _ = _ := by simp [pair, Finset.sum_add_distrib]
  apply (eq_div_iff (by positivity : u + v ≠ 0)).mpr
  change K * (u + v) = A
  dsimp only [A] at eq ⊢
  linarith only [eq]

private lemma sign_sum_moment {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (p : PMF (Finset U)) (hp : BitBalance p u v) (s : Finset U) :
    pmfExpect p (fun x => signTotal x * ∑ j ∈ s, bitSign x j) =
      s.card * ((u + v * Fintype.card U) / (u + v)) := by
  simp only [Finset.mul_sum]
  rw [pmfExpect_sum p s (fun j x => signTotal x * bitSign x j)]
  simp only [sign_moment hu hv p hp, Finset.sum_const, nsmul_eq_mul]

/-- Conditional mean on a binary population for the finite prior. -/
private noncomputable def binaryPredictor (u v : ℝ) (s x : Finset U) : ℝ :=
  1 / 2 + (u + v * Fintype.card U) / (u + v * s.card) *
    (∑ i ∈ s, bitSign x i) / (2 * Fintype.card U)

private lemma binary_mean (hN : 0 < Fintype.card U) (x : Finset U) :
    populationMean (binaryPopulation x) =
      1 / 2 + signTotal x / (2 * Fintype.card U) := by
  rw [sign_total_card]
  simp only [populationMean, binaryPopulation, ← card_sample_eq_sum_indicator]
  have : (Fintype.card U : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma predictor_cross {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hN : 0 < Fintype.card U) (p : PMF (Finset U)) (hp : BitBalance p u v)
    (s : Finset U) (f : Finset U → ℝ) (hf : ∀ i ∉ s, ∀ x, f (flipBit i x) = f x) :
    pmfExpect p (fun x => (populationMean (binaryPopulation x) -
      binaryPredictor u v s x) * f x) = 0 := by
  let A := u + v * Fintype.card U
  let B := u + v * s.card
  have hb : 0 < B := by dsimp [B]; positivity
  let g := fun (i : U) (x : Finset U) => (A * bitSign x i - v * signTotal x) * f x
  have e : pmfExpect p (fun x => ∑ i ∈ sᶜ, g i x) = 0 := by
    rw [pmfExpect_sum p sᶜ g]
    exact Finset.sum_eq_zero fun i hi => hp i f (hf i (Finset.mem_compl.mp hi))
  have ee (x : Finset U) :
      ∑ i ∈ sᶜ, g i x = (B * signTotal x - A * ∑ i ∈ s, bitSign x i) * f x := by
    have ez : ∑ i ∈ sᶜ, bitSign x i = signTotal x - ∑ i ∈ s, bitSign x i :=
      eq_sub_of_add_eq (Finset.sum_compl_add_sum s _)
    simp only [g, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ez,
      Finset.sum_const, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s), nsmul_eq_mul]
    dsimp only [A, B]
    ring
  have hs : (2 : ℝ) * Fintype.card U * B ≠ 0 := by positivity
  apply mul_left_cancel₀ hs
  rw [mul_zero, ← pmfExpect_smul, ← e]
  congr 1
  funext x
  rw [ee, binary_mean hN]
  change 2 * (Fintype.card U : ℝ) * B *
    ((1 / 2 + signTotal x / (2 * Fintype.card U) -
      (1 / 2 + A / B * (∑ i ∈ s, bitSign x i) / (2 * Fintype.card U))) * f x) = _
  field_simp
  ring

private lemma predictor_flip (u v : ℝ) (s x : Finset U) {i : U} (hi : i ∉ s) :
    binaryPredictor u v s (flipBit i x) = binaryPredictor u v s x := by
  have e : ∑ j ∈ s, bitSign (flipBit i x) j = ∑ j ∈ s, bitSign x j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : j ≠ i := by rintro rfl; exact hi hj
    simp only [bitSign, flip_preserves h]
  simp only [binaryPredictor, e]

private lemma predictor_risk {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hN : 0 < Fintype.card U) (p : PMF (Finset U)) (hp : BitBalance p u v)
    (s : Finset U) :
    pmfExpect p (fun x => (binaryPredictor u v s x - populationMean (binaryPopulation x)) ^ 2) =
      (Fintype.card U - (u + v * Fintype.card U) / (u + v * s.card) * s.card) *
        ((u + v * Fintype.card U) / (u + v)) / (4 * (Fintype.card U : ℝ) ^ 2) := by
  let N := (Fintype.card U : ℝ)
  let a := (u + v * Fintype.card U) / (u + v * s.card)
  let k := (u + v * Fintype.card U) / (u + v)
  let z := fun x : Finset U => ∑ i ∈ s, bitSign x i
  let t := binaryPredictor u v s
  let m := fun x : Finset U => populationMean (binaryPopulation x)
  have orth := predictor_cross hu hv hN p hp s (fun x => t x - 1 / 2)
    (fun i hi x => by simp only [t, predictor_flip u v s x hi])
  have hsum : pmfExpect p (fun x => signTotal x * signTotal x) = N * k := by
    simpa only [Finset.card_univ, signTotal] using sign_sum_moment hu hv p hp Finset.univ
  have hsub : pmfExpect p (fun x => signTotal x * z x) = s.card * k :=
    sign_sum_moment hu hv p hp s
  have h₀ : (0 : ℝ) < N := by dsimp only [N]; positivity
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = pmfExpect p (fun x => signTotal x * signTotal x) -
        a * pmfExpect p (fun x => signTotal x * z x) -
        4 * N ^ 2 * pmfExpect p (fun x => (m x - t x) * (t x - 1 / 2)) := by
      rw [mul_comm (pmfExpect _ _), ← pmfExpect_smul, ← pmfExpect_smul,
        ← pmfExpect_sub, ← pmfExpect_smul, ← pmfExpect_sub]
      congr 1
      funext x
      change 4 * N ^ 2 * (t x - m x) ^ 2 =
        signTotal x * signTotal x - a * (signTotal x * z x) -
          4 * N ^ 2 * ((m x - t x) * (t x - 1 / 2))
      rw [show t x = 1 / 2 + a * z x / (2 * N) from rfl,
        show m x = 1 / 2 + signTotal x / (2 * N) from binary_mean hN x]
      field_simp
      ring
    _ = _ := by
      change _ - a * _ - 4 * N ^ 2 * _ = (N - a * s.card) * k
      dsimp only [m]
      rw [hsum, hsub, orth]
      ring

/-- Use the prior corresponding to budget `n`, even for a sample of another size. -/
private noncomputable def meanPredictor (n : ℕ) (s x : Finset U) : ℝ :=
  let N := Fintype.card U
  let d := meanShrinkage N n
  binaryPredictor (N * d) (N - n - d : ℝ) s x

private lemma size_constant {N n : ℕ} (hn : 0 < n) (h : n < N) :
    let d := meanShrinkage N n
    (N * d + (N - n - d : ℝ) * N) / (N * d + (N - n - d : ℝ)) =
      N * d / (n + d) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn.trans h
  have hd := shrink_pos hn h
  have hv := gap_nonneg hn h
  have he := shrink_sq hn h
  dsimp only
  field_simp
  linarith only [he]

private lemma mean_predictor_risk {n : ℕ} (hn : 0 < n) (h : n < Fintype.card U)
    (p : PMF (Finset U)) (hp : BitBalance p (Fintype.card U * meanShrinkage (Fintype.card U) n)
      (Fintype.card U - n - meanShrinkage (Fintype.card U) n : ℝ)) (s : Finset U) :
    pmfExpect p (fun x => (meanPredictor n s x - populationMean (binaryPopulation x)) ^ 2) =
      meanSizeBound (Fintype.card U) n s.card := by
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn.trans h
  have hd := shrink_pos hn h
  have hb := size_denom_pos hn h s.card
  have hu := mul_pos hN hd
  simp only [meanPredictor, meanSizeBound]
  rw [predictor_risk hu (gap_nonneg hn h) (hn.trans h) p hp s, size_constant hn h]
  field_simp
  ring

omit [DecidableEq U] in
private lemma survey_expect_congr (p : PMF (Finset U)) {f g : Finset U → ℝ}
    (h : ∀ s ∈ p.support, f s = g s) : pmfExpect p f = pmfExpect p g := by
  unfold pmfExpect
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ p.support
  · rw [h s hs]
  have h0 : p s = 0 := not_ne_iff.mp (fun e => hs ((p.mem_support_iff s).mpr e))
  simp [h0]

omit [DecidableEq U] in
private lemma survey_expect_zero (p : PMF (Finset U)) {f : Finset U → ℝ}
    (hf : ∀ s, 0 ≤ f s) (hz : pmfExpect p f = 0) (s) (hs : s ∈ p.support) : f s = 0 := by
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ => mul_nonneg (ENNReal.toReal_nonneg (a := p t)) (hf t))).mp hz s
      (Finset.mem_univ _)
  exact (mul_eq_zero.mp eq).resolve_left
    (ENNReal.toReal_pos ((p.mem_support_iff s).mp hs) (p.apply_ne_top s)).ne'

private lemma binary_risk_split {n : ℕ} (hn : 0 < n) (h : n < Fintype.card U)
    (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ) (ht : UsesSampleResponses D T) :
    ∃ p : PMF (Finset U), (∀ x, x ∈ p.support) ∧
      pmfExpect p (fun x => surveyMeanRisk D T (binaryPopulation x)) =
        pmfExpect D (fun s => meanSizeBound (Fintype.card U) n s.card) +
          pmfExpect D (fun s => pmfExpect p fun x =>
            (T (binaryPopulation x) s - meanPredictor n s x) ^ 2) := by
  let N := Fintype.card U
  let d := meanShrinkage N n
  let u := N * d
  let v := (N - n - d : ℝ)
  have hu : 0 < u := mul_pos (by exact_mod_cast hn.trans h) (shrink_pos hn h)
  have hv : 0 ≤ v := gap_nonneg hn h
  obtain ⟨p, hfull, hp⟩ := exists_bit_balance (U := U) u v hu hv
  refine ⟨p, hfull, ?_⟩
  let r := fun x s => (T (binaryPopulation x) s - populationMean (binaryPopulation x)) ^ 2
  have swap : pmfExpect p (fun x => pmfExpect D (r x)) =
      pmfExpect D (fun s => pmfExpect p (fun x => r x s)) := by
    simp only [pmfExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [show pmfExpect p (fun x => surveyMeanRisk D T (binaryPopulation x)) = _
      from swap, ← pmfExpect_add]
  refine survey_expect_congr D fun s hs => ?_
  let f := fun x => T (binaryPopulation x) s - meanPredictor n s x
  have hf (i : U) (hi : i ∉ s) (x) : f (flipBit i x) = f x := by
    refine congrArg₂ (· - ·) (ht s hs _ _ ?_) (predictor_flip u v s x hi)
    intro j hj
    exact flip_preserves (by rintro rfl; exact hi hj) x
  have he := predictor_cross hu hv (hn.trans h) p hp s f hf
  let e := fun x => populationMean (binaryPopulation x) - binaryPredictor u v s x
  have equality : (fun x => r x s) = fun x =>
      (meanPredictor n s x - populationMean (binaryPopulation x)) ^ 2 + f x ^ 2 -
        2 * (e x * f x) := by
    funext x
    dsimp only [r, e, f]
    change _ = _ + _ - 2 * ((populationMean (binaryPopulation x) - meanPredictor n s x) * _)
    ring
  rw [equality, pmfExpect_sub, pmfExpect_add, pmfExpect_smul, mean_predictor_risk hn h p hp s]
  change _ - 2 * pmfExpect p (fun x => e x * f x) = _
  rw [show pmfExpect p (fun x => e x * f x) = 0 from he, mul_zero, sub_zero]

/-- Some binary population incurs at least the design average of the size bound.
This holds without imposing any restriction on the design's expected size. -/
theorem exists_binary_surveyMeanRisk_ge_sizeBound
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: The rule uses only sampled responses.
    (ht : UsesSampleResponses D T) :
    ∃ x : Finset U,
      pmfExpect D (fun s =>
        meanSizeBound (Fintype.card U) n s.card) ≤
      surveyMeanRisk D T (binaryPopulation x) := by
  obtain ⟨p, _, he⟩ := binary_risk_split hn h D T ht
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun a => surveyMeanRisk D T (binaryPopulation a)) Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hi := pmfExpect_mono p (f := fun a => surveyMeanRisk D T (binaryPopulation a))
    (g := fun _ => surveyMeanRisk D T (binaryPopulation x)) (fun a => hx a (Finset.mem_univ _))
  rw [pmfExpect_const, he] at hi
  exact le_trans (le_add_of_nonneg_right (pmfExpect_nonneg _ fun _ =>
    pmfExpect_nonneg _ fun _ => sq_nonneg _)) hi

/-! ## The expected budget -/

/-- Magnitude of the slope of the size bound at the budget. -/
noncomputable def meanBudgetSlope (N n : ℕ) : ℝ :=
  let d := meanShrinkage N n
  N * d ^ 2 / (4 * (N - n : ℝ) * (n + d) ^ 3)

/-- The nonnegative curvature term in the size comparison. It vanishes for
all sizes at budget `N - 1`, so the equality argument then needs a separate step. -/
noncomputable def meanSizeExcess (N n m : ℕ) : ℝ :=
  let d := meanShrinkage N n
  meanBudgetSlope N n * (N - n - d : ℝ) * (m - n : ℝ) ^ 2 /
    (N * d + (N - n - d : ℝ) * m)

section Budget

variable {N n : ℕ}

private lemma budget_slope_pos (hn : 0 < n) (h : n < N) : 0 < meanBudgetSlope N n := by
  have hd := shrink_pos hn h
  have hN : 0 < N := hn.trans h
  have h' : (n : ℝ) < N := by exact_mod_cast h
  unfold meanBudgetSlope
  dsimp only
  positivity

private lemma size_excess_nonneg (hn : 0 < n) (h : n < N) (m : ℕ) :
    0 ≤ meanSizeExcess N n m :=
  div_nonneg (mul_nonneg (mul_nonneg (budget_slope_pos hn h).le
    (gap_nonneg hn h)) (sq_nonneg _)) (size_denom_pos hn h m).le

/-- Exact tangent and nonnegative remainder for the Bayes risk at size `m`. -/
theorem meanSizeBound_decomposition
    (N n m : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < N) :
    meanSizeBound N n m = minimaxMeanValue N n +
      meanBudgetSlope N n * (n - m : ℝ) +
      meanSizeExcess N n m := by
  have hd := shrink_pos hn h
  have hb := size_denom_pos hn h m
  have hv := gap_nonneg hn h
  have hN : 0 < N := hn.trans h
  have h' : (n : ℝ) < N := by exact_mod_cast h
  simp only [meanSizeBound, minimaxMeanValue, meanBudgetSlope, meanSizeExcess]
  field_simp [hb.ne']
  ring

omit [DecidableEq U] in
private lemma mean_size_comparison (D : SamplingDesign U)
    (hn : 0 < n) (h : n < Fintype.card U) :
    pmfExpect D (fun s => meanSizeBound (Fintype.card U) n s.card) =
      minimaxMeanValue (Fintype.card U) n + meanBudgetSlope (Fintype.card U) n *
        (n - pmfExpect D (fun s => (s.card : ℝ))) +
          pmfExpect D (fun s => meanSizeExcess (Fintype.card U) n s.card) := by
  simp only [meanSizeBound_decomposition _ _ _ hn h, pmfExpect_add, pmfExpect_smul,
    pmfExpect_sub, pmfExpect_const]

omit [DecidableEq U] in
/-- Unused budget and variation in sample size both have nonnegative cost. -/
theorem minimaxMeanValue_le_expected_sizeBound
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    -- USER-INPUT: Expected sample size respects the budget.
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n) :
    minimaxMeanValue (Fintype.card U) n ≤
      pmfExpect D (fun s =>
        meanSizeBound (Fintype.card U) n s.card) := by
  rw [mean_size_comparison D hn h]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (budget_slope_pos hn h).le (sub_nonneg.mpr hb))) (le_add_of_nonneg_right
      (pmfExpect_nonneg D fun s => size_excess_nonneg hn h s.card))

/-- Every design meeting the expected budget and every observable rule have a
binary population with risk at least the minimax value. -/
theorem exists_binary_surveyMeanRisk_ge_minimax
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    -- USER-INPUT: Expected sample size respects the budget.
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: The rule uses only sampled responses.
    (ht : UsesSampleResponses D T) :
    ∃ x : Finset U, minimaxMeanValue (Fintype.card U) n ≤
      surveyMeanRisk D T (binaryPopulation x) := by
  obtain ⟨x, hx⟩ := exists_binary_surveyMeanRisk_ge_sizeBound D n hn h T ht
  exact ⟨x, (minimaxMeanValue_le_expected_sizeBound D n hn h hb).trans hx⟩

omit [DecidableEq U] in
private lemma size_equality (D : SamplingDesign U) (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (he : pmfExpect D (fun s => meanSizeBound (Fintype.card U) n s.card) ≤
      minimaxMeanValue (Fintype.card U) n) :
    pmfExpect D (fun s => (s.card : ℝ)) = n ∧
      (n + 1 < Fintype.card U → ∀ s ∈ D.support, s.card = n) := by
  have hc := budget_slope_pos hn h
  let g := fun s : Finset U => meanSizeExcess (Fintype.card U) n s.card
  have hg (s) : 0 ≤ g s := size_excess_nonneg hn h _
  have hge := pmfExpect_nonneg D hg
  rw [mean_size_comparison D hn h] at he
  have hm : pmfExpect D (fun s => (s.card : ℝ)) = n := by
    apply le_antisymm hb
    by_contra! hl
    dsimp only [g] at hge
    linarith only [he, hge, mul_pos hc (sub_pos.mpr hl)]
  rw [hm, sub_self, mul_zero, add_zero] at he
  have hz : pmfExpect D g = 0 := by
    apply le_antisymm _ hge
    dsimp only [g]
    linarith only [he]
  refine ⟨hm, fun hl s hs => ?_⟩
  by_contra hne
  have heq := survey_expect_zero D hg hz s hs
  have hd : (s.card : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  exact (div_pos (mul_pos (mul_pos hc (sub_pos.mpr (shrink_lt_gap hn hl)))
    (sq_pos_of_ne_zero hd)) (size_denom_pos hn h s.card)).ne' heq

end Budget

/-! ## Equality forces a fixed size and determines every binary prediction -/

private lemma binary_optimum {n : ℕ} (D : SamplingDesign U)
    (hn : 0 < n) (h : n < Fintype.card U)
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (T : (U → ℝ) → Finset U → ℝ) (ht : UsesSampleResponses D T)
    (hr : ∀ x, surveyMeanRisk D T (binaryPopulation x) ≤ minimaxMeanValue (Fintype.card U) n) :
    (∀ x, surveyMeanRisk D T (binaryPopulation x) = minimaxMeanValue (Fintype.card U) n) ∧
    (∀ s ∈ D.support, ∀ x, T (binaryPopulation x) s = meanPredictor n s x) ∧
    pmfExpect D (fun s => (s.card : ℝ)) = n ∧
    (n + 1 < Fintype.card U → ∀ s ∈ D.support, s.card = n) := by
  obtain ⟨p, hfull, he⟩ := binary_risk_split hn h D T ht
  let V := minimaxMeanValue (Fintype.card U) n
  let R := fun x => surveyMeanRisk D T (binaryPopulation x)
  let L := fun s : Finset U => meanSizeBound (Fintype.card U) n s.card
  let g := fun s x => (T (binaryPopulation x) s - meanPredictor n s x) ^ 2
  have hg (s : Finset U) (x) : 0 ≤ g s x := sq_nonneg _
  have hv (s : Finset U) : 0 ≤ pmfExpect p (g s) := pmfExpect_nonneg p (hg s)
  have hlow : V ≤ pmfExpect D L := minimaxMeanValue_le_expected_sizeBound D n hn h hb
  have hhigh : pmfExpect p R ≤ V := by
    simpa only [pmfExpect_const] using pmfExpect_mono p (f := R) (g := fun _ => V) hr
  change pmfExpect p R = pmfExpect D L + pmfExpect D (fun s => pmfExpect p (g s)) at he
  have hz := pmfExpect_nonneg D hv
  have er : pmfExpect p (fun x => V - R x) = 0 := by
    rw [pmfExpect_sub, pmfExpect_const]
    linarith only [he, hz, hhigh, hlow]
  have ef : pmfExpect D (fun s => pmfExpect p (g s)) = 0 := by
    linarith only [he, hz, hhigh, hlow]
  refine ⟨fun x => ?_, fun s hs x => ?_, size_equality D hn h hb ?_⟩
  · exact (sub_eq_zero.mp (survey_expect_zero p (fun y => sub_nonneg.mpr (hr y))
      er x (hfull x))).symm
  · have es := survey_expect_zero D hv ef s hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (survey_expect_zero p (hg s) es x (hfull x)))
  change pmfExpect D L ≤ V
  linarith only [he, hz, hhigh]

private lemma predictor_at_size {n : ℕ} (hn : 0 < n) (h : n < Fintype.card U)
    (s x : Finset U) (hs : s.card = n) :
    meanPredictor n s x = shrunkenSampleMean n (binaryPopulation x) s := by
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn.trans h
  have hd := shrink_pos hn h
  have hb := size_denom_pos hn h n
  simp only [meanPredictor, binaryPredictor, bitSign, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hs, shrunkenSampleMean]
  have hv := gap_nonneg hn h
  field_simp [hb.ne']
  ring

private lemma one_omission_shrink {n N : ℕ} (hn : 0 < n) (hc : n + 1 = N) :
    meanShrinkage N n = 1 := by
  subst N
  exact shrink_one hn

private lemma predictor_empty {n : ℕ} (hn : 0 < n) (hc : n + 1 = Fintype.card U)
    (s : Finset U) :
    meanPredictor n s ∅ = 1 / 2 - s.card / (2 * Fintype.card U : ℝ) := by
  have e : (Fintype.card U : ℝ) = n + 1 := by exact_mod_cast hc.symm
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by rw [e]; positivity
  have hz : (Fintype.card U : ℝ) - n - 1 = 0 := by linarith only [e]
  have hs : ∑ i ∈ s, bitSign ∅ i = -(s.card : ℝ) := by
    simp [bitSign, binaryPopulation, inclusionIndicator]
  simp only [meanPredictor, one_omission_shrink hn hc, binaryPredictor, hz, zero_mul, mul_one,
    add_zero, div_self h0, hs, one_mul, neg_div]
  ring

/-- At the last budget the size bound is affine. The all-zero population still
forces the number missed to have variance zero. -/
private lemma fixed_at_one_omission {n : ℕ} (D : SamplingDesign U) (hn : 0 < n)
    (hc : n + 1 = Fintype.card U) (T : (U → ℝ) → Finset U → ℝ)
    (hm : pmfExpect D (fun s => (s.card : ℝ)) = n)
    (ht : ∀ s ∈ D.support, ∀ x, T (binaryPopulation x) s = meanPredictor n s x)
    (hr : surveyMeanRisk D T (binaryPopulation ∅) = minimaxMeanValue (Fintype.card U) n) :
    ∀ s ∈ D.support, s.card = n := by
  let N := (Fintype.card U : ℝ)
  have e : N = n + 1 := by dsimp only [N]; exact_mod_cast hc.symm
  have h0 : 0 < N := by rw [e]; positivity
  let z := binaryPopulation (∅ : Finset U)
  have hz : populationMean z = 0 := by
    simp [z, populationMean, binaryPopulation, inclusionIndicator]
  have he : pmfExpect D (fun s => ((s.card : ℝ) - n) ^ 2) =
      4 * N ^ 2 * surveyMeanRisk D T z +
        2 * (pmfExpect D (fun s => (s.card : ℝ)) - n) - 1 := by
    conv_rhs =>
      rw [surveyMeanRisk, hz, ← pmfExpect_smul, ← pmfExpect_const D (n : ℝ),
        ← pmfExpect_sub, ← pmfExpect_smul, ← pmfExpect_add, ← pmfExpect_const D 1,
        ← pmfExpect_sub]
    refine survey_expect_congr D fun s hs => ?_
    have hp : T z s = 1 / 2 - s.card / (2 * N : ℝ) :=
      (ht s hs ∅).trans (predictor_empty hn hc s)
    rw [hp, e]
    field_simp
    ring
  have he' : pmfExpect D (fun s => ((s.card : ℝ) - n) ^ 2) = 0 := by
    change surveyMeanRisk D T z = _ at hr
    rw [he, hm, hr, minimaxMeanValue, one_omission_shrink hn hc, e]
    field_simp
    ring
  intro s hs
  have hzero := survey_expect_zero D (fun _ => sq_nonneg _) he' s hs
  have hreal : (s.card : ℝ) = n := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  exact_mod_cast hreal

/-- To attain the value even just on binary populations, a rule must use
the full budget on every possible sample and agree there with shrinkage.
All binary populations then have exactly the same risk. -/
theorem binary_surveyMeanRisk_equality
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    -- USER-INPUT: Expected sample size respects the budget.
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: The rule uses only sampled responses.
    (ht : UsesSampleResponses D T)
    -- USER-INPUT: All binary risks meet the sharp bound.
    (hr : ∀ x, surveyMeanRisk D T (binaryPopulation x) ≤
      minimaxMeanValue (Fintype.card U) n) :
    (∀ s ∈ D.support, s.card = n) ∧
      (∀ s ∈ D.support, ∀ x, T (binaryPopulation x) s =
        shrunkenSampleMean n (binaryPopulation x) s) ∧
      ∀ x, surveyMeanRisk D T (binaryPopulation x) =
        minimaxMeanValue (Fintype.card U) n := by
  obtain ⟨he, ht', hm, hf⟩ := binary_optimum D hn h hb T ht hr
  have fixed : ∀ s ∈ D.support, s.card = n := by
    rcases eq_or_lt_of_le (show n + 1 ≤ Fintype.card U from h) with hc | hc
    · exact fixed_at_one_omission D hn hc T hm ht' (he ∅)
    exact hf hc
  exact ⟨fixed, fun s hs x => (ht' s hs x).trans
    (predictor_at_size hn h s x (fixed s hs)), he⟩

/-! ## Exact risk under simple random sampling -/

omit [DecidableEq U] in
private lemma midpoint_ss [Nonempty U] (y : U → ℝ) :
    ∑ i, (y i - 1 / 2) ^ 2 = ∑ i, (y i - populationMean y) ^ 2 +
      Fintype.card U * (populationMean y - 1 / 2) ^ 2 := by
  have h (i) : (y i - 1 / 2) ^ 2 = (y i - populationMean y) ^ 2 +
      2 * (populationMean y - 1 / 2) * (y i - populationMean y) +
        (populationMean y - 1 / 2) ^ 2 := by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_populationMean,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma shrink_coefficient {N n : ℕ} (hn : 0 < n) (h : n < N) :
    let d := meanShrinkage N n
    (n / (n + d)) ^ 2 * (1 - (n : ℝ) / N) * (N - 1 : ℝ)⁻¹ / n =
      d ^ 2 / (n + d) ^ 2 * (N : ℝ)⁻¹ := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans hN
  have hd := shrink_pos hn h
  dsimp only
  field_simp
  linarith only [shrink_sq hn h]

/-- For simple random sampling the risk is proportional to the mean square
about the midpoint, with the exact finite-population correction. -/
theorem surveyMeanRisk_shrunkenSampleMean_srs
    (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    (y : U → ℝ) :
    surveyMeanRisk (simpleRandomSampling n h.le)
      (shrunkenSampleMean n) y =
        meanShrinkage (Fintype.card U) n ^ 2 /
          (n + meanShrinkage (Fintype.card U) n) ^ 2 *
          populationMean (fun i => (y i - 1 / 2) ^ 2) := by
  let N := Fintype.card U
  let d := meanShrinkage N n
  let D : SamplingDesign U := simpleRandomSampling n h.le
  let a := (n : ℝ) / (n + d)
  let b := d / (2 * (n + d)) - populationMean y
  let f := fun s => a * sampleMean y s + b
  have hd : 0 < d := shrink_pos hn h
  have : Nonempty U := Fintype.card_pos_iff.mp (hn.trans h)
  have em : pmfExpect D f = a * populationMean y + b := by
    dsimp only [f, D]
    rw [pmfExpect_add, pmfExpect_smul, pmfExpect_const, srs_sampleMean_unbiased n h.le hn.ne']
  have var : pmfVar D f = d ^ 2 / (n + d) ^ 2 *
      ((N : ℝ)⁻¹ * ∑ i, (y i - populationMean y) ^ 2) := by
    dsimp only [f, D]
    rw [pmfVar_add_const, pmfVar_smul, srs_sampleMean_variance n h.le hn.ne']
    dsimp only [populationVariance, a]
    have eh : (n / (n + d)) ^ 2 * (1 - (n : ℝ) / N) * (N - 1 : ℝ)⁻¹ / n =
        d ^ 2 / (n + d) ^ 2 * (N : ℝ)⁻¹ := shrink_coefficient hn h
    change _ * ((1 - (n : ℝ) / N) * ((N - 1 : ℝ)⁻¹ * _) / n) = _
    rw [← mul_assoc (d ^ 2 / (n + d) ^ 2), ← eh]
    ring
  have he : surveyMeanRisk D (shrunkenSampleMean n) y = pmfExpect D (fun s => f s ^ 2) := by
    refine survey_expect_congr D fun s hs => congrArg (· ^ (2 : ℕ)) ?_
    have hs' : s.card = n := mem_support_simpleRandomSampling.mp hs
    change ((∑ i ∈ s, y i) + d / 2) / (n + d) - populationMean y =
      a * sampleMean y s + b
    rw [sampleMean, hs']
    dsimp only [a, b]
    field_simp
    ring
  have e₂ : (a * populationMean y + b) ^ 2 = d ^ 2 / (n + d) ^ 2 *
      (populationMean y - 1 / 2) ^ 2 := by
    dsimp only [a, b]
    field_simp
    ring
  have hN : (0 : ℝ) < N := by exact_mod_cast hn.trans h
  rw [pmfVar_eq_expect_sq_sub_sq, em, e₂] at var
  change surveyMeanRisk D _ _ = d ^ 2 / (n + d) ^ 2 *
    ((N : ℝ)⁻¹ * ∑ i, (y i - 1 / 2) ^ 2)
  rw [he, sub_eq_iff_eq_add.mp var, midpoint_ss]
  change _ = _ * ((N : ℝ)⁻¹ * (_ + (N : ℝ) * _))
  field_simp

/-- Every binary population has risk exactly equal to the minimax value. -/
theorem surveyMeanRisk_shrunkenSampleMean_binary
    (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    (x : Finset U) :
    surveyMeanRisk (simpleRandomSampling n h.le)
      (shrunkenSampleMean n) (binaryPopulation x) =
        minimaxMeanValue (Fintype.card U) n := by
  have : Nonempty U := Fintype.card_pos_iff.mp (hn.trans h)
  have h0 : (fun i => (binaryPopulation x i - 1 / 2) ^ 2) = fun _ => (1 : ℝ) / 4 := by
    funext i
    by_cases hi : i ∈ x <;> norm_num [binaryPopulation, inclusionIndicator, hi]
  rw [surveyMeanRisk_shrunkenSampleMean_srs n hn h, h0, populationMean_const,
    minimaxMeanValue, div_mul_div_comm, mul_one, mul_comm _ (4 : ℝ)]

/-- Shrinkage under simple random sampling meets the risk bound throughout
the unit box, including nonbinary responses. -/
theorem surveyMeanRisk_shrunkenSampleMean_le
    (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    (y : U → ℝ)
    -- USER-INPUT: Responses lie in the unit interval.
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    surveyMeanRisk (simpleRandomSampling n h.le)
      (shrunkenSampleMean n) y ≤
        minimaxMeanValue (Fintype.card U) n := by
  have : Nonempty U := Fintype.card_pos_iff.mp (hn.trans h)
  have hm : populationMean (fun i => (y i - 1 / 2) ^ 2) ≤ 1 / 4 := by
    rw [← populationMean_const (U := U) (1 / 4)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact show (y i - 1 / 2) ^ 2 ≤ 1 / 4 by
      nlinarith only [mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2)]
  rw [surveyMeanRisk_shrunkenSampleMean_srs n hn h, minimaxMeanValue]
  apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
  exact le_of_eq (by rw [div_mul_div_comm, mul_one, mul_comm _ (4 : ℝ)])

/-! ## The inclusion probabilities of optimal designs -/

private lemma moment_risk (D : SamplingDesign U) (n : ℕ) (y : U → ℝ) :
    let d := meanShrinkage (Fintype.card U) n
    let a := n + d
    let b := d / (2 * a) - populationMean y
    surveyMeanRisk D (shrunkenSampleMean n) y =
      b ^ 2 + (∑ i, 2 * b * y i / a * inclusionProb D i) +
        ∑ i, ∑ j, y i * y j / a ^ 2 * pairInclusionProb D i j := by
  let d := meanShrinkage (Fintype.card U) n
  let a := n + d
  let b := d / (2 * a) - populationMean y
  let z := fun i s => y i / a * inclusionIndicator i s
  have he (s : Finset U) : shrunkenSampleMean n y s - populationMean y = b + ∑ i, z i s := by
    change ((∑ i ∈ s, y i) + d / 2) / a - populationMean y = _
    rw [sum_sample_eq_sum_indicator]
    have hz : ∑ i, z i s = (∑ i, inclusionIndicator i s * y i) / a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z]
      ring_nf
    rw [hz]
    dsimp only [b]
    ring_nf
  let lhs := fun i s => 2 * b * y i / a * inclusionIndicator i s
  let rhs := fun i j s => y i * y j / a ^ 2 * (inclusionIndicator i s * inclusionIndicator j s)
  have hexp (s : Finset U) : (shrunkenSampleMean n y s - populationMean y) ^ 2 =
      b ^ 2 + (∑ i, lhs i s) + ∑ i, ∑ j, rhs i j s := by
    rw [he, show (b + ∑ i, z i s) ^ 2 = b ^ 2 +
      2 * b * (∑ i, z i s) + (∑ i, z i s) * ∑ i, z i s by ring_nf]
    rw [Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [lhs, z]
      ring_nf
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [rhs, z]
    ring_nf
  change pmfExpect D (fun s => (shrunkenSampleMean n y s - populationMean y) ^ 2) = _
  simp only [hexp, pmfExpect_add, pmfExpect_const]
  rw [pmfExpect_sum D Finset.univ lhs,
    pmfExpect_sum D Finset.univ (fun i s => ∑ j, rhs i j s)]
  have hr (i) := pmfExpect_sum D Finset.univ (rhs i)
  simp only [hr]
  simp only [lhs, rhs, pmfExpect_smul, inclusionProb, pairInclusionProb]
  rfl

/-- Matching the first two inclusion probabilities suffices to transfer the
risk of the affine rule, even for nonbinary responses. -/
theorem surveyMeanRisk_eq_srs_of_matches
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The sample size is feasible.
    (h : n ≤ Fintype.card U)
    -- USER-INPUT: Both orders of inclusion match SRS.
    (hm : MatchesSRSInclusions D n)
    (y : U → ℝ) :
    surveyMeanRisk D (shrunkenSampleMean n) y =
      surveyMeanRisk (simpleRandomSampling n h)
        (shrunkenSampleMean n) y := by
  have e (i) : inclusionProb D i = inclusionProb (simpleRandomSampling n h) i :=
    (hm.1 i).trans (srs_inclusionProb n h i).symm
  have f (i j) : pairInclusionProb D i j =
      pairInclusionProb (simpleRandomSampling n h) i j := by
    by_cases he : i = j
    · subst i
      rw [pairInclusionProb_self, pairInclusionProb_self, e]
    exact (hm.2 i j he).trans (srs_pairInclusionProb n h he).symm
  simp only [moment_risk D, moment_risk (simpleRandomSampling n h), e, f]

private lemma single_risk (D : SamplingDesign U) (n : ℕ) (i : U) :
    let d := meanShrinkage (Fintype.card U) n
    let a := n + d
    let b := d / (2 * a) - (Fintype.card U : ℝ)⁻¹
    surveyMeanRisk D (shrunkenSampleMean n) (binaryPopulation {i}) =
      b ^ 2 + (2 * b / a + 1 / a ^ 2) * inclusionProb D i := by
  rw [moment_risk]
  simp [populationMean, binaryPopulation, inclusionIndicator, mul_ite, ite_mul, ite_div,
    pairInclusionProb_self, add_mul, add_assoc]

private lemma single_slope_pos {N n : ℕ} (hn : 0 < n) (h : n + 1 < N) :
    let d := meanShrinkage N n
    let a := n + d
    0 < 2 * (d / (2 * a) - (N : ℝ)⁻¹) / a + 1 / a ^ 2 := by
  have h' : n < N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hn.trans h'
  have hd := one_le_shrink hn h'
  have hp := shrink_pos hn h'
  have hv := shrink_lt_gap hn h
  dsimp only
  field_simp
  linarith only [hv, mul_nonneg hN.le (sub_nonneg.mpr hd)]

private lemma pair_risk (D : SamplingDesign U) (n : ℕ) (i j : U) (hij : i ≠ j) :
    let d := meanShrinkage (Fintype.card U) n
    let a := n + d
    let b := d / (2 * a) - populationMean (binaryPopulation {i, j})
    surveyMeanRisk D (shrunkenSampleMean n) (binaryPopulation {i, j}) =
      b ^ 2 + (2 * b / a + 1 / a ^ 2) * (inclusionProb D i + inclusionProb D j) +
        2 / a ^ 2 * pairInclusionProb D i j := by
  let d := meanShrinkage (Fintype.card U) n
  let a := n + d
  let b := d / (2 * a) - populationMean (binaryPopulation {i, j})
  let c := 2 * b / a + 1 / a ^ 2
  have hx (s : Finset U) :
      ∑ k ∈ s, binaryPopulation {i, j} k = inclusionIndicator i s + inclusionIndicator j s := by
    have e (k : U) : binaryPopulation {i, j} k =
        (if k = i then 1 else 0) + (if k = j then 1 else 0 : ℝ) := by
      by_cases hi : k = i
      · subst k
        simp [binaryPopulation, inclusionIndicator, hij]
      simp [binaryPopulation, inclusionIndicator, hi]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', inclusionIndicator]
  have hexp (s) :
      (shrunkenSampleMean n (binaryPopulation {i, j}) s -
        populationMean (binaryPopulation {i, j})) ^ 2 =
        b ^ 2 + c * (inclusionIndicator i s + inclusionIndicator j s) +
          2 / a ^ 2 * (inclusionIndicator i s * inclusionIndicator j s) := by
    change (((∑ k ∈ s, binaryPopulation {i, j} k) + d / 2) / a - _) ^ 2 = _
    rw [hx]
    dsimp only [c, b]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [inclusionIndicator, hi, hj, ite_true, ite_false, div_eq_mul_inv,
        mul_inv_rev] <;> ring_nf
  simp only [surveyMeanRisk, hexp, pmfExpect_add, pmfExpect_const, pmfExpect_smul,
    pairInclusionProb, inclusionProb, c, b, a, d]

/-- Outside the one-omission case, both orders of inclusion probabilities
are forced. Singletons identify the marginals, then pairs identify the joints. -/
theorem matchesSRSInclusions_of_binary_risk
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget leaves at least two units out.
    (h : n + 1 < Fintype.card U)
    -- USER-INPUT: Expected sample size respects the budget.
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n)
    (T : (U → ℝ) → Finset U → ℝ)
    -- USER-INPUT: The rule uses only sampled responses.
    (ht : UsesSampleResponses D T)
    -- USER-INPUT: All binary risks meet the sharp bound.
    (hr : ∀ x, surveyMeanRisk D T (binaryPopulation x) ≤
      minimaxMeanValue (Fintype.card U) n) :
    MatchesSRSInclusions D n := by
  have h' : n < Fintype.card U := by omega
  let S : SamplingDesign U := simpleRandomSampling n h'.le
  obtain ⟨_, ht', he⟩ := binary_surveyMeanRisk_equality D n hn h' hb T ht hr
  have eq (x : Finset U) : surveyMeanRisk D (shrunkenSampleMean n) (binaryPopulation x) =
      surveyMeanRisk S (shrunkenSampleMean n) (binaryPopulation x) := by
    rw [show surveyMeanRisk S (shrunkenSampleMean n) (binaryPopulation x) = _
      from surveyMeanRisk_shrunkenSampleMean_binary n hn h' x, ← he x]
    refine survey_expect_congr D fun s hs => ?_
    rw [ht' s hs x]
  have marg (i : U) : inclusionProb D i = inclusionProb S i := by
    have e := eq {i}
    rw [single_risk, single_risk] at e
    exact mul_left_cancel₀ (single_slope_pos hn h).ne' (add_left_cancel e)
  refine ⟨fun i => (marg i).trans (srs_inclusionProb n h'.le i), fun i j hij => ?_⟩
  have e := eq {i, j}
  simp only [pair_risk D n i j hij, pair_risk S n i j hij, marg] at e
  have hd := shrink_pos hn h'
  have e' : pairInclusionProb D i j = pairInclusionProb S i j :=
    mul_left_cancel₀ (by positivity : (2 : ℝ) / (n + meanShrinkage (Fintype.card U) n) ^ 2 ≠ 0)
      (add_left_cancel e)
  exact e'.trans (srs_pairInclusionProb n h'.le hij)

omit [DecidableEq U] in
/-- If just one unit is missed, imputing the midpoint for it suffices for
any design, including one that always omits the same unit. -/
theorem surveyMeanRisk_le_of_one_omission
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget allows all but one unit.
    (h : n + 1 = Fintype.card U)
    -- USER-INPUT: Every possible sample has size n.
    (hf : ∀ s ∈ D.support, s.card = n)
    (y : U → ℝ)
    -- USER-INPUT: Responses lie in the unit interval.
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    surveyMeanRisk D (shrunkenSampleMean n) y ≤
      minimaxMeanValue (Fintype.card U) n := by
  classical
  let V := minimaxMeanValue (Fintype.card U) n
  have each (s : Finset U) (hs : s ∈ D.support) :
      (shrunkenSampleMean n y s - populationMean y) ^ 2 ≤ V := by
    have hc : sᶜ.card = 1 := by rw [Finset.card_compl, hf s hs]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have ht := Finset.sum_add_sum_compl s y
    rw [hi, Finset.sum_singleton] at ht
    have he : (Fintype.card U : ℝ) = n + 1 := by exact_mod_cast h.symm
    have e : shrunkenSampleMean n y s - populationMean y =
        (1 / 2 - y i) / (n + 1 : ℝ) := by
      simp only [shrunkenSampleMean, one_omission_shrink hn h, populationMean, ← ht, he]
      field_simp
      ring
    rw [e, div_pow]
    simp only [V, minimaxMeanValue, one_omission_shrink hn h, one_pow, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2)]) (sq_nonneg _)
  apply le_trans _ (le_of_eq (pmfExpect_const D V))
  unfold surveyMeanRisk pmfExpect
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ D.support
  · exact mul_le_mul_of_nonneg_left (each s hs) ENNReal.toReal_nonneg
  have h0 : D s = 0 := not_ne_iff.mp (fun e => hs ((D.mem_support_iff s).mpr e))
  simp [h0]

/-- A design meets the minimax bound on the entire box exactly when it uses
the fixed sample size and either misses one unit or matches the first two
inclusion probabilities of simple random sampling. -/
theorem exists_surveyMeanRisk_le_iff
    (D : SamplingDesign U) (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    -- USER-INPUT: Expected sample size respects the budget.
    (hb : pmfExpect D (fun s => (s.card : ℝ)) ≤ n) :
    (∃ T, UsesSampleResponses D T ∧
      ∀ y : U → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
        surveyMeanRisk D T y ≤
          minimaxMeanValue (Fintype.card U) n) ↔
      (∀ s ∈ D.support, s.card = n) ∧
        (n + 1 = Fintype.card U ∨ MatchesSRSInclusions D n) := by
  constructor
  · rintro ⟨T, ht, hr⟩
    have hu := fun x => hr (binaryPopulation x) (binary_mem x)
    refine ⟨(binary_surveyMeanRisk_equality D n hn h hb T ht hu).1, ?_⟩
    rcases eq_or_lt_of_le (show n + 1 ≤ Fintype.card U from h) with hc | hc
    · exact Or.inl hc
    exact Or.inr (matchesSRSInclusions_of_binary_risk D n hn hc hb T ht hu)
  rintro ⟨hf, hm⟩
  refine ⟨shrunkenSampleMean n, usesSampleResponses_shrunkenSampleMean D n, fun y hy => ?_⟩
  rcases hm with hc | hm
  · exact surveyMeanRisk_le_of_one_omission D n hn hc hf y hy
  rw [surveyMeanRisk_eq_srs_of_matches D n h.le hm]
  exact surveyMeanRisk_shrunkenSampleMean_le n hn h y hy

omit [DecidableEq U] in
/-- Joint optimization over every design of expected size at most `n` and
every observable estimator. A common risk bound is feasible exactly at or
above the explicit value. The witness uses simple random sampling. -/
theorem minimaxMeanValue_le_iff
    (n : ℕ)
    -- USER-INPUT: The budget is positive.
    (hn : 0 < n)
    -- USER-INPUT: The budget is below the population size.
    (h : n < Fintype.card U)
    (B : ℝ) :
    minimaxMeanValue (Fintype.card U) n ≤ B ↔
      ∃ (D : SamplingDesign U) (T : (U → ℝ) → Finset U → ℝ),
        pmfExpect D (fun s => (s.card : ℝ)) ≤ n ∧
          UsesSampleResponses D T ∧
          ∀ y : U → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
            surveyMeanRisk D T y ≤ B := by
  classical
  constructor
  · intro hb
    let D : SamplingDesign U := simpleRandomSampling n h.le
    have hf : pmfExpect D (fun s => (s.card : ℝ)) = n := by
      have e : pmfExpect D (fun s => (s.card : ℝ)) = pmfExpect D (fun _ => (n : ℝ)) := by
        refine survey_expect_congr D fun s hs => ?_
        rw [show s.card = n from mem_support_simpleRandomSampling.mp hs]
      rw [e, pmfExpect_const]
    exact ⟨D, shrunkenSampleMean n, hf.le, usesSampleResponses_shrunkenSampleMean D n,
      fun y hy => (surveyMeanRisk_shrunkenSampleMean_le n hn h y hy).trans hb⟩
  rintro ⟨D, T, hb, ht, hr⟩
  obtain ⟨x, he⟩ := exists_binary_surveyMeanRisk_ge_minimax D n hn h hb T ht
  exact he.trans (hr (binaryPopulation x) (binary_mem x))

end StatLean.ExperimentalDesign
