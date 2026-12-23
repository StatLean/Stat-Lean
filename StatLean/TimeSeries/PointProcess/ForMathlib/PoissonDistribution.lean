import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Independence.Basic
import StatLean.TimeSeries.PointProcess.ForMathlib.ExtendedPoisson

/-!
# The Poisson distribution: moments, characterisation, and the binomial connection

This file collects the facts about the Poisson distribution `Po(r)` on `ℕ` (Mathlib's
`ProbabilityTheory.poissonMeasure`) from Chapter 1 of Last–Penrose:

* the mean, the probability generating function, the Laplace transform, the factorial moments
  and the variance — equations (1.7)–(1.11);
* **Proposition 1.1**: `X ∼ Po(r)` if and only if `E[X f(X)] = r E[f(X + 1)]` for every
  `f : ℕ → [0, ∞]`;
* **Proposition 1.2**: for independent `X ∼ Po(r₁)`, `Y ∼ Po(r₂)`, the conditional law of `X`
  given `X + Y = n` is binomial with parameters `n` and `r₁ / (r₁ + r₂)`;
* **Proposition 1.3**: a `p`-thinning `X` of `Z ∼ Po(r)` (the conditional law of `X` given
  `Z = n` is binomial `(n, p)`) and its complement `Z - X` are independent Poisson random
  variables with parameters `p r` and `(1 - p) r`;
* the finite-sum form of Proposition 1.2 (first assertion of Exercise 1.4).

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §1.1, equations (1.7)–(1.11) and
Proposition 1.1; §1.2, Propositions 1.2 and 1.3; §1.5, Exercise 1.4.
(`LP §1.1 (1.7)–(1.11), Prop 1.1; §1.2 Prop 1.2–1.3`.)

**Proof formalization notes.**
* Proposition 1.2 is stated first as the joint identity
  `P(X = k, X + Y = n) = Po(r₁ + r₂){n} · Bin(n, r₁/(r₁ + r₂)){k}`, which needs no positivity
  assumption (for `r₁ + r₂ = 0` the ratio is `0` by Lean's division convention and both sides
  equal `1{k = 0, n = 0}`), and then in the book's conditional form under `0 < r₁ + r₂`.
* In Proposition 1.3 the hypothesis "the conditional distribution of `X` given `Z = n` is
  binomial `(n, p)`" is `HasCondDistrib X Z binomialKernel P`, and the conclusion "`X` and
  `Z - X` are independent Poisson" is the single statement that the pair `(X, Z - X)` has the
  product law `Po(p r) ⊗ Po((1 - p) r)`; `Z - X` is truncated subtraction on `ℕ`, which is the
  true difference because `X ≤ Z` almost surely.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 1: "The Poisson
distribution was derived by Poisson as the limit of binomial probabilities."
-/

open MeasureTheory

open scoped ENNReal NNReal Nat unitInterval ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r r₁ r₂ : ℝ≥0}

/-! ### Moments and transforms: Last–Penrose (1.7)–(1.11) -/

/-- The Poisson weights `e^{-r} r^n / n!` are nonnegative. -/
private lemma poWeight_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ Real.exp (-r) * (r : ℝ) ^ n / n ! := by
  positivity

/-- Lower integrals against `Po(r)` are series. -/
private lemma lintegral_poissonMeasure_tsum (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, g n ∂(poissonMeasure r) =
      ∑' n, ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n !) * g n := by
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The recursion `(n + 1) Po(r){n + 1} = r Po(r){n}` of the Poisson weights. -/
private lemma succ_mul_poWeight (r : ℝ≥0) (n : ℕ) :
    ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ (n + 1) / (n + 1)!) =
      r * ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n !) := by
  rw [← Nat.cast_succ, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul r.coe_nonneg]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The factorial-moment series: `∑ₙ e^{-r} rⁿ/n! · (n)ₖ = rᵏ`. -/
private lemma hasSum_descFactorial (r : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / n ! * (n.descFactorial k : ℝ))
      ((r : ℝ) ^ k) := by
  have hz : ∑ i ∈ Finset.range k,
      Real.exp (-r) * (r : ℝ) ^ i / i ! * (i.descFactorial k : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi)]
      simp
  have hS : HasSum (fun n : ℕ => (r : ℝ) ^ k * Real.exp (-r) * ((r : ℝ) ^ n / n !))
      ((r : ℝ) ^ k * Real.exp (-r) * Real.exp r) := by
    have := (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left
      ((r : ℝ) ^ k * Real.exp (-r))
    simpa only [← Real.exp_eq_exp_ℝ] using this
  have he : (r : ℝ) ^ k * Real.exp (-r) * Real.exp r = (r : ℝ) ^ k := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [he] at hS
  have key := (hasSum_nat_add_iff (f := fun n : ℕ =>
    Real.exp (-r) * (r : ℝ) ^ n / n ! * (n.descFactorial k : ℝ)) (g := (r : ℝ) ^ k) k).1 (by
      convert hS using 1
      funext n
      have hf0 := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at hf0
      have hf : (n ! : ℝ) * ((n + k).descFactorial k : ℝ) = ((n + k)! : ℝ) := by
        exact_mod_cast hf0
      have hD : ((n + k).descFactorial k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 ((Nat.descFactorial_eq_zero_iff_lt).not.2 (by omega))
      have hn : (n ! : ℝ) ≠ 0 := by positivity
      rw [← hf, pow_add]
      field_simp)
  rwa [hz, add_zero] at key

/-- Integration by parts for `Po(r)` (proved here so that the moments can use it). -/
private lemma lintegral_natCast_mul_aux (r : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * f n ∂(poissonMeasure r) = r * ∫⁻ n, f (n + 1) ∂(poissonMeasure r) := by
  rw [lintegral_poissonMeasure_tsum, lintegral_poissonMeasure_tsum,
    tsum_eq_zero_add' (f := fun n : ℕ => ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n !) *
      ((n : ℝ≥0∞) * f n)) ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal _), Nat.cast_succ, succ_mul_poWeight, mul_assoc]

/-- `n² = (n)₂ + (n)₁`. -/
private lemma natCast_sq_eq_descFactorial (n : ℕ) :
    (n : ℝ) ^ 2 = (n.descFactorial 2 : ℝ) + (n.descFactorial 1 : ℝ) := by
  rcases n with _ | n
  · simp
  · simp [Nat.descFactorial_succ]
    ring

/-- The mean of `Po(r)` is `r` (Last–Penrose (1.7)). -/
theorem integral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  simpa [Nat.descFactorial_one] using (hasSum_descFactorial r 1).tsum_eq

/-- The mean of `Po(r)` is `r` (Last–Penrose (1.7)), as a lower Lebesgue integral. -/
theorem lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n, (n : ℝ≥0∞) ∂(poissonMeasure r) = r := by
  have h := lintegral_natCast_mul_aux r fun _ => 1
  simpa using h

/-- The probability generating function of `Po(r)` is `s ↦ e^{r (s - 1)}` (Last–Penrose (1.8),
valid for every real `s`). -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (s : ℝ) :
    ∫ n, s ^ n ∂(poissonMeasure r) = Real.exp (r * (s - 1)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  have hS := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * s)).mul_left (Real.exp (-r))
  simp only [← Real.exp_eq_exp_ℝ] at hS
  have he : Real.exp (r * (s - 1)) = Real.exp (-r) * Real.exp (r * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← hS.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [mul_pow]
  ring

/-- The Laplace transform of `Po(r)` is `t ↦ exp(-r (1 - e^{-t}))` (Last–Penrose (1.9), valid
for every real `t`). -/
theorem integral_exp_neg_mul_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    ∫ n, Real.exp (-(t * n)) ∂(poissonMeasure r) = Real.exp (-(r * (1 - Real.exp (-t)))) := by
  have hpt : ∀ n : ℕ, Real.exp (-(t * n)) = Real.exp (-t) ^ n := fun n => by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpt]
  rw [integral_pow_poissonMeasure]
  congr 1
  ring

/-- The factorial moments of `Po(r)`: `E[(X)_k] = r^k` (Last–Penrose (1.10)). -/
theorem integral_descFactorial_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    ∫ n, (n.descFactorial k : ℝ) ∂(poissonMeasure r) = (r : ℝ) ^ k := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  exact (hasSum_descFactorial r k).tsum_eq

/-- The second moment of `Po(r)` is `r + r²`. -/
theorem integral_natCast_sq_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 2 ∂(poissonMeasure r) = r + (r : ℝ) ^ 2 := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  have h := (hasSum_descFactorial r 2).add (hasSum_descFactorial r 1)
  rw [pow_one, add_comm ((r : ℝ) ^ 2)] at h
  refine Eq.trans (tsum_congr fun n => ?_) h.tsum_eq
  rw [← mul_add, natCast_sq_eq_descFactorial]

/-- The variance of `Po(r)` is `r` (Last–Penrose (1.11)). -/
theorem variance_natCast_poissonMeasure (r : ℝ≥0) :
    Var[fun n : ℕ => (n : ℝ); poissonMeasure r] = r := by
  have hint : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    have h := ((hasSum_descFactorial r 2).add (hasSum_descFactorial r 1)).summable
    refine h.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_add,
      natCast_sq_eq_descFactorial]
  have hL : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).2 hint
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply]
  rw [integral_natCast_sq_poissonMeasure, integral_natCast_poissonMeasure]
  ring

/-! ### Proposition 1.1 -/

/-- **Last–Penrose Proposition 1.1, direct part.** For `X ∼ Po(r)` and every
`f : ℕ → [0, ∞]`, `E[X f(X)] = r E[f(X + 1)]`. -/
theorem lintegral_natCast_mul_poissonMeasure (r : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * f n ∂(poissonMeasure r) = r * ∫⁻ n, f (n + 1) ∂(poissonMeasure r) :=
  lintegral_natCast_mul_aux r f

/-- **Last–Penrose Proposition 1.1, converse part.** A probability measure on `ℕ` satisfying
`E[X f(X)] = r E[f(X + 1)]` for every `f : ℕ → [0, ∞]` is `Po(r)`. -/
theorem eq_poissonMeasure_of_lintegral_natCast_mul
    -- USER-INPUT: `μ` is the law of an `ℕ₀`-valued random variable; LP Prop 1.1
    {μ : Measure ℕ} [IsProbabilityMeasure μ]
    -- USER-INPUT: the identity (1.12) for every `f ≥ 0`; LP Prop 1.1
    (h : ∀ f : ℕ → ℝ≥0∞, ∫⁻ n, n * f n ∂μ = r * ∫⁻ n, f (n + 1) ∂μ) :
    μ = poissonMeasure r := by
  have E1 : ∀ k : ℕ, ((k : ℝ≥0∞) + 1) * μ {k + 1} = r * μ {k} := by
    intro k
    have := h fun n => if n = k + 1 then 1 else 0
    rw [lintegral_countable', lintegral_countable',
      tsum_eq_single (k + 1) (fun n hn => by simp [hn]),
      tsum_eq_single k (fun n hn => by simp [hn])] at this
    simpa using this
  let w : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n !)
  have hrec : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) * w (n + 1) = r * w n := succ_mul_poWeight r
  have hw0 : w 0 ≠ 0 := by
    simp only [w, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hwt : w 0 ≠ ∞ := ENNReal.ofReal_ne_top
  have ha : ∀ k : ℕ, μ {k} = μ {0} / w 0 * w k := by
    intro k
    induction k with
    | zero => rw [ENNReal.div_mul_cancel hw0 hwt]
    | succ k ih =>
      have h1 := E1 k
      have h2 := hrec k
      rw [ih] at h1
      have hne : (k : ℝ≥0∞) + 1 ≠ 0 := by positivity
      have hnt : (k : ℝ≥0∞) + 1 ≠ ∞ := by simp
      refine (ENNReal.mul_right_inj hne hnt).1 ?_
      rw [h1, mul_left_comm ((k : ℝ≥0∞) + 1), h2]
      exact mul_left_comm _ _ _
  have hμ : μ = (μ {0} / w 0) • poissonMeasure r :=
    Measure.ext_of_singleton fun n => by
      rw [Measure.smul_apply, poissonMeasure_singleton, ha n, smul_eq_mul]
  have h1 : μ {0} / w 0 = 1 := by
    have := congrArg (fun m : Measure ℕ => m Set.univ) hμ
    simpa using this.symm
  rw [hμ, h1, one_smul]

/-- **Last–Penrose Proposition 1.1.** An `ℕ₀`-valued random variable `X` has distribution
`Po(r)` if and only if `E[X f(X)] = r E[f(X + 1)]` for every `f : ℕ₀ → [0, ∞]`. -/
theorem hasLaw_poissonMeasure_iff_lintegral_mul
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P] {X : Ω → ℕ}
    -- LEAN-ONLY: `X` is a random variable (measurable up to a null set)
    (hX : AEMeasurable X P) :
    HasLaw X (poissonMeasure r) P ↔
      ∀ f : ℕ → ℝ≥0∞, ∫⁻ ω, X ω * f (X ω) ∂P = r * ∫⁻ ω, f (X ω + 1) ∂P := by
  constructor
  · intro hlaw f
    have h1 := hlaw.lintegral_comp (f := fun n => (n : ℝ≥0∞) * f n)
      Measurable.of_discrete.aemeasurable
    have h2 := hlaw.lintegral_comp (f := fun n => f (n + 1)) Measurable.of_discrete.aemeasurable
    rw [h1, h2]
    exact lintegral_natCast_mul_poissonMeasure r f
  · intro h
    refine ⟨hX, eq_poissonMeasure_of_lintegral_natCast_mul fun f => ?_⟩
    rw [lintegral_map' Measurable.of_discrete.aemeasurable hX,
      lintegral_map' Measurable.of_discrete.aemeasurable hX]
    exact h f

/-! ### Proposition 1.2 and Exercise 1.4 -/

/-- The ratio `r₁ / (r₁ + r₂)` as an element of the unit interval (it is `0` when
`r₁ + r₂ = 0`, by the division convention). This is the success probability of the binomial
law in Last–Penrose Proposition 1.2. -/
noncomputable def poissonRatio (r₁ r₂ : ℝ≥0) : I :=
  ⟨((r₁ / (r₁ + r₂) : ℝ≥0) : ℝ), by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    exact_mod_cast div_le_one_of_le₀ le_self_add (zero_le : (0 : ℝ≥0) ≤ r₁ + r₂)⟩

lemma coe_poissonRatio (r₁ r₂ : ℝ≥0) :
    (poissonRatio r₁ r₂ : ℝ) = (r₁ : ℝ) / ((r₁ : ℝ) + r₂) := by
  change (((r₁ / (r₁ + r₂) : ℝ≥0)) : ℝ) = _
  rw [NNReal.coe_div, NNReal.coe_add]

/-- The algebra behind Proposition 1.2. -/
private lemma poisson_binomial_algebra (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {n k : ℕ}
    (hkn : k ≤ n) :
    Real.exp (-a) * a ^ k / k ! * (Real.exp (-b) * b ^ (n - k) / (n - k)!) =
      Real.exp (-(a + b)) * (a + b) ^ n / n ! *
        (n.choose k * (a / (a + b)) ^ k * (1 - a / (a + b)) ^ (n - k)) := by
  have hc : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [zero_pow hk.ne']
  · have hs : a + b ≠ 0 := hpos.ne'
    have h1 : 1 - a / (a + b) = b / (a + b) := by
      field_simp
      ring
    have hn : (a + b) ^ n = (a + b) ^ k * (a + b) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hC : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    have hnk : ((n - k)! : ℝ) ≠ 0 := by positivity
    rw [h1, div_pow, div_pow, hn, ← hc, neg_add, Real.exp_add]
    field_simp

/-- A finite sum of independent Poisson random variables is Poisson with the sum of the
parameters (Last–Penrose Exercise 1.4, first assertion; the case of two summands is the first
assertion of Proposition 1.2 and is Mathlib's `IndepFun.hasLaw_add_poissonMeasure`). -/
theorem iIndepFun.hasLaw_sum_poissonMeasure {ι : Type*} [Fintype ι] {X : ι → Ω → ℕ}
    {r : ι → ℝ≥0}
    -- USER-INPUT: independence; LP Exercise 1.4
    (hindep : iIndepFun X P)
    -- USER-INPUT: Poisson marginals; LP Exercise 1.4
    (hX : ∀ i, HasLaw (X i) (poissonMeasure (r i)) P) :
    HasLaw (fun ω => ∑ i, X i ω) (poissonMeasure (∑ i, r i)) P := by
  have hN : ∀ i, HasLaw (fun ω => (X i ω : ℝ≥0∞)) (ePoissonMeasure (r i)) P :=
    fun i => hasLaw_natCast_ePoissonMeasure_iff.2 (hX i)
  have hind : iIndepFun (fun i ω => (X i ω : ℝ≥0∞)) P :=
    hindep.comp (fun _ n => (n : ℝ≥0∞)) fun _ => measurable_from_nat
  have h := hind.hasLaw_sum_ePoissonMeasure hN
  rw [← hasLaw_natCast_ePoissonMeasure_iff]
  simpa using h

/-- **Last–Penrose Proposition 1.2, joint form.** For independent `X ∼ Po(r₁)` and
`Y ∼ Po(r₂)`: `P(X = k, X + Y = n) = Po(r₁ + r₂){n} · Bin(n, r₁/(r₁ + r₂)){k}`. -/
theorem IndepFun.measure_eq_and_add_eq_of_hasLaw_poissonMeasure {X Y : Ω → ℕ}
    -- USER-INPUT: independence; LP Prop 1.2
    (hXY : IndepFun X Y P)
    -- USER-INPUT: Poisson marginals; LP Prop 1.2
    (hX : HasLaw X (poissonMeasure r₁) P) (hY : HasLaw Y (poissonMeasure r₂) P) (n k : ℕ) :
    P {ω | X ω = k ∧ X ω + Y ω = n} =
      poissonMeasure (r₁ + r₂) {n} * binomial n (poissonRatio r₁ r₂) {k} := by
  have hXk : ∀ j, P (X ⁻¹' {j}) = poissonMeasure r₁ {j} := fun j => by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton j)]
  have hYk : ∀ j, P (Y ⁻¹' {j}) = poissonMeasure r₂ {j} := fun j => by
    rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton j)]
  by_cases hkn : k ≤ n
  · have hset : {ω | X ω = k ∧ X ω + Y ω = n} = X ⁻¹' {k} ∩ Y ⁻¹' {n - k} := by
      ext ω
      change (X ω = k ∧ X ω + Y ω = n) ↔ (X ω = k ∧ Y ω = n - k)
      omega
    rw [hset, hXY.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _), hXk, hYk, poissonMeasure_singleton, poissonMeasure_singleton,
      poissonMeasure_singleton, binomial_singleton, ← ENNReal.ofReal_mul (poWeight_nonneg _ _),
      ← ENNReal.ofReal_mul (poWeight_nonneg _ _)]
    congr 1
    rw [coe_poissonRatio, NNReal.coe_add]
    exact poisson_binomial_algebra _ _ r₁.coe_nonneg r₂.coe_nonneg hkn
  · have hset : {ω | X ω = k ∧ X ω + Y ω = n} = ∅ := by
      ext ω
      change (X ω = k ∧ X ω + Y ω = n) ↔ False
      exact ⟨fun h => by omega, False.elim⟩
    rw [hset, measure_empty, binomial_singleton, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Last–Penrose Proposition 1.2, conditional form.** For independent `X ∼ Po(r₁)` and
`Y ∼ Po(r₂)` with `0 < r₁ + r₂`, the conditional distribution of `X` given `X + Y = n` is
binomial with parameters `n` and `r₁ / (r₁ + r₂)`. -/
theorem IndepFun.map_cond_add_eq_of_hasLaw_poissonMeasure {X Y : Ω → ℕ}
    -- USER-INPUT: independence; LP Prop 1.2
    (hXY : IndepFun X Y P)
    -- USER-INPUT: Poisson marginals; LP Prop 1.2
    (hX : HasLaw X (poissonMeasure r₁) P) (hY : HasLaw Y (poissonMeasure r₂) P)
    -- USER-INPUT: `0 < γ + δ` (the conditioning event has positive probability); LP Prop 1.2
    (hr : 0 < r₁ + r₂) (n : ℕ) :
    (ProbabilityTheory.cond P {ω | X ω + Y ω = n}).map X =
      binomial n (poissonRatio r₁ r₂) := by
  have hS : HasLaw (X + Y) (poissonMeasure (r₁ + r₂)) P := hXY.hasLaw_add_poissonMeasure hX hY
  have hsm : NullMeasurableSet {ω | X ω + Y ω = n} P :=
    hS.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton n)
  have hPs : P {ω | X ω + Y ω = n} = poissonMeasure (r₁ + r₂) {n} := by
    rw [← hS.map_eq,
      Measure.map_apply_of_aemeasurable hS.aemeasurable (measurableSet_singleton n)]
    rfl
  have hpos : poissonMeasure (r₁ + r₂) {n} ≠ 0 := fun h0 => by
    have := poissonMeasure_real_singleton_pos n hr
    rw [measureReal_def, h0] at this
    simp at this
  have hXc : AEMeasurable X (ProbabilityTheory.cond P {ω | X ω + Y ω = n}) :=
    hX.aemeasurable.mono_ac cond_absolutelyContinuous
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply_of_aemeasurable hXc (measurableSet_singleton k), ProbabilityTheory.cond,
    Measure.smul_apply, Measure.restrict_apply₀' hsm, smul_eq_mul]
  have hset : X ⁻¹' {k} ∩ {ω | X ω + Y ω = n} = {ω | X ω = k ∧ X ω + Y ω = n} := rfl
  rw [hset, hXY.measure_eq_and_add_eq_of_hasLaw_poissonMeasure hX hY n k, hPs, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

/-! ### Proposition 1.3: thinning of a Poisson random variable -/

/-- The kernel `n ↦ Bin(n, p)` from `ℕ` to `ℕ`: the conditional law of a `p`-thinning given the
number of trials (Last–Penrose (1.13)). -/
noncomputable def binomialKernel (p : I) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n => binomial n p

@[simp]
lemma binomialKernel_apply (p : I) (n : ℕ) : binomialKernel p n = binomial n p := by
  rfl

instance isMarkovKernel_binomialKernel (p : I) : IsMarkovKernel (binomialKernel p) := by
  refine ⟨fun n => ?_⟩
  rw [binomialKernel_apply]
  infer_instance

/-- The algebra behind Proposition 1.3. -/
private lemma thinning_algebra (r p : ℝ) (k m : ℕ) :
    (k + m).choose k * p ^ k * (1 - p) ^ (k + m - k) * (Real.exp (-r) * r ^ (k + m) / (k + m)!) =
      Real.exp (-(p * r)) * (p * r) ^ k / k ! *
        (Real.exp (-((1 - p) * r)) * ((1 - p) * r) ^ m / m !) := by
  have hc : ((k + m).choose k : ℝ) * k ! * m ! = (k + m)! := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have he : Real.exp (-r) = Real.exp (-(p * r)) * Real.exp (-((1 - p) * r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hC : ((k + m).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k m)).ne'
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel_left, ← hc, he]
  generalize 1 - p = q
  field_simp
  ring

/-- **Last–Penrose Proposition 1.3 (thinning of a Poisson random variable).** Let `Z ∼ Po(r)`
and let `X` be a `p`-thinning of `Z`, i.e. the conditional distribution of `X` given `Z = n` is
binomial with parameters `n` and `p`. Then `X` and `Z - X` are independent and Poisson
distributed with parameters `p r` and `(1 - p) r`: the pair `(X, Z - X)` has law
`Po(p r) ⊗ Po((1 - p) r)`. -/
theorem hasLaw_thinning_poissonMeasure {X Z : Ω → ℕ} {p : I}
    -- USER-INPUT: `Z` is Poisson with parameter `γ`; LP Prop 1.3
    (hZ : HasLaw Z (poissonMeasure r) P)
    -- USER-INPUT: `X` is a `p`-thinning of `Z`; LP (1.13) and Prop 1.3
    (hX : HasCondDistrib X Z (binomialKernel p) P) :
    HasLaw (fun ω => (X ω, Z ω - X ω))
      ((poissonMeasure (unitInterval.toNNReal p * r)).prod
        (poissonMeasure (unitInterval.toNNReal (unitInterval.symm p) * r))) P := by
  have hZX : HasLaw (fun ω => (Z ω, X ω)) (poissonMeasure r ⊗ₘ binomialKernel p) P :=
    hZ.prodMk_of_hasCondDistrib hX
  let g : ℕ × ℕ → ℕ × ℕ := fun q => (q.2, q.1 - q.2)
  have hg : Measurable g := measurable_of_countable g
  refine ⟨hg.comp_aemeasurable hZX.aemeasurable, ?_⟩
  have hcomp : (fun ω => (X ω, Z ω - X ω)) = g ∘ fun ω => (Z ω, X ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hZX.aemeasurable,
    hZX.map_eq]
  refine Measure.ext_of_singleton fun q => ?_
  obtain ⟨k, m⟩ := q
  rw [Measure.map_apply hg (measurableSet_singleton _),
    Measure.compProd_apply (Set.to_countable _).measurableSet, lintegral_countable']
  have hsub : ∀ z, Prod.mk z ⁻¹' (g ⁻¹' {(k, m)}) ⊆ {k} := by
    intro z x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, g] at hx
    exact hx.1
  rw [tsum_eq_single (k + m) fun z hz => ?_]
  · have hset : Prod.mk (k + m) ⁻¹' (g ⁻¹' {(k, m)}) = {k} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, g]
      omega
    rw [hset, binomialKernel_apply, binomial_singleton, poissonMeasure_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, poissonMeasure_singleton,
      poissonMeasure_singleton, ← ENNReal.ofReal_mul binomial_nonneg,
      ← ENNReal.ofReal_mul (poWeight_nonneg _ _)]
    congr 1
    rw [NNReal.coe_mul, NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    exact thinning_algebra r p k m
  · by_cases hzk : z < k
    · have h0 : binomialKernel p z {k} = 0 := by
        rw [binomialKernel_apply, binomial_singleton, Nat.choose_eq_zero_of_lt hzk]
        simp
      rw [measure_mono_null (hsub z) h0, zero_mul]
    · have hempty : Prod.mk z ⁻¹' (g ⁻¹' {(k, m)}) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, g]
        omega
      rw [hempty, measure_empty, zero_mul]

end ProbabilityTheory
