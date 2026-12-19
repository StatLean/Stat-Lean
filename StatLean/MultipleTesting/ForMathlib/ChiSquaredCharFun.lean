import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.CharacteristicFunction
import StatLean.MultipleTesting.ForMathlib.ChiSquared

/-!
# The chi-squared distribution: characteristic function, additivity and cancellation

Facts about `StatLean.MultipleTesting.chiSquared` that go beyond the sum-of-squares law of
`StatLean/MultipleTesting/ForMathlib/ChiSquared.lean`. For `p ≥ 1` degrees of freedom
(`k, j ≥ 1` below, unless said otherwise):

* **`charFun_chiSquared`** — the characteristic function is
  $\varphi_{\chi^2_p}(u) = (1 - 2iu)^{-p/2}$ (principal branch);
  `charFun_chiSquared_one` is the case `p = 1`, and `charFun_chiSquared_ne_zero` records that
  it has no zero;
* **`charFun_chiSquared_add`**, **`chiSquared_conv_chiSquared`**,
  **`ProbabilityTheory.IndepFun.hasLaw_add_chiSquared`** — additivity:
  $\varphi_{\chi^2_{k+j}} = \varphi_{\chi^2_k}\,\varphi_{\chi^2_j}$, that is
  $\chi^2_k * \chi^2_j = \chi^2_{k+j}$, that is, if `A ∼ χ²_k` and `B ∼ χ²_j` are independent
  then `A + B ∼ χ²_{k+j}`; `charFun_chiSquared_succ` and `charFun_chiSquared_eq_pow` are the
  forms with `j = 1` and with a power of $\varphi_{\chi^2_1}$;
* **`ProbabilityTheory.IndepFun.hasLaw_chiSquared_of_hasLaw_add`** — the cancellation law, a
  converse of the additivity: if `A` and `B` are independent, `B ∼ χ²_j` and `A + B ∼ χ²_{k+j}`,
  then `A ∼ χ²_k`.

Also `chiSquared_zero` (`chiSquared 0` is the zero measure), `chiSquared_one_eq_map` (`χ²₁` is
the law of the square of a standard normal variable) and the general principle behind the
cancellation law, `ProbabilityTheory.IndepFun.map_eq_of_charFun_map_add_eq_mul`, for random
variables with values in a separable Hilbert space: an independent summand whose characteristic
function has no zero can be cancelled.

The cancellation law turns a decomposition of a sum of squares into the law of one of its
parts, as for the sample variance of a normal sample. The results are theorem-agnostic and are
placed in the `ForMathlib` layer, next to `StatLean/MultipleTesting/ForMathlib/ChiSquared.lean`.

Two files of the library already prove closely related statements in private lemmas.
`StatLean/TimeSeries/GARCH/ARCHTest.lean` proves the same closed form, with the same right-hand
side, for the law of a sum of squares of independent standard normal variables
(`charFun_map_sum_sq_gaussian`); by `map_sum_sq_eq_chiSquared` that statement and
`charFun_chiSquared` are equivalent for `p ≥ 1`. It is proved again here because this
`ForMathlib` file cannot use a private lemma of `TimeSeries`: the case `p = 1` rests on the same
Gaussian integral (`integral_gaussian_complex`, as in the private `integral_cexp_sq_gaussianReal`
there), and the passage to `p` degrees of freedom is by independence and induction instead of
Fubini's theorem.
`StatLean/HypothesisTesting/GoodnessOfFit/ChiSquaredMaximin.lean` proves that `χ²₁` is the law
of the square of a standard normal variable (`chiSq_one_eq_map`, the statement of
`chiSquared_one_eq_map`) and the additivity with one extra degree of freedom, for the noncentral
law (`ncChiSq_succ_eq_prod_map`).

Note on hypotheses: in this library `chiSquared 0` is the zero measure, not the point mass at `0`
(`chiSquared_zero`). The closed form and the absence of zeros therefore fail for `0` degrees of
freedom, and the additivity identities fail when exactly one of `k`, `j` is `0`; these statements
assume `p ≥ 1` (`k ≥ 1` and `j ≥ 1`). The cancellation law fails for `k = 0 < j` and assumes
`k ≥ 1`. The additivity for random variables needs no such condition, and the cancellation law
none on `j`.

**Reference.** The chi-squared distribution is that of
`StatLean/MultipleTesting/ForMathlib/ChiSquared.lean` (E. J. Candès,
*STAT 300C: Theory of Statistics*, Lecture 2, §2.3, cited there). The characteristic function:
G. S. Lo, *Mathematical Foundations of Probability Theory*, SPAS Books Series, 2018
(arXiv:1808.01713), Chapter 3, §2, item (13); Fact 1 there is `chiSquared_one_eq_map`. The
additivity and the cancellation law: R. V. Hogg, J. W. McKean and A. T. Craig, *Introduction to
Mathematical Statistics*, 7th ed., Pearson, 2013, §3.3, Corollary 3.3.1 (independent chi-squared
variables add, stated for `n` summands) and Exercise 3.3.23 (if `X₁` and `X₂` are independent
and `X₁` and `X₁ + X₂` are chi-squared with `r₁ < r` degrees of freedom, then `X₂` is
chi-squared with `r − r₁` degrees of freedom; the hint there is to use moment generating
functions).

**Proof formalization notes.** `χ²₁` is the law of `Z²` for `Z ∼ N(0, 1)`
(`chiSquared_one_eq_map`, the case `n = 1` of `map_sum_sq_eq_chiSquared`), so its characteristic
function is the Gaussian integral `(2π)^{-1/2} ∫ exp(−(1/2 − i t) x²) dx`, evaluated by Mathlib's
`integral_gaussian_complex` and simplified to `(1 − 2 i t)^{-1/2}` through the principal
logarithm. The factorization `φ_{χ²_{k+1}} = φ_{χ²_k} · φ_{χ²₁}` is read off `k + 1` independent
standard normal coordinates, splitting the sum of squares into the first `k` terms and the last;
induction gives `φ_{χ²_k} = φ_{χ²₁}^k` and with it the closed form, the additivity and the
absence of zeros. The additivity for random variables is Mathlib's `IndepFun.hasLaw_add` applied
to the convolution identity. The cancellation law divides by `φ_{χ²_j}` and concludes by
`Measure.ext_of_charFun`. Characteristic functions are used and not moment generating functions:
a characteristic function exists for every law, so nothing has to be proved about where
`exp (t * A)` is integrable for the summand `A` whose law is sought.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Cancelling an independent summand.** Let `A` and `B` be independent random variables with
values in a separable Hilbert space. If the characteristic function of the law of `B` has no
zero, and the characteristic function of the law of `A + B` is that of a finite measure `μ`
times that of the law of `B`, then `A` has law `μ`. -/
theorem ProbabilityTheory.IndepFun.map_eq_of_charFun_map_add_eq_mul {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {E : Type*} {mE : MeasurableSpace E} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A B : Ω → E} {μ : Measure E} [IsFiniteMeasure μ]
    -- USER-INPUT: the two summands are independent
    (hind : IndepFun A B P)
    -- LEAN-ONLY: measurability of the two summands; standard regularity
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    -- USER-INPUT: the characteristic function of the law of `B` has no zero
    (hne : ∀ t, charFun (P.map B) t ≠ 0)
    -- USER-INPUT: the characteristic function of the law of `A + B` factors through that of `μ`
    (h : charFun (P.map (A + B)) = charFun μ * charFun (P.map B)) :
    P.map A = μ := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 := congrFun (IndepFun.charFun_map_add_eq_mul hA hB hind) t
  have h2 := congrFun h t
  rw [Pi.mul_apply] at h1 h2
  exact mul_right_cancel₀ (hne t) (h1.symm.trans h2)

namespace StatLean.MultipleTesting

/-- `chiSquared 0` is the zero measure, not the point mass at `0`: the density of
`Gamma(0, 1/2)` has the factor `1 / Γ(0)`, which is `0` in Mathlib. -/
theorem chiSquared_zero : chiSquared 0 = 0 := by
  have h : gammaPDF (((0 : ℕ) : ℝ) / 2) (1 / 2) = 0 := by
    funext x
    simp [gammaPDF, gammaPDFReal, Real.Gamma_zero]
  rw [chiSquared, gammaMeasure, h, withDensity_zero]

/-- **`χ²₁` is the law of the square of a standard normal variable.** -/
theorem chiSquared_one_eq_map :
    chiSquared 1 = (gaussianReal 0 1).map (fun x : ℝ => x ^ 2) := by
  have h := map_sum_sq_eq_chiSquared (n := 1) one_pos
    (gaussianReal 0 1) (fun _ : Fin 1 => (id : ℝ → ℝ)) (fun _ => measurable_id)
    (fun _ => Measure.map_id) iIndepFun.of_subsingleton
  simpa using h.symm

/-- LEAN-ONLY: the characteristic function of `χ²₁` in the form the Gaussian integral gives
it, `φ(t) = (2π)^{-1/2} (π / (1/2 − i t))^{1/2}`. -/
private theorem charFun_chiSquared_one_aux (t : ℝ) :
    charFun (chiSquared 1) t
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ)
        * (Real.pi / ((1 / 2 : ℂ) - t * Complex.I)) ^ (1 / 2 : ℂ) := by
  have hb : 0 < ((1 / 2 : ℂ) - t * Complex.I).re := by simp
  have hpt : ∀ x : ℝ,
      gaussianPDFReal 0 1 x • Complex.exp (t * ((x ^ 2 : ℝ) : ℂ) * Complex.I)
        = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ)
          * Complex.exp (-((1 / 2 : ℂ) - t * Complex.I) * (x : ℂ) ^ 2) := by
    intro x
    rw [Complex.real_smul, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [chiSquared_one_eq_map, charFun_apply_real,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussian_complex hb]

/-- **The characteristic function of `χ²₁`**: `φ(t) = (1 − 2 i t)^{-1/2}`, with the principal
branch of the complex power. -/
theorem charFun_chiSquared_one (t : ℝ) :
    charFun (chiSquared 1) t = (1 - 2 * Complex.I * t) ^ (-(1 : ℂ) / 2) := by
  rw [show (1 : ℂ) - 2 * Complex.I * (t : ℂ) = 1 - 2 * t * Complex.I by ring,
    show (-(1 : ℂ) / 2) = -(1 / 2 : ℂ) by ring, charFun_chiSquared_one_aux]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 1 - 2 * t * Complex.I := ⟨_, rfl⟩
  have hwre : 0 < w.re := by rw [hw]; simp
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hwre; simp at hwre
  have harg : w.arg ≠ Real.pi := by
    intro h; have := (Complex.arg_eq_pi_iff.mp h).1; linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbase : (Real.pi : ℂ) / ((1 / 2 : ℂ) - t * Complex.I)
      = ((2 * Real.pi : ℝ) : ℂ) * w⁻¹ := by
    have h2 : (1 / 2 : ℂ) - t * Complex.I = w / 2 := by rw [hw]; ring
    rw [h2]; push_cast; field_simp
  have hne : ((2 * Real.pi : ℝ) : ℂ) * w⁻¹ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h2pi.ne') (inv_ne_zero hw0)
  have hsq : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.exp_half, Real.exp_log h2pi]
  rw [← hw, hbase, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hw0,
    Complex.log_ofReal_mul h2pi (inv_ne_zero hw0), Complex.log_inv w harg]
  have hsplit : (((Real.log (2 * Real.pi) : ℝ) : ℂ) + -Complex.log w) * (1 / 2 : ℂ)
      = ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) + Complex.log w * (-(1 / 2 : ℂ)) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, hsq, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h2pi), Complex.ofReal_one, one_mul]

/-- The characteristic function of `χ²₁` has no zero. -/
theorem charFun_chiSquared_one_ne_zero (t : ℝ) : charFun (chiSquared 1) t ≠ 0 := by
  have hw0 : (1 : ℂ) - 2 * Complex.I * t ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  rw [charFun_chiSquared_one]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hw0)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- LEAN-ONLY: for independent standard normal variables `Z₀, …, Z_k`, the sum of the first `k`
squares and the last square are independent with laws `χ²_k` and `χ²₁`; in terms of
characteristic functions, `φ_{χ²_{k+1}} = φ_{χ²_k} · φ_{χ²₁}`. -/
private theorem charFun_chiSquared_succ_aux {k : ℕ} (hk : 0 < k) [IsProbabilityMeasure P]
    (Z : Fin (k + 1) → Ω → ℝ) (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, P.map (Z i) = gaussianReal 0 1) (hZind : iIndepFun Z P) :
    charFun (chiSquared (k + 1)) = charFun (chiSquared k) * charFun (chiSquared 1) := by
  have hWm : ∀ i, Measurable (fun ω => Z i ω ^ 2) := fun i => (hZm i).pow_const 2
  have hWind : iIndepFun (fun i ω => Z i ω ^ 2) P :=
    hZind.comp (fun _ x => x ^ 2) (fun _ => by fun_prop)
  have hT' : P.map (fun ω => ∑ i : Fin k, Z (Fin.castSucc i) ω ^ 2) = chiSquared k :=
    map_sum_sq_eq_chiSquared hk P (fun i => Z (Fin.castSucc i))
      (fun i => hZm _) (fun i => hZlaw _) (hZind.precomp (Fin.castSucc_injective k))
  have hC : P.map (fun ω => Z (Fin.last k) ω ^ 2) = chiSquared 1 := by
    have h := Measure.map_map (μ := P) (g := fun x : ℝ => x ^ 2) (f := Z (Fin.last k))
      (by fun_prop) (hZm _)
    rw [hZlaw, ← chiSquared_one_eq_map] at h
    exact h.symm
  have hT : P.map (fun ω => ∑ i : Fin (k + 1), Z i ω ^ 2) = chiSquared (k + 1) :=
    map_sum_sq_eq_chiSquared (Nat.succ_pos k) P Z hZm hZlaw hZind
  have hsplit : (fun ω => ∑ i : Fin (k + 1), Z i ω ^ 2)
      = (fun ω => ∑ i : Fin k, Z (Fin.castSucc i) ω ^ 2)
        + fun ω => Z (Fin.last k) ω ^ 2 := by
    funext ω
    simp only [Pi.add_apply]
    exact Fin.sum_univ_castSucc (fun i => Z i ω ^ 2)
  have hind : IndepFun (fun ω => ∑ i : Fin k, Z (Fin.castSucc i) ω ^ 2)
      (fun ω => Z (Fin.last k) ω ^ 2) P := by
    have h := hWind.indepFun_finsetSum_of_notMem hWm
      (s := Finset.univ.erase (Fin.last k)) (i := Fin.last k) (Finset.notMem_erase _ _)
    have hfun : (∑ j ∈ Finset.univ.erase (Fin.last k), fun ω => Z j ω ^ 2)
        = fun ω => ∑ i : Fin k, Z (Fin.castSucc i) ω ^ 2 := by
      funext ω
      rw [Finset.sum_apply]
      have h1 := Finset.sum_erase_add Finset.univ (fun i => Z i ω ^ 2)
        (Finset.mem_univ (Fin.last k))
      have h2 := Fin.sum_univ_castSucc (fun i => Z i ω ^ 2)
      linarith
    rwa [hfun] at h
  have key := IndepFun.charFun_map_add_eq_mul
    (Finset.measurable_sum _ fun i _ => hWm (Fin.castSucc i)).aemeasurable
    (hWm (Fin.last k)).aemeasurable hind
  rw [← hsplit, hT, hT', hC] at key
  exact key

/-- `φ_{χ²_{k+1}} = φ_{χ²_k} · φ_{χ²₁}` for `k ≥ 1`. -/
theorem charFun_chiSquared_succ {k : ℕ} (hk : 0 < k) :
    charFun (chiSquared (k + 1)) = charFun (chiSquared k) * charFun (chiSquared 1) :=
  charFun_chiSquared_succ_aux hk
    (P := Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1)
    (fun (i : Fin (k + 1)) (x : Fin (k + 1) → ℝ) => x i) (fun i => measurable_pi_apply i)
    (fun i => (measurePreserving_eval (fun _ : Fin (k + 1) => gaussianReal 0 1) i).map_eq)
    (iIndepFun_pi fun _ => aemeasurable_id)

/-- `φ_{χ²_k} = φ_{χ²₁}^k` for `k ≥ 1`. -/
theorem charFun_chiSquared_eq_pow {k : ℕ} (hk : 0 < k) :
    charFun (chiSquared k) = charFun (chiSquared 1) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp
    · rw [charFun_chiSquared_succ hk', ih hk', pow_succ]

/-- **The characteristic function of `χ²_p`**: `φ(u) = (1 − 2 i u)^{-p/2}` for `p ≥ 1`, with
the principal branch of the complex power. -/
theorem charFun_chiSquared {p : ℕ}
    -- USER-INPUT: at least one degree of freedom; `chiSquared 0` is the zero measure
    (hp : 0 < p) (u : ℝ) :
    charFun (chiSquared p) u = (1 - 2 * Complex.I * u) ^ (-(p : ℂ) / 2) := by
  rw [charFun_chiSquared_eq_pow hp, Pi.pow_apply, charFun_chiSquared_one,
    ← Complex.cpow_nat_mul]
  congr 1
  ring

/-- The characteristic function of `χ²_j`, `j ≥ 1`, has no zero. -/
theorem charFun_chiSquared_ne_zero {j : ℕ} (hj : 0 < j) (t : ℝ) :
    charFun (chiSquared j) t ≠ 0 := by
  rw [charFun_chiSquared_eq_pow hj, Pi.pow_apply]
  exact pow_ne_zero _ (charFun_chiSquared_one_ne_zero t)

/-- **Additivity of chi-squared laws**, for characteristic functions:
`φ_{χ²_{k+j}} = φ_{χ²_k} · φ_{χ²_j}` for `k, j ≥ 1`. -/
theorem charFun_chiSquared_add {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    charFun (chiSquared (k + j)) = charFun (chiSquared k) * charFun (chiSquared j) := by
  rw [charFun_chiSquared_eq_pow (by omega : 0 < k + j), charFun_chiSquared_eq_pow hk,
    charFun_chiSquared_eq_pow hj, pow_add]

/-- **Additivity of chi-squared laws**: `χ²_k * χ²_j = χ²_{k+j}` (convolution) for
`k, j ≥ 1`. -/
theorem chiSquared_conv_chiSquared {k j : ℕ}
    -- USER-INPUT: at least one degree of freedom in each factor
    (hk : 0 < k) (hj : 0 < j) :
    chiSquared k ∗ chiSquared j = chiSquared (k + j) := by
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  have : NeZero (k + j) := ⟨by omega⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_chiSquared_add hk hj, Pi.mul_apply]

end StatLean.MultipleTesting

namespace ProbabilityTheory

open StatLean.MultipleTesting

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Additivity of chi-squared laws**, for random variables: if `A ∼ χ²_k` and `B ∼ χ²_j` are
independent, then `A + B ∼ χ²_{k+j}`. No lower bound on `k` and `j` is assumed: if one of them
is `0`, the hypotheses force `P = 0` (`chiSquared_zero`) and the statement is degenerate. -/
theorem IndepFun.hasLaw_add_chiSquared {k j : ℕ} {A B : Ω → ℝ}
    -- USER-INPUT: the two summands are independent
    (hind : IndepFun A B P)
    -- USER-INPUT: the first summand is `χ²_k`
    (hA : HasLaw A (chiSquared k) P)
    -- USER-INPUT: the second summand is `χ²_j`
    (hB : HasLaw B (chiSquared j) P) :
    HasLaw (A + B) (chiSquared (k + j)) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hP : P = 0 := by
      have h := hA.map_eq
      rwa [chiSquared_zero, Measure.map_eq_zero_iff hA.aemeasurable] at h
    subst hP
    refine ⟨aemeasurable_zero_measure, ?_⟩
    rw [zero_add, ← hB.map_eq, Measure.map_zero, Measure.map_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hP : P = 0 := by
      have h := hB.map_eq
      rwa [chiSquared_zero, Measure.map_eq_zero_iff hB.aemeasurable] at h
    subst hP
    refine ⟨aemeasurable_zero_measure, ?_⟩
    rw [add_zero, ← hA.map_eq, Measure.map_zero, Measure.map_zero]
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  rw [← chiSquared_conv_chiSquared hk hj]
  exact hind.hasLaw_add hA hB

/-- **Cancellation law for chi-squared distributions.** If `A` and `B` are independent,
`B ∼ χ²_j` and `A + B ∼ χ²_{k+j}` with `k ≥ 1`, then `A ∼ χ²_k`. No lower bound on `j` is
assumed: for `j = 0` the hypotheses contradict each other (`chiSquared_zero`). -/
theorem IndepFun.hasLaw_chiSquared_of_hasLaw_add {k j : ℕ} {A B : Ω → ℝ}
    -- USER-INPUT: the two summands are independent
    (hind : IndepFun A B P)
    -- USER-INPUT: `k ≥ 1`; for `k = 0 < j` the conclusion fails (`chiSquared 0` is the zero
    -- measure)
    (hk : 0 < k)
    -- USER-INPUT: the second summand is `χ²_j`
    (hB : HasLaw B (chiSquared j) P)
    -- USER-INPUT: the sum is `χ²_{k+j}`
    (hAB : HasLaw (A + B) (chiSquared (k + j)) P) :
    HasLaw A (chiSquared k) P := by
  have hA : AEMeasurable A P := by
    have h := hAB.aemeasurable.sub hB.aemeasurable
    have e : (A + B) - B = A := by funext ω; simp
    rwa [e] at h
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (k + j) := ⟨by omega⟩
  have : IsProbabilityMeasure P := hAB.isProbabilityMeasure
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h := hB.map_eq
      rw [chiSquared_zero, Measure.map_eq_zero_iff hB.aemeasurable] at h
      exact absurd h (IsProbabilityMeasure.ne_zero P)
    · exact hj
  refine ⟨hA, hind.map_eq_of_charFun_map_add_eq_mul hA hB.aemeasurable (fun t => ?_) ?_⟩
  · rw [hB.map_eq]; exact charFun_chiSquared_ne_zero hj t
  · rw [hAB.map_eq, hB.map_eq]; exact charFun_chiSquared_add hk hj

end ProbabilityTheory
