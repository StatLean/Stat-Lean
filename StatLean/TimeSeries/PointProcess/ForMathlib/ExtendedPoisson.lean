import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import StatLean.TimeSeries.PointProcess.ForMathlib.LaplaceTransform

/-!
# The Poisson distribution with parameter in `[0, ∞]`

Last–Penrose allow the parameter `γ` of the Poisson distribution `Po(γ)` to be `∞`, in which case
`Po(∞)` is the point mass at `∞`. This is what makes the definition of a Poisson process
meaningful for an s-finite intensity measure `λ`: the number of points `η(B)` in a set with
`λ(B) = ∞` is `∞` almost surely. Counts of point processes are `[0, ∞]`-valued, so this file
defines the law on `[0, ∞]`:

* `ProbabilityTheory.ePoissonMeasure γ : Measure ℝ≥0∞` for `γ : ℝ≥0∞`.

For finite `γ` it is the image of Mathlib's `ProbabilityTheory.poissonMeasure` under the
inclusion `ℕ → [0, ∞]`. The file computes its mean and its Laplace transform
$$ \int e^{-c x}\,\mathrm{Po}(\gamma)(dx) \;=\; \exp\bigl(-\gamma(1 - e^{-c})\bigr),
   \qquad c, \gamma \in [0,\infty], $$
shows that the Laplace transform characterises the law, proves the integration-by-parts
identity $\mathbf E[X f(X)] = \gamma\,\mathbf E[f(X+1)]$ together with its converse, and shows
that the family is closed under countable sums of independent random variables.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §1.1, equation (1.4) and the
sentence following it ("we allow γ = ∞; in this case we put P(X = ∞) = 1"), equations (1.7)
and (1.9), Proposition 1.1, Proposition 1.2 and Exercise 1.4; and the countable-sum step in the
proof of Theorem 3.3. (`LP §1.1 (1.4), (1.9); Prop 1.1; Thm 3.3 proof`.)

**Proof formalization notes.**
* The Laplace transform identity holds for all `c, γ ∈ [0, ∞]` with the conventions
  `e^{-∞} = 0` and `0 * ∞ = 0`: at `c = ∞` it reads `Po(γ){0} = e^{-γ}`, and at `γ = ∞` both
  sides are `0` unless `c = 0`.
* Countable additivity is proved through the Laplace transform and its uniqueness
  (`MeasureTheory.Measure.ext_of_lintegral_expNeg_mul`) rather than through the book's limit of
  distribution functions; this treats `γ = ∞` and divergent sums without case distinctions.
* The converse of the integration-by-parts identity assumes that the law is carried by
  `ℕ ∪ {∞}`, as in the proof of the Mecke characterisation (Theorem 4.1), where it is applied
  to the number of points in a set.
-/

open MeasureTheory ENNReal

open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {γ δ : ℝ≥0∞}

/-- The **Poisson distribution `Po(γ)` with parameter `γ ∈ [0, ∞]`**, as a law on `[0, ∞]`
(Last–Penrose (1.4)). For `γ < ∞` it is carried by `ℕ` with `Po(γ){k} = e^{-γ} γ^k / k!`; for
`γ = ∞` it is the Dirac measure at `∞`. -/
noncomputable def ePoissonMeasure (γ : ℝ≥0∞) : Measure ℝ≥0∞ :=
  if γ = ∞ then Measure.dirac ∞
  else (poissonMeasure γ.toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))

@[simp]
lemma ePoissonMeasure_top : ePoissonMeasure ∞ = Measure.dirac ∞ := by
  simp [ePoissonMeasure]

lemma ePoissonMeasure_of_ne_top (hγ : γ ≠ ∞) :
    ePoissonMeasure γ = (poissonMeasure γ.toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by
  simp [ePoissonMeasure, hγ]

lemma ePoissonMeasure_coe (r : ℝ≥0) :
    ePoissonMeasure r = (poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞)) := by
  rw [ePoissonMeasure_of_ne_top ENNReal.coe_ne_top, ENNReal.toNNReal_coe]

/-- The Poisson weights `e^{-r} r^n / n!` as elements of `[0, ∞]`. -/
private noncomputable def pw (r : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-r) * r ^ n / n !)

private lemma ePoissonMeasure_coe_eq_sum (r : ℝ≥0) :
    ePoissonMeasure r = Measure.sum fun n : ℕ => pw r n • Measure.dirac (n : ℝ≥0∞) := by
  rw [ePoissonMeasure_coe, poissonMeasure, Measure.map_sum measurable_from_nat.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_from_nat.aemeasurable, Measure.map_dirac' measurable_from_nat]
  rfl

private lemma lintegral_ePoissonMeasure_coe (r : ℝ≥0) (g : ℝ≥0∞ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(ePoissonMeasure r) = ∑' n : ℕ, pw r n * g n := by
  rw [ePoissonMeasure_coe_eq_sum, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma ePoissonMeasure_coe_apply (r : ℝ≥0) (s : Set ℝ≥0∞) :
    ePoissonMeasure r s = ∑' n : ℕ, pw r n * s.indicator 1 (n : ℝ≥0∞) := by
  rw [ePoissonMeasure_coe_eq_sum, Measure.sum_apply_of_countable]
  simp_rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

private lemma lintegral_poissonMeasure_eq_tsum (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, g n ∂(poissonMeasure r) = ∑' n, pw r n * g n := by
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

private lemma ePoissonMeasure_coe_singleton_natCast (r : ℝ≥0) (k : ℕ) :
    ePoissonMeasure r {(k : ℝ≥0∞)} = pw r k := by
  rw [ePoissonMeasure_coe, Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
  have : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' {(k : ℝ≥0∞)} = {k} := by
    ext n
    simp
  rw [this, poissonMeasure_singleton]
  rfl

/-- The recursion `(n + 1) Po(r){n + 1} = r Po(r){n}` of the Poisson weights. -/
private lemma natCast_succ_mul_pw (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * pw r (n + 1) = r * pw r n := by
  unfold pw
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul r.coe_nonneg]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

@[simp]
lemma ePoissonMeasure_zero : ePoissonMeasure 0 = Measure.dirac 0 := by
  have h0 : poissonMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun n => ?_
    rw [poissonMeasure_singleton]
    rcases n with _ | n <;> simp
  rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) from ENNReal.coe_zero.symm, ePoissonMeasure_coe, h0,
    Measure.map_dirac' measurable_from_nat]
  simp

instance isProbabilityMeasure_ePoissonMeasure (γ : ℝ≥0∞) :
    IsProbabilityMeasure (ePoissonMeasure γ) := by
  rcases eq_or_ne γ ∞ with rfl | hγ
  · rw [ePoissonMeasure_top]
    infer_instance
  · rw [ePoissonMeasure_of_ne_top hγ]
    infer_instance

/-- The Poisson probabilities `Po(γ){k} = e^{-γ} γ^k / k!` for finite `γ` (Last–Penrose (1.4)). -/
lemma ePoissonMeasure_singleton_natCast (hγ : γ ≠ ∞) (k : ℕ) :
    ePoissonMeasure γ {(k : ℝ≥0∞)} =
      ENNReal.ofReal (Real.exp (-γ.toReal) * γ.toReal ^ k / k !) := by
  lift γ to ℝ≥0 using hγ
  rw [ePoissonMeasure_coe_singleton_natCast, pw, ENNReal.coe_toReal]

/-- The void probability `Po(γ){0} = e^{-γ}`, valid for every `γ ∈ [0, ∞]`. -/
lemma ePoissonMeasure_singleton_zero (γ : ℝ≥0∞) : ePoissonMeasure γ {0} = expNeg γ := by
  rcases eq_or_ne γ ∞ with rfl | hγ
  · simp
  · lift γ to ℝ≥0 using hγ
    have h := ePoissonMeasure_coe_singleton_natCast γ 0
    rw [Nat.cast_zero] at h
    rw [h, pw, expNeg_coe]
    simp

lemma ePoissonMeasure_singleton_top (γ : ℝ≥0∞) :
    ePoissonMeasure γ {∞} = if γ = ∞ then 1 else 0 := by
  rcases eq_or_ne γ ∞ with rfl | hγ
  · simp
  · lift γ to ℝ≥0 using hγ
    simp only [ENNReal.coe_ne_top, ↓reduceIte]
    rw [ePoissonMeasure_coe_apply]
    simp

/-- `Po(γ)` is carried by `ℕ ∪ {∞}`. -/
lemma ae_ePoissonMeasure_eq_top_or_natCast (γ : ℝ≥0∞) :
    ∀ᵐ x ∂(ePoissonMeasure γ), x = ∞ ∨ ∃ n : ℕ, x = n := by
  rcases eq_or_ne γ ∞ with rfl | hγ
  · rw [ePoissonMeasure_top, ae_iff, Measure.dirac_apply]
    simp
  · lift γ to ℝ≥0 using hγ
    rw [ae_iff, ePoissonMeasure_coe_apply]
    simp

lemma ae_ePoissonMeasure_lt_top (hγ : γ ≠ ∞) : ∀ᵐ x ∂(ePoissonMeasure γ), x < ∞ := by
  lift γ to ℝ≥0 using hγ
  rw [ae_iff, ePoissonMeasure_coe_apply]
  simp

/-- An `ℕ`-valued random variable has law `Po(r)` in Mathlib's sense iff its `[0, ∞]`-valued
version has law `ePoissonMeasure r`. -/
lemma hasLaw_natCast_ePoissonMeasure_iff {X : Ω → ℕ} {r : ℝ≥0} :
    HasLaw (fun ω => (X ω : ℝ≥0∞)) (ePoissonMeasure r) P ↔ HasLaw X (poissonMeasure r) P := by
  have he : MeasurableEmbedding (fun n : ℕ => (n : ℝ≥0∞)) := MeasurableEmbedding.natCast
  rw [ePoissonMeasure_coe]
  constructor
  · intro h
    have hX : AEMeasurable X P := he.aemeasurable_comp_iff.1 h.aemeasurable
    refine ⟨hX, he.map_injective ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hX]
    exact h.map_eq
  · intro h
    refine ⟨he.measurable.comp_aemeasurable h.aemeasurable, ?_⟩
    rw [← h.map_eq]
    exact (AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable h.aemeasurable).symm

/-- Integration by parts `E[X f(X)] = γ E[f(X + 1)]`, proved here so that the moments below can
use it. -/
private lemma lintegral_mul_ePoissonMeasure_aux (γ : ℝ≥0∞) (f : ℝ≥0∞ → ℝ≥0∞) :
    ∫⁻ x, x * f x ∂(ePoissonMeasure γ) = γ * ∫⁻ x, f (x + 1) ∂(ePoissonMeasure γ) := by
  rcases eq_or_ne γ ∞ with rfl | hγ
  · rw [ePoissonMeasure_top, lintegral_dirac, lintegral_dirac, top_add]
  lift γ to ℝ≥0 using hγ
  rw [lintegral_ePoissonMeasure_coe, lintegral_ePoissonMeasure_coe,
    tsum_eq_zero_add' (f := fun n : ℕ => pw γ n * ((n : ℝ≥0∞) * f n)) ENNReal.summable,
    ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, mul_comm (pw γ (n + 1)), natCast_succ_mul_pw, mul_assoc, Nat.cast_succ]

/-- The mean of `Po(γ)` is `γ` (Last–Penrose (1.7)), for every `γ ∈ [0, ∞]`. -/
theorem lintegral_id_ePoissonMeasure (γ : ℝ≥0∞) : ∫⁻ x, x ∂(ePoissonMeasure γ) = γ := by
  have h := lintegral_mul_ePoissonMeasure_aux γ fun _ => 1
  simp only [mul_one, lintegral_const, measure_univ] at h
  exact h

private lemma lintegral_pow_poissonMeasure_aux (r : ℝ≥0) {s : ℝ≥0∞} (hs : s ≤ 1) :
    ∫⁻ n, s ^ n ∂(poissonMeasure r) = expNeg (r * (1 - s)) := by
  lift s to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have hq : s ≤ 1 := by exact_mod_cast hs
  have hS : HasSum (fun n : ℕ => Real.exp (-r) * (((r : ℝ) * s) ^ n / n !))
      (Real.exp (-r) * Real.exp ((r : ℝ) * s)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * s)).mul_left (Real.exp (-r))
    simpa only [← Real.exp_eq_exp_ℝ] using this
  have hterm : ∀ n : ℕ, pw r n * (s : ℝ≥0∞) ^ n =
      ENNReal.ofReal (Real.exp (-r) * (((r : ℝ) * s) ^ n / n !)) := by
    intro n
    unfold pw
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow s.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.exp (-r) * r ^ n / n !)]
    congr 1
    ring
  rw [lintegral_poissonMeasure_eq_tsum]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hS.summable, hS.tsum_eq,
    ← Real.exp_add, ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_mul, expNeg_coe,
    NNReal.coe_mul, NNReal.coe_sub hq, NNReal.coe_one]
  congr 2
  ring

/-- **Laplace transform of the Poisson distribution** (Last–Penrose (1.9), "also for `Po(∞)`"):
`∫ e^{-c x} Po(γ)(dx) = exp(-γ (1 - e^{-c}))` for all `c, γ ∈ [0, ∞]`. -/
theorem lintegral_expNeg_mul_ePoissonMeasure (γ c : ℝ≥0∞) :
    ∫⁻ x, expNeg (c * x) ∂(ePoissonMeasure γ) = expNeg (γ * (1 - expNeg c)) := by
  rcases eq_or_ne γ ∞ with rfl | hγ
  · rw [ePoissonMeasure_top, lintegral_dirac]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have h1 : expNeg c < 1 := by
        rw [← expNeg_zero, expNeg_lt_expNeg_iff]
        exact pos_iff_ne_zero.2 hc
      rw [ENNReal.mul_top hc, ENNReal.top_mul (tsub_pos_of_lt h1).ne']
  · lift γ to ℝ≥0 using hγ
    rw [lintegral_ePoissonMeasure_coe, ← lintegral_pow_poissonMeasure_aux γ (expNeg_le_one c),
      lintegral_poissonMeasure_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [mul_comm c, expNeg_natCast_mul]

/-- The probability generating function of `Po(r)` on `[0, 1]` (Last–Penrose (1.8)), with
values in `[0, ∞]`: `∑ₙ Po(r){n} sⁿ = exp(-r (1 - s))`. -/
theorem lintegral_pow_poissonMeasure (r : ℝ≥0) {s : ℝ≥0∞}
    -- USER-INPUT: the argument of the generating function lies in `[0, 1]`; LP §1.1 (1.8)
    (hs : s ≤ 1) :
    ∫⁻ n, s ^ n ∂(poissonMeasure r) = expNeg (r * (1 - s)) :=
  lintegral_pow_poissonMeasure_aux r hs

/-- A finite measure on `[0, ∞]` with the Laplace transform of `Po(γ)` is `Po(γ)`. -/
theorem eq_ePoissonMeasure_of_lintegral_expNeg_mul
    -- LEAN-ONLY: finiteness lets the Laplace transform determine the measure (mass = value at 0)
    {μ : Measure ℝ≥0∞} [IsFiniteMeasure μ]
    -- USER-INPUT: `μ` has the Laplace transform (1.9) of `Po(γ)`; LP §1.1 (1.9)
    (h : ∀ c : ℝ≥0, ∫⁻ x, expNeg (c * x) ∂μ = expNeg (γ * (1 - expNeg c))) :
    μ = ePoissonMeasure γ :=
  Measure.ext_of_lintegral_expNeg_mul fun c => by
    rw [h c, lintegral_expNeg_mul_ePoissonMeasure]

/-- **Integration by parts for the Poisson distribution** (Last–Penrose Proposition 1.1,
direct part): `E[X f(X)] = γ E[f(X + 1)]` for `X ∼ Po(γ)`, `γ ∈ [0, ∞]`, and every
`f : [0, ∞] → [0, ∞]`. -/
theorem lintegral_mul_ePoissonMeasure (γ : ℝ≥0∞) (f : ℝ≥0∞ → ℝ≥0∞) :
    ∫⁻ x, x * f x ∂(ePoissonMeasure γ) = γ * ∫⁻ x, f (x + 1) ∂(ePoissonMeasure γ) :=
  lintegral_mul_ePoissonMeasure_aux γ f

private lemma lintegral_mul_indicator_singleton (μ : Measure ℝ≥0∞) (p : ℝ≥0∞) :
    ∫⁻ x, x * ({p} : Set ℝ≥0∞).indicator 1 x ∂μ = p * μ {p} := by
  rw [← lintegral_indicator_const (measurableSet_singleton p)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x = p
  · subst hx
    simp
  · simp [hx]

private lemma lintegral_indicator_singleton_add_one (μ : Measure ℝ≥0∞) (p : ℝ≥0∞) :
    ∫⁻ x, ({p + 1} : Set ℝ≥0∞).indicator 1 (x + 1) ∂μ = μ {p} := by
  rw [← lintegral_indicator_one (measurableSet_singleton p)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x = p
  · subst hx
    simp
  · have hx' : x + 1 ≠ p + 1 := fun h => hx ((ENNReal.add_left_inj ENNReal.one_ne_top).1 h)
    simp [hx, hx']

/-- Two measures on `[0, ∞]` carried by `ℕ ∪ {∞}` that agree on the points of `ℕ ∪ {∞}` are
equal. -/
private lemma ext_of_natCast_carrier {μ ν : Measure ℝ≥0∞}
    (hμ : ∀ᵐ x ∂μ, x = ∞ ∨ ∃ n : ℕ, x = n) (hν : ∀ᵐ x ∂ν, x = ∞ ∨ ∃ n : ℕ, x = n)
    (htop : μ {∞} = ν {∞}) (hnat : ∀ n : ℕ, μ {(n : ℝ≥0∞)} = ν {(n : ℝ≥0∞)}) : μ = ν := by
  let C : Set ℝ≥0∞ := Set.range (fun n : ℕ => (n : ℝ≥0∞)) ∪ {∞}
  have hC : C.Countable := (Set.countable_range _).union (Set.countable_singleton _)
  have : Countable C := hC.to_subtype
  have he : MeasurableEmbedding (Subtype.val : C → ℝ≥0∞) :=
    MeasurableEmbedding.subtype_coe hC.measurableSet
  have hcar : ∀ ρ : Measure ℝ≥0∞, (∀ᵐ x ∂ρ, x = ∞ ∨ ∃ n : ℕ, x = n) → ρ.restrict C = ρ := by
    intro ρ hρ
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hρ] with x hx
    rcases hx with rfl | ⟨n, rfl⟩
    · exact Set.mem_union_right _ rfl
    · exact Set.mem_union_left _ ⟨n, rfl⟩
  have key : Measure.comap (Subtype.val : C → ℝ≥0∞) μ =
      Measure.comap (Subtype.val : C → ℝ≥0∞) ν := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [he.comap_apply, he.comap_apply, Set.image_singleton]
    obtain ⟨x, hx⟩ := x
    rcases hx with ⟨n, rfl⟩ | hx
    · exact hnat n
    · obtain rfl : x = ∞ := hx
      exact htop
  calc μ = μ.restrict C := (hcar μ hμ).symm
    _ = (μ.comap (Subtype.val : C → ℝ≥0∞)).map Subtype.val := by
      rw [he.map_comap, Subtype.range_coe]
    _ = (ν.comap (Subtype.val : C → ℝ≥0∞)).map Subtype.val := by rw [key]
    _ = ν.restrict C := by rw [he.map_comap, Subtype.range_coe]
    _ = ν := hcar ν hν

/-- **Characterisation of the Poisson distribution by integration by parts** (Last–Penrose
Proposition 1.1, converse part, extended to `γ ∈ [0, ∞]`): a probability measure carried by
`ℕ ∪ {∞}` that satisfies `E[X f(X)] = γ E[f(X + 1)]` for all measurable `f ≥ 0` is `Po(γ)`. -/
theorem eq_ePoissonMeasure_of_lintegral_mul
    -- USER-INPUT: `μ` is the law of an extended-integer-valued random variable; LP Prop 1.1
    {μ : Measure ℝ≥0∞} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x = ∞ ∨ ∃ n : ℕ, x = n)
    -- USER-INPUT: the identity (1.12) for all measurable `f ≥ 0`; LP Prop 1.1
    (h : ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
      ∫⁻ x, x * f x ∂μ = γ * ∫⁻ x, f (x + 1) ∂μ) :
    μ = ePoissonMeasure γ := by
  have E1 : ∀ k : ℕ, ((k : ℝ≥0∞) + 1) * μ {(k : ℝ≥0∞) + 1} = γ * μ {(k : ℝ≥0∞)} := by
    intro k
    have := h (({(k : ℝ≥0∞) + 1} : Set ℝ≥0∞).indicator 1)
      (measurable_one.indicator (measurableSet_singleton _))
    rwa [lintegral_mul_indicator_singleton, lintegral_indicator_singleton_add_one] at this
  have E2 : ∞ * μ {∞} = γ * μ {∞} := by
    have := h (({∞ + 1} : Set ℝ≥0∞).indicator 1)
      (measurable_one.indicator (measurableSet_singleton _))
    rwa [lintegral_mul_indicator_singleton, lintegral_indicator_singleton_add_one, top_add] at this
  suffices H : ∃ c : ℝ≥0∞, μ = c • ePoissonMeasure γ by
    obtain ⟨c, hc⟩ := H
    have h1 : c = 1 := by
      have := congrArg (fun m : Measure ℝ≥0∞ => m Set.univ) hc
      simpa using this.symm
    rw [hc, h1, one_smul]
  have hcar := ae_ePoissonMeasure_eq_top_or_natCast γ
  rcases eq_or_ne γ ∞ with rfl | hγ
  · have hk : ∀ k : ℕ, μ {(k : ℝ≥0∞)} = 0 := by
      intro k
      by_contra hne
      have := E1 k
      rw [ENNReal.top_mul hne] at this
      exact ENNReal.mul_ne_top (by simp) (measure_ne_top μ _) this
    refine ⟨μ {∞}, ext_of_natCast_carrier hμ (Measure.ae_smul_measure hcar _) ?_ fun n => ?_⟩
    · simp
    · simp [hk n]
  · lift γ to ℝ≥0 using hγ
    have hb : μ {∞} = 0 := by
      by_contra hne
      have := E2
      rw [ENNReal.top_mul hne] at this
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _) this.symm
    have hp0 : pw γ 0 ≠ 0 := by
      rw [pw, Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hpt : pw γ 0 ≠ ∞ := ENNReal.ofReal_ne_top
    have ha : ∀ k : ℕ, μ {(k : ℝ≥0∞)} = μ {0} / pw γ 0 * pw γ k := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, ENNReal.div_mul_cancel hp0 hpt]
      | succ k ih =>
        have h1 := E1 k
        have h2 := natCast_succ_mul_pw γ k
        rw [ih] at h1
        rw [Nat.cast_succ] at h2 ⊢
        have hne : (k : ℝ≥0∞) + 1 ≠ 0 := by simp
        have hnt : (k : ℝ≥0∞) + 1 ≠ ∞ := by simp
        refine (ENNReal.mul_right_inj hne hnt).1 ?_
        rw [h1, mul_left_comm ((k : ℝ≥0∞) + 1), h2]
        exact mul_left_comm _ _ _
    refine ⟨μ {0} / pw γ 0,
      ext_of_natCast_carrier hμ (Measure.ae_smul_measure hcar _) ?_ fun n => ?_⟩
    · rw [Measure.smul_apply, ePoissonMeasure_singleton_top]
      simp only [ENNReal.coe_ne_top, ↓reduceIte]
      rw [hb, smul_zero]
    · rw [Measure.smul_apply, ePoissonMeasure_coe_singleton_natCast, ha n, smul_eq_mul]

/-- The second moment of `Po(γ)` is `γ + γ²` (Last–Penrose (1.10)–(1.11)). -/
theorem lintegral_sq_ePoissonMeasure (γ : ℝ≥0∞) :
    ∫⁻ x, x ^ 2 ∂(ePoissonMeasure γ) = γ + γ ^ 2 := by
  have h : ∫⁻ x, x * x ∂(ePoissonMeasure γ) = γ * ∫⁻ x, (x + 1) ∂(ePoissonMeasure γ) :=
    lintegral_mul_ePoissonMeasure γ fun x => x
  simp_rw [sq]
  rw [h, lintegral_add_right _ measurable_const, lintegral_id_ePoissonMeasure, lintegral_const,
    measure_univ]
  ring

/-- The Laplace transform of a random variable with law `Po(γ)`. -/
private lemma lintegral_expNeg_of_hasLaw {X : Ω → ℝ≥0∞} (hX : HasLaw X (ePoissonMeasure γ) P)
    (c : ℝ≥0∞) : ∫⁻ ω, expNeg (c * X ω) ∂P = expNeg (γ * (1 - expNeg c)) := by
  have hf : Measurable fun x : ℝ≥0∞ => expNeg (c * x) :=
    measurable_expNeg.comp (measurable_id.const_mul c)
  rw [← lintegral_expNeg_mul_ePoissonMeasure γ c, ← hX.map_eq,
    lintegral_map' hf.aemeasurable hX.aemeasurable]

/-- The sum of two independent Poisson random variables with parameters `γ, δ ∈ [0, ∞]` is
Poisson with parameter `γ + δ` (Last–Penrose Proposition 1.2, first assertion). -/
theorem IndepFun.hasLaw_add_ePoissonMeasure {X Y : Ω → ℝ≥0∞}
    -- USER-INPUT: independence; LP Prop 1.2
    (hXY : IndepFun X Y P)
    -- USER-INPUT: Poisson marginals; LP Prop 1.2
    (hX : HasLaw X (ePoissonMeasure γ) P) (hY : HasLaw Y (ePoissonMeasure δ) P) :
    HasLaw (X + Y) (ePoissonMeasure (γ + δ)) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm : AEMeasurable (X + Y) P := hX.aemeasurable.add hY.aemeasurable
  refine ⟨hm, ?_⟩
  refine eq_ePoissonMeasure_of_lintegral_expNeg_mul fun c => ?_
  have hf : Measurable fun x : ℝ≥0∞ => expNeg ((c : ℝ≥0∞) * x) :=
    measurable_expNeg.comp (measurable_id.const_mul _)
  rw [lintegral_map' hf.aemeasurable hm]
  have key := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hX.aemeasurable) (hf.comp_aemeasurable hY.aemeasurable)
    (hXY.comp hf hf)
  simp only [Function.comp_apply] at key
  calc ∫⁻ ω, expNeg ((c : ℝ≥0∞) * (X + Y) ω) ∂P
      = ∫⁻ ω, expNeg ((c : ℝ≥0∞) * X ω) * expNeg ((c : ℝ≥0∞) * Y ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [Pi.add_apply, mul_add, expNeg_add]
    _ = expNeg ((γ + δ) * (1 - expNeg c)) := by
        rw [key, lintegral_expNeg_of_hasLaw hX, lintegral_expNeg_of_hasLaw hY, add_mul,
          expNeg_add]

/-- A finite sum of independent Poisson random variables is Poisson (Last–Penrose
Exercise 1.4, first assertion), with parameters in `[0, ∞]`. -/
theorem iIndepFun.hasLaw_sum_ePoissonMeasure {ι : Type*} [Fintype ι] {N : ι → Ω → ℝ≥0∞}
    {γ : ι → ℝ≥0∞}
    -- USER-INPUT: independence; LP Exercise 1.4
    (hindep : iIndepFun N P)
    -- USER-INPUT: Poisson marginals; LP Exercise 1.4
    (hN : ∀ i, HasLaw (N i) (ePoissonMeasure (γ i)) P) :
    HasLaw (fun ω => ∑ i, N i ω) (ePoissonMeasure (∑ i, γ i)) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let M : ι → Ω → ℝ≥0∞ := fun i => (hN i).aemeasurable.mk (N i)
  have hMm : ∀ i, Measurable (M i) := fun i => (hN i).aemeasurable.measurable_mk
  have hNM : ∀ i, N i =ᵐ[P] M i := fun i => (hN i).aemeasurable.ae_eq_mk
  have hMind : iIndepFun M P := (iIndepFun_congr hNM).1 hindep
  have hMlaw : ∀ i, HasLaw (M i) (ePoissonMeasure (γ i)) P := fun i => (hN i).congr (hNM i).symm
  have hsum : (fun ω => ∑ i, N i ω) =ᵐ[P] fun ω => ∑ i, M i ω := by
    filter_upwards [ae_all_iff.2 hNM] with ω hω
    exact Finset.sum_congr rfl fun i _ => hω i
  refine HasLaw.congr ?_ hsum
  have hm : Measurable fun ω => ∑ i, M i ω := Finset.measurable_sum _ fun i _ => hMm i
  refine ⟨hm.aemeasurable, ?_⟩
  refine eq_ePoissonMeasure_of_lintegral_expNeg_mul fun c => ?_
  have hf : Measurable fun x : ℝ≥0∞ => expNeg ((c : ℝ≥0∞) * x) :=
    measurable_expNeg.comp (measurable_id.const_mul _)
  rw [lintegral_map hf hm]
  have := hMind.lintegral_expNeg_sum hMm (fun _ => (c : ℝ≥0∞))
  simp only [← Finset.mul_sum] at this
  refine this.trans ?_
  rw [Finset.sum_mul, expNeg_sum]
  exact Finset.prod_congr rfl fun i _ => lintegral_expNeg_of_hasLaw (hMlaw i) (c : ℝ≥0∞)

/-- **Countable additivity of the Poisson family.** A countable sum of independent Poisson
random variables with parameters `γ i ∈ [0, ∞]` is Poisson with parameter `∑' i, γ i` — also
when the series diverges, in which case the sum is `∞` almost surely. This is the first half of
the proof of the superposition theorem (Last–Penrose Theorem 3.3). -/
theorem iIndepFun.hasLaw_tsum_ePoissonMeasure {N : ℕ → Ω → ℝ≥0∞} {γ : ℕ → ℝ≥0∞}
    -- USER-INPUT: independence; LP Thm 3.3
    (hindep : iIndepFun N P)
    -- USER-INPUT: Poisson marginals; LP Thm 3.3
    (hN : ∀ i, HasLaw (N i) (ePoissonMeasure (γ i)) P) :
    HasLaw (fun ω => ∑' i, N i ω) (ePoissonMeasure (∑' i, γ i)) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let M : ℕ → Ω → ℝ≥0∞ := fun i => (hN i).aemeasurable.mk (N i)
  have hMm : ∀ i, Measurable (M i) := fun i => (hN i).aemeasurable.measurable_mk
  have hNM : ∀ i, N i =ᵐ[P] M i := fun i => (hN i).aemeasurable.ae_eq_mk
  have hMind : iIndepFun M P := (iIndepFun_congr hNM).1 hindep
  have hMlaw : ∀ i, HasLaw (M i) (ePoissonMeasure (γ i)) P := fun i => (hN i).congr (hNM i).symm
  have hsum : (fun ω => ∑' i, N i ω) =ᵐ[P] fun ω => ∑' i, M i ω := by
    filter_upwards [ae_all_iff.2 hNM] with ω hω
    exact tsum_congr hω
  refine HasLaw.congr ?_ hsum
  have hm : Measurable fun ω => ∑' i, M i ω := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s => s.measurable_fun_sum fun i _ => hMm i
  refine ⟨hm.aemeasurable, ?_⟩
  refine eq_ePoissonMeasure_of_lintegral_expNeg_mul fun c => ?_
  have hf : Measurable fun x : ℝ≥0∞ => expNeg ((c : ℝ≥0∞) * x) :=
    measurable_expNeg.comp (measurable_id.const_mul _)
  rw [lintegral_map hf hm]
  have hpt : ∀ ω, expNeg ((c : ℝ≥0∞) * ∑' i, M i ω) =
      ⨅ n, ∏ i ∈ Finset.range n, expNeg ((c : ℝ≥0∞) * M i ω) := by
    intro ω
    rw [← ENNReal.tsum_mul_left, expNeg_tsum]
  have hFm : ∀ n, Measurable fun ω => ∏ i ∈ Finset.range n, expNeg ((c : ℝ≥0∞) * M i ω) :=
    fun n => Finset.measurable_prod _ fun i _ => hf.comp (hMm i)
  have hFa : Antitone fun n ω => ∏ i ∈ Finset.range n, expNeg ((c : ℝ≥0∞) * M i ω) := by
    refine antitone_nat_of_succ_le fun n => ?_
    intro ω
    simp only [Finset.prod_range_succ]
    exact mul_le_of_le_one_right' (expNeg_le_one _)
  have hF0 : ∫⁻ ω, ∏ i ∈ Finset.range 0, expNeg ((c : ℝ≥0∞) * M i ω) ∂P ≠ ∞ := by simp
  have hind : iIndepFun (fun i ω => expNeg ((c : ℝ≥0∞) * M i ω)) P :=
    hMind.comp (fun _ x => expNeg ((c : ℝ≥0∞) * x)) (fun _ => hf)
  have hFn : ∀ n, ∫⁻ ω, ∏ i ∈ Finset.range n, expNeg ((c : ℝ≥0∞) * M i ω) ∂P =
      expNeg ((∑ i ∈ Finset.range n, γ i) * (1 - expNeg c)) := by
    intro n
    refine (lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hind
      (fun i => hf.comp (hMm i))).trans ?_
    rw [Finset.sum_mul, expNeg_sum]
    exact Finset.prod_congr rfl fun i _ => lintegral_expNeg_of_hasLaw (hMlaw i) (c : ℝ≥0∞)
  calc ∫⁻ ω, expNeg ((c : ℝ≥0∞) * ∑' i, M i ω) ∂P
      = ∫⁻ ω, ⨅ n, ∏ i ∈ Finset.range n, expNeg ((c : ℝ≥0∞) * M i ω) ∂P :=
        lintegral_congr hpt
    _ = ⨅ n, ∫⁻ ω, ∏ i ∈ Finset.range n, expNeg ((c : ℝ≥0∞) * M i ω) ∂P :=
        lintegral_iInf hFm hFa hF0
    _ = ⨅ n, expNeg ((∑ i ∈ Finset.range n, γ i) * (1 - expNeg c)) := by simp only [hFn]
    _ = expNeg ((∑' i, γ i) * (1 - expNeg c)) := by
        rw [← expNeg_iSup, ← ENNReal.iSup_mul, ← ENNReal.tsum_eq_iSup_nat]

end ProbabilityTheory
