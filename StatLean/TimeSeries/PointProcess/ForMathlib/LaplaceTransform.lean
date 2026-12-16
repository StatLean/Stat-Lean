import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import StatLean.TimeSeries.PointProcess.ForMathlib.ExpNeg

/-!
# Uniqueness of the Laplace transform on `[0, ∞]^m`

For a finite measure `μ` on `[0, ∞]^ι` (`ι` finite) its **Laplace transform** is
$$ \hat\mu(c) \;=\; \int \exp\Bigl(-\sum_{i} c_i x_i\Bigr)\,\mu(dx),
   \qquad c \in [0,\infty)^\iota, $$
with the convention $e^{-\infty} = 0$. This file proves that $\hat\mu$ determines $\mu$
(`MeasureTheory.Measure.ext_of_lintegral_expNeg_sum`), computes the Laplace transform of a product
measure, and deduces the corresponding criterion for independence of `[0, ∞]`-valued random
variables (`ProbabilityTheory.iIndepFun_of_lintegral_expNeg_sum`).

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6). The uniqueness statement is the fact
used in the proof of Proposition 2.10, step (iii) ⇒ (ii): "a finite measure on $\mathbb R_+^m$ is
determined by its Laplace transform (this follows from Proposition B.4)", together with the
passage to $[0,\infty]^m$ that the book leaves to the reader.

**Proof formalization notes.** On the compact metrizable space $[0,\infty]^\iota$ the functions
$x \mapsto \exp(-\sum_i c_i x_i)$, $c \in [0,\infty)^\iota$, are continuous (with Lean's
convention `0 * ∞ = 0`), contain the constant `1` (`c = 0`), are closed under multiplication and
separate points. Hence the subalgebra they span separates finite measures by Mathlib's
`MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish`. This treats the value `∞`
uniformly, so no separate argument "by forming suitable complements" is needed.

**Bibliographic comments.** That the Laplace transform determines a measure on the half-line is
classical; see W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II,
2nd ed., Wiley, 1971, Chapter XIII.
-/

open MeasureTheory ENNReal

open scoped BoundedContinuousFunction

open scoped ENNReal NNReal

namespace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-! ### Auxiliary: the exponential functions `x ↦ e^{-⟨c, x⟩}` as bounded continuous functions -/

private lemma continuous_sum_coe_mul (c : ι → ℝ≥0) :
    Continuous fun x : ι → ℝ≥0∞ => ∑ i, (c i : ℝ≥0∞) * x i :=
  continuous_finsetSum _ fun i _ =>
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_apply i)

private lemma continuous_toReal_expNeg_sum (c : ι → ℝ≥0) :
    Continuous fun x : ι → ℝ≥0∞ => (expNeg (∑ i, (c i : ℝ≥0∞) * x i)).toReal :=
  ENNReal.continuousOn_toReal.comp_continuous
    (continuous_expNeg.comp (continuous_sum_coe_mul c)) fun _ => expNeg_ne_top _

/-- `x ↦ e^{-∑ c i x i}` as a bounded continuous real function on `[0, ∞]^ι`. -/
private noncomputable def expNegBCF (c : ι → ℝ≥0) : (ι → ℝ≥0∞) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨_, continuous_toReal_expNeg_sum c⟩

private lemma expNegBCF_apply (c : ι → ℝ≥0) (x : ι → ℝ≥0∞) :
    expNegBCF c x = (expNeg (∑ i, (c i : ℝ≥0∞) * x i)).toReal := rfl

private lemma expNegBCF_add (c d : ι → ℝ≥0) :
    expNegBCF (c + d) = expNegBCF c * expNegBCF d := by
  ext x
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, expNegBCF_apply, Pi.add_apply,
    ENNReal.coe_add, add_mul, Finset.sum_add_distrib, expNeg_add, ENNReal.toReal_mul]

private lemma expNegBCF_zero : expNegBCF (0 : ι → ℝ≥0) = 1 := by
  ext x
  simp [expNegBCF_apply]

/-- The exponentials `expNegBCF c` form a submonoid. -/
private noncomputable def expNegSubmonoid : Submonoid ((ι → ℝ≥0∞) →ᵇ ℝ) where
  carrier := Set.range expNegBCF
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, expNegBCF_add c d⟩
  one_mem' := ⟨0, expNegBCF_zero⟩

private lemma integral_expNegBCF (μ : Measure (ι → ℝ≥0∞)) (c : ι → ℝ≥0) :
    ∫ x, expNegBCF c x ∂μ = (∫⁻ x, expNeg (∑ i, (c i : ℝ≥0∞) * x i) ∂μ).toReal := by
  simp only [expNegBCF_apply]
  exact integral_toReal (continuous_expNeg.comp (continuous_sum_coe_mul c)).measurable.aemeasurable
    (ae_of_all μ fun _ => expNeg_lt_top _)

private lemma sum_single_mul [DecidableEq ι] (i : ι) (x : ι → ℝ≥0∞) :
    ∑ j, (((Pi.single i (1 : ℝ≥0) : ι → ℝ≥0) j : ℝ≥0) : ℝ≥0∞) * x j = x i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Fubini for products of nonnegative functions of the coordinates, `Fin n` version. -/
private lemma lintegral_fin_prod_eq_prod {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ t, f i t ∂(μ i) := by
  induction n with
  | zero => simp [Measure.pi_empty_univ]
  | succ n ih =>
    calc _ = ∫⁻ x : E × (Fin n → E), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ t, f 0 t ∂μ 0) * ∏ i : Fin n, ∫⁻ t, f (Fin.succ i) t ∂(μ i.succ) := by
          rw [← ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf _)]
          exact lintegral_prod_mul (hf 0).aemeasurable
            (Finset.measurable_prod (f := fun (i : Fin n) (y : Fin n → E) => f i.succ (y i)) _
              fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
      _ = _ := by rw [Fin.prod_univ_succ]

/-- Fubini for products of nonnegative functions of the coordinates, `Fintype` version. -/
private lemma lintegral_fintype_prod_eq_prod {E : Type*} [MeasurableSpace E]
    (μ : ι → Measure E) [∀ i, SigmaFinite (μ i)] (f : ι → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → E, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ t, f i t ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod_eq_prod (fun j => μ (e j)) (fun j => f (e j)) fun j => hf _

/-- **Uniqueness of the multivariate Laplace transform on `[0, ∞]^ι`.** Two finite measures on
`ι → ℝ≥0∞` whose Laplace transforms `c ↦ ∫ exp(-∑ i, c i * x i)` agree at every `c ∈ [0, ∞)^ι`
are equal. (The fact used in the proof of Last–Penrose Proposition 2.10.) -/
theorem Measure.ext_of_lintegral_expNeg_sum
    -- USER-INPUT: the two measures are finite; LP Prop 2.10 proof (via Prop B.4)
    {μ ν : Measure (ι → ℝ≥0∞)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    -- USER-INPUT: equal Laplace transforms on `[0, ∞)^ι`; LP Prop 2.10 proof
    (h : ∀ c : ι → ℝ≥0, ∫⁻ x, expNeg (∑ i, (c i : ℝ≥0∞) * x i) ∂μ =
      ∫⁻ x, expNeg (∑ i, (c i : ℝ≥0∞) * x i) ∂ν) :
    μ = ν := by
  classical
  let S : Submonoid ((ι → ℝ≥0∞) →ᵇ ℝ) := expNegSubmonoid
  let A : Subalgebra ℝ ((ι → ℝ≥0∞) →ᵇ ℝ) := Algebra.adjoin ℝ (S : Set ((ι → ℝ≥0∞) →ᵇ ℝ))
  have hstar : ∀ a : (ι → ℝ≥0∞) →ᵇ ℝ, star a = a := fun a => by
    ext x
    simp [BoundedContinuousFunction.star_apply]
  let A' : StarSubalgebra ℝ ((ι → ℝ≥0∞) →ᵇ ℝ) :=
    { A with star_mem' := fun {a} ha => by rw [hstar a]; exact ha }
  have hspan : ∀ g ∈ A', g ∈ Submodule.span ℝ (S : Set ((ι → ℝ≥0∞) →ᵇ ℝ)) := by
    intro g hg
    have h1 : g ∈ Subalgebra.toSubmodule A := hg
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h1
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A') ?_ ?_
  · intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    refine ⟨expNegBCF (Pi.single i 1), ?_, ?_⟩
    · refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (expNegBCF (Pi.single i 1)), ?_,
        rfl⟩
      refine StarSubalgebra.mem_map.2 ⟨_, ?_, rfl⟩
      exact Algebra.subset_adjoin
        (⟨Pi.single i 1, rfl⟩ : expNegBCF (Pi.single i 1) ∈ Set.range expNegBCF)
    · simp only [expNegBCF_apply, sum_single_mul]
      intro heq
      exact hi (expNeg_injective
        ((ENNReal.toReal_eq_toReal_iff' (expNeg_ne_top _) (expNeg_ne_top _)).1 heq))
  · intro g hg
    refine Submodule.span_induction (p := fun f _ => ∫ x, f x ∂μ = ∫ x, f x ∂ν)
      ?_ ?_ ?_ ?_ (hspan g hg)
    · rintro f ⟨c, rfl⟩
      rw [integral_expNegBCF, integral_expNegBCF, h c]
    · simp
    · intro f₁ f₂ _ _ h₁ h₂
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (f₁.integrable μ) (f₂.integrable μ),
        integral_add (f₁.integrable ν) (f₂.integrable ν), h₁, h₂]
    · intro a f _ hf
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hf]

/-- **Uniqueness of the Laplace transform on `[0, ∞]`.** The one-dimensional case of
`MeasureTheory.Measure.ext_of_lintegral_expNeg_sum`. -/
theorem Measure.ext_of_lintegral_expNeg_mul
    -- USER-INPUT: the two measures are finite; LP Prop 2.10 proof (via Prop B.4)
    {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    -- USER-INPUT: equal Laplace transforms on `[0, ∞)`; LP Prop 2.10 proof
    (h : ∀ c : ℝ≥0, ∫⁻ x, expNeg (c * x) ∂μ = ∫⁻ x, expNeg (c * x) ∂ν) :
    μ = ν := by
  let φ : ℝ≥0∞ ≃ᵐ (Unit → ℝ≥0∞) := (MeasurableEquiv.funUnique Unit ℝ≥0∞).symm
  have key : μ.map φ = ν.map φ := by
    refine Measure.ext_of_lintegral_expNeg_sum fun c => ?_
    rw [lintegral_map_equiv, lintegral_map_equiv]
    simpa [φ] using h (c ())
  have := congrArg (fun m => m.map φ.symm) key
  simpa only [MeasurableEquiv.map_symm_map] using this

/-- The Laplace transform of a product measure on `[0, ∞]^ι` is the product of the
one-dimensional Laplace transforms. -/
theorem lintegral_expNeg_sum_pi
    -- LEAN-ONLY: σ-finiteness is what `Measure.pi` needs; the factors are laws in every use
    (μ : ι → Measure ℝ≥0∞) [∀ i, SigmaFinite (μ i)] (c : ι → ℝ≥0∞) :
    ∫⁻ x, expNeg (∑ i, c i * x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ t, expNeg (c i * t) ∂(μ i) := by
  simp_rw [expNeg_sum]
  exact lintegral_fintype_prod_eq_prod μ (fun i t => expNeg (c i * t))
    fun i => measurable_expNeg.comp (measurable_id.const_mul (c i))

end MeasureTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For independent `[0, ∞]`-valued random variables the joint Laplace transform factorizes. -/
theorem iIndepFun.lintegral_expNeg_sum {N : ι → Ω → ℝ≥0∞}
    -- USER-INPUT: independence of the family; LP Thm 3.9 proof (complete independence)
    (hindep : iIndepFun N P)
    -- LEAN-ONLY: measurability of the random variables (the book's are random variables)
    (hN : ∀ i, Measurable (N i)) (c : ι → ℝ≥0∞) :
    ∫⁻ ω, expNeg (∑ i, c i * N i ω) ∂P = ∏ i, ∫⁻ ω, expNeg (c i * N i ω) ∂P := by
  simp_rw [expNeg_sum]
  exact lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i ω => expNeg (c i * N i ω))
    (hindep.comp (fun i t => expNeg (c i * t))
      fun i => measurable_expNeg.comp (measurable_id.const_mul (c i)))
    fun i => measurable_expNeg.comp ((hN i).const_mul (c i))

/-- **Independence from factorization of the joint Laplace transform.** If the joint Laplace
transform of finitely many `[0, ∞]`-valued random variables is the product of the marginal ones
at every `c ∈ [0, ∞)^ι`, the random variables are independent. -/
theorem iIndepFun_of_lintegral_expNeg_sum
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P] {N : ι → Ω → ℝ≥0∞}
    -- LEAN-ONLY: measurability of the random variables (the book's are random variables)
    (hN : ∀ i, Measurable (N i))
    -- USER-INPUT: the joint Laplace transform factorizes; LP Thm 3.9 proof
    (h : ∀ c : ι → ℝ≥0, ∫⁻ ω, expNeg (∑ i, (c i : ℝ≥0∞) * N i ω) ∂P =
      ∏ i, ∫⁻ ω, expNeg ((c i : ℝ≥0∞) * N i ω) ∂P) :
    iIndepFun N P := by
  have hm : Measurable fun ω i => N i ω := measurable_pi_iff.mpr hN
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hN i).aemeasurable]
  refine Measure.ext_of_lintegral_expNeg_sum fun c => ?_
  have hmeas : Measurable fun x : ι → ℝ≥0∞ => expNeg (∑ i, (c i : ℝ≥0∞) * x i) :=
    measurable_expNeg.comp
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
  rw [lintegral_map hmeas hm, lintegral_expNeg_sum_pi, h c]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : Measurable fun t : ℝ≥0∞ => expNeg ((c i : ℝ≥0∞) * t) :=
    measurable_expNeg.comp (measurable_id.const_mul _)
  rw [lintegral_map hmi (hN i)]

end ProbabilityTheory

