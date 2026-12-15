import StatLean.TimeSeries.PointProcess.Poisson.LaplaceFunctional

/-!
# Mixed binomial processes

Let `V` be a probability measure on `ℕ` and `Q` a probability measure on `X`. If `x 0, x 1, …`
are independent random elements of `X` with distribution `Q` and `κ` is a random variable with
distribution `V`, independent of `(x n)`, then `η := ∑_{n < κ} δ_{x n}` is a **mixed binomial
process** with mixing distribution `V` and sampling distribution `Q` (Definition 3.4). This
file computes its Laplace functional (Exercise 3.5), its intensity measure, and proves
**Last–Penrose Proposition 3.5**: a mixed binomial process with mixing distribution `Po(γ)` is
a Poisson process with intensity measure `γ Q`.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §3.2, Definition 3.4 and
Proposition 3.5; §3.4, Exercise 3.5. (`LP §3.2 Def 3.4, Prop 3.5; §3.4 Exercise 3.5`.)

**Proof formalization notes.**
* Proposition 3.5 is proved through the Laplace functional rather than through the multinomial
  distribution as in the book: by Exercise 3.5 the Laplace functional of the mixed binomial
  process is `G_V(∫ e^{-u} dQ)`, where `G_V` is the generating function of `V`; for
  `V = Po(γ)` this is `exp(-γ (1 - ∫ e^{-u} dQ)) = exp(-∫ (1 - e^{-u}) d(γ Q))`, and
  Theorem 3.9 applies. This is the consistency check asked for in Exercise 3.5.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 3: "The construction of
Poisson processes as an infinite sum of independent mixed binomial processes (implicit in
Wiener's work), as well as Theorem 3.9, is due to Moyal."
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X} {P : Measure Ω}
  {κ : Ω → ℕ} {x : ℕ → Ω → X} {V : Measure ℕ} {Q : Measure X}

/-- The ingredients of a **mixed binomial process** with mixing distribution `V` and sampling
distribution `Q` (Last–Penrose Definition 3.4): a number of points `κ` with distribution `V`
and an independent sequence `x 0, x 1, …` of independent random elements of `X` with
distribution `Q`. The process itself is `mixedBinomial κ x = ∑_{n < κ} δ_{x n}`. -/
structure IsMixedBinomial (κ : Ω → ℕ) (x : ℕ → Ω → X) (V : Measure ℕ) (Q : Measure X)
    (P : Measure Ω) : Prop where
  /-- Constitutive (LP §3.2, Def 3.4): `κ` is a random variable. -/
  measurable_count : Measurable κ
  /-- Constitutive (LP §3.2, Def 3.4): the `x n` are random elements of `X`. -/
  measurable_point : ∀ n, Measurable (x n)
  /-- Constitutive (LP §3.2, Def 3.4): `κ` has the mixing distribution `V`. -/
  hasLaw_count : HasLaw κ V P
  /-- Constitutive (LP §3.2, Def 3.4): each `x n` has the sampling distribution `Q`. -/
  hasLaw_point : ∀ n, HasLaw (x n) Q P
  /-- Constitutive (LP §3.2, Def 3.4): the `x n` are independent. -/
  iIndepFun_point : iIndepFun x P
  /-- Constitutive (LP §3.2, Def 3.4): `κ` is independent of the sequence `(x n)`. -/
  indepFun_count_point : IndepFun κ (fun ω n => x n ω) P

/-- The process `∑_{n < κ} δ_{x n}` built from an `ℕ`-valued number of points `κ` and a
sequence of points `x` (Last–Penrose (3.2)). It is a mixed binomial process when
`IsMixedBinomial κ x V Q P` holds. -/
noncomputable def mixedBinomial [MeasurableSpace X] (κ : Ω → ℕ) (x : ℕ → Ω → X) :
    Ω → Measure X :=
  fun ω => sumDirac (κ ω : ℕ∞) (fun n => x n ω)

lemma mixedBinomial_apply (κ : Ω → ℕ) (x : ℕ → Ω → X) (ω : Ω) :
    mixedBinomial κ x ω = ∑ n ∈ Finset.range (κ ω), Measure.dirac (x n ω) := by
  exact sumDirac_natCast _ _

/-- A mixed binomial process is a point process. -/
lemma IsMixedBinomial.isPointProcess (h : IsMixedBinomial κ x V Q P) :
    IsPointProcess (mixedBinomial κ x) := by
  exact isPointProcess_sumDirac (Measurable.of_discrete.comp h.measurable_count)
    h.measurable_point

/-- A mixed binomial process is a proper point process. -/
lemma IsMixedBinomial.isProper (h : IsMixedBinomial κ x V Q P) :
    IsProper (mixedBinomial κ x) P := by
  exact isProper_sumDirac (Measurable.of_discrete.comp h.measurable_count) h.measurable_point P

/-- Integrating a function of `(κ, (x n)ₙ)` against `P` amounts to integrating it against the
product of `V` and the law of the sequence: `κ` is independent of `(x n)ₙ`. -/
private lemma IsMixedBinomial.lintegral_comp (h : IsMixedBinomial κ x V Q P)
    {F : ℕ × (ℕ → X) → ℝ≥0∞} (hF : ∀ m, Measurable fun y => F (m, y)) :
    ∫⁻ ω, F (κ ω, fun n => x n ω) ∂P = ∫⁻ m, ∫⁻ ω, F (m, fun n => x n ω) ∂P ∂V := by
  have hP : IsProbabilityMeasure P := h.iIndepFun_point.isProbabilityMeasure
  have hX : Measurable fun ω n => x n ω := measurable_pi_iff.mpr h.measurable_point
  have hFm : Measurable F := measurable_from_prod_countable_right hF
  have hmap : P.map (fun ω => (κ ω, fun n => x n ω)) = V.prod (P.map fun ω n => x n ω) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map h.measurable_count.aemeasurable
      hX.aemeasurable).1 h.indepFun_count_point, h.hasLaw_count.map_eq]
  rw [← lintegral_map hFm (h.measurable_count.prodMk hX), hmap,
    lintegral_prod _ hFm.aemeasurable]
  exact lintegral_congr fun m => lintegral_map (hF m) hX

/-- **Last–Penrose Exercise 3.5.** The Laplace functional of a mixed binomial process is
`G_V(∫ e^{-u} dQ)`, where `G_V(s) = ∑ₙ V{n} sⁿ` is the generating function of the mixing
distribution. -/
theorem IsMixedBinomial.laplaceFunctional_eq
    -- USER-INPUT: mixed binomial process with mixing law `V`, sampling law `Q`; LP Def 3.4
    (h : IsMixedBinomial κ x V Q P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Exercise 3.5
    (hu : Measurable u) :
    laplaceFunctional (mixedBinomial κ x) P u = ∫⁻ n, (∫⁻ a, expNeg (u a) ∂Q) ^ n ∂V := by
  have hP : IsProbabilityMeasure P := h.iIndepFun_point.isProbabilityMeasure
  let F : ℕ × (ℕ → X) → ℝ≥0∞ := fun p => expNeg (∑ n ∈ Finset.range p.1, u (p.2 n))
  have hF : ∀ m, Measurable fun y => F (m, y) := by
    intro m
    change Measurable fun y : ℕ → X => expNeg (∑ n ∈ Finset.range m, u (y n))
    have h1 : ∀ n, Measurable fun y : ℕ → X => u (y n) := fun n =>
      hu.comp (measurable_pi_apply n)
    exact measurable_expNeg.comp (Finset.measurable_sum (Finset.range m) fun n _ => h1 n)
  have key : ∀ ω, expNeg (∫⁻ a, u a ∂mixedBinomial κ x ω) = F (κ ω, fun n => x n ω) := by
    intro ω
    rw [mixedBinomial_apply, lintegral_finsetSum_measure]
    exact congrArg expNeg (Finset.sum_congr rfl fun n _ => lintegral_dirac' _ hu)
  calc laplaceFunctional (mixedBinomial κ x) P u
      = ∫⁻ ω, F (κ ω, fun n => x n ω) ∂P := lintegral_congr fun ω => key ω
    _ = ∫⁻ m, ∫⁻ ω, F (m, fun n => x n ω) ∂P ∂V := h.lintegral_comp hF
    _ = ∫⁻ n, (∫⁻ a, expNeg (u a) ∂Q) ^ n ∂V := by
        refine lintegral_congr fun m => ?_
        rw [← laplaceFunctional_sum_dirac (m := m) (x := fun i : Fin m => x i)
          (h.iIndepFun_point.precomp Fin.val_injective) (fun i => h.hasLaw_point i) hu]
        refine lintegral_congr fun ω => ?_
        change expNeg (∑ n ∈ Finset.range m, u (x n ω)) =
          expNeg (∫⁻ a, u a ∂∑ i : Fin m, Measure.dirac (x i ω))
        rw [lintegral_finsetSum_measure, ← Fin.sum_univ_eq_sum_range (fun n => u (x n ω)) m]
        exact congrArg expNeg (Finset.sum_congr rfl fun i _ => (lintegral_dirac' _ hu).symm)

/-- The intensity measure of a mixed binomial process is `E[κ] · Q`. -/
theorem IsMixedBinomial.intensity_eq
    -- USER-INPUT: mixed binomial process with mixing law `V`, sampling law `Q`; LP Def 3.4
    (h : IsMixedBinomial κ x V Q P) :
    intensity (mixedBinomial κ x) P = (∫⁻ n, (n : ℝ≥0∞) ∂V) • Q := by
  have hP : IsProbabilityMeasure P := h.iIndepFun_point.isProbabilityMeasure
  ext B hB
  rw [h.isPointProcess.intensity_apply P hB, Measure.smul_apply, smul_eq_mul]
  let F : ℕ × (ℕ → X) → ℝ≥0∞ := fun p => ∑ n ∈ Finset.range p.1, B.indicator 1 (p.2 n)
  have hF : ∀ m, Measurable fun y => F (m, y) := by
    intro m
    change Measurable fun y : ℕ → X => ∑ n ∈ Finset.range m, B.indicator 1 (y n)
    have h1 : ∀ n, Measurable fun y : ℕ → X => B.indicator (1 : X → ℝ≥0∞) (y n) := fun n =>
      (measurable_one.indicator hB).comp (measurable_pi_apply n)
    exact Finset.measurable_sum (Finset.range m) fun n _ => h1 n
  have hQB : ∀ n, ∫⁻ ω, B.indicator 1 (x n ω) ∂P = Q B := by
    intro n
    rw [← lintegral_indicator_one hB, ← (h.hasLaw_point n).map_eq,
      lintegral_map (measurable_one.indicator hB) (h.measurable_point n)]
  calc ∫⁻ ω, mixedBinomial κ x ω B ∂P
      = ∫⁻ ω, F (κ ω, fun n => x n ω) ∂P := lintegral_congr fun ω => by
        rw [mixedBinomial_apply, Measure.finsetSum_apply]
        exact Finset.sum_congr rfl fun n _ => Measure.dirac_apply' _ hB
    _ = ∫⁻ m, ∫⁻ ω, F (m, fun n => x n ω) ∂P ∂V := h.lintegral_comp hF
    _ = ∫⁻ m, (m : ℝ≥0∞) * Q B ∂V := by
        refine lintegral_congr fun m => ?_
        change ∫⁻ ω, ∑ n ∈ Finset.range m, B.indicator 1 (x n ω) ∂P = _
        have h1 : ∀ n ∈ Finset.range m,
            Measurable fun ω => B.indicator (1 : X → ℝ≥0∞) (x n ω) := fun n _ =>
          (measurable_one.indicator hB).comp (h.measurable_point n)
        rw [lintegral_finsetSum (f := fun n ω => B.indicator (1 : X → ℝ≥0∞) (x n ω)) _ h1]
        simp only [hQB, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (∫⁻ n, (n : ℝ≥0∞) ∂V) * Q B := lintegral_mul_const _ Measurable.of_discrete

/-- **Last–Penrose Proposition 3.5.** A mixed binomial process with mixing distribution
`Po(γ)`, `γ ≥ 0`, and sampling distribution `Q` is a Poisson process with intensity measure
`γ Q`. -/
theorem IsMixedBinomial.isPoissonProcess {γ : ℝ≥0}
    -- USER-INPUT: mixed binomial process with mixing law `Po(γ)`, sampling law `Q`; LP Prop 3.5
    (h : IsMixedBinomial κ x (poissonMeasure γ) Q P) :
    IsPoissonProcess (mixedBinomial κ x) ((γ : ℝ≥0∞) • Q) P := by
  have hP : IsProbabilityMeasure P := h.iIndepFun_point.isProbabilityMeasure
  have hQ : IsProbabilityMeasure Q := by
    rw [← (h.hasLaw_point 0).map_eq]
    infer_instance
  refine isPoissonProcess_of_laplaceFunctional h.isPointProcess fun u hu => ?_
  have hs : ∫⁻ a, expNeg (u a) ∂Q ≤ 1 :=
    (lintegral_mono fun a => expNeg_le_one _).trans (by simp)
  have hsub : ∫⁻ a, (1 - expNeg (u a)) ∂Q = 1 - ∫⁻ a, expNeg (u a) ∂Q := by
    rw [lintegral_sub (f := fun _ => (1 : ℝ≥0∞)) (g := fun a => expNeg (u a))
      (measurable_expNeg.comp hu) (hs.trans_lt one_lt_top).ne
      (Filter.Eventually.of_forall fun a => expNeg_le_one _), lintegral_const, measure_univ,
      one_mul]
  rw [h.laplaceFunctional_eq hu, lintegral_pow_poissonMeasure γ hs, lintegral_smul_measure,
    smul_eq_mul, hsub]

end StatLean.TimeSeries.PointProcess
