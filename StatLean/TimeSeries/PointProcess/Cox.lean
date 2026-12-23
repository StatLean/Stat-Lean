import StatLean.TimeSeries.PointProcess.ForMathlib.MeasureCutoff
import StatLean.TimeSeries.PointProcess.Poisson.Embedding

/-!
# Cox processes

A **Cox process** (doubly stochastic Poisson process) directed by a random measure `ξ` is a
point process `η` which, conditionally on `ξ`, is a Poisson process with intensity measure `ξ`
(Brémaud Definition 1.1.10). This file defines the notion through the conditional Laplace
functional and proves:

* `IsCoxProcess.laplaceFunctional_eq`: `L_η(u) = L_ξ(1 - e^{-u})`;
* `IsCoxProcess.lintegral_mul_comp_apply`: conditionally on `ξ`, the number of points `η(B)` is
  Poisson with parameter `ξ(B)`; consequently `IsCoxProcess.intensity_eq` (the intensity
  measures of `η` and `ξ` agree), `IsCoxProcess.lintegral_apply_sq`
  (`E η(B)² = E ξ(B) + E ξ(B)²`: overdispersion) and `IsCoxProcess.measure_apply_eq_zero`
  (`P(η(B) = 0) = E e^{-ξ(B)}`);
* `isCoxProcess_const_iff`: a Cox process directed by a deterministic measure is a Poisson
  process, and conversely;
* `IsCoxProcess.laplaceFunctional_smul`: the Laplace functional of a mixed Poisson process;
* `exists_isCoxProcess`: for every random density `F(ζ, ·)` with respect to a σ-finite measure
  `μ` there is a Cox process directed by `F(ζ, x) μ(dx)`, constructed by embedding: the points
  of a Poisson process on `X × ℝ₊`, independent of `ζ`, under the graph of `F(ζ, ·)`.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §1.1, Definition 1.1.10;
§5.7, Theorem 5.7.3. G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018: §13.2, Definition 13.5 and equation (13.11) in the proof of
Theorem 13.7. (`Br §1.1`, `Br §5.7`, `LP §13.2`.)

**Proof formalization notes.**
* *Definition.* The book asks that, given a σ-field `𝒢 ⊇ σ(ξ)`, `η` be a Poisson process with
  intensity measure `ξ`. Here `𝒢 = σ(ξ)`, and the conditional statement is expressed without
  conditional distributions: for all measurable `g ≥ 0` on the space of measures and `u ≥ 0` on
  `X`, `E[g(ξ) e^{-∫ u dη}] = E[g(ξ) e^{-∫ (1 - e^{-u}) dξ}]`. Since the Laplace functional
  characterises the law of a point process, this says that the conditional law of `η` given `ξ`
  is the law of a Poisson process with intensity measure `ξ`.
* *Counts.* For bounded `g` the two finite measures `E[g(ξ) 1{η(B) ∈ ·}]` and
  `E[g(ξ) Po(ξ(B))(·)]` on `[0, ∞]` have the same Laplace transform, hence coincide
  (`Measure.ext_of_lintegral_expNeg_mul`).
* *Existence.* On the product of a probability space carrying a Poisson process `Φ` on
  `X × ℝ₊` with intensity `μ ⊗ ℓ` and of the space of `ζ`, the points of `Φ` under the graph
  of `F(ζ, ·)` form, for each fixed value of `ζ`, a Poisson process with intensity
  `F(ζ, x) μ(dx)` (`isPoissonProcess_embed`); Tonelli's theorem gives the defining identity. To
  have a measurable construction `Φ` is first cut off to the configurations that are finite on
  a covering sequence of sets of finite intensity.

**Bibliographic comments.** D. R. Cox, *Some statistical methods connected with series of
events*, J. Roy. Statist. Soc. Ser. B 17 (1955).
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The extended Poisson distribution `Po(γ)` on `[0, ∞]` depends measurably on its parameter
`γ ∈ [0, ∞]`. -/
lemma measurable_ePoissonMeasure : Measurable ePoissonMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun γ : ℝ≥0∞ => ePoissonMeasure γ s) = fun γ =>
      if γ = ∞ then Measure.dirac ∞ s
      else ∑' n : ℕ, ENNReal.ofReal (Real.exp (-γ.toReal) * γ.toReal ^ n / n.factorial) *
        s.indicator 1 (n : ℝ≥0∞) := by
    funext γ
    split_ifs with h
    · rw [h, ePoissonMeasure_top]
    · rw [ePoissonMeasure_of_ne_top h, Measure.map_apply measurable_from_nat hs, poissonMeasure,
        Measure.sum_apply_of_countable]
      refine tsum_congr fun n => ?_
      rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases hn : (n : ℝ≥0∞) ∈ s
      · have hn' : n ∈ (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' s := hn
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn']
        rfl
      · have hn' : n ∉ (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' s := hn
        rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn', mul_zero, mul_zero]
  rw [heq]
  refine Measurable.ite (measurableSet_singleton ∞) measurable_const ?_
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  refine .iSup fun t => t.measurable_fun_sum fun n _ => ?_
  refine Measurable.mul_const (ENNReal.measurable_ofReal.comp ?_) _
  exact ((Real.measurable_exp.comp ENNReal.measurable_toReal.neg).mul
    (ENNReal.measurable_toReal.pow_const n)).div_const _

end ProbabilityTheory

namespace StatLean.TimeSeries.PointProcess

universe u

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}

/-- **Cox process** (Brémaud Definition 1.1.10; Last–Penrose Definition 13.5). A point process
`η` is a Cox process directed by the random measure `ξ` under `P` if, conditionally on `ξ`, it
is a Poisson process with intensity measure `ξ`. The conditional statement is expressed
through Laplace functionals:
`E[g(ξ) e^{-∫ u dη}] = E[g(ξ) e^{-∫ (1 - e^{-u}) dξ}]` for all measurable `g, u ≥ 0`. -/
structure IsCoxProcess (η ξ : Ω → Measure X) (P : Measure Ω) : Prop where
  /-- Constitutive (Br §1.1, Def 1.1.10): a Cox process is a point process. -/
  isPointProcess : IsPointProcess η
  /-- Constitutive (Br §1.1, Def 1.1.10): the directing measure is a random measure. -/
  measurable_directing : Measurable ξ
  /-- Constitutive (Br §1.1, Def 1.1.10): given `ξ`, `η` is a Poisson process with intensity
  measure `ξ`, expressed through the conditional Laplace functional. -/
  lintegral_mul_expNeg : ∀ (g : Measure X → ℝ≥0∞) (u : X → ℝ≥0∞), Measurable g → Measurable u →
    ∫⁻ ω, g (ξ ω) * expNeg (∫⁻ x, u x ∂(η ω)) ∂P =
      ∫⁻ ω, g (ξ ω) * expNeg (∫⁻ x, (1 - expNeg (u x)) ∂(ξ ω)) ∂P

/-- `∫ c 1_B dν = c ν(B)`, also for `c = ∞`. -/
private lemma lintegral_const_mul_indicator_one (ν : Measure X) (c : ℝ≥0∞) {B : Set X}
    (hB : MeasurableSet B) : ∫⁻ x, c * B.indicator 1 x ∂ν = c * ν B := by
  rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]

/-- `∫ (1 - e^{-c 1_B}) dν = ν(B) (1 - e^{-c})`. -/
private lemma lintegral_one_sub_expNeg_mul_indicator (ν : Measure X) (c : ℝ≥0∞) {B : Set X}
    (hB : MeasurableSet B) :
    ∫⁻ x, (1 - expNeg (c * B.indicator 1 x)) ∂ν = ν B * (1 - expNeg c) := by
  have hpt : ∀ x, 1 - expNeg (c * B.indicator 1 x) = (1 - expNeg c) * B.indicator 1 x := by
    intro x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx]
  rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_one.indicator hB),
    lintegral_indicator_one hB, mul_comm]

/-- The indicator of the event `{ξ ∈ A}` times a function of `ξ` is a function of `ξ`. -/
private lemma indicator_preimage_mul (ξ : Ω → Measure X) (A : Set (Measure X))
    (g : Measure X → ℝ≥0∞) (φ : Ω → ℝ≥0∞) (ω : Ω) :
    (ξ ⁻¹' A).indicator (fun ω => g (ξ ω) * φ ω) ω = A.indicator g (ξ ω) * φ ω := by
  by_cases hω : ξ ω ∈ A
  · have hω' : ω ∈ ξ ⁻¹' A := hω
    rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω]
  · have hω' : ω ∉ ξ ⁻¹' A := hω
    rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω, zero_mul]

/-- `E[g(ξ) φ] = ∫ g d((φ · P) ∘ ξ⁻¹)`: integrals of a function of `ξ` against a weight are
integrals against the image under `ξ` of the weighted measure. -/
private lemma lintegral_mul_eq_lintegral_map_withDensity {P : Measure Ω} {ξ : Ω → Measure X}
    (hξ : Measurable ξ) {g : Measure X → ℝ≥0∞} (hg : Measurable g) {φ : Ω → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω, g (ξ ω) * φ ω ∂P = ∫⁻ ν, g ν ∂((P.withDensity φ).map ξ) := by
  have hgξ : Measurable fun ω => g (ξ ω) := hg.comp hξ
  rw [lintegral_map hg hξ, lintegral_withDensity_eq_lintegral_mul P hφ hgξ]
  refine lintegral_congr fun ω => ?_
  rw [Pi.mul_apply, mul_comm]

section Properties

variable {P : Measure Ω} {η ξ : Ω → Measure X}

/-- **Laplace functional of a Cox process** (Last–Penrose (13.11), in the proof of Theorem 13.7):
`L_η(u) = E[exp(-∫ (1 - e^{-u}) dξ)] = L_ξ(1 - e^{-u})`. -/
theorem IsCoxProcess.laplaceFunctional_eq
    -- USER-INPUT: `η` is a Cox process directed by `ξ`; Br Def 1.1.10
    (h : IsCoxProcess η ξ P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP (13.11)
    (hu : Measurable u) :
    laplaceFunctional η P u = laplaceFunctional ξ P (fun x => 1 - expNeg (u x)) := by
  have key := h.lintegral_mul_expNeg (fun _ => 1) u measurable_const hu
  simpa only [laplaceFunctional, one_mul] using key

/-- Restricting the underlying measure to an event `{ξ ∈ A}` determined by the directing
measure preserves the Cox property. -/
private lemma IsCoxProcess.restrict (h : IsCoxProcess η ξ P) {A : Set (Measure X)}
    (hA : MeasurableSet A) : IsCoxProcess η ξ (P.restrict (ξ ⁻¹' A)) := by
  have hξA : MeasurableSet (ξ ⁻¹' A) := h.measurable_directing hA
  refine ⟨h.isPointProcess, h.measurable_directing, fun g u hg hu => ?_⟩
  rw [← lintegral_indicator hξA, ← lintegral_indicator hξA,
    lintegral_congr (indicator_preimage_mul ξ A g _),
    lintegral_congr (indicator_preimage_mul ξ A g _)]
  exact h.lintegral_mul_expNeg _ u (hg.indicator hA) hu

/-- The number of points `η(B)` of a Cox process has the mixed Poisson distribution
`E[Po(ξ(B))]`. -/
private lemma IsCoxProcess.map_apply_eq_bind [IsFiniteMeasure P] (h : IsCoxProcess η ξ P)
    {B : Set X} (hB : MeasurableSet B) :
    P.map (fun ω => η ω B) = P.bind fun ω => ePoissonMeasure (ξ ω B) := by
  have hηB : Measurable fun ω => η ω B :=
    (Measure.measurable_coe hB).comp h.isPointProcess.measurable
  have hξB : Measurable fun ω => ξ ω B := (Measure.measurable_coe hB).comp h.measurable_directing
  have hκ : Measurable fun ω => ePoissonMeasure (ξ ω B) := measurable_ePoissonMeasure.comp hξB
  have hfin : IsFiniteMeasure (P.bind fun ω => ePoissonMeasure (ξ ω B)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    simp only [measure_univ, lintegral_one]
    exact measure_lt_top P _
  refine Measure.ext_of_lintegral_expNeg_mul fun c => ?_
  have hc : Measurable fun x : ℝ≥0∞ => expNeg ((c : ℝ≥0∞) * x) :=
    measurable_expNeg.comp (measurable_id.const_mul _)
  have hcox := h.lintegral_mul_expNeg (fun _ => 1) (fun x => (c : ℝ≥0∞) * B.indicator 1 x)
    measurable_const ((measurable_one.indicator hB).const_mul _)
  simp only [one_mul, lintegral_const_mul_indicator_one _ _ hB,
    lintegral_one_sub_expNeg_mul_indicator _ _ hB] at hcox
  rw [lintegral_map hc hηB, Measure.lintegral_bind hκ.aemeasurable hc.aemeasurable, hcox]
  simp only [lintegral_expNeg_mul_ePoissonMeasure]

/-- The law of the count `η(B)` of a Cox process, integrated against a test function. -/
private lemma IsCoxProcess.lintegral_comp_apply [IsFiniteMeasure P] (h : IsCoxProcess η ξ P)
    {B : Set X} (hB : MeasurableSet B) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (η ω B) ∂P = ∫⁻ ω, ∫⁻ k, f k ∂(ePoissonMeasure (ξ ω B)) ∂P := by
  have hηB : Measurable fun ω => η ω B :=
    (Measure.measurable_coe hB).comp h.isPointProcess.measurable
  have hκ : Measurable fun ω => ePoissonMeasure (ξ ω B) :=
    measurable_ePoissonMeasure.comp ((Measure.measurable_coe hB).comp h.measurable_directing)
  rw [← Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable, ← h.map_apply_eq_bind hB,
    lintegral_map hf hηB]

/-- **Conditional law of the counts of a Cox process.** Conditionally on `ξ`, the number of
points `η(B)` has the Poisson distribution with parameter `ξ(B)`:
`E[g(ξ) f(η(B))] = E[g(ξ) ∫ f dPo(ξ(B))]` for all measurable `g, f ≥ 0`. -/
theorem IsCoxProcess.lintegral_mul_comp_apply
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: `η` is a Cox process directed by `ξ`; Br Def 1.1.10
    (h : IsCoxProcess η ξ P) {g : Measure X → ℝ≥0∞}
    -- USER-INPUT: `g` is a measurable function of the directing measure; Br Def 1.1.10
    (hg : Measurable g) {B : Set X}
    -- USER-INPUT: `B` is measurable; Br Def 1.1.10
    (hB : MeasurableSet B) {f : ℝ≥0∞ → ℝ≥0∞}
    -- USER-INPUT: `f` is measurable; Br Def 1.1.10
    (hf : Measurable f) :
    ∫⁻ ω, g (ξ ω) * f (η ω B) ∂P =
      ∫⁻ ω, g (ξ ω) * ∫⁻ k, f k ∂(ePoissonMeasure (ξ ω B)) ∂P := by
  have hξ := h.measurable_directing
  have hF : Measurable fun ω => f (η ω B) :=
    hf.comp ((Measure.measurable_coe hB).comp h.isPointProcess.measurable)
  have hG : Measurable fun ω => ∫⁻ k, f k ∂(ePoissonMeasure (ξ ω B)) :=
    (Measure.measurable_lintegral hf).comp
      (measurable_ePoissonMeasure.comp ((Measure.measurable_coe hB).comp hξ))
  have key : (P.withDensity fun ω => f (η ω B)).map ξ =
      (P.withDensity fun ω => ∫⁻ k, f k ∂(ePoissonMeasure (ξ ω B))).map ξ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hξ hA, Measure.map_apply hξ hA, withDensity_apply _ (hξ hA),
      withDensity_apply _ (hξ hA)]
    exact (h.restrict hA).lintegral_comp_apply hB hf
  rw [lintegral_mul_eq_lintegral_map_withDensity hξ hg hF,
    lintegral_mul_eq_lintegral_map_withDensity hξ hg hG, key]

/-- The conditional mean of the number of points of a Cox process in `B`, given the directing
measure `ξ`, is `ξ(B)`. -/
theorem IsCoxProcess.lintegral_mul_apply
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: `η` is a Cox process directed by `ξ`; Br Def 1.1.10
    (h : IsCoxProcess η ξ P) {g : Measure X → ℝ≥0∞}
    -- USER-INPUT: `g` is a measurable function of the directing measure; Br Def 1.1.10
    (hg : Measurable g) {B : Set X}
    -- USER-INPUT: `B` is measurable; Br Def 1.1.10
    (hB : MeasurableSet B) :
    ∫⁻ ω, g (ξ ω) * η ω B ∂P = ∫⁻ ω, g (ξ ω) * ξ ω B ∂P := by
  have key := h.lintegral_mul_comp_apply hg hB (f := fun k => k) measurable_id
  simpa only [lintegral_id_ePoissonMeasure] using key

/-- **Intensity measure of a Cox process**: it is the intensity measure of the directing
random measure. -/
theorem IsCoxProcess.intensity_eq
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: `η` is a Cox process directed by `ξ`; Br Def 1.1.10
    (h : IsCoxProcess η ξ P) :
    intensity η P = intensity ξ P := by
  ext B hB
  rw [h.isPointProcess.intensity_apply P hB,
    intensity_apply h.measurable_directing.aemeasurable hB]
  have key := h.lintegral_comp_apply hB (f := fun k => k) measurable_id
  simpa only [lintegral_id_ePoissonMeasure] using key

/-- **Second moment of the counts of a Cox process**: `E η(B)² = E ξ(B) + E ξ(B)²`. Hence the
variance of `η(B)` is `E ξ(B) + Var ξ(B)`, which exceeds the mean unless `ξ(B)` is
deterministic (overdispersion). -/
theorem IsCoxProcess.lintegral_apply_sq
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: `η` is a Cox process directed by `ξ`; Br Def 1.1.10
    (h : IsCoxProcess η ξ P) {B : Set X}
    -- USER-INPUT: `B` is measurable; Br Def 1.1.10
    (hB : MeasurableSet B) :
    ∫⁻ ω, (η ω B) ^ 2 ∂P = ∫⁻ ω, ξ ω B ∂P + ∫⁻ ω, (ξ ω B) ^ 2 ∂P := by
  have hξB : Measurable fun ω => ξ ω B := (Measure.measurable_coe hB).comp h.measurable_directing
  have key := h.lintegral_comp_apply hB (f := fun k => k ^ 2) (measurable_id.pow_const 2)
  simp only [lintegral_sq_ePoissonMeasure] at key
  rw [key, lintegral_add_left hξB]

/-- **Void probabilities of a Cox process**: `P(η(B) = 0) = E[e^{-ξ(B)}]`. -/
theorem IsCoxProcess.measure_apply_eq_zero
    -- USER-INPUT: `η` is a Cox process directed by `ξ`; Br Def 1.1.10
    (h : IsCoxProcess η ξ P) {B : Set X}
    -- USER-INPUT: `B` is measurable; Br Def 1.1.10
    (hB : MeasurableSet B) :
    P {ω | η ω B = 0} = ∫⁻ ω, expNeg (ξ ω B) ∂P := by
  rw [measure_apply_eq_zero_eq_laplaceFunctional h.isPointProcess.measurable P hB,
    h.laplaceFunctional_eq (measurable_const.indicator hB)]
  refine lintegral_congr fun ω => ?_
  congr 1
  refine (lintegral_congr fun x => ?_).trans (lintegral_indicator_one hB)
  by_cases hx : x ∈ B
  · simp [hx]
  · simp [hx]

/-- **Laplace functional of a mixed Poisson process** (Brémaud Definition 1.1.10). If the
directing measure is `Y · Λ` for a random variable `Y ≥ 0` and a fixed measure `Λ`, then
`L_η(u) = E[exp(-Y ∫ (1 - e^{-u}) dΛ)]`, the Laplace transform of `Y` at
`∫ (1 - e^{-u}) dΛ`. -/
theorem IsCoxProcess.laplaceFunctional_smul {Y : Ω → ℝ≥0∞} {Λ : Measure X}
    -- USER-INPUT: `η` is a mixed Poisson process: a Cox process directed by `Y · Λ`; Br §1.1
    (h : IsCoxProcess η (fun ω => Y ω • Λ) P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable
    (hu : Measurable u) :
    laplaceFunctional η P u = ∫⁻ ω, expNeg (Y ω * ∫⁻ x, (1 - expNeg (u x)) ∂Λ) ∂P := by
  rw [h.laplaceFunctional_eq hu]
  simp only [laplaceFunctional, lintegral_smul_measure, smul_eq_mul]

/-- A Poisson process is a Cox process directed by its (deterministic) intensity measure. -/
theorem IsPoissonProcess.isCoxProcess {Λ : Measure X}
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; Br Def 1.1.9
    (hη : IsPoissonProcess η Λ P) :
    IsCoxProcess η (fun _ => Λ) P := by
  have := hη.isProbabilityMeasure
  refine ⟨hη.isPointProcess, measurable_const, fun g u _ hu => ?_⟩
  have hm : Measurable fun ω => expNeg (∫⁻ x, u x ∂(η ω)) :=
    measurable_expNeg.comp ((Measure.measurable_lintegral hu).comp hη.measurable)
  have hL : ∫⁻ ω, expNeg (∫⁻ x, u x ∂(η ω)) ∂P = expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Λ) :=
    hη.laplaceFunctional_eq hu
  change ∫⁻ ω, g Λ * expNeg (∫⁻ x, u x ∂(η ω)) ∂P =
    ∫⁻ _, g Λ * expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Λ) ∂P
  rw [lintegral_const_mul _ hm, hL, lintegral_const, measure_univ, mul_one]

/-- **A Cox process directed by a deterministic measure is a Poisson process**, and
conversely. -/
theorem isCoxProcess_const_iff {Λ : Measure X}
    -- USER-INPUT: `P` is a probability measure; Br §1.1
    [IsProbabilityMeasure P] :
    IsCoxProcess η (fun _ => Λ) P ↔ IsPoissonProcess η Λ P := by
  refine ⟨fun h => ?_, IsPoissonProcess.isCoxProcess⟩
  refine isPoissonProcess_of_laplaceFunctional h.isPointProcess fun u hu => ?_
  rw [h.laplaceFunctional_eq hu]
  simp only [laplaceFunctional, lintegral_const, measure_univ, mul_one]

end Properties

/-! ### Existence by Poisson embedding -/

/-- A Poisson process cut off along a sequence of sets of finite intensity is still a Poisson
process with the same intensity measure: the cutoff changes it on a null set only. -/
private lemma isPoissonProcess_cutoff {Y : Type*} {mY : MeasurableSpace Y} {P₀ : Measure Ω}
    {Φ : Ω → Measure Y} {Λ : Measure Y} (hΦ : IsPoissonProcess Φ Λ P₀) {D : ℕ → Set Y}
    (hD : ∀ n, MeasurableSet (D n)) (hfin : ∀ n, Λ (D n) ≠ ∞) :
    IsPoissonProcess (fun ω => Measure.cutoff D (Φ ω)) Λ P₀ := by
  have hpp : IsPointProcess fun ω => Measure.cutoff D (Φ ω) := by
    refine ⟨(Measure.measurable_cutoff hD).comp hΦ.measurable, fun ω => ?_⟩
    by_cases h : ∀ n, Φ ω (D n) < ∞
    · rw [Measure.cutoff_of_forall_lt_top h]
      exact hΦ.isPointProcess.isCountingMeasure ω
    · rw [Measure.cutoff_of_not_forall_lt_top h]
      exact isCountingMeasure_zero
  refine hΦ.congr hpp ?_
  filter_upwards [ae_all_iff.2 fun n => hΦ.ae_apply_lt_top (hD n) (hfin n)] with ω hω
  exact (Measure.cutoff_of_forall_lt_top hω).symm

/-- Joint measurability, in the parameter `z` and the driving configuration, of the points of
the cut-off configuration under the graph of `F (z, ·)`. -/
private lemma measurable_embed_cutoff {Z : Type*} {mZ : MeasurableSpace Z} {D : ℕ → Set (X × ℝ)}
    (hD : ∀ n, MeasurableSet (D n)) (hcov : ⋃ n, D n = univ) {Φ : Ω → Measure (X × ℝ)}
    (hΦ : Measurable Φ) {F : Z × X → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : Z × Ω => embed (Measure.cutoff D (Φ a.2)) fun x => F (a.1, x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let S : Set ((Z × Ω) × (X × ℝ)) :=
    {q | q.2.1 ∈ B ∧ 0 ≤ q.2.2 ∧ ENNReal.ofReal q.2.2 < F (q.1.1, q.2.1)}
  have h1 : Measurable fun q : (Z × Ω) × (X × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : (Z × Ω) × (X × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  have h3 : Measurable fun q : (Z × Ω) × (X × ℝ) => F (q.1.1, q.2.1) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk h1)
  have hS1 : MeasurableSet {q : (Z × Ω) × (X × ℝ) | q.2.1 ∈ B} := h1 hB
  have hS2 : MeasurableSet {q : (Z × Ω) × (X × ℝ) | 0 ≤ q.2.2} :=
    measurableSet_le measurable_const h2
  have hS3 : MeasurableSet {q : (Z × Ω) × (X × ℝ) | ENNReal.ofReal q.2.2 < F (q.1.1, q.2.1)} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp h2) h3
  have hS : MeasurableSet S := hS1.inter (hS2.inter hS3)
  have hmeas := Measure.measurable_cutoff_apply_prodMk hD hcov
    (κ := fun a : Z × Ω => Φ a.2) (hΦ.comp measurable_snd) hS
  have heq : ∀ a : Z × Ω, embed (Measure.cutoff D (Φ a.2)) (fun x => F (a.1, x)) B =
      Measure.cutoff D (Φ a.2) (Prod.mk a ⁻¹' S) := by
    intro a
    rw [embed_apply hB]
    congr 1
    ext p
    exact ⟨fun hp => ⟨hp.1.1, hp.2⟩, fun hp => ⟨⟨hp.1, Set.mem_univ _⟩, hp.2⟩⟩
  simp only [heq]
  exact hmeas

/-- The measure with density `F (z, ·)` depends measurably on the parameter `z`. -/
private lemma measurable_withDensity_prodMk {Z : Type*} {mZ : MeasurableSpace Z} (μ : Measure X)
    [SFinite μ] {F : Z × X → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z : Z => μ.withDensity fun x => F (z, x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [withDensity_apply _ hB]
  exact hF.lintegral_prod_right'

/-- **A mixture of Poisson processes is a Cox process.** If `N (z, ·)` is, for every value `z`
of the parameter, a Poisson process with intensity measure `κ z`, then on the product space `N`
is a Cox process directed by `κ` of the first coordinate. -/
private lemma isCoxProcess_prod {Z : Type*} {mZ : MeasurableSpace Z} {Q : Measure Z}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {N : Z × Ω → Measure X} {κ : Z → Measure X}
    (hN : IsPointProcess N) (hκ : Measurable κ)
    (h : ∀ z, IsPoissonProcess (fun ω => N (z, ω)) (κ z) P₀) :
    IsCoxProcess N (fun a => κ a.1) (Q.prod P₀) := by
  have hκ1 : Measurable fun a : Z × Ω => κ a.1 := hκ.comp measurable_fst
  refine ⟨hN, hκ1, fun g u hg hu => ?_⟩
  have hgκ : Measurable fun a : Z × Ω => g (κ a.1) := hg.comp hκ1
  have hu1 : Measurable fun x => 1 - expNeg (u x) :=
    measurable_const.sub (measurable_expNeg.comp hu)
  have hL : Measurable fun a : Z × Ω => g (κ a.1) * expNeg (∫⁻ x, u x ∂(N a)) :=
    hgκ.mul (measurable_expNeg.comp ((Measure.measurable_lintegral hu).comp hN.measurable))
  have hR : Measurable fun a : Z × Ω =>
      g (κ a.1) * expNeg (∫⁻ x, (1 - expNeg (u x)) ∂(κ a.1)) :=
    hgκ.mul (measurable_expNeg.comp ((Measure.measurable_lintegral hu1).comp hκ1))
  change ∫⁻ a, g (κ a.1) * expNeg (∫⁻ x, u x ∂(N a)) ∂(Q.prod P₀) =
    ∫⁻ a, g (κ a.1) * expNeg (∫⁻ x, (1 - expNeg (u x)) ∂(κ a.1)) ∂(Q.prod P₀)
  rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hR.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hm : Measurable fun ω => expNeg (∫⁻ x, u x ∂(N (z, ω))) :=
    measurable_expNeg.comp ((Measure.measurable_lintegral hu).comp
      (hN.measurable.comp measurable_prodMk_left))
  have hLz : ∫⁻ ω, expNeg (∫⁻ x, u x ∂(N (z, ω))) ∂P₀ =
      expNeg (∫⁻ x, (1 - expNeg (u x)) ∂(κ z)) := (h z).laplaceFunctional_eq hu
  change ∫⁻ ω, g (κ z) * expNeg (∫⁻ x, u x ∂(N (z, ω))) ∂P₀ =
    ∫⁻ _, g (κ z) * expNeg (∫⁻ x, (1 - expNeg (u x)) ∂(κ z)) ∂P₀
  rw [lintegral_const_mul _ hm, hLz, lintegral_const, measure_univ, mul_one]

/-- **Existence of Cox processes directed by a random density.** Let `μ` be a σ-finite measure
on `X`, `Q` a probability measure on a space `Z` and `F : Z × X → [0, ∞]` jointly measurable.
There is a probability space carrying a random element `ζ` of `Z` with law `Q` and a Cox
process directed by the random measure `F(ζ, x) μ(dx)` (Brémaud Definition 1.1.10: a doubly
stochastic Poisson process with conditional intensity function `F(ζ, ·)`). -/
theorem exists_isCoxProcess {X Z : Type u} [MeasurableSpace X] [MeasurableSpace Z]
    -- USER-INPUT: the reference measure is σ-finite (the book has Lebesgue measure); Br §1.1
    (μ : Measure X) [SigmaFinite μ]
    -- USER-INPUT: the law of the random parameter is a probability measure; Br §1.1
    (Q : Measure Z) [IsProbabilityMeasure Q] {F : Z × X → ℝ≥0∞}
    -- USER-INPUT: the random density is jointly measurable; Br §1.1
    (hF : Measurable F) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure X) (ζ : Ω → Z),
      IsProbabilityMeasure P ∧ Measurable ζ ∧ P.map ζ = Q ∧
        IsCoxProcess η (fun ω => μ.withDensity (fun x => F (ζ ω, x))) P := by
  obtain ⟨Ω₀, mΩ₀, P₀, Φ, hΦ⟩ :=
    exists_isPoissonProcess (μ.prod (volume.restrict (Ici (0 : ℝ))))
  have hP₀ : IsProbabilityMeasure P₀ := hΦ.isProbabilityMeasure
  have hD := measurableSet_spanningSets (μ.prod (volume.restrict (Ici (0 : ℝ))))
  have hcov := iUnion_spanningSets (μ.prod (volume.restrict (Ici (0 : ℝ))))
  have hΦ' := isPoissonProcess_cutoff hΦ hD
    fun n => (measure_spanningSets_lt_top (μ.prod (volume.restrict (Ici (0 : ℝ)))) n).ne
  have hFz : ∀ z : Z, Measurable fun x => F (z, x) := fun z => hF.comp measurable_prodMk_left
  refine ⟨Z × Ω₀, inferInstance, Q.prod P₀,
    fun a => embed (Measure.cutoff (spanningSets (μ.prod (volume.restrict (Ici (0 : ℝ)))))
      (Φ a.2)) fun x => F (a.1, x),
    Prod.fst, inferInstance, measurable_fst, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · refine isCoxProcess_prod (κ := fun z => μ.withDensity fun x => F (z, x))
      ⟨measurable_embed_cutoff hD hcov hΦ.measurable hF, fun a => ?_⟩
      (measurable_withDensity_prodMk μ hF) fun z => ?_
    · exact isCountingMeasure_embed (hΦ'.isPointProcess.isCountingMeasure a.2) _
    · change IsPoissonProcess
        (fun ω => embed (Measure.cutoff (spanningSets (μ.prod (volume.restrict (Ici (0 : ℝ)))))
          (Φ ω)) fun x => F (z, x)) (μ.withDensity fun x => F (z, x)) P₀
      exact isPoissonProcess_embed hΦ' (hFz z)

end StatLean.TimeSeries.PointProcess
