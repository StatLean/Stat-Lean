import Mathlib.Probability.Kernel.WithDensity
import StatLean.TimeSeries.PointProcess.Poisson.Existence

/-!
# The Mecke equation

**Last–Penrose Theorem 4.1 (Mecke equation).** A point process `η` on `X` is a Poisson process
with intensity measure `λ` if and only if
$$ \mathbf E\Bigl[\int f(x,\eta)\,\eta(dx)\Bigr]
   \;=\; \int \mathbf E\bigl[f(x,\eta+\delta_x)\bigr]\,\lambda(dx) $$
for all measurable `f : X × N(X) → [0, ∞]`.

This file proves the equation in three forms of increasing generality of the integrand:

* `IsPoissonProcess.lintegral_lintegral_mul_expNeg` — for `f(x, μ) = u(x) exp(-∫ v dμ)`, with
  no assumption on the intensity measure;
* `IsPoissonProcess.mecke_mul` — for product integrands `f(x, μ) = u(x) g(μ)` and s-finite
  intensity measure;
* `IsPoissonProcess.mecke` — for jointly measurable `f` and σ-finite intensity measure;

and the converse `isPoissonProcess_of_mecke_mul`: a point process satisfying the equation for
all product integrands is a Poisson process.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §4.1, Theorem 4.1 and equation
(4.2); the direct part is the case `m = 1` of Theorem 4.4. (`LP §4.1 Thm 4.1; §4.2 Thm 4.4`.)

**Proof formalization notes.**
* *Why two forms of the direct part.* For a product integrand the left-hand side is the
  expectation of the random variable `(∫ u dη) g(η)`, a measurable function of `η`. For a
  jointly measurable `f` the inner integral `μ ↦ ∫ f(x, μ) μ(dx)` is an integral against the
  identity map `μ ↦ μ` of the space of measures, which is not an s-finite kernel. On the
  measurable set of measures that are finite on each set of a fixed countable partition
  `(Dₖ)` of `X` it coincides with an s-finite kernel, so that Mathlib's measurability of
  integrals against s-finite kernels applies. When the intensity measure is σ-finite, with
  `Λ(Dₖ) < ∞`, the Poisson process lies in that set almost surely; this makes the left-hand
  side of (4.2) a well-defined expectation. The two sides of (4.2) are then the integrals of
  `f` against two measures on `X × N(X)` that agree on measurable rectangles by the product
  form, and that are finite on the sets `Dₖ × N(X)`; hence they are equal. For an s-finite
  intensity measure that is not σ-finite the product form is the statement that is
  available.
* *Exponential integrands.* For `B` measurable and `v ≥ 0`, Theorem 3.9 gives
  `E[e^{-∫ v dη} e^{-t η(B)}] = L_η(v) exp(-(1 - e^{-t}) ∫_B e^{-v} dλ)`, so under the measure
  with density `e^{-∫ v dη}` the count `η(B)` has the Laplace transform of a (scaled) Poisson
  law with parameter `∫_B e^{-v} dλ`; taking means gives the equation for
  `f(x, μ) = 1_B(x) e^{-∫ v dμ}`.
* *Product integrands.* For a Poisson process `η` with finite intensity measure and a random
  measure `ξ` independent of `η`, the two sides of
  `E[η(B) g(η + ξ)] = ∫_B E[g(η + δ_x + ξ)] λ(dx)` are finite measures in `g` with the same
  Laplace functional, hence equal (`Measure.ext_of_lintegral_expNeg_lintegral`). The s-finite
  case is reduced, as in the book, to a superposition `∑ⱼ ζⱼ` of independent Poisson processes
  with finite intensity measures: apply the previous step to `η = ζⱼ`, `ξ = ∑_{i ≠ j} ζᵢ` and
  sum over `j`; uniqueness in distribution (Proposition 3.2) transfers the result to every
  Poisson process with the same intensity measure.
* *Converse.* The integrands used in the book's proof of the converse are products, so the
  converse is stated for product integrands; it needs no assumption on the intensity measure.
  The Poisson law of `η(B)` follows from the converse part of Proposition 1.1 for parameters in
  `[0, ∞]` (`ProbabilityTheory.eq_ePoissonMeasure_of_lintegral_mul`).

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 4: "Theorem 4.1 was
proved by Mecke, who used a different (and very elegant) argument to prove that equation (4.2)
implies the properties of a Poisson process."
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}

/-- Adding a point is measurable: `(x, μ) ↦ μ + δ_x` (first step of the proof of Last–Penrose
Theorem 4.1). -/
lemma measurable_add_dirac :
    Measurable fun p : X × Measure X => p.2 + Measure.dirac p.1 :=
  measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)

/-! ### Exponential integrands -/

/-- `1 - ab = (1 - a) + a (1 - b)` for `a, b ≤ 1`. -/
private lemma one_sub_mul_eq_add {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - a * b = (1 - a) + a * (1 - b) := by
  rw [ENNReal.mul_sub fun _ _ => ne_top_of_le_ne_top one_ne_top ha, mul_one,
    tsub_add_tsub_cancel ha (mul_le_of_le_one_right' hb)]

/-- Pointwise identity `1 - e^{-(v + c 1_B)} = (1 - e^{-v}) + 1_B e^{-v} (1 - e^{-c})`. -/
private lemma one_sub_expNeg_add_indicator (v : X → ℝ≥0∞) (B : Set X) (c : ℝ≥0∞) (x : X) :
    1 - expNeg (v x + c * B.indicator 1 x) =
      (1 - expNeg (v x)) + B.indicator (fun x => expNeg (v x)) x * (1 - expNeg c) := by
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one, expNeg_add,
      one_sub_mul_eq_add (expNeg_le_one _) (expNeg_le_one _)]
  · simp [hx]

/-- The exponential Mecke equation for an indicator `u = 1_B`, by tilting: under the measure
with density `e^{-∫ v dη}` the count `η(B)` has a scaled Poisson law. -/
private lemma lintegral_apply_mul_expNeg (hη : IsPoissonProcess η Λ P) {v : X → ℝ≥0∞}
    (hv : Measurable v) {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ ω, η ω B * expNeg (∫⁻ x, v x ∂(η ω)) ∂P =
      (∫⁻ x in B, expNeg (v x) ∂Λ) * laplaceFunctional η P v := by
  have := hη.isProbabilityMeasure
  have hE : Measurable fun ω => expNeg (∫⁻ x, v x ∂(η ω)) :=
    measurable_expNeg.comp (hη.isPointProcess.measurable_lintegral hv)
  have hN : Measurable fun ω => η ω B := hη.isPointProcess.measurable_apply hB
  have hEv : Measurable fun x => expNeg (v x) := measurable_expNeg.comp hv
  have h1E : Measurable fun x => 1 - expNeg (v x) := measurable_const.sub hEv
  have hfin : IsFiniteMeasure (P.withDensity fun ω => expNeg (∫⁻ x, v x ∂(η ω))) :=
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top P Set.univ)
      ((lintegral_mono fun ω => expNeg_le_one _).trans_eq lintegral_one))
  set ν : Measure ℝ≥0∞ :=
    (P.withDensity fun ω => expNeg (∫⁻ x, v x ∂(η ω))).map fun ω => η ω B with hν
  have hνfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hLfin : IsFiniteMeasure
      (laplaceFunctional η P v • ePoissonMeasure (∫⁻ x in B, expNeg (v x) ∂Λ)) := by
    constructor
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact (laplaceFunctional_le_one η P v).trans_lt one_lt_top
  have hνeq : ν = laplaceFunctional η P v • ePoissonMeasure (∫⁻ x in B, expNeg (v x) ∂Λ) := by
    refine Measure.ext_of_lintegral_expNeg_mul fun c => ?_
    have hc : Measurable fun s : ℝ≥0∞ => expNeg ((c : ℝ≥0∞) * s) :=
      measurable_expNeg.comp (measurable_const.mul measurable_id)
    have hcN : Measurable fun ω => expNeg ((c : ℝ≥0∞) * η ω B) := hc.comp hN
    have hw : Measurable fun x => v x + (c : ℝ≥0∞) * B.indicator 1 x :=
      hv.add ((measurable_one.indicator hB).const_mul _)
    calc ∫⁻ s, expNeg ((c : ℝ≥0∞) * s) ∂ν
        = ∫⁻ ω, expNeg (∫⁻ x, v x ∂(η ω)) * expNeg ((c : ℝ≥0∞) * η ω B) ∂P := by
          rw [hν, lintegral_map hc hN, lintegral_withDensity_eq_lintegral_mul _ hE hcN]
          rfl
      _ = laplaceFunctional η P (fun x => v x + (c : ℝ≥0∞) * B.indicator 1 x) := by
          simp only [laplaceFunctional]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_add_left hv, lintegral_const_mul _ (measurable_one.indicator hB),
            lintegral_indicator_one hB, expNeg_add]
      _ = expNeg (∫⁻ x, (1 - expNeg (v x)) ∂Λ +
            (∫⁻ x in B, expNeg (v x) ∂Λ) * (1 - expNeg c)) := by
          rw [hη.laplaceFunctional_eq hw]
          simp_rw [one_sub_expNeg_add_indicator v B]
          rw [lintegral_add_left h1E, lintegral_mul_const _ (hEv.indicator hB),
            lintegral_indicator hB]
      _ = ∫⁻ s, expNeg ((c : ℝ≥0∞) * s)
            ∂(laplaceFunctional η P v • ePoissonMeasure (∫⁻ x in B, expNeg (v x) ∂Λ)) := by
          rw [lintegral_smul_measure, lintegral_expNeg_mul_ePoissonMeasure, smul_eq_mul,
            hη.laplaceFunctional_eq hv, expNeg_add]
  have h1 : ∫⁻ s, s ∂ν = ∫⁻ ω, expNeg (∫⁻ x, v x ∂(η ω)) * η ω B ∂P := by
    rw [hν, lintegral_map (f := fun s => s) measurable_id hN,
      lintegral_withDensity_eq_lintegral_mul _ hE hN]
    rfl
  rw [hνeq, lintegral_smul_measure, lintegral_id_ePoissonMeasure, smul_eq_mul] at h1
  exact (lintegral_congr fun ω => mul_comm _ _).trans (h1.symm.trans (mul_comm _ _))

/-- **Mecke equation for exponential integrands.** For a Poisson process `η` with intensity
measure `Λ` and measurable `u, v ≥ 0`:
`E[(∫ u dη) e^{-∫ v dη}] = (∫ u e^{-v} dΛ) · E[e^{-∫ v dη}]`. -/
theorem IsPoissonProcess.lintegral_lintegral_mul_expNeg
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 4.1
    (hη : IsPoissonProcess η Λ P) {u v : X → ℝ≥0∞}
    -- USER-INPUT: `u` and `v` are measurable; LP Thm 4.1
    (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * expNeg (∫⁻ x, v x ∂(η ω)) ∂P =
      (∫⁻ x, u x * expNeg (v x) ∂Λ) * laplaceFunctional η P v := by
  have hE : Measurable fun ω => expNeg (∫⁻ x, v x ∂(η ω)) :=
    measurable_expNeg.comp (hη.isPointProcess.measurable_lintegral hv)
  have hU : Measurable fun ω => ∫⁻ x, u x ∂(η ω) := hη.isPointProcess.measurable_lintegral hu
  have hEv : Measurable fun x => expNeg (v x) := measurable_expNeg.comp hv
  have hM : (P.withDensity fun ω => expNeg (∫⁻ x, v x ∂(η ω))).bind η =
      laplaceFunctional η P v • Λ.withDensity fun x => expNeg (v x) := by
    ext B hB
    rw [Measure.bind_apply hB hη.measurable.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hE (hη.isPointProcess.measurable_apply hB),
      Measure.smul_apply, withDensity_apply _ hB, smul_eq_mul,
      mul_comm (laplaceFunctional η P v), ← lintegral_apply_mul_expNeg hη hv hB]
    exact lintegral_congr fun ω => mul_comm _ _
  calc ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * expNeg (∫⁻ x, v x ∂(η ω)) ∂P
      = ∫⁻ ω, ∫⁻ x, u x ∂(η ω) ∂(P.withDensity fun ω => expNeg (∫⁻ x, v x ∂(η ω))) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hE hU]
        exact lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ x, u x ∂((P.withDensity fun ω => expNeg (∫⁻ x, v x ∂(η ω))).bind η) :=
        (Measure.lintegral_bind hη.measurable.aemeasurable hu.aemeasurable).symm
    _ = (∫⁻ x, u x * expNeg (v x) ∂Λ) * laplaceFunctional η P v := by
        rw [hM, lintegral_smul_measure, smul_eq_mul,
          lintegral_withDensity_eq_lintegral_mul _ hEv hu, mul_comm (laplaceFunctional η P v)]
        congr 1
        exact lintegral_congr fun x => mul_comm _ _

/-! ### Product integrands -/

/-- Step 1 of the product form, indicator case: a Poisson process `η` with finite intensity
measure and an independent random measure `ξ`. Both sides are finite measures in `g` with the
same Laplace functional. -/
private lemma lintegral_apply_mul_of_indepFun [IsFiniteMeasure Λ] (hη : IsPoissonProcess η Λ P)
    {ξ : Ω → Measure X} (hξ : Measurable ξ) (hind : IndepFun η ξ P) {B : Set X}
    (hB : MeasurableSet B) {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, η ω B * g (η ω + ξ ω) ∂P =
      ∫⁻ x in B, ∫⁻ ω, g (η ω + Measure.dirac x + ξ ω) ∂P ∂Λ := by
  have := hη.isProbabilityMeasure
  have hηm := hη.measurable
  have hN : Measurable fun ω => η ω B := hη.isPointProcess.measurable_apply hB
  have hS : Measurable fun ω => η ω + ξ ω := hηm.add hξ
  have hT : Measurable fun p : X × Ω => η p.2 + Measure.dirac p.1 + ξ p.2 :=
    (measurable_add_dirac.comp (measurable_fst.prodMk (hηm.comp measurable_snd))).add
      (hξ.comp measurable_snd)
  have hfin : IsFiniteMeasure (P.withDensity fun ω => η ω B) :=
    isFiniteMeasure_withDensity (by rw [hη.lintegral_apply hB]; exact measure_ne_top Λ B)
  set ρ₁ : Measure (Measure X) := (P.withDensity fun ω => η ω B).map fun ω => η ω + ξ ω
    with hρ₁
  set ρ₂ : Measure (Measure X) :=
    ((Λ.restrict B).prod P).map fun p => η p.2 + Measure.dirac p.1 + ξ p.2 with hρ₂
  have hρ₁fin : IsFiniteMeasure ρ₁ := by rw [hρ₁]; infer_instance
  have hρ₂fin : IsFiniteMeasure ρ₂ := by rw [hρ₂]; infer_instance
  have h₁ : ∀ G : Measure X → ℝ≥0∞, Measurable G →
      ∫⁻ μ, G μ ∂ρ₁ = ∫⁻ ω, η ω B * G (η ω + ξ ω) ∂P := by
    intro G hG
    have hGS : Measurable fun ω => G (η ω + ξ ω) := hG.comp hS
    rw [hρ₁, lintegral_map hG hS, lintegral_withDensity_eq_lintegral_mul _ hN hGS]
    rfl
  have h₂ : ∀ G : Measure X → ℝ≥0∞, Measurable G →
      ∫⁻ μ, G μ ∂ρ₂ = ∫⁻ x in B, ∫⁻ ω, G (η ω + Measure.dirac x + ξ ω) ∂P ∂Λ := by
    intro G hG
    have hGT : Measurable fun p : X × Ω => G (η p.2 + Measure.dirac p.1 + ξ p.2) := hG.comp hT
    rw [hρ₂, lintegral_map hG hT, lintegral_prod _ hGT.aemeasurable]
  have hprod : ∀ φ ψ : Measure X → ℝ≥0∞, Measurable φ → Measurable ψ →
      ∫⁻ ω, φ (η ω) * ψ (ξ ω) ∂P = (∫⁻ ω, φ (η ω) ∂P) * ∫⁻ ω, ψ (ξ ω) ∂P :=
    fun φ ψ hφ hψ => lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hφ.comp hηm).aemeasurable (hψ.comp hξ).aemeasurable (hind.comp hφ hψ)
  have hρ : ρ₁ = ρ₂ := by
    refine Measure.ext_of_lintegral_expNeg_lintegral fun w hw => ?_
    have hEW : Measurable fun μ : Measure X => expNeg (∫⁻ x, w x ∂μ) :=
      measurable_expNeg.comp (Measure.measurable_lintegral hw)
    have hEw : Measurable fun x => expNeg (w x) := measurable_expNeg.comp hw
    have hEE : Measurable fun ω => expNeg (∫⁻ x, w x ∂(η ω)) * expNeg (∫⁻ x, w x ∂(ξ ω)) :=
      (hEW.comp hηm).mul (hEW.comp hξ)
    rw [h₁ _ hEW, h₂ _ hEW]
    calc ∫⁻ ω, η ω B * expNeg (∫⁻ x, w x ∂(η ω + ξ ω)) ∂P
        = ∫⁻ ω, (η ω B * expNeg (∫⁻ x, w x ∂(η ω))) * expNeg (∫⁻ x, w x ∂(ξ ω)) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [lintegral_add_measure, expNeg_add, mul_assoc]
      _ = (∫⁻ ω, η ω B * expNeg (∫⁻ x, w x ∂(η ω)) ∂P) *
            ∫⁻ ω, expNeg (∫⁻ x, w x ∂(ξ ω)) ∂P :=
          hprod (fun μ => μ B * expNeg (∫⁻ x, w x ∂μ)) (fun μ => expNeg (∫⁻ x, w x ∂μ))
            ((Measure.measurable_coe hB).mul hEW) hEW
      _ = (∫⁻ x in B, expNeg (w x) ∂Λ) *
            (laplaceFunctional η P w * ∫⁻ ω, expNeg (∫⁻ x, w x ∂(ξ ω)) ∂P) := by
          rw [lintegral_apply_mul_expNeg hη hw hB, mul_assoc]
      _ = ∫⁻ x in B, expNeg (w x) *
            (∫⁻ ω, expNeg (∫⁻ x, w x ∂(η ω)) * expNeg (∫⁻ x, w x ∂(ξ ω)) ∂P) ∂Λ := by
          rw [lintegral_mul_const _ hEw]
          congr 1
          exact (hprod _ _ hEW hEW).symm
      _ = ∫⁻ x in B, ∫⁻ ω, expNeg (∫⁻ y, w y ∂(η ω + Measure.dirac x + ξ ω)) ∂P ∂Λ := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul _ hEE]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_add_measure, lintegral_add_measure, lintegral_dirac' x hw, expNeg_add,
            expNeg_add]
          ring
  rw [← h₁ g hg, hρ, h₂ g hg]

/-- Step 1 of the product form: a Poisson process `η` with finite intensity measure and an
independent random measure `ξ` satisfy
`E[(∫ u dη) g(η + ξ)] = ∫ u(x) E[g(η + δ_x + ξ)] Λ(dx)`. -/
private lemma mecke_mul_of_indepFun [IsFiniteMeasure Λ] (hη : IsPoissonProcess η Λ P)
    {ξ : Ω → Measure X} (hξ : Measurable ξ) (hind : IndepFun η ξ P) {u : X → ℝ≥0∞}
    (hu : Measurable u) {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω + ξ ω) ∂P =
      ∫⁻ x, u x * ∫⁻ ω, g (η ω + Measure.dirac x + ξ ω) ∂P ∂Λ := by
  have := hη.isProbabilityMeasure
  have hηm := hη.measurable
  have hG : Measurable fun ω => g (η ω + ξ ω) := hg.comp (hηm.add hξ)
  have hT : Measurable fun p : X × Ω => g (η p.2 + Measure.dirac p.1 + ξ p.2) :=
    hg.comp ((measurable_add_dirac.comp (measurable_fst.prodMk (hηm.comp measurable_snd))).add
      (hξ.comp measurable_snd))
  have hH : Measurable fun x => ∫⁻ ω, g (η ω + Measure.dirac x + ξ ω) ∂P :=
    hT.lintegral_prod_right'
  have hM : (P.withDensity fun ω => g (η ω + ξ ω)).bind η =
      Λ.withDensity fun x => ∫⁻ ω, g (η ω + Measure.dirac x + ξ ω) ∂P := by
    ext B hB
    rw [Measure.bind_apply hB hηm.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hG (hη.isPointProcess.measurable_apply hB),
      withDensity_apply _ hB, ← lintegral_apply_mul_of_indepFun hη hξ hind hB hg]
    exact lintegral_congr fun ω => mul_comm _ _
  calc ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω + ξ ω) ∂P
      = ∫⁻ ω, ∫⁻ x, u x ∂(η ω) ∂(P.withDensity fun ω => g (η ω + ξ ω)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hG
          (hη.isPointProcess.measurable_lintegral hu)]
        exact lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ x, u x ∂((P.withDensity fun ω => g (η ω + ξ ω)).bind η) :=
        (Measure.lintegral_bind hηm.aemeasurable hu.aemeasurable).symm
    _ = _ := by
        rw [hM, lintegral_withDensity_eq_lintegral_mul _ hH hu]
        exact lintegral_congr fun x => mul_comm _ _

/-- The sum of all members of a family of random measures except the `j`-th one. -/
private noncomputable def sumExcept (ζ : ℕ → Ω → Measure X) (j : ℕ) (ω : Ω) : Measure X :=
  Measure.sum fun i => if i = j then 0 else ζ i ω

private lemma sum_eq_add_sumExcept (ζ : ℕ → Ω → Measure X) (j : ℕ) (ω : Ω) :
    (Measure.sum fun i => ζ i ω) = ζ j ω + sumExcept ζ j ω := by
  ext s hs
  rw [Measure.add_apply, sumExcept, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    ENNReal.tsum_eq_add_tsum_ite j]
  congr 1
  refine tsum_congr fun i => ?_
  split_ifs <;> simp

private lemma measurable_sumExcept_of_le {ζ : ℕ → Ω → Measure X} (j : ℕ)
    {m : MeasurableSpace Ω} (hζ : ∀ i, i ≠ j → Measurable[m] (ζ i)) :
    Measurable[m] (sumExcept ζ j) := by
  refine Measure.measurable_of_measurable_coe (mβ := m) _ fun s hs => ?_
  simp only [sumExcept, Measure.sum_apply _ hs]
  refine Measurable.tsum fun i => ?_
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, Measure.coe_zero, Pi.zero_apply]
    exact measurable_const
  · simp only [hij, ↓reduceIte]
    exact (Measure.measurable_coe hs).comp (hζ i hij)

private lemma indepFun_sumExcept {ζ : ℕ → Ω → Measure X} (hζ : ∀ i, Measurable (ζ i))
    (hind : iIndepFun ζ P) (j : ℕ) : IndepFun (ζ j) (sumExcept ζ j) P := by
  rw [IndepFun_iff_Indep]
  have h := indep_iSup_of_disjoint (fun i => (hζ i).comap_le) hind.iIndep
    (S := {j}) (T := {j}ᶜ) disjoint_compl_right
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · refine Measurable.comap_le (measurable_sumExcept_of_le j fun i hij => ?_)
    exact Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ ({j}ᶜ : Set ℕ)) =>
      MeasurableSpace.comap (ζ i) Measure.instMeasurableSpace) i hij le_rfl)
  · exact le_iSup₂_of_le (f := fun i (_ : i ∈ ({j} : Set ℕ)) =>
      MeasurableSpace.comap (ζ i) Measure.instMeasurableSpace) j rfl le_rfl

/-- The product form of the Mecke equation for a superposition of independent Poisson processes
with finite intensity measures. -/
private lemma mecke_mul_superposition {ζ : ℕ → Ω → Measure X} {Λs : ℕ → Measure X}
    [∀ j, IsFiniteMeasure (Λs j)] (hζ : ∀ j, IsPoissonProcess (ζ j) (Λs j) P)
    (hind : iIndepFun ζ P) {u : X → ℝ≥0∞} (hu : Measurable u) {g : Measure X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ x, u x ∂(Measure.sum fun j => ζ j ω)) * g (Measure.sum fun j => ζ j ω) ∂P =
      ∫⁻ x, u x * ∫⁻ ω, g ((Measure.sum fun j => ζ j ω) + Measure.dirac x) ∂P
        ∂(Measure.sum Λs) := by
  have hζm : ∀ j, Measurable (ζ j) := fun j => (hζ j).measurable
  have hZm : Measurable fun ω => Measure.sum fun j => ζ j ω :=
    (IsPointProcess.sum fun j => (hζ j).isPointProcess).measurable
  have hj : ∀ j, ∫⁻ ω, (∫⁻ x, u x ∂(ζ j ω)) * g (Measure.sum fun i => ζ i ω) ∂P =
      ∫⁻ x, u x * ∫⁻ ω, g ((Measure.sum fun i => ζ i ω) + Measure.dirac x) ∂P ∂(Λs j) := by
    intro j
    have h := mecke_mul_of_indepFun (hζ j)
      (measurable_sumExcept_of_le j fun i _ => hζm i) (indepFun_sumExcept hζm hind j) hu hg
    simp_rw [sum_eq_add_sumExcept ζ j]
    refine h.trans (lintegral_congr fun x => ?_)
    congr 1
    exact lintegral_congr fun ω => by rw [add_right_comm]
  simp_rw [lintegral_sum_measure, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (f := fun j ω => (∫⁻ x, u x ∂(ζ j ω)) * g (Measure.sum fun i => ζ i ω))
    fun j => (((hζ j).isPointProcess.measurable_lintegral hu).mul (hg.comp hZm)).aemeasurable]
  exact tsum_congr hj

/-- The left side of the product Mecke equation depends only on the law of `η`. -/
private lemma lintegral_mul_eq_lintegral_map (hη : Measurable η) {u : X → ℝ≥0∞}
    (hu : Measurable u) {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P = ∫⁻ μ, (∫⁻ x, u x ∂μ) * g μ ∂(P.map η) := by
  have h : Measurable fun μ : Measure X => (∫⁻ x, u x ∂μ) * g μ :=
    (Measure.measurable_lintegral hu).mul hg
  rw [lintegral_map h hη]

/-- The inner integral of the right side of the Mecke equation depends only on the law of `η`. -/
private lemma lintegral_add_dirac_eq_lintegral_map (hη : Measurable η) {g : Measure X → ℝ≥0∞}
    (hg : Measurable g) (x : X) :
    ∫⁻ ω, g (η ω + Measure.dirac x) ∂P = ∫⁻ μ, g (μ + Measure.dirac x) ∂(P.map η) := by
  have h : Measurable fun μ : Measure X => g (μ + Measure.dirac x) :=
    hg.comp (measurable_id.add_const _)
  rw [lintegral_map h hη]

/-- **Mecke equation** (Last–Penrose Theorem 4.1, direct part) for product integrands
`f(x, μ) = u(x) g(μ)`: `E[(∫ u dη) g(η)] = ∫ u(x) E[g(η + δ_x)] Λ(dx)`. -/
theorem IsPoissonProcess.mecke_mul
    -- USER-INPUT: the intensity measure is s-finite; LP Thm 4.1
    [SFinite Λ]
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 4.1
    (hη : IsPoissonProcess η Λ P) {u : X → ℝ≥0∞} {g : Measure X → ℝ≥0∞}
    -- USER-INPUT: the integrand is measurable; LP Thm 4.1
    (hu : Measurable u) (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P =
      ∫⁻ x, u x * ∫⁻ ω, g (η ω + Measure.dirac x) ∂P ∂Λ := by
  obtain ⟨Ω', mΩ', P', ζ, hζ, hind⟩ := exists_iIndepFun_isPoissonProcess (sfiniteSeq Λ)
  have hZ : IsPoissonProcess (fun ω => Measure.sum fun j => ζ j ω) Λ P' := by
    have h := IsPoissonProcess.sum hζ hind
    rwa [sum_sfiniteSeq] at h
  have hlaw : P.map η = P'.map (fun ω => Measure.sum fun j => ζ j ω) := hη.map_eq_map hZ
  rw [lintegral_mul_eq_lintegral_map hη.measurable hu hg, hlaw,
    ← lintegral_mul_eq_lintegral_map hZ.measurable hu hg]
  simp_rw [lintegral_add_dirac_eq_lintegral_map (P := P) hη.measurable hg, hlaw,
    ← lintegral_add_dirac_eq_lintegral_map hZ.measurable hg]
  have h := mecke_mul_superposition hζ hind hu hg
  rwa [sum_sfiniteSeq] at h

/-! ### Jointly measurable integrands -/

/-- The finite kernel `μ ↦ (1 + μ(D))⁻¹ μ|_D` on the space of measures. -/
private noncomputable def normRestrictKernel {D : Set X} (hD : MeasurableSet D) :
    Kernel (Measure X) X where
  toFun μ := (1 + μ D)⁻¹ • μ.restrict D
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact (measurable_const.add (Measure.measurable_coe hD)).inv.mul
      (Measure.measurable_coe (hs.inter hD))

private instance isFiniteKernel_normRestrictKernel {D : Set X} (hD : MeasurableSet D) :
    IsFiniteKernel (normRestrictKernel hD) := by
  refine ⟨⟨1, one_lt_top, fun μ => ?_⟩⟩
  change ((1 + μ D)⁻¹ • μ.restrict D) Set.univ ≤ 1
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  exact (mul_le_mul_right le_add_self _).trans (ENNReal.inv_mul_le_one _)

/-- An s-finite kernel that restricts a measure to `D` whenever `μ(D) < ∞`. -/
private noncomputable def restrictKernel {D : Set X} (hD : MeasurableSet D) :
    Kernel (Measure X) X :=
  Kernel.withDensity (normRestrictKernel hD) fun μ _ => (((1 + μ D).toNNReal : ℝ≥0) : ℝ≥0∞)

private instance isSFiniteKernel_restrictKernel {D : Set X} (hD : MeasurableSet D) :
    IsSFiniteKernel (restrictKernel hD) := by
  unfold restrictKernel
  infer_instance

private lemma restrictKernel_apply {D : Set X} (hD : MeasurableSet D) {μ : Measure X}
    (hμ : μ D ≠ ∞) : restrictKernel hD μ = μ.restrict D := by
  have hf : Measurable fun p : Measure X × X => (((1 + p.1 D).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ((measurable_const.add ((Measure.measurable_coe hD).comp measurable_fst)).ennreal_toNNReal
      ).coe_nnreal_ennreal
  have h1 : 1 + μ D ≠ ∞ := ENNReal.add_ne_top.2 ⟨one_ne_top, hμ⟩
  have h0 : 1 + μ D ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)
  rw [restrictKernel, Kernel.withDensity_apply _ hf, withDensity_const, ENNReal.coe_toNNReal h1]
  change (1 + μ D) • ((1 + μ D)⁻¹ • μ.restrict D) = μ.restrict D
  rw [smul_smul, ENNReal.mul_inv_cancel h0 h1, one_smul]

/-- An s-finite kernel on the space of measures that is the identity on the measures that are
finite on each set of the disjointed spanning sequence of a σ-finite measure `Λ`. -/
private noncomputable def spanKernel (Λ : Measure X) [SigmaFinite Λ] : Kernel (Measure X) X :=
  Kernel.sum fun k => restrictKernel
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ) k)

private instance isSFiniteKernel_spanKernel (Λ : Measure X) [SigmaFinite Λ] :
    IsSFiniteKernel (spanKernel Λ) := by
  unfold spanKernel
  infer_instance

private lemma spanKernel_apply (Λ : Measure X) [SigmaFinite Λ] {μ : Measure X}
    (hμ : ∀ k, μ (disjointed (spanningSets Λ) k) ≠ ∞) : spanKernel Λ μ = μ := by
  rw [spanKernel, Kernel.sum_apply]
  simp_rw [restrictKernel_apply _ (hμ _)]
  exact sum_restrict_disjointed_spanningSets μ Λ

/-- A Poisson process with σ-finite intensity measure is almost surely a fixed point of
`spanKernel`. -/
private lemma IsPoissonProcess.ae_spanKernel_eq [SigmaFinite Λ] (hη : IsPoissonProcess η Λ P) :
    ∀ᵐ ω ∂P, spanKernel Λ (η ω) = η ω := by
  have hD : ∀ k, MeasurableSet (disjointed (spanningSets Λ) k) :=
    MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  have hΛD : ∀ k, Λ (disjointed (spanningSets Λ) k) ≠ ∞ := fun k =>
    ((measure_mono (disjointed_subset _ k)).trans_lt (measure_spanningSets_lt_top Λ k)).ne
  have h : ∀ᵐ ω ∂P, ∀ k, η ω (disjointed (spanningSets Λ) k) ≠ ∞ :=
    ae_all_iff.2 fun k => (hη.ae_apply_lt_top (hD k) (hΛD k)).mono fun ω hω => hω.ne
  exact h.mono fun ω hω => spanKernel_apply Λ hω

/-- For a Poisson process with σ-finite intensity measure and jointly measurable `f ≥ 0`, the
inner integral `∫ f(x, η) η(dx)` of the Mecke equation is a random variable (up to a null
set). -/
theorem IsPoissonProcess.aemeasurable_lintegral_prodMk
    -- USER-INPUT: the intensity measure is σ-finite (see the module docstring); LP Thm 4.1
    [SigmaFinite Λ]
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 4.1
    (hη : IsPoissonProcess η Λ P) {f : X × Measure X → ℝ≥0∞}
    -- USER-INPUT: `f` is measurable; LP Thm 4.1
    (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x, f (x, η ω) ∂(η ω)) P := by
  have hfs : Measurable fun q : Measure X × X => f q.swap := hf.comp measurable_swap
  have hI : Measurable fun μ : Measure X => ∫⁻ x, f (x, μ) ∂(spanKernel Λ μ) :=
    hfs.lintegral_kernel_prod_right'
  refine (hI.comp hη.measurable).aemeasurable.congr ?_
  filter_upwards [hη.ae_spanKernel_eq] with ω hω
  simp only [Function.comp_apply, hω]

/-- **Mecke equation** (Last–Penrose Theorem 4.1, direct part, equation (4.2)): for a Poisson
process `η` with σ-finite intensity measure `Λ` and every measurable
`f : X × N(X) → [0, ∞]`, `E[∫ f(x, η) η(dx)] = ∫ E[f(x, η + δ_x)] Λ(dx)`. -/
theorem IsPoissonProcess.mecke
    -- USER-INPUT: the intensity measure is σ-finite (see the module docstring); LP Thm 4.1
    [SigmaFinite Λ]
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 4.1
    (hη : IsPoissonProcess η Λ P) {f : X × Measure X → ℝ≥0∞}
    -- USER-INPUT: `f` is measurable; LP Thm 4.1
    (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f (x, η ω) ∂(η ω) ∂P =
      ∫⁻ x, ∫⁻ ω, f (x, η ω + Measure.dirac x) ∂P ∂Λ := by
  have := hη.isProbabilityMeasure
  have hηm := hη.measurable
  have hae := hη.ae_spanKernel_eq
  have hT : Measurable fun p : X × Ω => (p.1, η p.2 + Measure.dirac p.1) :=
    measurable_fst.prodMk
      (measurable_add_dirac.comp (measurable_fst.prodMk (hηm.comp measurable_snd)))
  set ν₁ : Measure (X × Measure X) := ((P.map η) ⊗ₘ spanKernel Λ).map Prod.swap with hν₁
  set ν₂ : Measure (X × Measure X) := (Λ.prod P).map fun p => (p.1, η p.2 + Measure.dirac p.1)
    with hν₂
  have h₁ : ∀ F : X × Measure X → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂ν₁ = ∫⁻ ω, ∫⁻ x, F (x, η ω) ∂(η ω) ∂P := by
    intro F hF
    have hFs : Measurable fun q : Measure X × X => F q.swap := hF.comp measurable_swap
    have hI : Measurable fun μ : Measure X => ∫⁻ x, F (x, μ) ∂(spanKernel Λ μ) :=
      hFs.lintegral_kernel_prod_right'
    rw [hν₁, lintegral_map hF measurable_swap, Measure.lintegral_compProd hFs]
    simp only [Prod.swap_prod_mk]
    rw [lintegral_map hI hηm]
    exact lintegral_congr_ae (hae.mono fun ω hω => by simp only [hω])
  have h₂ : ∀ F : X × Measure X → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂ν₂ = ∫⁻ x, ∫⁻ ω, F (x, η ω + Measure.dirac x) ∂P ∂Λ := by
    intro F hF
    have hFT : Measurable fun p : X × Ω => F (p.1, η p.2 + Measure.dirac p.1) := hF.comp hT
    rw [hν₂, lintegral_map hF hT, lintegral_prod _ hFT.aemeasurable]
  have hrect : ∀ A : Set X, MeasurableSet A → ∀ C : Set (Measure X), MeasurableSet C →
      ν₁ (A ×ˢ C) = ν₂ (A ×ˢ C) := by
    intro A hA C hC
    have hAC : MeasurableSet (A ×ˢ C) := hA.prod hC
    have hI : Measurable ((A ×ˢ C).indicator (1 : X × Measure X → ℝ≥0∞)) :=
      measurable_one.indicator hAC
    have hA1 : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hA
    have hC1 : Measurable (C.indicator (1 : Measure X → ℝ≥0∞)) := measurable_one.indicator hC
    rw [← lintegral_indicator_one hAC, h₁ _ hI, ← lintegral_indicator_one hAC, h₂ _ hI]
    simp_rw [Set.indicator_prod_one]
    calc ∫⁻ ω, ∫⁻ x, A.indicator 1 x * C.indicator 1 (η ω) ∂(η ω) ∂P
        = ∫⁻ ω, (∫⁻ x, A.indicator 1 x ∂(η ω)) * C.indicator 1 (η ω) ∂P :=
          lintegral_congr fun ω => lintegral_mul_const _ hA1
      _ = ∫⁻ x, A.indicator 1 x * ∫⁻ ω, C.indicator 1 (η ω + Measure.dirac x) ∂P ∂Λ :=
          hη.mecke_mul hA1 hC1
      _ = ∫⁻ x, ∫⁻ ω, A.indicator 1 x * C.indicator 1 (η ω + Measure.dirac x) ∂P ∂Λ :=
          lintegral_congr fun x => (lintegral_const_mul _ (hC1.comp (hηm.add_const _))).symm
  have hν : ν₁ = ν₂ := by
    refine Measure.ext_of_generateFrom_of_iUnion
      (Set.image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set (Measure X) | MeasurableSet t})
      (fun k => spanningSets Λ k ×ˢ Set.univ) generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · rw [← Set.iUnion_prod_const, iUnion_spanningSets, Set.univ_prod_univ]
    · exact fun k => Set.mem_image2_of_mem (measurableSet_spanningSets Λ k)
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Measure X)))
    · intro k
      have hS : MeasurableSet (spanningSets Λ k ×ˢ (Set.univ : Set (Measure X))) :=
        (measurableSet_spanningSets Λ k).prod MeasurableSet.univ
      have hpre : (fun p : X × Ω => (p.1, η p.2 + Measure.dirac p.1)) ⁻¹'
          (spanningSets Λ k ×ˢ Set.univ) = spanningSets Λ k ×ˢ Set.univ := by
        ext p
        simp
      rw [hrect _ (measurableSet_spanningSets Λ k) _ MeasurableSet.univ, hν₂,
        Measure.map_apply hT hS, hpre, Measure.prod_prod, measure_univ, mul_one]
      exact (measure_spanningSets_lt_top Λ k).ne
    · rintro _ ⟨A, hA, C, hC, rfl⟩
      exact hrect A hA C hC
  rw [← h₁ f hf, hν, h₂ f hf]

/-! ### The converse -/

/-- The set `ℕ ∪ {∞} ⊆ [0, ∞]` is measurable. -/
private lemma measurableSet_top_or_natCast :
    MeasurableSet {t : ℝ≥0∞ | t = ∞ ∨ ∃ n : ℕ, t = n} := by
  refine Set.Countable.measurableSet ?_
  refine ((Set.countable_singleton (∞ : ℝ≥0∞)).union
    (Set.countable_range fun n : ℕ => (n : ℝ≥0∞))).mono ?_
  rintro t (rfl | ⟨n, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨n, rfl⟩

/-- Converse, one step: if the Mecke equation holds for product integrands, then for every
measurable set `A` of counting measures that is invariant under adding a point of `B`, the
count `η(B)` restricted to `{η ∈ A}` has the (scaled) Poisson law with parameter `Λ(B)`. -/
private lemma measure_inter_eq_mul_of_mecke [IsProbabilityMeasure P] (hη : IsPointProcess η)
    (h : ∀ (u : X → ℝ≥0∞) (g : Measure X → ℝ≥0∞), Measurable u → Measurable g →
      ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P =
        ∫⁻ x, u x * ∫⁻ ω, g (η ω + Measure.dirac x) ∂P ∂Λ)
    {B : Set X} (hB : MeasurableSet B) {A : Set (Measure X)} (hA : MeasurableSet A)
    (hAinv : ∀ μ : Measure X, ∀ x ∈ B, (μ + Measure.dirac x ∈ A ↔ μ ∈ A))
    {D : Set ℝ≥0∞} (hD : MeasurableSet D) :
    P (η ⁻¹' A ∩ {ω | η ω B ∈ D}) = P (η ⁻¹' A) * ePoissonMeasure (Λ B) D := by
  have hηA : MeasurableSet (η ⁻¹' A) := hη.measurable hA
  have hN : Measurable fun ω => η ω B := hη.measurable_apply hB
  set ν : Measure ℝ≥0∞ := (P.restrict (η ⁻¹' A)).map fun ω => η ω B with hν
  have hint : ∀ F : ℝ≥0∞ → ℝ≥0∞, Measurable F →
      ∫⁻ t, F t ∂ν = ∫⁻ ω, F (η ω B) * A.indicator 1 (η ω) ∂P := by
    intro F hF
    rw [hν, lintegral_map hF hN, ← lintegral_indicator hηA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : η ω ∈ A
    · simp [hω]
    · simp [hω]
  have hkey : ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
      ∫⁻ t, t * f t ∂ν = Λ B * ∫⁻ t, f (t + 1) ∂ν := by
    intro f hf
    have hg : Measurable fun μ : Measure X => f (μ B) * A.indicator 1 μ :=
      (hf.comp (Measure.measurable_coe hB)).mul (measurable_one.indicator hA)
    calc ∫⁻ t, t * f t ∂ν
        = ∫⁻ ω, (∫⁻ x, B.indicator 1 x ∂(η ω)) * (f (η ω B) * A.indicator 1 (η ω)) ∂P := by
          rw [hint (fun t => t * f t) (measurable_id'.mul hf)]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_indicator_one hB, mul_assoc]
      _ = ∫⁻ x, B.indicator 1 x * ∫⁻ ω, f ((η ω + Measure.dirac x) B) *
            A.indicator 1 (η ω + Measure.dirac x) ∂P ∂Λ :=
          h _ _ (measurable_one.indicator hB) hg
      _ = ∫⁻ x, B.indicator (fun _ => ∫⁻ t, f (t + 1) ∂ν) x ∂Λ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul,
              hint (fun t => f (t + 1)) (hf.comp (measurable_id'.add_const 1))]
            refine lintegral_congr fun ω => ?_
            have hAx : A.indicator (1 : Measure X → ℝ≥0∞) (η ω + Measure.dirac x) =
                A.indicator 1 (η ω) := by
              by_cases hm : η ω ∈ A
              · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hAinv _ x hx).2 hm)]
                rfl
              · rw [Set.indicator_of_notMem hm,
                  Set.indicator_of_notMem (mt (hAinv _ x hx).1 hm)]
            rw [Measure.add_apply, Measure.dirac_apply_of_mem hx, hAx]
          · simp [hx]
      _ = Λ B * ∫⁻ t, f (t + 1) ∂ν :=
          (lintegral_indicator_const hB _).trans (mul_comm _ _)
  by_cases hA0 : P (η ⁻¹' A) = 0
  · rw [hA0, zero_mul]
    exact measure_mono_null Set.inter_subset_left hA0
  have hAtop : P (η ⁻¹' A) ≠ ∞ := measure_ne_top P _
  have hνuniv : ν Set.univ = P (η ⁻¹' A) := by
    rw [hν, Measure.map_apply hN MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hprob : IsProbabilityMeasure ((P (η ⁻¹' A))⁻¹ • ν) := by
    constructor
    rw [Measure.smul_apply, hνuniv, smul_eq_mul, ENNReal.inv_mul_cancel hA0 hAtop]
  have hcarrier : ∀ᵐ t ∂((P (η ⁻¹' A))⁻¹ • ν), t = ∞ ∨ ∃ n : ℕ, t = n := by
    refine Measure.ae_smul_measure ?_ _
    rw [hν, ae_map_iff hN.aemeasurable measurableSet_top_or_natCast]
    exact ae_of_all _ fun ω => hη.apply_eq_top_or_natCast hB ω
  have hPo : (P (η ⁻¹' A))⁻¹ • ν = ePoissonMeasure (Λ B) := by
    refine eq_ePoissonMeasure_of_lintegral_mul (γ := Λ B) hcarrier fun f hf => ?_
    rw [lintegral_smul_measure, lintegral_smul_measure, hkey f hf, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  have hνeq : ν = P (η ⁻¹' A) • ePoissonMeasure (Λ B) := by
    rw [← hPo, smul_smul, ENNReal.mul_inv_cancel hA0 hAtop, one_smul]
  have hD' := congrArg (fun m : Measure ℝ≥0∞ => m D) hνeq
  rw [hν, Measure.map_apply hN hD, Measure.restrict_apply (hN hD), Measure.smul_apply,
    smul_eq_mul] at hD'
  rw [Set.inter_comm]
  exact hD'

/-- Converse, induction: the counts of pairwise disjoint sets have the product of the Poisson
laws on measurable rectangles. -/
private lemma measure_forall_mem_eq_prod [IsProbabilityMeasure P] (hη : IsPointProcess η)
    (h : ∀ (u : X → ℝ≥0∞) (g : Measure X → ℝ≥0∞), Measurable u → Measurable g →
      ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P =
        ∫⁻ x, u x * ∫⁻ ω, g (η ω + Measure.dirac x) ∂P ∂Λ) (m : ℕ) :
    ∀ B : Fin m → Set X, (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
      ∀ D : Fin m → Set ℝ≥0∞, (∀ i, MeasurableSet (D i)) →
        P {ω | ∀ i, η ω (B i) ∈ D i} = ∏ i, ePoissonMeasure (Λ (B i)) (D i) := by
  induction m with
  | zero =>
    intro B hB hdisj D hD
    simp
  | succ m ih =>
    intro B hB hdisj D hD
    have hdisj' : Pairwise (Function.onFun Disjoint fun i : Fin m => B i.succ) :=
      fun i j hij => hdisj ((Fin.succ_injective m).ne hij)
    let A : Set (Measure X) :=
      (fun (μ : Measure X) (i : Fin m) => μ (B i.succ)) ⁻¹' Set.univ.pi fun i => D i.succ
    have hA : MeasurableSet A :=
      (measurable_pi_iff.mpr fun i : Fin m => Measure.measurable_coe (hB i.succ))
        (MeasurableSet.univ_pi fun i : Fin m => hD i.succ)
    have hAinv : ∀ μ : Measure X, ∀ x ∈ B 0, (μ + Measure.dirac x ∈ A ↔ μ ∈ A) := by
      intro μ x hx
      have hx' : ∀ i : Fin m, x ∉ B i.succ := fun i hxi =>
        Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero i).symm) hx hxi
      simp only [A, Set.mem_preimage, Set.mem_univ_pi]
      refine forall_congr' fun i => ?_
      rw [Measure.add_apply, Measure.dirac_apply' x (hB i.succ),
        Set.indicator_of_notMem (hx' i), add_zero]
    have hset : {ω | ∀ i, η ω (B i) ∈ D i} = η ⁻¹' A ∩ {ω | η ω (B 0) ∈ D 0} := by
      ext ω
      change (∀ i, η ω (B i) ∈ D i) ↔
        (∀ i ∈ Set.univ, η ω (B (Fin.succ i)) ∈ D (Fin.succ i)) ∧ η ω (B 0) ∈ D 0
      rw [Fin.forall_fin_succ]
      simp only [Set.mem_univ, true_implies]
      exact and_comm
    have hPA : P (η ⁻¹' A) = ∏ i : Fin m, ePoissonMeasure (Λ (B i.succ)) (D i.succ) := by
      refine Eq.trans (congrArg P (Set.ext fun ω => ?_))
        (ih (fun i => B i.succ) (fun i => hB _) hdisj' (fun i => D i.succ) fun i => hD _)
      change (∀ i ∈ Set.univ, η ω (B (Fin.succ i)) ∈ D (Fin.succ i)) ↔
        ∀ i, η ω (B (Fin.succ i)) ∈ D (Fin.succ i)
      simp only [Set.mem_univ, true_implies]
    rw [hset, measure_inter_eq_mul_of_mecke hη h (hB 0) hA hAinv (hD 0), Fin.prod_univ_succ, hPA]
    exact mul_comm _ _

/-- **Mecke characterisation** (Last–Penrose Theorem 4.1, converse part): a point process on a
probability space that satisfies the Mecke equation for all product integrands
`f(x, μ) = u(x) g(μ)` is a Poisson process with intensity measure `Λ`. -/
theorem isPoissonProcess_of_mecke_mul
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P]
    -- USER-INPUT: `η` is a point process; LP Thm 4.1
    (hη : IsPointProcess η)
    -- USER-INPUT: the Mecke equation (4.2) for product integrands; LP Thm 4.1
    (h : ∀ (u : X → ℝ≥0∞) (g : Measure X → ℝ≥0∞), Measurable u → Measurable g →
      ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P =
        ∫⁻ x, u x * ∫⁻ ω, g (η ω + Measure.dirac x) ∂P ∂Λ) :
    IsPoissonProcess η Λ P := by
  refine isPoissonProcess_of_map_apply_eq_pi hη fun m B hB hdisj => ?_
  have hF : Measurable fun ω (i : Fin m) => η ω (B i) :=
    measurable_pi_iff.mpr fun i => hη.measurable_apply (hB i)
  refine (Measure.pi_eq fun D hD => ?_).symm
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hD)]
  refine Eq.trans (congrArg P (Set.ext fun ω => ?_))
    (measure_forall_mem_eq_prod hη h m B hB hdisj D hD)
  change (∀ i ∈ Set.univ, η ω (B i) ∈ D i) ↔ ∀ i, η ω (B i) ∈ D i
  simp only [Set.mem_univ, true_implies]

/-- **Mecke characterisation** (Last–Penrose Theorem 4.1, converse part) for jointly
measurable integrands. -/
theorem isPoissonProcess_of_mecke
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P]
    -- USER-INPUT: `η` is a point process; LP Thm 4.1
    (hη : IsPointProcess η)
    -- USER-INPUT: the Mecke equation (4.2) for all measurable `f ≥ 0`; LP Thm 4.1
    (h : ∀ f : X × Measure X → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f (x, η ω) ∂(η ω) ∂P =
        ∫⁻ x, ∫⁻ ω, f (x, η ω + Measure.dirac x) ∂P ∂Λ) :
    IsPoissonProcess η Λ P := by
  refine isPoissonProcess_of_mecke_mul hη fun u g hu hg => ?_
  have hf := h (fun p => u p.1 * g p.2) ((hu.comp measurable_fst).mul (hg.comp measurable_snd))
  calc ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P
      = ∫⁻ ω, ∫⁻ x, u x * g (η ω) ∂(η ω) ∂P :=
        lintegral_congr fun ω => (lintegral_mul_const _ hu).symm
    _ = ∫⁻ x, ∫⁻ ω, u x * g (η ω + Measure.dirac x) ∂P ∂Λ := hf
    _ = _ := lintegral_congr fun x =>
        lintegral_const_mul _ (hg.comp (hη.measurable.add_const _))

/-- **Last–Penrose Theorem 4.1 (Mecke equation)**, product form: for an s-finite measure `Λ`,
a point process `η` is a Poisson process with intensity measure `Λ` if and only if
`E[(∫ u dη) g(η)] = ∫ u(x) E[g(η + δ_x)] Λ(dx)` for all measurable `u, g ≥ 0`. -/
theorem isPoissonProcess_iff_mecke_mul
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P]
    -- USER-INPUT: the intensity measure is s-finite; LP Thm 4.1
    [SFinite Λ]
    -- USER-INPUT: `η` is a point process; LP Thm 4.1
    (hη : IsPointProcess η) :
    IsPoissonProcess η Λ P ↔
      ∀ (u : X → ℝ≥0∞) (g : Measure X → ℝ≥0∞), Measurable u → Measurable g →
        ∫⁻ ω, (∫⁻ x, u x ∂(η ω)) * g (η ω) ∂P =
          ∫⁻ x, u x * ∫⁻ ω, g (η ω + Measure.dirac x) ∂P ∂Λ := by
  exact ⟨fun h' _ _ hu hg => h'.mecke_mul hu hg, isPoissonProcess_of_mecke_mul hη⟩

/-- **Last–Penrose Theorem 4.1 (Mecke equation).** For a σ-finite measure `Λ`, a point process
`η` is a Poisson process with intensity measure `Λ` if and only if
`E[∫ f(x, η) η(dx)] = ∫ E[f(x, η + δ_x)] Λ(dx)` for all measurable `f ≥ 0`. -/
theorem isPoissonProcess_iff_mecke
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P]
    -- USER-INPUT: the intensity measure is σ-finite (see the module docstring); LP Thm 4.1
    [SigmaFinite Λ]
    -- USER-INPUT: `η` is a point process; LP Thm 4.1
    (hη : IsPointProcess η) :
    IsPoissonProcess η Λ P ↔
      ∀ f : X × Measure X → ℝ≥0∞, Measurable f →
        ∫⁻ ω, ∫⁻ x, f (x, η ω) ∂(η ω) ∂P =
          ∫⁻ x, ∫⁻ ω, f (x, η ω + Measure.dirac x) ∂P ∂Λ := by
  exact ⟨fun h' _ hf => h'.mecke hf, isPoissonProcess_of_mecke hη⟩

end StatLean.TimeSeries.PointProcess
