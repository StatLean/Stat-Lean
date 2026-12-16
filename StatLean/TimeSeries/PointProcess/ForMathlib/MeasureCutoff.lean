import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Cutting off the measures that are infinite on a set of a given sequence

Let `D 0, D 1, …` be a sequence of subsets of a measurable space `X`. On the space of all
measures on `X` (with the Giry σ-algebra) the identity map `μ ↦ μ` is a kernel, but in general
not an s-finite one, so integrals `∫ f(a, x) μ(dx)` need not depend measurably on the pair
`(a, μ)`. This file provides the standard remedy. The map

`Measure.cutoff D μ = μ` if `μ(D n) < ∞` for all `n`, and `= 0` otherwise,

is measurable, and every `Measure.cutoff D μ` is σ-finite when the sets `D n` cover `X`. When
moreover the sets `D n` are measurable, `a ↦ ∫ f(a, x) (cutoff D (κ a))(dx)` is measurable for
every measurable family of measures `κ` and every jointly measurable `f`
(`Measure.measurable_lintegral_cutoff`).

In the applications `X` is a metric space, `D n` is the closed ball of radius `n` about a fixed
point, and the measures left unchanged by the cutoff are the measures that are finite on bounded
sets; a Poisson process with a locally finite intensity measure takes its values in this set
almost surely.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §1.1, the canonical space
`(M(E), 𝓜(E))` of locally finite measures. (`Br §1.1`.) The book works on the space of locally
finite measures from the start; here a measure that is not locally finite is replaced by zero.

**Proof formalization notes.**
* The integral against `cutoff D (κ a)` is the sum over `n` of the integrals against its
  restrictions to the disjointed sets `D'ₙ`, each of which is a finite measure `ηₙ(a)` depending
  measurably on `a`, but with no bound uniform in `a`. Dividing by the total mass plus one gives
  a kernel `νₙ(a) = (ηₙ(a)(X) + 1)⁻¹ ηₙ(a)` of mass at most one, to which
  `Measurable.lintegral_kernel_prod_right'` applies, and
  `∫ f dηₙ(a) = (ηₙ(a)(X) + 1) ∫ f dνₙ(a)`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory.Measure

variable {X A : Type*} {mX : MeasurableSpace X} {mA : MeasurableSpace A}

open Classical in
/-- The **cutoff** of a measure `μ` along a sequence of sets `D`: the measure `μ` itself if
`μ (D n) < ∞` for every `n`, and the zero measure otherwise. When `D n` is the closed ball of
radius `n` this keeps the measures that are finite on bounded sets — the elements of the
canonical space `M(E)` of Brémaud §1.1 — and replaces every other measure by zero. -/
noncomputable def cutoff (D : ℕ → Set X) (μ : Measure X) : Measure X :=
  if ∀ n, μ (D n) < ∞ then μ else 0

variable {D : ℕ → Set X} {μ : Measure X}

lemma cutoff_of_forall_lt_top (h : ∀ n, μ (D n) < ∞) : cutoff D μ = μ :=
  ite_eq_left h

lemma cutoff_of_not_forall_lt_top (h : ¬ ∀ n, μ (D n) < ∞) : cutoff D μ = 0 :=
  ite_eq_right h

lemma cutoff_le (D : ℕ → Set X) (μ : Measure X) : cutoff D μ ≤ μ := by
  by_cases h : ∀ n, μ (D n) < ∞
  · rw [cutoff_of_forall_lt_top h]
  · rw [cutoff_of_not_forall_lt_top h]
    exact Measure.zero_le μ

lemma cutoff_apply_lt_top (D : ℕ → Set X) (μ : Measure X) (n : ℕ) : cutoff D μ (D n) < ∞ := by
  by_cases h : ∀ n, μ (D n) < ∞
  · rw [cutoff_of_forall_lt_top h]
    exact h n
  · rw [cutoff_of_not_forall_lt_top h]
    simp

lemma cutoff_cutoff (D : ℕ → Set X) (μ : Measure X) : cutoff D (cutoff D μ) = cutoff D μ :=
  cutoff_of_forall_lt_top (cutoff_apply_lt_top D μ)

lemma cutoff_zero (D : ℕ → Set X) : cutoff D (0 : Measure X) = 0 :=
  cutoff_of_forall_lt_top fun n => by simp

/-- Adding a point mass does not change whether a measure is finite on every `D n`. -/
lemma forall_add_dirac_apply_lt_top_iff (D : ℕ → Set X) (μ : Measure X) (x : X) :
    (∀ n, (μ + dirac x) (D n) < ∞) ↔ ∀ n, μ (D n) < ∞ := by
  refine forall_congr' fun n => ?_
  rw [Measure.add_apply, ENNReal.add_lt_top]
  exact and_iff_left (measure_lt_top (dirac x) (D n))

/-- The cutoff commutes with adding a point mass, on the measures it leaves unchanged. -/
lemma cutoff_add_dirac_of_forall_lt_top (h : ∀ n, μ (D n) < ∞) (x : X) :
    cutoff D (μ + dirac x) = cutoff D μ + dirac x := by
  rw [cutoff_of_forall_lt_top h,
    cutoff_of_forall_lt_top ((forall_add_dirac_apply_lt_top_iff D μ x).2 h)]

lemma cutoff_add_dirac_of_not_forall_lt_top (h : ¬ ∀ n, μ (D n) < ∞) (x : X) :
    cutoff D (μ + dirac x) = 0 :=
  cutoff_of_not_forall_lt_top fun h' => h ((forall_add_dirac_apply_lt_top_iff D μ x).1 h')

/-- The measures that are finite on every set of a sequence of measurable sets form a
measurable set of measures. -/
private lemma measurableSet_setOf_forall_lt_top (hD : ∀ n, MeasurableSet (D n)) :
    MeasurableSet {μ : Measure X | ∀ n, μ (D n) < ∞} := by
  have h : {μ : Measure X | ∀ n, μ (D n) < ∞} = ⋂ n, {μ : Measure X | μ (D n) < ∞} := by
    ext μ
    simp
  rw [h]
  exact MeasurableSet.iInter fun n => measurableSet_lt (measurable_coe (hD n)) measurable_const

/-- The cutoff is a measurable map on the space of measures. -/
lemma measurable_cutoff (hD : ∀ n, MeasurableSet (D n)) :
    Measurable (cutoff D : Measure X → Measure X) := by
  classical
  refine measurable_of_measurable_coe _ fun s hs => ?_
  have h : (fun μ : Measure X => cutoff D μ s) =
      fun μ : Measure X => if ∀ n, μ (D n) < ∞ then μ s else 0 := by
    funext μ
    by_cases hμ : ∀ n, μ (D n) < ∞
    · rw [cutoff_of_forall_lt_top hμ, ite_eq_left hμ]
    · rw [cutoff_of_not_forall_lt_top hμ, ite_eq_right hμ]
      rfl
  rw [h]
  exact Measurable.ite (measurableSet_setOf_forall_lt_top hD) (measurable_coe hs) measurable_const

/-- If the sets `D n` cover the space, every cutoff measure is σ-finite. -/
lemma sigmaFinite_cutoff (hcov : ⋃ n, D n = Set.univ) (μ : Measure X) :
    SigmaFinite (cutoff D μ) :=
  ⟨⟨⟨D, fun _ => Set.mem_univ _, cutoff_apply_lt_top D μ, hcov⟩⟩⟩

/-- Joint measurability of integrals against a measurable family of finite measures. The
family need not be uniformly bounded: `a ↦ (η a univ + 1)⁻¹ • η a` is a finite kernel, and the
integral against `η a` is `η a univ + 1` times the integral against this kernel. -/
private lemma measurable_lintegral_of_forall_lt_top {η : A → Measure X} (hη : Measurable η)
    (hfin : ∀ a, η a Set.univ < ∞) {f : A × X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a => ∫⁻ x, f (a, x) ∂(η a) := by
  have hm : Measurable fun a => η a Set.univ + 1 :=
    ((measurable_coe MeasurableSet.univ).comp hη).add measurable_const
  have hν : Measurable fun a => (η a Set.univ + 1)⁻¹ • η a := by
    refine measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hm.inv.mul ((measurable_coe hs).comp hη)
  let ν : Kernel A X := ⟨fun a => (η a Set.univ + 1)⁻¹ • η a, hν⟩
  have hν_apply : ∀ a, ν a = (η a Set.univ + 1)⁻¹ • η a := fun a => rfl
  have hne0 : ∀ a, η a Set.univ + 1 ≠ 0 := fun a => by simp
  have hnetop : ∀ a, η a Set.univ + 1 ≠ ∞ := fun a =>
    (ENNReal.add_lt_top.2 ⟨hfin a, ENNReal.one_lt_top⟩).ne
  have : IsFiniteKernel ν := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩
    rw [hν_apply, Measure.smul_apply, smul_eq_mul]
    calc (η a Set.univ + 1)⁻¹ * η a Set.univ
        ≤ (η a Set.univ + 1)⁻¹ * (η a Set.univ + 1) := by
          gcongr
          exact le_self_add
      _ = 1 := ENNReal.inv_mul_cancel (hne0 a) (hnetop a)
  have key : ∀ a, ∫⁻ x, f (a, x) ∂(η a) = (η a Set.univ + 1) * ∫⁻ x, f (a, x) ∂(ν a) := by
    intro a
    rw [hν_apply, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hne0 a) (hnetop a), one_mul]
  simp_rw [key]
  exact hm.mul (hf.lintegral_kernel_prod_right' (κ := ν))

/-- **Joint measurability of integrals against cutoff measures.** If the sets `D n` are
measurable and cover `X`, `κ` is a measurable family of measures on `X` and `f` is jointly
measurable, then `a ↦ ∫ f(a, x) (cutoff D (κ a))(dx)` is measurable. Without the cutoff this
can fail, because `μ ↦ μ` is not an s-finite kernel on the space of all measures. -/
theorem measurable_lintegral_cutoff
    -- LEAN-ONLY: the sets `D n` are measurable; needed for `μ ↦ μ (D n)` to be measurable
    (hD : ∀ n, MeasurableSet (D n))
    -- LEAN-ONLY: the sets `D n` cover `X`; this makes every cutoff measure σ-finite
    (hcov : ⋃ n, D n = Set.univ) {κ : A → Measure X}
    -- LEAN-ONLY: `κ` is a measurable family of measures
    (hκ : Measurable κ) {f : A × X → ℝ≥0∞}
    -- LEAN-ONLY: `f` is jointly measurable
    (hf : Measurable f) :
    Measurable fun a => ∫⁻ x, f (a, x) ∂(cutoff D (κ a)) := by
  have hE : ∀ n, MeasurableSet (disjointed D n) := MeasurableSet.disjointed hD
  have hsplit : ∀ a, ∫⁻ x, f (a, x) ∂(cutoff D (κ a)) =
      ∑' n, ∫⁻ x in disjointed D n, f (a, x) ∂(cutoff D (κ a)) := by
    intro a
    calc ∫⁻ x, f (a, x) ∂(cutoff D (κ a))
        = ∫⁻ x in ⋃ n, disjointed D n, f (a, x) ∂(cutoff D (κ a)) := by
          rw [iUnion_disjointed, hcov, Measure.restrict_univ]
      _ = ∑' n, ∫⁻ x in disjointed D n, f (a, x) ∂(cutoff D (κ a)) :=
          lintegral_iUnion hE (disjoint_disjointed D) _
  simp_rw [hsplit]
  refine Measurable.tsum fun n => ?_
  refine measurable_lintegral_of_forall_lt_top
    (η := fun a => (cutoff D (κ a)).restrict (disjointed D n)) ?_ (fun a => ?_) hf
  · refine measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.restrict_apply hs]
    exact (measurable_coe (hs.inter (hE n))).comp ((measurable_cutoff hD).comp hκ)
  · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (measure_mono (disjointed_subset D n)).trans_lt (cutoff_apply_lt_top D (κ a) n)

/-- **Joint measurability of the cutoff measure of a section.** The set-function version of
`Measure.measurable_lintegral_cutoff`: for a measurable set `S ⊆ A × X` the map
`a ↦ (cutoff D (κ a)) {x | (a, x) ∈ S}` is measurable. -/
theorem measurable_cutoff_apply_prodMk
    -- LEAN-ONLY: the sets `D n` are measurable; needed for `μ ↦ μ (D n)` to be measurable
    (hD : ∀ n, MeasurableSet (D n))
    -- LEAN-ONLY: the sets `D n` cover `X`; this makes every cutoff measure σ-finite
    (hcov : ⋃ n, D n = Set.univ) {κ : A → Measure X}
    -- LEAN-ONLY: `κ` is a measurable family of measures
    (hκ : Measurable κ) {S : Set (A × X)}
    -- LEAN-ONLY: `S` is a measurable set of the product space
    (hS : MeasurableSet S) :
    Measurable fun a => cutoff D (κ a) (Prod.mk a ⁻¹' S) := by
  have h : ∀ a, cutoff D (κ a) (Prod.mk a ⁻¹' S) =
      ∫⁻ x, S.indicator (1 : A × X → ℝ≥0∞) (a, x) ∂(cutoff D (κ a)) := fun a =>
    (lintegral_indicator_one (measurable_prodMk_left hS)).symm
  simp_rw [h]
  exact measurable_lintegral_cutoff hD hcov hκ (measurable_one.indicator hS)

end MeasureTheory.Measure
