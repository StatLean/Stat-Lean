import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StatLean.TimeSeries.PointProcess.CountingMeasure

/-!
# The intensity measure and Campbell's formula

For a point process `η` on `X` with intensity measure `λ(B) = E[η(B)]`, **Campbell's formula**
states that
$$ \mathbf E\Bigl[\int u(x)\,\eta(dx)\Bigr] \;=\; \int u(x)\,\lambda(dx) $$
for every measurable `u ≥ 0` and for every `λ`-integrable `u`. This file proves it in both
forms, together with the measurability of `ω ↦ ∫ u dη` and the basic computations of
intensity measures: of `δ_X`, of sums of point processes, and of `δ_{X₁} + ⋯ + δ_{X_m}`
(Example 2.6).

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §2.2, Definition 2.5, Example 2.6
and Proposition 2.7. (`LP §2.2 Def 2.5, Ex 2.6, Prop 2.7`.)

**Proof formalization notes.**
* The intensity measure is the Giry bind `P.bind η`, so the non-negative form of Campbell's
  formula is `MeasureTheory.Measure.lintegral_bind`; it holds for every almost everywhere
  measurable random measure, not only for point processes.
* In the signed form the inner and outer integrals are Bochner integrals. The book's
  convention `∫ u dν := 0` when `∫ u⁺ dν = ∫ u⁻ dν = ∞` agrees with the Bochner integral
  whenever `u` is `η`-integrable, which under `∫ |u| dλ < ∞` holds almost surely
  (`ae_integrable_of_integrable_intensity`).

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 2: "The idea of
Proposition 2.7 can be traced back to Campbell."
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {η : Ω → Measure X} {P : Measure Ω}

/-! ### Measurability helpers -/

private lemma measurable_sum_measure {ι : Type*} [Countable ι] {η : ι → Ω → Measure X}
    (hη : ∀ i, Measurable (η i)) : Measurable fun ω => Measure.sum fun i => η i ω := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [Measure.sum_apply _ hB, ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun i _ => (Measure.measurable_coe hB).comp (hη i)

/-- The Bochner integral `μ ↦ ∫ f dμ` of a measurable real function is a measurable function
of the measure (it is `0` on the measurable set of measures for which `f` is not integrable). -/
private lemma measurable_integral_measure {f : X → ℝ} (hf : Measurable f) :
    Measurable fun μ : Measure X => ∫ x, f x ∂μ := by
  classical
  have hS : MeasurableSet {μ : Measure X | ∫⁻ x, ‖f x‖ₑ ∂μ < ∞} :=
    measurableSet_lt (Measure.measurable_lintegral hf.enorm) measurable_const
  have heq : (fun μ : Measure X => ∫ x, f x ∂μ) = fun μ =>
      if ∫⁻ x, ‖f x‖ₑ ∂μ < ∞ then
        (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal
      else 0 := by
    funext μ
    split_ifs with h
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hf.aestronglyMeasurable, h⟩
    · exact integral_undef fun hi => h hi.2
  rw [heq]
  refine Measurable.ite hS ?_ measurable_const
  exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal).sub
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg)).ennreal_toReal)

/-! ### The intensity measure -/

/-- Last–Penrose (2.5): the intensity measure of `η` evaluated at a measurable set `B` is the
mean number of points `E[η(B)]`. -/
theorem intensity_apply
    -- LEAN-ONLY: `η` is a random measure (a.e. measurable for the Giry σ-algebra)
    (hη : AEMeasurable η P) {B : Set X} (hB : MeasurableSet B) :
    intensity η P B = ∫⁻ ω, η ω B ∂P := by
  exact Measure.bind_apply hB hη

lemma IsPointProcess.intensity_apply (hη : IsPointProcess η) (P : Measure Ω) {B : Set X}
    (hB : MeasurableSet B) : intensity η P B = ∫⁻ ω, η ω B ∂P := by
  exact StatLean.TimeSeries.PointProcess.intensity_apply hη.measurable.aemeasurable hB

/-- The intensity measure only depends on the almost sure equivalence class of the process. -/
lemma intensity_congr {ξ : Ω → Measure X} (h : ∀ᵐ ω ∂P, η ω = ξ ω) :
    intensity η P = intensity ξ P := by
  exact Measure.bind_congr_right h

/-- The intensity measure only depends on the distribution of the process. -/
lemma intensity_eq_bind_map (η : Ω → Measure X) (P : Measure Ω) :
    intensity η P = (P.map η).bind id := by
  rw [intensity, Measure.bind, Measure.bind, Measure.map_id]

/-- The intensity measure of the one-point process `δ_x` is the distribution of `x`. -/
lemma intensity_dirac {x : Ω → X} (hx : AEMeasurable x P) :
    intensity (fun ω => Measure.dirac (x ω)) P = P.map x := by
  rw [intensity_congr (ξ := fun ω => Measure.dirac (hx.mk x ω))
      (Filter.Eventually.mono hx.ae_eq_mk fun ω h => by simp only [h]), intensity,
    Measure.bind_dirac_eq_map _ hx.measurable_mk]
  exact (Measure.map_congr hx.ae_eq_mk).symm

/-- The intensity measure of a countable sum of random measures is the sum of the intensity
measures. -/
lemma intensity_sum {ι : Type*} [Countable ι] {η : ι → Ω → Measure X}
    (hη : ∀ i, AEMeasurable (η i) P) :
    intensity (fun ω => Measure.sum fun i => η i ω) P = Measure.sum fun i => intensity (η i) P := by
  have hae : ∀ᵐ ω ∂P, ∀ i, η i ω = (hη i).mk (η i) ω := ae_all_iff.2 fun i => (hη i).ae_eq_mk
  have hm : Measurable fun ω => Measure.sum fun i => (hη i).mk (η i) ω :=
    measurable_sum_measure fun i => (hη i).measurable_mk
  rw [intensity_congr (ξ := fun ω => Measure.sum fun i => (hη i).mk (η i) ω)
    (hae.mono fun ω h => by simp only [h])]
  have hr : ∀ i, intensity (η i) P = intensity ((hη i).mk (η i)) P :=
    fun i => intensity_congr (hη i).ae_eq_mk
  simp only [hr]
  ext B hB
  rw [intensity_apply hm.aemeasurable hB]
  simp_rw [Measure.sum_apply _ hB]
  rw [lintegral_tsum (f := fun i ω => (hη i).mk (η i) ω B) fun i =>
    ((Measure.measurable_coe hB).comp (hη i).measurable_mk).aemeasurable]
  exact tsum_congr fun i => (intensity_apply (hη i).measurable_mk.aemeasurable hB).symm

lemma intensity_add {ξ : Ω → Measure X} (hη : AEMeasurable η P) (hξ : AEMeasurable ξ P) :
    intensity (fun ω => η ω + ξ ω) P = intensity η P + intensity ξ P := by
  rw [intensity_congr (ξ := fun ω => hη.mk η ω + hξ.mk ξ ω)
      ((Filter.Eventually.and hη.ae_eq_mk hξ.ae_eq_mk).mono fun ω h => by
        simp only [h.1, h.2]),
    intensity_congr (η := η) hη.ae_eq_mk, intensity_congr (η := ξ) hξ.ae_eq_mk]
  have hm : Measurable fun ω => hη.mk η ω + hξ.mk ξ ω := hη.measurable_mk.add hξ.measurable_mk
  ext B hB
  rw [Measure.add_apply, intensity_apply hm.aemeasurable hB,
    intensity_apply hη.measurable_mk.aemeasurable hB,
    intensity_apply hξ.measurable_mk.aemeasurable hB]
  simp only [Measure.add_apply]
  exact lintegral_add_left ((Measure.measurable_coe hB).comp hη.measurable_mk) _

/-- **Last–Penrose Example 2.6.** The intensity measure of `δ_{x 1} + ⋯ + δ_{x m}`, where each
`x i` has distribution `Q`, is `m Q`. Independence of the `x i` is not required. -/
theorem intensity_sum_dirac {m : ℕ} {x : Fin m → Ω → X} {Q : Measure X}
    -- USER-INPUT: each `x i` has distribution `Q`; LP Example 2.6
    (hx : ∀ i, HasLaw (x i) Q P) :
    intensity (fun ω => ∑ i, Measure.dirac (x i ω)) P = m • Q := by
  have h1 : (fun ω => ∑ i, Measure.dirac (x i ω)) =
      fun ω => Measure.sum fun i => Measure.dirac (x i ω) := by
    funext ω
    exact (Measure.sum_fintype _).symm
  have h2 : ∀ i, intensity (fun ω => Measure.dirac (x i ω)) P = Q := fun i => by
    rw [intensity_dirac (hx i).aemeasurable, (hx i).map_eq]
  rw [h1, intensity_sum (η := fun i ω => Measure.dirac (x i ω))
    fun i => Measure.measurable_dirac.comp_aemeasurable (hx i).aemeasurable,
    Measure.sum_fintype]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- The intensity measure of the restriction of `η` to `B` is the restriction of the intensity
measure. -/
lemma intensity_restrict (hη : AEMeasurable η P) {B : Set X} (hB : MeasurableSet B) :
    intensity (fun ω => (η ω).restrict B) P = (intensity η P).restrict B := by
  have hm : Measurable fun ω => (hη.mk η ω).restrict B := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [Measure.restrict_apply hA]
    exact (Measure.measurable_coe (hA.inter hB)).comp hη.measurable_mk
  rw [intensity_congr (ξ := fun ω => (hη.mk η ω).restrict B)
      (Filter.Eventually.mono hη.ae_eq_mk fun ω h => by simp only [h]),
    intensity_congr (η := η) hη.ae_eq_mk]
  ext A hA
  rw [intensity_apply hm.aemeasurable hA, Measure.restrict_apply hA,
    intensity_apply hη.measurable_mk.aemeasurable (hA.inter hB)]
  simp_rw [Measure.restrict_apply hA]

/-- The intensity measure of the image of `η` under a measurable map `f` is the image of the
intensity measure. -/
lemma intensity_map {Y : Type*} {mY : MeasurableSpace Y} (hη : AEMeasurable η P) {f : X → Y}
    (hf : Measurable f) :
    intensity (fun ω => (η ω).map f) P = (intensity η P).map f := by
  exact (Measure.map_bind hη hf.aemeasurable).symm

/-! ### Campbell's formula -/

/-- **Last–Penrose Proposition 2.7, measurability part.** For a point process `η` and
measurable `u : X → [0, ∞]`, the integral `∫ u dη` is a random variable. -/
theorem IsPointProcess.measurable_lintegral
    -- USER-INPUT: `η` is a point process; LP Prop 2.7
    (hη : IsPointProcess η) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Prop 2.7
    (hu : Measurable u) : Measurable fun ω => ∫⁻ x, u x ∂(η ω) := by
  exact (Measure.measurable_lintegral hu).comp hη.measurable

/-- **Campbell's formula** (Last–Penrose Proposition 2.7, equation (2.6)) for `u ≥ 0`:
`E[∫ u dη] = ∫ u dλ`, where `λ` is the intensity measure of `η`. -/
theorem lintegral_lintegral_eq_lintegral_intensity
    -- LEAN-ONLY: `η` is a random measure; this covers every point process
    (hη : AEMeasurable η P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Prop 2.7
    (hu : Measurable u) :
    ∫⁻ ω, ∫⁻ x, u x ∂(η ω) ∂P = ∫⁻ x, u x ∂(intensity η P) := by
  exact (Measure.lintegral_bind hη hu.aemeasurable).symm

/-- **Campbell's formula for a point process** (Last–Penrose Proposition 2.7). -/
theorem IsPointProcess.lintegral_lintegral
    -- USER-INPUT: `η` is a point process; LP Prop 2.7
    (hη : IsPointProcess η) (P : Measure Ω) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Prop 2.7
    (hu : Measurable u) :
    ∫⁻ ω, ∫⁻ x, u x ∂(η ω) ∂P = ∫⁻ x, u x ∂(intensity η P) := by
  exact lintegral_lintegral_eq_lintegral_intensity hη.measurable.aemeasurable hu

/-- If `u` is integrable for the intensity measure, then almost surely `u` is integrable for
the realisation `η ω`. -/
theorem ae_integrable_of_integrable_intensity
    -- LEAN-ONLY: `η` is a random measure; this covers every point process
    (hη : AEMeasurable η P) {u : X → ℝ}
    -- USER-INPUT: `∫ |u| dλ < ∞`; LP Prop 2.7
    (hu : Integrable u (intensity η P)) : ∀ᵐ ω ∂P, Integrable u (η ω) := by
  have hm : StronglyMeasurable (hu.1.mk u) := hu.1.stronglyMeasurable_mk
  have hu' : Integrable (hu.1.mk u) (intensity η P) := hu.congr hu.1.ae_eq_mk
  have hae : ∀ᵐ ω ∂P, ∀ᵐ x ∂(η ω), u x = hu.1.mk u x :=
    Measure.ae_ae_of_ae_bind hη hu.1.ae_eq_mk
  have hlt : ∀ᵐ ω ∂P, ∫⁻ x, ‖hu.1.mk u x‖ₑ ∂(η ω) < ∞ := by
    refine ae_lt_top'
      ((Measure.measurable_lintegral hm.measurable.enorm).comp_aemeasurable hη) ?_
    rw [lintegral_lintegral_eq_lintegral_intensity hη hm.measurable.enorm]
    exact hu'.2.ne
  filter_upwards [hae, hlt] with ω h1 h2
  exact Integrable.congr ⟨hm.aestronglyMeasurable, h2⟩ (Filter.EventuallyEq.symm h1)

/-- If `u` is integrable for the intensity measure, then `∫ u dη` has a finite mean. -/
theorem integrable_integral_of_integrable_intensity
    -- LEAN-ONLY: `η` is a random measure; this covers every point process
    (hη : AEMeasurable η P) {u : X → ℝ}
    -- USER-INPUT: `∫ |u| dλ < ∞`; LP Prop 2.7
    (hu : Integrable u (intensity η P)) : Integrable (fun ω => ∫ x, u x ∂(η ω)) P := by
  have hm : Measurable (hu.1.mk u) := hu.1.stronglyMeasurable_mk.measurable
  have hu' : Integrable (hu.1.mk u) (intensity η P) := hu.congr hu.1.ae_eq_mk
  have hae : (fun ω => ∫ x, u x ∂(η ω)) =ᵐ[P]
      fun ω => ∫ x, hu.1.mk u x ∂(hη.mk η ω) := by
    filter_upwards [Measure.ae_ae_of_ae_bind hη hu.1.ae_eq_mk, hη.ae_eq_mk] with ω h1 h2
    rw [integral_congr_ae h1, h2]
  have hasm : AEStronglyMeasurable (fun ω => ∫ x, u x ∂(η ω)) P :=
    ((measurable_integral_measure hm).comp hη.measurable_mk).aestronglyMeasurable.congr
      hae.symm
  have hb : ∫⁻ ω, ‖∫ x, u x ∂(η ω)‖ₑ ∂P ≤ ∫⁻ ω, ∫⁻ x, ‖hu.1.mk u x‖ₑ ∂(η ω) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_bind hη hu.1.ae_eq_mk] with ω h1
    rw [integral_congr_ae h1]
    exact enorm_integral_le_lintegral_enorm _
  rw [lintegral_lintegral_eq_lintegral_intensity hη hm.enorm] at hb
  exact ⟨hasm, hb.trans_lt hu'.2⟩

/-- **Campbell's formula** (Last–Penrose Proposition 2.7, equation (2.6)) for integrable `u`:
if `∫ |u| dλ < ∞` then `E[∫ u dη] = ∫ u dλ`. -/
theorem integral_integral_eq_integral_intensity
    -- LEAN-ONLY: `η` is a random measure; this covers every point process
    (hη : AEMeasurable η P) {u : X → ℝ}
    -- USER-INPUT: `∫ |u| dλ < ∞`; LP Prop 2.7
    (hu : Integrable u (intensity η P)) :
    ∫ ω, ∫ x, u x ∂(η ω) ∂P = ∫ x, u x ∂(intensity η P) := by
  have hu' : Integrable (hu.1.mk u) (intensity η P) := hu.congr hu.1.ae_eq_mk
  have hm : Measurable (hu.1.mk u) := hu.1.stronglyMeasurable_mk.measurable
  have hp : Measurable fun x => ENNReal.ofReal (hu.1.mk u x) :=
    ENNReal.measurable_ofReal.comp hm
  have hn : Measurable fun x => ENNReal.ofReal (-hu.1.mk u x) :=
    ENNReal.measurable_ofReal.comp hm.neg
  have hA : AEMeasurable (fun ω => ∫⁻ x, ENNReal.ofReal (hu.1.mk u x) ∂(η ω)) P :=
    (Measure.measurable_lintegral hp).comp_aemeasurable hη
  have hB : AEMeasurable (fun ω => ∫⁻ x, ENNReal.ofReal (-hu.1.mk u x) ∂(η ω)) P :=
    (Measure.measurable_lintegral hn).comp_aemeasurable hη
  have hAi : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (hu.1.mk u x) ∂(η ω) ∂P ≠ ∞ := by
    rw [lintegral_lintegral_eq_lintegral_intensity hη hp]
    exact hu'.lintegral_lt_top.ne
  have hBi : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (-hu.1.mk u x) ∂(η ω) ∂P ≠ ∞ := by
    rw [lintegral_lintegral_eq_lintegral_intensity hη hn]
    exact hu'.neg.lintegral_lt_top.ne
  have hae : (fun ω => ∫ x, u x ∂(η ω)) =ᵐ[P] fun ω =>
      (∫⁻ x, ENNReal.ofReal (hu.1.mk u x) ∂(η ω)).toReal -
        (∫⁻ x, ENNReal.ofReal (-hu.1.mk u x) ∂(η ω)).toReal := by
    filter_upwards [Measure.ae_ae_of_ae_bind hη hu.1.ae_eq_mk,
      ae_integrable_of_integrable_intensity hη hu'] with ω h1 h2
    rw [integral_congr_ae h1]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part h2
  rw [integral_congr_ae hae, integral_sub (integrable_toReal_of_lintegral_ne_top hA hAi)
      (integrable_toReal_of_lintegral_ne_top hB hBi),
    integral_toReal hA (ae_lt_top' hA hAi), integral_toReal hB (ae_lt_top' hB hBi),
    lintegral_lintegral_eq_lintegral_intensity hη hp,
    lintegral_lintegral_eq_lintegral_intensity hη hn,
    integral_congr_ae hu.1.ae_eq_mk, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu']

end StatLean.TimeSeries.PointProcess
