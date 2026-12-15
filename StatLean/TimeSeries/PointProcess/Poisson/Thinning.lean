import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Distributions.Bernoulli
import StatLean.TimeSeries.PointProcess.Poisson.Marking

/-!
# The thinning theorem

A `p`-thinning of a point process `η` keeps each point `x` of `η` with probability `p(x)`,
independently of the other points. Formally (Definition 5.7), for measurable `p : X → [0, 1]`
let `K_p(x, ·) = (1 - p(x)) δ₀ + p(x) δ₁`; if `ξ` is a `K_p`-marking of a proper point process
`η`, then `η_p := ξ(· × {1})` is a **`p`-thinning** of `η`. This file proves

* **Corollary 5.9 (thinning theorem)**: if `η` is a proper Poisson process with s-finite
  intensity measure `λ`, then `η_p` and `η - η_p` are independent Poisson processes, with
  intensity measures `p(x) λ(dx)` and `(1 - p(x)) λ(dx)`;
* **Exercise 5.4**: `L_{η_p}(u) = E[exp(∫ log(1 - p + p e^{-u}) dη)]`.

Marks are Booleans: `true` for the retained points, `false` for the removed ones.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §5.3, Definition 5.7, Theorem 5.8
and Corollary 5.9; §5.4, Exercise 5.4. (`LP §5.3 Def 5.7, Thm 5.8, Cor 5.9; Exercise 5.4`.)

**Proof formalization notes.**
* The removed points `η - η_p` are the points with mark `false`, i.e. the thinning defined by
  the negated marks; `thinning_add_thinning_not` records `η_p + (η - η_p) = η`, which holds
  for every `ω`, so the book's modification of `η - η_p` on a null set is not needed.
* The theorem is the instance `C₁ = {true}`, `C₂ = {false}` of
  `IsMarking.iIndepFun_restrict_map` and `IsMarking.isPoissonProcess_restrict_map`.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 5: "The invariance of
the Poisson process (on the line) under independent thinnings was observed by Rényi."
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal unitInterval

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X} {P : Measure Ω}
  {κ : Ω → ℕ∞} {x : ℕ → Ω → X} {y : ℕ → Ω → Bool} {p : X → I}

private lemma coe_toNNReal_eq (q : I) :
    (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) :=
  (ENNReal.ofReal_eq_coe_nnreal q.2.1).symm

private lemma lintegral_bernoulliMeasure (q : I) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bernoulliMeasure true false q) =
      ENNReal.ofReal (q : ℝ) * f true + ENNReal.ofReal (1 - (q : ℝ)) * f false := by
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [ENNReal.smul_def, smul_eq_mul, coe_toNNReal_eq, unitInterval.coe_symm_eq]

private lemma bernoulliMeasure_apply_bool (q : I) (B : Set Bool) :
    bernoulliMeasure true false q B =
      ENNReal.ofReal (q : ℝ) * B.indicator 1 true +
        ENNReal.ofReal (1 - (q : ℝ)) * B.indicator 1 false := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := B)),
    lintegral_bernoulliMeasure]

/-- `HasCondDistrib.comp_left` without the s-finiteness assumption on the measure. -/
private lemma hasCondDistrib_comp_left' {Ω' A B C : Type*} {mΩ' : MeasurableSpace Ω'}
    {mA : MeasurableSpace A} {mB : MeasurableSpace B} {mC : MeasurableSpace C} {Q : Measure Ω'}
    {U : Ω' → A} {V : Ω' → B} {η : Kernel A B} [IsSFiniteKernel η]
    (h : HasCondDistrib V U η Q) {f : B → C} (hf : Measurable f) :
    HasCondDistrib (f ∘ V) U (η.map f) Q := by
  have hUV : AEMeasurable (fun ω => (U ω, V ω)) Q := h.aemeasurable
  have hg : Measurable (Prod.map (id : A → A) f) := measurable_id.prodMap hf
  refine ⟨hg.comp_aemeasurable hUV, ?_⟩
  change Q.map (Prod.map id f ∘ fun ω => (U ω, V ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hUV, h.map_eq]
  by_cases hs : SFinite (Q.map U)
  · exact (Measure.compProd_map hf).symm
  · rw [Measure.compProd_of_not_sfinite _ _ hs, Measure.compProd_of_not_sfinite _ _ hs,
      Measure.map_zero]

private lemma bernoulliMeasure_map_not (q : I) :
    (bernoulliMeasure true false q).map not = bernoulliMeasure true false (σ q) := by
  rw [map_bernoulliMeasure]
  simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm]
  exact add_comm _ _

/-- The Bernoulli law on `Bool` with success probability `p(x)` depends measurably on `x`. -/
lemma measurable_bernoulliMeasure_comp {p : X → I} (hp : Measurable p) :
    Measurable fun a => bernoulliMeasure true false (p a) := by
  refine Measure.measurable_of_measurable_coe _ fun B _ => ?_
  simp_rw [bernoulliMeasure_apply_bool]
  have h1 : Measurable fun a => ENNReal.ofReal (p a : ℝ) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp hp)
  have h2 : Measurable fun a => ENNReal.ofReal (1 - (p a : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_subtype_coe.comp hp))
  exact (h1.mul_const _).add (h2.mul_const _)

open Classical in
/-- The **thinning kernel** `K_p(x, ·) = p(x) δ_true + (1 - p(x)) δ_false` from `X` to `Bool`
(Last–Penrose Definition 5.7), for a retention probability `p : X → [0, 1]`. If `p` is not
measurable the kernel is defined to be the constant kernel `δ_false` (every point is removed),
so that it is a probability kernel in all cases. -/
noncomputable def thinningKernel [MeasurableSpace X] (p : X → I) : Kernel X Bool :=
  if hp : Measurable p then
    ⟨fun a => bernoulliMeasure true false (p a), measurable_bernoulliMeasure_comp hp⟩
  else Kernel.const X (Measure.dirac false)

lemma thinningKernel_apply (hp : Measurable p) (a : X) :
    thinningKernel p a = bernoulliMeasure true false (p a) := by
  unfold thinningKernel
  rw [dite_eq_left hp]
  rfl

instance isMarkovKernel_thinningKernel (p : X → I) : IsMarkovKernel (thinningKernel p) := by
  by_cases hp : Measurable p
  · refine ⟨fun a => ?_⟩
    rw [thinningKernel_apply hp]
    infer_instance
  · unfold thinningKernel
    rw [dite_eq_right hp]
    infer_instance

lemma thinningKernel_apply_true (hp : Measurable p) (a : X) :
    thinningKernel p a {true} = ENNReal.ofReal (p a) := by
  rw [thinningKernel_apply hp, bernoulliMeasure_apply_bool]
  simp

lemma thinningKernel_apply_false (hp : Measurable p) (a : X) :
    thinningKernel p a {false} = ENNReal.ofReal (1 - p a) := by
  rw [thinningKernel_apply hp, bernoulliMeasure_apply_bool]
  simp

/-- The **thinned process** `ξ(· × {true})`: the points `x n`, `n < κ`, whose mark `y n` is
`true` (Last–Penrose Definition 5.7). It is a `p`-thinning of `∑_{n < κ} δ_{x n}` when
`IsMarking (thinningKernel p) κ x y P` holds. -/
noncomputable def thinning [MeasurableSpace X] (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Bool) :
    Ω → Measure X :=
  fun ω => ((marking κ x y ω).restrict (Prod.snd ⁻¹' {true})).map Prod.fst

private lemma thinning_not_aux (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Bool) (ω : Ω) :
    thinning κ x (fun n ω => !y n ω) ω =
      ((marking κ x y ω).restrict (Prod.snd ⁻¹' {false})).map Prod.fst := by
  have hf : Measurable (Prod.map (id : X → X) not) := measurable_id.prodMap Measurable.of_discrete
  have hm : marking κ x (fun n ω => !y n ω) ω = (marking κ x y ω).map (Prod.map id not) := by
    unfold marking
    rw [sumDirac_map _ _ hf]
    rfl
  have h1 : (Prod.map (id : X → X) not ⁻¹' (Prod.snd ⁻¹' ({true} : Set Bool))) =
      Prod.snd ⁻¹' {false} := by
    ext ⟨a, b⟩
    simp
  have h2 : (Prod.fst ∘ Prod.map (id : X → X) not) = Prod.fst := rfl
  simp only [thinning]
  rw [hm, Measure.restrict_map hf (measurable_snd (measurableSet_singleton true)),
    Measure.map_map measurable_fst hf, h1, h2]

/-- The retained and the removed points together are all the points:
`η_p + (η - η_p) = η`. -/
lemma thinning_add_thinning_not (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Bool) (ω : Ω) :
    thinning κ x y ω + thinning κ x (fun n ω => !y n ω) ω =
      sumDirac (κ ω) (fun n => x n ω) := by
  rw [thinning_not_aux κ x y ω]
  simp only [thinning]
  rw [← Measure.map_add _ _ measurable_fst]
  have hc : (Prod.snd ⁻¹' ({false} : Set Bool) : Set (X × Bool)) = (Prod.snd ⁻¹' {true})ᶜ := by
    ext ⟨a, b⟩
    simp
  rw [hc, Measure.restrict_add_restrict_compl (measurable_snd (measurableSet_singleton true)),
    marking_map_fst]

/-- A thinning is dominated by the original process: `η_p ≤ η`. -/
lemma thinning_le (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Bool) (ω : Ω) :
    thinning κ x y ω ≤ sumDirac (κ ω) (fun n => x n ω) := by
  rw [← thinning_add_thinning_not κ x y ω]
  exact Measure.le_add_right le_rfl

/-- The removed points are the points with mark `false`. -/
lemma thinning_not (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Bool) (ω : Ω) :
    thinning κ x (fun n ω => !y n ω) ω =
      ((marking κ x y ω).restrict (Prod.snd ⁻¹' {false})).map Prod.fst := by
  exact thinning_not_aux κ x y ω

/-- A thinning is a point process. -/
lemma IsMarking.isPointProcess_thinning (h : IsMarking (thinningKernel p) κ x y P) :
    IsPointProcess (thinning κ x y) := by
  exact (h.isPointProcess.restrict (measurable_snd (measurableSet_singleton true))).map
    measurable_fst

/-- The negated marks are a `(1 - p)`-thinning marking. -/
lemma IsMarking.not_thinningKernel (hp : Measurable p)
    (h : IsMarking (thinningKernel p) κ x y P) :
    IsMarking (thinningKernel fun a => unitInterval.symm (p a)) κ x (fun n ω => !y n ω) P := by
  have hσ : Measurable fun a => unitInterval.symm (p a) := unitInterval.measurable_symm.comp hp
  refine ⟨h.measurable_count, h.measurable_point,
    fun n => (Measurable.of_discrete (f := not)).comp (h.measurable_mark n), fun m => ?_⟩
  have hf : Measurable fun (b : {n : ℕ // (n : ℕ∞) < m} → Bool) n => !b n :=
    measurable_pi_iff.mpr fun n => (Measurable.of_discrete (f := not)).comp (measurable_pi_apply n)
  have h1 := hasCondDistrib_comp_left' (h.hasCondDistrib m) hf
  have hK : (markKernel (thinningKernel p) {n : ℕ // (n : ℕ∞) < m}).map
      (fun b n => !b n) = markKernel (thinningKernel fun a => unitInterval.symm (p a)) _ := by
    ext1 z
    rw [Kernel.map_apply _ hf, markKernel_apply, markKernel_apply,
      Measure.infinitePi_map_pi _ (f := fun _ => not) (fun _ => Measurable.of_discrete)]
    congr 1
    funext n
    rw [thinningKernel_apply hp, thinningKernel_apply hσ, bernoulliMeasure_map_not]
  rw [hK] at h1
  exact h1

/-- **Last–Penrose Exercise 5.4.** The Laplace functional of a `p`-thinning `η_p` of a proper
point process `η`: `L_{η_p}(u) = E[exp(∫ log(1 - p(x) + p(x) e^{-u(x)}) η(dx))]`. -/
theorem IsMarking.laplaceFunctional_thinning
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: `p : X → [0, 1]` is measurable; LP Def 5.7
    (hp : Measurable p)
    -- USER-INPUT: the marks define a `p`-thinning; LP Def 5.7
    (h : IsMarking (thinningKernel p) κ x y P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Exercise 5.4
    (hu : Measurable u) :
    laplaceFunctional (thinning κ x y) P u =
      laplaceFunctional (fun ω => sumDirac (κ ω) (fun n => x n ω)) P
        (fun a => negLog (ENNReal.ofReal (1 - p a) + ENNReal.ofReal (p a) * expNeg (u a))) := by
  have hT : MeasurableSet (Prod.snd ⁻¹' ({true} : Set Bool) : Set (X × Bool)) :=
    measurable_snd (measurableSet_singleton true)
  set w : X × Bool → ℝ≥0∞ := (Prod.snd ⁻¹' ({true} : Set Bool)).indicator fun q => u q.1
    with hw_def
  have hw : Measurable w := (hu.comp measurable_fst).indicator hT
  have h1 : laplaceFunctional (thinning κ x y) P u = laplaceFunctional (marking κ x y) P w := by
    unfold laplaceFunctional
    refine lintegral_congr fun ω => ?_
    congr 1
    simp only [thinning]
    rw [lintegral_map hu measurable_fst, ← lintegral_indicator hT]
  rw [h1, h.laplaceFunctional_eq hw]
  congr 1
  funext a
  congr 1
  rw [thinningKernel_apply hp, lintegral_bernoulliMeasure]
  simp [hw_def, expNeg_zero, add_comm]

/-- The intensity measure of a `p`-thinning of `η` is `p(x) λ(dx)`, where `λ` is the intensity
measure of `η` (Last–Penrose §5.3). -/
theorem IsMarking.intensity_thinning
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: `p : X → [0, 1]` is measurable; LP Def 5.7
    (hp : Measurable p)
    -- USER-INPUT: the marks define a `p`-thinning; LP Def 5.7
    (h : IsMarking (thinningKernel p) κ x y P) :
    intensity (thinning κ x y) P =
      (intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P).withDensity
        fun a => ENNReal.ofReal (p a) := by
  have hT : MeasurableSet (Prod.snd ⁻¹' ({true} : Set Bool) : Set (X × Bool)) :=
    measurable_snd (measurableSet_singleton true)
  ext B hB
  have hBT : MeasurableSet (B ×ˢ ({true} : Set Bool)) := hB.prod (measurableSet_singleton true)
  rw [withDensity_apply _ hB, ← lintegral_indicator hB,
    h.isPointProcess_thinning.intensity_apply P hB]
  have h1 : ∀ ω, thinning κ x y ω B = marking κ x y ω (B ×ˢ {true}) := by
    intro ω
    simp only [thinning]
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
      Set.prod_eq]
  simp_rw [h1]
  rw [← h.isPointProcess.intensity_apply P hBT, h.intensity_apply hBT]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ B
  · rw [Set.mk_preimage_prod_right ha, Set.indicator_of_mem ha, thinningKernel_apply_true hp]
  · rw [Set.mk_preimage_prod_right_eq_empty ha, Set.indicator_of_notMem ha, measure_empty]

/-- **Thinning theorem** (Last–Penrose Corollary 5.9), retained points: a `p`-thinning of a
proper Poisson process with intensity measure `Λ` is a Poisson process with intensity
measure `p(x) Λ(dx)`. (The book assumes `Λ` s-finite, which is automatic for a proper process; see
`IsMarking.isPoissonProcess`.) -/
theorem IsMarking.isPoissonProcess_thinning {Λ : Measure X}
    -- USER-INPUT: `p : X → [0, 1]` is measurable; LP Cor 5.9
    (hp : Measurable p)
    -- USER-INPUT: the marks define a `p`-thinning; LP Def 5.7
    (h : IsMarking (thinningKernel p) κ x y P)
    -- USER-INPUT: `∑_{n < κ} δ_{x n}` is a Poisson process with intensity `Λ`; LP Cor 5.9
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) :
    IsPoissonProcess (thinning κ x y) (Λ.withDensity fun a => ENNReal.ofReal (p a)) P := by
  have h1 := h.isPoissonProcess_restrict_map hη (measurableSet_singleton true)
  have hd : (fun a => thinningKernel p a {true}) = fun a => ENNReal.ofReal (p a) :=
    funext fun a => thinningKernel_apply_true hp a
  rw [hd] at h1
  exact h1

/-- **Thinning theorem** (Last–Penrose Corollary 5.9), removed points: the points removed by a
`p`-thinning of a proper Poisson process with intensity measure `Λ` form a Poisson
process with intensity measure `(1 - p(x)) Λ(dx)`. -/
theorem IsMarking.isPoissonProcess_thinning_not {Λ : Measure X}
    -- USER-INPUT: `p : X → [0, 1]` is measurable; LP Cor 5.9
    (hp : Measurable p)
    -- USER-INPUT: the marks define a `p`-thinning; LP Def 5.7
    (h : IsMarking (thinningKernel p) κ x y P)
    -- USER-INPUT: `∑_{n < κ} δ_{x n}` is a Poisson process with intensity `Λ`; LP Cor 5.9
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) :
    IsPoissonProcess (thinning κ x fun n ω => !y n ω)
      (Λ.withDensity fun a => ENNReal.ofReal (1 - p a)) P := by
  have hσ : Measurable fun a => unitInterval.symm (p a) := unitInterval.measurable_symm.comp hp
  have h1 := (h.not_thinningKernel hp).isPoissonProcess_thinning hσ hη
  simp_rw [unitInterval.coe_symm_eq] at h1
  exact h1

/-- **Thinning theorem** (Last–Penrose Corollary 5.9), independence: for a `p`-thinning `η_p`
of a proper Poisson process `η`, `η_p` and `η - η_p` are
independent. Measurability of `p` is not assumed: the proof only uses that the marks form a
marking with respect to the kernel `thinningKernel p`. -/
theorem IsMarking.indepFun_thinning_thinning_not {Λ : Measure X}
    -- USER-INPUT: the marks define a `p`-thinning; LP Def 5.7
    (h : IsMarking (thinningKernel p) κ x y P)
    -- USER-INPUT: `∑_{n < κ} δ_{x n}` is a Poisson process with intensity `Λ`; LP Cor 5.9
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) :
    IndepFun (thinning κ x y) (thinning κ x fun n ω => !y n ω) P := by
  have hi := h.iIndepFun_restrict_map hη (C := fun b : Bool => ({b} : Set Bool))
    (fun _ => measurableSet_singleton _) fun i j hij => Set.disjoint_singleton.2 hij
  have h2 : thinning κ x (fun n ω => !y n ω) =
      fun ω => ((marking κ x y ω).restrict (Prod.snd ⁻¹' {false})).map Prod.fst :=
    funext (thinning_not κ x y)
  rw [h2]
  exact hi.indepFun (i := true) (j := false) (by decide)

end StatLean.TimeSeries.PointProcess
