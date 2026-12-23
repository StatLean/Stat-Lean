import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import StatLean.TimeSeries.PointProcess.Poisson.Mapping
import StatLean.TimeSeries.PointProcess.Poisson.Mecke

/-!
# Embedding: the points of a Poisson process under a curve

Let `Φ` be a point process on `X × ℝ` and `f : X → [0, ∞]`. The **embedded** point process keeps
the points `(x, z)` of `Φ` with `0 ≤ z < f(x)` and forgets the second coordinate:

`embed Φ f = (Φ restricted to {(x, z) | 0 ≤ z < f x}) ∘ (projection to X)⁻¹`.

When `Φ` is a Poisson process on `X × ℝ₊` with intensity measure `μ ⊗ ℓ` (`ℓ` Lebesgue measure
on `[0, ∞)`):

* for a deterministic `f`, `embed Φ f` is a Poisson process on `X` with intensity `f · μ`
  (`isPoissonProcess_embed`);
* for a *non-anticipating* random `f`, one whose value at `x` is unchanged by adding a point
  with first coordinate `x` to the driving process, the embedded process satisfies the smoothing
  formula `E ∫ C(x) N(dx) = E ∫ C(x) f(x) μ(dx)` for non-anticipating integrands `C`
  (`IsPoissonProcess.lintegral_lintegral_embed`). On the time axis this is the identity to which
  the book reduces the *direct imbedding theorem*, Brémaud Theorem 5.7.3:
  `N(dt) = Φ(dt × [0, λ(t)])` has stochastic intensity `λ`.

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §5.7, Theorem 5.7.3 and
equation (5.44); §12.6, equation (12.64). (`Br §5.7`, `Br §12.6`.)

**Proof formalization notes.**
* The book retains the points with `0 < z ≤ λ(t)` (equation (5.44); the statement of
  Theorem 5.7.3 writes `[0, λ(t)]`); here the points with `0 ≤ z < f(x)` are retained. The two
  regions differ by a set of `μ ⊗ ℓ`-measure zero, and the strict inequality makes the region
  under a supremum of curves the union of the regions, `underGraph_iSup`, which is what the
  monotone iteration for Hawkes processes uses.
* The deterministic statement is the restriction theorem followed by the mapping theorem,
  together with `∫ 1{0 ≤ z < f(x)} dz = f(x)`.
* The book proves Theorem 5.7.3 from the smoothing formula for predictable integrands. Here the
  smoothing formula for the embedded process is a direct consequence of the Mecke equation
  (`IsPoissonProcess.mecke`): the integrand `C(x, Φ) 1{0 ≤ z < f(x, Φ)}` is unchanged when the
  point `(x, z)` is added to `Φ`, and integrating out `z` gives `C(x, Φ) f(x, Φ)`. The
  predictability of the book is replaced by this invariance.
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}

/-- The **region under the graph** of `f : X → [0, ∞]`: the points `(x, z)` of `X × ℝ` with
`0 ≤ z < f x` (Brémaud (5.44), with `[0, f x)` in place of `(0, f x]`). Points with a negative
second coordinate are never in the region. -/
def underGraph (f : X → ℝ≥0∞) : Set (X × ℝ) :=
  {p | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < f p.1}

/-- The **embedded measure** (Brémaud (5.44) and (12.64)): the image under the projection
`X × ℝ → X` of the restriction of `Φ` to the region under the graph of `f`. For a counting
measure `Φ` it counts the points `(x, z)` of `Φ` with `0 ≤ z < f x` according to their first
coordinate. -/
noncomputable def embed (Φ : Measure (X × ℝ)) (f : X → ℝ≥0∞) : Measure X :=
  (Φ.restrict (underGraph f)).map Prod.fst

section Deterministic

variable {Φ : Measure (X × ℝ)} {f g : X → ℝ≥0∞} {B : Set X}

lemma mem_underGraph {p : X × ℝ} : p ∈ underGraph f ↔ 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < f p.1 :=
  Iff.rfl

lemma measurableSet_underGraph (hf : Measurable f) : MeasurableSet (underGraph f) := by
  have h1 : MeasurableSet {p : X × ℝ | (0 : ℝ) ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  have h2 : MeasurableSet {p : X × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  exact h1.inter h2

lemma underGraph_mono (hfg : f ≤ g) : underGraph f ⊆ underGraph g := by
  exact fun p hp => ⟨hp.1, hp.2.trans_le (hfg p.1)⟩

@[simp] lemma underGraph_zero : underGraph (0 : X → ℝ≥0∞) = ∅ := by
  exact eq_empty_iff_forall_notMem.2 fun p hp => ENNReal.not_lt_zero hp.2

/-- The region under a supremum of curves is the union of the regions. -/
lemma underGraph_iSup {ι : Sort*} (f : ι → X → ℝ≥0∞) :
    underGraph (fun x => ⨆ i, f i x) = ⋃ i, underGraph (f i) := by
  ext p
  simp only [mem_underGraph, mem_iUnion, lt_iSup_iff, exists_and_left]

lemma embed_apply (hB : MeasurableSet B) :
    embed Φ f B = Φ ((B ×ˢ univ) ∩ underGraph f) := by
  rw [embed, Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
    prod_univ]

lemma lintegral_embed {u : X → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x ∂(embed Φ f) = ∫⁻ p in underGraph f, u p.1 ∂Φ := by
  rw [embed, lintegral_map hu measurable_fst]

lemma embed_mono (Φ : Measure (X × ℝ)) (hfg : f ≤ g) : embed Φ f ≤ embed Φ g := by
  exact Measure.map_mono (Measure.restrict_mono (underGraph_mono hfg) le_rfl) measurable_fst

lemma embed_mono_left {Φ Ψ : Measure (X × ℝ)} (h : Φ ≤ Ψ) (f : X → ℝ≥0∞) :
    embed Φ f ≤ embed Ψ f := by
  exact Measure.map_mono (Measure.restrict_mono Subset.rfl h) measurable_fst

@[simp] lemma embed_zero_left (f : X → ℝ≥0∞) : embed (0 : Measure (X × ℝ)) f = 0 := by
  rw [embed, Measure.restrict_zero, Measure.map_zero]

@[simp] lemma embed_zero_right (Φ : Measure (X × ℝ)) : embed Φ (0 : X → ℝ≥0∞) = 0 := by
  rw [embed, underGraph_zero, Measure.restrict_empty, Measure.map_zero]

/-- Monotone continuity of the embedded measure in the curve. -/
lemma embed_iSup_apply {f : ℕ → X → ℝ≥0∞} (hmono : Monotone f) (hB : MeasurableSet B) :
    embed Φ (fun x => ⨆ n, f n x) B = ⨆ n, embed Φ (f n) B := by
  have hS : Monotone fun n => (B ×ˢ (univ : Set ℝ)) ∩ underGraph (f n) := fun m n hmn =>
    inter_subset_inter_right _ (underGraph_mono (hmono hmn))
  rw [embed_apply hB, underGraph_iSup, inter_iUnion, hS.measure_iUnion]
  exact iSup_congr fun n => (embed_apply hB).symm

/-- Restricting the embedded measure to `B` is embedding the restriction of `Φ` to `B × ℝ`. -/
lemma embed_restrict (Φ : Measure (X × ℝ)) (f : X → ℝ≥0∞) (hB : MeasurableSet B) :
    (embed Φ f).restrict B = embed (Φ.restrict (B ×ˢ univ)) f := by
  have hBu : MeasurableSet (B ×ˢ (univ : Set ℝ)) := hB.prod MeasurableSet.univ
  rw [embed, embed, Measure.restrict_map measurable_fst hB,
    Measure.restrict_restrict (measurable_fst hB), Measure.restrict_restrict' hBu, prod_univ,
    inter_comm]

/-- On a measurable set `B` the embedded measure only depends on the curve on `B`. -/
lemma embed_restrict_congr (Φ : Measure (X × ℝ)) (hB : MeasurableSet B)
    (hfg : ∀ x ∈ B, f x = g x) : (embed Φ f).restrict B = (embed Φ g).restrict B := by
  have hBu : MeasurableSet (B ×ˢ (univ : Set ℝ)) := hB.prod MeasurableSet.univ
  have hset : underGraph f ∩ B ×ˢ (univ : Set ℝ) = underGraph g ∩ B ×ˢ (univ : Set ℝ) := by
    ext p
    constructor
    · rintro ⟨⟨h0, h⟩, hp⟩
      exact ⟨⟨h0, by rwa [← hfg _ hp.1]⟩, hp⟩
    · rintro ⟨⟨h0, h⟩, hp⟩
      exact ⟨⟨h0, by rwa [hfg _ hp.1]⟩, hp⟩
  rw [embed_restrict Φ f hB, embed_restrict Φ g hB, embed, embed,
    Measure.restrict_restrict' hBu, Measure.restrict_restrict' hBu, hset]

open Classical in
/-- Adding a point `(x, z)` to `Φ` adds the point `x` to the embedded measure if `(x, z)` lies
under the graph, and changes nothing otherwise. -/
lemma embed_add_dirac (Φ : Measure (X × ℝ)) (hf : Measurable f) (x : X) (z : ℝ) :
    embed (Φ + Measure.dirac (x, z)) f =
      embed Φ f + if (x, z) ∈ underGraph f then Measure.dirac x else 0 := by
  rw [embed, embed, Measure.restrict_add, Measure.map_add _ _ measurable_fst,
    restrict_dirac' (measurableSet_underGraph hf)]
  split_ifs
  · rw [Measure.map_dirac' measurable_fst]
  · rw [Measure.map_zero]

lemma isCountingMeasure_embed (hΦ : IsCountingMeasure Φ) (f : X → ℝ≥0∞) :
    IsCountingMeasure (embed Φ f) :=
  (hΦ.restrict _).map _

instance sFinite_embed [SFinite Φ] (f : X → ℝ≥0∞) : SFinite (embed Φ f) := by
  unfold embed
  infer_instance

/-- The interval `{z | 0 ≤ z < a}`, `a ∈ [0, ∞]`, has Lebesgue measure `a`. -/
private lemma volume_restrict_Ici_setOf_ofReal_lt (a : ℝ≥0∞) :
    (volume.restrict (Ici (0 : ℝ))) {z : ℝ | 0 ≤ z ∧ ENNReal.ofReal z < a} = a := by
  have hsub : {z : ℝ | 0 ≤ z ∧ ENNReal.ofReal z < a} ⊆ Ici 0 := fun z hz => hz.1
  rw [Measure.restrict_eq_self _ hsub]
  rcases eq_or_ne a ∞ with rfl | ha
  · have h : {z : ℝ | 0 ≤ z ∧ ENNReal.ofReal z < ∞} = Ici 0 := by
      ext z
      simp
    rw [h, Real.volume_Ici]
  · have h : {z : ℝ | 0 ≤ z ∧ ENNReal.ofReal z < a} = Ico 0 a.toReal := by
      ext z
      simp only [mem_ofPred_eq, mem_Ico]
      exact and_congr_right fun hz => ENNReal.ofReal_lt_iff_lt_toReal hz ha
    rw [h, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal ha]

/-- The `μ ⊗ ℓ`-measure of the part of the region under the graph of `f` that lies over `B` is
`∫_B f dμ`, where `ℓ` is Lebesgue measure on `[0, ∞)`. -/
theorem prod_volume_inter_underGraph (μ : Measure X)
    -- LEAN-ONLY: `f` and `B` are measurable
    (hf : Measurable f) (hB : MeasurableSet B) :
    (μ.prod (volume.restrict (Ici (0 : ℝ)))) ((B ×ˢ univ) ∩ underGraph f) = ∫⁻ x in B, f x ∂μ := by
  have hBu : MeasurableSet (B ×ˢ (univ : Set ℝ)) := hB.prod MeasurableSet.univ
  rw [Measure.prod_apply (hBu.inter (measurableSet_underGraph hf)), ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B
  · have h : Prod.mk x ⁻¹' ((B ×ˢ (univ : Set ℝ)) ∩ underGraph f) =
        {z : ℝ | 0 ≤ z ∧ ENNReal.ofReal z < f x} := by
      ext z
      exact ⟨fun h => h.2, fun h => ⟨⟨hx, mem_univ _⟩, h⟩⟩
    rw [h, volume_restrict_Ici_setOf_ofReal_lt, indicator_of_mem hx]
  · have h : Prod.mk x ⁻¹' ((B ×ˢ (univ : Set ℝ)) ∩ underGraph f) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z h => hx h.1.1
    rw [h, measure_empty, indicator_of_notMem hx]

/-- The image under the projection of `μ ⊗ ℓ` restricted to the region under the graph of `f`
is the measure with density `f` with respect to `μ`. -/
theorem embed_prod_volume (μ : Measure X)
    -- LEAN-ONLY: `f` is measurable
    (hf : Measurable f) :
    embed (μ.prod (volume.restrict (Ici (0 : ℝ)))) f = μ.withDensity f := by
  refine Measure.ext fun B hB => ?_
  rw [embed_apply hB, prod_volume_inter_underGraph μ hf hB, withDensity_apply _ hB]

end Deterministic

section Poisson

variable {P : Measure Ω} {Φ : Ω → Measure (X × ℝ)} {μ : Measure X}

/-- **Embedding under a deterministic curve.** If `Φ` is a Poisson process on `X × ℝ₊` with
intensity measure `μ ⊗ ℓ`, the points of `Φ` under the graph of a measurable `f` form a Poisson
process on `X` with intensity measure `f · μ` (Brémaud §5.7, opening paragraph: a
non-homogeneous Poisson process is obtained by projecting the points of a homogeneous planar
one that lie under the curve; it is the case of a deterministic intensity in Theorem 5.7.3). -/
theorem isPoissonProcess_embed
    -- USER-INPUT: `Φ` is a Poisson process with intensity `μ ⊗ ℓ` on `X × [0, ∞)`; Br §5.7
    (hΦ : IsPoissonProcess Φ (μ.prod (volume.restrict (Ici (0 : ℝ)))) P) {f : X → ℝ≥0∞}
    -- USER-INPUT: the curve `f` is measurable; Br §5.7
    (hf : Measurable f) :
    IsPoissonProcess (fun ω => embed (Φ ω) f) (μ.withDensity f) P := by
  have h : IsPoissonProcess (fun ω => embed (Φ ω) f)
      (embed (μ.prod (volume.restrict (Ici (0 : ℝ)))) f) P :=
    (hΦ.restrict (measurableSet_underGraph hf)).map measurable_fst
  rwa [embed_prod_volume μ hf] at h

/-- The integrand `((x, z), Ψ) ↦ C(x, Ψ) 1{0 ≤ z < lam(x, Ψ)}` to which the Mecke equation is
applied in the proof of the smoothing formula for embedded processes. -/
private noncomputable def meckeIntegrand (lam C : X × Measure (X × ℝ) → ℝ≥0∞)
    (q : (X × ℝ) × Measure (X × ℝ)) : ℝ≥0∞ :=
  (underGraph fun x => lam (x, q.2)).indicator (fun p => C (p.1, q.2)) q.1

private lemma measurable_meckeIntegrand {lam C : X × Measure (X × ℝ) → ℝ≥0∞}
    (hlam : Measurable lam) (hC : Measurable C) : Measurable (meckeIntegrand lam C) := by
  have hproj : Measurable fun q : (X × ℝ) × Measure (X × ℝ) => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hz : Measurable fun q : (X × ℝ) × Measure (X × ℝ) => q.1.2 :=
    measurable_snd.comp measurable_fst
  have h1 : MeasurableSet {q : (X × ℝ) × Measure (X × ℝ) | (0 : ℝ) ≤ q.1.2} :=
    measurableSet_le measurable_const hz
  have h2 : MeasurableSet
      {q : (X × ℝ) × Measure (X × ℝ) | ENNReal.ofReal q.1.2 < lam (q.1.1, q.2)} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp hz) (hlam.comp hproj)
  exact (hC.comp hproj).indicator (h1.inter h2)

/-- The integrand is unchanged when the point at which it is evaluated is added to the
configuration. -/
private lemma meckeIntegrand_add_dirac {lam C : X × Measure (X × ℝ) → ℝ≥0∞}
    (hlam' : ∀ (x : X) (z : ℝ) (Ψ : Measure (X × ℝ)),
      lam (x, Ψ + Measure.dirac (x, z)) = lam (x, Ψ))
    (hC' : ∀ (x : X) (z : ℝ) (Ψ : Measure (X × ℝ)),
      C (x, Ψ + Measure.dirac (x, z)) = C (x, Ψ))
    (p : X × ℝ) (Ψ : Measure (X × ℝ)) :
    meckeIntegrand lam C (p, Ψ + Measure.dirac p) = meckeIntegrand lam C (p, Ψ) := by
  obtain ⟨x, z⟩ := p
  simp only [meckeIntegrand, indicator, mem_underGraph, hlam' x z Ψ, hC' x z Ψ]

/-- For a fixed configuration `Ψ`, the integral of the integrand against a measure `Λ` on
`X × ℝ` is the integral of `C(·, Ψ)` against the measure embedded under `lam(·, Ψ)`. -/
private lemma lintegral_meckeIntegrand {lam C : X × Measure (X × ℝ) → ℝ≥0∞}
    (hlam : Measurable lam) (hC : Measurable C) (Λ Ψ : Measure (X × ℝ)) :
    ∫⁻ p, meckeIntegrand lam C (p, Ψ) ∂Λ = ∫⁻ x, C (x, Ψ) ∂(embed Λ fun x => lam (x, Ψ)) := by
  have hl : Measurable fun x => lam (x, Ψ) := hlam.comp measurable_prodMk_right
  have hc : Measurable fun x => C (x, Ψ) := hC.comp measurable_prodMk_right
  rw [lintegral_embed hc, ← lintegral_indicator (measurableSet_underGraph hl)]
  rfl

/-- **Smoothing formula for embedded processes** (the direct imbedding theorem, Brémaud
Theorem 5.7.3, in the integrated form (5.3) to which its proof reduces it). Let `Φ` be a
Poisson process on `X × ℝ₊` with intensity measure `μ ⊗ ℓ`, and let `lam` and `C` be measurable
functionals of a point `x` and a configuration that are *non-anticipating*: unchanged when a
point with first coordinate `x` is added to the configuration. Then the process `N` of points
of `Φ` under the curve `x ↦ lam (x, Φ)` satisfies
`E ∫ C(x, Φ) N(dx) = E ∫ C(x, Φ) lam(x, Φ) μ(dx)`. -/
theorem IsPoissonProcess.lintegral_lintegral_embed
    -- USER-INPUT: `μ` is σ-finite (the book has Lebesgue measure on the line); Br Thm 5.7.3
    [SigmaFinite μ]
    -- USER-INPUT: `Φ` is a Poisson process with intensity `μ ⊗ ℓ` on `X × [0, ∞)`; Br Thm 5.7.3
    (hΦ : IsPoissonProcess Φ (μ.prod (volume.restrict (Ici (0 : ℝ)))) P)
    {lam C : X × Measure (X × ℝ) → ℝ≥0∞}
    -- USER-INPUT: the intensity and the integrand are measurable; Br Thm 5.7.3
    (hlam : Measurable lam) (hC : Measurable C)
    -- USER-INPUT: the intensity is non-anticipating (the book: predictable); Br Thm 5.7.3
    (hlam' : ∀ (x : X) (z : ℝ) (Ψ : Measure (X × ℝ)),
      lam (x, Ψ + Measure.dirac (x, z)) = lam (x, Ψ))
    -- USER-INPUT: the integrand is non-anticipating (the book: predictable); Br Thm 5.1.11
    (hC' : ∀ (x : X) (z : ℝ) (Ψ : Measure (X × ℝ)),
      C (x, Ψ + Measure.dirac (x, z)) = C (x, Ψ)) :
    ∫⁻ ω, ∫⁻ x, C (x, Φ ω) ∂(embed (Φ ω) (fun x => lam (x, Φ ω))) ∂P =
      ∫⁻ ω, ∫⁻ x, C (x, Φ ω) * lam (x, Φ ω) ∂μ ∂P := by
  have hP : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hF : Measurable (meckeIntegrand lam C) := measurable_meckeIntegrand hlam hC
  have hswap : Measurable (Function.uncurry fun (p : X × ℝ) (ω : Ω) =>
      meckeIntegrand lam C (p, Φ ω)) :=
    hF.comp (measurable_fst.prodMk (hΦ.measurable.comp measurable_snd))
  have hl : ∀ ω, Measurable fun x => lam (x, Φ ω) := fun ω => hlam.comp measurable_prodMk_right
  have hc : ∀ ω, Measurable fun x => C (x, Φ ω) := fun ω => hC.comp measurable_prodMk_right
  calc ∫⁻ ω, ∫⁻ x, C (x, Φ ω) ∂(embed (Φ ω) fun x => lam (x, Φ ω)) ∂P
      = ∫⁻ ω, ∫⁻ p, meckeIntegrand lam C (p, Φ ω) ∂(Φ ω) ∂P :=
        lintegral_congr fun ω => (lintegral_meckeIntegrand hlam hC (Φ ω) (Φ ω)).symm
    _ = ∫⁻ p, ∫⁻ ω, meckeIntegrand lam C (p, Φ ω + Measure.dirac p) ∂P
          ∂(μ.prod (volume.restrict (Ici (0 : ℝ)))) := hΦ.mecke hF
    _ = ∫⁻ p, ∫⁻ ω, meckeIntegrand lam C (p, Φ ω) ∂P
          ∂(μ.prod (volume.restrict (Ici (0 : ℝ)))) :=
        lintegral_congr fun p => lintegral_congr fun ω =>
          meckeIntegrand_add_dirac hlam' hC' p (Φ ω)
    _ = ∫⁻ ω, ∫⁻ p, meckeIntegrand lam C (p, Φ ω)
          ∂(μ.prod (volume.restrict (Ici (0 : ℝ)))) ∂P :=
        lintegral_lintegral_swap hswap.aemeasurable
    _ = ∫⁻ ω, ∫⁻ x, C (x, Φ ω) ∂(μ.withDensity fun x => lam (x, Φ ω)) ∂P :=
        lintegral_congr fun ω => by
          rw [lintegral_meckeIntegrand hlam hC _ (Φ ω), embed_prod_volume μ (hl ω)]
    _ = ∫⁻ ω, ∫⁻ x, C (x, Φ ω) * lam (x, Φ ω) ∂μ ∂P :=
        lintegral_congr fun ω => by
          rw [lintegral_withDensity_eq_lintegral_mul μ (hl ω) (hc ω)]
          refine lintegral_congr fun x => ?_
          rw [Pi.mul_apply, mul_comm]

end Poisson

end StatLean.TimeSeries.PointProcess
