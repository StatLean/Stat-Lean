import StatLean.TimeSeries.PointProcess.Poisson.Basic

/-!
# The Laplace functional of a Poisson process

**Last–Penrose Theorem 3.9.** A point process `η` on `X` is a Poisson process with intensity
measure `λ` if and only if its Laplace functional is
$$ L_\eta(u) \;=\; \exp\Bigl(-\int \bigl(1 - e^{-u(x)}\bigr)\,\lambda(dx)\Bigr),
   \qquad u : X \to [0,\infty] \text{ measurable}. $$

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §3.3, Theorem 3.9 and equation
(3.4). (`LP §3.3 Thm 3.9`.)

**Proof formalization notes.**
* The direct implication follows the book: simple functions with pairwise disjoint level sets,
  the Laplace transform (1.9) of the Poisson distribution (also for parameter `∞`), and
  monotone approximation.
* For the converse the book compares `η` with a Poisson process `η'` of intensity `λ`, whose
  existence (Theorem 3.6) requires `λ` to be s-finite. Here the converse is proved directly:
  applying (3.4) to simple functions shows that the vector of counts of pairwise disjoint sets
  has the Laplace transform of a product of Poisson laws, and the uniqueness theorem for the
  Laplace transform on `[0, ∞]^m` identifies its law. Consequently the theorem holds for an
  arbitrary intensity measure, not only an s-finite one.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 3: "Theorem 3.9 was
proved by Ryll-Nardzewski for homogeneous Poisson processes on the line and by Moyal in the
general case."
-/

open MeasureTheory ProbabilityTheory ENNReal Filter

open scoped ENNReal NNReal Topology

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}

/-! ### Simple functions with pairwise disjoint level sets -/

/-- Pointwise identity behind (3.4) for simple functions: on pairwise disjoint sets at most one
indicator is non-zero. -/
private lemma one_sub_expNeg_sum_indicator {ι : Type*} [Fintype ι] (c : ι → ℝ≥0∞)
    {B : ι → Set X} (hdisj : Pairwise (Function.onFun Disjoint B)) (x : X) :
    1 - expNeg (∑ i, c i * (B i).indicator 1 x) =
      ∑ i, (1 - expNeg (c i)) * (B i).indicator 1 x := by
  classical
  by_cases hx : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := hx
    have hj : ∀ j, j ≠ i → x ∉ B j := fun j hji hj => Set.disjoint_left.1 (hdisj hji) hj hi
    have h1 : ∀ d : ι → ℝ≥0∞, ∑ j, d j * (B j).indicator 1 x = d i := by
      intro d
      rw [Fintype.sum_eq_single i]
      · simp [hi]
      · intro j hji
        simp [hj j hji]
    rw [h1 c, h1 fun j => 1 - expNeg (c j)]
  · push Not at hx
    simp [hx]

/-- `∫ (1 - e^{-∑ cᵢ 1_{Bᵢ}}) dΛ = ∑ Λ(Bᵢ)(1 - e^{-cᵢ})` for pairwise disjoint `Bᵢ`. -/
private lemma lintegral_one_sub_expNeg_sum_indicator {ι : Type*} [Fintype ι] (Λ : Measure X)
    (c : ι → ℝ≥0∞) {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ∫⁻ x, (1 - expNeg (∑ i, c i * (B i).indicator 1 x)) ∂Λ =
      ∑ i, Λ (B i) * (1 - expNeg (c i)) := by
  simp_rw [one_sub_expNeg_sum_indicator c hdisj]
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hB i)), lintegral_indicator_one (hB i),
      mul_comm]
  · intro i _
    exact (measurable_one.indicator (hB i)).const_mul _

/-- The Laplace transform of a product of extended Poisson laws. -/
private lemma lintegral_expNeg_sum_pi_ePoisson {ι : Type*} [Fintype ι] (γ c : ι → ℝ≥0∞) :
    ∫⁻ x, expNeg (∑ i, c i * x i) ∂(Measure.pi fun i => ePoissonMeasure (γ i)) =
      expNeg (∑ i, γ i * (1 - expNeg (c i))) := by
  rw [lintegral_expNeg_sum_pi, expNeg_sum]
  exact Finset.prod_congr rfl fun i _ => lintegral_expNeg_mul_ePoissonMeasure _ _

/-- The joint Laplace transform of the counts of pairwise disjoint sets of a Poisson process. -/
private lemma lintegral_expNeg_sum_counts (hη : IsPoissonProcess η Λ P) {ι : Type*} [Fintype ι]
    (c : ι → ℝ≥0∞) {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ∫⁻ ω, expNeg (∑ i, c i * η ω (B i)) ∂P = expNeg (∑ i, Λ (B i) * (1 - expNeg (c i))) := by
  have hN : Measurable fun ω i => η ω (B i) :=
    measurable_pi_iff.mpr fun i => hη.isPointProcess.measurable_apply (hB i)
  have hf : Measurable fun x : ι → ℝ≥0∞ => expNeg (∑ i, c i * x i) := by fun_prop
  rw [← lintegral_map hf hN, hη.map_apply_eq_pi hB hdisj]
  exact lintegral_expNeg_sum_pi_ePoisson _ c

/-- Theorem 3.9, direct part, for simple functions with pairwise disjoint level sets. -/
private lemma laplaceFunctional_sum_indicator_eq (hη : IsPoissonProcess η Λ P) {ι : Type*}
    [Fintype ι] (c : ι → ℝ≥0∞) {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    laplaceFunctional η P (fun x => ∑ i, c i * (B i).indicator 1 x) =
      expNeg (∫⁻ x, (1 - expNeg (∑ i, c i * (B i).indicator 1 x)) ∂Λ) := by
  rw [laplaceFunctional_sum_indicator η P c hB, lintegral_expNeg_sum_counts hη c hB hdisj,
    lintegral_one_sub_expNeg_sum_indicator Λ c hB hdisj]

/-- Theorem 3.9, direct part, for simple functions. -/
private lemma laplaceFunctional_simpleFunc (hη : IsPoissonProcess η Λ P)
    (f : SimpleFunc X ℝ≥0∞) :
    laplaceFunctional η P f = expNeg (∫⁻ x, (1 - expNeg (f x)) ∂Λ) := by
  have hkey : ∀ x, f x = ∑ i : f.range, (i : ℝ≥0∞) * (f ⁻¹' {(i : ℝ≥0∞)}).indicator 1 x := by
    intro x
    rw [Fintype.sum_eq_single ⟨f x, f.mem_range_self x⟩]
    · simp
    · intro j hj
      have hne : f x ≠ (j : ℝ≥0∞) := fun h => hj (Subtype.ext h.symm)
      simp [hne]
  have h1 := laplaceFunctional_sum_indicator_eq hη (fun i : f.range => (i : ℝ≥0∞))
    (B := fun i : f.range => f ⁻¹' {(i : ℝ≥0∞)}) (fun i => f.measurableSet_preimage _)
    fun i j hij => (Set.disjoint_singleton.2 (Subtype.coe_injective.ne hij)).preimage f
  have hfun : (⇑f) = fun x => ∑ i : f.range, (i : ℝ≥0∞) * (f ⁻¹' {(i : ℝ≥0∞)}).indicator 1 x :=
    funext hkey
  rw [hfun]
  exact h1

/-- **Last–Penrose Theorem 3.9, direct part** (equation (3.4)): the Laplace functional of a
Poisson process with intensity measure `Λ` is `exp(-∫ (1 - e^{-u}) dΛ)`. -/
theorem IsPoissonProcess.laplaceFunctional_eq
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 3.9
    (hη : IsPoissonProcess η Λ P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Thm 3.9
    (hu : Measurable u) :
    laplaceFunctional η P u = expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Λ) := by
  have := hη.isProbabilityMeasure
  have hL := tendsto_laplaceFunctional_of_monotone (P := P) hη.measurable.aemeasurable
    (u := fun n => ⇑(SimpleFunc.eapprox u n)) (fun n => (SimpleFunc.eapprox u n).measurable)
    (fun m n hmn => SimpleFunc.monotone_eapprox u hmn)
  have hR : Tendsto (fun n => expNeg (∫⁻ x, (1 - expNeg (SimpleFunc.eapprox u n x)) ∂Λ)) atTop
      (𝓝 (expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Λ))) := by
    refine (continuous_expNeg.tendsto _).comp ?_
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_)
      (ae_of_all _ fun x m n hmn => ?_) (ae_of_all _ fun x => ?_)
    · exact (measurable_const.sub
        (measurable_expNeg.comp (SimpleFunc.eapprox u n).measurable)).aemeasurable
    · exact tsub_le_tsub_left (expNeg_antitone (SimpleFunc.monotone_eapprox u hmn x)) 1
    · exact ((ENNReal.continuous_sub_left one_ne_top).comp continuous_expNeg).tendsto _ |>.comp
        (SimpleFunc.tendsto_eapprox hu x)
  have hsup : (fun x => ⨆ n, SimpleFunc.eapprox u n x) = u :=
    funext (SimpleFunc.iSup_eapprox_apply hu)
  calc laplaceFunctional η P u
      = laplaceFunctional η P (fun x => ⨆ n, SimpleFunc.eapprox u n x) :=
        congrArg (laplaceFunctional η P) hsup.symm
    _ = _ := tendsto_nhds_unique hL
        (Tendsto.congr (fun n => (laplaceFunctional_simpleFunc hη _).symm) hR)

/-- **Last–Penrose Theorem 3.9, converse part**: a point process whose Laplace functional is
given by (3.4) is a Poisson process with intensity measure `Λ`. -/
theorem isPoissonProcess_of_laplaceFunctional
    -- USER-INPUT: `η` is a point process; LP Thm 3.9
    (hη : IsPointProcess η)
    -- USER-INPUT: the Laplace functional of `η` is given by (3.4); LP Thm 3.9
    (h : ∀ u : X → ℝ≥0∞, Measurable u →
      laplaceFunctional η P u = expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Λ)) :
    IsPoissonProcess η Λ P := by
  have h0 := h 0 measurable_zero
  rw [laplaceFunctional_zero] at h0
  simp only [Pi.zero_apply, expNeg_zero, tsub_self, lintegral_zero] at h0
  have : IsProbabilityMeasure P := ⟨h0⟩
  refine isPoissonProcess_of_map_apply_eq_pi hη fun m B hB hdisj => ?_
  have hN : Measurable fun ω (i : Fin m) => η ω (B i) :=
    measurable_pi_iff.mpr fun i => hη.measurable_apply (hB i)
  refine Measure.ext_of_lintegral_expNeg_sum fun c => ?_
  have hf : Measurable fun x : Fin m → ℝ≥0∞ => expNeg (∑ i, (c i : ℝ≥0∞) * x i) := by
    fun_prop
  have hu : Measurable fun x => ∑ i, (c i : ℝ≥0∞) * (B i).indicator 1 x :=
    Finset.measurable_sum _ fun i _ => (measurable_one.indicator (hB i)).const_mul _
  calc ∫⁻ x, expNeg (∑ i, (c i : ℝ≥0∞) * x i) ∂(P.map fun ω i => η ω (B i))
      = ∫⁻ ω, expNeg (∑ i, (c i : ℝ≥0∞) * η ω (B i)) ∂P := lintegral_map hf hN
    _ = laplaceFunctional η P (fun x => ∑ i, (c i : ℝ≥0∞) * (B i).indicator 1 x) :=
        (laplaceFunctional_sum_indicator η P _ hB).symm
    _ = expNeg (∑ i, Λ (B i) * (1 - expNeg (c i))) := by
        rw [h _ hu, lintegral_one_sub_expNeg_sum_indicator Λ _ hB hdisj]
    _ = ∫⁻ x, expNeg (∑ i, (c i : ℝ≥0∞) * x i)
          ∂(Measure.pi fun i => ePoissonMeasure (Λ (B i))) :=
        (lintegral_expNeg_sum_pi_ePoisson _ _).symm

/-- **Last–Penrose Theorem 3.9.** A point process `η` is a Poisson process with intensity
measure `Λ` if and only if `L_η(u) = exp(-∫ (1 - e^{-u}) dΛ)` for all measurable `u ≥ 0`. -/
theorem isPoissonProcess_iff_laplaceFunctional
    -- USER-INPUT: `η` is a point process; LP Thm 3.9
    (hη : IsPointProcess η) :
    IsPoissonProcess η Λ P ↔
      ∀ u : X → ℝ≥0∞, Measurable u →
        laplaceFunctional η P u = expNeg (∫⁻ x, (1 - expNeg (u x)) ∂Λ) := by
  exact ⟨fun h _ hu => h.laplaceFunctional_eq hu, isPoissonProcess_of_laplaceFunctional hη⟩

/-- The joint Laplace transform of the integrals `∫ u dη`, `∫ v dη` of a Poisson process:
`E[exp(-∫ u dη - ∫ v dη)] = exp(-∫ (1 - e^{-u-v}) dΛ)`. -/
lemma IsPoissonProcess.lintegral_expNeg_lintegral_add (hη : IsPoissonProcess η Λ P)
    {u v : X → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, expNeg (∫⁻ x, u x ∂(η ω) + ∫⁻ x, v x ∂(η ω)) ∂P =
      expNeg (∫⁻ x, (1 - expNeg (u x + v x)) ∂Λ) := by
  have h := hη.laplaceFunctional_eq (hu.add hv)
  simp only [laplaceFunctional, Pi.add_apply] at h
  refine (lintegral_congr fun ω => ?_).trans h
  rw [lintegral_add_left hu]

end StatLean.TimeSeries.PointProcess
