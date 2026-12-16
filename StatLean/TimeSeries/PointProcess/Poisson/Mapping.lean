import StatLean.TimeSeries.PointProcess.Poisson.LaplaceFunctional

/-!
# The mapping theorem and the restriction theorem

* **Last–Penrose Theorem 5.1 (mapping theorem).** If `η` is a point process on `X` with
  intensity measure `λ` and `T : X → Y` is measurable, then the image `T(η)` is a point process
  on `Y` with intensity measure `T(λ)`; if `η` is a Poisson process then so is `T(η)`.
* **Last–Penrose Theorem 5.2 (restriction theorem).** If `η` is a Poisson process with
  intensity measure `λ` and `C₁, C₂, …` are pairwise disjoint measurable sets, then the
  restrictions `η_{C₁}, η_{C₂}, …` are independent Poisson processes with intensity measures
  `λ_{C₁}, λ_{C₂}, …`.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §5.1, Theorems 5.1 and 5.2.
(`LP §5.1 Thm 5.1, Thm 5.2`.)

**Proof formalization notes.**
* The point-process and intensity parts of the mapping theorem are `IsPointProcess.map` and
  `intensity_map`.
* The book proves the restriction theorem from the existence theorem, the superposition
  theorem and uniqueness in distribution, which requires an s-finite intensity measure. Here
  it is a consequence of the Laplace functional: for pairwise disjoint `Cᵢ`,
  `E[exp(-∑ᵢ ∫ uᵢ dη_{Cᵢ})] = L_η(∑ᵢ uᵢ 1_{Cᵢ}) = ∏ᵢ exp(-∫_{Cᵢ} (1 - e^{-uᵢ}) dλ)`, and a
  factorising joint Laplace functional characterises independence
  (`iIndepFun_iff_laplaceFunctional_sum`). No assumption on the intensity measure is needed,
  and the family of sets may be indexed by any type.
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {mY : MeasurableSpace Y} {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}

/-- **Mapping theorem** (Last–Penrose Theorem 5.1), first part: the image of a point process
`η` with intensity measure `λ` under a measurable map `T` is a point process with intensity
measure `T(λ)`. -/
theorem IsPointProcess.map_intensity
    -- USER-INPUT: `η` is a point process; LP Thm 5.1
    (hη : IsPointProcess η) (P : Measure Ω) {T : X → Y}
    -- USER-INPUT: `T` is measurable; LP Thm 5.1
    (hT : Measurable T) :
    IsPointProcess (fun ω => (η ω).map T) ∧
      intensity (fun ω => (η ω).map T) P = (intensity η P).map T := by
  exact ⟨hη.map hT, intensity_map hη.measurable.aemeasurable hT⟩

/-- **Mapping theorem** (Last–Penrose Theorem 5.1): the image of a Poisson process with
intensity measure `Λ` under a measurable map `T` is a Poisson process with intensity measure
`T(Λ)`. -/
theorem IsPoissonProcess.map
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 5.1
    (hη : IsPoissonProcess η Λ P) {T : X → Y}
    -- USER-INPUT: `T` is measurable; LP Thm 5.1
    (hT : Measurable T) :
    IsPoissonProcess (fun ω => (η ω).map T) (Λ.map T) P := by
  refine ⟨hη.isPointProcess.map hT, fun B hB => ?_, fun m B hB hdisj => ?_⟩
  · simp only [Measure.map_apply hT hB]
    exact hη.hasLaw_apply _ (hT hB)
  · have heq : (fun i ω => (η ω).map T (B i)) = fun i ω => η ω (T ⁻¹' B i) := by
      funext i ω
      exact Measure.map_apply hT (hB i)
    change iIndepFun (fun i ω => (η ω).map T (B i)) P
    rw [heq]
    exact hη.isCompletelyIndependent m (fun i => T ⁻¹' B i) (fun i => hT (hB i))
      fun i j hij => Disjoint.preimage T (hdisj hij)

/-- The restriction of a Poisson process with intensity measure `Λ` to a measurable set `B` is
a Poisson process with intensity measure `Λ.restrict B` (Last–Penrose Theorem 5.2). -/
theorem IsPoissonProcess.restrict
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 5.2
    (hη : IsPoissonProcess η Λ P) {B : Set X} (hB : MeasurableSet B) :
    IsPoissonProcess (fun ω => (η ω).restrict B) (Λ.restrict B) P := by
  refine ⟨hη.isPointProcess.restrict hB, fun A hA => ?_, fun m A hA hdisj => ?_⟩
  · simp only [Measure.restrict_apply hA]
    exact hη.hasLaw_apply _ (hA.inter hB)
  · have heq : (fun i ω => (η ω).restrict B (A i)) = fun i ω => η ω (A i ∩ B) := by
      funext i ω
      exact Measure.restrict_apply (hA i)
    change iIndepFun (fun i ω => (η ω).restrict B (A i)) P
    rw [heq]
    exact hη.isCompletelyIndependent m (fun i => A i ∩ B) (fun i => (hA i).inter hB)
      fun i j hij => Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hdisj hij)

/-- For pairwise disjoint sets, a function vanishing at `0` commutes with the sum of the
indicators: at a given point at most one term of the sum is non-zero. -/
private lemma apply_sum_indicator {ι : Type*} {C : ι → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint C)) (s : Finset ι) (u : ι → X → ℝ≥0∞)
    (F : ℝ≥0∞ → ℝ≥0∞) (hF : F 0 = 0) (x : X) :
    F (∑ i ∈ s, (C i).indicator (u i) x) =
      ∑ i ∈ s, (C i).indicator (fun y => F (u i y)) x := by
  classical
  by_cases h : ∃ j ∈ s, x ∈ C j
  · obtain ⟨j, hj, hxj⟩ := h
    have hother : ∀ i ∈ s, i ≠ j → x ∉ C i := fun i _ hij hxi =>
      Set.disjoint_left.1 (hdisj hij) hxi hxj
    rw [Finset.sum_eq_single_of_mem (f := fun i => (C i).indicator (u i) x) j hj
        fun i hi hij => Set.indicator_of_notMem (hother i hi hij) _,
      Finset.sum_eq_single_of_mem (f := fun i => (C i).indicator (fun y => F (u i y)) x) j hj
        fun i hi hij => Set.indicator_of_notMem (hother i hi hij) _,
      Set.indicator_of_mem hxj, Set.indicator_of_mem hxj]
  · simp only [not_exists, not_and] at h
    rw [Finset.sum_eq_zero (f := fun i => (C i).indicator (u i) x)
        fun i hi => Set.indicator_of_notMem (h i hi) _,
      Finset.sum_eq_zero (f := fun i => (C i).indicator (fun y => F (u i y)) x)
        fun i hi => Set.indicator_of_notMem (h i hi) _, hF]

/-- The joint Laplace functional of the restrictions of a Poisson process to pairwise disjoint
sets factorises. -/
lemma IsPoissonProcess.lintegral_expNeg_sum_lintegral_restrict {ι : Type*}
    (hη : IsPoissonProcess η Λ P) {C : ι → Set X} (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C)) (s : Finset ι) {u : ι → X → ℝ≥0∞}
    (hu : ∀ i, Measurable (u i)) :
    ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u i x ∂((η ω).restrict (C i))) ∂P =
      ∏ i ∈ s, laplaceFunctional (fun ω => (η ω).restrict (C i)) P (u i) := by
  classical
  have hw : Measurable fun x => ∑ i ∈ s, (C i).indicator (u i) x :=
    Finset.measurable_sum s fun i _ => (hu i).indicator (hC i)
  have hleft : ∀ ω, ∑ i ∈ s, ∫⁻ x, u i x ∂((η ω).restrict (C i)) =
      ∫⁻ x, ∑ i ∈ s, (C i).indicator (u i) x ∂(η ω) := by
    intro ω
    rw [lintegral_finsetSum s (f := fun i x => (C i).indicator (u i) x)
      fun i _ => (hu i).indicator (hC i)]
    exact Finset.sum_congr rfl fun i _ => (lintegral_indicator (hC i) _).symm
  have hright : ∀ x, 1 - expNeg (∑ i ∈ s, (C i).indicator (u i) x) =
      ∑ i ∈ s, (C i).indicator (fun y => 1 - expNeg (u i y)) x :=
    apply_sum_indicator hdisj s u (fun t => 1 - expNeg t) (by simp [expNeg_zero])
  calc ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u i x ∂((η ω).restrict (C i))) ∂P
      = laplaceFunctional η P (fun x => ∑ i ∈ s, (C i).indicator (u i) x) := by
        unfold laplaceFunctional
        exact lintegral_congr fun ω => by rw [hleft ω]
    _ = expNeg (∫⁻ x, (1 - expNeg (∑ i ∈ s, (C i).indicator (u i) x)) ∂Λ) :=
        hη.laplaceFunctional_eq hw
    _ = expNeg (∑ i ∈ s, ∫⁻ x, (1 - expNeg (u i x)) ∂(Λ.restrict (C i))) := by
        rw [lintegral_congr hright,
          lintegral_finsetSum s (f := fun i x => (C i).indicator (fun y => 1 - expNeg (u i y)) x)
            fun i _ => (measurable_const.sub (measurable_expNeg.comp (hu i))).indicator (hC i)]
        congr 1
        exact Finset.sum_congr rfl fun i _ => lintegral_indicator (hC i) _
    _ = ∏ i ∈ s, laplaceFunctional (fun ω => (η ω).restrict (C i)) P (u i) := by
        rw [expNeg_sum]
        exact Finset.prod_congr rfl fun i _ =>
          ((hη.restrict (hC i)).laplaceFunctional_eq (hu i)).symm

/-- **Restriction theorem** (Last–Penrose Theorem 5.2): the restrictions of a Poisson process
to pairwise disjoint measurable sets are independent. Together with
`IsPoissonProcess.restrict` this says that they are independent Poisson processes with
intensity measures `Λ.restrict (C i)`. -/
theorem IsPoissonProcess.iIndepFun_restrict {ι : Type*}
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 5.2
    (hη : IsPoissonProcess η Λ P) {C : ι → Set X} (hC : ∀ i, MeasurableSet (C i))
    -- USER-INPUT: the sets `C i` are pairwise disjoint; LP Thm 5.2
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun i ω => (η ω).restrict (C i)) P := by
  have hP := hη.isProbabilityMeasure
  rw [iIndepFun_iff_laplaceFunctional_sum fun i => (hη.isPointProcess.restrict (hC i)).measurable]
  intro s u hu
  exact hη.lintegral_expNeg_sum_lintegral_restrict hC hdisj s hu

/-- The restrictions of a Poisson process to two disjoint measurable sets are independent. -/
theorem IsPoissonProcess.indepFun_restrict
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 5.2
    (hη : IsPoissonProcess η Λ P) {B C : Set X}
    -- USER-INPUT: `B` and `C` are disjoint measurable sets; LP Thm 5.2
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hdisj : Disjoint B C) :
    IndepFun (fun ω => (η ω).restrict B) (fun ω => (η ω).restrict C) P := by
  have hd : Pairwise (Function.onFun Disjoint fun b : Bool => cond b B C) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hdisj.symm
    · exact hdisj
    · exact absurd rfl hij
  have hm : ∀ b : Bool, MeasurableSet (cond b B C) := fun b => by
    cases b
    exacts [hC, hB]
  exact (hη.iIndepFun_restrict hm hd).indepFun (i := true) (j := false) (by decide)

/-- The restrictions of a Poisson process to a measurable set and to its complement are
independent Poisson processes whose sum is the original process. -/
theorem IsPoissonProcess.indepFun_restrict_compl
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Thm 5.2
    (hη : IsPoissonProcess η Λ P) {B : Set X}
    -- USER-INPUT: `B` is measurable; LP Thm 5.2
    (hB : MeasurableSet B) :
    IndepFun (fun ω => (η ω).restrict B) (fun ω => (η ω).restrict Bᶜ) P := by
  exact hη.indepFun_restrict hB hB.compl disjoint_compl_right

end StatLean.TimeSeries.PointProcess
