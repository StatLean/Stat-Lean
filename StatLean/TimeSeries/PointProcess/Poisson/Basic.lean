import StatLean.TimeSeries.PointProcess.LaplaceFunctional

/-!
# Poisson processes: first properties and uniqueness in distribution

Let `η` be a Poisson process on `X` with intensity measure `Λ`. This file records the
immediate consequences of Definition 3.1 — the intensity measure of `η` is `Λ`, the void
probabilities are `P(η(B) = 0) = e^{-Λ(B)}`, the count of a set of infinite intensity is
almost surely infinite, the counts of pairwise disjoint sets have a product of Poisson laws —
and **Last–Penrose Proposition 3.2**: two Poisson processes with the same intensity measure
have the same distribution. Conversely a point process with the distribution of a Poisson
process is a Poisson process.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §3.1, Definition 3.1 and
Proposition 3.2. (`LP §3.1 Def 3.1, Prop 3.2`.)

**Proof formalization notes.**
* None of the results of this file needs the intensity measure to be s-finite.
* Uniqueness in distribution follows from Proposition 2.10 (ii) ⇒ (i)
  (`map_eq_map_iff_forall_disjoint`): for pairwise disjoint sets the joint law of the counts of
  a Poisson process is the product of the Poisson laws.
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal Nat

namespace StatLean.TimeSeries.PointProcess

variable {Ω Ω' X : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mX : MeasurableSpace X} {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}
  {η' : Ω' → Measure X} {P' : Measure Ω'}

/-- The measure underlying a Poisson process is a probability measure. -/
lemma IsPoissonProcess.isProbabilityMeasure (hη : IsPoissonProcess η Λ P) :
    IsProbabilityMeasure P := by
  exact (hη.hasLaw_apply ∅ MeasurableSet.empty).isProbabilityMeasure

lemma IsPoissonProcess.measurable (hη : IsPoissonProcess η Λ P) : Measurable η := by
  exact hη.isPointProcess.measurable

/-- The intensity measure (Definition 2.5) of a Poisson process with intensity measure `Λ`
(Definition 3.1) is `Λ`: the two definitions are consistent (Last–Penrose §3.1). -/
theorem IsPoissonProcess.intensity_eq
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) : intensity η P = Λ := by
  ext B hB
  rw [hη.isPointProcess.intensity_apply P hB]
  exact ((hη.hasLaw_apply B hB).lintegral_comp (f := fun t => t) aemeasurable_id).trans
    (lintegral_id_ePoissonMeasure _)

/-- The mean number of points of a Poisson process in `B` is `Λ(B)`. -/
lemma IsPoissonProcess.lintegral_apply (hη : IsPoissonProcess η Λ P) {B : Set X}
    (hB : MeasurableSet B) : ∫⁻ ω, η ω B ∂P = Λ B := by
  exact ((hη.hasLaw_apply B hB).lintegral_comp (f := fun t => t) aemeasurable_id).trans
    (lintegral_id_ePoissonMeasure _)

/-- The **void probabilities** of a Poisson process: `P(η(B) = 0) = e^{-Λ(B)}`. -/
theorem IsPoissonProcess.measure_apply_eq_zero
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {B : Set X} (hB : MeasurableSet B) :
    P {ω | η ω B = 0} = expNeg (Λ B) := by
  exact ((hη.hasLaw_apply B hB).measure_eq (p := fun t => t = 0)
    (measurableSet_singleton 0)).trans (ePoissonMeasure_singleton_zero _)

/-- The Poisson probabilities of the counts: `P(η(B) = k) = e^{-Λ(B)} Λ(B)^k / k!` when
`Λ(B) < ∞` (Last–Penrose Definition 3.1 (i)). -/
theorem IsPoissonProcess.measure_apply_eq_natCast
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {B : Set X} (hB : MeasurableSet B)
    -- USER-INPUT: `Λ(B) < ∞`; LP (1.4)
    (hΛB : Λ B ≠ ∞) (k : ℕ) :
    P {ω | η ω B = k} = ENNReal.ofReal (Real.exp (-(Λ B).toReal) * (Λ B).toReal ^ k / k !) := by
  exact ((hη.hasLaw_apply B hB).measure_eq (p := fun t => t = (k : ℝ≥0∞))
    (measurableSet_singleton _)).trans (ePoissonMeasure_singleton_natCast hΛB k)

/-- A set of infinite intensity almost surely contains infinitely many points. -/
lemma IsPoissonProcess.ae_apply_eq_top (hη : IsPoissonProcess η Λ P) {B : Set X}
    (hB : MeasurableSet B) (hΛB : Λ B = ∞) : ∀ᵐ ω ∂P, η ω B = ∞ := by
  refine ((hη.hasLaw_apply B hB).ae_iff (p := fun t => t = ∞)
    (measurableSet_setOfPred.1 (measurableSet_singleton ∞))).2 ?_
  rw [hΛB, ePoissonMeasure_top]
  exact (ae_dirac_iff (measurableSet_singleton ∞)).2 rfl

/-- A set of finite intensity almost surely contains finitely many points. -/
lemma IsPoissonProcess.ae_apply_lt_top (hη : IsPoissonProcess η Λ P) {B : Set X}
    (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞) : ∀ᵐ ω ∂P, η ω B < ∞ := by
  exact ((hη.hasLaw_apply B hB).ae_iff (p := fun t => t < ∞)
    (measurableSet_setOfPred.1 measurableSet_Iio)).2 (ae_ePoissonMeasure_lt_top hΛB)

/-- A set of zero intensity almost surely contains no point; in particular a Poisson process
with zero intensity measure is almost surely the zero measure (Last–Penrose §3.1). -/
lemma IsPoissonProcess.ae_apply_eq_zero (hη : IsPoissonProcess η Λ P) {B : Set X}
    (hB : MeasurableSet B) (hΛB : Λ B = 0) : ∀ᵐ ω ∂P, η ω B = 0 := by
  refine ((hη.hasLaw_apply B hB).ae_iff (p := fun t => t = 0)
    (measurableSet_setOfPred.1 (measurableSet_singleton 0))).2 ?_
  rw [hΛB, ePoissonMeasure_zero]
  exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl

/-- For pairwise disjoint measurable sets, the vector of counts of a Poisson process has the
product of the Poisson laws as its distribution. -/
theorem IsPoissonProcess.map_apply_eq_pi
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P) {ι : Type*} [Fintype ι] {B : ι → Set X}
    -- USER-INPUT: the sets are measurable; LP Def 3.1
    (hB : ∀ i, MeasurableSet (B i))
    -- USER-INPUT: the sets are pairwise disjoint; LP Def 3.1 (ii)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    P.map (fun ω i => η ω (B i)) = Measure.pi fun i => ePoissonMeasure (Λ (B i)) := by
  let e := Fintype.equivFin ι
  have hind : iIndepFun (fun j ω => η ω (B (e.symm j))) P :=
    hη.isCompletelyIndependent _ (fun j => B (e.symm j)) (fun j => hB _)
      fun i j hij => hdisj (e.symm.injective.ne hij)
  have hind' : iIndepFun (fun i ω => η ω (B i)) P := by
    simpa only [Equiv.symm_apply_apply] using hind.precomp e.injective
  exact (hind'.hasLaw_pi fun i => hη.hasLaw_apply (B i) (hB i)).map_eq

/-- A point process whose counts on pairwise disjoint measurable sets have the product of the
Poisson laws as joint distribution is a Poisson process. -/
theorem isPoissonProcess_of_map_apply_eq_pi
    -- USER-INPUT: `η` is a point process; LP Def 3.1
    (hη : IsPointProcess η)
    -- USER-INPUT: Poisson counts, independent over disjoint sets; LP Def 3.1 (i)-(ii)
    (h : ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
      Pairwise (Function.onFun Disjoint B) →
      P.map (fun ω i => η ω (B i)) = Measure.pi fun i => ePoissonMeasure (Λ (B i))) :
    IsPoissonProcess η Λ P := by
  have hlaw : ∀ B₀ : Set X, MeasurableSet B₀ →
      HasLaw (fun ω => η ω B₀) (ePoissonMeasure (Λ B₀)) P := by
    intro B₀ hB₀
    refine ⟨(hη.measurable_apply hB₀).aemeasurable, ?_⟩
    have h1 := h 1 (fun _ => B₀) (fun _ => hB₀) fun i j hij => absurd (Subsingleton.elim i j) hij
    have hm : Measurable fun ω (_ : Fin 1) => η ω B₀ :=
      measurable_pi_iff.mpr fun _ => hη.measurable_apply hB₀
    calc P.map (fun ω => η ω B₀)
        = (P.map fun ω (_ : Fin 1) => η ω B₀).map (Function.eval 0) := by
          rw [Measure.map_map (measurable_pi_apply 0) hm]
          rfl
      _ = ePoissonMeasure (Λ B₀) := by
          rw [h1, (measurePreserving_eval (fun _ : Fin 1 => ePoissonMeasure (Λ B₀)) 0).map_eq]
  have : IsProbabilityMeasure P := (hlaw ∅ MeasurableSet.empty).isProbabilityMeasure
  refine ⟨hη, hlaw, fun m B hB hdisj => ?_⟩
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hη.measurable_apply (hB i)).aemeasurable)).2 ((h m B hB hdisj).trans ?_)
  exact congrArg Measure.pi (funext fun i => (hlaw (B i) (hB i)).map_eq.symm)

/-- **Last–Penrose Proposition 3.2.** Two Poisson processes with the same intensity measure
have the same distribution. -/
theorem IsPoissonProcess.map_eq_map
    -- USER-INPUT: `η` and `η'` are Poisson processes with the same intensity measure; LP Prop 3.2
    (hη : IsPoissonProcess η Λ P) (hη' : IsPoissonProcess η' Λ P') :
    P.map η = P'.map η' := by
  have := hη.isProbabilityMeasure
  have := hη'.isProbabilityMeasure
  exact (map_eq_map_iff_forall_disjoint hη.measurable hη'.measurable).2
    fun m B hB hdisj => (hη.map_apply_eq_pi hB hdisj).trans (hη'.map_apply_eq_pi hB hdisj).symm

/-- A point process with the distribution of a Poisson process is a Poisson process with the
same intensity measure. -/
theorem IsPoissonProcess.of_map_eq
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Def 3.1
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: the second process is a point process with the law of `η`; LP Prop 3.2
    (hη' : IsPointProcess η') (h : P'.map η' = P.map η) : IsPoissonProcess η' Λ P' := by
  refine isPoissonProcess_of_map_apply_eq_pi hη' fun m B hB hdisj => ?_
  have hev : Measurable fun (μ : Measure X) (i : Fin m) => μ (B i) :=
    measurable_pi_iff.mpr fun i => Measure.measurable_coe (hB i)
  calc P'.map (fun ω i => η' ω (B i))
      = (P'.map η').map (fun (μ : Measure X) (i : Fin m) => μ (B i)) :=
        (Measure.map_map hev hη'.measurable).symm
    _ = (P.map η).map (fun (μ : Measure X) (i : Fin m) => μ (B i)) := by rw [h]
    _ = P.map (fun ω i => η ω (B i)) := Measure.map_map hev hη.measurable
    _ = _ := hη.map_apply_eq_pi hB hdisj

/-- A point process that is almost surely equal to a Poisson process is a Poisson process. -/
lemma IsPoissonProcess.congr {ξ : Ω → Measure X} (hη : IsPoissonProcess η Λ P)
    (hξ : IsPointProcess ξ) (h : ∀ᵐ ω ∂P, η ω = ξ ω) : IsPoissonProcess ξ Λ P := by
  exact hη.of_map_eq hξ (Measure.map_congr h).symm

/-- The intensity measure of a Poisson process is determined by the process. -/
lemma IsPoissonProcess.intensity_unique {Λ' : Measure X} (hη : IsPoissonProcess η Λ P)
    (hη' : IsPoissonProcess η Λ' P) : Λ = Λ' := by
  exact hη.intensity_eq.symm.trans hη'.intensity_eq

end StatLean.TimeSeries.PointProcess
