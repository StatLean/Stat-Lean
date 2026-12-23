import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalProbability
import StatLean.TimeSeries.PointProcess.Poisson.Superposition
import StatLean.TimeSeries.PointProcess.Poisson.MixedBinomial

/-!
# Existence of Poisson processes

**Last–Penrose Theorem 3.6 (existence theorem).** For every s-finite measure `λ` on a
measurable space `X` there exists a Poisson process on `X` with intensity measure `λ`.

The construction is explicit. If `0 < λ(X) < ∞`, a mixed binomial process with mixing
distribution `Po(λ(X))` and sampling distribution `λ / λ(X)` is a Poisson process with
intensity measure `λ` (Proposition 3.5). In general `λ = ∑ᵢ λᵢ` with finite measures `λᵢ`, and
the sum of independent Poisson processes with intensity measures `λᵢ`, realised on a product
space, is a Poisson process with intensity measure `λ` by the superposition theorem. The file
also contains

* **Corollary 3.7**: the Poisson process can be chosen proper, `η = ∑_{n < κ} δ_{X_n}`;
* **Proposition 3.8**: a Poisson process with `0 < λ(X) < ∞` has the distribution of a mixed
  binomial process, and conditionally on `η(X) = m` it is a binomial process with sample size
  `m` and sampling distribution `λ / λ(X)`.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §3.2, Theorem 3.6, Corollary 3.7 and
Proposition 3.8. (`LP §3.2 Thm 3.6, Cor 3.7, Prop 3.8`.)

**Proof formalization notes.**
* The probability space is a countable product built with `MeasureTheory.Measure.infinitePi`;
  it lives in the same universe as `X`.
* Corollary 3.7 needs `X` to be nonempty: a sequence of random elements of an empty space does
  not exist. The book leaves "the details to the reader"; here the measurable re-enumeration
  of the points of the countably many mixed binomial processes is `IsProper.sum`.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 3: "The construction of
Poisson processes as an infinite sum of independent mixed binomial processes (implicit in
Wiener's work), as well as Theorem 3.9, is due to Moyal"; "the conditional binomial property in
Proposition 3.8 (again implicit in Wiener's work) was derived by Feller in the case of a
homogeneous Poisson process on the line; see also Ryll-Nardzewski."
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

universe u

namespace StatLean.TimeSeries.PointProcess

variable {X : Type u} {mX : MeasurableSpace X}

/-- A product of Dirac masses at `0` is the Dirac mass at the zero vector. -/
private lemma pi_dirac_zero {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι => Measure.dirac (0 : ℝ≥0∞)) = Measure.dirac (fun _ => 0) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ≥0∞) ∈ s i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 h), Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ => by rw [Set.indicator_of_mem (h i), Pi.one_apply]).symm
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [Set.indicator_of_notMem (fun hm => hi (Set.mem_univ_pi.1 hm i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- The zero process is a Poisson process with intensity measure `0`. -/
private lemma isPoissonProcess_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : IsPoissonProcess (fun _ : Ω => (0 : Measure X)) 0 P := by
  refine isPoissonProcess_of_map_apply_eq_pi isPointProcess_zero fun m B _ _ => ?_
  simp only [Measure.coe_zero, Pi.zero_apply, ePoissonMeasure_zero]
  rw [Measure.map_const, measure_univ, one_smul]
  exact pi_dirac_zero.symm

private lemma isProbabilityMeasure_inv_smul {Λ : Measure X} (hΛ0 : Λ Set.univ ≠ 0)
    (hΛ : Λ Set.univ ≠ ∞) : IsProbabilityMeasure ((Λ Set.univ)⁻¹ • Λ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hΛ0 hΛ]⟩

private lemma coe_toNNReal_smul_inv_smul {Λ : Measure X} (hΛ0 : Λ Set.univ ≠ 0)
    (hΛ : Λ Set.univ ≠ ∞) : ((Λ Set.univ).toNNReal : ℝ≥0∞) • ((Λ Set.univ)⁻¹ • Λ) = Λ := by
  rw [ENNReal.coe_toNNReal hΛ, smul_smul, ENNReal.mul_inv_cancel hΛ0 hΛ, one_smul]

/-- Independent copies: a Poisson process on the `i`-th factor of a countable product of
probability spaces, viewed on the product space, is still a Poisson process. -/
private lemma isPoissonProcess_comp_eval {ι : Type*} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {η : ∀ i, Ω i → Measure X} {Λ : ι → Measure X} (hη : ∀ i, IsPoissonProcess (η i) (Λ i) (P i))
    (i : ι) :
    IsPoissonProcess (fun ω : (∀ i, Ω i) => η i (ω i)) (Λ i) (Measure.infinitePi P) := by
  refine (hη i).of_map_eq ((hη i).isPointProcess.comp (measurable_pi_apply i)) ?_
  change (Measure.infinitePi P).map (η i ∘ fun ω : (∀ i, Ω i) => ω i) = _
  rw [← Measure.map_map (hη i).measurable (measurable_pi_apply i), Measure.infinitePi_map_eval]

/-- Mixed binomial processes exist: for probability measures `V` on `ℕ` and `Q` on `X` there
is a probability space carrying `κ ∼ V` and an independent i.i.d. sequence `x n ∼ Q`
(Last–Penrose Definition 3.4). -/
theorem exists_isMixedBinomial
    -- USER-INPUT: the mixing distribution `V` is a probability measure on `ℕ`; LP Def 3.4
    (V : Measure ℕ) [IsProbabilityMeasure V]
    -- USER-INPUT: the sampling distribution `Q` is a probability measure on `X`; LP Def 3.4
    (Q : Measure X) [IsProbabilityMeasure Q] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (κ : Ω → ℕ) (x : ℕ → Ω → X),
      IsProbabilityMeasure P ∧ IsMixedBinomial κ x V Q P := by
  refine ⟨ℕ × (ℕ → X), inferInstance, V.prod (Measure.infinitePi fun _ : ℕ => Q), Prod.fst,
    fun n ω => ω.2 n, inferInstance, ?_⟩
  have hsnd : (V.prod (Measure.infinitePi fun _ : ℕ => Q)).map Prod.snd =
      Measure.infinitePi fun _ : ℕ => Q := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hx : ∀ n, Measurable fun ω : ℕ × (ℕ → X) => ω.2 n :=
    fun n => (measurable_pi_apply n).comp measurable_snd
  have hlaw : ∀ n, (V.prod (Measure.infinitePi fun _ : ℕ => Q)).map
      (fun ω : ℕ × (ℕ → X) => ω.2 n) = Q := by
    intro n
    change (V.prod (Measure.infinitePi fun _ : ℕ => Q)).map
      ((fun y : ℕ → X => y n) ∘ Prod.snd) = Q
    rw [← Measure.map_map (measurable_pi_apply n) measurable_snd, hsnd]
    exact Measure.infinitePi_map_eval _ n
  refine ⟨measurable_fst, hx, ⟨measurable_fst.aemeasurable, ?_⟩,
    fun n => ⟨(hx n).aemeasurable, hlaw n⟩, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · refine (iIndepFun_iff_map_fun_eq_infinitePi_map hx).2 ?_
    exact hsnd.trans (congrArg Measure.infinitePi (funext hlaw).symm)
  · refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      (measurable_pi_iff.2 hx).aemeasurable).2 ?_
    change (V.prod (Measure.infinitePi fun _ : ℕ => Q)).map id =
      ((V.prod (Measure.infinitePi fun _ : ℕ => Q)).map Prod.fst).prod
        ((V.prod (Measure.infinitePi fun _ : ℕ => Q)).map Prod.snd)
    rw [Measure.map_id, hsnd, Measure.map_fst_prod, measure_univ, one_smul]

/-- A Poisson process with intensity measure `Λ`, `0 < Λ(X) < ∞`, realised as a mixed binomial
process (Proposition 3.5). -/
private lemma exists_mixedBinomial_isPoissonProcess {Λ : Measure X} (hΛ0 : Λ Set.univ ≠ 0)
    (hΛ : Λ Set.univ ≠ ∞) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (κ : Ω → ℕ) (x : ℕ → Ω → X),
      Measurable κ ∧ (∀ n, Measurable (x n)) ∧ IsPoissonProcess (mixedBinomial κ x) Λ P := by
  have := isProbabilityMeasure_inv_smul hΛ0 hΛ
  obtain ⟨Ω, mΩ, P, κ, x, -, h⟩ :=
    exists_isMixedBinomial (poissonMeasure (Λ Set.univ).toNNReal) ((Λ Set.univ)⁻¹ • Λ)
  refine ⟨Ω, mΩ, P, κ, x, h.measurable_count, h.measurable_point, ?_⟩
  have hP := h.isPoissonProcess
  rwa [coe_toNNReal_smul_inv_smul hΛ0 hΛ] at hP

/-- A Poisson process with a finite intensity measure, realised as a mixed binomial process (for
the zero measure, with no points at all). -/
private lemma exists_mixedBinomial_of_isFiniteMeasure [Nonempty X] (Λ : Measure X)
    [IsFiniteMeasure Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (κ : Ω → ℕ) (x : ℕ → Ω → X),
      Measurable κ ∧ (∀ n, Measurable (x n)) ∧ IsPoissonProcess (mixedBinomial κ x) Λ P := by
  by_cases h0 : Λ Set.univ = 0
  · obtain rfl := Measure.measure_univ_eq_zero.1 h0
    refine ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, fun _ => 0,
      fun _ _ => Classical.arbitrary X, measurable_const, fun _ => measurable_const, ?_⟩
    have hz : mixedBinomial (fun _ : PUnit.{u + 1} => 0) (fun _ _ => Classical.arbitrary X) =
        fun _ => (0 : Measure X) := by
      funext ω
      simp [mixedBinomial]
    rw [hz]
    exact isPoissonProcess_zero _
  · exact exists_mixedBinomial_isPoissonProcess h0 (measure_ne_top Λ _)

/-- **Existence theorem for finite intensity measures.** -/
theorem exists_isPoissonProcess_of_isFiniteMeasure
    -- USER-INPUT: `Λ` is a finite measure on `X`; LP Thm 3.6 (first step of the proof)
    (Λ : Measure X) [IsFiniteMeasure Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure X),
      IsPoissonProcess η Λ P := by
  by_cases h0 : Λ Set.univ = 0
  · obtain rfl := Measure.measure_univ_eq_zero.1 h0
    exact ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, fun _ => 0,
      isPoissonProcess_zero _⟩
  · obtain ⟨Ω, mΩ, P, κ, x, -, -, h⟩ :=
      exists_mixedBinomial_isPoissonProcess h0 (measure_ne_top Λ _)
    exact ⟨Ω, mΩ, P, _, h⟩

/-- Independent copies of given Poisson processes on the countable product space. -/
private lemma exists_iIndepFun_of_forall {Λ : ℕ → Measure X}
    (h : ∀ i, ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure X),
      IsPoissonProcess η (Λ i) P) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : ℕ → Ω → Measure X),
      (∀ i, IsPoissonProcess (η i) (Λ i) P) ∧ iIndepFun η P := by
  choose Ω mΩ P η hη using h
  have : ∀ i, IsProbabilityMeasure (P i) := fun i => (hη i).isProbabilityMeasure
  exact ⟨(i : ℕ) → Ω i, inferInstance, Measure.infinitePi P, fun i ω => η i (ω i),
    isPoissonProcess_comp_eval hη,
    iIndepFun_infinitePi (X := η) fun i => (hη i).measurable⟩

/-- Theorem 3.6 for one s-finite intensity measure: superposition of independent Poisson
processes with the finite intensity measures `sfiniteSeq Λ j`. -/
private lemma exists_isPoissonProcess_aux (Λ : Measure X) [SFinite Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure X),
      IsPoissonProcess η Λ P := by
  obtain ⟨Ω, mΩ, P, η, hη, hind⟩ := exists_iIndepFun_of_forall (Λ := sfiniteSeq Λ)
    fun i => exists_isPoissonProcess_of_isFiniteMeasure _
  refine ⟨Ω, mΩ, P, fun ω => Measure.sum fun i => η i ω, ?_⟩
  have hsum := IsPoissonProcess.sum hη hind
  rwa [sum_sfiniteSeq] at hsum

/-- For every sequence of s-finite measures `Λ i` there is a probability space carrying a
sequence of *independent* Poisson processes `η i` with intensity measures `Λ i`. -/
theorem exists_iIndepFun_isPoissonProcess
    -- USER-INPUT: each `Λ i` is an s-finite measure on `X`; LP Thm 3.6
    (Λ : ℕ → Measure X) [∀ i, SFinite (Λ i)] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : ℕ → Ω → Measure X),
      (∀ i, IsPoissonProcess (η i) (Λ i) P) ∧ iIndepFun η P := by
  exact exists_iIndepFun_of_forall fun i => exists_isPoissonProcess_aux (Λ i)

/-- **Existence theorem** (Last–Penrose Theorem 3.6). For every s-finite measure `Λ` on `X`
there exists a Poisson process on `X` with intensity measure `Λ`. -/
theorem exists_isPoissonProcess
    -- USER-INPUT: `Λ` is an s-finite measure on `X`; LP Thm 3.6
    (Λ : Measure X) [SFinite Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure X),
      IsPoissonProcess η Λ P := by
  exact exists_isPoissonProcess_aux Λ

/-- **Last–Penrose Corollary 3.7.** For every s-finite measure `Λ` on a nonempty space `X`
there is a probability space supporting random elements `x 0, x 1, …` of `X` and an
`ℕ ∪ {∞}`-valued random variable `κ` such that `∑_{n < κ} δ_{x n}` is a Poisson process with
intensity measure `Λ`. -/
theorem exists_isPoissonProcess_sumDirac
    -- LEAN-ONLY: random elements of `X` exist only if `X` is nonempty
    [Nonempty X]
    -- USER-INPUT: `Λ` is an s-finite measure on `X`; LP Cor 3.7
    (Λ : Measure X) [SFinite Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (κ : Ω → ℕ∞) (x : ℕ → Ω → X),
      Measurable κ ∧ (∀ n, Measurable (x n)) ∧
        IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P := by
  choose Ω mΩ P κ x hκ hx hη using
    fun j => exists_mixedBinomial_of_isFiniteMeasure (sfiniteSeq Λ j)
  have : ∀ j, IsProbabilityMeasure (P j) := fun j => (hη j).isProbabilityMeasure
  let ξ : ℕ → ((j : ℕ) → Ω j) → Measure X := fun j ω => mixedBinomial (κ j) (x j) (ω j)
  have hξ : ∀ j, IsPoissonProcess (ξ j) (sfiniteSeq Λ j) (Measure.infinitePi P) :=
    isPoissonProcess_comp_eval hη
  have hind : iIndepFun ξ (Measure.infinitePi P) :=
    iIndepFun_infinitePi (X := fun j => mixedBinomial (κ j) (x j)) fun j => (hη j).measurable
  have hsum := IsPoissonProcess.sum hξ hind
  rw [sum_sfiniteSeq] at hsum
  have hκ' : ∀ j, Measurable fun ω : ((j : ℕ) → Ω j) => ((κ j (ω j) : ℕ) : ℕ∞) :=
    fun j => measurable_from_nat.comp ((hκ j).comp (measurable_pi_apply j))
  have hprop : ∀ j, IsProper (ξ j) (Measure.infinitePi P) := fun j =>
    isProper_sumDirac (hκ' j) (fun n => (hx j n).comp (measurable_pi_apply j)) _
  obtain ⟨K, Y, hK, hY, hae⟩ := IsProper.sum hprop
  exact ⟨(j : ℕ) → Ω j, inferInstance, Measure.infinitePi P, K, Y, hK, hY,
    hsum.congr (isPointProcess_sumDirac hK hY) hae⟩

/-- Every Poisson process with s-finite intensity measure is proper up to equality in
distribution (Last–Penrose, the remark after Corollary 3.7). -/
theorem IsPoissonProcess.exists_sumDirac_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}
    -- LEAN-ONLY: random elements of `X` exist only if `X` is nonempty
    [Nonempty X]
    -- USER-INPUT: `η` is a Poisson process with s-finite intensity measure `Λ`; LP Cor 3.7
    [SFinite Λ] (hη : IsPoissonProcess η Λ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (κ : Ω' → ℕ∞)
      (x : ℕ → Ω' → X), Measurable κ ∧ (∀ n, Measurable (x n)) ∧
        IsPoissonProcess (fun ω' => sumDirac (κ ω') (fun n => x n ω')) Λ P' ∧
        P'.map (fun ω' => sumDirac (κ ω') (fun n => x n ω')) = P.map η := by
  obtain ⟨Ω', mΩ', P', κ, x, hκ, hx, h⟩ := exists_isPoissonProcess_sumDirac Λ
  exact ⟨Ω', mΩ', P', κ, x, hκ, hx, h, h.map_eq_map hη⟩

/-- **Last–Penrose Proposition 3.8, first assertion.** A Poisson process whose intensity
measure `Λ` satisfies `0 < Λ(X) < ∞` has the distribution of a mixed binomial process with
mixing distribution `Po(Λ(X))` and sampling distribution `Λ / Λ(X)`. -/
theorem IsPoissonProcess.map_eq_map_mixedBinomial {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}
    {P' : Measure Ω'} {κ : Ω' → ℕ} {x : ℕ → Ω' → X}
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Prop 3.8
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: `0 < Λ(X) < ∞`; LP Prop 3.8
    (hΛ0 : Λ Set.univ ≠ 0) (hΛ : Λ Set.univ ≠ ∞)
    -- USER-INPUT: a mixed binomial process with mixing law `Po(Λ(X))`, sampling law `Λ/Λ(X)`
    (h : IsMixedBinomial κ x (poissonMeasure (Λ Set.univ).toNNReal) ((Λ Set.univ)⁻¹ • Λ) P') :
    P.map η = P'.map (mixedBinomial κ x) := by
  have hP := h.isPoissonProcess
  rw [coe_toNNReal_smul_inv_smul hΛ0 hΛ] at hP
  exact hη.map_eq_map hP

/-- Conditioning commutes with taking the image measure. -/
private lemma map_cond_preimage {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
    (P : Measure Ω) {f : Ω → E} (hf : Measurable f) {s : Set E} (hs : MeasurableSet s) :
    (ProbabilityTheory.cond P (f ⁻¹' s)).map f = ProbabilityTheory.cond (P.map f) s := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    Measure.map_apply hf hs, Measure.restrict_map hf hs]

/-- **Last–Penrose Proposition 3.8, second assertion.** For a Poisson process whose intensity
measure `Λ` satisfies `0 < Λ(X) < ∞`, the conditional distribution of `η` given `η(X) = m` is
that of a binomial process `δ_{x 1} + ⋯ + δ_{x m}` with sample size `m` and sampling
distribution `Λ / Λ(X)`. -/
theorem IsPoissonProcess.map_cond_apply_univ_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {η : Ω → Measure X} {Λ : Measure X} {P : Measure Ω}
    -- USER-INPUT: `η` is a Poisson process with intensity measure `Λ`; LP Prop 3.8
    (hη : IsPoissonProcess η Λ P)
    -- USER-INPUT: `0 < Λ(X) < ∞`; LP Prop 3.8
    (hΛ0 : Λ Set.univ ≠ 0) (hΛ : Λ Set.univ ≠ ∞) (m : ℕ) :
    (ProbabilityTheory.cond P {ω | η ω Set.univ = m}).map η =
      (Measure.pi fun _ : Fin m => (Λ Set.univ)⁻¹ • Λ).map
        (fun x : Fin m → X => ∑ i, Measure.dirac (x i)) := by
  have := isProbabilityMeasure_inv_smul hΛ0 hΛ
  obtain ⟨Ω', mΩ', P', κ, x, hP', h⟩ :=
    exists_isMixedBinomial (poissonMeasure (Λ Set.univ).toNNReal) ((Λ Set.univ)⁻¹ • Λ)
  have hmap := hη.map_eq_map_mixedBinomial hΛ0 hΛ h
  let S : Set (Measure X) := {μ | μ Set.univ = m}
  have hS : MeasurableSet S :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton (m : ℝ≥0∞))
  have hξ : Measurable (mixedBinomial κ x) := h.isPointProcess.measurable
  change (ProbabilityTheory.cond P (η ⁻¹' S)).map η = _
  rw [map_cond_preimage P hη.measurable hS, hmap, ← map_cond_preimage P' hξ hS]
  have hκ := h.measurable_count
  have hA : mixedBinomial κ x ⁻¹' S = κ ⁻¹' {m} := by
    ext ω
    change sumDirac (κ ω : ℕ∞) (fun n => x n ω) Set.univ = (m : ℝ≥0∞) ↔ κ ω = m
    rw [sumDirac_apply_univ]
    simp
  rw [hA]
  have hAm : MeasurableSet (κ ⁻¹' {m}) := hκ (measurableSet_singleton m)
  have hPA : P' (κ ⁻¹' {m}) = poissonMeasure (Λ Set.univ).toNNReal {m} := by
    rw [← h.hasLaw_count.map_eq, Measure.map_apply hκ (measurableSet_singleton m)]
  have hPA0 : P' (κ ⁻¹' {m}) ≠ 0 := by
    have hpos := poissonMeasure_real_singleton_pos m (ENNReal.toNNReal_pos hΛ0 hΛ)
    intro h0
    rw [measureReal_def, ← hPA, h0] at hpos
    simp at hpos
  have hPAtop : P' (κ ⁻¹' {m}) ≠ ∞ := measure_ne_top _ _
  let Y : Ω' → Fin m → X := fun ω i => x i ω
  have hY : Measurable Y := measurable_pi_iff.mpr fun i => h.measurable_point i
  let F : (Fin m → X) → Measure X := fun y => ∑ i, Measure.dirac (y i)
  have hF : Measurable F :=
    (isPointProcess_sum_dirac (x := fun i (y : Fin m → X) => y i)
      fun i => measurable_pi_apply i).measurable
  have hcongr : (ProbabilityTheory.cond P' (κ ⁻¹' {m})).map (mixedBinomial κ x) =
      (ProbabilityTheory.cond P' (κ ⁻¹' {m})).map (F ∘ Y) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_cond_mem hAm] with ω hω
    have hω' : κ ω = m := hω
    change sumDirac (κ ω : ℕ∞) (fun n => x n ω) = ∑ i : Fin m, Measure.dirac (x i ω)
    rw [hω', sumDirac_natCast, Finset.sum_range (fun n => Measure.dirac (x n ω))]
  rw [hcongr, ← Measure.map_map hF hY]
  congr 1
  have hYlaw : P'.map Y = Measure.pi fun _ : Fin m => (Λ Set.univ)⁻¹ • Λ :=
    ((h.iIndepFun_point.precomp Fin.val_injective).hasLaw_pi (X := fun i : Fin m => x i)
      fun i => h.hasLaw_point i).map_eq
  rw [← hYlaw]
  ext T hT
  rw [Measure.map_apply hY hT, Measure.map_apply hY hT, ProbabilityTheory.cond_apply hAm]
  have hg : Measurable fun (z : ℕ → X) (i : Fin m) => z i :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
  have hind : IndepFun κ Y P' := h.indepFun_count_point.comp measurable_id hg
  rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton m) hT, ← mul_assoc,
    ENNReal.inv_mul_cancel hPA0 hPAtop, one_mul]

end StatLean.TimeSeries.PointProcess
