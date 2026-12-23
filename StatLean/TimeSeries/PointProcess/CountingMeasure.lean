import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import StatLean.TimeSeries.PointProcess.Defs

/-!
# Counting measures and the basic constructions of point processes

This file develops the elementary theory of the space `N(X)` of counting measures and of point
processes as measurable maps into it (Last–Penrose §2.1):

* closure of `N_{<∞}(X)` and `N(X)` under sums, countable sums, restrictions and images;
  Dirac measures and the measures `∑_{n < k} δ_{x n}` of (2.1) are counting measures, with the
  integration formula (2.2); counting measures are s-finite and `ℕ ∪ {∞}`-valued, and an
  `ℕ ∪ {∞}`-valued σ-finite measure is a counting measure;
* `isPointProcess_iff`: a map into counting measures is a point process iff all counts
  `ω ↦ η ω B` are measurable — the remark after Definition 2.1;
* Example 2.2 (`δ_X` is a point process), Example 2.3 (`δ_{X₁} + ⋯ + δ_{X_m}` is a point
  process) and Exercise 2.3 (countable sums of point processes are point processes);
* proper point processes: `∑_{n < κ} δ_{X_n}` is a point process, a sum of Dirac measures over
  a measurable random *subset* of indices is proper (`isProper_of_mask`), and countable sums of
  proper point processes are proper (Exercise 2.4).

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §2.1, equations (2.1)–(2.4),
Definition 2.1, Examples 2.2–2.3, Definition 2.4; §2.5, Exercises 2.3 and 2.4.
(`LP §2.1 (2.1)–(2.4), Def 2.1, Ex 2.2–2.3; §2.5 Exercises 2.3–2.4`.)

**Proof formalization notes.**
* `isProper_of_mask` is the measurable re-enumeration step that the book leaves to the reader
  in Exercise 2.4 and in the proof of Corollary 3.7: given points `x n` and a random index set
  `s ω ⊆ ℕ` with measurable membership events, the `n`-th point of the enumeration is
  `x (Nat.nth (· ∈ s ω) n)` and the number of points is the cardinality of `s ω`.
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {mY : MeasurableSpace Y}

/-! ### Finite counting measures -/

lemma isFiniteCountingMeasure_zero : IsFiniteCountingMeasure (0 : Measure X) := by
  intro B _
  exact ⟨0, by simp⟩

lemma isFiniteCountingMeasure_dirac (x : X) : IsFiniteCountingMeasure (Measure.dirac x) := by
  intro B hB
  by_cases h : x ∈ B
  · exact ⟨1, by simp [Measure.dirac_apply' _ hB, h]⟩
  · exact ⟨0, by simp [Measure.dirac_apply' _ hB, h]⟩

lemma IsFiniteCountingMeasure.add {μ ν : Measure X} (hμ : IsFiniteCountingMeasure μ)
    (hν : IsFiniteCountingMeasure ν) : IsFiniteCountingMeasure (μ + ν) := by
  intro B hB
  obtain ⟨m, hm⟩ := hμ B hB
  obtain ⟨n, hn⟩ := hν B hB
  exact ⟨m + n, by rw [Measure.add_apply, hm, hn, Nat.cast_add]⟩

lemma IsFiniteCountingMeasure.finset_sum {ι : Type*} {s : Finset ι} {μ : ι → Measure X}
    (hμ : ∀ i ∈ s, IsFiniteCountingMeasure (μ i)) : IsFiniteCountingMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isFiniteCountingMeasure_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hμ a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hμ i (Finset.mem_insert_of_mem hi))

lemma IsFiniteCountingMeasure.isFiniteMeasure {μ : Measure X} (hμ : IsFiniteCountingMeasure μ) :
    IsFiniteMeasure μ := by
  refine ⟨?_⟩
  obtain ⟨n, hn⟩ := hμ _ MeasurableSet.univ
  rw [hn]
  simp

lemma IsFiniteCountingMeasure.restrict {μ : Measure X} (hμ : IsFiniteCountingMeasure μ)
    (B : Set X) : IsFiniteCountingMeasure (μ.restrict B) := by
  intro A hA
  obtain ⟨n, hn⟩ := hμ _ (measurableSet_toMeasurable μ (A ∩ B))
  exact ⟨n, by rw [Measure.restrict_apply hA, ← measure_toMeasurable, hn]⟩

lemma IsFiniteCountingMeasure.map {μ : Measure X} (hμ : IsFiniteCountingMeasure μ) (f : X → Y) :
    IsFiniteCountingMeasure (μ.map f) := by
  intro B hB
  by_cases hf : AEMeasurable f μ
  · rw [Measure.map_apply_of_aemeasurable hf hB]
    obtain ⟨n, hn⟩ := hμ _ (measurableSet_toMeasurable μ (f ⁻¹' B))
    exact ⟨n, by rw [← measure_toMeasurable, hn]⟩
  · by_cases h0 : μ = 0
    · subst h0
      exact ⟨0, by simp⟩
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hf h0]
      exact isFiniteCountingMeasure_dirac _ B hB

lemma IsFiniteCountingMeasure.isCountingMeasure {μ : Measure X}
    (hμ : IsFiniteCountingMeasure μ) : IsCountingMeasure μ := by
  refine ⟨fun n => if n = 0 then μ else 0, fun n => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hμ
    · exact isFiniteCountingMeasure_zero
  · ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single 0 fun n hn => by simp [hn]]
    simp

/-- A countable sum of finite counting measures is a counting measure: re-index along an
injection into `ℕ` and pad with zero measures. -/
private lemma isCountingMeasure_sum_of_countable {ι : Type*} [Countable ι] {ν : ι → Measure X}
    (h : ∀ i, IsFiniteCountingMeasure (ν i)) : IsCountingMeasure (Measure.sum ν) := by
  obtain ⟨f, hf⟩ : ∃ f : ι → ℕ, Function.Injective f := Countable.exists_injective_nat ι
  refine ⟨Function.extend f ν 0, fun n => ?_, (Measure.sum_extend_zero hf ν).symm⟩
  rcases em (n ∈ Set.range f) with ⟨i, rfl⟩ | hn
  · rw [hf.extend_apply]
    exact h i
  · rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    exact isFiniteCountingMeasure_zero

/-! ### Counting measures -/

lemma isCountingMeasure_zero : IsCountingMeasure (0 : Measure X) := by
  exact isFiniteCountingMeasure_zero.isCountingMeasure

lemma isCountingMeasure_dirac (x : X) : IsCountingMeasure (Measure.dirac x) := by
  exact (isFiniteCountingMeasure_dirac x).isCountingMeasure

/-- `N(X)` is closed under countable summation (hint to Last–Penrose Exercise 2.3). -/
lemma IsCountingMeasure.sum {ι : Type*} [Countable ι] {μ : ι → Measure X}
    (hμ : ∀ i, IsCountingMeasure (μ i)) : IsCountingMeasure (Measure.sum μ) := by
  choose ν hν hμν using hμ
  obtain rfl : μ = fun i => Measure.sum (ν i) := funext hμν
  rw [Measure.sum_sum]
  exact isCountingMeasure_sum_of_countable fun p => hν p.1 p.2

lemma IsCountingMeasure.add {μ ν : Measure X} (hμ : IsCountingMeasure μ)
    (hν : IsCountingMeasure ν) : IsCountingMeasure (μ + ν) := by
  rw [← Measure.sum_cond]
  refine IsCountingMeasure.sum fun b => ?_
  cases b
  · exact hν
  · exact hμ

lemma IsCountingMeasure.finset_sum {ι : Type*} {s : Finset ι} {μ : ι → Measure X}
    (hμ : ∀ i ∈ s, IsCountingMeasure (μ i)) : IsCountingMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCountingMeasure_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hμ a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hμ i (Finset.mem_insert_of_mem hi))

/-- Each element of `N(X)` is s-finite (Last–Penrose §2.1). -/
lemma IsCountingMeasure.sFinite {μ : Measure X} (hμ : IsCountingMeasure μ) : SFinite μ := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  have : ∀ n, IsFiniteMeasure (ν n) := fun n => (hν n).isFiniteMeasure
  infer_instance

/-- A counting measure takes values in `ℕ ∪ {∞}` on measurable sets. -/
lemma IsCountingMeasure.apply_eq_top_or_natCast {μ : Measure X} (hμ : IsCountingMeasure μ)
    {B : Set X} (hB : MeasurableSet B) : μ B = ∞ ∨ ∃ n : ℕ, μ B = n := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  rw [Measure.sum_apply _ hB]
  choose k hk using fun n => hν n B hB
  simp_rw [hk]
  by_cases htop : ∑' n, (k n : ℝ≥0∞) = ∞
  · exact Or.inl htop
  · right
    have hfin := ENNReal.finite_const_le_of_tsum_ne_top htop one_ne_zero
    refine ⟨∑ n ∈ hfin.toFinset, k n, ?_⟩
    rw [Nat.cast_sum]
    refine tsum_eq_sum fun n hn => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
    norm_cast at hn ⊢
    omega

lemma IsCountingMeasure.restrict {μ : Measure X} (hμ : IsCountingMeasure μ) (B : Set X) :
    IsCountingMeasure (μ.restrict B) := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  rw [Measure.restrict_sum_of_countable]
  exact isCountingMeasure_sum_of_countable fun n => (hν n).restrict B

lemma IsCountingMeasure.map {μ : Measure X} (hμ : IsCountingMeasure μ) (f : X → Y) :
    IsCountingMeasure (μ.map f) := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  by_cases hf : AEMeasurable f (Measure.sum ν)
  · rw [Measure.map_sum hf]
    exact isCountingMeasure_sum_of_countable fun n => (hν n).map f
  · by_cases h0 : Measure.sum ν = 0
    · rw [h0, Measure.map_zero]
      exact isCountingMeasure_zero
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hf h0]
      exact isCountingMeasure_dirac _

/-- Any `ℕ ∪ {∞}`-valued σ-finite measure is a counting measure (Last–Penrose §2.1). -/
lemma isCountingMeasure_of_sigmaFinite {μ : Measure X} [SigmaFinite μ]
    (hμ : ∀ B : Set X, MeasurableSet B → μ B = ∞ ∨ ∃ n : ℕ, μ B = n) : IsCountingMeasure μ := by
  have hsum := sum_restrict_disjointed_spanningSets μ μ
  rw [← hsum]
  refine isCountingMeasure_sum_of_countable fun n B hB => ?_
  rw [Measure.restrict_apply hB]
  have hlt : μ (B ∩ disjointed (spanningSets μ) n) < ∞ :=
    (measure_mono (Set.inter_subset_right.trans (disjointed_subset _ _))).trans_lt
      (measure_spanningSets_lt_top μ n)
  rcases hμ _ (hB.inter (MeasurableSet.disjointed (measurableSet_spanningSets μ) n)) with h | h
  · exact absurd h hlt.ne
  · exact h

/-! ### The measures `∑_{n < k} δ_{x n}` -/

/-- A countable sum of measurable `[0, ∞]`-valued functions is measurable. -/
private lemma measurable_tsum_ennreal {ι : Type*} [Countable ι] {f : ι → Y → ℝ≥0∞}
    (h : ∀ i, Measurable (f i)) : Measurable fun y => ∑' i, f i y := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun i _ => h i

/-- A sum over the indices `n` with `n < k` is a sum over all of `ℕ` of a truncated summand. -/
private lemma tsum_subtype_lt (k : ℕ∞) (f : ℕ → ℝ≥0∞) :
    ∑' n : {n : ℕ // (n : ℕ∞) < k}, f n = ∑' n : ℕ, if (n : ℕ∞) < k then f n else 0 := by
  rw [show (∑' n : {n : ℕ // (n : ℕ∞) < k}, f n) = ∑' n : {n : ℕ | (n : ℕ∞) < k}, f n from rfl,
    tsum_subtype]
  refine tsum_congr fun n => ?_
  by_cases h : (n : ℕ∞) < k <;> simp [h]

/-- Last–Penrose (2.1): `∑_{n < k} δ_{x n}` is a counting measure. -/
lemma isCountingMeasure_sumDirac (k : ℕ∞) (x : ℕ → X) : IsCountingMeasure (sumDirac k x) := by
  exact isCountingMeasure_sum_of_countable fun _ => isFiniteCountingMeasure_dirac _

@[simp]
lemma sumDirac_zero (x : ℕ → X) : sumDirac 0 x = 0 := by
  have : IsEmpty {n : ℕ // (n : ℕ∞) < 0} := ⟨fun n => by simpa using n.2⟩
  exact Measure.sum_of_isEmpty _

lemma sumDirac_natCast (m : ℕ) (x : ℕ → X) :
    sumDirac (m : ℕ∞) x = ∑ n ∈ Finset.range m, Measure.dirac (x n) := by
  ext B hB
  rw [sumDirac, Measure.sum_apply _ hB, Measure.finsetSum_apply,
    tsum_subtype_lt _ fun n => Measure.dirac (x n) B]
  rw [tsum_eq_sum (s := Finset.range m) fun n hn => by simp_all]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  simp [hn, Measure.dirac_apply' _ hB]

lemma sumDirac_top (x : ℕ → X) : sumDirac ⊤ x = Measure.sum fun n => Measure.dirac (x n) := by
  ext B hB
  rw [sumDirac, Measure.sum_apply _ hB, Measure.sum_apply _ hB,
    tsum_subtype_lt _ fun n => Measure.dirac (x n) B]
  simp

/-- The number of points of `∑_{n < k} δ_{x n}` in a measurable set `B`. -/
lemma sumDirac_apply (k : ℕ∞) (x : ℕ → X) {B : Set X} (hB : MeasurableSet B) :
    sumDirac k x B = ∑' n : ℕ, if (n : ℕ∞) < k then B.indicator 1 (x n) else 0 := by
  rw [sumDirac, Measure.sum_apply _ hB]
  simp_rw [Measure.dirac_apply' _ hB]
  exact tsum_subtype_lt k fun n => B.indicator 1 (x n)

/-- Last–Penrose (2.2): `∫ f d(∑_{n < k} δ_{x n}) = ∑_{n < k} f (x n)`. -/
lemma lintegral_sumDirac (k : ℕ∞) (x : ℕ → X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂(sumDirac k x) = ∑' n : ℕ, if (n : ℕ∞) < k then f (x n) else 0 := by
  rw [sumDirac, lintegral_sum_measure]
  simp_rw [lintegral_dirac' _ hf]
  exact tsum_subtype_lt k fun n => f (x n)

lemma sumDirac_apply_univ (k : ℕ∞) (x : ℕ → X) : sumDirac k x Set.univ = (k : ℝ≥0∞) := by
  induction k using ENat.recTopCoe with
  | top =>
    rw [sumDirac_top, Measure.sum_apply _ MeasurableSet.univ]
    simp only [measure_univ, ENat.toENNReal_top]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe m =>
    rw [sumDirac_natCast, Measure.finsetSum_apply]
    simp

/-- The map `(k, x) ↦ ∑_{n < k} δ_{x n}` is measurable. -/
lemma measurable_sumDirac :
    Measurable fun p : ℕ∞ × (ℕ → X) => sumDirac p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [sumDirac_apply _ _ hB]
  refine measurable_tsum_ennreal fun n => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_fst (MeasurableSet.of_discrete (s := {k : ℕ∞ | (n : ℕ∞) < k}))
  · exact (measurable_one.indicator hB).comp ((measurable_pi_apply n).comp measurable_snd)

lemma sumDirac_map (k : ℕ∞) (x : ℕ → X) {f : X → Y} (hf : Measurable f) :
    (sumDirac k x).map f = sumDirac k (fun n => f (x n)) := by
  ext B hB
  rw [Measure.map_apply hf hB, sumDirac_apply _ _ (hf hB), sumDirac_apply _ _ hB]
  rfl

/-! ### Point processes -/

/-- The remark after Last–Penrose Definition 2.1 (equation (2.3)): a map `η` into counting
measures is a point process iff every count `ω ↦ η ω B` is measurable. -/
theorem isPointProcess_iff {η : Ω → Measure X} :
    IsPointProcess η ↔
      (∀ B : Set X, MeasurableSet B → Measurable fun ω => η ω B) ∧
        ∀ ω, IsCountingMeasure (η ω) := by
  constructor
  · intro h
    exact ⟨fun B hB => (Measure.measurable_coe hB).comp h.measurable, h.isCountingMeasure⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Measure.measurable_of_measurable_coe _ h1, h2⟩

lemma IsPointProcess.measurable_apply {η : Ω → Measure X} (hη : IsPointProcess η) {B : Set X}
    (hB : MeasurableSet B) : Measurable fun ω => η ω B := by
  exact (Measure.measurable_coe hB).comp hη.measurable

/-- The counts of a point process are `ℕ ∪ {∞}`-valued. -/
lemma IsPointProcess.apply_eq_top_or_natCast {η : Ω → Measure X} (hη : IsPointProcess η)
    {B : Set X} (hB : MeasurableSet B) (ω : Ω) : η ω B = ∞ ∨ ∃ n : ℕ, η ω B = n := by
  exact (hη.isCountingMeasure ω).apply_eq_top_or_natCast hB

lemma isPointProcess_zero : IsPointProcess (fun _ : Ω => (0 : Measure X)) := by
  exact ⟨measurable_const, fun _ => isCountingMeasure_zero⟩

/-- **Last–Penrose Example 2.2.** If `x` is a random element of `X` then `δ_x` is a point
process. -/
theorem isPointProcess_dirac {x : Ω → X}
    -- USER-INPUT: `x` is a random element of `X`; LP Example 2.2
    (hx : Measurable x) : IsPointProcess (fun ω => Measure.dirac (x ω)) := by
  exact ⟨Measure.measurable_dirac.comp hx, fun _ => isCountingMeasure_dirac _⟩

/-- **Last–Penrose Exercise 2.3.** A countable sum of point processes is a point process. -/
theorem IsPointProcess.sum {ι : Type*}
    -- USER-INPUT: the family of processes is countable; LP Exercise 2.3
    [Countable ι] {η : ι → Ω → Measure X}
    -- USER-INPUT: each `η i` is a point process; LP Exercise 2.3
    (hη : ∀ i, IsPointProcess (η i)) : IsPointProcess (fun ω => Measure.sum fun i => η i ω) := by
  refine ⟨Measure.measurable_of_measurable_coe _ fun B hB => ?_,
    fun ω => IsCountingMeasure.sum fun i => (hη i).isCountingMeasure ω⟩
  simp_rw [Measure.sum_apply _ hB]
  exact measurable_tsum_ennreal fun i => (hη i).measurable_apply hB

lemma IsPointProcess.add {η ξ : Ω → Measure X} (hη : IsPointProcess η)
    (hξ : IsPointProcess ξ) : IsPointProcess (fun ω => η ω + ξ ω) := by
  exact ⟨hη.measurable.add hξ.measurable,
    fun ω => (hη.isCountingMeasure ω).add (hξ.isCountingMeasure ω)⟩

lemma IsPointProcess.finset_sum {ι : Type*} {s : Finset ι} {η : ι → Ω → Measure X}
    (hη : ∀ i ∈ s, IsPointProcess (η i)) : IsPointProcess (fun ω => ∑ i ∈ s, η i ω) := by
  exact ⟨Finset.measurable_sum s fun i hi => (hη i hi).measurable,
    fun ω => IsCountingMeasure.finset_sum fun i hi => (hη i hi).isCountingMeasure ω⟩

/-- **Last–Penrose Example 2.3.** For random elements `x 1, …, x m` of `X`, the sum
`δ_{x 1} + ⋯ + δ_{x m}` is a point process (a *binomial process* when the `x i` are
independent and identically distributed). -/
theorem isPointProcess_sum_dirac {m : ℕ} {x : Fin m → Ω → X}
    -- USER-INPUT: the `x i` are random elements of `X`; LP Example 2.3
    (hx : ∀ i, Measurable (x i)) : IsPointProcess (fun ω => ∑ i, Measure.dirac (x i ω)) := by
  exact IsPointProcess.finset_sum (η := fun i ω => Measure.dirac (x i ω))
    fun i _ => isPointProcess_dirac (hx i)

/-- The restriction of a point process to a measurable set is a point process. -/
lemma IsPointProcess.restrict {η : Ω → Measure X} (hη : IsPointProcess η) {B : Set X}
    (hB : MeasurableSet B) : IsPointProcess (fun ω => (η ω).restrict B) := by
  refine ⟨Measure.measurable_of_measurable_coe _ fun A hA => ?_,
    fun ω => (hη.isCountingMeasure ω).restrict B⟩
  simp_rw [Measure.restrict_apply hA]
  exact hη.measurable_apply (hA.inter hB)

/-- The image of a point process under a measurable map is a point process. -/
lemma IsPointProcess.map {η : Ω → Measure X} (hη : IsPointProcess η) {f : X → Y}
    (hf : Measurable f) : IsPointProcess (fun ω => (η ω).map f) := by
  exact ⟨(Measure.measurable_map f hf).comp hη.measurable,
    fun ω => (hη.isCountingMeasure ω).map f⟩

/-- A point process composed with a measurable map of the underlying space. -/
lemma IsPointProcess.comp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {η : Ω → Measure X}
    (hη : IsPointProcess η) {g : Ω' → Ω} (hg : Measurable g) :
    IsPointProcess (fun ω' => η (g ω')) := by
  exact ⟨hη.measurable.comp hg, fun ω' => hη.isCountingMeasure (g ω')⟩

/-! ### Proper point processes -/

/-- The process `∑_{n < κ} δ_{x n}` of Last–Penrose (2.4) is a point process. -/
theorem isPointProcess_sumDirac {κ : Ω → ℕ∞} {x : ℕ → Ω → X}
    -- USER-INPUT: `κ` is an `ℕ ∪ {∞}`-valued random variable; LP Def 2.4
    (hκ : Measurable κ)
    -- USER-INPUT: the `x n` are random elements of `X`; LP Def 2.4
    (hx : ∀ n, Measurable (x n)) :
    IsPointProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) := by
  refine ⟨Measure.measurable_of_measurable_coe _ fun B hB => ?_,
    fun _ => isCountingMeasure_sumDirac _ _⟩
  simp_rw [sumDirac_apply _ _ hB]
  refine measurable_tsum_ennreal fun n => Measurable.ite ?_ ?_ measurable_const
  · exact hκ (MeasurableSet.of_discrete (s := {k : ℕ∞ | (n : ℕ∞) < k}))
  · exact (measurable_one.indicator hB).comp (hx n)

lemma isProper_sumDirac {κ : Ω → ℕ∞} {x : ℕ → Ω → X} (hκ : Measurable κ)
    (hx : ∀ n, Measurable (x n)) (P : Measure Ω) :
    IsProper (fun ω => sumDirac (κ ω) (fun n => x n ω)) P := by
  exact ⟨κ, x, hκ, hx, Filter.Eventually.of_forall fun _ => rfl⟩

/-- Properness only depends on the almost sure equivalence class of the process. -/
lemma IsProper.congr {η ξ : Ω → Measure X} {P : Measure Ω} (hη : IsProper η P)
    (h : ∀ᵐ ω ∂P, η ω = ξ ω) : IsProper ξ P := by
  obtain ⟨κ, x, hκ, hx, h'⟩ := hη
  exact ⟨κ, x, hκ, hx, (h.and h').mono fun ω hω => hω.1.symm.trans hω.2⟩

/-- `k < |t|` in `ℕ ∪ {∞}` is the cardinality condition used by `Nat.nth`. -/
private lemma lt_encard_iff (t : Set ℕ) (k : ℕ) :
    (k : ℕ∞) < t.encard ↔ ∀ hf : (Set.ofPred (· ∈ t)).Finite, k < hf.toFinset.card := by
  constructor
  · intro hk hf
    have hf' : t.Finite := hf
    rw [hf'.encard_eq_coe_toFinset_card] at hk
    exact_mod_cast hk
  · intro h
    rcases t.finite_or_infinite with hf | hf
    · rw [hf.encard_eq_coe_toFinset_card]
      exact_mod_cast h hf
    · rw [hf.encard_eq]
      exact ENat.natCast_lt_top k

/-- The `k`-th element of `t` is `j` iff `j ∈ t` has exactly `k` predecessors in `t`, or `t` has
at most `k` elements and `j` is the junk value `0`. -/
private lemma nth_eq_iff (t : Set ℕ) [DecidablePred (· ∈ t)] (k j : ℕ) :
    Nat.nth (· ∈ t) k = j ↔ (j ∈ t ∧ Nat.count (· ∈ t) j = k) ∨ (j = 0 ∧ t.encard ≤ k) := by
  by_cases hk : (k : ℕ∞) < t.encard
  · have hk' := (lt_encard_iff t k).1 hk
    constructor
    · rintro rfl
      exact Or.inl ⟨Nat.nth_mem k hk', Nat.count_nth hk'⟩
    · rintro (⟨hj, rfl⟩ | ⟨-, hle⟩)
      · exact Nat.nth_count hj
      · exact absurd hk (not_lt.2 hle)
  · rw [not_lt] at hk
    have hf : t.Finite := Set.finite_of_encard_le_coe hk
    have hk2 : hf.toFinset.card ≤ k := by
      rw [hf.encard_eq_coe_toFinset_card] at hk
      exact_mod_cast hk
    rw [Nat.nth_of_card_le (p := (· ∈ t)) hf hk2]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, hk⟩
    · rintro (⟨hj, rfl⟩ | ⟨rfl, -⟩)
      · exact absurd hk2 (not_le.2 (Nat.count_lt_card (p := (· ∈ t)) hf hj))
      · rfl

/-- The number of elements of `t` below `j` is a measurable function of `t`. -/
private lemma measurable_count [∀ t : Set ℕ, DecidablePred (· ∈ t)] (j : ℕ) :
    Measurable fun t : Set ℕ => Nat.count (· ∈ t) j := by
  induction j with
  | zero =>
    simp only [Nat.count_zero]
    exact measurable_const
  | succ j ih =>
    simp only [Nat.count_succ]
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ => p.1 + p.2)).comp
      (ih.prodMk (Measurable.ite (measurableSet_mem j) measurable_const measurable_const))

/-- The `k`-th element of `t` (in increasing order) is a measurable function of `t`. -/
private lemma measurable_nth (k : ℕ) : Measurable fun t : Set ℕ => Nat.nth (· ∈ t) k := by
  classical
  refine measurable_to_countable' fun j => ?_
  have : (fun t : Set ℕ => Nat.nth (· ∈ t) k) ⁻¹' {j} =
      ({t | j ∈ t} ∩ (fun t : Set ℕ => Nat.count (· ∈ t) j) ⁻¹' {k}) ∪
        ({_t | j = 0} ∩ Set.encard ⁻¹' Set.Iic (k : ℕ∞)) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_Iic]
    exact nth_eq_iff t k j
  rw [this]
  exact ((measurableSet_mem j).inter (measurable_count j (measurableSet_singleton k))).union
    ((MeasurableSet.const _).inter (measurable_encard MeasurableSet.of_discrete))

/-- A sum of Dirac masses indexed by a set `t ⊆ ℕ` is the sum over the increasing enumeration
of `t`. -/
private lemma sum_dirac_subtype_eq_sumDirac (t : Set ℕ) (y : ℕ → X) :
    (Measure.sum fun n : t => Measure.dirac (y n)) =
      sumDirac t.encard (fun k => y (Nat.nth (· ∈ t) k)) := by
  classical
  let f : {k : ℕ // (k : ℕ∞) < t.encard} → t :=
    fun k => ⟨Nat.nth (· ∈ t) k, Nat.nth_mem k ((lt_encard_iff t k).1 k.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have h : Nat.nth (· ∈ t) a = Nat.nth (· ∈ t) b := congrArg Subtype.val hab
      have ha' := Nat.count_nth (p := (· ∈ t)) ((lt_encard_iff t a).1 ha)
      have hb' := Nat.count_nth (p := (· ∈ t)) ((lt_encard_iff t b).1 hb)
      exact Subtype.ext (ha'.symm.trans ((congrArg (Nat.count (· ∈ t)) h).trans hb'))
    · rintro ⟨n, hn⟩
      refine ⟨⟨Nat.count (· ∈ t) n, ?_⟩, Subtype.ext (Nat.nth_count (p := (· ∈ t)) hn)⟩
      rw [lt_encard_iff]
      exact fun hf => Nat.count_lt_card hf hn
  rw [sumDirac, ← Measure.sum_comp_equiv (Equiv.ofBijective f hf)
    (fun n : t => Measure.dirac (y n))]
  rfl

/-- **Measurable re-enumeration.** If almost surely `η = ∑_{n ∈ s} δ_{x n}` for a random set of
indices `s ⊆ ℕ` with measurable membership events and random elements `x n`, then `η` is a
proper point process: its points can be re-enumerated measurably as an initial segment. -/
theorem isProper_of_mask {η : Ω → Measure X} {P : Measure Ω} {s : Ω → Set ℕ} {x : ℕ → Ω → X}
    -- LEAN-ONLY: the random index set is measurable, i.e. each event `{n ∈ s}` is
    (hs : ∀ n, MeasurableSet {ω | n ∈ s ω})
    -- USER-INPUT: the `x n` are random elements of `X`; LP Def 2.4
    (hx : ∀ n, Measurable (x n))
    -- USER-INPUT: almost surely `η` is the sum of the Dirac measures at the selected points
    (h : ∀ᵐ ω ∂P, η ω = Measure.sum fun n : s ω => Measure.dirac (x n ω)) :
    IsProper η P := by
  have hS : Measurable s := measurable_set_iff.2 fun n => measurableSet_setOfPred.1 (hs n)
  refine ⟨fun ω => (s ω).encard, fun k ω => x (Nat.nth (· ∈ s ω) k) ω,
    measurable_encard.comp hS, fun k => ?_, ?_⟩
  · have hN : Measurable fun ω => Nat.nth (· ∈ s ω) k := (measurable_nth k).comp hS
    have hxx : Measurable fun p : Ω × ℕ => x p.2 p.1 :=
      measurable_from_prod_countable_left fun n => hx n
    exact hxx.comp (measurable_id.prodMk hN)
  · filter_upwards [h] with ω hω
    rw [hω]
    exact sum_dirac_subtype_eq_sumDirac (s ω) (fun n => x n ω)

/-- **Last–Penrose Exercise 2.4.** A countable sum of proper point processes is proper. -/
theorem IsProper.sum {η : ℕ → Ω → Measure X} {P : Measure Ω}
    -- USER-INPUT: each `η i` is a proper point process; LP Exercise 2.4
    (hη : ∀ i, IsProper (η i) P) : IsProper (fun ω => Measure.sum fun i => η i ω) P := by
  choose κ x hκ hx hη using hη
  refine isProper_of_mask (s := fun ω => {m : ℕ | ((Nat.unpair m).2 : ℕ∞) < κ (Nat.unpair m).1 ω})
    (x := fun m ω => x (Nat.unpair m).1 (Nat.unpair m).2 ω) (fun m => ?_) (fun m => hx _ _) ?_
  · exact hκ (Nat.unpair m).1 (MeasurableSet.of_discrete (s := Set.Ioi ((Nat.unpair m).2 : ℕ∞)))
  · filter_upwards [ae_all_iff.2 hη] with ω hω
    change (Measure.sum fun i => η i ω) = Measure.sum fun m : {m : ℕ |
      ((Nat.unpair m).2 : ℕ∞) < κ (Nat.unpair m).1 ω} =>
        Measure.dirac (x (Nat.unpair m).1 (Nat.unpair m).2 ω)
    ext B hB
    let F : ℕ × ℕ → ℝ≥0∞ := fun p =>
      if (p.2 : ℕ∞) < κ p.1 ω then B.indicator 1 (x p.1 p.2 ω) else 0
    rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB,
      tsum_subtype {m : ℕ | ((Nat.unpair m).2 : ℕ∞) < κ (Nat.unpair m).1 ω}
        (fun m => Measure.dirac (x (Nat.unpair m).1 (Nat.unpair m).2 ω) B)]
    calc ∑' i, η i ω B = ∑' i, ∑' n, F (i, n) :=
          tsum_congr fun i => by rw [hω i, sumDirac_apply _ _ hB]
      _ = ∑' p : ℕ × ℕ, F p := ENNReal.tsum_prod'.symm
      _ = ∑' m : ℕ, F (Nat.unpair m) := (Nat.pairEquiv.symm.tsum_eq F).symm
      _ = _ := by
          refine tsum_congr fun m => ?_
          by_cases hc : ((Nat.unpair m).2 : ℕ∞) < κ (Nat.unpair m).1 ω <;>
            simp [F, hc, Measure.dirac_apply' _ hB]

lemma IsProper.add {η ξ : Ω → Measure X} {P : Measure Ω} (hη : IsProper η P)
    (hξ : IsProper ξ P) : IsProper (fun ω => η ω + ξ ω) P := by
  obtain ⟨κ1, x1, hκ1, hx1, h1⟩ := hη
  let ζ : ℕ → Ω → Measure X := fun i => if i = 0 then η else if i = 1 then ξ else fun _ => 0
  have hζ : ∀ i, IsProper (ζ i) P := by
    intro i
    by_cases hi0 : i = 0
    · rw [show ζ i = η by simp [ζ, hi0]]
      exact ⟨κ1, x1, hκ1, hx1, h1⟩
    · by_cases hi1 : i = 1
      · rw [show ζ i = ξ by simp [ζ, hi1]]
        exact hξ
      · rw [show ζ i = fun _ => 0 by simp [ζ, hi0, hi1]]
        exact ⟨fun _ => 0, x1, measurable_const, hx1,
          Filter.Eventually.of_forall fun _ => (sumDirac_zero _).symm⟩
  refine (IsProper.sum hζ).congr (Filter.Eventually.of_forall fun ω => ?_)
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.add_apply, tsum_eq_sum (s := Finset.range 2) ?_]
  · simp [ζ, Finset.sum_range_succ]
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    simp [ζ, show i ≠ 0 by omega, show i ≠ 1 by omega]

end StatLean.TimeSeries.PointProcess
