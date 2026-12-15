import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import StatLean.TimeSeries.PointProcess.Poisson.Mapping

/-!
# The marking theorem

Let `η = ∑_{n < κ} δ_{x n}` be a proper point process on `X` and `K` a probability kernel from
`X` to a mark space `Y`. Give each point `x n` a random mark `y n` such that, given `η`, the
marks are independent and `y n` has distribution `K(x n, ·)`. The point process
`ξ = ∑_{n < κ} δ_{(x n, y n)}` on `X × Y` is a **`K`-marking** of `η` (Definition 5.3). This
file proves

* **Proposition 5.4**: `L_ξ(u) = L_η(u*)` with `u*(x) = -log ∫ e^{-u(x, y)} K(x, dy)`;
* **Proposition 5.5**: the intensity measure of `ξ` is `λ ⊗ K`, where `λ` is that of `η`;
* **Theorem 5.6 (marking theorem)**: if `η` is a Poisson process with s-finite intensity
  measure `λ`, then `ξ` is a Poisson process with intensity measure `λ ⊗ K`;
* a `K`-marking exists after extending the probability space (equation (5.6)), and independent
  identically distributed marks, independent of `η`, form an independent `Q`-marking.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §5.2, Definition 5.3, equation
(5.6), Propositions 5.4 and 5.5, Theorem 5.6. (`LP §5.2 Def 5.3, Prop 5.4–5.5, Thm 5.6`.)

**Proof formalization notes.**
* Definition 5.3 asks that "the conditional distribution of `(y n)_{n ≤ m}` given `κ = m` and
  `(x n)_{n ≤ m}` is that of independent random variables with distributions `K(x n, ·)`",
  for every `m ∈ ℕ ∪ {∞}`. This is formalised with Mathlib's `HasCondDistrib` under the
  measure restricted to the event `{κ = m}`, for the points and marks indexed by
  `{n // n < m}`, and with the product kernel `markKernel K ι : x ↦ ⨂ᵢ K(x i, ·)`.
* `IsMarking.of_hasCondDistrib` gives the convenient sufficient condition that the whole
  sequence of marks has conditional distribution `⨂ₙ K(x n, ·)` given `(κ, (x n)ₙ)`.
* `λ ⊗ K` is Mathlib's `Measure.compProd`, notation `λ ⊗ₘ K`.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapter 5: "The general marking
theorem (Theorem 5.6; see also Proposition 6.16) is due to Prékopa. A special case was proved
by Doob."
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {mY : MeasurableSpace Y} {P : Measure Ω} {K : Kernel X Y} [IsMarkovKernel K]
  {κ : Ω → ℕ∞} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}

local notation "Idx" m:max => {n : ℕ // ((n : ℕ∞) < m)}

/-! ### The product kernel -/

/-- For a probability kernel `K` from `X` to `Y`, the product measure `⨂ᵢ K(x i, ·)` depends
measurably on the family of points `x : ι → X`. -/
lemma measurable_infinitePi_kernel (K : Kernel X Y) [IsMarkovKernel K] (ι : Type*) :
    Measurable fun x : ι → X => Measure.infinitePi fun i => K (x i) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  have heq : (fun x : ι → X => Measure.infinitePi (fun i => K (x i)) ((s : Set ι).pi t)) =
      fun x => ∏ i ∈ s, K (x i) (t i) :=
    funext fun x => Measure.infinitePi_pi _ (fun i _ => ht' i)
  rw [heq]
  exact Finset.measurable_prod _ fun i _ =>
    (Kernel.measurable_coe K (ht' i)).comp (measurable_pi_apply i)

/-- The **product kernel** `x ↦ ⨂ᵢ K(x i, ·)` from `ι → X` to `ι → Y`: given the points
`(x i)`, the marks are independent and the `i`-th mark has distribution `K(x i, ·)`
(Last–Penrose Definition 5.3 and equation (5.6)). -/
noncomputable def markKernel (K : Kernel X Y) [IsMarkovKernel K] (ι : Type*) :
    Kernel (ι → X) (ι → Y) where
  toFun x := Measure.infinitePi fun i => K (x i)
  measurable' := measurable_infinitePi_kernel K ι

@[simp]
lemma markKernel_apply (K : Kernel X Y) [IsMarkovKernel K] (ι : Type*) (x : ι → X) :
    markKernel K ι x = Measure.infinitePi fun i => K (x i) := by
  rfl

instance isMarkovKernel_markKernel (K : Kernel X Y) [IsMarkovKernel K] (ι : Type*) :
    IsMarkovKernel (markKernel K ι) := by
  refine ⟨fun x => ?_⟩
  rw [markKernel_apply]
  infer_instance

/-- The coordinates in a subset of indices of a product measure have the product law. -/
private lemma infinitePi_map_subtype {ι Z : Type*} [MeasurableSpace Z] (ν : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (ν i)] (p : ι → Prop) :
    (Measure.infinitePi ν).map (fun b (i : {i // p i}) => b i) =
      Measure.infinitePi fun i : {i // p i} => ν i :=
  Measure.infinitePi_map_restrict' ν (I := {i | p i})

/-! ### Markings -/

/-- **`K`-marking** (Last–Penrose Definition 5.3). The random elements `y 0, y 1, …` of `Y`
are marks for the points of the proper point process `∑_{n < κ} δ_{x n}` according to the
probability kernel `K`: for every `m ∈ ℕ ∪ {∞}`, on the event `{κ = m}`, the conditional
distribution of `(y n)_{n < m}` given `(x n)_{n < m}` is the product `⨂_{n < m} K(x n, ·)`.
The marked process is `marking κ x y = ∑_{n < κ} δ_{(x n, y n)}`. -/
structure IsMarking (K : Kernel X Y) [IsMarkovKernel K] (κ : Ω → ℕ∞) (x : ℕ → Ω → X)
    (y : ℕ → Ω → Y) (P : Measure Ω) : Prop where
  /-- Constitutive (LP §2.1, Def 2.4): the number of points is a random variable. -/
  measurable_count : Measurable κ
  /-- Constitutive (LP §2.1, Def 2.4): the points are random elements of `X`. -/
  measurable_point : ∀ n, Measurable (x n)
  /-- Constitutive (LP §5.2, Def 5.3): the marks are random elements of `Y`. -/
  measurable_mark : ∀ n, Measurable (y n)
  /-- Constitutive (LP §5.2, Def 5.3): given `κ = m` and `(x n)_{n < m}`, the marks
  `(y n)_{n < m}` are independent with distributions `K(x n, ·)`. -/
  hasCondDistrib : ∀ m : ℕ∞,
    HasCondDistrib (fun ω (n : {n : ℕ // (n : ℕ∞) < m}) => y n ω)
      (fun ω (n : {n : ℕ // (n : ℕ∞) < m}) => x n ω)
      (markKernel K {n : ℕ // (n : ℕ∞) < m}) (P.restrict {ω | κ ω = m})

/-- The marked point process `∑_{n < κ} δ_{(x n, y n)}` on `X × Y` (Last–Penrose (5.5)). -/
noncomputable def marking [MeasurableSpace X] [MeasurableSpace Y] (κ : Ω → ℕ∞) (x : ℕ → Ω → X)
    (y : ℕ → Ω → Y) : Ω → Measure (X × Y) :=
  fun ω => sumDirac (κ ω) (fun n => (x n ω, y n ω))

/-- The projection of the marked process to `X` is the original process. -/
lemma marking_map_fst (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Y) (ω : Ω) :
    (marking κ x y ω).map Prod.fst = sumDirac (κ ω) (fun n => x n ω) := by
  exact sumDirac_map _ _ measurable_fst

/-- A `K`-marking is a point process on `X × Y` (Last–Penrose Proposition 5.5). -/
lemma IsMarking.isPointProcess (h : IsMarking K κ x y P) : IsPointProcess (marking κ x y) := by
  exact isPointProcess_sumDirac h.measurable_count fun n =>
    (h.measurable_point n).prodMk (h.measurable_mark n)

/-- Sufficient condition for a `K`-marking: given the number of points and the whole sequence
of points, the whole sequence of marks has conditional distribution `⨂ₙ K(x n, ·)`. -/
theorem IsMarking.of_hasCondDistrib
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: `κ`, `x n`, `y n` are random elements; LP Def 2.4, Def 5.3
    (hκ : Measurable κ) (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    -- USER-INPUT: conditional law of the marks given the points; LP Def 5.3, (5.6)
    (h : HasCondDistrib (fun ω n => y n ω) (fun ω => (κ ω, fun n => x n ω))
      ((markKernel K ℕ).comap Prod.snd measurable_snd : Kernel (ℕ∞ × (ℕ → X)) (ℕ → Y)) P) :
    IsMarking K κ x y P := by
  refine ⟨hκ, hx, hy, fun m => ?_⟩
  have hS : MeasurableSet {ω | κ ω = m} := hκ (measurableSet_singleton m)
  have hX : Measurable fun ω (n : Idx m) => x n ω := measurable_pi_iff.mpr fun n => hx n
  have hY : Measurable fun ω (n : Idx m) => y n ω := measurable_pi_iff.mpr fun n => hy n
  have hW : Measurable fun ω => (κ ω, fun n => x n ω) := hκ.prodMk (measurable_pi_iff.mpr hx)
  have hr : Measurable fun b : ℕ → Y => fun n : Idx m => b n :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply _
  have hrX : Measurable fun a : ℕ → X => fun n : Idx m => a n :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply _
  have key : ∀ G : ((Idx m) → X) × ((Idx m) → Y) → ℝ≥0∞, Measurable G →
      ∫⁻ ω in {ω | κ ω = m}, G (fun n => x n ω, fun n => y n ω) ∂P =
        ∫⁻ ω in {ω | κ ω = m}, ∫⁻ c, G (fun n => x n ω, c)
          ∂(Measure.infinitePi fun n : Idx m => K (x n ω)) ∂P := by
    intro G hG
    have hpS : MeasurableSet {p : (ℕ∞ × (ℕ → X)) × (ℕ → Y) | p.1.1 = m} :=
      (measurable_fst.comp measurable_fst) (measurableSet_singleton m)
    have hF : Measurable fun p : (ℕ∞ × (ℕ → X)) × (ℕ → Y) =>
        if p.1.1 = m then G (fun n : Idx m => p.1.2 n, fun n : Idx m => p.2 n) else 0 :=
      Measurable.ite hpS
        (hG.comp ((hrX.comp (measurable_snd.comp measurable_fst)).prodMk
          (hr.comp measurable_snd))) measurable_const
    calc ∫⁻ ω in {ω | κ ω = m}, G (fun n => x n ω, fun n => y n ω) ∂P
        = ∫⁻ ω, {ω | κ ω = m}.indicator (fun ω => G (fun n => x n ω, fun n => y n ω)) ω ∂P :=
          (lintegral_indicator hS _).symm
      _ = ∫⁻ ω, (fun p : (ℕ∞ × (ℕ → X)) × (ℕ → Y) =>
            if p.1.1 = m then G (fun n : Idx m => p.1.2 n, fun n : Idx m => p.2 n) else 0)
            ((κ ω, fun n => x n ω), fun n => y n ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hω : κ ω = m <;> simp [hω]
      _ = _ := HasLaw.lintegral_comp h hF.aemeasurable
      _ = _ := Measure.lintegral_compProd hF
      _ = _ := lintegral_map hF.lintegral_kernel_prod_right' hW
      _ = ∫⁻ ω, {ω | κ ω = m}.indicator (fun ω => ∫⁻ b, G (fun n => x n ω, fun n : Idx m => b n)
            ∂(Measure.infinitePi fun n => K (x n ω))) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hω : κ ω = m <;> simp [hω]
      _ = _ := lintegral_indicator hS _
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          rw [← infinitePi_map_subtype (fun n => K (x n ω)) (fun n : ℕ => (n : ℕ∞) < m)]
          exact (lintegral_map (hG.comp (measurable_const.prodMk measurable_id)) hr).symm
  have hA1 : ∀ A : Set (((Idx m) → X) × ((Idx m) → Y)), MeasurableSet A →
      Measurable (A.indicator (1 : ((Idx m) → X) × ((Idx m) → Y) → ℝ≥0∞)) :=
    fun A hA => measurable_one.indicator hA
  refine HasLaw.mk (hX.prodMk hY).aemeasurable ?_
  ext A hA
  calc ((P.restrict {ω | κ ω = m}).map fun ω => (fun (n : Idx m) => x n ω,
        fun (n : Idx m) => y n ω)) A
      = ∫⁻ q, A.indicator 1 q ∂((P.restrict {ω | κ ω = m}).map fun ω =>
          (fun (n : Idx m) => x n ω, fun (n : Idx m) => y n ω)) :=
        (lintegral_indicator_one hA).symm
    _ = ∫⁻ ω in {ω | κ ω = m}, A.indicator 1 (fun (n : Idx m) => x n ω,
          fun (n : Idx m) => y n ω) ∂P := lintegral_map (hA1 A hA) (hX.prodMk hY)
    _ = _ := key _ (hA1 A hA)
    _ = ∫⁻ a, ∫⁻ c, A.indicator 1 (a, c) ∂(markKernel K (Idx m) a)
          ∂((P.restrict {ω | κ ω = m}).map fun ω (n : Idx m) => x n ω) :=
        (lintegral_map ((hA1 A hA).lintegral_kernel_prod_right'
          (κ := markKernel K (Idx m))) hX).symm
    _ = _ := (Measure.lintegral_compProd (hA1 A hA)).symm
    _ = _ := lintegral_indicator_one hA

/-- **Independent `Q`-marking** (Last–Penrose Definition 5.3): independent marks with common
distribution `Q`, independent of the points, form a `K`-marking for the constant kernel
`K(x, ·) = Q`. -/
theorem isMarking_const_of_indepFun
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P]
    -- USER-INPUT: the mark distribution `Q` is a probability measure; LP Def 5.3
    {Q : Measure Y} [IsProbabilityMeasure Q]
    -- USER-INPUT: `κ`, `x n`, `y n` are random elements; LP Def 2.4, Def 5.3
    (hκ : Measurable κ) (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    -- USER-INPUT: the marks are independent with distribution `Q`; LP Def 5.3
    (hyQ : ∀ n, HasLaw (y n) Q P) (hy_indep : iIndepFun y P)
    -- USER-INPUT: the marks are independent of the points; LP Def 5.3
    (hindep : IndepFun (fun ω => (κ ω, fun n => x n ω)) (fun ω n => y n ω) P) :
    IsMarking (Kernel.const X Q) κ x y P := by
  refine IsMarking.of_hasCondDistrib hκ hx hy ?_
  have hW : Measurable fun ω => (κ ω, fun n => x n ω) := hκ.prodMk (measurable_pi_iff.mpr hx)
  have hYall : Measurable fun ω n => y n ω := measurable_pi_iff.mpr hy
  have hK : ((markKernel (Kernel.const X Q) ℕ).comap Prod.snd measurable_snd :
      Kernel (ℕ∞ × (ℕ → X)) (ℕ → Y)) = Kernel.const _ (Measure.infinitePi fun _ : ℕ => Q) := by
    ext1 w
    simp only [Kernel.comap_apply, markKernel_apply, Kernel.const_apply]
  have hlaw : P.map (fun ω n => y n ω) = Measure.infinitePi fun _ : ℕ => Q := by
    rw [hy_indep.map_fun_eq_infinitePi_map hy]
    congr 1
    funext n
    exact (hyQ n).map_eq
  refine HasLaw.mk (hW.prodMk hYall).aemeasurable ?_
  rw [hK, Measure.compProd_const, ← hlaw]
  exact (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hYall.aemeasurable).1 hindep

/-- **A probability space supporting a `K`-marking** (Last–Penrose (5.6)). On the extension
`Ω × (ℕ → Y)` with the measure `P̃(d(ω, y)) = K̃(ω, dy) P(dω)`,
`K̃(ω, ·) = ⨂ₙ K(x n ω, ·)`, the coordinates `y n` are a `K`-marking of the points
`x n`. -/
theorem isMarking_compProd
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: `κ` and the `x n` are random elements; LP Def 2.4
    (hκ : Measurable κ) (hx : ∀ n, Measurable (x n)) :
    IsMarking K (fun p : Ω × (ℕ → Y) => κ p.1) (fun n (p : Ω × (ℕ → Y)) => x n p.1)
      (fun n (p : Ω × (ℕ → Y)) => p.2 n)
      (P ⊗ₘ (markKernel K ℕ).comap (fun ω n => x n ω) (measurable_pi_iff.mpr hx)) := by
  have hW : Measurable fun ω => (κ ω, fun n => x n ω) := hκ.prodMk (measurable_pi_iff.mpr hx)
  refine IsMarking.of_hasCondDistrib (hκ.comp measurable_fst)
    (fun n => (hx n).comp measurable_fst) (fun n => (measurable_pi_apply n).comp measurable_snd) ?_
  have hbase : HasCondDistrib Prod.snd Prod.fst
      (((markKernel K ℕ).comap Prod.snd measurable_snd :
        Kernel (ℕ∞ × (ℕ → X)) (ℕ → Y)).comap (fun ω => (κ ω, fun n => x n ω)) hW)
      (P ⊗ₘ (markKernel K ℕ).comap (fun ω n => x n ω) (measurable_pi_iff.mpr hx)) := by
    refine HasLaw.mk (measurable_fst.prodMk measurable_snd).aemeasurable ?_
    have hid : (fun ω : Ω × (ℕ → Y) => (ω.1, ω.2)) = id := rfl
    have hfst : (P ⊗ₘ (markKernel K ℕ).comap (fun ω n => x n ω)
        (measurable_pi_iff.mpr hx)).map Prod.fst = P := Measure.fst_compProd _ _
    rw [hid, Measure.map_id, hfst]
    rfl
  exact hbase.comp_right

/-! ### Propositions 5.4 and 5.5 -/

/-- A countable sum of measurable `[0, ∞]`-valued functions is measurable. -/
private lemma measurable_tsum_ennreal' {ι Z : Type*} [MeasurableSpace Z] [Countable ι]
    {f : ι → Z → ℝ≥0∞} (h : ∀ i, Measurable (f i)) : Measurable fun z => ∑' i, f i z := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun i _ => h i

/-- `∫ f d(∑_{n < k} δ_{z n}) = ∑_{n < k} f (z n)`, as a sum over the subtype. -/
private lemma lintegral_sumDirac' {Z : Type*} [MeasurableSpace Z] (k : ℕ∞) (z : ℕ → Z)
    {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂(sumDirac k z) = ∑' n : Idx k, f (z n) := by
  rw [sumDirac, lintegral_sum_measure]
  simp_rw [lintegral_dirac' _ hf]

/-- `(∑_{n < k} δ_{z n})(B) = ∑_{n < k} 1_B (z n)`, as a sum over the subtype. -/
private lemma sumDirac_apply' {Z : Type*} [MeasurableSpace Z] (k : ℕ∞) (z : ℕ → Z)
    {B : Set Z} (hB : MeasurableSet B) :
    sumDirac k z B = ∑' n : Idx k, B.indicator 1 (z n) := by
  rw [sumDirac, Measure.sum_apply _ hB]
  simp_rw [Measure.dirac_apply' _ hB]

/-- Splitting a Lebesgue integral along the events `{κ = m}`, `m ∈ ℕ ∪ {∞}`. -/
private lemma lintegral_eq_tsum_setLIntegral (hκ : Measurable κ) (P : Measure Ω)
    (F : Ω → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂P = ∑' m : ℕ∞, ∫⁻ ω in {ω | κ ω = m}, F ω ∂P := by
  have hU : (⋃ m : ℕ∞, {ω | κ ω = m}) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨κ ω, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint fun m : ℕ∞ => {ω | κ ω = m}) := by
    intro i j hij
    exact Set.disjoint_left.2 fun ω (hi : κ ω = i) (hj : κ ω = j) => hij (hi.symm.trans hj)
  calc ∫⁻ ω, F ω ∂P = ∫⁻ ω in ⋃ m : ℕ∞, {ω | κ ω = m}, F ω ∂P := by
        rw [hU, Measure.restrict_univ]
    _ = _ := lintegral_iUnion (fun m => hκ (measurableSet_singleton m)) hd F

/-- An exhausting increasing sequence of finite sets of indices `n < m`. -/
private lemma exists_finset_exhaust (m : ℕ∞) :
    ∃ s : ℕ → Finset (Idx m), Monotone s ∧ ∀ t, ∃ N, t ⊆ s N := by
  classical
  refine ⟨fun N => (Finset.range N).subtype fun n : ℕ => (n : ℕ∞) < m,
    fun N M hNM j hj => ?_, fun t => ⟨t.sup fun j => j.1 + 1, fun j hj => ?_⟩⟩
  · rw [Finset.mem_subtype, Finset.mem_range] at hj ⊢
    exact lt_of_lt_of_le hj hNM
  · rw [Finset.mem_subtype, Finset.mem_range]
    exact Nat.lt_of_succ_le (Finset.le_sup (f := fun j : Idx m => j.1 + 1) hj)

/-- The key computation of Last–Penrose Proposition 5.4: for independent coordinates,
`∫ exp(-∑ⱼ fⱼ(bⱼ)) d(⨂ⱼ νⱼ)(b) = exp(-∑ⱼ (-log ∫ e^{-fⱼ} dνⱼ))`. -/
private lemma lintegral_expNeg_tsum_infinitePi {J Z : Type*} [MeasurableSpace Z]
    (ν : J → Measure Z) [∀ j, IsProbabilityMeasure (ν j)] {f : J → Z → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (s : ℕ → Finset J) (hs : Monotone s)
    (hcov : ∀ t : Finset J, ∃ N, t ⊆ s N) :
    ∫⁻ b, expNeg (∑' j, f j (b j)) ∂(Measure.infinitePi ν) =
      expNeg (∑' j, negLog (∫⁻ z, expNeg (f j z) ∂(ν j))) := by
  have hmeas : ∀ j, Measurable fun b : J → Z => expNeg (f j (b j)) :=
    fun j => (measurable_expNeg.comp (hf j)).comp (measurable_pi_apply j)
  have hle : ∀ j, ∫⁻ z, expNeg (f j z) ∂(ν j) ≤ 1 := fun j =>
    (lintegral_mono fun z => expNeg_le_one _).trans (by simp)
  have hind : iIndepFun (fun j (b : J → Z) => expNeg (f j (b j))) (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (X := fun j z => expNeg (f j z)) fun j => measurable_expNeg.comp (hf j)
  have hfin : ∀ N, ∫⁻ b, expNeg (∑ j ∈ s N, f j (b j)) ∂(Measure.infinitePi ν) =
      expNeg (∑ j ∈ s N, negLog (∫⁻ z, expNeg (f j z) ∂(ν j))) := by
    intro N
    simp_rw [expNeg_sum]
    refine (lintegral_prod_eq_prod_lintegral_of_indepFun (s N) _ hind hmeas).trans
      (Finset.prod_congr rfl fun j _ => ?_)
    rw [expNeg_negLog (hle j)]
    exact (measurePreserving_eval_infinitePi ν j).lintegral_comp (measurable_expNeg.comp (hf j))
  have hm : ∀ N, Measurable fun b : J → Z => expNeg (∑ j ∈ s N, f j (b j)) := fun N =>
    measurable_expNeg.comp
      ((s N).measurable_fun_sum fun j _ => (hf j).comp (measurable_pi_apply j))
  have h1 : ∫⁻ _ : J → Z, (1 : ℝ≥0∞) ∂(Measure.infinitePi ν) ≠ ∞ := by simp
  simp_rw [ENNReal.tsum_eq_iSup_sum' s hcov, expNeg_iSup]
  calc ∫⁻ b, ⨅ N, expNeg (∑ j ∈ s N, f j (b j)) ∂(Measure.infinitePi ν)
      = ⨅ N, ∫⁻ b, expNeg (∑ j ∈ s N, f j (b j)) ∂(Measure.infinitePi ν) :=
        lintegral_iInf hm
          (fun N M hNM b => expNeg_antitone (Finset.sum_le_sum_of_subset (hs hNM)))
          (ne_top_of_le_ne_top h1 (lintegral_mono fun b => expNeg_le_one _))
    _ = _ := iInf_congr hfin

/-- On the event `{κ = m}`, integrating a function of the points and marks with indices
`n < m` amounts to integrating the marks against `⨂_{n < m} K(x n, ·)`. -/
private lemma IsMarking.setLIntegral_comp [SFinite P] (h : IsMarking K κ x y P) (m : ℕ∞)
    {F : ((Idx m) → X) × ((Idx m) → Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in {ω | κ ω = m}, F (fun n => x n ω, fun n => y n ω) ∂P =
      ∫⁻ ω in {ω | κ ω = m}, ∫⁻ b, F (fun n => x n ω, b)
        ∂(Measure.infinitePi fun n : Idx m => K (x n ω)) ∂P := by
  have hX : Measurable fun ω (n : Idx m) => x n ω :=
    measurable_pi_iff.mpr fun n => h.measurable_point n
  have hG : Measurable fun a => ∫⁻ b, F (a, b) ∂(markKernel K (Idx m) a) :=
    hF.lintegral_kernel_prod_right'
  calc _ = ∫⁻ p, F p ∂(((P.restrict {ω | κ ω = m}).map fun ω (n : Idx m) => x n ω) ⊗ₘ
        markKernel K (Idx m)) := HasLaw.lintegral_comp (h.hasCondDistrib m) hF.aemeasurable
    _ = ∫⁻ a, ∫⁻ b, F (a, b) ∂(markKernel K (Idx m) a)
          ∂((P.restrict {ω | κ ω = m}).map fun ω (n : Idx m) => x n ω) :=
        Measure.lintegral_compProd hF
    _ = _ := lintegral_map hG hX

/-- `∫ 1_C(a, b) μ(db) = μ(C_a)`. -/
private lemma lintegral_indicator_prodMk (μ : Measure Y) (a : X) {C : Set (X × Y)}
    (hC : MeasurableSet C) :
    ∫⁻ b, C.indicator 1 (a, b) ∂μ = μ (Prod.mk a ⁻¹' C) := by
  rw [← lintegral_indicator_one (measurable_prodMk_left hC)]
  rfl

/-- The function `u*(x) = -log ∫ e^{-u(x, y)} K(x, dy)` of Last–Penrose (5.8) is
measurable. -/
lemma measurable_negLog_lintegral_expNeg (K : Kernel X Y) [IsMarkovKernel K]
    {u : X × Y → ℝ≥0∞} (hu : Measurable u) :
    Measurable fun a => negLog (∫⁻ b, expNeg (u (a, b)) ∂(K a)) := by
  have h1 : Measurable fun p : X × Y => expNeg (u p) := measurable_expNeg.comp hu
  exact measurable_negLog.comp (h1.lintegral_kernel_prod_right' (κ := K))

/-- **Last–Penrose Proposition 5.4.** The Laplace functional of a `K`-marking `ξ` of a proper
point process `η` is `L_ξ(u) = L_η(u*)`, where `u*(x) = -log ∫ e^{-u(x, y)} K(x, dy)`. -/
theorem IsMarking.laplaceFunctional_eq
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: the marks `y n` are a `K`-marking of the points `x n`; LP Prop 5.4
    (h : IsMarking K κ x y P) {u : X × Y → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Prop 5.4
    (hu : Measurable u) :
    laplaceFunctional (marking κ x y) P u =
      laplaceFunctional (fun ω => sumDirac (κ ω) (fun n => x n ω)) P
        (fun a => negLog (∫⁻ b, expNeg (u (a, b)) ∂(K a))) := by
  have hus := measurable_negLog_lintegral_expNeg K hu
  simp only [laplaceFunctional]
  rw [lintegral_eq_tsum_setLIntegral h.measurable_count P,
    lintegral_eq_tsum_setLIntegral h.measurable_count P]
  refine tsum_congr fun m => ?_
  obtain ⟨s, hs, hcov⟩ := exists_finset_exhaust m
  have hS : MeasurableSet {ω | κ ω = m} := h.measurable_count (measurableSet_singleton m)
  have hF : Measurable fun p : ((Idx m) → X) × ((Idx m) → Y) =>
      expNeg (∑' n, u (p.1 n, p.2 n)) :=
    measurable_expNeg.comp (measurable_tsum_ennreal' fun n => hu.comp
      (((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)))
  calc ∫⁻ ω in {ω | κ ω = m}, expNeg (∫⁻ p, u p ∂(marking κ x y ω)) ∂P
      = ∫⁻ ω in {ω | κ ω = m}, expNeg (∑' n : Idx m, u (x n ω, y n ω)) ∂P := by
        refine setLIntegral_congr_fun hS fun ω (hω : κ ω = m) => ?_
        simp only [marking]
        rw [hω, lintegral_sumDirac' _ _ hu]
    _ = ∫⁻ ω in {ω | κ ω = m}, ∫⁻ b, expNeg (∑' n : Idx m, u (x n ω, b n))
          ∂(Measure.infinitePi fun n : Idx m => K (x n ω)) ∂P := h.setLIntegral_comp m hF
    _ = ∫⁻ ω in {ω | κ ω = m},
          expNeg (∑' n : Idx m, negLog (∫⁻ b, expNeg (u (x n ω, b)) ∂(K (x n ω)))) ∂P := by
        refine lintegral_congr fun ω => ?_
        exact lintegral_expNeg_tsum_infinitePi _ (f := fun (n : Idx m) b => u (x n ω, b))
          (fun n => hu.comp measurable_prodMk_left) s hs hcov
    _ = _ := by
        refine setLIntegral_congr_fun hS fun ω (hω : κ ω = m) => ?_
        rw [hω, lintegral_sumDirac' _ _ hus]

/-- **Last–Penrose Proposition 5.5**, in the form (5.9): the intensity measure of a
`K`-marking of `η` is `C ↦ ∬ 1_C(x, y) K(x, dy) λ(dx)`, where `λ` is the intensity measure of
`η`. -/
theorem IsMarking.intensity_apply
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: the marks `y n` are a `K`-marking of the points `x n`; LP Prop 5.5
    (h : IsMarking K κ x y P) {C : Set (X × Y)}
    -- USER-INPUT: `C` is measurable; LP Prop 5.5
    (hC : MeasurableSet C) :
    intensity (marking κ x y) P C =
      ∫⁻ a, K a (Prod.mk a ⁻¹' C) ∂(intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P) := by
  have hη := isPointProcess_sumDirac h.measurable_count h.measurable_point
  have hg : Measurable fun a => K a (Prod.mk a ⁻¹' C) := Kernel.measurable_kernel_prodMk_left hC
  rw [h.isPointProcess.intensity_apply P hC,
    ← lintegral_lintegral_eq_lintegral_intensity hη.measurable.aemeasurable hg,
    lintegral_eq_tsum_setLIntegral h.measurable_count P,
    lintegral_eq_tsum_setLIntegral h.measurable_count P]
  refine tsum_congr fun m => ?_
  have hS : MeasurableSet {ω | κ ω = m} := h.measurable_count (measurableSet_singleton m)
  have hi : ∀ n : Idx m, Measurable fun p : ((Idx m) → X) × ((Idx m) → Y) =>
      C.indicator (1 : X × Y → ℝ≥0∞) (p.1 n, p.2 n) := fun n =>
    (measurable_one.indicator hC).comp (((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd))
  have hF : Measurable fun p : ((Idx m) → X) × ((Idx m) → Y) =>
      ∑' n, C.indicator (1 : X × Y → ℝ≥0∞) (p.1 n, p.2 n) := measurable_tsum_ennreal' hi
  calc ∫⁻ ω in {ω | κ ω = m}, marking κ x y ω C ∂P
      = ∫⁻ ω in {ω | κ ω = m}, ∑' n : Idx m, C.indicator 1 (x n ω, y n ω) ∂P := by
        refine setLIntegral_congr_fun hS fun ω (hω : κ ω = m) => ?_
        simp only [marking]
        rw [hω, sumDirac_apply' _ _ hC]
    _ = ∫⁻ ω in {ω | κ ω = m}, ∫⁻ b, ∑' n : Idx m, C.indicator 1 (x n ω, b n)
          ∂(Measure.infinitePi fun n : Idx m => K (x n ω)) ∂P := h.setLIntegral_comp m hF
    _ = ∫⁻ ω in {ω | κ ω = m}, ∑' n : Idx m, K (x n ω) (Prod.mk (x n ω) ⁻¹' C) ∂P := by
        refine lintegral_congr fun ω => ?_
        have hmeas : ∀ n : Idx m, AEMeasurable
            (fun b : (Idx m) → Y => C.indicator (1 : X × Y → ℝ≥0∞) (x n ω, b n))
            (Measure.infinitePi fun n : Idx m => K (x n ω)) := fun n =>
          ((measurable_one.indicator hC).comp
            (measurable_const.prodMk (measurable_pi_apply n))).aemeasurable
        rw [lintegral_tsum hmeas]
        refine tsum_congr fun n => ?_
        rw [← lintegral_indicator_prodMk _ _ hC]
        exact (measurePreserving_eval_infinitePi (fun n : Idx m => K (x n ω)) n).lintegral_comp
          ((measurable_one.indicator hC).comp measurable_prodMk_left)
    _ = _ := by
        refine setLIntegral_congr_fun hS fun ω (hω : κ ω = m) => ?_
        rw [hω, lintegral_sumDirac' _ _ hg]

/-- The intensity measure of a proper point process on a finite measure space is s-finite. -/
lemma sFinite_intensity_sumDirac [IsFiniteMeasure P] (hκ : Measurable κ)
    (hx : ∀ n, Measurable (x n)) :
    SFinite (intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P) := by
  have hη := isPointProcess_sumDirac hκ hx
  have heq : intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P =
      Measure.sum fun n : ℕ => (P.restrict {ω | (n : ℕ∞) < κ ω}).map (x n) := by
    ext B hB
    rw [hη.intensity_apply P hB, Measure.sum_apply _ hB]
    simp_rw [sumDirac_apply _ _ hB]
    refine (lintegral_tsum fun (n : ℕ) => (Measurable.ite
      (hκ (MeasurableSet.of_discrete (s := {k : ℕ∞ | (n : ℕ∞) < k})))
      ((measurable_one.indicator hB : Measurable (B.indicator (1 : X → ℝ≥0∞))).comp (hx n))
      measurable_const).aemeasurable).trans (tsum_congr fun n => ?_)
    have hS : MeasurableSet {ω | (n : ℕ∞) < κ ω} :=
      hκ (MeasurableSet.of_discrete (s := {k : ℕ∞ | (n : ℕ∞) < k}))
    rw [Measure.map_apply (hx n) hB, Measure.restrict_apply (hx n hB),
      ← lintegral_indicator_one ((hx n hB).inter hS)]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : (n : ℕ∞) < κ ω <;> by_cases h2 : x n ω ∈ B <;>
      simp [h1, h2]
  rw [heq]
  infer_instance

/-- **Last–Penrose Proposition 5.5.** The intensity measure of a `K`-marking of a proper point
process with intensity measure `λ` is `λ ⊗ K`. -/
theorem IsMarking.intensity_eq
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: the marks `y n` are a `K`-marking of the points `x n`; LP Prop 5.5
    (h : IsMarking K κ x y P) :
    intensity (marking κ x y) P =
      (intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P) ⊗ₘ K := by
  have := sFinite_intensity_sumDirac (P := P) h.measurable_count h.measurable_point
  ext C hC
  rw [h.intensity_apply hC, Measure.compProd_apply hC]

/-! ### The marking theorem -/

/-- **Marking theorem** (Last–Penrose Theorem 5.6). A `K`-marking of a proper Poisson process
with intensity measure `Λ` is a Poisson process on `X × Y` with intensity measure `Λ ⊗ K`.
The book assumes `Λ` s-finite; this is automatic here, because the intensity measure of a
proper point process is s-finite (`sFinite_intensity_sumDirac`). -/
theorem IsMarking.isPoissonProcess {Λ : Measure X}
    -- USER-INPUT: the marks `y n` are a `K`-marking of the points `x n`; LP Thm 5.6
    (h : IsMarking K κ x y P)
    -- USER-INPUT: `∑_{n < κ} δ_{x n}` is a Poisson process with intensity `Λ`; LP Thm 5.6
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) :
    IsPoissonProcess (marking κ x y) (Λ ⊗ₘ K) P := by
  have := hη.isProbabilityMeasure
  have hΛ : SFinite Λ := by
    rw [← hη.intensity_eq]
    exact sFinite_intensity_sumDirac h.measurable_count h.measurable_point
  refine isPoissonProcess_of_laplaceFunctional h.isPointProcess fun u hu => ?_
  have hus := measurable_negLog_lintegral_expNeg K hu
  have hm : Measurable fun p : X × Y => 1 - expNeg (u p) :=
    measurable_const.sub (measurable_expNeg.comp hu)
  rw [h.laplaceFunctional_eq hu, hη.laplaceFunctional_eq hus, Measure.lintegral_compProd hm]
  congr 1
  refine lintegral_congr fun a => ?_
  have hg : Measurable fun b => expNeg (u (a, b)) :=
    measurable_expNeg.comp (hu.comp measurable_prodMk_left)
  have hle : ∫⁻ b, expNeg (u (a, b)) ∂(K a) ≤ 1 :=
    (lintegral_mono fun b => expNeg_le_one _).trans (by simp)
  rw [expNeg_negLog hle, lintegral_sub hg (ne_top_of_le_ne_top one_ne_top hle)
    (ae_of_all _ fun b => expNeg_le_one _)]
  simp

/-- The points of a marked Poisson process whose marks lie in a measurable set `C` form a
Poisson process with intensity measure `K(x, C) Λ(dx)` (Last–Penrose §5.3). -/
theorem IsMarking.isPoissonProcess_restrict_map {Λ : Measure X}
    -- USER-INPUT: the marks `y n` are a `K`-marking of the points `x n`; LP Thm 5.8
    (h : IsMarking K κ x y P)
    -- USER-INPUT: `∑_{n < κ} δ_{x n}` is a Poisson process with intensity `Λ`; LP Thm 5.8
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) {C : Set Y}
    -- USER-INPUT: the mark set `C` is measurable; LP Thm 5.8
    (hC : MeasurableSet C) :
    IsPoissonProcess (fun ω => ((marking κ x y ω).restrict (Prod.snd ⁻¹' C)).map Prod.fst)
      (Λ.withDensity fun a => K a C) P := by
  have hΛ : SFinite Λ := by
    rw [← hη.intensity_eq]
    have := hη.isProbabilityMeasure
    exact sFinite_intensity_sumDirac h.measurable_count h.measurable_point
  have hres := ((h.isPoissonProcess hη).restrict (measurable_snd hC)).map measurable_fst
  have heq : (((Λ ⊗ₘ K).restrict (Prod.snd ⁻¹' C)).map Prod.fst) =
      Λ.withDensity fun a => K a C := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
      ← Set.prod_eq, Measure.compProd_apply_prod hB hC, withDensity_apply _ hB]
  rw [← heq]
  exact hres

/-- **Last–Penrose Theorem 5.8**, for a general mark space: if `ξ` is a `K`-marking of a
proper Poisson process and the mark sets `C i` are pairwise disjoint, then the point processes
`ξ(· × C i)` are independent (Poisson processes, by `isPoissonProcess_restrict_map`). -/
theorem IsMarking.iIndepFun_restrict_map {ι : Type*} {Λ : Measure X}
    -- USER-INPUT: the marks `y n` are a `K`-marking of the points `x n`; LP Thm 5.8
    (h : IsMarking K κ x y P)
    -- USER-INPUT: `∑_{n < κ} δ_{x n}` is a Poisson process with intensity `Λ`; LP Thm 5.8
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) {C : ι → Set Y}
    -- USER-INPUT: the mark sets are measurable; LP Thm 5.8
    (hC : ∀ i, MeasurableSet (C i))
    -- USER-INPUT: the mark sets are pairwise disjoint; LP Thm 5.8
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun i ω => ((marking κ x y ω).restrict (Prod.snd ⁻¹' C i)).map Prod.fst) P := by
  have hi := (h.isPoissonProcess hη).iIndepFun_restrict (C := fun i => Prod.snd ⁻¹' C i)
    (fun i => measurable_snd (hC i)) (fun i j hij => Disjoint.preimage Prod.snd (hdisj hij))
  exact hi.comp (fun _ => Measure.map Prod.fst) (fun _ => Measure.measurable_map _ measurable_fst)

end StatLean.TimeSeries.PointProcess
