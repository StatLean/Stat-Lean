import StatLean.TimeSeries.PointProcess.Campbell

/-!
# The Laplace functional and the distribution of a point process

The *distribution* of a point process `η` is the law `P.map η` on the space of measures. Its
**Laplace functional** is `L_η(u) = E[exp(-∫ u dη)]`, `u : X → [0, ∞]` measurable. This file
proves **Last–Penrose Proposition 2.10**: for point processes `η` and `η'`, possibly defined on
different probability spaces, the following are equivalent:

* (i) `η` and `η'` have the same distribution;
* (ii) `(η(B₁), …, η(B_m))` and `(η'(B₁), …, η'(B_m))` have the same distribution for all
  pairwise disjoint measurable `B₁, …, B_m`;
* (iii) `L_η(u) = L_{η'}(u)` for all measurable `u ≥ 0`;
* (iv) `∫ u dη` and `∫ u dη'` have the same distribution for all measurable `u ≥ 0`.

It also contains the Laplace functional of the binomial process (Example 2.9), the
characterisation of independence of random measures by factorisation of the joint Laplace
functional, and the formula `P(η(B) = 0) = lim_{t → ∞} L_η(t 1_B)` (Exercise 2.7).

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §2.3, Definition 2.8, Example 2.9,
Proposition 2.10 and equation (2.7); §2.5, Exercise 2.7.
(`LP §2.3 Def 2.8, Ex 2.9, Prop 2.10; §2.5 Exercise 2.7`.)

**Proof formalization notes.**
* All four statements make sense, and the equivalences hold, for arbitrary measurable maps
  into `Measure X` (random measures) and finite measures `P`, `P'`; the counting-measure
  property is not used.
* The implication (iii) ⇒ (i) does not go through (ii) and the atoms of a finite field of
  sets as in the book. A simple function `∑ cᵢ 1_{Bᵢ}` with *arbitrary* measurable `Bᵢ`
  identifies, by (2.7), the Laplace transform of the vector `(η(B₁), …, η(B_m))`; the
  uniqueness theorem for the Laplace transform on `[0, ∞]^m`
  (`MeasureTheory.Measure.ext_of_lintegral_expNeg_sum`) gives equality of all
  finite-dimensional distributions, and these determine the law on the Giry σ-algebra by the
  π-λ theorem.
-/

open MeasureTheory ProbabilityTheory ENNReal Filter

open scoped ENNReal NNReal Topology

namespace StatLean.TimeSeries.PointProcess

variable {Ω Ω' X Y : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {η : Ω → Measure X} {P : Measure Ω} {η' : Ω' → Measure X} {P' : Measure Ω'}

/-! ### Auxiliary lemmas -/

/-- `∫ ∑ cᵢ 1_{Bᵢ} dμ = ∑ cᵢ μ(Bᵢ)`, also for `cᵢ = ∞`. -/
private lemma lintegral_sum_indicator {ι : Type*} [Fintype ι] (μ : Measure X) (c : ι → ℝ≥0∞)
    {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i)) :
    ∫⁻ x, ∑ i, c i * (B i).indicator 1 x ∂μ = ∑ i, c i * μ (B i) := by
  rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hB i)).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hB i)), lintegral_indicator_one (hB i)]

private lemma measurable_eval_fin {m : ℕ} {B : Fin m → Set X} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable fun (μ : Measure X) (i : Fin m) => μ (B i) :=
  measurable_pi_iff.mpr fun i => Measure.measurable_coe (hB i)

/-- The cylinder sets `{μ | (μ (B i))ᵢ ∈ C}` of the Giry σ-algebra. -/
private def cylinders (Z : Type*) [MeasurableSpace Z] : Set (Set (Measure Z)) :=
  {T | ∃ (m : ℕ) (B : Fin m → Set Z) (C : Set (Fin m → ℝ≥0∞)), (∀ i, MeasurableSet (B i)) ∧
    MeasurableSet C ∧ T = (fun (μ : Measure Z) (i : Fin m) => μ (B i)) ⁻¹' C}

private lemma generateFrom_cylinders :
    (Measure.instMeasurableSpace : MeasurableSpace (Measure X)) =
      MeasurableSpace.generateFrom (cylinders X) := by
  refine le_antisymm ?_ ?_
  · have h : @Measurable _ _ (MeasurableSpace.generateFrom (cylinders X)) _
        (id : Measure X → Measure X) :=
      Measure.measurable_of_measurable_coe (mβ := MeasurableSpace.generateFrom (cylinders X)) id
        fun s hs t ht => MeasurableSpace.measurableSet_generateFrom
          ⟨1, fun _ => s, {x | x 0 ∈ t}, fun _ => hs, measurable_pi_apply 0 ht, rfl⟩
    exact fun t ht => h ht
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨m, B, C, hB, hC, rfl⟩
    exact measurable_eval_fin hB hC

private lemma isPiSystem_cylinders : IsPiSystem (cylinders X) := by
  rintro _ ⟨m, B, C, hB, hC, rfl⟩ _ ⟨n, B', C', hB', hC', rfl⟩ -
  have h1 : Measurable fun (x : Fin (m + n) → ℝ≥0∞) (i : Fin m) => x (Fin.castAdd n i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castAdd n i)
  have h2 : Measurable fun (x : Fin (m + n) → ℝ≥0∞) (j : Fin n) => x (Fin.natAdd m j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (Fin.natAdd m j)
  refine ⟨m + n, Fin.append B B', {x | (fun i => x (Fin.castAdd n i)) ∈ C ∧
    (fun j => x (Fin.natAdd m j)) ∈ C'}, fun i => ?_, (h1 hC).inter (h2 hC'), ?_⟩
  · exact Fin.addCases (motive := fun i => MeasurableSet (Fin.append B B' i))
      (fun i => by simpa using hB i) (fun j => by simpa using hB' j) i
  · ext μ
    simp [Fin.append_left, Fin.append_right]

/-- A finite measure on `Measure X` is determined by its finite-dimensional distributions. -/
private lemma ext_of_map_eval {ρ ρ' : Measure (Measure X)} [IsFiniteMeasure ρ]
    (h : ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
      ρ.map (fun μ i => μ (B i)) = ρ'.map (fun μ i => μ (B i))) : ρ = ρ' := by
  have hC : ∀ s ∈ cylinders X, ρ s = ρ' s := by
    rintro _ ⟨m, B, C, hB, hC, rfl⟩
    have := congrArg (fun ν : Measure (Fin m → ℝ≥0∞) => ν C) (h m B hB)
    simpa only [Measure.map_apply (measurable_eval_fin hB) hC] using this
  refine ext_of_generate_finite (cylinders X) generateFrom_cylinders isPiSystem_cylinders hC ?_
  exact hC _ ⟨0, Fin.elim0, Set.univ, fun i => i.elim0, MeasurableSet.univ,
    Set.preimage_univ.symm⟩

/-- Every simple function is `∑_{c ∈ range} c 1_{f⁻¹{c}}`. -/
private lemma simpleFunc_eq_sum (f : SimpleFunc X ℝ≥0∞) :
    ⇑f = fun x => ∑ c : f.range, (c : ℝ≥0∞) * (f ⁻¹' {(c : ℝ≥0∞)}).indicator 1 x := by
  classical
  funext x
  rw [Finset.sum_eq_single ⟨f x, f.mem_range_self x⟩]
  · simp
  · rintro ⟨c, hc⟩ _ hne
    have : f x ≠ c := fun h => hne (Subtype.ext h.symm)
    simp [this]
  · simp

/-! ### Basic properties -/

lemma laplaceFunctional_zero (η : Ω → Measure X) (P : Measure Ω) :
    laplaceFunctional η P 0 = P Set.univ := by
  simp only [laplaceFunctional, Pi.zero_apply, lintegral_zero, expNeg_zero, lintegral_one]

/-- The Laplace functional takes values in `[0, 1]` (Last–Penrose Definition 2.8). -/
lemma laplaceFunctional_le_one (η : Ω → Measure X) (P : Measure Ω) [IsProbabilityMeasure P]
    (u : X → ℝ≥0∞) : laplaceFunctional η P u ≤ 1 := by
  calc laplaceFunctional η P u ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => expNeg_le_one _
    _ = 1 := by simp

/-- The Laplace functional is antitone in `u`. -/
lemma laplaceFunctional_anti (η : Ω → Measure X) (P : Measure Ω) {u v : X → ℝ≥0∞}
    (huv : u ≤ v) : laplaceFunctional η P v ≤ laplaceFunctional η P u := by
  unfold laplaceFunctional
  exact lintegral_mono fun ω => expNeg_antitone (lintegral_mono fun x => huv x)

/-- The Laplace functional only depends on the almost sure equivalence class of the process. -/
lemma laplaceFunctional_congr {ξ : Ω → Measure X} (h : ∀ᵐ ω ∂P, η ω = ξ ω) (u : X → ℝ≥0∞) :
    laplaceFunctional η P u = laplaceFunctional ξ P u := by
  unfold laplaceFunctional
  exact lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])

/-- The Laplace functional only depends on the distribution of the process. -/
lemma laplaceFunctional_eq_lintegral_map (hη : AEMeasurable η P) {u : X → ℝ≥0∞}
    (hu : Measurable u) :
    laplaceFunctional η P u = ∫⁻ μ, expNeg (∫⁻ x, u x ∂μ) ∂(P.map η) := by
  unfold laplaceFunctional
  exact (lintegral_map'
    (measurable_expNeg.comp (Measure.measurable_lintegral hu)).aemeasurable hη).symm

/-- Last–Penrose (2.7): the Laplace functional at a simple function is the Laplace transform
of the vector of counts. The sets `B i` need not be disjoint. -/
lemma laplaceFunctional_sum_indicator {ι : Type*} [Fintype ι] (η : Ω → Measure X)
    (P : Measure Ω) (c : ι → ℝ≥0∞) {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i)) :
    laplaceFunctional η P (fun x => ∑ i, c i * (B i).indicator 1 x) =
      ∫⁻ ω, expNeg (∑ i, c i * η ω (B i)) ∂P := by
  unfold laplaceFunctional
  exact lintegral_congr fun ω => by rw [lintegral_sum_indicator _ c hB]

/-- Continuity of the Laplace functional along increasing sequences: if `uₙ ↑ u` pointwise
then `L_η(uₙ) → L_η(u)` (used in the proofs of Proposition 2.12 and Theorem 3.9). -/
lemma tendsto_laplaceFunctional_of_monotone [IsFiniteMeasure P] (hη : AEMeasurable η P)
    {u : ℕ → X → ℝ≥0∞} (hu : ∀ n, Measurable (u n)) (hmono : Monotone u) :
    Tendsto (fun n => laplaceFunctional η P (u n)) atTop
      (𝓝 (laplaceFunctional η P (fun x => ⨆ n, u n x))) := by
  have hc : ∀ v, laplaceFunctional η P v = laplaceFunctional (hη.mk η) P v :=
    fun v => laplaceFunctional_congr hη.ae_eq_mk v
  simp only [hc]
  have hξ : Measurable (hη.mk η) := hη.measurable_mk
  have hF : ∀ n, Measurable fun ω => expNeg (∫⁻ x, u n x ∂(hη.mk η ω)) :=
    fun n => measurable_expNeg.comp ((Measure.measurable_lintegral (hu n)).comp hξ)
  have hanti : Antitone fun n ω => expNeg (∫⁻ x, u n x ∂(hη.mk η ω)) :=
    fun n m hnm ω => expNeg_antitone (lintegral_mono fun x => hmono hnm x)
  have hfin : ∫⁻ ω, expNeg (∫⁻ x, u 0 x ∂(hη.mk η ω)) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (by simp)
      (lintegral_mono fun ω => expNeg_le_one _)
  have hlim : laplaceFunctional (hη.mk η) P (fun x => ⨆ n, u n x) =
      ⨅ n, laplaceFunctional (hη.mk η) P (u n) := by
    simp only [laplaceFunctional]
    rw [← lintegral_iInf hF hanti hfin]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_iSup hu hmono, expNeg_iSup]
  rw [hlim]
  exact tendsto_atTop_iInf fun n m hnm => lintegral_mono (hanti hnm)

/-- **Last–Penrose Example 2.9.** The Laplace functional of the binomial process
`δ_{x 1} + ⋯ + δ_{x m}` with independent `x i` of distribution `Q` is `(∫ e^{-u} dQ)^m`. -/
theorem laplaceFunctional_sum_dirac {m : ℕ} {x : Fin m → Ω → X} {Q : Measure X}
    -- USER-INPUT: the `x i` are independent; LP Example 2.3
    (hindep : iIndepFun x P)
    -- USER-INPUT: each `x i` has distribution `Q`; LP Example 2.3
    (hx : ∀ i, HasLaw (x i) Q P) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Def 2.8
    (hu : Measurable u) :
    laplaceFunctional (fun ω => ∑ i, Measure.dirac (x i ω)) P u =
      (∫⁻ a, expNeg (u a) ∂Q) ^ m := by
  have hx0 : ∀ i, ∃ g : Ω → X, Measurable g ∧ x i =ᵐ[P] g := fun i => (hx i).aemeasurable
  choose x' hx'm hxx' using hx0
  have hae : ∀ᵐ ω ∂P, ∀ i, x i ω = x' i ω := ae_all_iff.2 hxx'
  have hindep' : iIndepFun x' P := hindep.congr hxx'
  have hx' : ∀ i, HasLaw (x' i) Q P := fun i => (hx i).congr (hxx' i).symm
  have hpt : ∀ ω, ∫⁻ a, u a ∂(∑ i, Measure.dirac (x i ω)) = ∑ i, u (x i ω) := fun ω => by
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_dirac' _ hu
  unfold laplaceFunctional
  simp_rw [hpt]
  calc ∫⁻ ω, expNeg (∑ i, u (x i ω)) ∂P = ∫⁻ ω, expNeg (∑ i, 1 * u (x' i ω)) ∂P :=
        lintegral_congr_ae (hae.mono fun ω hω => by simp only [hω, one_mul])
    _ = ∏ i, ∫⁻ ω, expNeg (1 * u (x' i ω)) ∂P :=
        iIndepFun.lintegral_expNeg_sum (N := fun i ω => u (x' i ω))
          (hindep'.comp (fun _ => u) fun _ => hu) (fun i => hu.comp (hx'm i)) (fun _ => 1)
    _ = ∏ _i : Fin m, ∫⁻ a, expNeg (u a) ∂Q := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [one_mul]
        exact (hx' i).lintegral_comp (measurable_expNeg.comp hu).aemeasurable
    _ = _ := by simp

/-! ### Proposition 2.10: the Laplace functional determines the distribution -/

/-- A finite measure on the space of measures on `X` is determined by its Laplace functional
`u ↦ ∫ exp(-∫ u dμ) ρ(dμ)`. -/
theorem _root_.MeasureTheory.Measure.ext_of_lintegral_expNeg_lintegral
    {ρ ρ' : Measure (Measure X)}
    -- LEAN-ONLY: `ρ`, `ρ'` are finite (laws of random measures are probability measures)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    -- USER-INPUT: equality of the Laplace functionals; LP Prop 2.10 (iii)
    (h : ∀ u : X → ℝ≥0∞, Measurable u →
      ∫⁻ μ, expNeg (∫⁻ x, u x ∂μ) ∂ρ = ∫⁻ μ, expNeg (∫⁻ x, u x ∂μ) ∂ρ') :
    ρ = ρ' := by
  refine ext_of_map_eval fun m B hB => ?_
  have hev := measurable_eval_fin hB
  refine Measure.ext_of_lintegral_expNeg_sum fun c => ?_
  have hf : Measurable fun x : Fin m → ℝ≥0∞ => expNeg (∑ i, (c i : ℝ≥0∞) * x i) :=
    measurable_expNeg.comp
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
  rw [lintegral_map hf hev, lintegral_map hf hev]
  have hu : Measurable fun x => ∑ i, (c i : ℝ≥0∞) * (B i).indicator 1 x :=
    Finset.measurable_sum _ fun i _ => (measurable_one.indicator (hB i)).const_mul _
  have := h _ hu
  simp only [lintegral_sum_indicator _ _ hB] at this
  exact this

/-- **Last–Penrose Proposition 2.10, (i) ⇔ (iii).** Two point processes have the same
distribution if and only if they have the same Laplace functional. -/
theorem map_eq_map_iff_laplaceFunctional
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η`, `η'` are random measures (in particular: point processes); LP Prop 2.10
    (hη : Measurable η) (hη' : Measurable η') :
    P.map η = P'.map η' ↔
      ∀ u : X → ℝ≥0∞, Measurable u → laplaceFunctional η P u = laplaceFunctional η' P' u := by
  constructor
  · intro h u hu
    rw [laplaceFunctional_eq_lintegral_map hη.aemeasurable hu,
      laplaceFunctional_eq_lintegral_map hη'.aemeasurable hu, h]
  · intro h
    refine Measure.ext_of_lintegral_expNeg_lintegral fun u hu => ?_
    rw [← laplaceFunctional_eq_lintegral_map hη.aemeasurable hu,
      ← laplaceFunctional_eq_lintegral_map hη'.aemeasurable hu]
    exact h u hu

/-- Laplace functionals at simple functions over pairwise disjoint sets are determined by the
joint laws of the counts of disjoint sets. -/
private lemma laplace_eq_of_disjoint [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hη : Measurable η) (hη' : Measurable η')
    (h : ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
      Pairwise (Function.onFun Disjoint B) →
      P.map (fun ω i => η ω (B i)) = P'.map (fun ω' i => η' ω' (B i)))
    {ι : Type*} [Fintype ι] (c : ι → ℝ≥0∞) {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    laplaceFunctional η P (fun x => ∑ i, c i * (B i).indicator 1 x) =
      laplaceFunctional η' P' (fun x => ∑ i, c i * (B i).indicator 1 x) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hsum : ∀ μ : Measure X, ∑ i, c i * μ (B i) = ∑ k, c (e k) * μ (B (e k)) :=
    fun μ => (e.sum_comp fun i => c i * μ (B i)).symm
  have hBe : ∀ k, MeasurableSet (B (e k)) := fun k => hB _
  have hdisj' : Pairwise (Function.onFun Disjoint fun k => B (e k)) :=
    fun k l hkl => hdisj (e.injective.ne hkl)
  have hf : Measurable fun z : Fin (Fintype.card ι) → ℝ≥0∞ => expNeg (∑ k, c (e k) * z k) :=
    measurable_expNeg.comp
      (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _)
  have hm : Measurable fun ω k => η ω (B (e k)) :=
    measurable_pi_iff.mpr fun k => (Measure.measurable_coe (hBe k)).comp hη
  have hm' : Measurable fun ω' k => η' ω' (B (e k)) :=
    measurable_pi_iff.mpr fun k => (Measure.measurable_coe (hBe k)).comp hη'
  rw [laplaceFunctional_sum_indicator _ _ _ hB, laplaceFunctional_sum_indicator _ _ _ hB]
  simp_rw [hsum]
  have e1 : ∫⁻ ω, expNeg (∑ k, c (e k) * η ω (B (e k))) ∂P =
      ∫⁻ z, expNeg (∑ k, c (e k) * z k) ∂(P.map fun ω k => η ω (B (e k))) :=
    (lintegral_map hf hm).symm
  have e2 : ∫⁻ ω', expNeg (∑ k, c (e k) * η' ω' (B (e k))) ∂P' =
      ∫⁻ z, expNeg (∑ k, c (e k) * z k) ∂(P'.map fun ω' k => η' ω' (B (e k))) :=
    (lintegral_map hf hm').symm
  rw [e1, e2, h _ _ hBe hdisj']

/-- **Last–Penrose Proposition 2.10, (i) ⇔ (ii).** Two point processes have the same
distribution if and only if their counts on pairwise disjoint measurable sets have the same
joint distributions. -/
theorem map_eq_map_iff_forall_disjoint
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η`, `η'` are random measures (in particular: point processes); LP Prop 2.10
    (hη : Measurable η) (hη' : Measurable η') :
    P.map η = P'.map η' ↔
      ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
        Pairwise (Function.onFun Disjoint B) →
        P.map (fun ω i => η ω (B i)) = P'.map (fun ω' i => η' ω' (B i)) := by
  constructor
  · intro h m B hB _
    calc P.map (fun ω i => η ω (B i)) = (P.map η).map (fun μ i => μ (B i)) :=
          (Measure.map_map (measurable_eval_fin hB) hη).symm
      _ = (P'.map η').map (fun μ i => μ (B i)) := by rw [h]
      _ = P'.map (fun ω' i => η' ω' (B i)) := Measure.map_map (measurable_eval_fin hB) hη'
  · intro h
    rw [map_eq_map_iff_laplaceFunctional hη hη']
    intro u hu
    have hs : ∀ n, laplaceFunctional η P (SimpleFunc.eapprox u n) =
        laplaceFunctional η' P' (SimpleFunc.eapprox u n) := fun n => by
      rw [simpleFunc_eq_sum (SimpleFunc.eapprox u n)]
      refine laplace_eq_of_disjoint hη hη' h
        (fun c : (SimpleFunc.eapprox u n).range => (c : ℝ≥0∞))
        (B := fun c : (SimpleFunc.eapprox u n).range =>
          (SimpleFunc.eapprox u n) ⁻¹' {(c : ℝ≥0∞)})
        (fun c => SimpleFunc.measurableSet_preimage _ _) fun c d hcd => ?_
      simp only [Function.onFun]
      refine Set.disjoint_left.2 fun x hx hy => hcd (Subtype.ext ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
      exact hx.symm.trans hy
    have hmono : Monotone fun n => ⇑(SimpleFunc.eapprox u n) :=
      fun _ _ hnm x => SimpleFunc.monotone_eapprox u hnm x
    have t1 := tendsto_laplaceFunctional_of_monotone (P := P) hη.aemeasurable
      (fun n => (SimpleFunc.eapprox u n).measurable) hmono
    have t2 := tendsto_laplaceFunctional_of_monotone (P := P') hη'.aemeasurable
      (fun n => (SimpleFunc.eapprox u n).measurable) hmono
    simp only [SimpleFunc.iSup_eapprox_apply hu, hs] at t1 t2
    exact tendsto_nhds_unique t1 t2

/-- **Last–Penrose Proposition 2.10, (i) ⇔ (iv).** Two point processes have the same
distribution if and only if `∫ u dη` and `∫ u dη'` have the same distribution for every
measurable `u ≥ 0`. -/
theorem map_eq_map_iff_lintegral
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η`, `η'` are random measures (in particular: point processes); LP Prop 2.10
    (hη : Measurable η) (hη' : Measurable η') :
    P.map η = P'.map η' ↔
      ∀ u : X → ℝ≥0∞, Measurable u →
        P.map (fun ω => ∫⁻ x, u x ∂(η ω)) = P'.map (fun ω' => ∫⁻ x, u x ∂(η' ω')) := by
  constructor
  · intro h u hu
    have hmeas := Measure.measurable_lintegral hu
    calc P.map (fun ω => ∫⁻ x, u x ∂(η ω)) = (P.map η).map (fun μ => ∫⁻ x, u x ∂μ) :=
          (Measure.map_map hmeas hη).symm
      _ = (P'.map η').map (fun μ => ∫⁻ x, u x ∂μ) := by rw [h]
      _ = P'.map (fun ω' => ∫⁻ x, u x ∂(η' ω')) := Measure.map_map hmeas hη'
  · intro h
    rw [map_eq_map_iff_laplaceFunctional hη hη']
    intro u hu
    have hm : Measurable fun ω => ∫⁻ x, u x ∂(η ω) := (Measure.measurable_lintegral hu).comp hη
    have hm' : Measurable fun ω' => ∫⁻ x, u x ∂(η' ω') :=
      (Measure.measurable_lintegral hu).comp hη'
    unfold laplaceFunctional
    rw [← lintegral_map measurable_expNeg hm, ← lintegral_map measurable_expNeg hm', h u hu]

/-- **Last–Penrose Proposition 2.10** for point processes: equality in distribution is
equivalent to equality of the Laplace functionals. -/
theorem IsPointProcess.map_eq_map_iff_laplaceFunctional
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η` and `η'` are point processes; LP Prop 2.10
    (hη : IsPointProcess η) (hη' : IsPointProcess η') :
    P.map η = P'.map η' ↔
      ∀ u : X → ℝ≥0∞, Measurable u → laplaceFunctional η P u = laplaceFunctional η' P' u := by
  exact StatLean.TimeSeries.PointProcess.map_eq_map_iff_laplaceFunctional hη.measurable
    hη'.measurable

/-- Equality of the joint laws of the counts over *all* finite families of measurable sets
implies equality in distribution. -/
theorem map_eq_map_of_forall_map_apply_eq
    -- LEAN-ONLY: `P`, `P'` are finite measures (the book's are probability measures)
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    -- USER-INPUT: `η`, `η'` are random measures (in particular: point processes); LP Prop 2.10
    (hη : Measurable η) (hη' : Measurable η')
    -- USER-INPUT: equal joint laws of the counts of every finite family of sets; LP Prop 2.10
    (h : ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
      P.map (fun ω i => η ω (B i)) = P'.map (fun ω' i => η' ω' (B i))) :
    P.map η = P'.map η' := by
  refine ext_of_map_eval fun m B hB => ?_
  rw [Measure.map_map (measurable_eval_fin hB) hη, Measure.map_map (measurable_eval_fin hB) hη']
  exact h m B hB

/-- Uniqueness of the Laplace functional, in the form used for independence: if the Laplace
functional of `η` under the finite measure `g • P` is `K` times that of `η'` under `P'`, then
`∫_{η ∈ D} g dP = K P'(η' ∈ D)`. -/
private lemma setLIntegral_eq_of_laplace [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hη : Measurable η) (hη' : Measurable η') {g : Ω → ℝ≥0∞} (hg : Measurable g) {K : ℝ≥0∞}
    (hK : K ≠ ∞)
    (h : ∀ w : X → ℝ≥0∞, Measurable w →
      ∫⁻ ω, g ω * expNeg (∫⁻ x, w x ∂(η ω)) ∂P = K * laplaceFunctional η' P' w)
    {D : Set (Measure X)} (hD : MeasurableSet D) :
    ∫⁻ ω in η ⁻¹' D, g ω ∂P = K * P' (η' ⁻¹' D) := by
  have h0 := h 0 measurable_zero
  simp only [Pi.zero_apply, lintegral_zero, expNeg_zero, mul_one, laplaceFunctional_zero] at h0
  have hfin : ∫⁻ ω, g ω ∂P ≠ ∞ := by
    rw [h0]
    exact ENNReal.mul_ne_top hK (measure_ne_top P' _)
  have : IsFiniteMeasure (P.withDensity g) := isFiniteMeasure_withDensity hfin
  have : IsFiniteMeasure (K • P'.map η') := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hK.lt_top (measure_lt_top _ _)⟩
  have heq : (P.withDensity g).map η = K • P'.map η' := by
    refine Measure.ext_of_lintegral_expNeg_lintegral fun w hw => ?_
    have hφ : Measurable fun μ : Measure X => expNeg (∫⁻ x, w x ∂μ) :=
      measurable_expNeg.comp (Measure.measurable_lintegral hw)
    have hφη : Measurable fun ω => expNeg (∫⁻ x, w x ∂(η ω)) := hφ.comp hη
    rw [lintegral_map hφ hη, lintegral_smul_measure, lintegral_map hφ hη',
      lintegral_withDensity_eq_lintegral_mul _ hg hφη]
    exact h w hw
  have hD' : (P.withDensity g).map η D = (K • P'.map η') D := by rw [heq]
  rwa [Measure.map_apply hη hD, Measure.smul_apply, Measure.map_apply hη' hD,
    withDensity_apply _ (hη hD), smul_eq_mul] at hD'

/-- `→` of the independence criterion. -/
private lemma lintegral_expNeg_add_of_indepFun {ξ : Ω → Measure Y} (hind : IndepFun η ξ P)
    (hη : Measurable η) (hξ : Measurable ξ) {u : X → ℝ≥0∞} {v : Y → ℝ≥0∞} (hu : Measurable u)
    (hv : Measurable v) :
    ∫⁻ ω, expNeg (∫⁻ x, u x ∂(η ω) + ∫⁻ y, v y ∂(ξ ω)) ∂P =
      laplaceFunctional η P u * laplaceFunctional ξ P v := by
  have hφ : Measurable fun μ : Measure X => expNeg (∫⁻ x, u x ∂μ) :=
    measurable_expNeg.comp (Measure.measurable_lintegral hu)
  have hψ : Measurable fun μ : Measure Y => expNeg (∫⁻ y, v y ∂μ) :=
    measurable_expNeg.comp (Measure.measurable_lintegral hv)
  have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' (hφ.comp hη).aemeasurable
    (hψ.comp hξ).aemeasurable (hind.comp hφ hψ)
  simp only [laplaceFunctional, expNeg_add]
  exact this

/-- The induction behind `iIndepFun_iff_laplaceFunctional_sum`: mixed void/Laplace
factorisation over disjoint index sets `S` and `T`. -/
private lemma iIndep_aux [IsProbabilityMeasure P] {ι : Type*} {η : ι → Ω → Measure X}
    (hη : ∀ i, Measurable (η i))
    (h : ∀ (s : Finset ι) (u : ι → X → ℝ≥0∞), (∀ i, Measurable (u i)) →
      ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u i x ∂(η i ω)) ∂P =
        ∏ i ∈ s, laplaceFunctional (η i) P (u i))
    (S : Finset ι) : ∀ T : Finset ι, Disjoint S T → ∀ A : ι → Set (Measure X),
      (∀ i ∈ S, MeasurableSet (A i)) → ∀ u : ι → X → ℝ≥0∞, (∀ i, Measurable (u i)) →
      ∫⁻ ω in ⋂ i ∈ S, η i ⁻¹' A i, expNeg (∑ i ∈ T, ∫⁻ x, u i x ∂(η i ω)) ∂P =
        (∏ i ∈ S, P (η i ⁻¹' A i)) * ∏ i ∈ T, laplaceFunctional (η i) P (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T _ A _ u hu
    simpa using h T u hu
  | insert a S0 ha ih =>
    intro T hST A hA u hu
    obtain ⟨haT, hS0T⟩ := Finset.disjoint_insert_left.1 hST
    have hS0T' : Disjoint S0 (insert a T) := Finset.disjoint_insert_right.2 ⟨ha, hS0T⟩
    have hA0 : ∀ i ∈ S0, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hAa : MeasurableSet (A a) := hA a (Finset.mem_insert_self a S0)
    have hM : MeasurableSet (⋂ i ∈ S0, η i ⁻¹' A i) :=
      Finset.measurableSet_biInter _ fun i hi => hη i (hA0 i hi)
    have hg : Measurable fun ω => expNeg (∑ i ∈ T, ∫⁻ x, u i x ∂(η i ω)) :=
      measurable_expNeg.comp
        (Finset.measurable_sum _ fun i _ => (Measure.measurable_lintegral (hu i)).comp (hη i))
    have hK : (∏ i ∈ S0, P (η i ⁻¹' A i)) * ∏ i ∈ T, laplaceFunctional (η i) P (u i) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)
        (ENNReal.prod_ne_top fun i _ =>
          ne_top_of_le_ne_top ENNReal.one_ne_top (laplaceFunctional_le_one _ _ _))
    have hyp : ∀ w : X → ℝ≥0∞, Measurable w →
        ∫⁻ ω, expNeg (∑ i ∈ T, ∫⁻ x, u i x ∂(η i ω)) * expNeg (∫⁻ x, w x ∂(η a ω))
          ∂(P.restrict (⋂ i ∈ S0, η i ⁻¹' A i)) =
        ((∏ i ∈ S0, P (η i ⁻¹' A i)) * ∏ i ∈ T, laplaceFunctional (η i) P (u i)) *
          laplaceFunctional (η a) P w := by
      intro w hw
      have hne : ∀ i ∈ T, i ≠ a := fun i hi hia => haT (hia ▸ hi)
      have hu' : ∀ i, Measurable (Function.update u a w i) := by
        intro i
        rcases eq_or_ne i a with rfl | hia
        · rw [Function.update_self]
          exact hw
        · rw [Function.update_of_ne hia]
          exact hu i
      have hsum : ∀ ω, ∑ i ∈ insert a T, ∫⁻ x, Function.update u a w i x ∂(η i ω) =
          ∫⁻ x, w x ∂(η a ω) + ∑ i ∈ T, ∫⁻ x, u i x ∂(η i ω) := by
        intro ω
        rw [Finset.sum_insert haT, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (hne i hi)]
      have hprod : ∏ i ∈ insert a T, laplaceFunctional (η i) P (Function.update u a w i) =
          laplaceFunctional (η a) P w * ∏ i ∈ T, laplaceFunctional (η i) P (u i) := by
        rw [Finset.prod_insert haT, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (hne i hi)]
      have := ih (insert a T) hS0T' A hA0 (Function.update u a w) hu'
      simp only [hsum, hprod, expNeg_add] at this
      calc ∫⁻ ω, expNeg (∑ i ∈ T, ∫⁻ x, u i x ∂(η i ω)) * expNeg (∫⁻ x, w x ∂(η a ω))
            ∂(P.restrict (⋂ i ∈ S0, η i ⁻¹' A i))
          = ∫⁻ ω, expNeg (∫⁻ x, w x ∂(η a ω)) * expNeg (∑ i ∈ T, ∫⁻ x, u i x ∂(η i ω))
            ∂(P.restrict (⋂ i ∈ S0, η i ⁻¹' A i)) := lintegral_congr fun ω => mul_comm _ _
        _ = _ := this
        _ = _ := by ring
    have key := setLIntegral_eq_of_laplace (P := P.restrict (⋂ i ∈ S0, η i ⁻¹' A i)) (P' := P)
      (hη a) (hη a) hg hK hyp hAa
    rw [Measure.restrict_restrict (hη a hAa)] at key
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, key]
    ring

/-! ### Independence of random measures -/

/-- Two random measures are independent if and only if their joint Laplace functional
factorises. -/
theorem indepFun_iff_laplaceFunctional_add
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P] {ξ : Ω → Measure Y}
    -- LEAN-ONLY: `η` and `ξ` are random measures
    (hη : Measurable η) (hξ : Measurable ξ) :
    IndepFun η ξ P ↔
      ∀ (u : X → ℝ≥0∞) (v : Y → ℝ≥0∞), Measurable u → Measurable v →
        ∫⁻ ω, expNeg (∫⁻ x, u x ∂(η ω) + ∫⁻ y, v y ∂(ξ ω)) ∂P =
          laplaceFunctional η P u * laplaceFunctional ξ P v := by
  constructor
  · intro hind u v hu hv
    exact lintegral_expNeg_add_of_indepFun hind hη hξ hu hv
  · intro h
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A C hA hC
    have step1 : ∀ v : Y → ℝ≥0∞, Measurable v →
        ∫⁻ ω, (fun _ => (1 : ℝ≥0∞)) ω * expNeg (∫⁻ y, v y ∂(ξ ω)) ∂(P.restrict (η ⁻¹' A)) =
          P (η ⁻¹' A) * laplaceFunctional ξ P v := by
      intro v hv
      have hg : Measurable fun ω => expNeg (∫⁻ y, v y ∂(ξ ω)) :=
        measurable_expNeg.comp ((Measure.measurable_lintegral hv).comp hξ)
      have hyp : ∀ w : X → ℝ≥0∞, Measurable w →
          ∫⁻ ω, expNeg (∫⁻ y, v y ∂(ξ ω)) * expNeg (∫⁻ x, w x ∂(η ω)) ∂P =
            laplaceFunctional ξ P v * laplaceFunctional η P w := by
        intro w hw
        rw [mul_comm (laplaceFunctional ξ P v), ← h w v hw hv]
        exact lintegral_congr fun ω => by rw [expNeg_add, mul_comm]
      have := setLIntegral_eq_of_laplace (P := P) (P' := P) hη hη hg
        (ne_top_of_le_ne_top ENNReal.one_ne_top (laplaceFunctional_le_one ξ P v)) hyp hA
      simp only [one_mul]
      rw [this, mul_comm]
    have := setLIntegral_eq_of_laplace (P := P.restrict (η ⁻¹' A)) (P' := P) hξ hξ
      measurable_const (measure_ne_top _ _) step1 hC
    simp only [lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply (hξ hC)] at this
    rw [Set.inter_comm]
    exact this

/-- A family of random measures is independent if and only if the joint Laplace functional of
every finite subfamily factorises. -/
theorem iIndepFun_iff_laplaceFunctional_sum
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P] {ι : Type*} {η : ι → Ω → Measure X}
    -- LEAN-ONLY: each `η i` is a random measure
    (hη : ∀ i, Measurable (η i)) :
    iIndepFun η P ↔
      ∀ (s : Finset ι) (u : ι → X → ℝ≥0∞), (∀ i, Measurable (u i)) →
        ∫⁻ ω, expNeg (∑ i ∈ s, ∫⁻ x, u i x ∂(η i ω)) ∂P =
          ∏ i ∈ s, laplaceFunctional (η i) P (u i) := by
  constructor
  · intro hind s u hu
    have hφ : ∀ i, Measurable fun μ : Measure X => expNeg (∫⁻ x, u i x ∂μ) :=
      fun i => measurable_expNeg.comp (Measure.measurable_lintegral (hu i))
    simp only [expNeg_sum, laplaceFunctional]
    exact lintegral_prod_eq_prod_lintegral_of_indepFun s
      (fun i ω => expNeg (∫⁻ x, u i x ∂(η i ω)))
      (hind.comp (fun i μ => expNeg (∫⁻ x, u i x ∂μ)) hφ) fun i => (hφ i).comp (hη i)
  · intro h
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    have := iIndep_aux hη h S ∅ (Finset.disjoint_empty_right S) A hA (fun _ => 0)
      (fun _ => measurable_const)
    simpa using this

/-- The Laplace functional of a sum of two independent random measures is the product of the
Laplace functionals. -/
theorem IndepFun.laplaceFunctional_add
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P] {ξ : Ω → Measure X}
    -- USER-INPUT: `η` and `ξ` are independent; LP Thm 3.3 (proof)
    (hindep : IndepFun η ξ P)
    -- LEAN-ONLY: `η` and `ξ` are random measures
    (hη : Measurable η) (hξ : Measurable ξ) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Def 2.8
    (hu : Measurable u) :
    laplaceFunctional (fun ω => η ω + ξ ω) P u =
      laplaceFunctional η P u * laplaceFunctional ξ P u := by
  have : laplaceFunctional (fun ω => η ω + ξ ω) P u =
      ∫⁻ ω, expNeg (∫⁻ x, u x ∂(η ω) + ∫⁻ x, u x ∂(ξ ω)) ∂P := by
    simp only [laplaceFunctional, lintegral_add_measure]
  rw [this, lintegral_expNeg_add_of_indepFun hindep hη hξ hu hu]

/-- The Laplace functional of a countable sum of independent random measures is the infinite
product of the Laplace functionals, i.e. the decreasing limit of the finite products. -/
theorem iIndepFun.laplaceFunctional_sum
    -- LEAN-ONLY: `P` is a probability measure (standing assumption of the book)
    [IsProbabilityMeasure P] {η : ℕ → Ω → Measure X}
    -- USER-INPUT: the `η i` are independent; LP Thm 3.3 (proof)
    (hindep : iIndepFun η P)
    -- LEAN-ONLY: each `η i` is a random measure
    (hη : ∀ i, Measurable (η i)) {u : X → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; LP Def 2.8
    (hu : Measurable u) :
    laplaceFunctional (fun ω => Measure.sum fun i => η i ω) P u =
      ⨅ n : ℕ, ∏ i ∈ Finset.range n, laplaceFunctional (η i) P u := by
  have hφ : Measurable fun μ : Measure X => expNeg (∫⁻ x, u x ∂μ) :=
    measurable_expNeg.comp (Measure.measurable_lintegral hu)
  have hF : ∀ n, Measurable fun ω =>
      ∏ i ∈ Finset.range n, expNeg (∫⁻ x, u x ∂(η i ω)) :=
    fun n => Finset.measurable_prod _ fun i _ => hφ.comp (hη i)
  have hanti : Antitone fun n ω => ∏ i ∈ Finset.range n, expNeg (∫⁻ x, u x ∂(η i ω)) := by
    refine antitone_nat_of_succ_le fun n ω => ?_
    rw [Finset.prod_range_succ]
    calc (∏ i ∈ Finset.range n, expNeg (∫⁻ x, u x ∂(η i ω))) * expNeg (∫⁻ x, u x ∂(η n ω))
        ≤ (∏ i ∈ Finset.range n, expNeg (∫⁻ x, u x ∂(η i ω))) * 1 := by
          gcongr
          exact expNeg_le_one _
      _ = ∏ i ∈ Finset.range n, expNeg (∫⁻ x, u x ∂(η i ω)) := mul_one _
  have hfin : ∫⁻ ω, ∏ i ∈ Finset.range 0, expNeg (∫⁻ x, u x ∂(η i ω)) ∂P ≠ ∞ := by simp
  simp only [laplaceFunctional, lintegral_sum_measure, expNeg_tsum]
  rw [lintegral_iInf hF hanti hfin]
  refine iInf_congr fun n => ?_
  exact lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n)
    (fun i ω => expNeg (∫⁻ x, u x ∂(η i ω)))
    (hindep.comp (fun _ μ => expNeg (∫⁻ x, u x ∂μ)) fun _ => hφ) fun i => hφ.comp (hη i)

/-! ### Void probabilities -/

/-- The void probability `P(η(B) = 0)` is the Laplace functional at `∞ · 1_B`. -/
theorem measure_apply_eq_zero_eq_laplaceFunctional
    -- USER-INPUT: `η` is a random measure (in particular: a point process); LP Exercise 2.7
    (hη : Measurable η) (P : Measure Ω) {B : Set X}
    -- USER-INPUT: `B` is measurable; LP Exercise 2.7
    (hB : MeasurableSet B) :
    P {ω | η ω B = 0} = laplaceFunctional η P (B.indicator fun _ => ∞) := by
  have hm : Measurable fun ω => η ω B := (Measure.measurable_coe hB).comp hη
  have hS : MeasurableSet {ω | η ω B = 0} := hm (measurableSet_singleton 0)
  unfold laplaceFunctional
  rw [← lintegral_indicator_one hS]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_indicator_const hB, expNeg_top_mul, Set.indicator_apply]
  simp

/-- **Last–Penrose Exercise 2.7.** `P(η(B) = 0) = lim_{t → ∞} L_η(t 1_B)`. -/
theorem tendsto_laplaceFunctional_mul_indicator
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: `η` is a random measure (in particular: a point process); LP Exercise 2.7
    (hη : Measurable η) {B : Set X}
    -- USER-INPUT: `B` is measurable; LP Exercise 2.7
    (hB : MeasurableSet B) :
    Tendsto (fun t : ℝ≥0 => laplaceFunctional η P (fun x => t * B.indicator 1 x)) atTop
      (𝓝 (P {ω | η ω B = 0})) := by
  have hm : Measurable fun ω => η ω B := (Measure.measurable_coe hB).comp hη
  have hS : MeasurableSet {ω | η ω B = 0} := hm (measurableSet_singleton 0)
  have hpt : ∀ (t : ℝ≥0) (μ : Measure X), ∫⁻ x, (t : ℝ≥0∞) * B.indicator 1 x ∂μ = t * μ B :=
    fun t μ => by
      rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
  simp only [laplaceFunctional, hpt]
  rw [← lintegral_indicator_one hS]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => measurable_expNeg.comp (hm.const_mul _)
  · exact Eventually.of_forall fun t => ae_of_all _ fun ω => expNeg_le_one _
  · simp [measure_ne_top]
  · refine ae_of_all _ fun ω => ?_
    by_cases h0 : η ω B = 0
    · simp only [h0, mul_zero, expNeg_zero]
      rw [Set.indicator_of_mem (by exact h0 : ω ∈ {ω | η ω B = 0})]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem (by exact h0 : ω ∉ {ω | η ω B = 0})]
      have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) * η ω B) atTop (𝓝 ∞) := by
        have := ENNReal.Tendsto.mul_const (b := η ω B)
          (ENNReal.tendsto_coe_nhds_top.2 tendsto_id) (Or.inl ENNReal.top_ne_zero)
        rwa [ENNReal.top_mul h0] at this
      have h2 := (continuous_expNeg.tendsto ∞).comp h1
      rw [expNeg_top] at h2
      exact h2

end StatLean.TimeSeries.PointProcess
