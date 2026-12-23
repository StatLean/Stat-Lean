import Mathlib.MeasureTheory.Group.Convolution
import StatLean.TimeSeries.PointProcess.Poisson.Marking

/-!
# Cluster point processes

A **cluster process** is obtained from a *germ* point process `N₀ = ∑_{n < κ} δ_{x n}` on `X` by
attaching to each germ point `x n` a random measure `y n` on `Y` (the *cluster* at `x n`) and
superposing the clusters: `N = ∑_{n < κ} y n` (Brémaud Definition 1.5.1). The clusters are
conditionally independent given the germ, the cluster at a germ point `a` having the law
`K(a, ·)` on the space of measures on `Y`; in the language of this library the clusters are a
`K`-marking of the germ process with measure-valued marks.

This file defines `clusterMeasure` and proves the formulas of Brémaud §1.5:

* `IsMarking.intensity_clusterMeasure`: the intensity measure is
  `ν(C) = ∫ K̄(a, C) ν₀(da)`, where `K̄(a, ·) = ∫ m(·) K(a, dm)` is the mean measure of the
  cluster at `a` and `ν₀` the intensity measure of the germ (equation (1.17));
* `IsMarking.intensity_clusterMeasure_conv`: for space-homogeneous clusters on an additive
  group, `ν = ν₀ ∗ ν_Z` (equation (1.18)), and `ν = c ν_Z(G) μ` when `ν₀ = c μ` for an
  invariant measure `μ` (Remark 1.5.3);
* `IsMarking.laplaceFunctional_clusterMeasure`: the Laplace functional (equation (1.19)), and
  its closed form for a Poisson germ (equation (1.20));
* `IsMarking.measure_clusterMeasure_apply_eq_zero`: the void probabilities of a Poisson cluster
  process (Example 1.5.9).

**Reference.** P. Brémaud, *Point Process Calculus in Time and Space*, Probability Theory and
Stochastic Modelling 98, Springer, 2020 (ISBN 978-3-030-62752-2): §1.5, Definition 1.5.1,
equations (1.17)–(1.20), Example 1.5.2, Remark 1.5.3 and Example 1.5.9. (`Br §1.5`.)

**Proof formalization notes.**
* *Clusters as marks.* The book writes the cluster at `X_{0,n}` as the shifted measure
  `Z_n(X_{0,n}, · - X_{0,n})`, with `(Z_n)` an iid sequence of random kernels. Here the mark
  `y n` is the cluster itself (already shifted), and `K(a, ·)` is the law of the cluster
  attached to a germ point at `a`; no group structure on the space is needed, and the germ and
  the clusters may live on different spaces `X` and `Y`. The mean measure
  `K_Z(a, C - a)` of the book is `(K a).join C`.
* Every statement is a consequence of the corresponding statement for markings
  (`IsMarking.intensity_eq`, `IsMarking.laplaceFunctional_eq`, `IsMarking.isPoissonProcess`)
  applied to the functions `(a, m) ↦ m(C)` and `(a, m) ↦ ∫ u dm` on `X × Measure Y`.

**Bibliographic comments.** Poisson cluster processes with iid clusters around the germ points
are the Neyman–Scott processes of J. Neyman and E. L. Scott, *Statistical approach to problems
of cosmology*, J. Roy. Statist. Soc. Ser. B 20 (1958). The branching (Hawkes) processes of
Brémaud §12.1 are Poisson cluster processes whose clusters are the families of the immigrants.
-/

open MeasureTheory ProbabilityTheory ENNReal Set

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X}
  {mY : MeasurableSpace Y} {P : Measure Ω}

/-- The **cluster random measure** `∑_{n < κ} y n` (Brémaud Definition 1.5.1, (1.16)): the
superposition of the clusters `y n`, `n < κ`, attached to the points of a germ process
`∑_{n < κ} δ_{x n}`. -/
noncomputable def clusterMeasure (κ : Ω → ℕ∞) (y : ℕ → Ω → Measure Y) (ω : Ω) : Measure Y :=
  Measure.sum fun n : ℕ => if (n : ℕ∞) < κ ω then y n ω else 0

section Basic

variable {κ : Ω → ℕ∞} {x : ℕ → Ω → X} {y : ℕ → Ω → Measure Y}

/-- The cluster measure is the mixture of the marks of the marked germ process. -/
lemma clusterMeasure_eq_join_map_marking (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Measure Y)
    (ω : Ω) : clusterMeasure κ y ω = ((marking κ x y ω).map Prod.snd).join := by
  ext B hB
  have hm : (marking κ x y ω).map Prod.snd = sumDirac (κ ω) (fun n => y n ω) :=
    sumDirac_map _ _ measurable_snd
  rw [hm, Measure.join_apply hB, lintegral_sumDirac _ _ (Measure.measurable_coe hB),
    clusterMeasure, Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  split_ifs <;> simp

/-- Integrals against the cluster measure, as integrals against the marked germ process. -/
lemma lintegral_clusterMeasure (κ : Ω → ℕ∞) (x : ℕ → Ω → X) (y : ℕ → Ω → Measure Y) (ω : Ω)
    {u : Y → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ b, u b ∂(clusterMeasure κ y ω) =
      ∫⁻ p, (∫⁻ b, u b ∂p.2) ∂(marking κ x y ω) := by
  have hU : Measurable fun p : X × Measure Y => ∫⁻ b, u b ∂p.2 :=
    (Measure.measurable_lintegral hu).comp measurable_snd
  have hm : marking κ x y ω = sumDirac (κ ω) (fun n => (x n ω, y n ω)) := rfl
  rw [hm, lintegral_sumDirac _ _ hU, clusterMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  split_ifs <;> simp

lemma measurable_clusterMeasure (hκ : Measurable κ) (hy : ∀ n, Measurable (y n)) :
    Measurable (clusterMeasure κ y) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have heq : (fun ω => clusterMeasure κ y ω B) =
      fun ω => ∑' n : ℕ, if (n : ℕ∞) < κ ω then y n ω B else 0 := by
    funext ω
    rw [clusterMeasure, Measure.sum_apply _ hB]
    refine tsum_congr fun n => ?_
    split_ifs <;> simp
  rw [heq]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  refine .iSup fun s => s.measurable_fun_sum fun n _ => Measurable.ite ?_ ?_ measurable_const
  · exact hκ (MeasurableSet.of_discrete (s := {k : ℕ∞ | (n : ℕ∞) < k}))
  · exact (Measure.measurable_coe hB).comp (hy n)

/-- **Cluster point process** (Brémaud §1.5): when the clusters are counting measures, the
cluster random measure is a point process. -/
theorem isPointProcess_clusterMeasure
    -- USER-INPUT: the number of germ points is a random variable; Br Def 1.5.1
    (hκ : Measurable κ)
    -- USER-INPUT: the clusters are random measures; Br Def 1.5.1
    (hy : ∀ n, Measurable (y n))
    -- USER-INPUT: the clusters are counting measures (`Z₁(x, ω, ·) ∈ M_p(E)`); Br §1.5
    (hc : ∀ n ω, IsCountingMeasure (y n ω)) :
    IsPointProcess (clusterMeasure κ y) := by
  refine ⟨measurable_clusterMeasure hκ hy, fun ω => ?_⟩
  rw [clusterMeasure]
  refine IsCountingMeasure.sum fun n => ?_
  split_ifs
  · exact hc n ω
  · exact isCountingMeasure_zero

end Basic

section Marking

variable {K : Kernel X (Measure Y)} [IsMarkovKernel K] {κ : Ω → ℕ∞} {x : ℕ → Ω → X}
  {y : ℕ → Ω → Measure Y}

/-- **Intensity measure of a cluster process** (Brémaud (1.17)):
`ν(C) = ∫ K̄(a, C) ν₀(da)`, where `ν₀` is the intensity measure of the germ process and
`K̄(a, ·) = ∫ m(·) K(a, dm)` is the mean measure of the cluster at a germ point `a`. -/
theorem IsMarking.intensity_clusterMeasure
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: given the germ, the clusters are independent with laws `K(x n, ·)`; Br §1.5
    (h : IsMarking K κ x y P) :
    intensity (clusterMeasure κ y) P =
      (intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P).bind fun a => (K a).join := by
  have := sFinite_intensity_sumDirac (P := P) h.measurable_count h.measurable_point
  have hcm : Measurable (clusterMeasure κ y) :=
    measurable_clusterMeasure h.measurable_count h.measurable_mark
  have hJ : Measurable fun a => (K a).join := Measure.measurable_join.comp K.measurable
  ext C hC
  have hF : Measurable fun p : X × Measure Y => p.2 C :=
    (Measure.measurable_coe hC).comp measurable_snd
  calc intensity (clusterMeasure κ y) P C
      = ∫⁻ ω, clusterMeasure κ y ω C ∂P :=
        StatLean.TimeSeries.PointProcess.intensity_apply hcm.aemeasurable hC
    _ = ∫⁻ ω, ∫⁻ p, p.2 C ∂(marking κ x y ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [clusterMeasure_eq_join_map_marking κ x y ω, Measure.join_apply hC]
        exact lintegral_map (Measure.measurable_coe hC) measurable_snd
    _ = ∫⁻ p, p.2 C ∂(intensity (marking κ x y) P) :=
        lintegral_lintegral_eq_lintegral_intensity h.isPointProcess.measurable.aemeasurable hF
    _ = ∫⁻ a, ∫⁻ m, m C ∂(K a) ∂(intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P) := by
        rw [h.intensity_eq]
        exact Measure.lintegral_compProd hF
    _ = _ := by
        rw [Measure.bind_apply hC hJ.aemeasurable]
        exact lintegral_congr fun a => (Measure.join_apply hC).symm

/-- **Laplace functional of a cluster process** (Brémaud (1.19)): `L_N(u) = L_{N₀}(u*)` with
`u*(a) = -log E[exp(-∫ u dZ_a)]`, where `Z_a` is the cluster at a germ point `a`. -/
theorem IsMarking.laplaceFunctional_clusterMeasure
    -- LEAN-ONLY: `P` is s-finite (the book's is a probability measure)
    [SFinite P]
    -- USER-INPUT: given the germ, the clusters are independent with laws `K(x n, ·)`; Br §1.5
    (h : IsMarking K κ x y P) {u : Y → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; Br (1.19)
    (hu : Measurable u) :
    laplaceFunctional (clusterMeasure κ y) P u =
      laplaceFunctional (fun ω => sumDirac (κ ω) (fun n => x n ω)) P
        (fun a => negLog (∫⁻ m, expNeg (∫⁻ b, u b ∂m) ∂(K a))) := by
  have hU : Measurable fun p : X × Measure Y => ∫⁻ b, u b ∂p.2 :=
    (Measure.measurable_lintegral hu).comp measurable_snd
  have h1 : laplaceFunctional (clusterMeasure κ y) P u =
      laplaceFunctional (marking κ x y) P (fun p => ∫⁻ b, u b ∂p.2) := by
    unfold laplaceFunctional
    exact lintegral_congr fun ω => by rw [lintegral_clusterMeasure κ x y ω hu]
  rw [h1]
  exact h.laplaceFunctional_eq hU

/-- **Laplace functional of a Poisson cluster process** (Brémaud (1.20)): for a Poisson germ
process with intensity measure `Λ`,
`L_N(u) = exp(-∫ (1 - E[exp(-∫ u dZ_a)]) Λ(da))`. -/
theorem IsMarking.laplaceFunctional_clusterMeasure_of_isPoissonProcess {Λ : Measure X}
    -- USER-INPUT: given the germ, the clusters are independent with laws `K(x n, ·)`; Br §1.5
    (h : IsMarking K κ x y P)
    -- USER-INPUT: the germ process is a Poisson process with intensity `Λ`; Br (1.20)
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) {u : Y → ℝ≥0∞}
    -- USER-INPUT: `u` is measurable; Br (1.20)
    (hu : Measurable u) :
    laplaceFunctional (clusterMeasure κ y) P u =
      expNeg (∫⁻ a, (1 - ∫⁻ m, expNeg (∫⁻ b, u b ∂m) ∂(K a)) ∂Λ) := by
  have := hη.isProbabilityMeasure
  have hU : Measurable fun p : X × Measure Y => ∫⁻ b, u b ∂p.2 :=
    (Measure.measurable_lintegral hu).comp measurable_snd
  have hus : Measurable fun a => negLog (∫⁻ m, expNeg (∫⁻ b, u b ∂m) ∂(K a)) :=
    measurable_negLog_lintegral_expNeg K hU
  rw [h.laplaceFunctional_clusterMeasure hu, hη.laplaceFunctional_eq hus]
  congr 1
  refine lintegral_congr fun a => ?_
  have hle : ∫⁻ m, expNeg (∫⁻ b, u b ∂m) ∂(K a) ≤ 1 :=
    (lintegral_mono fun m => expNeg_le_one _).trans (by simp)
  rw [expNeg_negLog hle]

/-- **Void probabilities of a Poisson cluster process** (Brémaud Example 1.5.9): for a Poisson
germ process with intensity measure `Λ`,
`P(N(B) = 0) = exp(-∫ P(Z_a(B) ≠ 0) Λ(da))`, where `Z_a` is the cluster at a germ point `a`. -/
theorem IsMarking.measure_clusterMeasure_apply_eq_zero {Λ : Measure X}
    -- USER-INPUT: given the germ, the clusters are independent with laws `K(x n, ·)`; Br §1.5
    (h : IsMarking K κ x y P)
    -- USER-INPUT: the germ process is a Poisson process with intensity `Λ`; Br Ex 1.5.9
    (hη : IsPoissonProcess (fun ω => sumDirac (κ ω) (fun n => x n ω)) Λ P) {B : Set Y}
    -- USER-INPUT: `B` is measurable; Br Ex 1.5.9
    (hB : MeasurableSet B) :
    P {ω | clusterMeasure κ y ω B = 0} = expNeg (∫⁻ a, K a {m | m B ≠ 0} ∂Λ) := by
  have hS : MeasurableSet {m : Measure Y | m B = 0} :=
    Measure.measurable_coe hB (measurableSet_singleton 0)
  have hc : {m : Measure Y | m B ≠ 0} = {m : Measure Y | m B = 0}ᶜ := by
    ext m
    simp
  have h1 : ∀ m : Measure Y, expNeg (∫⁻ b, B.indicator (fun _ => ∞) b ∂m) =
      {m : Measure Y | m B = 0}.indicator 1 m := fun m => by
    rw [lintegral_indicator_const hB, expNeg_top_mul, Set.indicator_apply]
    simp
  rw [measure_apply_eq_zero_eq_laplaceFunctional
      (measurable_clusterMeasure h.measurable_count h.measurable_mark) P hB,
    h.laplaceFunctional_clusterMeasure_of_isPoissonProcess hη (measurable_const.indicator hB)]
  congr 1
  refine lintegral_congr fun a => ?_
  simp_rw [h1]
  rw [lintegral_indicator_one hS, hc, prob_compl_eq_one_sub hS]

end Marking

section Homogeneous

variable {G : Type*} [AddGroup G] {mG : MeasurableSpace G} [MeasurableAdd₂ G]
  {K : Kernel G (Measure G)} [IsMarkovKernel K] {κ : Ω → ℕ∞} {x : ℕ → Ω → G}
  {y : ℕ → Ω → Measure G}

/-- **Intensity measure of a space-homogeneous cluster process** (Brémaud Example 1.5.2,
(1.18)). If the mean measure of the cluster at `a` is the translate by `a` of a fixed measure
`ν_Z`, the intensity measure of the cluster process is the convolution `ν₀ ∗ ν_Z` of the
intensity measure of the germ process with `ν_Z`. -/
theorem IsMarking.intensity_clusterMeasure_conv
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: given the germ, the clusters are independent with laws `K(x n, ·)`; Br §1.5
    (h : IsMarking K κ x y P) {νZ : Measure G}
    -- USER-INPUT: the mean measure of the generic cluster is s-finite; Br Ex 1.5.2
    [SFinite νZ]
    -- USER-INPUT: space-homogeneous clusters: the mean cluster at `a` is `ν_Z(· - a)`; Br (1.18)
    (hK : ∀ a, (K a).join = νZ.map fun b => a + b) :
    intensity (clusterMeasure κ y) P =
      (intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P) ∗ νZ := by
  have hJ : Measurable fun a => (K a).join := Measure.measurable_join.comp K.measurable
  have hfun : (fun a => (K a).join) = fun a => νZ.map fun b => a + b := funext hK
  have hadd : Measurable fun p : G × G => p.1 + p.2 := measurable_add
  rw [h.intensity_clusterMeasure, hfun]
  rw [hfun] at hJ
  ext C hC
  rw [Measure.bind_apply hC hJ.aemeasurable, Measure.conv, Measure.map_apply hadd hC,
    Measure.prod_apply (hadd hC)]
  exact lintegral_congr fun a => Measure.map_apply (measurable_const_add a) hC

/-- **Homogeneous germ and homogeneous clusters** (Brémaud Remark 1.5.3:
`ν = λ₀ ν_Z(E) ℓ^m`). If moreover the intensity measure of the germ process is `c μ` for a
translation-invariant measure `μ`, the intensity measure of the cluster process is
`c ν_Z(G) μ`: the mean number of points per unit volume is multiplied by the mean cluster
size. -/
theorem IsMarking.intensity_clusterMeasure_of_isAddRightInvariant
    -- LEAN-ONLY: `P` is a finite measure (the book's is a probability measure)
    [IsFiniteMeasure P]
    -- USER-INPUT: given the germ, the clusters are independent with laws `K(x n, ·)`; Br §1.5
    (h : IsMarking K κ x y P) {νZ : Measure G}
    -- USER-INPUT: the mean measure of the generic cluster is s-finite; Br Ex 1.5.2
    [SFinite νZ]
    -- USER-INPUT: space-homogeneous clusters: the mean cluster at `a` is `ν_Z(· - a)`; Br (1.18)
    (hK : ∀ a, (K a).join = νZ.map fun b => a + b) {μ : Measure G}
    -- USER-INPUT: `μ` is s-finite and translation invariant (Lebesgue measure); Br Rem 1.5.3
    [SFinite μ] [μ.IsAddRightInvariant] {c : ℝ≥0∞}
    -- USER-INPUT: the germ process has intensity measure `c μ`; Br Rem 1.5.3
    (hη : intensity (fun ω => sumDirac (κ ω) (fun n => x n ω)) P = c • μ) :
    intensity (clusterMeasure κ y) P = (c * νZ univ) • μ := by
  have hadd : Measurable fun p : G × G => p.1 + p.2 := measurable_add
  have hconv : μ ∗ νZ = νZ univ • μ := by
    ext C hC
    rw [Measure.conv, Measure.map_apply hadd hC, Measure.smul_apply, smul_eq_mul]
    calc (μ.prod νZ) ((fun p : G × G => p.1 + p.2) ⁻¹' C)
        = ∫⁻ b, μ ((fun a => (a, b)) ⁻¹' ((fun p : G × G => p.1 + p.2) ⁻¹' C)) ∂νZ :=
          Measure.prod_apply_symm (hadd hC)
      _ = ∫⁻ _, μ C ∂νZ := lintegral_congr fun b => measure_preimage_add_right μ b C
      _ = νZ univ * μ C := by rw [lintegral_const, mul_comm]
  rw [h.intensity_clusterMeasure_conv hK, hη, Measure.conv_smul_left, hconv, smul_smul]

end Homogeneous

end StatLean.TimeSeries.PointProcess
