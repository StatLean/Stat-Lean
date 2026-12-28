module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second moments of weighted inner products

Orthogonality of the first and second order terms in a quadratic statistic of independent
Hilbert space observations. The weights are symmetric with zero diagonal. The observations
need not have the same distribution. Square integrability of each observation suffices.

Contributor derivation by centering. For the two-sample application see Wei, Jalali
and Sutherland (arXiv:2512.13997v2), equation (1). The proof here uses no variance formula
from that paper.
-/

open ProbabilityTheory MeasureTheory Finset
open scoped RealInnerProductSpace

namespace StatLean.NonparametricStatistics

variable {Ω ι E : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable [SecondCountableTopology E]
variable {Z : ι → Ω → E}

omit [IsProbabilityMeasure P] [CompleteSpace E] [SecondCountableTopology E] in
private lemma inner_memLp_two {X Y : Ω → E}
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hi : IndepFun X Y P) :
    MemLp (fun ω => ⟪X ω, Y ω⟫) 2 P := by
  have hm := hx.aestronglyMeasurable.inner (𝕜 := ℝ) hy.aestronglyMeasurable
  have hi' : IndepFun (fun ω => ‖X ω‖ ^ 2) (fun ω => ‖Y ω‖ ^ 2) P :=
    hi.comp (φ := fun x => ‖x‖ ^ 2) (ψ := fun y => ‖y‖ ^ 2) (by fun_prop) (by fun_prop)
  have hb := hi'.integrable_mul hx.norm.integrable_sq hy.norm.integrable_sq
  refine (memLp_two_iff_integrable_sq_norm hm).2 (hb.mono' (by fun_prop) ?_)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.mul_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

omit [IsProbabilityMeasure P] [SecondCountableTopology E] in
private lemma inner_centered {X Y : Ω → E}
    (hx : Integrable X P) (hy : Integrable Y P)
    (hi : IndepFun X Y P) (hz : ∫ ω, X ω ∂P = 0) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂P = 0 := by
  have h := hi.integral_bilin hx hy (innerSL ℝ)
  rw [hz, map_zero] at h
  exact h

-- The first index occurs only once. The remaining three indices can coincide.
private lemma isolate_index
    (hi : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hL : ∀ i, MemLp (Z i) 2 P) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (g : E × E → ℝ) (hg : Measurable g)
    (h2 : MemLp (fun ω => g (Z k ω, Z l ω)) 2 P) :
    ∫ ω, ⟪Z i ω, Z j ω⟫ * g (Z k ω, Z l ω) ∂P = 0 := by
  let S : Set ι := {i}
  let T : Set ι := {r | i ≠ r}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun a ha ht => ht (Eq.symm ha)
  have hs := hi.indepFun_set S T hd hm
  let V : (T → E) → E := fun x =>
    g (x ⟨k, hik⟩, x ⟨l, hil⟩) • x ⟨j, hij⟩
  have hv : Measurable V := by
    dsimp only [V]
    exact (hg.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).smul
      (measurable_pi_apply _)
  have hV : IndepFun (Z i) (fun ω => g (Z k ω, Z l ω) • Z j ω) P :=
    hs.comp (measurable_pi_apply (⟨i, rfl⟩ : S)) hv
  have hV2 : MemLp (fun ω => g (Z k ω, Z l ω) • Z j ω) 1 P := h2.smul (hL j)
  have he := inner_centered ((hL i).integrable (by norm_num)) (memLp_one_iff_integrable.mp hV2)
    hV (hz i)
  simpa only [real_inner_smul_right, mul_comm] using he

omit [IsProbabilityMeasure P] in
private lemma sum_product_integral {α β : Type*} [Fintype α] [Fintype β]
    {f : α → Ω → ℝ} {g : β → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 P) (hg : ∀ j, MemLp (g j) 2 P) :
    (∫ ω, (∑ i, f i ω) * ∑ j, g j ω ∂P) =
      ∑ i, ∑ j, ∫ ω, f i ω * g j ω ∂P := by
  have hm : ∀ i j, Integrable (fun ω => f i ω * g j ω) P :=
    fun i j => (hf i).integrable_mul (hg j)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hm i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hm i j

variable {W : ι → ι → ℝ}

/-- The contribution of an ordered pair. -/
private noncomputable def edge (W : ι → ι → ℝ) (Z : ι → Ω → E) (p : ι × ι) (ω : Ω) : ℝ :=
  W p.1 p.2 * ⟪Z p.1 ω, Z p.2 ω⟫

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma edge_memLp (hi : iIndepFun Z P) (hL : ∀ i, MemLp (Z i) 2 P)
    (hd : ∀ i, W i i = 0) (p : ι × ι) : MemLp (edge W Z p) 2 P := by
  by_cases h : p.1 = p.2
  · unfold edge
    simp only [h, hd, zero_mul]
    exact memLp_const _
  exact (inner_memLp_two (hL _) (hL _) (hi.indepFun h)).const_mul _

omit [SecondCountableTopology E] in
private lemma edge_mean (hi : iIndepFun Z P) (hL : ∀ i, MemLp (Z i) 2 P)
    (hd : ∀ i, W i i = 0) (p : ι × ι) :
    (∫ ω, edge W Z p ω ∂P) =
      W p.1 p.2 * ⟪∫ ω, Z p.1 ω ∂P, ∫ ω, Z p.2 ω ∂P⟫ := by
  by_cases h : p.1 = p.2
  · simp [edge, h, hd]
  unfold edge
  rw [integral_const_mul]
  exact congrArg (W p.1 p.2 * ·) ((hi.indepFun h).integral_bilin
    ((hL _).integrable (by norm_num)) ((hL _).integrable (by norm_num)) (innerSL ℝ))

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
private lemma edge_swap (hs : ∀ i j, W i j = W j i) (i j : ι) (ω : Ω) :
    edge W Z (i, j) ω = edge W Z (j, i) ω := by
  simp only [edge, hs i j, real_inner_comm (Z i ω)]

private lemma edge_isolate (hi : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hL : ∀ i, MemLp (Z i) 2 P) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hd : ∀ i, W i i = 0) {i j k l : ι} (hik : i ≠ k) (hil : i ≠ l) :
    ∫ ω, edge W Z (i, j) ω * edge W Z (k, l) ω ∂P = 0 := by
  by_cases hij : i = j
  · simp [edge, hij, hd]
  let g : E × E → ℝ := fun z => W k l * ⟪z.1, z.2⟫
  have he := isolate_index hi hm hL hz hij hik hil g (by unfold g; fun_prop)
    (edge_memLp hi hL hd (k, l))
  simp only [edge, mul_assoc, integral_const_mul]
  exact (congrArg (W i j * ·) he).trans (mul_zero _)

private lemma edge_orthogonal (hi : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hL : ∀ i, MemLp (Z i) 2 P) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0)
    (p q : ι × ι) (hdirect : q ≠ p) (hrev : q ≠ p.swap) :
    ∫ ω, edge W Z p ω * edge W Z q ω ∂P = 0 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  by_cases h : i = j
  · simp [edge, h, hd]
  by_cases hk : i = k
  · have hl : j ≠ l := fun e => hdirect (Prod.ext hk.symm e.symm)
    simp_rw [edge_swap hs i j]
    exact edge_isolate hi hm hL hz hd (fun e => h (hk.trans e.symm)) hl
  by_cases hl : i = l
  · have hk' : j ≠ k := fun e => hrev (Prod.ext e.symm hl.symm)
    simp_rw [edge_swap hs i j]
    exact edge_isolate hi hm hL hz hd hk' (fun e => h (hl.trans e.symm))
  exact edge_isolate hi hm hL hz hd hk hl

variable [Fintype ι]

private lemma edge_second_moment (hi : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hL : ∀ i, MemLp (Z i) 2 P) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) :
    (∫ ω, (∑ p, edge W Z p ω) ^ 2 ∂P) =
      2 * ∑ i, ∑ j, W i j ^ 2 * ∫ ω, ⟪Z i ω, Z j ω⟫ ^ 2 ∂P := by
  classical
  have hW := edge_memLp hi hL hd
  simp_rw [sq (∑ p, edge W Z p _)]
  rw [sum_product_integral hW hW, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [edge, hij, hd]
  let s : Finset (ι × ι) := {(i, j), (j, i)}
  have hji : (i, j) ∉ ({(j, i)} : Finset (ι × ι)) := by simp [hij]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun q _ hq => ?_)]
  · rw [Finset.sum_insert hji, Finset.sum_singleton]
    simp_rw [← edge_swap hs i j, ← sq, edge, mul_pow, integral_const_mul]
    ring
  · have hq' : q ≠ (i, j) ∧ q ≠ (j, i) := by simpa only [s, mem_insert,
      mem_singleton, not_or] using hq
    exact edge_orthogonal hi hm hL hz hs hd _ _ hq'.1 hq'.2

omit [SecondCountableTopology E] in
private lemma linear_second_moment (hi : iIndepFun Z P) (hL : ∀ i, MemLp (Z i) 2 P)
    (hz : ∀ i, ∫ ω, Z i ω ∂P = 0) (r : ι → E) :
    (∫ ω, (∑ i, ⟪Z i ω, r i⟫) ^ 2 ∂P) =
      ∑ i, ∫ ω, ⟪Z i ω, r i⟫ ^ 2 ∂P := by
  have hr (i : ι) := (hL i).inner_const (𝕜 := ℝ) (r i)
  simp_rw [sq]
  rw [sum_product_integral hr hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hij
    have h : IndepFun (fun ω => ⟪Z i ω, r i⟫) (fun ω => ⟪Z j ω, r j⟫) P :=
      (hi.indepFun hij.symm).comp (φ := fun x => ⟪x, r i⟫) (ψ := fun x => ⟪x, r j⟫)
        (by fun_prop) (by fun_prop)
    rw [h.integral_fun_mul_eq_mul_integral
      (hr i).aestronglyMeasurable (hr j).aestronglyMeasurable]
    have he : (∫ ω, ⟪Z i ω, r i⟫ ∂P) = 0 := by
      simp_rw [real_inner_comm (r i)]
      rw [integral_inner ((hL i).integrable (by norm_num)), hz i, inner_zero_right]
    exact (congrArg (· * _) he).trans (zero_mul _)
  · simp

private lemma edge_linear_integral (hi : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hL : ∀ i, MemLp (Z i) 2 P) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) (r : ι → E) :
    (∫ ω, (∑ p, edge W Z p ω) * ∑ i, ⟪Z i ω, r i⟫ ∂P) = 0 := by
  have hr (i : ι) := (hL i).inner_const (𝕜 := ℝ) (r i)
  rw [sum_product_integral (edge_memLp hi hL hd) hr]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => Finset.sum_eq_zero fun k _ => ?_
  have h (a b : ι) (hab : a ≠ b) (hak : a ≠ k) :
      (∫ ω, edge W Z (a, b) ω * ⟪Z k ω, r k⟫ ∂P) = 0 := by
    have he := isolate_index hi hm hL hz hab hak hak
      (fun z => ⟪z.1, r k⟫) (by fun_prop) (hr k)
    simp only [edge, mul_assoc, integral_const_mul, he, mul_zero]
  by_cases hij : i = j
  · simp [edge, hij, hd]
  by_cases hik : i = k
  · simp_rw [edge_swap hs i j]
    exact h j i (Ne.symm hij) (fun e => hij (hik.trans e.symm))
  exact h i j hij hik

/-- Weighted sum of the ordered inner products. -/
noncomputable def innerStatistic (W : ι → ι → ℝ) (z : ι → E) : ℝ :=
  ∑ i, ∑ j, W i j * ⟪z i, z j⟫

/-- Row-weighted linear combination of the means. -/
noncomputable def innerDirection (W : ι → ι → ℝ) (u : ι → E) (i : ι) : E :=
  ∑ j, W i j • u j

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
private lemma innerStatistic_edge (W : ι → ι → ℝ) (Z : ι → Ω → E) (ω : Ω) :
    innerStatistic W (fun i => Z i ω) = ∑ p, edge W Z p ω := by
  rw [Fintype.sum_prod_type]
  rfl

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Second moments suffice for a zero-diagonal statistic, even for unbounded features. -/
theorem innerStatistic_memLp_two
    -- USER-INPUT: joint independence of the observations
    (hi : iIndepFun Z P)
    -- USER-INPUT: finite second moments
    (hL : ∀ i, MemLp (Z i) 2 P)
    -- USER-INPUT: no self-pairs
    (hd : ∀ i, W i i = 0) :
    MemLp (fun ω => innerStatistic W (fun i => Z i ω)) 2 P := by
  simp_rw [innerStatistic_edge]
  exact memLp_finsetSum _ fun p _ => edge_memLp hi hL hd p

omit [SecondCountableTopology E] in
/-- Expectation of a diagonal-free statistic is the same statistic on the means. -/
theorem integral_innerStatistic
    -- USER-INPUT: joint independence of the observations
    (hi : iIndepFun Z P)
    -- USER-INPUT: finite second moments
    (hL : ∀ i, MemLp (Z i) 2 P)
    -- USER-INPUT: no self-pairs
    (hd : ∀ i, W i i = 0) :
    (∫ ω, innerStatistic W (fun i => Z i ω) ∂P) =
      innerStatistic W (fun i => ∫ ω, Z i ω ∂P) := by
  simp_rw [innerStatistic_edge]
  rw [integral_finsetSum _ (fun p _ => (edge_memLp hi hL hd p).integrable (by norm_num)),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => edge_mean hi hL hd (i, j)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
private lemma innerStatistic_center (hs : ∀ i j, W i j = W j i) (z u : ι → E) :
    innerStatistic W z - innerStatistic W u =
      innerStatistic W (fun i => z i - u i) +
        2 * ∑ i, ⟪z i - u i, innerDirection W u i⟫ := by
  let d := fun i => z i - u i
  let t := fun i j => W i j * ⟪d i, u j⟫
  have he : (∑ i, ⟪z i - u i, innerDirection W u i⟫) = ∑ i, ∑ j, t i j := by
    simp only [innerDirection, inner_sum, real_inner_smul_right, t, d]
  rw [he, two_mul]
  conv_rhs => rhs; rhs; rw [Finset.sum_comm]
  unfold innerStatistic
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [t, d]
  rw [hs j i]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (z j) (u i),
    real_inner_comm (u j) (u i)]
  ring

omit [IsProbabilityMeasure P] in
private lemma quadratic_integral {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hz : (∫ ω, f ω * g ω ∂P) = 0) :
    (∫ ω, (f ω + 2 * g ω) ^ 2 ∂P) =
      4 * (∫ ω, g ω ^ 2 ∂P) + (∫ ω, f ω ^ 2 ∂P) := by
  have hfg : Integrable (fun ω => 4 * (f ω * g ω)) P :=
    (hf.integrable_mul hg).const_mul 4
  have hgg : Integrable (fun ω => 4 * g ω ^ 2) P :=
    hg.integrable_sq.const_mul 4
  have he (ω) : (f ω + 2 * g ω) ^ 2 = f ω ^ 2 + 4 * (f ω * g ω) + 4 * g ω ^ 2 := by
    ring
  simp_rw [he]
  have ha : Integrable (fun ω => f ω ^ 2 + 4 * (f ω * g ω)) P := hf.integrable_sq.add hfg
  rw [integral_add ha hgg, integral_add hf.integrable_sq hfg,
    integral_const_mul, hz, integral_const_mul]
  ring

private lemma centered_statistic_moment (hi : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hL : ∀ i, MemLp (Z i) 2 P) (hz : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) (r : ι → E) :
    (∫ ω, (innerStatistic W (fun i => Z i ω) + 2 * ∑ i, ⟪Z i ω, r i⟫) ^ 2 ∂P) =
      4 * (∑ i, ∫ ω, ⟪Z i ω, r i⟫ ^ 2 ∂P) +
        2 * ∑ i, ∑ j, W i j ^ 2 * ∫ ω, ⟪Z i ω, Z j ω⟫ ^ 2 ∂P := by
  have hW := memLp_finsetSum univ fun p _ => edge_memLp hi hL hd p
  have hr := memLp_finsetSum univ fun i _ => (hL i).inner_const (𝕜 := ℝ) (r i)
  simp_rw [innerStatistic_edge]
  rw [quadratic_integral hW hr (edge_linear_integral hi hm hL hz hs hd r),
    linear_second_moment hi hL hz r, edge_second_moment hi hm hL hz hs hd]

/-- Exact variance split into single-index and unordered-pair contributions.
Only like and reversed pairs of centered inner products survive in the double sum. -/
theorem variance_innerStatistic
    -- USER-INPUT: joint independence of the observations
    (hi : iIndepFun Z P)
    -- USER-INPUT: measurability of the observations
    (hm : ∀ i, Measurable (Z i))
    -- USER-INPUT: finite second moments
    (hL : ∀ i, MemLp (Z i) 2 P)
    -- USER-INPUT: symmetric weights
    (hs : ∀ i j, W i j = W j i)
    -- USER-INPUT: no self-pairs
    (hd : ∀ i, W i i = 0) :
    let u := fun i => ∫ ω, Z i ω ∂P
    let D := fun i ω => Z i ω - u i
    Var[fun ω => innerStatistic W (fun i => Z i ω); P] =
      4 * (∑ i, ∫ ω, ⟪D i ω, innerDirection W u i⟫ ^ 2 ∂P) +
        2 * ∑ i, ∑ j, W i j ^ 2 * ∫ ω, ⟪D i ω, D j ω⟫ ^ 2 ∂P := by
  intro u D
  have hD : iIndepFun D P :=
    hi.comp (fun i x => x - u i) (fun _ => measurable_id.sub measurable_const)
  have hDm : ∀ i, Measurable (D i) := fun i => (hm i).sub measurable_const
  have hDL : ∀ i, MemLp (D i) 2 P := fun i => (hL i).sub (memLp_const (u i))
  have hz (i) : (∫ ω, D i ω ∂P) = 0 := by
    dsimp only [D]
    rw [integral_sub ((hL i).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self _
  rw [variance_eq_integral (innerStatistic_memLp_two hi hL hd).aemeasurable,
    integral_innerStatistic hi hL hd]
  simp_rw [innerStatistic_center hs]
  exact centered_statistic_moment hD hDm hDL hz hs hd (innerDirection W u)

end StatLean.NonparametricStatistics
