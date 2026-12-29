import StatLean.ExperimentalDesign.SurveySampling.MeanDesign
import StatLean.ExperimentalDesign.ForMathlib.ClippedSquare

/-!
# Risk comparisons with a finite urn prior

The comparison uses the same response space as `MeanDesign`.
Randomized rules are handled using the penalty in `ClippedSquare`.

## Pointwise admissibility with an average inspection budget

A finite Pólya prior is rebuilt for each point of the box. This avoids any
regularity assumption on the dependence of a decision on its observations.
The prior has positive mass at the chosen population, a linear prediction
identity and an exchangeable second moment. The design is chosen in advance.

We use the binary comparison in `MeanDesign`.
For the classical urn construction see Blackwell and MacQueen (1973), p. 353.
-/

open Finset

noncomputable section

namespace StatLean.ExperimentalDesign.MeanComparison

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The predictor uses all observed labels, with the indicated coefficient
depending on the realized sample size. The empty sample reports the center. -/
def forecast (t A b : ℝ) (y : U → ℝ) (s : Finset U) : ℝ :=
  t + (A + b * Fintype.card U) / ((Fintype.card U : ℝ) * (A + b * s.card)) *
    ∑ i ∈ s, (y i - t)

/-- Integrated squared prediction error at size `k`, given the prior moment `r`. -/
def price (A b r : ℝ) (N k : ℕ) : ℝ :=
  r * A * (N - k : ℝ) / (N * (A + b * k))

private def countAt (s : Finset U) (x : U → C) (a : C) : ℕ :=
  ∑ j ∈ s, if x j = a then 1 else 0

private def rising (w b : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, (w + b * j)

private def density (w : C → ℝ) (b : ℝ) (s : Finset U) (x : U → C) : ℝ :=
  ∏ a, rising (w a) b (countAt s x a)

omit [Fintype U] [DecidableEq U] in
private lemma density_pos {w : C → ℝ} {b : ℝ} (hw : ∀ a, 0 < w a) (hb : 0 ≤ b)
    (s : Finset U) (x : U → C) : 0 < density w b s x := by
  exact prod_pos fun a _ => prod_pos fun j _ =>
    add_pos_of_pos_of_nonneg (hw a) (mul_nonneg hb (Nat.cast_nonneg _))

omit [Fintype U] in
private lemma density_update (w : C → ℝ) (b : ℝ) (s : Finset U)
    (x : U → C) {i : U} (hi : i ∉ s) (a : C) :
    density w b (insert i s) (Function.update x i a) =
      density w b s x * (w a + b * countAt s x a) := by
  have hc (j : C) : countAt (insert i s) (Function.update x i a) j =
      countAt s x j + (if a = j then 1 else 0) := by
    unfold countAt
    rw [sum_insert hi, Function.update_self, add_comm]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (show u ≠ i by rintro rfl; exact hi hu)]
  have fe (j : C) : rising (w j) b (countAt (insert i s) (Function.update x i a) j) =
      rising (w j) b (countAt s x j) * (if a = j then w a + b * countAt s x a else 1) := by
    rw [hc]
    by_cases h : a = j
    · subst j
      simp only [ite_true, rising, prod_range_succ]
    · simp [h]
  simp only [density, fe, prod_mul_distrib]
  simp

omit [Fintype U] [DecidableEq U] in
private lemma countAt_test (s : Finset U) (x : U → C) (f : C → ℝ) :
    ∑ a, (countAt s x a : ℝ) * f a = ∑ i ∈ s, f (x i) := by
  simp only [countAt, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

omit [Fintype U] [DecidableEq U] in
private lemma replenished (s : Finset U) (x : U → C) (w f : C → ℝ) (b : ℝ) :
    ∑ a, (w a + b * countAt s x a) * f a =
      (∑ a, w a * f a) + b * ∑ i ∈ s, f (x i) := by
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, countAt_test]

private def interchange (i : U) : ((U → C) × C) ≃ ((U → C) × C) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨x,a⟩; simp
  right_inv := by rintro ⟨x,a⟩; simp

omit [DecidableEq C] in
private lemma replace_test [Nonempty C] (i : U) (g : (U → C) → ℝ)
    (h : ∀ x : U → C, ∑ a, g (Function.update x i a) = 0) :
    ∑ x, g x = 0 := by
  let e := interchange (C := C) i
  have he := Equiv.sum_comp e (fun p => g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ x : U → C, ∑ a : C, g (Function.update x i a)) =
    ∑ x : U → C, ∑ _ : C, g x at he
  simp only [h, sum_const_zero, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

omit [Fintype C] [DecidableEq C] in
private lemma erased_total (i : U) (v : C → ℝ) (x : U → C) (a : C) :
    ∑ j, v (Function.update x i a j) = v a + ∑ j ∈ univ.erase i, v (x j) := by
  rw [← add_sum_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

private lemma urn_identity [Nonempty C] {w v : C → ℝ} {A b : ℝ}
    (ha : ∑ a, w a = A) (hv : ∑ a, w a * v a = 0) (i : U)
    (f : (U → C) → ℝ) (hf : ∀ x a, f (Function.update x i a) = f x) :
    ∑ x, density w b univ x *
      (((A + b * Fintype.card U) * v (x i) - b * ∑ j, v (x j)) * f x) = 0 := by
  apply replace_test i
  intro x
  let s := (univ : Finset U).erase i
  let W := density w b s x
  let m := fun a => w a + b * countAt s x a
  let c := A + b * s.card
  let L := ∑ j ∈ s, v (x j)
  have h₁ : ∑ a, m a = c := by
    simpa [m, c, ha] using replenished s x w (fun _ => 1) b
  have h₂ : ∑ a, m a * v a = b * L := by
    simpa [m, L, hv] using replenished s x w v b
  have hn : (Fintype.card U : ℝ) = s.card + (1 : ℝ) := by
    exact_mod_cast (show Fintype.card U = s.card + 1 by
      simpa only [s, card_univ] using (card_erase_add_one (mem_univ i)).symm)
  have hw (a : C) : density w b univ (Function.update x i a) = W * m a := by
    have h := density_update w b s x (show i ∉ s from notMem_erase _ _) a
    rwa [show insert i s = univ from insert_erase (mem_univ _)] at h
  calc
    _ = ∑ a, W * f x * (c * (m a * v a) - b * L * m a) := by
      refine sum_congr rfl fun a _ => ?_
      rw [hf, hw, erased_total, Function.update_self, hn]
      dsimp only [c, L, s]
      ring
    _ = 0 := by
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, h₁, h₂]
      ring

omit [DecidableEq U] in
private lemma density_perm (w : C → ℝ) (b : ℝ) (x : U → C) (e : U ≃ U) :
    density w b univ (x ∘ e) = density w b univ x := by
  refine prod_congr rfl fun a _ => ?_
  congr 1
  exact Equiv.sum_comp e fun i => if x i = a then (1 : ℕ) else 0

private def rename (e : U ≃ U) : (U → C) ≃ (U → C) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def value (v : C → ℝ) (x : U → C) (i : U) : ℝ := v (x i)

private def measureMoment (p : PMF (U → C)) (v : C → ℝ) (t : ℝ) : ℝ :=
  pmfExpect p fun x => (populationMean (value v x) - t) ^ 2

/-- The set of permissible scores is tested against every function constant
under changing the unobserved coordinate. -/
private def Score (p : PMF (U → C)) (v : C → ℝ) (t A b : ℝ) : Prop :=
  ∀ (i : U) (f : (U → C) → ℝ), (∀ x a, f (Function.update x i a) = f x) →
    pmfExpect p (fun x => ((A + b * Fintype.card U) * (v (x i) - t) -
      b * ∑ j, (v (x j) - t)) * f x) = 0

private def Invariant (p : PMF (U → C)) : Prop :=
  ∀ (e : U ≃ U) (g : (U → C) → ℝ), pmfExpect p (fun x => g (x ∘ e)) = pmfExpect p g

omit [DecidableEq C] in
private lemma exists_prior [Nonempty C] {w v : C → ℝ} {t A b : ℝ}
    (hw : ∀ a, 0 < w a) (hb : 0 ≤ b) (ha : ∑ a, w a = A)
    (hv : ∑ a, w a * (v a - t) = 0) :
    ∃ p : PMF (U → C), (∀ x, x ∈ p.support) ∧ Score p v t A b ∧ Invariant p := by
  classical
  let q := fun x : U → C => ENNReal.ofReal (density w b univ x)
  have hq (x : U → C) : 0 < q x := ENNReal.ofReal_pos.mpr (density_pos hw hb _ _)
  have h0 : ∑' x, q x ≠ 0 := by
    rw [tsum_fintype]
    obtain ⟨a⟩ := (inferInstance : Nonempty C)
    exact (lt_of_lt_of_le (hq (fun _ => a)) (single_le_sum (fun x _ => (hq x).le)
      (mem_univ _))).ne'
  have ht : ∑' x, q x ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  let p := PMF.normalize q h0 ht
  let L := ((∑' x, q x)⁻¹).toReal
  have mass (x) : (p x).toReal = density w b univ x * L := by
    dsimp only [p]
    rw [PMF.normalize_apply, ENNReal.toReal_mul]
    exact congrArg (· * L) (ENNReal.toReal_ofReal (density_pos hw hb univ x).le)
  refine ⟨p, fun x => (PMF.mem_support_normalize_iff h0 ht x).mpr (hq x).ne', ?_, ?_⟩
  · intro i f hf
    have h := urn_identity (v := fun a => v a - t) (b := b) ha hv i f hf
    unfold pmfExpect
    rw [← zero_mul L, ← h, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mass]
    ring
  · intro e g
    have he := Equiv.sum_comp (rename (C := C) e) fun x => (p x).toReal * g x
    refine Eq.trans ?_ he
    refine sum_congr rfl fun x _ => ?_
    change (p x).toReal * g (x ∘ e) = (p (x ∘ e)).toReal * g (x ∘ e)
    rw [mass, mass, density_perm]

omit [DecidableEq U] [DecidableEq C] [Fintype C] in
private lemma total_center (hN : 0 < Fintype.card U) (v : C → ℝ) (t : ℝ) (x : U → C) :
    ∑ j, (v (x j) - t) =
      (Fintype.card U : ℝ) * (populationMean (value v x) - t) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by positivity
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, populationMean, value]
  field_simp

omit [DecidableEq C] in
private lemma prior_moment (hN : 0 < Fintype.card U) (p : PMF (U → C)) (hi : Invariant p)
    (v : C → ℝ) (t : ℝ) (i : U) :
    pmfExpect p (fun x => (v (x i) - t) * (populationMean (value v x) - t)) =
      measureMoment p v t := by
  let Z := fun x : U → C => populationMean (value v x) - t
  let f := fun j (x : U → C) => (v (x j) - t) * Z x
  have he (j : U) : pmfExpect p (f j) = pmfExpect p (f i) := by
    let e := Equiv.swap i j
    have hZ (x : U → C) : Z (x ∘ e) = Z x := by
      have hx := Equiv.sum_comp e fun k => v (x k)
      simp only [Z, populationMean, value, Function.comp_apply]
      rw [hx]
    rw [← hi e (f i)]
    congr 1
    funext x
    simp [f, hZ, show e i = j from Equiv.swap_apply_left i j]
  have hs : pmfExpect p (fun x => ∑ j, f j x) =
      (Fintype.card U : ℝ) * pmfExpect p (f i) := by
    rw [pmfExpect_sum p univ f]
    simp only [he, sum_const, card_univ, nsmul_eq_mul]
  apply mul_left_cancel₀ (show (Fintype.card U : ℝ) ≠ 0 by positivity)
  change (Fintype.card U : ℝ) * pmfExpect p (f i) = _
  rw [← hs, measureMoment, ← pmfExpect_smul]
  congr 1
  funext x
  dsimp only [f, Z]
  rw [← sum_mul, total_center hN]
  ring

omit [DecidableEq C] in
private lemma orthogonal {v : C → ℝ} {t A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hN : 0 < Fintype.card U) (p : PMF (U → C)) (hp : Score p v t A b)
    (s : Finset U) (f : (U → C) → ℝ)
    (hf : ∀ i ∉ s, ∀ x a, f (Function.update x i a) = f x) :
    pmfExpect p (fun x => (populationMean (value v x) -
      forecast t A b (value v x) s) * f x) = 0 := by
  let R := A + b * Fintype.card U
  let K := A + b * s.card
  let L := fun x : U → C => ∑ j, (v (x j) - t)
  let g := fun i (x : U → C) => (R * (v (x i) - t) - b * L x) * f x
  have he : pmfExpect p (fun x => ∑ i ∈ sᶜ, g i x) = 0 := by
    rw [pmfExpect_sum p sᶜ g]
    exact sum_eq_zero fun i hi => hp i f (hf i (mem_compl.mp hi))
  have eqn (x : U → C) :
      ∑ i ∈ sᶜ, g i x =
        (K * L x - R * ∑ j ∈ s, (v (x j) - t)) * f x := by
    have hx : ∑ i ∈ sᶜ, (v (x i) - t) = L x - ∑ i ∈ s, (v (x i) - t) :=
      eq_sub_of_add_eq (sum_compl_add_sum s (fun i => v (x i) - t))
    simp only [g, ← sum_mul, sum_sub_distrib, ← mul_sum, hx, sum_const, card_compl,
      Nat.cast_sub s.card_le_univ, nsmul_eq_mul]
    dsimp only [R, K]
    ring
  have hk : 0 < K := by dsimp [K]; positivity
  have hd : (Fintype.card U : ℝ) * K ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  rw [mul_zero, ← pmfExpect_smul, ← he]
  congr 1
  funext x
  rw [eqn, show L x = _ from total_center hN v t x]
  change (Fintype.card U : ℝ) * K *
    ((populationMean (value v x) - (t + R / (Fintype.card U * K) *
      ∑ j ∈ s, (v (x j) - t))) * f x) = _
  field_simp
  ring

omit [DecidableEq U] in
private lemma forecast_congr (s : Finset U) {y z : U → ℝ} (h : ∀ i ∈ s, y i = z i)
    (t A b : ℝ) : forecast t A b y s = forecast t A b z s := by
  have e : ∑ j ∈ s, (y j - t) = ∑ j ∈ s, (z j - t) :=
    sum_congr rfl fun j hj => congrArg (· - t) (h j hj)
  simp only [forecast, e]

omit [DecidableEq C] in
private lemma integrated_loss {v : C → ℝ} {t A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hN : 0 < Fintype.card U) (p : PMF (U → C))
    (hp : Score p v t A b) (hi : Invariant p) (s : Finset U) (g : (U → ℝ) → ℝ)
    (hg : ∀ y z, (∀ i ∈ s, y i = z i) → g y = g z) :
    pmfExpect p (fun x => (g (value v x) - populationMean (value v x)) ^ 2) =
      price A b (measureMoment p v t) (Fintype.card U) s.card +
      pmfExpect p (fun x => (g (value v x) - forecast t A b (value v x) s) ^ 2) := by
  let Z := fun x : U → C => populationMean (value v x) - t
  let P := fun x => forecast t A b (value v x) s
  let R := fun x => g (value v x)
  let f := fun x => 2 * (R x - t) - (P x - t)
  let c := (A + b * Fintype.card U) / ((Fintype.card U : ℝ) * (A + b * s.card))
  let r := measureMoment p v t
  have hf (i : U) (hi : i ∉ s) (x : U → C) (a : C) : f (Function.update x i a) = f x := by
    have eqn (j : U) (hj : j ∈ s) :
        value v (Function.update x i a) j = value v x j := by
      have hn : j ≠ i := by rintro rfl; exact hi hj
      simp only [value, Function.update_of_ne hn]
    dsimp only [f, R, P]
    rw [hg _ _ eqn, forecast_congr s eqn]
  have ho : pmfExpect p (fun x => (populationMean (value v x) - P x) * f x) = 0 :=
    orthogonal hA hb hN p hp s f hf
  have hcross : pmfExpect p (fun x => (P x - t) * Z x) = c * (s.card * r) := by
    let a := fun i (x : U → C) => (v (x i) - t) * Z x
    have ae (i : U) : pmfExpect p (a i) = r := prior_moment hN p hi v t i
    have eqn : (fun x => (P x - t) * Z x) = fun x => c * ∑ i ∈ s, a i x := by
      funext x
      simp only [P, forecast, c, value, a, add_sub_cancel_left, ← sum_mul, mul_assoc]
    rw [eqn, pmfExpect_smul, pmfExpect_sum p s a]
    simp only [ae, sum_const, nsmul_eq_mul]
  have he : (fun x => (g (value v x) - populationMean (value v x)) ^ 2) =
      fun x => (Z x ^ 2 - (P x - t) * Z x) +
        (g (value v x) - forecast t A b (value v x) s) ^ 2 -
        (populationMean (value v x) - P x) * f x := by
    funext x
    dsimp only [Z, f, P, R]
    ring
  rw [he, pmfExpect_sub, pmfExpect_add, pmfExpect_sub, hcross, ho, sub_zero]
  congr 1
  change r - c * (s.card * r) = price A b r (Fintype.card U) s.card
  have hk : 0 < A + b * s.card := by positivity
  dsimp only [c, price]
  field_simp
  ring

variable {Ω : Type*} [Fintype Ω]

private lemma expect_support (p : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ s ∈ p.support, f s = g s) : pmfExpect p f = pmfExpect p g := by
  unfold pmfExpect
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ p.support
  · rw [h s hs]
  have e : p s = 0 := not_ne_iff.mp (fun a => hs ((p.mem_support_iff s).mpr a))
  simp [e]

private lemma vanish (p : PMF Ω) {f : Ω → ℝ}
    (hf : ∀ s, 0 ≤ f s) (hz : pmfExpect p f = 0) (s) (hs : s ∈ p.support) : f s = 0 := by
  have eq := (sum_eq_zero_iff_of_nonneg
    (fun t _ => mul_nonneg (ENNReal.toReal_nonneg (a := p t)) (hf t))).mp hz s
      (mem_univ _)
  exact (mul_eq_zero.mp eq).resolve_left
    (ENNReal.toReal_pos ((p.mem_support_iff s).mp hs) (p.apply_ne_top s)).ne'

omit [DecidableEq C] in
private lemma integrated_risk {v : C → ℝ} {t A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hN : 0 < Fintype.card U) (p : PMF (U → C)) (hp : Score p v t A b)
    (hi : Invariant p) (D : SamplingDesign U)
    (T : (U → ℝ) → Finset U → ℝ) (ht : UsesSampleResponses D T) :
    pmfExpect p (fun x => surveyMeanRisk D T (value v x)) =
      pmfExpect D (fun s =>
        price A b (measureMoment p v t) (Fintype.card U) s.card) +
      pmfExpect D (fun s => pmfExpect p (fun x =>
        (T (value v x) s - forecast t A b (value v x) s) ^ 2)) := by
  let g := fun x s => (T (value v x) s - populationMean (value v x)) ^ 2
  have swap : pmfExpect p (fun x => pmfExpect D (g x)) =
      pmfExpect D (fun s => pmfExpect p (fun x => g x s)) := by
    simp only [pmfExpect, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [show pmfExpect p (fun x => surveyMeanRisk D T (value v x)) = _
      from swap, ← pmfExpect_add]
  exact expect_support D fun s hs =>
    integrated_loss hA hb hN p hp hi s (fun y => T y s) (ht s hs)

private def slope (A b r : ℝ) (N n : ℕ) : ℝ :=
  r * A * (A + b * N) / (N * (A + b * n) ^ 2)

private lemma tangent {A b : ℝ} (r : ℝ) {N : ℕ} (hN : 0 < N)
    (hA : 0 < A) (hb : 0 ≤ b) (n k : ℕ) :
    price A b r N k = price A b r N n + slope A b r N n * (n - k : ℝ) +
      slope A b r N n * b * (k - n : ℝ) ^ 2 / (A + b * k) := by
  have hn : 0 < A + b * n := by positivity
  have hk : 0 < A + b * k := by positivity
  unfold price slope
  field_simp
  ring

omit [DecidableEq U] in
private lemma expected_price {A b r : ℝ} {n : ℕ} (hN : 0 < Fintype.card U)
    (hA : 0 < A) (hb : 0 ≤ b) (hr : 0 ≤ r) (F : SamplingDesign U)
    (hk : pmfExpect F (fun s => (s.card : ℝ)) ≤ n) :
    price A b r (Fintype.card U) n ≤
      pmfExpect F (fun s => price A b r (Fintype.card U) s.card) := by
  let c := slope A b r (Fintype.card U) n
  have hc : 0 ≤ c := by dsimp only [c, slope]; positivity
  let f := fun s : Finset U => price A b r (Fintype.card U) n + c * (n - s.card : ℝ)
  have hf (s : Finset U) : f s ≤ price A b r (Fintype.card U) s.card := by
    rw [tangent r hN hA hb n s.card]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg hc hb)
      (sq_nonneg _)) (by positivity))
  refine le_trans ?_ (pmfExpect_mono F hf)
  simp only [f, pmfExpect_add, pmfExpect_smul, pmfExpect_sub, pmfExpect_const]
  exact le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hk))

omit [DecidableEq U] in
private lemma colors {t A : ℝ} (hA : 0 < A) (ht : 0 < t) (ht' : t < 1)
    (hN : 0 < Fintype.card U) (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w v : U × Fin 3 → ℝ, (∀ a, 0 < w a) ∧ (∑ a, w a = A) ∧
      (∑ a, w a * (v a - t) = 0) ∧ (∀ a, v a ∈ Set.Icc (0 : ℝ) 1) ∧
      value v (fun i => (i, 0)) = y := by
  let d := A / Fintype.card U
  let u := d * min t (1 - t) / 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hu : 0 < u := half_pos (mul_pos hd (lt_min ht (sub_pos.mpr ht')))
  have h₀ : u < d * (1 - t) := by
    have e := mul_le_mul_of_nonneg_left (min_le_right t (1 - t)) hd.le
    dsimp only [u] at *
    linarith only [e, hu]
  have h₁ : u < d * t := by
    have e := mul_le_mul_of_nonneg_left (min_le_left t (1 - t)) hd.le
    dsimp only [u] at *
    linarith only [e, hu]
  let w := fun a : U × Fin 3 => if a.2 = 0 then u else if a.2 = 1 then
    d * (1-t) - u * (1 - y a.1) else d * t - u * y a.1
  let v := fun a : U × Fin 3 => if a.2 = 0 then y a.1 else if a.2 = 1 then (0 : ℝ) else 1
  refine ⟨w, v, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    dsimp only [w]
    split
    · exact hu
    split
    · exact sub_pos.mpr (lt_of_le_of_lt
        (mul_le_of_le_one_right hu.le (sub_le_self _ (hy i).1)) h₀)
    · exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hu.le (hy i).2) h₁)
  · have he (i : U) : ∑ j, w (i,j) = d := by
      norm_num [Fin.sum_univ_three, w]
      ring
    rw [Fintype.sum_prod_type]
    simp only [he, sum_const, card_univ, nsmul_eq_mul]
    dsimp only [d]
    field_simp
  · rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ => ?_
    norm_num [Fin.sum_univ_three, w, v]
    ring
  · intro a
    dsimp only [v]
    split
    · exact hy a.1
    split <;> simp
  · funext i
    simp [v, value]

/-- Pointwise domination forces equality, both of the risks and of the
observable reports at the challenging design. No comparison outside the box. -/
def Rigid (D F : SamplingDesign U) (M T : (U → ℝ) → Finset U → ℝ) : Prop :=
  ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
    surveyMeanRisk F T y = surveyMeanRisk D M y ∧
    ∀ s ∈ F.support, T y s = M y s

omit [DecidableEq U] in
private lemma rigid_of_price {t A b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hN : 0 < Fintype.card U) (hA : 0 < A) (hb : 0 ≤ b) (D F : SamplingDesign U)
    (hcost : ∀ r, 0 ≤ r →
      pmfExpect D (fun s => price A b r (Fintype.card U) s.card) ≤
      pmfExpect F (fun s => price A b r (Fintype.card U) s.card))
    (T : (U → ℝ) → Finset U → ℝ) (hts : UsesSampleResponses F T)
    (hle : ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      surveyMeanRisk F T y ≤ surveyMeanRisk D (forecast t A b) y) :
    Rigid D F (forecast t A b) T := by
  classical
  intro y hy
  let : Nonempty U := Fintype.card_pos_iff.mp hN
  obtain ⟨w, v, hw, ha, hv, hvbox, htarget⟩ := colors hA ht ht' hN y hy
  obtain ⟨p, hfull, hp, hperm⟩ := exists_prior (U := U) hw hb ha hv
  let x₀ := fun i : U => (i, (0 : Fin 3))
  let Y := value (U := U) v
  let R := fun x => surveyMeanRisk D (forecast t A b) (Y x)
  let Q := fun x => surveyMeanRisk F T (Y x)
  let r := measureMoment p v t
  let g := fun s x => (T (Y x) s - forecast t A b (Y x) s) ^ 2
  let V := fun s => pmfExpect p (g s)
  let B := fun s : Finset U => price A b r (Fintype.card U) s.card
  have h0 (s) : 0 ≤ V s := pmfExpect_nonneg p fun x => sq_nonneg _
  have hs : UsesSampleResponses D (forecast t A b) :=
    fun s _ _ _ h => forecast_congr s h _ _ _
  have hD : pmfExpect p R = pmfExpect D B := by
    have h := integrated_risk hA hb hN p hp hperm D (forecast t A b) hs
    simpa only [sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, pmfExpect_const, add_zero] using h
  have hF : pmfExpect p Q = pmfExpect F B + pmfExpect F V :=
    integrated_risk hA hb hN p hp hperm F T hts
  have hx (x) : 0 ≤ R x - Q x := sub_nonneg.mpr (hle _ fun i => hvbox _)
  have he : 0 ≤ pmfExpect p (fun x => R x - Q x) := pmfExpect_nonneg p hx
  have hc : pmfExpect D B ≤ pmfExpect F B := hcost r
    (pmfExpect_nonneg p fun x => sq_nonneg _)
  have hV : 0 ≤ pmfExpect F V := pmfExpect_nonneg _ h0
  rw [pmfExpect_sub, hD, hF] at he
  have hz : pmfExpect p (fun x => R x - Q x) = 0 := by
    rw [pmfExpect_sub, hD, hF]
    linarith only [he, hc, hV]
  have hz' : pmfExpect F V = 0 := by linarith only [he, hc, hV]
  have hh : Y x₀ = y := htarget
  rw [← hh]
  refine ⟨(sub_eq_zero.mp (vanish _ hx hz x₀ (hfull x₀))).symm, ?_⟩
  intro s hs'
  have hv0 : V s = 0 := vanish F h0 hz' s hs'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (vanish p (f := g s) (fun x => sq_nonneg _) hv0 x₀ (hfull x₀)))

omit [DecidableEq U] in
/-- A fixed-size design cannot be strictly improved by changing the design
and decision rule under a bound on the average size. This concerns the
forecast at the realized size, including size zero. -/
theorem rigid_forecast {t A b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hN : 0 < Fintype.card U) (hA : 0 < A) (hb : 0 ≤ b)
    (D F : SamplingDesign U) (n : ℕ) (hD : ∀ s ∈ D.support, s.card = n)
    (hF : pmfExpect F (fun s => (s.card : ℝ)) ≤ n)
    (T : (U → ℝ) → Finset U → ℝ) (hts : UsesSampleResponses F T)
    (hle : ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      surveyMeanRisk F T y ≤ surveyMeanRisk D (forecast t A b) y) :
    Rigid D F (forecast t A b) T := by
  refine rigid_of_price ht ht' hN hA hb D F ?_ T hts hle
  intro r hr
  refine le_trans (le_of_eq ?_) (expected_price hN hA hb hr F hF)
  rw [← pmfExpect_const D (price A b r (Fintype.card U) n)]
  exact expect_support D fun s hs => by rw [hD s hs]

omit [DecidableEq U] in
private lemma independent_price (D : SamplingDesign U) (r : ℝ)
    (hN : 0 < Fintype.card U) :
    pmfExpect D (fun s => price 1 0 r (Fintype.card U) s.card) =
      r * (1 - (Fintype.card U : ℝ)⁻¹ * pmfExpect D (fun s => (s.card : ℝ))) := by
  have he (s : Finset U) : price 1 0 r (Fintype.card U) s.card =
      r * (1 - (Fintype.card U : ℝ)⁻¹ * s.card) := by
    simp only [price, mul_one, zero_mul, add_zero]
    field_simp
  simp only [he, pmfExpect_smul, pmfExpect_sub, pmfExpect_const]

omit [DecidableEq U] in
/-- At zero reinforcement any design, even one mixing empty sets and censuses,
is admissible at its own expected cost with centered imputation. -/
theorem rigid_imputation {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hN : 0 < Fintype.card U) (D F : SamplingDesign U)
    (hF : pmfExpect F (fun s => (s.card : ℝ)) ≤ pmfExpect D (fun s => (s.card : ℝ)))
    (T : (U → ℝ) → Finset U → ℝ) (hts : UsesSampleResponses F T)
    (hle : ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      surveyMeanRisk F T y ≤ surveyMeanRisk D (forecast t 1 0) y) :
    Rigid D F (forecast t 1 0) T := by
  refine rigid_of_price ht ht' hN one_pos le_rfl D F ?_ T hts hle
  intro r hr
  rw [independent_price D r hN, independent_price F r hN]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hF (by positivity)) _) hr

open MeasureTheory
open scoped ENNReal

/-- Random reports are laws selected separately for each observation.
The extended integral does not presuppose finite moments. -/
def randomizedRisk (D : SamplingDesign U) (L : (U → ℝ) → Finset U → Measure ℝ)
    (y : U → ℝ) : ℝ≥0∞ :=
  ∑ s, D s * ∫⁻ x, ENNReal.ofReal ((x - populationMean y) ^ 2) ∂(L y s)

omit [DecidableEq U] in
private lemma population_box (hN : 0 < Fintype.card U) (y : U → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    populationMean y ∈ Set.Icc (0 : ℝ) 1 := by
  have hs : ∑ i, y i ≤ (Fintype.card U : ℝ) := by
    simpa using (sum_le_sum (s := univ) fun i _ => (hy i).2)
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  exact ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => (hy i).1),
    (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')⟩

omit [DecidableEq U] in
private lemma randomized_lower (hN : 0 < Fintype.card U)
    (F : SamplingDesign U) (L : (U → ℝ) → Finset U → Measure ℝ)
    (hp : ∀ y s, IsProbabilityMeasure (L y s))
    (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (surveyMeanRisk F (fun z s => ClippedSquare.center (L z s) id) y +
      pmfExpect F (fun s => ClippedSquare.gap (L y s) id)) ≤ randomizedRisk F L y := by
  have hm := population_box hN y hy
  unfold surveyMeanRisk randomizedRisk
  rw [← pmfExpect_add, pmfExpect, ENNReal.ofReal_sum_of_nonneg (fun s _ =>
    mul_nonneg ENNReal.toReal_nonneg (add_nonneg (sq_nonneg _)
      (ClippedSquare.gap_nonneg _ _)))]
  refine sum_le_sum fun s _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (F.apply_ne_top _)]
  have := hp y s
  exact mul_le_mul_of_nonneg_left (ClippedSquare.le_loss (L y s) measurable_id hm.1 hm.2)
    zero_le

omit [DecidableEq U] in
/-- Transfer a pointwise admissibility certificate to arbitrary output laws.
The probability-one assertion is separate for each attainable input. -/
theorem rigid_randomized (hN : 0 < Fintype.card U)
    (D F : SamplingDesign U) (M : (U → ℝ) → Finset U → ℝ)
    (hrigid : ∀ T, UsesSampleResponses F T →
      (∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
        surveyMeanRisk F T y ≤ surveyMeanRisk D M y) → Rigid D F M T)
    (L : (U → ℝ) → Finset U → Measure ℝ) (hp : ∀ y s, IsProbabilityMeasure (L y s))
    (hobs : ∀ s ∈ F.support, ∀ y z, (∀ i ∈ s, y i = z i) → L y s = L z s)
    (hle : ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      randomizedRisk F L y ≤ ENNReal.ofReal (surveyMeanRisk D M y)) :
    ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      randomizedRisk F L y = ENNReal.ofReal (surveyMeanRisk D M y) ∧
      ∀ s ∈ F.support, ∀ᵐ x ∂(L y s), x = M y s := by
  let T := fun z s => ClippedSquare.center (L z s) id
  let G := fun z s => ClippedSquare.gap (L z s) id
  have hT : UsesSampleResponses F T :=
    fun s hs y z hyz => by dsimp only [T]; rw [hobs s hs y z hyz]
  have hn (y s) : 0 ≤ G y s := ClippedSquare.gap_nonneg _ _
  have hsum (y) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
      surveyMeanRisk F T y + pmfExpect F (G y) ≤ surveyMeanRisk D M y := by
    have h0 : 0 ≤ surveyMeanRisk D M y := pmfExpect_nonneg D fun s => sq_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff h0).mp
      ((randomized_lower hN F L hp y hy).trans (hle y hy))
  have hT' := hrigid T hT fun y hy =>
    (le_add_of_nonneg_right (pmfExpect_nonneg F (hn y))).trans (hsum y hy)
  intro y hy
  obtain ⟨he, het⟩ := hT' y hy
  have hz : pmfExpect F (G y) = 0 := by
    linarith only [he, hsum y hy, pmfExpect_nonneg F (hn y)]
  refine ⟨le_antisymm (hle y hy) ?_, ?_⟩
  · have h : ENNReal.ofReal (surveyMeanRisk F T y + pmfExpect F (G y)) ≤
        randomizedRisk F L y := randomized_lower hN F L hp y hy
    rwa [he, hz, add_zero] at h
  · intro s hs
    have h0 : G y s = 0 := vanish F (hn y) hz s hs
    have := hp y s
    rw [← het s hs]
    exact ClippedSquare.ae_center (L y s) measurable_id h0

omit [DecidableEq U] in
private lemma constant_risk {A b t : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hN : 0 < Fintype.card U) (D : SamplingDesign U) :
    surveyMeanRisk D (forecast t A b) (fun _ => 1) =
      (1 - t) ^ 2 * pmfExpect D
        (fun s => price A b 1 (Fintype.card U) s.card ^ 2) := by
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  rw [surveyMeanRisk, ← pmfExpect_smul]
  congr 1
  funext s
  have hk : 0 < A + b * s.card := by positivity
  have he : forecast t A b (fun _ : U => 1) s -
      populationMean (fun _ : U => 1) =
      -(1 - t) * price A b 1 (Fintype.card U) s.card := by
    simp only [forecast, populationMean, price, sum_const, nsmul_eq_mul, card_univ]
    field_simp
    ring
  rw [he, mul_pow, neg_sq]

private lemma price_injective {N n k : ℕ} {A b : ℝ} (hN : 0 < N)
    (hA : 0 < A) (hb : 0 ≤ b) (he : price A b 1 N k = price A b 1 N n) :
    k = n := by
  have hk : 0 < A + b * k := by positivity
  have hn : 0 < A + b * n := by positivity
  have ha : 0 < A + b * N := by positivity
  unfold price at he
  field_simp at he
  have h : (k : ℝ) = n := by
    apply mul_left_cancel₀ ha.ne'
    linarith only [he]
  exact_mod_cast h

omit [DecidableEq U] in
private lemma forecast_equal {M T : (U → ℝ) → Finset U → ℝ} {D F : SamplingDesign U}
    (hr : Rigid D F M T) (y : U → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    surveyMeanRisk F M y = surveyMeanRisk D M y := by
  rw [← (hr y hy).1]
  exact expect_support F fun s hs => by rw [(hr y hy).2 s hs]

omit [DecidableEq U] in
/-- Constant populations also enforce a fixed size when the integrated cost
is affine. The squared residual uses the same price function as the budget. -/
lemma size_of_rigid {t A b : ℝ} (ht : t < 1) (hA : 0 < A) (hb : 0 ≤ b)
    (D F : SamplingDesign U) (n : ℕ) (hn : n < Fintype.card U)
    (hD : ∀ s ∈ D.support, s.card = n)
    (hF : pmfExpect F (fun s => (s.card : ℝ)) ≤ n)
    {T : (U → ℝ) → Finset U → ℝ} (hr : Rigid D F (forecast t A b) T) :
    ∀ s ∈ F.support, s.card = n := by
  have hN : 0 < Fintype.card U := lt_of_le_of_lt (Nat.zero_le _) hn
  let c := price A b 1 (Fintype.card U) n
  let p := fun s : Finset U => price A b 1 (Fintype.card U) s.card
  have hc : 0 ≤ c := by
    have h : (n : ℝ) < Fintype.card U := by exact_mod_cast hn
    dsimp only [c, price]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h.le)) (by positivity)
  have hp : c ≤ pmfExpect F p := expected_price hN hA hb zero_le_one F hF
  have h := forecast_equal hr (fun _ => 1) (fun i => ⟨zero_le_one, le_rfl⟩)
  rw [constant_risk hA hb hN, constant_risk hA hb hN] at h
  have hs : pmfExpect F (fun s => p s ^ 2) = c ^ 2 := by
    refine Eq.trans (mul_left_cancel₀ (sq_pos_of_pos (sub_pos.mpr ht)).ne' h) ?_
    rw [← pmfExpect_const D (c ^ 2)]
    exact expect_support D fun s hs => by rw [hD s hs]
  have hz : pmfExpect F (fun s => (p s - c) ^ 2) = 0 := by
    refine le_antisymm ?_ (pmfExpect_nonneg _ fun _ => sq_nonneg _)
    have he (s) : (p s - c) ^ 2 = p s ^ 2 - (2*c) * p s + c ^ 2 := by ring
    simp only [he, pmfExpect_add, pmfExpect_sub, pmfExpect_smul, hs, pmfExpect_const]
    linarith only [mul_le_mul_of_nonneg_left hp hc]
  exact fun s hs => price_injective hN hA hb (sub_eq_zero.mp
    (sq_eq_zero_iff.mp (vanish F (f := fun s => (p s - c) ^ 2)
      (fun _ => sq_nonneg _) hz s hs)))

private def coef (l : ℝ) (i : U) (s : Finset U) : ℝ :=
  l * inclusionIndicator i s - (Fintype.card U : ℝ)⁻¹

private def matrix (D : SamplingDesign U) (l : ℝ) (i j : U) : ℝ :=
  pmfExpect D fun s => coef l i s * coef l j s

private def probe (t a b : ℝ) (i j k : U) : ℝ :=
  t + (if k = i then a else 0) + (if k = j then b else 0)

omit [Fintype U] in
private lemma probe_box {t a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ t)
    (hu : t + a + a ≤ 1) (hb : b = a ∨ b = -a) (i j k : U) :
    probe t a b i j k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold probe
  rcases hb with rfl | rfl <;> split_ifs <;> constructor <;> linarith

private lemma probe_error {t A b l : ℝ} (hN : 0 < Fintype.card U)
    (n : ℕ) (hl : (A + b * Fintype.card U) /
        ((Fintype.card U : ℝ) * (A + b * n)) = l)
    (a c : ℝ) (i j : U) (s : Finset U) (hs : s.card = n) :
    forecast t A b (probe t a c i j) s - populationMean (probe t a c i j) =
      a * coef l i s + c * coef l j s := by
  have hr (k : U) (v : ℝ) :
      ∑ u ∈ s, (if u = k then v else 0) = inclusionIndicator k s * v := by
    simp [inclusionIndicator, ite_mul]
  have e (u : U) : probe t a c i j u - t =
      (if u = i then a else 0) + (if u = j then c else 0) := by unfold probe; ring
  have hμ : populationMean (probe t a c i j) = t + (Fintype.card U : ℝ)⁻¹ * (a+c) := by
    simp [populationMean, probe, sum_add_distrib]
    field_simp
    ring
  rw [forecast, hs, hl, hμ]
  simp only [e, sum_add_distrib, hr, coef]
  ring

private lemma probe_risk (D : SamplingDesign U) {t A b l : ℝ} (hN : 0 < Fintype.card U)
    (n : ℕ) (hD : ∀ s ∈ D.support, s.card = n)
    (hl : (A + b * Fintype.card U) / ((Fintype.card U : ℝ) * (A + b * n)) = l)
    (a : ℝ) (i j : U) :
    surveyMeanRisk D (forecast t A b) (probe t a a i j) -
      surveyMeanRisk D (forecast t A b) (probe t a (-a) i j) =
      4 * a ^ 2 * matrix D l i j := by
  rw [surveyMeanRisk, surveyMeanRisk, matrix, ← pmfExpect_sub, ← pmfExpect_smul]
  refine expect_support D fun s hs => ?_
  rw [probe_error hN n hl _ _ i j s (hD s hs), probe_error hN n hl _ _ i j s (hD s hs)]
  ring

private lemma row (D : SamplingDesign U) (n : ℕ) (hN : 0 < Fintype.card U)
    (hD : ∀ s ∈ D.support, s.card = n) (l : ℝ) (i : U) :
    ∑ j, matrix D l i j =
      (l * n - 1) * (l * inclusionProb D i - (Fintype.card U : ℝ)⁻¹) := by
  have he (s : Finset U) (hs : s ∈ D.support) : ∑ j, coef l j s = l * n - 1 := by
    have hn : (Fintype.card U : ℝ) ≠ 0 := by positivity
    simp only [coef, sum_sub_distrib, ← mul_sum, ← card_sample_eq_sum_indicator,
      hD s hs, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  let f := fun j s => coef l i s * coef l j s
  change ∑ j, pmfExpect D (f j) = _
  rw [← pmfExpect_sum D univ f]
  have h1 : pmfExpect D (coef l i) = l * inclusionProb D i - (Fintype.card U : ℝ)⁻¹ := by
    unfold coef inclusionProb
    rw [pmfExpect_sub, pmfExpect_smul, pmfExpect_const]
  rw [← h1, ← pmfExpect_smul]
  refine expect_support D fun s hs => ?_
  dsimp only [f]
  rw [← mul_sum, he s hs, mul_comm]

private lemma entry (D : SamplingDesign U) (l : ℝ) (i j : U) :
    matrix D l i j = l ^ 2 * pairInclusionProb D i j -
      l * (Fintype.card U : ℝ)⁻¹ * (inclusionProb D i + inclusionProb D j) +
      ((Fintype.card U : ℝ)⁻¹) ^ 2 := by
  let m := (Fintype.card U : ℝ)⁻¹
  have he (s : Finset U) : coef l i s * coef l j s =
      l ^ 2 * (inclusionIndicator i s * inclusionIndicator j s) -
        l * m * (inclusionIndicator i s + inclusionIndicator j s) + m ^ 2 := by
    dsimp only [coef, m]
    ring
  simp only [matrix, he, pmfExpect_add, pmfExpect_sub, pmfExpect_smul, pmfExpect_const,
    pairInclusionProb, inclusionProb, m]

/-- Recovery of inclusion probabilities using polarization inside the response
box. The row sums work even when the diagonal alone is uninformative. -/
lemma inclusions_of_rigid {t A b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hA : 0 < A) (hb : 0 ≤ b) (D F : SamplingDesign U) (n : ℕ)
    (hn : n < Fintype.card U) (hD : ∀ s ∈ D.support, s.card = n)
    (hF : pmfExpect F (fun s => (s.card : ℝ)) ≤ n)
    {T : (U → ℝ) → Finset U → ℝ} (hr : Rigid D F (forecast t A b) T) :
    (∀ i, inclusionProb F i = inclusionProb D i) ∧
      ∀ i j, pairInclusionProb F i j = pairInclusionProb D i j := by
  have hN : 0 < Fintype.card U := lt_of_le_of_lt (Nat.zero_le _) hn
  have hf := size_of_rigid ht' hA hb D F n hn hD hF hr
  let a := min t (1-t) / 2
  have ha : 0 < a := half_pos (lt_min ht (sub_pos.mpr ht'))
  have hlo : a ≤ t := (half_lt_self (lt_min ht (sub_pos.mpr ht'))).le.trans (min_le_left _ _)
  have hhi : t + a + a ≤ 1 := by
    dsimp only [a]
    linarith only [min_le_right t (1 - t)]
  let l := (A + b * Fintype.card U) / ((Fintype.card U : ℝ) * (A + b * n))
  have hl : 0 < l := by dsimp only [l]; positivity
  have hlt : l * n < 1 := by
    dsimp only [l]
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    have h : (n : ℝ) < Fintype.card U := by exact_mod_cast hn
    linarith only [mul_lt_mul_of_pos_left h hA]
  have hm (i j : U) : matrix F l i j = matrix D l i j := by
    apply mul_left_cancel₀ (show 4 * a ^ 2 ≠ 0 by positivity)
    rw [← probe_risk (t := t) (A := A) (b := b) F hN n hf rfl,
        ← probe_risk (t := t) (A := A) (b := b) D hN n hD rfl]
    rw [forecast_equal hr _ (probe_box ha.le hlo hhi (Or.inl rfl) i j),
      forecast_equal hr _ (probe_box ha.le hlo hhi (Or.inr rfl) i j)]
  have hπ (i : U) : inclusionProb F i = inclusionProb D i := by
    have he : ∑ j, matrix F l i j = ∑ j, matrix D l i j :=
      sum_congr rfl fun j _ => hm i j
    rw [row F n hN hf, row D n hN hD] at he
    exact mul_left_cancel₀ hl.ne' (sub_left_inj.mp
      (mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne) he))
  refine ⟨hπ, fun i j => ?_⟩
  have he := hm i j
  rw [entry, entry, hπ, hπ] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hl.ne') (sub_left_inj.mp (add_right_cancel he))

private lemma risk_matrix (D : SamplingDesign U) {t A b : ℝ} (n : ℕ)
    (hN : 0 < Fintype.card U) (hD : ∀ s ∈ D.support, s.card = n)
    (y : U → ℝ) :
    let l := (A + b * Fintype.card U) / ((Fintype.card U : ℝ) * (A + b * n))
    surveyMeanRisk D (forecast t A b) y =
      ∑ i, ∑ j, ((y i - t) * (y j - t)) * matrix D l i j := by
  let l := (A + b * Fintype.card U) / ((Fintype.card U : ℝ) * (A + b * n))
  let X := fun i (s : Finset U) => (y i - t) * coef l i s
  have he (s : Finset U) (hs : s ∈ D.support) :
      forecast t A b y s - populationMean y = ∑ i, X i s := by
    have hn : (Fintype.card U : ℝ) ≠ 0 := by positivity
    have hsum : ∑ i, (y i - t) = (∑ i, y i) - (Fintype.card U : ℝ) * t := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hX : ∑ i, X i s = l * (∑ i ∈ s, (y i - t)) -
        (Fintype.card U : ℝ)⁻¹ * ∑ i, (y i - t) := by
      rw [sum_sample_eq_sum_indicator (fun i => y i - t) s, mul_sum, mul_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [X, coef]
      ring
    rw [hX, forecast, hD s hs, hsum, populationMean]
    dsimp only [l]
    rw [mul_sub, ← mul_assoc (Fintype.card U : ℝ)⁻¹ _ t, inv_mul_cancel₀ hn]
    ring
  let g := fun i j s => ((y i - t) * (y j - t)) * (coef l i s * coef l j s)
  have hsq (s : Finset U) (hs : s ∈ D.support) :
      (forecast t A b y s - populationMean y) ^ 2 = ∑ i, ∑ j, g i j s := by
    rw [he s hs, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [X, g]
    ring
  refine (expect_support D hsq).trans ?_
  rw [pmfExpect_sum D univ (fun i s => ∑ j, g i j s)]
  refine sum_congr rfl fun i _ => ?_
  rw [pmfExpect_sum D univ (g i)]
  refine sum_congr rfl fun j _ => ?_
  exact pmfExpect_smul _ _ _

/-- Full characterization of weak domination by a deterministic rule.
This also characterizes equal risk, since the implication to the right
forces equality on the entire box. -/
theorem risk_le_iff {t A b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hA : 0 < A) (hb : 0 ≤ b) (D F : SamplingDesign U) (n : ℕ)
    (hn : n < Fintype.card U) (hD : ∀ s ∈ D.support, s.card = n)
    (hF : pmfExpect F (fun s => (s.card : ℝ)) ≤ n)
    (T : (U → ℝ) → Finset U → ℝ) (hT : UsesSampleResponses F T) :
    (∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      surveyMeanRisk F T y ≤ surveyMeanRisk D (forecast t A b) y) ↔
    (∀ s ∈ F.support, s.card = n) ∧
    (∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ s ∈ F.support, T y s = forecast t A b y s) ∧
    (∀ i, inclusionProb F i = inclusionProb D i) ∧
      ∀ i j, pairInclusionProb F i j = pairInclusionProb D i j := by
  have hN : 0 < Fintype.card U := lt_of_le_of_lt (Nat.zero_le _) hn
  constructor
  · intro hle
    have hr := rigid_forecast ht ht' hN hA hb D F n hD hF T hT hle
    exact ⟨size_of_rigid ht' hA hb D F n hn hD hF hr, fun y hy => (hr y hy).2,
      inclusions_of_rigid ht ht' hA hb D F n hn hD hF hr⟩
  · rintro ⟨hf, he, hπ, hp⟩ y hy
    have hm (l : ℝ) (i j : U) : matrix F l i j = matrix D l i j := by
      rw [entry, entry, hp, hπ, hπ]
    have hh : surveyMeanRisk F T y = surveyMeanRisk F (forecast t A b) y :=
      expect_support F fun s hs => by rw [he y hy s hs]
    rw [hh, risk_matrix F n hN hf y, risk_matrix D n hN hD y]
    simp only [hm, le_refl]

omit [DecidableEq U] in
/-- Relation with the usual pseudo-count formulation at the planned size.
In particular this permits the finite-population minimax shrinkage parameter. -/
lemma forecast_at_budget (n : ℕ) (d t : ℝ) (hd : 0 < d)
    (hn : n < Fintype.card U) (y : U → ℝ) (s : Finset U) (hs : s.card = n) :
    forecast t (Fintype.card U * d) (Fintype.card U - n - d) y s =
      ((∑ i ∈ s, y i) + t * d) / (n + d) := by
  have hN : (n : ℝ) < Fintype.card U := by exact_mod_cast hn
  have hn' : (0 : ℝ) < Fintype.card U := lt_of_le_of_lt (Nat.cast_nonneg _) hN
  have hk : (Fintype.card U : ℝ) * d + (Fintype.card U - n - d) * n =
      (Fintype.card U - n : ℝ) * (n + d) := by ring
  have hp := sub_pos.mpr hN
  rw [forecast, sum_sub_distrib, sum_const, nsmul_eq_mul, hs, hk]
  field_simp
  ring

end StatLean.ExperimentalDesign.MeanComparison

end
