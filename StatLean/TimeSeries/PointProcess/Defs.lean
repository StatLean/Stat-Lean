import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import StatLean.TimeSeries.PointProcess.ForMathlib.ExtendedPoisson

/-!
# Point processes and Poisson processes: definitions

A point process is a random counting measure. Following Last–Penrose, the state space `X` is an
arbitrary measurable space, a *counting measure* is a countable sum of `ℕ`-valued measures, and
a *point process* on `X` is a measurable map `η` from a probability space `Ω` into the space of
counting measures; the number of points of `η` in a measurable set `B` is the `[0, ∞]`-valued
random variable `ω ↦ η ω B`. This file contains the definitions shared by the whole
development:

* `IsFiniteCountingMeasure μ`, `IsCountingMeasure μ` — the classes `N_{<∞}(X)` and `N(X)`;
* `IsPointProcess η` — Definition 2.1;
* `intensity η P` — the intensity measure `B ↦ E[η(B)]`, Definition 2.5;
* `laplaceFunctional η P u` — the Laplace functional `E[exp(-∫ u dη)]`, Definition 2.8;
* `sumDirac k x` — the counting measure `∑_{n < k} δ_{x n}` of equation (2.1), and
  `IsProper η P` — the proper point processes of equation (2.4);
* `IsCompletelyIndependent η P` — independence of the counts of pairwise disjoint sets;
* `IsPoissonProcess η Λ P` — Definition 3.1.

**Reference.** G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7,
Cambridge University Press, 2018 (ISBN 978-1-107-08801-6): §2.1 (Definition 2.1 and equations
(2.1), (2.4)), §2.2 (Definition 2.5), §2.3 (Definition 2.8) and §3.1 (Definition 3.1 and, in the
paragraph after it, complete independence).
(`LP §2.1 Def 2.1, (2.1), (2.4); §2.2 Def 2.5; §2.3 Def 2.8; §3.1 Def 3.1`.)

**Proof formalization notes.**
* The space of measures on `X` carries Mathlib's Giry σ-algebra
  (`MeasureTheory.Measure.instMeasurableSpace`), the smallest one making `μ ↦ μ B` measurable
  for every measurable `B`. The book's σ-field `𝒩(X)` on `N(X)` is its trace, so a map
  `η : Ω → Measure X` with counting-measure values is a point process in the book's sense
  exactly when it is measurable for the Giry σ-algebra. Working in the ambient type
  `Measure X` rather than in a subtype keeps sums, restrictions and images of point processes
  free of coercions.
* The intensity measure is `P.bind η`, the Giry-monad bind, so Campbell's formula is
  `MeasureTheory.Measure.lintegral_bind`.
* The intensity measure of a Poisson process is called `Λ` (`λ` is a Lean keyword). The book
  assumes `λ` s-finite in Definition 3.1; the predicate `IsPoissonProcess` does not, because
  s-finiteness is only needed for the existence theorem and for results that use it.
* Counts take values in `[0, ∞]` (`ℝ≥0∞`), where the Poisson law with parameter in `[0, ∞]`
  is `ProbabilityTheory.ePoissonMeasure`.

**Bibliographic comments.** Last–Penrose, Appendix C, notes to Chapters 2 and 3: the first
systematic treatment of point processes on a general measurable phase space was given by
Wiener and Wintner, and the modern approach via random counting measures was first used by
Moyal. Wiener gave the first rigorous definition of a spatial Poisson process, and Wiener and
Wintner introduced the Poisson process on a general phase space under the name "completely
independent discrete chaos".
-/

open MeasureTheory ProbabilityTheory ENNReal

open scoped ENNReal NNReal

namespace StatLean.TimeSeries.PointProcess

variable {Ω X : Type*} {mX : MeasurableSpace X}

/-! ### Counting measures -/

/-- A measure `μ` on `X` is a **finite counting measure**, `μ ∈ N_{<∞}(X)` in Last–Penrose
§2.1, if `μ B` is a (finite) natural number for every measurable set `B`. -/
def IsFiniteCountingMeasure (μ : Measure X) : Prop :=
  ∀ B : Set X, MeasurableSet B → ∃ n : ℕ, μ B = n

/-- A measure `μ` on `X` is a **counting measure**, `μ ∈ N(X)` in Last–Penrose §2.1, if it is
a countable sum of finite counting measures. Such a measure may take the value `∞` on small
sets and need not be σ-finite; it is always s-finite. -/
def IsCountingMeasure (μ : Measure X) : Prop :=
  ∃ ν : ℕ → Measure X, (∀ n, IsFiniteCountingMeasure (ν n)) ∧ μ = Measure.sum ν

/-! ### Point processes -/

/-- **Point process** (Last–Penrose Definition 2.1): a random element `η` of the space `N(X)`
of counting measures, i.e. a map `η : Ω → Measure X` that is measurable for the Giry σ-algebra
and takes counting measures as values. Equivalently (`isPointProcess_iff`), every count
`ω ↦ η ω B`, `B` measurable, is a random variable. The underlying probability measure is not
part of the definition. -/
structure IsPointProcess [MeasurableSpace Ω] (η : Ω → Measure X) : Prop where
  /-- Constitutive (LP §2.1, Def 2.1): `η` is a measurable map into `(N(X), 𝒩(X))`; for the
  Giry σ-algebra this says that `ω ↦ η ω B` is measurable for every measurable `B`. -/
  measurable : Measurable η
  /-- Constitutive (LP §2.1, Def 2.1): every realisation `η ω` lies in `N(X)`. -/
  isCountingMeasure : ∀ ω, IsCountingMeasure (η ω)

variable {mΩ : MeasurableSpace Ω}

/-- The **intensity measure** `B ↦ E[η(B)]` of a random measure `η` (Last–Penrose
Definition 2.5). It is the Giry-monad bind `P.bind η`, so `intensity η P B = ∫⁻ ω, η ω B ∂P`
for measurable `B` when `η` is (almost everywhere) measurable; for an `η` that is not almost
everywhere measurable the value is meaningless (the junk value of `Measure.map`). -/
noncomputable def intensity (η : Ω → Measure X) (P : Measure Ω) : Measure X :=
  P.bind η

/-- The **Laplace functional** `L_η(u) = E[exp(-∫ u dη)]` of a random measure `η`
(Last–Penrose Definition 2.8), for a function `u : X → [0, ∞]`, with the convention
`exp(-∞) = 0`. The integrals are lower Lebesgue integrals, so the definition makes sense for
every `u`; it is the book's object when `u` is measurable. -/
noncomputable def laplaceFunctional (η : Ω → Measure X) (P : Measure Ω) (u : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, expNeg (∫⁻ x, u x ∂(η ω)) ∂P

/-! ### Proper point processes -/

/-- The counting measure `∑_{n < k} δ_{x n}` built from a number of points `k ∈ ℕ ∪ {∞}` and a
sequence of points `x 0, x 1, …` (Last–Penrose (2.1)); only the points `x n` with `n < k`
matter. -/
noncomputable def sumDirac [MeasurableSpace X] (k : ℕ∞) (x : ℕ → X) : Measure X :=
  Measure.sum fun n : {n : ℕ // (n : ℕ∞) < k} => Measure.dirac (x n)

/-- A random measure `η` is a **proper point process** (Last–Penrose (2.4)) if there are random
elements `x 0, x 1, …` of `X` and an `ℕ ∪ {∞}`-valued random variable `κ` such that almost
surely `η = ∑_{n < κ} δ_{x n}`. -/
def IsProper (η : Ω → Measure X) (P : Measure Ω) : Prop :=
  ∃ (κ : Ω → ℕ∞) (x : ℕ → Ω → X), Measurable κ ∧ (∀ n, Measurable (x n)) ∧
    ∀ᵐ ω ∂P, η ω = sumDirac (κ ω) (fun n => x n ω)

/-! ### Complete independence and Poisson processes -/

/-- A random measure `η` is **completely independent** (Last–Penrose §3.1, after
Definition 3.1) if the counts `η(B₁), …, η(B_m)` of pairwise disjoint measurable sets are
independent random variables. -/
def IsCompletelyIndependent (η : Ω → Measure X) (P : Measure Ω) : Prop :=
  ∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i ω => η ω (B i)) P

/-- **Poisson process** (Last–Penrose Definition 3.1): a point process `η` on `X` is a Poisson
process with intensity measure `Λ` under `P` if (i) for every measurable `B` the number of
points `η(B)` has the Poisson distribution with parameter `Λ(B) ∈ [0, ∞]`, and (ii) the numbers
of points in pairwise disjoint measurable sets are independent. -/
structure IsPoissonProcess (η : Ω → Measure X) (Λ : Measure X) (P : Measure Ω) : Prop where
  /-- Constitutive (LP §3.1, Def 3.1): a Poisson process is a point process. -/
  isPointProcess : IsPointProcess η
  /-- Constitutive (LP §3.1, Def 3.1(i)): `η(B)` is Poisson with parameter `Λ(B)`; for
  `Λ(B) = ∞` this means `η(B) = ∞` almost surely. -/
  hasLaw_apply : ∀ B : Set X, MeasurableSet B →
    HasLaw (fun ω => η ω B) (ePoissonMeasure (Λ B)) P
  /-- Constitutive (LP §3.1, Def 3.1(ii)): counts of pairwise disjoint sets are independent. -/
  isCompletelyIndependent : IsCompletelyIndependent η P

end StatLean.TimeSeries.PointProcess
