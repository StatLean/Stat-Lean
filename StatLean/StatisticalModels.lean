import StatLean.StatisticalModels.ForMathlib.CovarianceMatrix
import StatLean.StatisticalModels.Model.Defs
import StatLean.StatisticalModels.Model.KernelAgreement
import StatLean.StatisticalModels.Calculus.Defs
import StatLean.StatisticalModels.Calculus.Compose
import StatLean.StatisticalModels.Calculus.Marginal
import StatLean.StatisticalModels.Identifiability.Defs
import StatLean.StatisticalModels.Identifiability.Transfer
import StatLean.StatisticalModels.Constraint.Defs
import StatLean.StatisticalModels.Gaussian.BlockIndex
import StatLean.StatisticalModels.Gaussian.Affine
import StatLean.StatisticalModels.Gaussian.Marginal
import StatLean.StatisticalModels.Gaussian.FinCorridor
import StatLean.StatisticalModels.Gaussian.Conditioning
import StatLean.StatisticalModels.Gaussian.SampleMeanVariance
import StatLean.StatisticalModels.Survival.Defs
import StatLean.StatisticalModels.Survival.Survival
import StatLean.StatisticalModels.Survival.CumulativeHazard
import StatLean.StatisticalModels.Survival.Censoring
import StatLean.StatisticalModels.Survival.KaplanMeier
import StatLean.StatisticalModels.Survival.HazardBridges
import StatLean.StatisticalModels.Survival.CompetingRisks
import StatLean.StatisticalModels.Survival.Cox.Defs
import StatLean.StatisticalModels.Survival.Cox.Basic
import StatLean.StatisticalModels.Survival.Cox.Identifiability
import StatLean.StatisticalModels.Survival.Cox.PartialLikelihood
import StatLean.StatisticalModels.Coarsening.Defs
import StatLean.StatisticalModels.Coarsening.Basic
import StatLean.StatisticalModels.Coarsening.IPW
import StatLean.StatisticalModels.Coarsening.Attenuation
import StatLean.StatisticalModels.Coarsening.Ignorability
import StatLean.StatisticalModels.Coarsening.CARBridge
import StatLean.StatisticalModels.MixedEffects.Defs
import StatLean.StatisticalModels.MixedEffects.Marginal
import StatLean.StatisticalModels.MixedEffects.BLUP
import StatLean.StatisticalModels.MixedEffects.Henderson
import StatLean.StatisticalModels.Longitudinal.Defs
import StatLean.StatisticalModels.Longitudinal.GEE
import StatLean.StatisticalModels.Longitudinal.Sandwich
import StatLean.StatisticalModels.Longitudinal.Godambe
import StatLean.StatisticalModels.Adapters.ParametricFamily
import StatLean.StatisticalModels.Adapters.Bayes
import StatLean.StatisticalModels.Adapters.DecisionRisk
import StatLean.StatisticalModels.Adapters.Sufficiency
import StatLean.StatisticalModels.Examples.BernoulliIID
import StatLean.StatisticalModels.Examples.LocationCensoring
import StatLean.StatisticalModels.FactorModels.Defs
import StatLean.StatisticalModels.FactorModels.Bridge
import StatLean.StatisticalModels.FactorModels.Moments
import StatLean.StatisticalModels.FactorModels.Communality
import StatLean.StatisticalModels.FactorModels.Gaussian
import StatLean.StatisticalModels.FactorModels.Rotation
import StatLean.StatisticalModels.FactorModels.Identifiability
import StatLean.StatisticalModels.FactorModels.FactorScores
import StatLean.StatisticalModels.FactorModels.Likelihood
import StatLean.StatisticalModels.FactorModels.LocalIndep
import StatLean.StatisticalModels.GraphicalModels.Core.CondIndep
import StatLean.StatisticalModels.GraphicalModels.Core.Coordinates
import StatLean.StatisticalModels.GraphicalModels.Core.Semigraphoid
import StatLean.StatisticalModels.GraphicalModels.Core.Separation
import StatLean.StatisticalModels.GraphicalModels.Undirected.Markov
import StatLean.StatisticalModels.GraphicalModels.Discrete.CondIndep
import StatLean.StatisticalModels.GraphicalModels.Discrete.Factorization
import StatLean.StatisticalModels.GraphicalModels.Gaussian.Precision
import StatLean.StatisticalModels.GraphicalModels.Gaussian.PartialCorrelation
import StatLean.StatisticalModels.GraphicalModels.Gaussian.Regression
import StatLean.StatisticalModels.GraphicalModels.Gaussian.Model
import StatLean.StatisticalModels.GraphicalModels.Examples.Chain
import StatLean.StatisticalModels.GraphicalModels.Directed.DAG
import StatLean.StatisticalModels.GraphicalModels.Directed.Moralization
import StatLean.StatisticalModels.GraphicalModels.Directed.Factorization
import StatLean.StatisticalModels.GraphicalModels.Directed.Markov
import StatLean.StatisticalModels.GraphicalModels.Directed.DSeparation

/-!
# StatisticalModels — area umbrella

Statistical models built compositionally: a model calculus with identifiability, survival and
event-history models (censoring, Kaplan–Meier, the Cox model), Gaussian conditioning, linear mixed
effects and BLUP, longitudinal data and generalized estimating equations, missing data and
coarsening with inverse-probability weighting, factor models, and graphical models with
d-separation.

**References.** S. L. Lauritzen, *Graphical Models*, Clarendon Press, 1996; D. Bartholomew,
M. Knott and I. Moustaki, *Latent Variable Models and Factor Analysis: A Unified Approach*, 3rd
ed., Wiley, 2011. Further sources are cited in the module docstrings.
-/
