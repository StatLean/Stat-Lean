import StatLean.TimeSeries.ForMathlib.PosSemidefSequence
import StatLean.TimeSeries.ForMathlib.Fourier.FejerKernel
import StatLean.TimeSeries.ForMathlib.Fourier.MeasureFourierCoeff
import StatLean.TimeSeries.ForMathlib.Fourier.HerglotzBochner
import StatLean.TimeSeries.ForMathlib.Markov.Chain
import StatLean.TimeSeries.ForMathlib.Markov.GeometricErgodicity
import StatLean.TimeSeries.ForMathlib.Markov.HarrisTheorem
import StatLean.TimeSeries.ForMathlib.Ergodic.Birkhoff
import StatLean.TimeSeries.ForMathlib.Markov.IFSMinorization
import StatLean.TimeSeries.ForMathlib.Markov.TwoSidedChain
import StatLean.TimeSeries.ForMathlib.Probability.TriangularCLT
import StatLean.TimeSeries.ForMathlib.Probability.MartingaleCLT.Defs
import StatLean.TimeSeries.ForMathlib.Probability.MartingaleCLT.CondCharFun
import StatLean.TimeSeries.ForMathlib.Probability.MartingaleCLT.BrownCLT
import StatLean.TimeSeries.Process.Defs
import StatLean.TimeSeries.Process.Stationary
import StatLean.TimeSeries.Process.SecondOrder
import StatLean.TimeSeries.Process.Autocovariance
import StatLean.TimeSeries.Process.LinearProcess
import StatLean.TimeSeries.Models.Defs
import StatLean.TimeSeries.Models.WhiteNoise
import StatLean.TimeSeries.Models.Linear
import StatLean.TimeSeries.Process.PartialAutocorrelation
import StatLean.TimeSeries.Process.SampleACF
import StatLean.TimeSeries.Stationarity.ARMAExistence
import StatLean.TimeSeries.Stationarity.Gaussian
import StatLean.TimeSeries.Stationarity.ARCH
import StatLean.TimeSeries.Spectral.SpectralMeasure
import StatLean.TimeSeries.Spectral.SpectralDensity
import StatLean.TimeSeries.Spectral.LinearFilter
import StatLean.TimeSeries.Spectral.ARMASpectral
import StatLean.TimeSeries.Spectral.DFT
import StatLean.TimeSeries.Spectral.Periodogram
import StatLean.TimeSeries.Spectral.PeriodogramAsymptotics
import StatLean.TimeSeries.Mixing.Defs
import StatLean.TimeSeries.Mixing.Relations
import StatLean.TimeSeries.Mixing.Inequalities
import StatLean.TimeSeries.Mixing.MarkovBridge
import StatLean.TimeSeries.Mixing.LimitTheorems
import StatLean.TimeSeries.Mixing.KernelRegressionCLT
import StatLean.TimeSeries.ARMA.Prediction
import StatLean.TimeSeries.ARMA.Likelihood
import StatLean.TimeSeries.ARMA.OrderSelection
import StatLean.TimeSeries.ARMA.ScoreAnalysis
import StatLean.TimeSeries.ARMA.Consistency
import StatLean.TimeSeries.ARMA.MLEAsymptotics
import StatLean.TimeSeries.ARMA.Diagnostics
import StatLean.TimeSeries.Threshold.TAR
import StatLean.TimeSeries.Threshold.Estimation
import StatLean.TimeSeries.Threshold.LinearityTest
import StatLean.TimeSeries.GARCH.ARCHBasic
import StatLean.TimeSeries.GARCH.GARCHBasic
import StatLean.TimeSeries.GARCH.Estimation
import StatLean.TimeSeries.GARCH.ARCHTest
import StatLean.TimeSeries.GARCH.StochasticVolatility
import StatLean.TimeSeries.PointProcess.ForMathlib.ExpNeg
import StatLean.TimeSeries.PointProcess.ForMathlib.LaplaceTransform
import StatLean.TimeSeries.PointProcess.ForMathlib.ExtendedPoisson
import StatLean.TimeSeries.PointProcess.ForMathlib.PoissonDistribution
import StatLean.TimeSeries.PointProcess.Defs
import StatLean.TimeSeries.PointProcess.CountingMeasure
import StatLean.TimeSeries.PointProcess.Campbell
import StatLean.TimeSeries.PointProcess.LaplaceFunctional
import StatLean.TimeSeries.PointProcess.LocallyFinite
import StatLean.TimeSeries.PointProcess.Poisson.Basic
import StatLean.TimeSeries.PointProcess.Poisson.LaplaceFunctional
import StatLean.TimeSeries.PointProcess.Poisson.Superposition
import StatLean.TimeSeries.PointProcess.Poisson.MixedBinomial
import StatLean.TimeSeries.PointProcess.Poisson.Existence
import StatLean.TimeSeries.PointProcess.Poisson.Mecke
import StatLean.TimeSeries.PointProcess.Poisson.Moments
import StatLean.TimeSeries.PointProcess.Poisson.Mapping
import StatLean.TimeSeries.PointProcess.Poisson.Marking
import StatLean.TimeSeries.PointProcess.Poisson.Thinning
import StatLean.TimeSeries.PointProcess.Poisson.Homogeneous
import StatLean.TimeSeries.PointProcess.ForMathlib.MeasureCutoff
import StatLean.TimeSeries.PointProcess.ForMathlib.RenewalEquation
import StatLean.TimeSeries.PointProcess.Poisson.Embedding
import StatLean.TimeSeries.PointProcess.Simple
import StatLean.TimeSeries.PointProcess.Cox
import StatLean.TimeSeries.PointProcess.Cluster
import StatLean.TimeSeries.PointProcess.StochasticIntensity
import StatLean.TimeSeries.PointProcess.Hawkes.Basic
import StatLean.TimeSeries.PointProcess.Hawkes.MeanIntensity
import StatLean.TimeSeries.PointProcess.Hawkes.Construction
import StatLean.TimeSeries.PointProcess.Hawkes.Causality
import StatLean.TimeSeries.PointProcess.Hawkes.Measurability
import StatLean.TimeSeries.PointProcess.Hawkes.Existence

/-!
# StatLean.TimeSeries — area umbrella

Time series analysis after J. Fan and Q. Yao, *Nonlinear Time Series: Nonparametric and
Parametric Methods*, Springer, 2003 (`FY` in tags). Scope: FY ch. 1 model definitions;
§2.1–§2.4 and §2.6 (skipping §2.1.4, with §2.7 proofs); §3.1–§3.5; §4.1–§4.2.

The subdirectory `StatLean/TimeSeries/PointProcess/` treats point processes and the Poisson
process after G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University
Press, 2018 (`LP` in tags): the Poisson distribution (ch. 1), point processes, Campbell's
formula and the Laplace functional (ch. 2), Poisson processes, their existence and their
characterisation by the Laplace functional (ch. 3), the Mecke equation (§4.1), mapping,
marking and thinning (ch. 5) and the homogeneous Poisson process on the half-line (§7.1).

Further point process theory follows P. Brémaud, *Point Process Calculus in Time and Space*,
Springer, 2020 (`Br` in tags): simple point processes (§1.1–§1.2), Cox processes (§1.1),
cluster processes (§1.5), stochastic intensities and the smoothing formula (§5.1), the
embedding of a point process with a given intensity in a Poisson process (§5.7), and, in
`StatLean/TimeSeries/PointProcess/Hawkes/`, Hawkes processes (ch. 12): the intensity
functional and the definition, the Poisson-embedding construction of linear and non-linear
Hawkes processes (§12.6), and the mean intensity, the renewal equation and extinction
(§12.1–§12.2).
-/
