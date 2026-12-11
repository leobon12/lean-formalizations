import ParameterizedWalk.Basic
-- PW-ARCH prototypes (statement-level, no sorry; see planning/ARCHITECTURE.md)
import ParameterizedWalk.Prototype.PathSpace
import ParameterizedWalk.Prototype.Tiling
import ParameterizedWalk.Prototype.Walk
import ParameterizedWalk.Prototype.Revuz
import ParameterizedWalk.Prototype.PDE
import ParameterizedWalk.Prototype.Statements
-- PW-WP3A reflected-walk layer A
import ParameterizedWalk.Walk.InducedReversibility
import ParameterizedWalk.Walk.KilledGreen
import ParameterizedWalk.Walk.HoldingTimes
import ParameterizedWalk.Walk.Assembly
import ParameterizedWalk.Walk.ReferenceGraph
-- PW-WP1A tiling geometry A
import ParameterizedWalk.Tiling.SingularSet
import ParameterizedWalk.Tiling.ZeroPerimeter
import ParameterizedWalk.Tiling.Contact
import ParameterizedWalk.Tiling.Connected
import ParameterizedWalk.Tiling.Boundary
import ParameterizedWalk.Tiling.DecayMeasure
-- PW-WP2 discrete potential theory
import ParameterizedWalk.Discrete.WeightedSquares
import ParameterizedWalk.Discrete.KilledEnergy
import ParameterizedWalk.Discrete.KilledPDE
import ParameterizedWalk.Discrete.FinitePoisson
import ParameterizedWalk.Discrete.KilledApproximation
import ParameterizedWalk.Discrete.Barrier
import ParameterizedWalk.Discrete.WellPosedness
import ParameterizedWalk.Discrete.KilledHilbert
-- PW-WP2 bridge to the frozen surface
import ParameterizedWalk.Discrete.RefGraphBridge
-- PW-S0 frozen theorem anchors (DRAFT_SORRY, quarantined by planning/tools/check_frozen_anchors.py; this root is exempt)
import ParameterizedWalk.Frozen.WalkConvergenceFiniteTilings
import ParameterizedWalk.Frozen.WalkConvergenceInfiniteTilings
import ParameterizedWalk.Frozen.WalkCouplingShapeCondition
import ParameterizedWalk.Frozen.LinftyConvergenceFiniteTilings
import ParameterizedWalk.Frozen.LinftyConvergenceInfiniteTilings
-- PW-S0 non-vacuity lemmas of the frozen statements
import ParameterizedWalk.NonVacuity.LebesguePCAF
import ParameterizedWalk.NonVacuity.CubeGrid
import ParameterizedWalk.NonVacuity.LipschitzBall
import ParameterizedWalk.NonVacuity.RestrictDomain
import ParameterizedWalk.NonVacuity.Hypotheses
-- PW-WP4A path layer A
import ParameterizedWalk.Path.PathSpaceTopology
import ParameterizedWalk.Path.PathSpaceLaws
import ParameterizedWalk.Path.HoldingIntervals
import ParameterizedWalk.Path.Interpolation
import ParameterizedWalk.Path.InterpolationMeasurable
import ParameterizedWalk.Path.ExitTime
import ParameterizedWalk.Path.WalkPathLaw
import ParameterizedWalk.Path.WalkRegularity
-- PW-WP1B tiling geometry B
import ParameterizedWalk.Tiling.FacetCoverage
import ParameterizedWalk.Tiling.StarVolume
import ParameterizedWalk.Tiling.Exhaustion
import ParameterizedWalk.Tiling.FacetShear
import ParameterizedWalk.Tiling.Poincare
import ParameterizedWalk.Tiling.NoFlux
import ParameterizedWalk.Tiling.LinearEnergy
import ParameterizedWalk.Tiling.FluxIdentity
-- PW-WP6A Brownian layer A (Dynkin, ExitTimes wait for WP5A's GreenIdentity)
import ParameterizedWalk.Brownian.ContinuousMartingale
import ParameterizedWalk.Brownian.QuadraticMartingale
import ParameterizedWalk.Brownian.SpeedTwo
-- PW-WP5A deterministic potential theory A
import ParameterizedWalk.Analysis.FundamentalSolution
import ParameterizedWalk.Analysis.GreenIdentity
import ParameterizedWalk.Analysis.RadialIntegral
import ParameterizedWalk.Analysis.Representation
import ParameterizedWalk.Analysis.MaximumPrinciple
import ParameterizedWalk.Analysis.BallGreen
import ParameterizedWalk.Analysis.BallCorrector
import ParameterizedWalk.Analysis.BallGreenBound
import ParameterizedWalk.Analysis.NewtonianKernel
import ParameterizedWalk.Analysis.NewtonianPotential
import ParameterizedWalk.Analysis.NewtonianWeak
import ParameterizedWalk.Analysis.BallGreenPotential
-- PW-WP6A Brownian layer A (rest)
import ParameterizedWalk.Brownian.DynkinMartingale
import ParameterizedWalk.Brownian.Dynkin
import ParameterizedWalk.Brownian.ExitTimes
-- PW-WP7A §4 energy convergence
import ParameterizedWalk.LInfty.Forms
import ParameterizedWalk.LInfty.EnergyEstimate
import ParameterizedWalk.LInfty.DiscreteSolutions
import ParameterizedWalk.LInfty.Mollifier
import ParameterizedWalk.LInfty.Flux
import ParameterizedWalk.LInfty.FluxGeometry
import ParameterizedWalk.LInfty.EnergyConvergence
import ParameterizedWalk.LInfty.EnergyBridge
-- PW-WP3B reflected-walk layer B
import ParameterizedWalk.Walk.KilledChain
import ParameterizedWalk.Walk.Skeleton
import ParameterizedWalk.Walk.FeynmanKac
import ParameterizedWalk.Walk.GreenBound
import ParameterizedWalk.Walk.Hitting
import ParameterizedWalk.Walk.HitFunctional
import ParameterizedWalk.Walk.HoldingLaplace
import ParameterizedWalk.Walk.LaplaceTransform
import ParameterizedWalk.Walk.NoSkip
import ParameterizedWalk.Walk.TimeSum
import ParameterizedWalk.Walk.Comparison
import ParameterizedWalk.Walk.KilledMarks
import ParameterizedWalk.Walk.PathEvents
import ParameterizedWalk.Walk.PathRegularity
-- PW-WP4B path layer B
import ParameterizedWalk.Path.WalkSeparation
import ParameterizedWalk.Path.WalkSojourns
import ParameterizedWalk.Path.BallCondition
import ParameterizedWalk.Path.TilingCrossings
import ParameterizedWalk.Path.WalkVersion
-- PW-GLUE1 glue lemmas
import ParameterizedWalk.Glue.MeshCondition
import ParameterizedWalk.Glue.RefGraphGeometry
import ParameterizedWalk.Glue.TilingAdjacency
import ParameterizedWalk.Glue.VolumeConditionLimit
import ParameterizedWalk.Glue.VoronoiCells
import ParameterizedWalk.Glue.VoronoiTiling
import ParameterizedWalk.Glue.WalkRegularity
-- PW-WP8A joint convergence part A (KillingFunction waits for WP6B's BallGreenFunction)
import ParameterizedWalk.Joint.LaplaceLaws
import ParameterizedWalk.Joint.ExitLaplace
import ParameterizedWalk.Joint.SamplingTime
import ParameterizedWalk.Joint.FiniteWindow
import ParameterizedWalk.Joint.DirichletBall
import ParameterizedWalk.Joint.WindowSequence
-- PW-SHAPE non-vacuity of the shape branches
import ParameterizedWalk.NonVacuity.QuasiUniformNet
import ParameterizedWalk.NonVacuity.ShapeBranches
-- PW-WP5B potential theory B
import ParameterizedWalk.Analysis.LaplacianProduct
import ParameterizedWalk.Analysis.Weyl
import ParameterizedWalk.Analysis.HolderLocal
import ParameterizedWalk.Analysis.WeylRegularity
import ParameterizedWalk.Analysis.WeakSolutionRegularity
import ParameterizedWalk.Analysis.DecayBound
import ParameterizedWalk.Analysis.DecayIntegral
import ParameterizedWalk.Analysis.MeasurePotential
import ParameterizedWalk.Analysis.MeasureRegularity
import ParameterizedWalk.Analysis.MeasureBallPotential
-- PW-WP7B §5 L^∞ convergence (Theorems 1.13, 1.14)
import ParameterizedWalk.LInfty.QuadraticBarrier
import ParameterizedWalk.LInfty.LocalBound
import ParameterizedWalk.LInfty.OneStep
import ParameterizedWalk.LInfty.Iteration
import ParameterizedWalk.LInfty.ShapeBound
import ParameterizedWalk.LInfty.VolumeBound
import ParameterizedWalk.LInfty.TwoDimensional
import ParameterizedWalk.LInfty.TilingBounds
import ParameterizedWalk.LInfty.Convergence
import ParameterizedWalk.LInfty.Regularity
-- PW-WP9A coupling part A
import ParameterizedWalk.Coupling.PathComparison
import ParameterizedWalk.Coupling.BoundaryOscillation
import ParameterizedWalk.Coupling.Grid
import ParameterizedWalk.Coupling.ContinuousConvergence
import ParameterizedWalk.Coupling.KernelChain
import ParameterizedWalk.Coupling.StepChain
import ParameterizedWalk.Coupling.ChainLimit
import ParameterizedWalk.Coupling.BrownianStep
import ParameterizedWalk.Coupling.WalkStep
import ParameterizedWalk.Coupling.ChainConvergence
import ParameterizedWalk.Coupling.StepCount
import ParameterizedWalk.Coupling.BrownianStepCount
import ParameterizedWalk.Coupling.ExitPolarity
import ParameterizedWalk.Coupling.TilingChain
-- PW-SHAPE2 non-vacuity of Theorem 1.10's novel case (d ≥ 3)
import ParameterizedWalk.NonVacuity.SetNetCells
import ParameterizedWalk.NonVacuity.SetNetTiling
import ParameterizedWalk.NonVacuity.SegmentSingularSet
-- PW-WP3C Lemma 2.22 (reference-graph independence) and the literal-G_n transfer
import ParameterizedWalk.Walk.LocalMinimizer
import ParameterizedWalk.Walk.LocalHit
import ParameterizedWalk.Walk.LocalRenewal
import ParameterizedWalk.Walk.LocalStopped
import ParameterizedWalk.Walk.LocalResolvent
import ParameterizedWalk.Walk.LocalInversion
import ParameterizedWalk.Walk.LocalLaw
import ParameterizedWalk.Walk.LocalFiniteDim
import ParameterizedWalk.Walk.LocalPath
import ParameterizedWalk.Walk.Locality
-- PW-WP6B PCAF, Green functions, Feynman–Kac on balls
import ParameterizedWalk.Brownian.OccupationMeasure
import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Brownian.DecayIntegrals
import ParameterizedWalk.Brownian.MeasurePotential
import ParameterizedWalk.Brownian.PCAFConstruction
import ParameterizedWalk.Brownian.PCAFRevuz
import ParameterizedWalk.Brownian.FiniteVariationMartingale
import ParameterizedWalk.Brownian.PCAFUniqueness
import ParameterizedWalk.Brownian.FeynmanKacMollified
import ParameterizedWalk.Brownian.FeynmanKacBall
import ParameterizedWalk.Brownian.GreenWeakConvergence
import ParameterizedWalk.Brownian.FeynmanKacLimit
import ParameterizedWalk.Brownian.FeynmanKacCorollaries
import ParameterizedWalk.Brownian.FeynmanKacBoundary
-- held modules (PW-WP8A KillingFunction, PW-L15)
import ParameterizedWalk.Joint.KillingFunction
import ParameterizedWalk.Glue.AdmissibleMass
import ParameterizedWalk.Glue.PCAFStrictMono
-- PW-WP8B joint convergence part B (Prop62.lean waits for Coupling/TheoremSevenOne)
import ParameterizedWalk.Joint.LaplaceTail
import ParameterizedWalk.Joint.UniformProkhorov
import ParameterizedWalk.Joint.BallInputs
import ParameterizedWalk.Joint.BallLaplace
import ParameterizedWalk.Joint.BallExitTime
import ParameterizedWalk.Joint.WalkExitBall
import ParameterizedWalk.Joint.StepOscillation
import ParameterizedWalk.Joint.WindowLaplace
import ParameterizedWalk.Joint.SampleLaplace
import ParameterizedWalk.Joint.JointConvergence
import ParameterizedWalk.Joint.WindowChoice
import ParameterizedWalk.Joint.SampledExitLaw
-- PW-NV-DENSITY non-vacuity for density measures
import ParameterizedWalk.NonVacuity.DensityPCAF
import ParameterizedWalk.NonVacuity.DensityWitness
-- PW-WP9B: Theorem 7.1, Theorem 7.D, Lemma 2.22, Cors 9.12/9.13 for the chains; Theorems 1.8–1.10 from LInftyInput and BallExitInputs
import ParameterizedWalk.Coupling.ProkhorovCoupling
import ParameterizedWalk.Coupling.Gluing
import ParameterizedWalk.Coupling.TimeChange
import ParameterizedWalk.Coupling.DeltaBound
import ParameterizedWalk.Coupling.ReferenceInput
import ParameterizedWalk.Coupling.OuterDomain
import ParameterizedWalk.Coupling.WalkPhases
import ParameterizedWalk.Coupling.BrownianPhases
import ParameterizedWalk.Coupling.ChainComparison
import ParameterizedWalk.Coupling.GoodEvent
import ParameterizedWalk.Coupling.CouplingStep
import ParameterizedWalk.Coupling.TheoremSevenOne
import ParameterizedWalk.Coupling.MainTheorems
import ParameterizedWalk.Coupling.BallCorollaries
import ParameterizedWalk.Coupling.StoppedLocal
import ParameterizedWalk.Coupling.ReferenceProof
import ParameterizedWalk.Coupling.FinalTheorems
-- PW-WP8B: Prop 6.2 from the §6 inputs
import ParameterizedWalk.Joint.Prop62
-- PW-WP3D: Theorems 1.8–1.10 for the literal graphs G_n
import ParameterizedWalk.Walk.LiteralCouplingPath
import ParameterizedWalk.Walk.LiteralCoupling
-- PW-BRIDGE1: the named inputs LInftyInput (cut-off) and BallExitInputs; Prop 6.2 with no hypothesis
import ParameterizedWalk.Coupling.ExitFunctionalBridge
import ParameterizedWalk.Coupling.CutoffSolution
import ParameterizedWalk.Coupling.LInftyBridge
import ParameterizedWalk.Coupling.InputBridges
import ParameterizedWalk.Coupling.ReferenceBridge
-- PW-NV-LITERAL: the hypotheses of the literal-G_n Theorems 1.8–1.10 are satisfiable
import ParameterizedWalk.NonVacuity.LiteralGraph
import ParameterizedWalk.NonVacuity.LiteralWitness
import ParameterizedWalk.NonVacuity.LiteralApplies
-- PW-WP6C: Cor 9.11, weak maximum principle, Lemma 9.10 on balls (signed nu, continuous g)
import ParameterizedWalk.Brownian.WeakMaximumPrinciple
import ParameterizedWalk.Brownian.BallGreenOperator
import ParameterizedWalk.Brownian.MeasureDirichletBall
-- Phase 2 (rulings W30–W38): every numbered entry of the revised paper of 7 Dec 2026
-- PW2-M1: the revised §1.4 setting; Definitions 1.1, 1.6, 1.7, Remarks 1.2, 1.10, Theorems 1.11, 1.13, 1.14
import ParameterizedWalk.Revised.Setting
import ParameterizedWalk.Revised.HausdorffBalls
import ParameterizedWalk.Revised.TilingConditions
import ParameterizedWalk.Revised.PDEProblems
import ParameterizedWalk.Revised.BoundaryStarts
import ParameterizedWalk.Revised.GraphTransfer
import ParameterizedWalk.Revised.FullSupport
import ParameterizedWalk.Paper.S1
import ParameterizedWalk.Paper.S1Coupling
-- PW2-P1: bounded C² domains; Lemmas 9.1–9.6, Proposition 9.7
import ParameterizedWalk.Domain.C2Domain
import ParameterizedWalk.Domain.GreenBound
import ParameterizedWalk.Domain.DecayLemmas
import ParameterizedWalk.Domain.GaussianDensity
import ParameterizedWalk.Domain.ExitHarmonic
import ParameterizedWalk.Domain.GreenPotential
import ParameterizedWalk.Paper.S9Potential
-- PW2-S2: every numbered entry of §2
import ParameterizedWalk.Revised.S2Setting
import ParameterizedWalk.Revised.S2Subgraph
import ParameterizedWalk.Revised.S2FeynmanKac
import ParameterizedWalk.Revised.S2Walk
import ParameterizedWalk.Paper.S2
-- PW2-M2: paths with a limit at ∞ (uniform metric); Theorems 1.8 (with IsAdmissible), 1.9, Remark 1.12
import ParameterizedWalk.Revised.M2PathSpace
import ParameterizedWalk.Revised.M2Pathwise
import ParameterizedWalk.Revised.M2Convergence
import ParameterizedWalk.Paper.S1Walk
-- PW2-M3: every numbered entry of §7
import ParameterizedWalk.Revised.S7Comparison
import ParameterizedWalk.Revised.S7Boundary
import ParameterizedWalk.Revised.S7Coupling
import ParameterizedWalk.Paper.S7
-- PW2-P2: Lemmas 9.8–9.10, Corollary 9.11 on bounded C² domains
import ParameterizedWalk.Domain.P2GreenBoundary
import ParameterizedWalk.Domain.P2Barrier
import ParameterizedWalk.Domain.P2Stieltjes
import ParameterizedWalk.Domain.P2Markov
import ParameterizedWalk.Domain.P2FeynmanKac
import ParameterizedWalk.Domain.P2FeynmanKacSource
import ParameterizedWalk.Domain.P2FeynmanKacMain
import ParameterizedWalk.Domain.P2Polytope
import ParameterizedWalk.Domain.P2Divergence
import ParameterizedWalk.Domain.P2WeylL1
import ParameterizedWalk.Domain.P2DivergenceGreen
import ParameterizedWalk.Paper.S9FeynmanKac
-- PW2-C1: Brownian 1-capacity, quasi-open sets, full quasi-support; Definition 1.3; bridges B1, B2
import ParameterizedWalk.Capacity.Basic
import ParameterizedWalk.Capacity.QuasiOpen
import ParameterizedWalk.Capacity.Subadditive
import ParameterizedWalk.Capacity.MarkovUpgrade
import ParameterizedWalk.Capacity.PCAFLocal
import ParameterizedWalk.Capacity.WeakC1
import ParameterizedWalk.Capacity.Caccioppoli
import ParameterizedWalk.Capacity.FineSupportNull
import ParameterizedWalk.Capacity.BallEnergy
import ParameterizedWalk.Capacity.CapacityBall
import ParameterizedWalk.Capacity.FKEnergy
import ParameterizedWalk.Capacity.QuasiContinuity
import ParameterizedWalk.Capacity.FineSupportQuasiOpen
import ParameterizedWalk.Capacity.BridgeB1
import ParameterizedWalk.Capacity.Targets
import ParameterizedWalk.Capacity.Penalization
import ParameterizedWalk.Capacity.ExitCharge
import ParameterizedWalk.Capacity.BridgeB2
import ParameterizedWalk.Paper.S1Admissible
-- PW2-S35: §§3–5 except Proposition 3.10 and the ends part of §3.5
import ParameterizedWalk.Revised.S35Setting
import ParameterizedWalk.Revised.S35Geometry
import ParameterizedWalk.Revised.S35Energy
import ParameterizedWalk.Revised.S35Density
import ParameterizedWalk.Revised.S35LInfty
import ParameterizedWalk.Revised.S35Bounds
import ParameterizedWalk.Revised.S35Volume
import ParameterizedWalk.Paper.S3
import ParameterizedWalk.Paper.S4
import ParameterizedWalk.Revised.FX3Energy
import ParameterizedWalk.Paper.S5
-- PW2-P3: Corollaries 9.12, 9.13 (interim), Lemmas 9.14–9.16, Notations 9.17, 9.18, Propositions 9.19–9.21
import ParameterizedWalk.Domain.P3ExitLaw
import ParameterizedWalk.Domain.P3Kernels
import ParameterizedWalk.Domain.P3Traj
import ParameterizedWalk.Paper.S9FeynmanKac2
import ParameterizedWalk.Paper.S9Prokhorov
-- PW2-S6: §6 (Remark 6.3 claim (i) pending)
import ParameterizedWalk.Revised.S6ExitBound
import ParameterizedWalk.Revised.S6Setting
import ParameterizedWalk.Revised.S6Printed
import ParameterizedWalk.Revised.S6Joint
import ParameterizedWalk.Revised.S6Lebesgue
import ParameterizedWalk.Revised.S6Sample
import ParameterizedWalk.Paper.S6
-- PW2-E: Proposition 3.10, Definition 3.11, Lemma 3.12, Proposition 3.14, Remark 3.15 (ends)
import ParameterizedWalk.Ends.Rays
import ParameterizedWalk.Ends.WalkEnds
import ParameterizedWalk.Ends.TilingEnds
import ParameterizedWalk.Ends.ExitTime
import ParameterizedWalk.Paper.S3Ends
-- PW2-T7F: printed forms with Definition 1.3 (Theorems 1.8, 7.1, Remark 7.5, Corollary 9.13) and Remark 1.4
import ParameterizedWalk.Revised.RevuzInjective
import ParameterizedWalk.Paper.S1Printed
-- PW2-W: §8.1 (Whitney decompositions; Proposition 8.1, Remark 8.2 corrected, Lemmas 8.3–8.8, Proposition 8.6)
import ParameterizedWalk.Whitney.Cube
import ParameterizedWalk.Whitney.Decomposition
import ParameterizedWalk.Whitney.Existence
import ParameterizedWalk.Whitney.Voronoi
import ParameterizedWalk.Whitney.Cells
import ParameterizedWalk.Whitney.Tiling
import ParameterizedWalk.Whitney.Proposition81
import ParameterizedWalk.Paper.S8Whitney
-- PW2-R63: Remark 6.3 (claim (i) reduced to a deterministic statement, unproved; ruling W41)
import ParameterizedWalk.Revised.R63Reduction
import ParameterizedWalk.Paper.S6Remark63
