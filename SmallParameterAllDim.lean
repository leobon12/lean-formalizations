import SmallParameterAllDim.Frozen.F.CommonFieldIndist
import SmallParameterAllDim.Frozen.F.CommonFieldMono
import SmallParameterAllDim.Frozen.F.Cor82AS
import SmallParameterAllDim.Frozen.F.Cor82Lp
import SmallParameterAllDim.Frozen.F.Defs.BetaD
import SmallParameterAllDim.Frozen.F.Defs.CConst
import SmallParameterAllDim.Frozen.F.Defs.CubeFace
import SmallParameterAllDim.Frozen.F.Defs.FaceDist
import SmallParameterAllDim.Frozen.F.Defs.FirstOrderVar
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamily
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.JFun
import SmallParameterAllDim.Frozen.F.Defs.NV
import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.Frozen.F.IndistSmall
import SmallParameterAllDim.Frozen.F.NonVacuity
import SmallParameterAllDim.Frozen.F.Sanity.BetaDOfThreeLe
import SmallParameterAllDim.Frozen.F.Sanity.BetaDTwo
import SmallParameterAllDim.Frozen.F.Sanity.E1MemCubeFace
import SmallParameterAllDim.Frozen.F.Sanity.ExistsIsParam
import SmallParameterAllDim.Frozen.F.Sanity.FaceDistEuclid
import SmallParameterAllDim.Frozen.F.Sanity.IsCommonFieldFamilySOf
import SmallParameterAllDim.Frozen.F.Sanity.IsMedianOneOfIsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Sanity.IsParamIffCaseSplit
import SmallParameterAllDim.Frozen.F.Sanity.JFunIntegrable
import SmallParameterAllDim.Frozen.F.Sanity.JFunZero
import SmallParameterAllDim.Frozen.F.Sanity.SegLenPairingSelf
import SmallParameterAllDim.Frozen.F.Sanity.SegPairingZero
import SmallParameterAllDim.Frozen.F.Sanity.UnitSphereProbIsProb
import SmallParameterAllDim.Frozen.F.Sanity.XiGammaPos
import SmallParameterAllDim.Frozen.F.Sanity.ZeroMemCubeFace
import SmallParameterAllDim.Frozen.F.SegPairingSpec
import SmallParameterAllDim.Frozen.F.Thm11AS
import SmallParameterAllDim.Frozen.F.Thm11Law
import SmallParameterAllDim.Frozen.F.Thm11Lp
import SmallParameterAllDim.Frozen.F.Thm12AS
import SmallParameterAllDim.Frozen.F.Thm12Lp
import SmallParameterAllDim.Frozen.F.VarianceTwo
import SmallParameterAllDim.Frozen.G.Defs.AXi
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.LongDev
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Frozen.G.Defs.StraightPath
import SmallParameterAllDim.Frozen.G.ExponentBound
import SmallParameterAllDim.Frozen.G.ExponentSelectionGt
import SmallParameterAllDim.Frozen.G.ExponentSelectionLt
import SmallParameterAllDim.Frozen.G.GammaParamNonempty
import SmallParameterAllDim.Frozen.G.GeodesicAeUnique
import SmallParameterAllDim.Frozen.G.HypothesesNonempty
import SmallParameterAllDim.Frozen.G.LimitLawsGammaLower
import SmallParameterAllDim.Frozen.G.LimitLawsGammaUpper
import SmallParameterAllDim.Frozen.G.LimitLawsLower
import SmallParameterAllDim.Frozen.G.LimitLawsUpper
import SmallParameterAllDim.Frozen.G.LongitudinalVanishing
import SmallParameterAllDim.Frozen.G.MomentBound
import SmallParameterAllDim.Frozen.G.MomentBoundGamma
import SmallParameterAllDim.Frozen.G.NegMoments
import SmallParameterAllDim.Frozen.G.NegMomentsGamma
import SmallParameterAllDim.Frozen.G.PathLimitLawsLower
import SmallParameterAllDim.Frozen.G.PathLimitLawsUpper
import SmallParameterAllDim.Frozen.G.PathTightness
import SmallParameterAllDim.Frozen.G.Sanity.E1EqSingle
import SmallParameterAllDim.Frozen.G.Sanity.InnerE1EqCoord
import SmallParameterAllDim.Frozen.G.Sanity.IsSubseqLawLimitConst
import SmallParameterAllDim.Frozen.G.Sanity.LongDevStraightPath
import SmallParameterAllDim.Frozen.G.Sanity.MaxDevPosOfInfDistPos
import SmallParameterAllDim.Frozen.G.Sanity.MaxDevStraightPath
import SmallParameterAllDim.Frozen.G.Sanity.NormE1
import SmallParameterAllDim.Frozen.G.Sanity.RescaledPathStraightPath
import SmallParameterAllDim.Frozen.G.SharedConstants
import SmallParameterAllDim.Frozen.G.SharedConstantsGamma
import SmallParameterAllDim.Frozen.G.SmallHeight
import SmallParameterAllDim.Frozen.G.SmallHeightGamma
import SmallParameterAllDim.Frozen.G.Split.ExponentSelectionSplit
import SmallParameterAllDim.Frozen.G.Split.LimitLawsGammaSplit
import SmallParameterAllDim.Frozen.G.Split.LimitLawsSplit
import SmallParameterAllDim.Frozen.G.Split.PathLimitLawsSplit
import SmallParameterAllDim.Frozen.G.Split.TightSeparationGammaSplit
import SmallParameterAllDim.Frozen.G.Split.TightSeparationSplit
import SmallParameterAllDim.Frozen.G.Split.UpperTailGammaSplit
import SmallParameterAllDim.Frozen.G.Split.UpperTailSplit
import SmallParameterAllDim.Frozen.G.SubseqLawLimitExists
import SmallParameterAllDim.Frozen.G.SubseqLawLimitExistsGamma
import SmallParameterAllDim.Frozen.G.TailsGammaLiminf
import SmallParameterAllDim.Frozen.G.TailsGammaLimsup
import SmallParameterAllDim.Frozen.G.TailsLiminf
import SmallParameterAllDim.Frozen.G.TailsLimsup
import SmallParameterAllDim.Frozen.G.TightSeparationGammaLower
import SmallParameterAllDim.Frozen.G.TightSeparationGammaUpper
import SmallParameterAllDim.Frozen.G.TightSeparationLower
import SmallParameterAllDim.Frozen.G.TightSeparationUpper

/-!
# Small-parameter exponential metrics in every dimension d ≥ 2

Library root written for the public release. It imports the 97 frozen anchors (one declaration per file) of two papers:
*Almost sure and Lp first-order fluctuations of exponential metrics in every dimension* (F: Theorem 1.1
almost surely, in every Lp and for the limit law, Theorem 1.2 and Corollary 8.2, with their definitions and companion
lemmas, namespace `SmallParameterAllDim`) and *The transverse scale of small-parameter exponential geodesics* (G:
Theorems A, B and C, with their definitions and companion lemmas, namespace `SmallParameterAllDim.STG`). Each theorem
anchor's body is `by exact` its sealed provider in `SmallParameterAllDim/Frozen/Provider/`. Everything else in the
`SmallParameterAllDim` folder is exactly the import closure of these 97 modules.
-/
