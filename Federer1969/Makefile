COQMAKEFILE ?= rocq makefile
COQC ?= rocq compile
COQCHK ?= rocqchk
BUILD_ROOT ?= $(abspath ../_build)
BUILD_DIR ?= $(BUILD_ROOT)/Federer1969
BUILD_DIR := $(abspath $(BUILD_DIR))
export BUILD_DIR
BUILD_UMASK ?= 0022
.DEFAULT_GOAL := all
WARNINGS = -notation-overridden,-ambiguous-paths,-redundant-canonical-projection,-notation-incompatible-prefix
LOADPATH = -Q theories Federer -Q tests FedererTests
DOCFLAGS = --utf8 --interpolate --gallina --multi-index --index identifiers \
  --title "Federer: Geometric Measure Theory in Rocq"

.PHONY: all clean check audit doc prepare-build migrate-build

all: prepare-build
	umask $(BUILD_UMASK); $(MAKE) -C "$(BUILD_DIR)" -f Makefile.coq all

prepare-build:
	umask $(BUILD_UMASK); python3 -B tools/build_tree.py --build-dir "$(BUILD_DIR)" \
	  $(if $(ADOPT),--adopt $(if $(filter confirm,$(ADOPT)),--confirm)) \
	  $(if $(FORCE_QUARANTINE),--force-quarantine) prepare
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && if [ ! -f Makefile.coq ] || [ _CoqProject -nt Makefile.coq ]; then \
	  $(COQMAKEFILE) -f _CoqProject -docroot Federer -o Makefile.coq; fi

migrate-build:
	umask $(BUILD_UMASK); python3 -B tools/build_tree.py --build-dir "$(BUILD_DIR)" migrate

# One recursive make shares prerequisites even for several focused targets.
FOCUSED_TARGETS := $(filter %.vo %.vos %.vok %.glob,$(MAKECMDGOALS))
ifneq ($(strip $(FOCUSED_TARGETS)),)
.PHONY: focused-build $(FOCUSED_TARGETS)
$(FOCUSED_TARGETS): focused-build
focused-build: prepare-build
	umask $(BUILD_UMASK); $(MAKE) -C "$(BUILD_DIR)" -f Makefile.coq $(FOCUSED_TARGETS)
endif

clean: prepare-build
	umask $(BUILD_UMASK); $(MAKE) -C "$(BUILD_DIR)" -f Makefile.coq cleanall
	umask $(BUILD_UMASK); rm -rf "$(BUILD_DIR)/html"
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)/tests" && rm -f Assumptions.vo Assumptions.vos Assumptions.vok Assumptions.glob .Assumptions.aux

check: all
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.GrassmannSpaces Federer.TensorFamily Federer.MeasureTheory Federer.Rectifiability FedererTests.Examples FedererTests.GradedExamples FedererTests.SignedExamples FedererTests.ExteriorExamples FedererTests.MeasureExamples FedererTests.CoveringExamples FedererTests.DerivationExamples FedererTests.CaratheodoryExamples FedererTests.DifferentialExamples FedererTests.InverseFunctionExamples FedererTests.BrunnMinkowskiExamples FedererTests.BoundaryLayerVolumeExamples FedererTests.IsoperimetricExamples FedererTests.RectifiableBoundaryIsoperimetricExamples FedererTests.RiemannianTransformationExamples FedererTests.SphericalOrthogonalExamples FedererTests.SphericalKinematicExamples FedererTests.StructureConeExamples FedererTests.StructureDensityExamples FedererTests.StructureFibreExamples FedererTests.StructureTrichotomyExamples FedererTests.StructureConeSectionExamples FedererTests.StructurePureConeExamples FedererTests.StructureProjectionMassExamples FedererTests.StructureZeroGrowthExamples FedererTests.StructureInfiniteProjectionExamples FedererTests.StructurePureStructureExamples FedererTests.StructureProjectionDecompositionExamples FedererTests.StructureHausdorffStructureExamples FedererTests.StructureInfinityRectifiabilityExamples FedererTests.StructurePositiveDensityExamples FedererTests.StructureGeometricReplacementExamples FedererTests.StructureSmallConeExamples FedererTests.StructureMeasureRectifiableExamples FedererTests.CircularDiscExampleExamples FedererTests.BinaryCantorSquareExamples FedererTests.DivergingCantorSquareExamples FedererTests.CriticalValueProblemExamples FedererTests.CriticalValueEstimatesExamples FedererTests.CriticalValueUpperExamples FedererTests.CriticalValueSharpnessExamples FedererTests.AnalyticGermExamples FedererTests.WeierstrassExamples FedererTests.LocalAlgebraExamples FedererTests.AnalyticStratificationExamples FedererTests.AnalyticFamiliesExamples FedererTests.AnalyticSetGeometryExamples FedererTests.AnalyticTangentGeometryExamples FedererTests.HolomorphicGeometryExamples
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) FedererTests.CoefficientNoninjectivityExamples FedererTests.OrdinaryTensorClassificationExamples FedererTests.CaratheodoryOriginalDensityExamples FedererTests.RealHausdorffCantorExamples FedererTests.RealHausdorffCantorProductExamples FedererTests.RealHausdorffJungExamples FedererTests.RealMetricDensityExamples FedererTests.RealWeightedCoverExamples FedererTests.RealHausdorffFibreExamples FedererTests.RealFibreMeasurabilityExamples FedererTests.RealEuclideanProductExamples Federer.RealHausdorffProductLowerBound FedererTests.RealMultiplicityExamples FedererTests.RealSphericalSectionExamples Federer.ConvexExponentNoFiniteSecant Federer.ConvexReciprocalSecant FedererTests.ConvexExponentExamples Federer.AnalyticReductionCompactCover FedererTests.AnalyticReductionCompactCoverExamples Federer.ConvexIntegralGeometricContinuity FedererTests.ConvexExponentContinuityExamples Federer.GillespieProductUpper FedererTests.ConvexProductUpperExamples Federer.ConvexIntegralGeometricSharpComparison FedererTests.ConvexSharpComparisonExamples Federer.EuclideanMeasureComparisons FedererTests.EuclideanMeasureComparisonExamples Federer.ConvexGeometricProductTheorem FedererTests.ConvexSectionProductExamples FedererTests.DistributionExamples FedererTests.SmoothingExamples FedererTests.TensorTestExamples FedererTests.DistributionConstancyExamples FedererTests.DistributionIntegrationExamples FedererTests.DifferentialFormExamples Federer.Currents FedererTests.EmptyCurrentDomainExamples FedererTests.EuclideanCurrentEndpointExamples FedererTests.HalflineCurrentBoundaryExamples Federer.CartesianCurrents FedererTests.CartesianCurrentEndpointExamples Federer.CurrentHomotopies FedererTests.HomotopyCurrentEndpointExamples Federer.CurrentCones FedererTests.ConeCurrentEndpointExamples Federer.CurrentJoins FedererTests.JoinCurrentEndpointExamples Federer.FlatCurrents FedererTests.FlatCurrentEndpointExamples Federer.CurrentFlatAffineImages FedererTests.AffineCurrentEndpointExamples Federer.LipschitzCurrents FedererTests.LipschitzAffineChainEndpointExamples FedererTests.LipschitzCurrentEndpointExamples FedererTests.LipschitzMajorantEndpointExamples Federer.BanachDenseLinearExtensionSealed Federer.BanachDenseLinearExtensionUniqueness Federer.CurrentCompactMajorantApproximationSealed Federer.CurrentFlatOpenRestrictionNorm Federer.CurrentRelativelyCompactSmoothApproximation Federer.FlatCurrentSupports FedererTests.FlatCurrentSupportEndpointExamples Federer.ConvexCurrentSupport FedererTests.ConvexCurrentSupportEndpointExamples Federer.FlatMassContractions FedererTests.FiniteMassFlatContractionExamples Federer.FlatCurrentRepresentation FedererTests.FlatCurrentRepresentationExamples Federer.FlatCochains Federer.FlatZeroCochainNullSpike Federer.ClassOneWeakExteriorNullSpike Federer.EuclideanOpenLoneDensity Federer.LebesgueZeroFormNormSpike Federer.CurrentFlatIntegralGeometricNull FedererTests.FlatCurrentNullCorollaryExamples FedererTests.PolyhedralCurrentEndpointExamples Federer.PolyhedralApproximation FedererTests.PolyhedralApproximationEndpointExamples Federer.IntegralCurrents FedererTests.IntegralCurrentEndpointExamples Federer.CurrentLipschitzArea Federer.LipschitzDegree FedererTests.LipschitzDegreeEndpointExamples Federer.SimplexCubeCurrents FedererTests.SimplexCubeEndpointExamples Federer.CurrentRectifiableSimpleDensityFlat Federer.NormedIntegerLineSumFinite Federer.RectifiableCurrentCharacterisation Federer.RectifiableLargeChartResidualMass Federer.RectifiableMultiplicityLevelSeries Federer.RectifiableUnitSignedApproximation Federer.SingleChartLocalisation Federer.UnsignedZeroChartApproximationEndpoint FedererTests.RectifiableZeroExtensionEndpointExamples Federer.CompactEmptyInteriorRectifiableExample Federer.CurrentFlatNeighbourhoodRetract Federer.EuclideanRetractSeparation Federer.FlatCurrentNeighbourhoodRetractSeparability Federer.LipschitzRetractCompactNeighbourhood Federer.MetricImageCountableApproximation Federer.RectifiableNeighbourhoodRetract Federer.RectifiableCurrentImages FedererTests.RectifiableCurrentImageEndpointExamples Federer.ReciprocalSineComponentIntegralObstruction Federer.ReciprocalSineOriginalComponentCounterexample Federer.SubmanifoldCurrents FedererTests.GaussGreenLocalEndpointExamples Federer.GeneratedGroupFiniteWords Federer.GeneratedSpanFiniteSums Federer.PolyhedralGeometry FedererTests.PolyhedralGeometryEndpointExamples FedererTests.HodgeCurrentEndpointExamples FedererTests.LieProductEndpointExamples Federer.CurrentSlicesUP Federer.CurrentSliceCompletion
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) FedererTests.EllipticNotationExamples
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SobolevTaylorBound
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticScalarWeakLimit
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EssentialKernelOperatorConvolution Federer.EssentialKernelPolarEstimate Federer.EssentialKernelDifferentiation
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticDivergenceRepresentation Federer.EllipticGardingInequality Federer.EllipticGardingKernelSuprema Federer.EllipticGlobalFreeze Federer.EllipticHomogeneousExtendedBound Federer.EllipticPartialDiagonalEnergy Federer.EllipticPartialEnergyLinearity Federer.EllipticVariableCounterexample Federer.EllipticWeakEstimate
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.HarmonicDerivativeAnalytic
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticDistributionRegularity
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.HomogeneousTruncatedConvolution Federer.TruncatedKernelPartialScaled Federer.KernelDerivativeMeanZero Federer.MeanZeroKernelFinal Federer.HomogeneousSingularDerivative Federer.CriticalKernelDerivative Federer.EssentialKernelHolderClass
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.RadialHolderExtensionTheorem Federer.RadialHolderExtensionInner
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticLegendreSufficiency
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SphereIntegralKernel Federer.SphereIntegralHomogeneous Federer.SphereIntegralFinite
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.Federer5214 Federer.ClassOneWeakHarmonic Federer.HarmonicGradientHolderHom
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.LaplacianRadialPower Federer.LaplacianRadialIterated Federer.LaplacianConvolutionPower Federer.LaplacianProjectionDual Federer.LaplacianLogShift Federer.LaplacianJohnFormulae
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticKernelH
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.UniformKernelBound
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticIntegrationByParts Federer.EllipticKernelTrace Federer.EllipticSolutionLaws
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.EllipticConvolutionSolution Federer.EllipticSolutionScaling Federer.EllipticSolutionLogarithm Federer.EllipticSolutionDimensionOne
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.Federer5213
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.Federer5214Unconditional
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.Federer5215Final
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.Federer5215Quantitative
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CentralProjection Federer.ProjectionNullImageCentral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CubicalRetractionLipschitz Federer.CubicalRetractionDifferential Federer.CubicalRetractionChambers Federer.CubicalSkeletonStrata
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.BoundaryRectifiabilityTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.AdmissibleDeformationEndpoints Federer.CurrentDilation
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatBoxRigidityAffineInteger
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CubicalProjectionNull Federer.CubicalRetractionIntegral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CubicalSkeletonCurrentSpan Federer.CubicalSkeletonCurrentPoint
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IntegralClosureTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.DeformationTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IntegralIsoperimetricClosure Federer.BoundaryRectifiabilityUnconditional Federer.IntegralClosureUnconditional
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.DeformationTheoremPolyhedral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.PolyhedralStraighteningTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IntegralGeometricNullVariation
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainApproximationTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NormalMassPolyhedralTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatCompactnessCorollary
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainLocalisationSupplement
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IndecomposableCurrentDecomposition
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IndecomposableCurveTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IndecomposableSubmanifoldTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.MapSliceFormLimit
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.MapSliceMeasureBound
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.MapSliceSmoothContraction
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.MapSliceSmoothLimit
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.MapSliceSupport
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.MapSliceLocalFlat
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuPolyhedral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuRetract
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuRepresentative
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuMassApprox
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuNormalMass
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesIntegral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesFlat
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesMassSubset
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuSublevelLimit
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuBoundaryApprox
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesMassIntegral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuWeakVariation
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesVariationEndpoint
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesImageContraction
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuVariationSupport
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuMeasurableSplits
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesFlatEndpoint
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesImageSlice
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SlicePropertiesDegreeCurrents
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceTopDirac Federer.SliceTopScalarDensity
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceIteratedProduct
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceTimeAffineEstimate
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceManifoldChartAgreement Federer.SliceManifoldTarget
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceScalarLipschitzBoundary
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceIntegralClasses
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceHolderTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CurrentCylinderIntegral Federer.CurrentCylinderSliceRepresentation Federer.CurrentCylinderZeroSection
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CurrentConeRadialIntegralEndpoint Federer.CurrentConeIntegralCriterion Federer.CurrentConeRadialExtension
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CurrentTangentConeSupport Federer.CurrentTangentCylinder Federer.CurrentTangentFullLimit Federer.CurrentTangentProperDifferentiable Federer.CurrentTangentGoodScales Federer.CurrentTangentLimitGermTransfer
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CurrentIntersectionLinearity Federer.CurrentIntersectionSwapEndpoint Federer.CurrentIntersectionTranslation Federer.CurrentIntersectionBoundaryLaw Federer.CurrentIntersectionBoundaryExistence Federer.CurrentIntersectionSmoothForm Federer.CurrentKroneckerIntegrality Federer.CurrentKroneckerIntersectionTotal
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphMorreyWeakConsequences Federer.SubgraphMorreyOneDimensionalTheorem Federer.SubgraphCriticalExample
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.AnalyticCurrentTangentCone
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.HolomorphicCurrentTangentCone
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceIntegralTimeIntegral Federer.SliceTransverseTheorem Federer.SliceTransverseZero Federer.SliceTransverseIntegralCutOpen Federer.SliceTransverseIntegralCutZeroOpen
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuSupportEqual
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuSliceLimit
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.FlatChainsModNuSliceMassIntegral
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceGraphCurrents
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceRectifiableContractionBaire
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceRectifiableZetaThree
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SliceRectifiableTwoEndpoint
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NormalTopBoundary
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NormalTopDensityEndpoint
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphCurrentDetermined Federer.SubgraphMassDerivative Federer.SubgraphGraphLebesgueAction
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphHeightMultiplier Federer.SubgraphLowerVariationEqualities Federer.SubgraphVerticalVariationEquality Federer.SubgraphMixedVariationEquality
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphHeightSignedEndpoint Federer.SubgraphHeightCoarea
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.IndecomposableTopTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NuMassPushInverse Federer.NuRepresentativeHausdorffTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NuDeformationTheorem
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NuDeformationIntegralGeometricScaled
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NuClosureCompactness Federer.NuClosureConsequences
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.NuApproximationTheorem Federer.NuRepresentativeOddOpen Federer.NuSubmanifoldOddConstancy
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.AnalyticChainCompactGeneration
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.HolomorphicChainLocalDecomposition Federer.HolomorphicChainPositiveAddition Federer.HolomorphicVarietyCurrent
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphCoreRelativeIsoperimetric
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphCorePerimeterCover
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.CurrentTangentTheoremLocallyFlat Federer.CurrentTangentZeroDensity
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.GaussGreenCharacteristicDegreeTransport
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) Federer.SubgraphCoreCoareaTailFromVariation
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) FedererTests.AreaIntegrandExamples
	@echo "Kernel check passed."

audit: all
	umask $(BUILD_UMASK); cd "$(BUILD_DIR)" && $(COQC) -w $(WARNINGS) $(LOADPATH) tests/Assumptions.v > "$(CURDIR)/docs/assumptions.log" 2>&1
	@umask $(BUILD_UMASK); cat docs/assumptions.log

doc: all
	umask $(BUILD_UMASK); rm -rf "$(BUILD_DIR)/html"
	umask $(BUILD_UMASK); $(MAKE) -C "$(BUILD_DIR)" -f Makefile.coq html COQDOCFLAGS='$(DOCFLAGS)'
	umask $(BUILD_UMASK); python3 -B tools/coqdoc_index.py
