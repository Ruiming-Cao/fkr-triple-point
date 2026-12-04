import Lake

open System Lake DSL

package fkr_triple_point where version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"@"c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target] lean_lib FKR where
  srcDir := "outputs"
  roots :=
  #[`TriplePoint, `TriplePointC, `TriplePointCActiveChemicalSlope, `TriplePointCAffineCommutation,
    `TriplePointCAllowedFamily, `TriplePointCAnchoredDefect, `TriplePointCAnchorPacket, `TriplePointCAugmentedRigidity,
    `TriplePointCBlowupBound, `TriplePointCBlowupScale, `TriplePointCBlowupSource, `TriplePointCCanonicalTangents,
    `TriplePointCChemicalVariance, `TriplePointCChordEntropy, `TriplePointCComparisonStrip, `TriplePointCConeArea,
    `TriplePointCConeGreen, `TriplePointCConfigurationBuild, `TriplePointCConnector, `TriplePointCCoreJacobian,
    `TriplePointCCriticalMixedTails, `TriplePointCCrossingKernel, `TriplePointCCurlAnchor, `TriplePointCCurvatureCost,
    `TriplePointCCurvatureDiagnostic, `TriplePointCDilationTransfer, `TriplePointCDyadicScales,
    `TriplePointCDyadicTangents, `TriplePointCEdgeFrame, `TriplePointCEntropyFlux, `TriplePointCFanCommutation,
    `TriplePointCFanCurvature, `TriplePointCFanEdgeTrace, `TriplePointCFanFluxPrimitive, `TriplePointCFanGreen,
    `TriplePointCFanOrder, `TriplePointCFanSensitivity, `TriplePointCFanSideSelection, `TriplePointCFanStrength,
    `TriplePointCFanWedgeAlgebra, `TriplePointCFibreRange, `TriplePointCFluxAtomWindow, `TriplePointCFourAtomFlux,
    `TriplePointCFourAtomLaminate, `TriplePointCFourthRoot, `TriplePointCFrozenRowFrame, `TriplePointCGeometry,
    `TriplePointCGlobalProfileGreen, `TriplePointCGraphEnergyTrace, `TriplePointCGraphTraceMoments,
    `TriplePointCHalfWedgeGreen, `TriplePointCHeatEntrance, `TriplePointCHotRowBudget, `TriplePointCIgnitionFloor,
    `TriplePointCIncomingIdentification, `TriplePointCIncomingSideReadout, `TriplePointCInnerCauchyJet,
    `TriplePointCLogisticMomentum, `TriplePointCMeasureBudget, `TriplePointCModel, `TriplePointCMomentCompactness,
    `TriplePointCObliqueLayer, `TriplePointContactTails, `TriplePointCOpenProblems67, `TriplePointCPhysicalGreen,
    `TriplePointCPlateauInverse, `TriplePointCPotentialCrossing, `TriplePointCPrimitiveMode, `TriplePointCProfile,
    `TriplePointCProfileLayers, `TriplePointCProfileValue, `TriplePointCProgressFan, `TriplePointCResonantCore,
    `TriplePointCRowMerger, `TriplePointCScaleCrossing, `TriplePointCScaleReadout, `TriplePointCSheetGap,
    `TriplePointCShockCauchy, `TriplePointCShockDirections, `TriplePointCShockPotentialSignal, `TriplePointCSoftMinCore,
    `TriplePointCSpatialTransfer, `TriplePointCSteadyBranchEntropy, `TriplePointCTangentContrast,
    `TriplePointCTangentFlux, `TriplePointCTemporalCone, `TriplePointCThinFiber, `TriplePointCThinPulseBalance,
    `TriplePointCThreeStateCoupling, `TriplePointCTiltedLaminate, `TriplePointCTransverseCorner,
    `TriplePointCTwoStateFlux, `TriplePointCWeakDefectCost, `TriplePointCWeakDiscontinuity, `TriplePointCWindowAnchor,
    `TriplePointCWindowMomentum, `TriplePointCWindowVariance, `TriplePointFluxControl, `TriplePointPhaseRigidity,
    `TriplePointShockGap,
    `TriplePointCIncomingSeparation,
    `TriplePointCLogisticScattering,
    `TriplePointCMiddleTransmission,
    `TriplePointCOuterTraceProjection,
    `TriplePointCOuterWing,
    `TriplePointCSteadyFrozenSpectrum,
    `TriplePointCSymmetricEntryThreshold]
