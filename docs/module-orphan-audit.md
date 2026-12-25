# Uncatalogued proof-module audit

This checklist records local proof modules that currently have no exact `module`, `draft_modules`, or declaration anchor in the catalogue. It is an administrative follow-up list only. It does not infer ownership, create theory records, remove Lean files, or change scientific status.

The inventory was generated on 2026-12-23 with `python3.11 scripts/audit_module_mapping.py --json` from the current checkout. Every item below is **awaiting registration or internal archiving** until an owner, scope, and catalogue placement are reviewed.

Current inventory: **125 modules** without a catalogue anchor, out of **1913** local proof files.

Update of 2026-12-25 (by hand, not a regeneration): three uncatalogued modules were added to the root files `Coelestis.lean`, `CoelestisStatements.lean` and `CoelestisTest.lean`, and are listed below as rooted but uncatalogued. `CriticalPhenomena/FSSGaussianDominationInfrared.lean` was removed; its two theorems moved into `CriticalPhenomena/FSSConditionalInfrared.lean` as CP-39.3 and CP-39.4. The counts above are those of 2026-12-23. A rerun of `scripts/audit_module_mapping.py --json` on 2026-12-25 reports 282 modules without an anchor out of 2033 local proof files; the other additions are not yet reflected here.

## AMOPhysics

- `Coelestis/AMOPhysics/StirapUniformSweep.lean` — awaiting registration or archiving

## Astrophysics

- `Coelestis/Astrophysics/BondiPolytropicSonicSlope.lean` — awaiting registration or archiving
- `Coelestis/Astrophysics/BondiSonicSlope.lean` — awaiting registration or archiving

## ChemicalEngineering

- `Coelestis/ChemicalEngineering/GraetzModalLimit.lean` — rooted 2026-12-25, awaiting registration or archiving. Downstream Graetz limit for a countable mode expansion: wall gradient of a separated mode from its mixing-cup average, and limiting Nusselt number λ₀²/2 from the slowest simple mode under absolutely summable amplitudes (`graetz_mode_flux`, `graetz_tail_zero`, `graetz_nusselt_limit`); spectrum, completeness and the value of λ₀ are not derived. Sibling of the CE-10 modules (`GraetzSolutionAssembly` and its components); formerly a CE-10 `draft_modules` entry.
- `Coelestis/ChemicalEngineering/GraetzParentScopeClosed.lean` — awaiting registration or archiving

## ClassicalDynamics

- `Coelestis/ClassicalDynamics/LJClusterBudget.lean` — awaiting registration or archiving

## ClassicalMechanics

- `Coelestis/ClassicalMechanics/MoserDarbouxAssembly.lean` — awaiting registration or archiving
- `Coelestis/ClassicalMechanics/MoserRadialPrimitive.lean` — awaiting registration or archiving
- `Coelestis/ClassicalMechanics/MoserVelocityCancellation.lean` — awaiting registration or archiving

## CondensedMatter

- `Coelestis/CondensedMatter/HaldaneTwoValleyHalfFlux.lean` — awaiting registration or archiving
- `Coelestis/CondensedMatter/IsingMajoranaFactorization.lean` — awaiting registration or archiving
- `Coelestis/CondensedMatter/IsingOccupationBasis.lean` — awaiting registration or archiving
- `Coelestis/CondensedMatter/LiebMattisPairedReference.lean` — rooted 2026-12-25, awaiting registration or archiving. Highest-weight Marshall reference state built from disjoint singlets plus up excess spins: Marshall-nonnegative, with the excess-spin magnetization, and killed by total raising, without exchange-graph assumptions (`lieb_mattis_paired_*`). Sibling of the CD-22 component modules collected by `LiebMattisAssembly` (for example `LiebMattisSpinSReference`); formerly a CD-22 `draft_modules` entry.
- `Coelestis/CondensedMatter/LiebMattisUnequalTrimer.lean` — rooted 2026-12-25, awaiting registration or archiving. Lieb–Mattis ordering for the open spin-half trimer with arbitrary positive unequal bonds: exact ground energy for any positive bond strengths, by completing a square at the largest weighted-path-Laplacian eigenvalue a+b+√(a²−ab+b²), and total spin one half for every ground state (`unequal_trimer_ground_spin_half`). Imports `LiebMattisTrimer` (CD-52, equal-exchange trimer); sibling of the CD-22 and CD-52 modules; formerly a CD-22 `draft_modules` entry.
- `Coelestis/CondensedMatter/OneHoleConnectedGroundState.lean` — awaiting registration or archiving

## ContinuumMechanics

- `Coelestis/ContinuumMechanics/KolmogorovInertialLimit.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/KolmogorovIsotropicTensor.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/KolmogorovLongitudinal.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/KolmogorovStructureGradient.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/KolmogorovTrace.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/MaterialJacobian.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/StokesCartesianMomentum.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/StokesSphereParent.lean` — awaiting registration or archiving
- `Coelestis/ContinuumMechanics/VortexLinePushforward.lean` — awaiting registration or archiving

## Correlation

- `Coelestis/Correlation/MatrixRayleigh.lean` — awaiting registration or archiving

## CriticalPhenomena

- `Coelestis/CriticalPhenomena/FSSFiniteVolumeAssembly.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/FSSGaussianDominationInfrared.lean` — removed 2026-12-25; merged into `CriticalPhenomena/FSSConditionalInfrared.lean` (CP-39), where its two theorems are CP-39.3 (`fssTorusGibbs_bondSecondMoment_le`) and CP-39.4 (`fssTorusGibbs_modeSecondMoment_le`). No longer an open item.
- `Coelestis/CriticalPhenomena/GHSInteraction.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/GHSMomentCone.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/GHSUrsellBridge.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingCurrentReachability.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingFiniteTransferSpectrum.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingFiniteWidthDispersionBridge.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingOnsagerAssembly.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingParitySector.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingSpectralPressureBridge.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingTransferSpectralFoundation.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingTransferTracePowerSimilarity.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingTransferTraceSimilarity.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/IsingWidthTwoSpectralAssembly.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/LeeYangAsano.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/LeeYangTree.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/PlanarXYModel.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/ThreeSpinGHS.lean` — awaiting registration or archiving
- `Coelestis/CriticalPhenomena/TriangleIsingGHS.lean` — awaiting registration or archiving

## DefectsDiffusion

- `Coelestis/DefectsDiffusion/FisherWallRamp.lean` — awaiting registration or archiving

## Elasticity

- `Coelestis/Elasticity/EdgeAiryStress.lean` — awaiting registration or archiving
- `Coelestis/Elasticity/EdgeDislocationHookeStress.lean` — awaiting registration or archiving
- `Coelestis/Elasticity/KelvinKernelDerivative.lean` — awaiting registration or archiving
- `Coelestis/Elasticity/KelvinNavierResidual.lean` — awaiting registration or archiving
- `Coelestis/Elasticity/PeierlsLorentzianFourier.lean` — awaiting registration or archiving
- `Coelestis/Elasticity/PeierlsSamplingStress.lean` — awaiting registration or archiving

## Electromagnetism

- `Coelestis/Electromagnetism/LorentzReciprocityAssembly.lean` — awaiting registration or archiving

## GeneralRelativity

- `Coelestis/GeneralRelativity/ChartCalculus.lean` — awaiting registration or archiving
- `Coelestis/GeneralRelativity/NullCutAreaRigidity.lean` — awaiting registration or archiving

## ManyBody

- `Coelestis/ManyBody/FermionicCARCanonical.lean` — awaiting registration or archiving

## MaterialsResponse

- `Coelestis/MaterialsResponse/PlanckPhotonTailDerivative.lean` — awaiting registration or archiving
- `Coelestis/MaterialsResponse/PlanckPhotonTailFTC.lean` — awaiting registration or archiving
- `Coelestis/MaterialsResponse/PlanckPhotonTailIntervalRepresentation.lean` — awaiting registration or archiving
- `Coelestis/MaterialsResponse/ShockleyQueisserFluxDiodeBridge.lean` — awaiting registration or archiving
- `Coelestis/MaterialsResponse/ShockleyQueisserParentAssembly.lean` — awaiting registration or archiving

## Nonequilibrium

- `Coelestis/Nonequilibrium/BoundedCoboundaryBirkhoff.lean` — awaiting registration or archiving
- `Coelestis/Nonequilibrium/CramerChernoffProduct.lean` — awaiting registration or archiving
- `Coelestis/Nonequilibrium/CramerTiltedLower.lean` — awaiting registration or archiving
- `Coelestis/Nonequilibrium/TURRatioFromCrossBound.lean` — awaiting registration or archiving
- `Coelestis/Nonequilibrium/ThermodynamicUncertaintyAssembly.lean` — awaiting registration or archiving

## ParticlePhysics

- `Coelestis/ParticlePhysics/ChiralGaussianScopeClosed.lean` — awaiting registration or archiving
- `Coelestis/ParticlePhysics/PionWeylTrace.lean` — awaiting registration or archiving

## Plasma

- `Coelestis/Plasma/LorentzianVolterraDecayAssembly.lean` — awaiting registration or archiving
- `Coelestis/Plasma/MHDVirialExhaustion.lean` — awaiting registration or archiving

## QuantumFieldTheory

- `Coelestis/QuantumFieldTheory/CasimirRegulatedTransverseMode.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/GaugeOrbitBRSTParentAssembly.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/KallenLehmannAssembly.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/KallenLehmannFiniteShellBridge.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/KallenLehmannShellPoleAssembly.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/MasslessPoleWeightBridge.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/PlatePolarizationModes.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/QEDPauliVillarsCharge.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/QEDPauliVillarsWard.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/QEDPolarizationTransverseReduction.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/QEDSpacelikeLoopAssembly.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/QEDSpacelikeWick.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/QEDVacuumPolarizationBeta.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/RootedTreeBRSTBridge.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/ScalarBubbleFourDimensionalBridge.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/ScalarBubbleThresholdDichotomy.lean` — awaiting registration or archiving
- `Coelestis/QuantumFieldTheory/WilsonLocalElitzur.lean` — awaiting registration or archiving

## QuantumInformation

- `Coelestis/QuantumInformation/FiniteRankRowAdd.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/FiniteRankRowAddSequence.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/HolevoBornTrace.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/HolevoFinitePOVM.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/HolevoSingularMeasurement.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/OddPauliMubObstruction.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerBinaryElimination.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerBinaryPivot.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerCanonicalGateBound.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerCanonicalPlanAssembly.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerCanonicalRank.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerCanonicalRankTermination.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerCanonicalSynthesis.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerDisjointSupportSynthesis.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerMultiPivotAssembly.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerMultiPivotCostBound.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerMultiPivotExistence.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerPivotCapacity.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerPivotColumnElimination.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerPivotColumnLoop.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerPivotPreservation.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerPivotUnitary.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerRowAddInvolution.lean` — awaiting registration or archiving
- `Coelestis/QuantumInformation/StabilizerRowEchelonSynthesis.lean` — awaiting registration or archiving

## RateTheory

- `Coelestis/RateTheory/SmoluchowskiRate.lean` — awaiting registration or archiving

## SoftMatter

- `Coelestis/SoftMatter/FrankOrthogonalClassification.lean` — awaiting registration or archiving
- `Coelestis/SoftMatter/PhantomProjectedShear.lean` — awaiting registration or archiving
- `Coelestis/SoftMatter/PhantomRubberModes.lean` — awaiting registration or archiving
- `Coelestis/SoftMatter/ReptationScalingAssembly.lean` — awaiting registration or archiving

## Spectroscopy

- `Coelestis/Spectroscopy/KuboCovarianceIntegrability.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboDipoleCorrelation.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboFiniteWindowIntegrability.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboFiniteWindowSpectralBridge.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboGaussianEnvelopeL1.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboParentAssembly.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboRelaxationLineShape.lean` — awaiting registration or archiving
- `Coelestis/Spectroscopy/KuboWienerKhintchineLimit.lean` — awaiting registration or archiving

## Surface

- `Coelestis/Surface/WulffRectangularWidth.lean` — awaiting registration or archiving

## Thermodynamics

- `Coelestis/Thermodynamics/CoolingJointBoundCorollary.lean` — awaiting registration or archiving
- `Coelestis/Thermodynamics/CoolingParentResourceAssembly.lean` — awaiting registration or archiving
- `Coelestis/Thermodynamics/CoolingResourceAssembly.lean` — awaiting registration or archiving
