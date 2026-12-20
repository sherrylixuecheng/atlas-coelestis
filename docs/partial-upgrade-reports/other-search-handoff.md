# Other-direction partial-upgrade search handoff

Date: 2026-12-18

The requested search covered QuantumInformation (46), GeneralRelativity (35),
Elasticity (52), and MaterialsResponse (54). No clean candidate was available
for an isolated upgrade. Each direction has concurrent untracked or modified
proof and test files in the working tree, and each catalogue file is already
modified.

- QuantumInformation has an active stabilizer synthesis chain, including
  `StabilizerTableauSynthesis`, `StabilizerBinaryPivot`, and
  `StabilizerPivotColumnElimination`, alongside the QI-125 catalogue change.
- GeneralRelativity has active Lovelock and null-cut assembly files, including
  `LovelockRestrictedAssembly` and `NullCutAreaAssembly`, alongside the GR-14,
  GR-15, and GR-27 catalogue changes.
- Elasticity has an active Eshelby ellipsoid finite-model chain, including
  `EshelbyEllipsoidParentFiniteModel` and `EshelbyEllipsoidFiniteModelAssembly`,
  alongside the EA-14 catalogue change.
- MaterialsResponse has an active Shockley–Queisser and Planck-tail chain,
  including `ShockleyQueisserRestrictedAssembly` and `PlanckPhotonTailFTC`,
  alongside the MR-15 catalogue change.

Because these files are not cleanly attributable to this task, no theorem,
catalogue entry, proof queue, import, or generated snapshot was changed here.
The next pass should select one of the chains after its owning session has
finished and then verify the smallest finite or conditional assembly.
