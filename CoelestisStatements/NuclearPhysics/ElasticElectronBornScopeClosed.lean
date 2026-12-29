import CoelestisStatements.NuclearPhysics.ElasticElectronLabKinematics
import CoelestisStatements.NuclearPhysics.ElasticElectronCartesianPhaseSpace
import CoelestisStatements.NuclearPhysics.ElasticElectronSpinSum
import CoelestisStatements.NuclearPhysics.ElasticSpinHalfRosenbluthAssembly

/-!
# NP-21 · Laboratory elastic Born scattering candidate assembly

The preserved catalogue targets give recoil kinematics and the trace-based Mott and
Rosenbluth expressions. The additional targets supply the physical spin sums, the
conserved target tensor, the laboratory evaluation of the conventional incident flux,
and the Cartesian reduction and angular-integrated limit of the energy-box measure.

The model uses massless electrons, an initially stationary target, one-photon exchange,
and given form factors at the chosen transfer. This module gathers the declarations
for comparison without introducing new contracts.

Catalogue: NP-21. Assembly written by GPT-6.2 Sol medium.
-/
