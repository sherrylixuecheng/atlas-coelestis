import CoelestisStatements.Thermodynamics.CoolingProtocolFamilyDivergence
import CoelestisStatements.Thermodynamics.CoolingCountableUnitary

/-!
# TH-35 · Masanes–Oppenheim quantitative third law (assembly)

Collects the existing results for the quantitative third law of Masanes and Oppenheim
(Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538, arXiv:1412.3828v4): the divergence of
bath bandwidth, cooling time, bath size and work for finite Gibbs cooling families
(`CoolingProtocolFamilyDivergence`), and the chain from the counting floor on the final excited
population of a d-level target with a degenerate ground space, through the final-temperature
bound, to the inverse-power time law of arXiv v4 eq. (14), for diagonal and coherent initial
states, unitary and Stinespring protocols, finite, cyclic, integer-ladder and real-line weight
registers, and baths with finitely or countably many levels (`CoolingDegenerateGroundFloor`
to `CoolingCountableUnitary`, imported through `CoolingCountableUnitary`).
The access laws (arXiv v4 eqs. (12)–(13)) are explicit hypotheses, as in the paper.
The imported modules state the assumptions and contain the arguments and tests.
Catalogue: TH-35 (TH-35.1–TH-35.57).
-/
