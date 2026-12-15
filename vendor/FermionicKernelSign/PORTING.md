# FermionicKernelSign import

[tripp-smith/gecp-kernel-structure](https://github.com/tripp-smith/gecp-kernel-structure/tree/6b78379bea00b9f16dba2b9a2c532d5f728542c3), Apache-2.0, release `v1.2.0`, upstream Lean `v4.33.0`.

Fixer is GPT-6.2 Sol medium. The [compatibility patch](compatibility.patch) contains two source changes.

`GECPKernelStructure/Matrix/CauchyBinet.lean` adapts the tie-break subproof to the current Tuple.IsStable formulation on weak inequalities. Injectivity of the strictly monotone tuple makes the tied indices equal. No declaration hypotheses or conclusions changed.
`GECPKernelStructure/Fermionic/ExponentialTotalPositivity.lean` uses the current Nat.strong_induction_on case name and explicitly simplifies Finsupp.single in the polynomial coefficient calculation. Retained source licences and notices: `LICENSE`, `PROVIDER_NOTICES.md`, `CITATION.cff`.

For the dimensionless kernel K(t,ω)=exp(−tω)/(1+exp(−ω)), strictly increasing real time and frequency tuples give strict sign (−1)^(n choose 2) for every n×n sampled matrix determinant. Independently, the absolute spectral-weighted integral error is bounded by ε times the L¹ norm of the real integrable weight if the kernel error is bounded by ε almost everywhere. The latter assertion takes the error bound as a premise. Numerical approximation rates, pivot-specific computational certificates and analytic continuation lie outside the selection. Human scientific review pending.
