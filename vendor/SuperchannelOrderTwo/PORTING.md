# SuperchannelOrderTwo

https://github.com/vimohr/superchannel-amortization/tree/9d6cfe0792e13e38967901812fc72d63e897ca18, release v1.0.1. Original module paths use the artifact/lean/ prefix.

## Narrow order-two selection

vimohr/superchannel-amortization v1.0.1 at 9d6cfe0792e13e38967901812fc72d63e897ca18, root MIT. Pinned RIGHTS.txt explicitly covers project proof source/import closure, including shared OpenQ and critic contributions; keep LICENSE, RIGHTS.txt, PROVENANCE.md, original headers and joint GPT-6.1-Sol/Claude Opus5.5 provenance. External Mathlib/Lean retain their own terms. No restrictive project-file exception found in RIGHTS scope.

Minimal closure of 35 modules. The admission-time closure list (superchannel-order-two-closure.json) is not vendored; the 35 modules are those under OpenQ/ here. All compiled and separate named axiom queries exit 0 for StabilizedProofOrderTwo.regular_alpha2 and main_at_two, only propext/Classical.choice/Quot.sound. Target source file unchanged. Do not import the failing general-alpha AlphaChain or claim referenceStabilized_collapse for the full interval.

Actual local API fixer GPT-6.1 Sol medium. Five changed dependency files (full diff in [atlas-v4.37.patch](atlas-v4.37.patch)):
- GeneralCircuit: identity ring hom argument required by current MultilinearMap.
- ProofSpectral: remove two redundant tactics after modern congr closes real diagonal Hermitian goal.
- ProofKnown: explicit Log.Base import for Real.logb.
- StabilizedProofComb: local classical decidable equality for finite contraction proof.
- RegularCombAlgebra: explicit Matrix.mul_apply avoids changed name resolution.

Scope: alpha=2 only on actual PhysicalSuperchannel carriers, inserted reference-stabilized ordinary and amortized geometric Renyi divergences. main_at_two covers positive finite a,b,c,d and unsupported comb pairs through EReal. regular_alpha2 additionally assumes comb support inclusion, has a common real value and attains the ordinary supremum at inserted-reference dimension c*a*b, characterized by the tester pairing least upper bound. Keep the independent external channel reference convention exactly as source definitions specify. No full-order interval assertion or scientific human approval claimed.
