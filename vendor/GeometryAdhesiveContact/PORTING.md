# geometry-resolved-adhesive-contact

[Development commit 295ecdd44d85e5facd04bfe4585ef381a85ff0cc](https://github.com/renatosocodato/geometry-resolved-adhesive-contact/tree/295ecdd44d85e5facd04bfe4585ef381a85ff0cc). Upstream Lean `v4.32.0`. MIT proof code.

Setting: a circular profile of radius R > 0 and length L at height h, with gap g(t) = h + R cos t for t ∈ [0, π] and the prescribed contact potential V(g) = kg²/2 − w for g ≤ 0, −w(1 − (g/a)²)² for 0 < g < a (a > 0), and 0 for g ≥ a. Conclusion: minus the h-derivative of the energy 2RL ∫₀^π V(g(t)) dt equals an explicit closed form built from compression and adhesion primitives evaluated at the angles arccos(−h/R) and arccos((a − h)/R). The gap and constitutive law are inputs: no elastic-field solution, parameter calibration or experimental confirmation is claimed. Human scientific review pending.

The pinned README assigns MIT to Lean, Python and R code. Source author Renato Socodato is identified in the pinned README and CITATION.cff. The Contact module is retained at upstream file granularity for its local analysis and antiderivative lemmas. The port supplies a typed positivity proof for 2 in a calculus helper. Definitions and statements are unchanged. The original port’s exact model label is unconfirmed.

- `Contact.lean` from [`verification/lean/Contact.lean`](https://github.com/renatosocodato/geometry-resolved-adhesive-contact/blob/295ecdd44d85e5facd04bfe4585ef381a85ff0cc/verification/lean/Contact.lean)
- [Pinned licence allocation in README](https://github.com/renatosocodato/geometry-resolved-adhesive-contact/blob/295ecdd44d85e5facd04bfe4585ef381a85ff0cc/README.md)
- [Exact source patch](PORT.patch)
