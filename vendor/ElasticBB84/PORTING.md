### QI-52 · ElasticBB84

[elastic-opaque-qkd](https://github.com/steve8323/elastic-opaque-qkd/tree/bc23206b4c22849a8e9630fe0a10cd3dd4967779), release `v4.0.1`, MIT, upstream v4.36.0. Unchanged files, no porting edits.

- `lean/VerifiedQKD/BB84Attack.lean` → `VerifiedQKD/BB84Attack.lean`
- `lean/VerifiedQKD/Quantum.lean` → `VerifiedQKD/Quantum.lean`
- `lean/VerifiedQKD/QSqrt2.lean` → `VerifiedQKD/QSqrt2.lean`
- `lean/VerifiedQKD/RatQ.lean` → `VerifiedQKD/RatQ.lean`

Each selected Lean file is byte-identical to the file at the pinned commit (checked 2026-12-15).

The four real BB84 states use exact rational square-root-of-two arithmetic. Bob measures in Alice’s preparation basis. Eve measures and resends in either the same or conjugate basis, giving bit error probabilities 0 and 1/2 respectively. Her uniform basis choice gives a sifted-bit error probability of 1/4 for each preparation. Only this single-bit attack model is selected. Human scientific review pending.
