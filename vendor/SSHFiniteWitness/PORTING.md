### SS-14 · SSHFiniteWitness

[ssh-entanglement-asymmetry](https://github.com/Wright-Yu/ssh-entanglement-asymmetry/tree/d9fcc7e5ab6f33a2942803117cf22170c8e0063d), MIT, release `v0.2.1`.

The source describes compilation with Lean 4.11 and ships no toolchain pin. Upstream README credits DeepSeek Harness (deepseek-flash). In `SshVerification.lean`, replace all `native_decide` calls with kernel `decide`, restore the removed `List.get!` helper via current `xs[i]!` syntax, and raise the recursion limit and disable the heartbeat limit for kernel reduction of the finite certificates. The scientific statements and input data are unchanged. Fixer credited to GPT-6.1 Sol medium.

Two finite exact instances. The explicitly specified open nine-site SSH Hamiltonian with alternating integer hopping magnitudes 3 and 7 annihilates the supplied nonzero vector, supported on the odd sites. For a five-site product state with local amplitudes 3/5 and 4/5, all 25 two-point Jordan–Wigner expectations and all 5 one-point expectations match the specified rational formulas with integer normalization 25^5. Time evolution, entanglement asymmetry dynamics, arbitrary-chain classification, topological invariants and the thermodynamic limit are outside this selection. Human scientific review pending.

Pinned upstream sources:

- [`formal/lean/SshVerification.lean`](https://github.com/Wright-Yu/ssh-entanglement-asymmetry/blob/d9fcc7e5ab6f33a2942803117cf22170c8e0063d/formal/lean/SshVerification.lean)
