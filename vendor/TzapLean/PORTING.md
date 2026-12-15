# TzapLean import

[qqq-wisc/tzap](https://github.com/qqq-wisc/tzap/tree/1a0552cb78ed9fb991f96760eef64e37583a7be8), Apache-2.0, release `v0.9.0`, upstream Lean `v4.33.1`.

Selected source files `lean/TzapLean/Circuit.lean`, `lean/TzapLean/Semantics.lean` are copied byte for byte. Retained licence and attribution files: LICENSE.

The input is a family of finite complex matrices over bit-string basis states, indexed by the classical memory. Reset sums two Kraus conjugations. Measurement overwrites a valid classical bit and discards the outcome when the classical index is out of range. Both steps preserve the sum of block traces for arbitrary input matrices. This selection formalizes the explicit circuit memory update. It does not establish full compiler correctness, positivity, or complete positivity of a general instrument.

The selected modules compiled with the Atlas Lean 4.37.0-rc2 toolchain. The indexed declarations use only standard Lean axioms in the local audit. Human scientific review is pending.
