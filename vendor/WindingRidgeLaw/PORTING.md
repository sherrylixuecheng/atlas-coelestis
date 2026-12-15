# winding-metastability

[math-v2.0.2 at e7fc9f08bdc38e39356c507b7872dd2b352dac31](https://github.com/cvaldepenas/winding-metastability/tree/e7fc9f08bdc38e39356c507b7872dd2b352dac31). Upstream Lean `v4.32.0-rc1`. MIT proof code.

Setting: N cosine bonds with angles dᵢ ∈ (−π, π) summing to the winding 2πk (k a natural number), stiffness κ > 0, and a bond i⋆ of maximal |dᵢ|, with m = |d_{i⋆}|. Conclusion: the energy κ Σᵢ(1 − cos dᵢ) is at least κ[(1 − cos m) + (N − 1)(1 − cos((2πk − m)/(N − 1)))] when N ≥ 3 and the residual mean (2πk − m)/(N − 1) lies in [0, 3/4] (CD-36.1). For unit winding k = 1 and N ≥ 10 the residual-mean condition holds automatically, giving the same bound with 2π in place of 2πk (CD-36.2). The bound is static: no dynamics, barrier crossing or persistence times are derived. Human scientific review pending.

MIT applies to the Lean source under LICENSE-CODE and the pinned README’s allocation of terms. LICENSE covers the documents. CITATION.cff preserves source attribution. The proof port replaces the old Mathlib sine-bound call with the current one and weakens the resulting cubic bound using positivity. Definitions and statements are unchanged. Local proof port by GPT-6.2 Sol medium.

- `RidgeLaw.lean` from [`formal-framework/lean/RidgeLaw.lean`](https://github.com/cvaldepenas/winding-metastability/blob/e7fc9f08bdc38e39356c507b7872dd2b352dac31/formal-framework/lean/RidgeLaw.lean)
- [Pinned licence allocation in README](https://github.com/cvaldepenas/winding-metastability/blob/e7fc9f08bdc38e39356c507b7872dd2b352dac31/README.md)
- [Exact source patch](PORT.patch)
