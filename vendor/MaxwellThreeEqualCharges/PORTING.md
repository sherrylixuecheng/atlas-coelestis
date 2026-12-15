# MaxwellThreeEqualCharges import

[yooeonwoo/maxwell-three-equal-charges-lean](https://github.com/yooeonwoo/maxwell-three-equal-charges-lean/tree/7071d9b92fa329003551f1dbd4ad5365b55b8619), release `v1.0.0`, commit `7071d9b92fa329003551f1dbd4ad5365b55b8619`, Apache-2.0.

The upstream Solution.lean is placed under MaxwellThreeEqualCharges/Solution.lean with identical bytes to avoid a module-name collision with Crystallographic. In MaxwellThreeEqualCharges/EqualSignsH1.lean, expose Finsupp.single_apply in pack_coeff and use public polynomial coefficient-list and degree lemmas in pack_coeffList to accommodate Mathlib and module visibility changes. These two proof changes are credited to GPT-6.1 Sol medium. The selected theorem and both helper statements are unchanged.

Three pairwise distinct points in Euclidean three-space, real nonzero charges of equal absolute value, and nondegenerate Hessian of the inverse-distance potential at every off-source critical point. The theorem treats exactly three point charges of equal nonzero magnitude. Unequal magnitudes, larger charge configurations and degenerate equilibria are outside the bound. Human scientific review pending.
