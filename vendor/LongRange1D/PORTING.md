# LongRange1D selected port

Upstream: https://github.com/MatteoScandi/long-range-1d
Release: v1.0.2, commit 17a873f204ee8987b8b9e042aae150b35f22ae66. MIT license retained.
Selection: Publication.theorem3, explicit dyadic qubit imaginary-time norm divergence and lower bound. Only its 13-module closure is included; not the whole release.

Module paths under upstream Proofs/ are placed directly at this library root; Paper/ paths are retained. This is a source-root layout change only.

Compatibility edits (GPT-6.1 Sol medium):
- Thm1/Dominate.lean line 204: remove redundant `tauto` after `simp`, which closes the goal in Atlas Mathlib.
- Thm2/QuasiExp.lean line 66: replace ambiguous `Ioc_subset_Ioi_self.eventuallyLE` with `(ae_of_all _ fun x hx => hx.1)`; proves the same set inclusion explicitly.

Target toolchain: Atlas leanprover/lean4:v4.37.0-rc2. See build/admission-prep/next-b/longrange-verify/ for live validation logs. Human scientific review pending.
