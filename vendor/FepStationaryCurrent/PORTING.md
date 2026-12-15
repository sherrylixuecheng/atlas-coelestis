# Stationary probability currents and circulating steady state in finite rate models

[FEP_Formal v2.1.0](https://github.com/ActiveInferenceInstitute/fep_formal/tree/96bf714d91c088e79b9dea54af0f9151f70de64f), upstream Lean v4.35.0. Copyright (c) 2026 Daniel Ari Friedman. Maintained by the Active Inference Institute. The selected software files are adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original licence and citation metadata are retained.

- [FepSketches/finite_probability.lean](https://github.com/ActiveInferenceInstitute/fep_formal/blob/96bf714d91c088e79b9dea54af0f9151f70de64f/lean/FepSketches/finite_probability.lean)
- [FepSketches/continuous_time_markov.lean](https://github.com/ActiveInferenceInstitute/fep_formal/blob/96bf714d91c088e79b9dea54af0f9151f70de64f/lean/FepSketches/continuous_time_markov.lean)
- [FepSketches/helmholtz_ao_ness.lean](https://github.com/ActiveInferenceInstitute/fep_formal/blob/96bf714d91c088e79b9dea54af0f9151f70de64f/lean/FepSketches/helmholtz_ao_ness.lean)

The finite-probability module is unchanged. The continuous-time module was reduced to the rate-generator contract, edge currents and the explicit three-cycle. The Ao module retains the rate decomposition and current results, with an explicit Mathlib logarithm import in place of the independent geometric-mechanics re-export. The selected declarations retain the original hypotheses, conclusions and proof terms. The [source patch](source.patch) records the full changes. The three-module selection compiled with the pinned Atlas toolchain and the three named theorems passed the standard-axiom audit.

For finite rate generators, a full-support law gives an exact edge-current expression in terms of its law-weighted circulation component. For every stationary law, the current has zero divergence at each node. The uniform law on an explicitly oriented three-cycle is stationary with nonzero circulation. The identities are for finite continuous-time Markov rate matrices. They do not construct a continuum diffusion, prove a continuum Helmholtz–Ao decomposition, or establish an empirical free-energy principle. Human scientific review pending.
