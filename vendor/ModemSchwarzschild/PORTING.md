### GR-31 · ModemSchwarzschild

[The Exceptional Universe](https://github.com/modemuser/physics/tree/1bd79e3cd0acb384e4d51b016f0d5d5d17dfec57), Apache-2.0, upstream v4.35.0. Selected theorem extraction.

Selected from release v0.1. Extracted N_sq_schwarzschild with its upstream namespace and unchanged declaration and proof body. Replaced the original imports Mathlib and Physics.E8.Basic with the real-number module and the FieldSimp, Positivity and Ring tactic modules. The rest of the upstream file and its project dependencies are outside the selected closure. Extraction and import changes by GPT-6.2 Sol medium. Real nonnegative mass M and positive isotropic radius ρ. The formula uses R = ρ(1 + M/(2ρ))². The square of (1 − M/(2ρ))/(1 + M/(2ρ)) equals 1 − 2M/R. The declaration relates the supplied lapse expressions. The tensor coordinate transformation and the vacuum Einstein equations are outside its scope. Human scientific review pending.

- Selected · [SchwarzschildLapse.lean](https://github.com/modemuser/physics/blob/1bd79e3cd0acb384e4d51b016f0d5d5d17dfec57/src/lean/Physics/Gravity/TwoRulesGiveSchwarzschild.lean)
