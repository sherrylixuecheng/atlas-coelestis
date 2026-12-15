# ArrowEncodedRing

The selected module comes from [arrow-of-time-lean v1.0](https://github.com/sajadcosmos/arrow-of-time-lean/tree/1196c29d8527caccb118095a081bda2109c1839f), licensed Apache-2.0. Upstream used Lean v4.28.0.

`ArrowOfTime.lean` keeps upstream lines 1–2542 through the proof of `ring_encoded_fluctuations`, then closes `Arrow` and `RingPart`. At upstream line 1976 the proof of `ift_second_moment` drops the trailing `; ring_nf` because `congr 2` already closes the goal on Atlas Mathlib. The edit changes no selected declaration statement. GPT-6.1 Sol medium made the source selection and compatibility edit.

The retained module compiled on Atlas Lean v4.37.0-rc2. The kernel axiom audits for `Arrow.ring_statistics` and `Arrow.ring_encoded_fluctuations` reported only `propext`, `Classical.choice` and `Quot.sound`.
