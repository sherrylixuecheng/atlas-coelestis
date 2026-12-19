# GR-10.3 · GravityInLean

[Upstream](https://github.com/flujo-app/gravity-in-lean), Apache-2.0, author tag `paper-1-numbers`, commit `3b816ead3db8356b670d27c81983aa645b386c39`. The annotated tag identifies the paper draft. The selected files are unchanged from the earlier commit printed in that draft, as checked by the upstream comparison. The tag is not a GitHub Release.

The seven files in the `GravityInLean/` directory are copied unchanged. [Birkhoff.lean](https://github.com/flujo-app/gravity-in-lean/blob/3b816ead3db8356b670d27c81983aa645b386c39/GravityInLean/Birkhoff.lean) proves Ricci flatness iff the Schwarzschild radial coefficient and a time-dependent rescaling of the clock coefficient in the specified diagonal spherical areal chart. The chart and regularity are assumptions. No general spherical-symmetry chart construction is included in this claim. The broader coordinate-independent endpoint was not selected. Human scientific review remains pending.

The selected closure builds on the Atlas toolchain; `birkhoff` and the Schwarzschild witness use only propext, Classical.choice and Quot.sound. No source edits.
