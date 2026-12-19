import LandauDamping.Gevrey.BootstrapContinuity.Energy
import LandauDamping.Gevrey.BootstrapContinuity.Density

/-!
# Continuity and monotonicity of the bootstrap quantities (P14, Part 4)

Thin re-export shell. It declares nothing; the mathematics is in the two submodules, and they are
split for a reason that is part of the packet's content rather than a line-count accident.

* `BootstrapContinuity/Energy.lean` — `lem:P14-pointwise-cont`, `cor:P14-g-cont`,
  `cor:P14-Ener-cont` and the nondecreasing clause of `def:P14-quantities` for `Ener_ε`. This
  half **needs a bridge**: `Ener_ε`'s coefficient family is an abstract input with no function
  space attached, so continuity of the summand is conditional on the `X_*`-domination hypothesis
  `hdiff` (register entry `D-4`), which the packet's bridge lemma supplies.
* `BootstrapContinuity/Density.lean` — `cor:P14-Rho-cont`, `lem:P14-integral-cont` and the
  nondecreasing clause of `def:P14-quantities` for `Rho_ε`. This half needs **no** bridge: with
  measurability and finiteness of the time-density in hand, continuity of `Rho_ε` is absolute
  continuity of the Lebesgue integral in its domain of integration, and nothing about the
  coefficient family enters. That is the packet's finding (III), and keeping the two halves in
  separate modules — with no `X_*` import anywhere in the density file — is what makes it
  structural rather than a claim in a docstring.

Per `CONTRIBUTING.md`'s re-export-shell rule this shell has no module page; the two submodules
carry theirs.
-/
