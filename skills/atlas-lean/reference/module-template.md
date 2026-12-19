# Module template (three files, same relative path)

## `Coelestis/<Dir>/<File>.lean` (proof)
```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real   -- or the drafts this builds on
import Coelestis.<Dir>.<Draft>

/-!
# <Theory in words> (<catalogue id>)

Setting and assumptions: <every physical assumption, each an explicit hypothesis below>.
Version: <which version of the named theorem; others are separate entries>.
Proof sketch: <two or three lines>.
Not covered: <what the name might suggest but this file does not prove>.
Catalogue id: <XX-NN>. Written by <model label>.
-/

set_option autoImplicit false

namespace Coelestis.<Dir>

theorem headline_name (x : ℝ) (hPos : 0 < x) : ... := by
  ...

end Coelestis.<Dir>
```

## `CoelestisStatements/<Dir>/<File>.lean`
The same imports (statement-side drafts: `CoelestisStatements.<Dir>.<Draft>`), the same docstring, the
same `def`s with bodies copied verbatim, and every theorem with the identical header and proof `sorry`.
Keep namespace, section variables, instance arguments and binder order identical. Omit private
proof helpers. Never import a proof into Statements, even indirectly through a common helper.
Check both import closures. Header screening alone cannot establish this separation.

## `CoelestisTest/<Dir>/<File>.lean`
At least one **non-vacuity witness** (an `example` or theorem showing all hypotheses of the headline can
hold together, e.g. a concrete small system) and one **known-answer check** of a definition
(e.g. a value at a special point). Import the proof module and exercise its actual definitions.
Avoid restating the theorem as its own test. No `sorry`.
