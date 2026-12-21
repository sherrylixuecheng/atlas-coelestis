# QD-11 scope-closed report

## Frozen scope

QD-11 is frozen at the finite-dimensional matrix Magnus truncation and convergence-condition level. The retained scope is the collection of explicitly stated, assumption-based matrix results whose declarations can be checked independently:

- the pairwise-commuting finite-matrix solution and quadratic Magnus coefficient (`QD-17.1`–`QD-17.3`),
- the strictly upper-triangular terminating example (`QD-36.1`–`QD-36.2`),
- absolute convergence of ordered Dyson coefficients and the finite-interval ordered evolution (`QD-39`, `QD-40`, and `QD-37`),
- the local noncommuting Magnus coupling series and its `log 2` convergence domain (`QD-31.1`–`QD-31.6`), and
- the separately registered resolvent and spectral prerequisites (`QD-35.1`–`QD-35.2`, `QD-32.1`).

These results cover finite-dimensional or Banach-algebra truncations and explicit convergence hypotheses. They do not establish the parent claim that the general matrix Magnus series converges whenever the integrated operator norm is below `π`, nor do they identify the resolvent integral with a global analytic logarithm in that range.

## Duplicate and assembly audit

The existing proof, statement, and test files were inspected before this report. `MagnusLocalConvergence` and `MagnusBoundedSum` already assemble the local logarithmic series and its `log 2` majorant. `MagnusPiResolventBridge`, `MagnusCouplingResolvent`, and `MagnusResolventAnalytic` already own the conditional finite-dimensional resolvent statements, with QD-35.1–QD-35.2 registered. `MagnusExpansion`, `MagnusHeisenberg`, `DysonAbsoluteConvergence`, and `DysonEvolution` already have registered children QD-17, QD-36, QD-39, QD-40, and QD-37.

Because each plausible finite-dimensional child is already registered or would merely restate a weaker part of an existing child, no additional QD-11 child is admitted by this audit. In particular, combining the resolvent bridge with the local `log 2` theorem would silently claim the missing analytic-logarithm and π-radius steps. The parent catalogue entry remains `proved-partial`.

## Verification boundary

This is a scope-closure and duplicate audit only. No catalogue entry, proof-queue owner, or existing AI-authored file was changed. No new statement/proof/test triple was created, so no comparator admission or author update is warranted. Any future upgrade must supply a genuinely new finite-matrix declaration with explicit hypotheses and must pass its own targeted Lean build and comparator before registration. The required proof-author label for such a future proof is `GPT-6.2 Sol medium`.
