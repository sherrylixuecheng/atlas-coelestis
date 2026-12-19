# Consolidating Lean modules · 合并检查

## Decide from the argument

Read both statements, proofs and tests. Write down what the reader gains by seeing them
together. A parameter integral and the removal of its regulator can share a file while
keeping separate conclusions. A general Clifford trace identity may merit its own file if
combining it with a concrete representation forces all users to import that representation.

- Trace direct imports in all three trees, then follow downstream imports and search for
  qualified and unqualified uses of the declarations. Check notation, instances, attributes
  and transitive imports before declaring a dependency unused. Record uncertainty explicitly.
- Check shared foundations, different physical regimes, incompatible imports, cycles and
  independent editing or build costs. Do not use a line count or a single caller as a threshold.
- For each candidate report the proposed survivor, the scientific reason, the affected
  consumers and any reason to defer. A review request ends here.

## Preserve the contract when authorized

1. Check live claims and local changes. Save the current working copies outside the repository,
   including untracked files. Compare again immediately before writing. Skip a conflicting pair
   and continue on independent pairs. Leave other sessions' staged changes alone.
2. Compare the union of fully qualified names, signatures, section variables, definitions,
   proofs and test examples against the result. Preserve the original scientific limitations
   and authors, including unknowns. The merge worker does not become the proof author.
3. Move proof, statement and test together. Use local sections for differing opens and options.
   Imports and global attributes can still change elaboration. In particular, inspect the
   actual output of `simp` before sending it to an arithmetic tactic.
4. Update affected imports, roots, catalogue paths and local handoff links. Preserve historical
   labels, IDs, review state and coverage. Keep Statements independent of proofs. If an old
   path is a published interface, resolve compatibility before removing it.
5. Screen each surviving trio with `verify_module.py --static`. Check old paths and cycles,
   then run catalogue and numbering checks. Report deferred generated references separately.
6. When authorized, use the shared slots to build each trio and affected consumers, check
   axioms and run applicable registered comparators. If checks are deferred, hand off exact
   targets. Keep original goals when repairing regressions. Report any changes beyond moving
   code, and never claim faster builds without a measurement.
