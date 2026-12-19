# Scientific scope · 物质科学命题审查

Use this before writing a statement, when assembling drafts and during read-only P2 review.
For a review, return the findings in the conversation unless asked to edit records.

## Read from the declaration outward

1. Locate the exact ID, declaration, namespace, source path and current line. Read section variables,
   definitions, typeclass constraints and imported lemmas. Compare the actual quantifiers, domains
   and inequalities to the bilingual proposition title **first**. Separately compare the union of
   registered results with the parent theory. An accurate title can live under a partial parent.
2. Write one sentence of the form “Given …, for every … there exists … such that …”.
   Identify inputs that already assume existence, convergence, regularity, minimization, uniqueness
   or a spectral gap. Check whether the main step was assumed or defined into existence.
   Distinguish a necessary condition from a sufficient one, a bound from attainment, and an
   identity under a model from derivation of that model.
3. Test the physics. Specify units, constants, signs, normalization, boundary conditions, dimension,
   real/complex conventions and limiting regime where relevant. Check zero denominators, empty
   index sets, degenerate spectra and conjugation. A physically necessary domain restriction may
   be algebraically unused because Lean totalizes division. Explain it rather than deleting it.
4. Choose a joint witness and an independent known value. Try breaking a critical premise on paper.
   For commutators expand both orders and test a complex off-diagonal matrix where conjugation matters.
   A singleton witness may establish consistency without realizing the physical system. Say so.
5. Compare with the actual source theorem and amendments when available. Bibliographic metadata
   verifies identity only. Mark unread originals explicitly. Keep the same strength in Chinese and
   English (correlation energy = 关联能). A gap in Atlas is not evidence of an open research problem.

## Calibration from Atlas

- **DF-16.1** takes minimizing states at fixed density as input. The lattice coupling integral
  gives the functional difference. To claim the ACFD formula one still needs the link to
  frequency-dependent density response. A nearby response theorem alone cannot supply it.
- **DF-11** distinguishes the convex envelope from interpolation between adjacent particle
  sectors. At energies (0, 2, 0), mixing sectors 0 and 2 gives 0 at mean 1, below 2.
  Check the supporting-line hypothesis across all sectors before claiming adjacency.
- **PL-16** retain the torus, small-data, regularity and uniqueness-class restrictions of the
  ported theorem. A successful dependency build does not broaden the result.

If available in this checkout, see `docs/proposition-review/scope/dft.md` for additional DFT examples.
Report each finding as ID + declaration and location, exact supported claim, missing implication
or counterexample, source actually checked, smallest proposed correction, and checks still pending.
