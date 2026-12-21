# CM-25 scope closure

Date: 2026-12-20

CM-25 is frozen for this partial-upgrade round at the following finite-dimensional,
local assembly scope. A split exact symplectic form on a finite product of planar
charts is represented by component densities `ρ i : ℝ × ℝ → ℝ`; each density is
smooth and nonzero at the selected base point. The component planar Darboux charts
are assembled with `OpenPartialHomeomorph.pi`, preserving smoothness, local inverse
regularity, and the pullback identity for the finite sum of area forms.

The existing theorem `Coelestis.ClassicalMechanics.product_planar_darboux` in
`Coelestis/ClassicalMechanics/ProductDarboux.lean` already proves this complete
scope. Its statement counterpart and non-vacuity/known-answer test are present in
`CoelestisStatements/ClassicalMechanics/ProductDarboux.lean` and
`CoelestisTest/ClassicalMechanics/ProductDarboux.lean`. Catalogue child CM-62
records the theorem, module, proposition, and author `GPT-6.2 Sol medium`.

No new CM-25 child is added in this round because adding another theorem for this
same split-product assembly would duplicate CM-62. The supporting modules are
usable as follows. `MoserPullbackTransport` and `MoserDarbouxAssembly` establish
conditional matrix pullback constancy from a supplied trajectory. `MoserRadialPrimitive`
constructs a Euclidean radial primitive. `MoserLocalTrajectories` supplies local
trajectories under its matrix hypotheses. None of these modules supplies the
missing general-manifold ingredients needed to promote them to a new Darboux
chart theorem: a chart-level Poincare lemma, Cartan formula, smooth
parameter-dependent flow, and the associated smooth dependence/extension result.
`LinearDarboux` and `PlanarDarboux` are already separate CM-38 and CM-39 children.

Accordingly, CM-25 remains `proved-partial`, with CM-62 as the closed finite
product child. This report freezes the scope and avoids registering an unsupported
or duplicate child. No statement, proof, test, or comparator configuration was
changed.
