import CoelestisStatements.ContinuumMechanics.CauchyTetrahedronFaceAreas
import CoelestisStatements.ContinuumMechanics.CauchyShrinkingFaceBalance

/-!
# FL-04 · Area and force limits in Cauchy's tetrahedron argument

Assembles the existing tetrahedral traction theorem, the coordinate-intercept
face geometry for a unit normal with nonzero components, and the shrinking
face balance with a supplied homothetic area scaling and cubic residual bound.
The component modules retain their original statements and tests.
The construction of a physical family realizing the integral balance and the
local couple condition are separate.
-/
