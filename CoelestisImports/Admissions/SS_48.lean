import WallpaperGroups.Geometry.TranslationLatticeRecovery

/-!
# SS-48 · Bieberbach's first theorem in dimension two

This admission exposes the wallpaper-groups proof of Bieberbach's first theorem for the plane.
For a subgroup of the Euclidean motions of `ℝ²` whose action is properly discontinuous and
cocompact, the point group is finite (`MotionSubgroup.pointGroup_finite`), the pure translations
have finite index (`MotionSubgroup.translationSubgroup_finiteIndex_of_geometric`), and the
translation vectors form a discrete integer module spanning the plane, carried by a rank-two
lattice (`GeometricWallpaperGroup.translationModule_discreteTopology`,
`translationModule_span_eq_top`, `translationLattice_carrier`). `TranslationLatticeRecovery`
publicly imports `GeometricToStrong`, so every mapped declaration is in this closure. The
n-dimensional theorem and Bieberbach's second and third theorems are not covered.
-/
