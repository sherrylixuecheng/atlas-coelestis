import Coelestis.SoftMatter.FixedTubeAbsorption

/-! A walk on sites zero through four with unit mean holding time. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private noncomputable def testExitMean (i : ℕ) : ℝ := (i : ℝ) * (4 - i)

private theorem testExitMean_valid : IsTubeExitMean 4 1 testExitMean :=
  (tubeExitMean_iff 4 (by decide) 1 testExitMean).mpr (by
    intro i _
    simp [testExitMean])

example : testExitMean 2 = 4 := by
  rw [(tubeExitMean_iff 4 (by decide) 1 testExitMean).mp testExitMean_valid 2 (by decide)]
  norm_num

end Coelestis.SoftMatter
