import Coelestis.Bonding.Electrophilicity

/-!
# Tests for the CB-07 electrophilicity extension

1. **Non-vacuity.** The data `E(N−1) = 10`, `E(N) = 0`, `E(N+1) = −2` satisfy `A = 2 < I = 10`.
2. **Known answer.** There `μ = −6`, `η = I − A = 8`, `ω = 36/16 = 9/4 = (I+A)²/(8(I−A)) = 144/64`,
   the optimal uptake is `ΔN = 6/8 = 3/4` and the fitted quadratic there equals `−9/4`.
-/

namespace Coelestis.Bonding.Test

open Coelestis.Bonding

/-- Test 1: the convexity hypothesis holds for concrete data. -/
example : electronAffinity 0 (-2) < ionizationEnergy 10 0 := by
  simp only [electronAffinity, ionizationEnergy]; norm_num

/-- Test 2a: `ω(μ = −6, η = 8) = 9/4`. -/
example : electrophilicityIndex (-6) 8 = 9 / 4 := by
  simp only [electrophilicityIndex]; norm_num

/-- Test 2b: the three-point quadratic at `ΔN = 3/4` equals `E(N) − ω = −9/4`. -/
example : threePointQuad 10 0 (-2) (3 / 4) = -9 / 4 := by
  simp only [threePointQuad, chemPotential, hardness, ionizationEnergy, electronAffinity]
  norm_num

/-- Test 2c: the headline applied to the data gives `ω = 9/4`. -/
example : electrophilicityIndex (chemPotential (ionizationEnergy 10 0) (electronAffinity 0 (-2)))
    (hardnessCurvature (ionizationEnergy 10 0) (electronAffinity 0 (-2))) = 9 / 4 := by
  rw [(threePointQuad_electrophilicity 10 0 (-2)
    (by simp only [electronAffinity, ionizationEnergy]; norm_num)).2.2]
  simp only [electronAffinity, ionizationEnergy]; norm_num

end Coelestis.Bonding.Test
