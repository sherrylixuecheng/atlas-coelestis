import Coelestis.Inorganic.WadeMingos

namespace Coelestis.Inorganic

-- [B₆H₆]²⁻, B₅H₉ and B₄H₁₀ meet the closo, nido and arachno criteria respectively.
example : skeletalElectronCount 6 0 0 (-2) = 14 :=
  (wade_mingos_pair_criteria 6 0 0 (-2)).1.mpr (by decide)

example : skeletalElectronCount 5 0 4 0 = 14 :=
  (wade_mingos_pair_criteria 5 0 4 0).2.1.mpr (by decide)

example : skeletalElectronCount 4 0 6 0 = 14 :=
  (wade_mingos_pair_criteria 4 0 6 0).2.2.mpr (by decide)

-- Neutral C₂B₄H₆ reaches the same closo count through the two CH units.
example : skeletalElectronCount 4 2 0 0 = 14 := by decide

-- A positive charge removes an electron, giving no exact seven-pair budget here.
example : skeletalElectronCount 4 2 0 1 = 13 ∧
    skeletalElectronCount 4 2 0 1 ≠ 2 * 7 := by decide

end Coelestis.Inorganic
