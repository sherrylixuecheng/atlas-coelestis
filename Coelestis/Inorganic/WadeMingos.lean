import Mathlib.Data.Int.Basic

/-!
# Skeletal electron counting for boranes and carboranes (IC-09)

Wade's single-cage counting model represents the cluster as BH and CH vertex units,
with one exo two-center, two-electron bond assigned to hydrogen at each vertex.
The parameter `extraH` counts hydrogens in addition to these assigned hydrogens.
The overall charge is signed, so an anion adds electrons. Subtracting the exo
bond electrons from the valence budget leaves two electrons per BH unit, three
per CH unit, and one per extra H, before the charge correction.

For `n = boron + carbon` skeletal vertices, the closo, nido and arachno
counting criteria are exactly `n+1`, `n+2` and `n+3` pairs, respectively.
The criteria are expressed as exact electron budgets rather than integer
division, which could silently truncate an odd electron count.
The linear identities below characterize the counting model. Connecting the
count to a real geometry requires the empirical Wade–Mingos structural rule
and its applicability. Metal carbonyl clusters, fused cages, and electronic
structure or stability predictions are outside this scope.

Source: K. Wade, J. Chem. Soc. D (1971), 792, doi:10.1039/C29710000792.
-/

namespace Coelestis.Inorganic

/-- Valence electrons left after allocating one two-electron exo H bond per cage vertex. -/
def skeletalElectronCount (boron carbon extraH : ℕ) (charge : ℤ) : ℤ :=
  3 * (boron : ℤ) + 4 * (carbon : ℤ) + ((boron : ℤ) + (carbon : ℤ) + (extraH : ℤ)) -
    charge - 2 * ((boron : ℤ) + (carbon : ℤ))

/-- BH and CH fragments contribute two and three skeletal electrons respectively;
each extra hydrogen contributes one and positive charge removes electrons. -/
theorem skeletal_electron_count_bh_ch (boron carbon extraH : ℕ) (charge : ℤ) :
    skeletalElectronCount boron carbon extraH charge =
      2 * (boron : ℤ) + 3 * (carbon : ℤ) + (extraH : ℤ) - charge := by
  unfold skeletalElectronCount
  omega

/-- For the cage accounting model, exact closo, nido and arachno pair-count criteria are
equivalent to excess counts of two, four and six, in that order. -/
theorem wade_mingos_pair_criteria (boron carbon extraH : ℕ) (charge : ℤ) :
    let n : ℤ := (boron : ℤ) + (carbon : ℤ)
    let excess : ℤ := (carbon : ℤ) + (extraH : ℤ) - charge
    let electrons := skeletalElectronCount boron carbon extraH charge
    (electrons = 2 * (n + 1) ↔ excess = 2) ∧
      (electrons = 2 * (n + 2) ↔ excess = 4) ∧
      (electrons = 2 * (n + 3) ↔ excess = 6) := by
  dsimp only
  rw [skeletal_electron_count_bh_ch]
  omega

end Coelestis.Inorganic
