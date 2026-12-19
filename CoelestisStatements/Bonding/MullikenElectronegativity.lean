import CoelestisStatements.Bonding.ChemicalHardness
import DFT.Lattice.KohnSham.FractionalNumber
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# CB-05 · Mulliken electronegativity (statement)

**Theory.** Mulliken (1934) defined the electronegativity of an atom as the mean of its first
ionization energy `I` and its electron affinity `A`, `χ_M = (I + A)/2`. In conceptual DFT this is
read as minus a derivative of the energy `E(N)` with respect to the electron number at the
neutral `N`, using only the three energies `E(N-1) = E(N) + I`, `E(N)`, `E(N+1) = E(N) - A`.
Which derivative depends on how `E(N)` is interpolated between integers, and this file states
both standard readings.

* **Quadratic interpolation** (Parr–Pearson). The quadratic through the three points
  (`threePointQuad`, CB-07) has slope `μ = -(I + A)/2` at `N`, so `χ_M = -dE/dN`. The slope and
  `χ_M = -μ` are CB-07.3 and CB-07.7; `mulliken_eq_neg_deriv_threePointQuad` only joins them.
* **Piecewise-linear interpolation** (finite differences; Perdew–Parr–Levy–Balduz 1982).
  `pieceLinEnergy` is affine on `[N-1, N]` and on `[N, N+1]` through the same three points. Its
  left derivative at `N` is `μ⁻ = -I`, its right derivative is `μ⁺ = -A`, it is differentiable at
  `N` exactly when `I = A`, and `χ_M = -(μ⁻ + μ⁺)/2`, which equals minus the quadratic slope:
  the two interpolations give the same Mulliken electronegativity.
* **Link to DF-11.** In lean_dft's grand-canonical lattice model (sector `k` holds `k`
  particles, `DFT.Lattice.KohnSham.numberEnsembleEnergy` is the least energy of a mixture of
  sector ground states with mean particle number `ν`), if the two chords
  `[N-1, N]` and `[N, N+1]` support all sector energies from below, the ensemble energy on
  `[N-1, N+1]` is exactly `pieceLinEnergy`. For three sectors (`0, 1, 2` particles, e.g.
  `H⁺, H, H⁻`) the support condition is the convexity `A ≤ I`.

**Setting.** Real numbers `Em = E(N-1)`, `E0 = E(N)`, `Ep = E(N+1)`, `I = Em - E0`,
`A = E0 - Ep` (`ionizationEnergy`, `electronAffinity` from CB-07); `x = ΔN` is the change of
electron number measured from `N`. The DF-11 link assumes the chord-support conditions of
`numberEnsembleEnergy_adjacent` explicitly.

**Not covered.** The exact `E(N)` of a real atom (its piecewise linearity is a theorem of the
grand-canonical ensemble, stated here only in lean_dft's finite lattice model), valence-state
Mulliken electronegativities with promotion energies, orbital (Hinze–Jaffé) electronegativities,
and the empirical conversion to the Pauling scale.

Catalogue id CB-05.
-/

namespace Coelestis.Bonding

/-- Piecewise-linear interpolation of `E(N + x)` through `E(N-1) = Em`, `E(N) = E0`,
`E(N+1) = Ep`: slope `-I` for `x ≤ 0` and `-A` for `x ≥ 0`. -/
noncomputable def pieceLinEnergy (Em E0 Ep : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then E0 - ionizationEnergy Em E0 * x else E0 - electronAffinity E0 Ep * x

/-- Sector energies of a three-sector system (`0`, `1`, `2` particles) in lean_dft's form. -/
def threeSectorEnergies (Em E0 Ep : ℝ) : Fin (2 + 1) → ℝ := ![Em, E0, Ep]

/-- **(CB-05.1) Quadratic reading.** Mulliken's `χ_M = (I + A)/2` is minus the slope at `N` of
the quadratic through the three energies (CB-07.3 with CB-07.7). -/
theorem mulliken_eq_neg_deriv_threePointQuad (Em E0 Ep : ℝ) :
    mullikenElectronegativity (ionizationEnergy Em E0) (electronAffinity E0 Ep) =
      -deriv (threePointQuad Em E0 Ep) 0 := by
  sorry

/-- **(CB-05.2) Interpolation.** The piecewise-linear model passes through the three points. -/
theorem pieceLinEnergy_interpolates (Em E0 Ep : ℝ) :
    pieceLinEnergy Em E0 Ep (-1) = Em ∧ pieceLinEnergy Em E0 Ep 0 = E0 ∧
      pieceLinEnergy Em E0 Ep 1 = Ep := by
  sorry

/-- **(CB-05.3) One-sided chemical potentials.** The left derivative at `N` is `μ⁻ = -I`, the
right derivative is `μ⁺ = -A`. -/
theorem pieceLinEnergy_hasDerivWithinAt (Em E0 Ep : ℝ) :
    HasDerivWithinAt (pieceLinEnergy Em E0 Ep) (-ionizationEnergy Em E0) (Set.Iic 0) 0 ∧
      HasDerivWithinAt (pieceLinEnergy Em E0 Ep) (-electronAffinity E0 Ep) (Set.Ici 0) 0 := by
  sorry

/-- **(CB-05.4) Derivative discontinuity.** The piecewise-linear model is differentiable at `N`
exactly when `I = A`. -/
theorem pieceLinEnergy_differentiableAt_iff (Em E0 Ep : ℝ) :
    DifferentiableAt ℝ (pieceLinEnergy Em E0 Ep) 0 ↔
      ionizationEnergy Em E0 = electronAffinity E0 Ep := by
  sorry

/-- **(CB-05.5) Both interpolations give Mulliken's value.** If `μm`, `μp` are the left and right
derivatives at `N` of the piecewise-linear model, then `χ_M = -(μm + μp)/2`, and their mean is the
slope at `N` of the quadratic model. -/
theorem mulliken_eq_neg_mean_oneSided (Em E0 Ep μm μp : ℝ)
    (hLeft : HasDerivWithinAt (pieceLinEnergy Em E0 Ep) μm (Set.Iic 0) 0)
    (hRight : HasDerivWithinAt (pieceLinEnergy Em E0 Ep) μp (Set.Ici 0) 0) :
    mullikenElectronegativity (ionizationEnergy Em E0) (electronAffinity E0 Ep) = -(μm + μp) / 2 ∧
      deriv (threePointQuad Em E0 Ep) 0 = (μm + μp) / 2 := by
  sorry

/-- **(CB-05.6) DF-11 ensemble energy is the piecewise-linear model.** In lean_dft's
particle-number ensemble, let sectors `n.castSucc`, `n'.castSucc = n.succ`, `n'.succ` hold
`N - 1`, `N`, `N + 1` particles. If both chords support all sector energies from below, then on
`[N - 1, N + 1]` the ensemble energy is `pieceLinEnergy` of the three sector energies. -/
theorem numberEnsembleEnergy_eq_pieceLinEnergy {M : ℕ} (E : Fin (M + 1) → ℝ) (n n' : Fin M)
    (hNext : n'.val = n.val + 1)
    (hLower : ∀ k : Fin (M + 1),
      E n.castSucc + (E n.succ - E n.castSucc) * ((k.val : ℝ) - n.val) ≤ E k)
    (hUpper : ∀ k : Fin (M + 1),
      E n'.castSucc + (E n'.succ - E n'.castSucc) * ((k.val : ℝ) - n'.val) ≤ E k)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    DFT.Lattice.KohnSham.numberEnsembleEnergy E ((n'.val : ℝ) + x) =
      pieceLinEnergy (E n.castSucc) (E n'.castSucc) (E n'.succ) x := by
  sorry

/-- **(CB-05.7) Three sectors.** For sectors with `0`, `1`, `2` particles and energies
`E(N-1)`, `E(N)`, `E(N+1)` (`N = 1`), convexity `A ≤ I` suffices: the ensemble energy at
`1 + x`, `x ∈ [-1, 1]`, is the piecewise-linear model. -/
theorem threeSector_numberEnsembleEnergy (Em E0 Ep : ℝ)
    (hConvex : electronAffinity E0 Ep ≤ ionizationEnergy Em E0) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    DFT.Lattice.KohnSham.numberEnsembleEnergy (threeSectorEnergies Em E0 Ep) (1 + x) =
      pieceLinEnergy Em E0 Ep x := by
  sorry

end Coelestis.Bonding
