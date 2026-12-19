import Coelestis.Bonding.ChemicalHardness
import DFT.Lattice.KohnSham.FractionalNumber
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# CB-05 · Mulliken electronegativity

**Theory.** Mulliken (1934) defined the electronegativity of an atom as the mean of its first
ionization energy `I` and its electron affinity `A`, `χ_M = (I + A)/2`. In conceptual DFT this is
read as minus a derivative of the energy `E(N)` with respect to the electron number at the
neutral `N`, using only the three energies `E(N-1) = E(N) + I`, `E(N)`, `E(N+1) = E(N) - A`.
Which derivative depends on how `E(N)` is interpolated between integers, and this file proves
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

**Proof sketch.** Each branch of `pieceLinEnergy` is affine, so its one-sided derivatives follow
from `HasDerivAt` of the branch restricted to `Iic 0` or `Ici 0`; uniqueness of one-sided
derivatives (`uniqueDiffWithinAt_Iic`, `uniqueDiffWithinAt_Ici`) gives the kink criterion and
identifies any one-sided slopes with `-I`, `-A`. The DF-11 link applies
`numberEnsembleEnergy_adjacent` to the chord below `N` (parameter `1 + x`) or above `N`
(parameter `x`).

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

/-- Each affine branch `x ↦ E0 - c x` has slope `-c` at `0`. -/
private theorem pieceLinBranch_hasDerivAt (E0 c : ℝ) :
    HasDerivAt (fun x : ℝ => E0 - c * x) (-c) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_sub E0
  exact h.congr_deriv (by ring)

/-- **(CB-05.1) Quadratic reading.** Mulliken's `χ_M = (I + A)/2` is minus the slope at `N` of
the quadratic through the three energies (CB-07.3 with CB-07.7). -/
theorem mulliken_eq_neg_deriv_threePointQuad (Em E0 Ep : ℝ) :
    mullikenElectronegativity (ionizationEnergy Em E0) (electronAffinity E0 Ep) =
      -deriv (threePointQuad Em E0 Ep) 0 := by
  rw [((threePointQuad_hasDerivAt Em E0 Ep 0).2).deriv]
  unfold mullikenElectronegativity
  ring

/-- **(CB-05.2) Interpolation.** The piecewise-linear model passes through the three points. -/
theorem pieceLinEnergy_interpolates (Em E0 Ep : ℝ) :
    pieceLinEnergy Em E0 Ep (-1) = Em ∧ pieceLinEnergy Em E0 Ep 0 = E0 ∧
      pieceLinEnergy Em E0 Ep 1 = Ep := by
  unfold pieceLinEnergy ionizationEnergy electronAffinity
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos (by norm_num : (-1 : ℝ) ≤ 0)]
    ring
  · rw [if_pos (le_refl (0 : ℝ))]
    ring
  · rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    ring

/-- **(CB-05.3) One-sided chemical potentials.** The left derivative at `N` is `μ⁻ = -I`, the
right derivative is `μ⁺ = -A`. -/
theorem pieceLinEnergy_hasDerivWithinAt (Em E0 Ep : ℝ) :
    HasDerivWithinAt (pieceLinEnergy Em E0 Ep) (-ionizationEnergy Em E0) (Set.Iic 0) 0 ∧
      HasDerivWithinAt (pieceLinEnergy Em E0 Ep) (-electronAffinity E0 Ep) (Set.Ici 0) 0 := by
  refine ⟨((pieceLinBranch_hasDerivAt E0 (ionizationEnergy Em E0)).hasDerivWithinAt
      (s := Set.Iic 0)).congr (fun y hy => ?_) ?_,
    ((pieceLinBranch_hasDerivAt E0 (electronAffinity E0 Ep)).hasDerivWithinAt
      (s := Set.Ici 0)).congr (fun y hy => ?_) ?_⟩
  · simp only [pieceLinEnergy, if_pos (Set.mem_Iic.mp hy)]
  · simp only [pieceLinEnergy, if_pos (le_refl (0 : ℝ))]
  · by_cases h : y ≤ 0
    · have hy0 : y = 0 := le_antisymm h (Set.mem_Ici.mp hy)
      subst hy0
      simp only [pieceLinEnergy, if_pos (le_refl (0 : ℝ)), mul_zero]
    · simp only [pieceLinEnergy, if_neg h]
  · simp only [pieceLinEnergy, if_pos (le_refl (0 : ℝ)), mul_zero]

/-- **(CB-05.4) Derivative discontinuity.** The piecewise-linear model is differentiable at `N`
exactly when `I = A`. -/
theorem pieceLinEnergy_differentiableAt_iff (Em E0 Ep : ℝ) :
    DifferentiableAt ℝ (pieceLinEnergy Em E0 Ep) 0 ↔
      ionizationEnergy Em E0 = electronAffinity E0 Ep := by
  obtain ⟨hl, hr⟩ := pieceLinEnergy_hasDerivWithinAt Em E0 Ep
  constructor
  · intro hd
    have e1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hl
    have e2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hr
    linarith
  · intro hIA
    have hfun : pieceLinEnergy Em E0 Ep = fun y => E0 - ionizationEnergy Em E0 * y := by
      funext y
      by_cases hy : y ≤ 0
      · simp only [pieceLinEnergy, if_pos hy]
      · simp only [pieceLinEnergy, if_neg hy, hIA]
    rw [hfun]
    exact (pieceLinBranch_hasDerivAt E0 (ionizationEnergy Em E0)).differentiableAt

/-- **(CB-05.5) Both interpolations give Mulliken's value.** If `μm`, `μp` are the left and right
derivatives at `N` of the piecewise-linear model, then `χ_M = -(μm + μp)/2`, and their mean is the
slope at `N` of the quadratic model. -/
theorem mulliken_eq_neg_mean_oneSided (Em E0 Ep μm μp : ℝ)
    (hLeft : HasDerivWithinAt (pieceLinEnergy Em E0 Ep) μm (Set.Iic 0) 0)
    (hRight : HasDerivWithinAt (pieceLinEnergy Em E0 Ep) μp (Set.Ici 0) 0) :
    mullikenElectronegativity (ionizationEnergy Em E0) (electronAffinity E0 Ep) = -(μm + μp) / 2 ∧
      deriv (threePointQuad Em E0 Ep) 0 = (μm + μp) / 2 := by
  obtain ⟨hl, hr⟩ := pieceLinEnergy_hasDerivWithinAt Em E0 Ep
  have e1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hLeft hl
  have e2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hRight hr
  rw [e1, e2, ((threePointQuad_hasDerivAt Em E0 Ep 0).2).deriv]
  unfold mullikenElectronegativity
  constructor <;> ring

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
  have hMid : n.succ = n'.castSucc := Fin.ext (by simp [hNext])
  by_cases hx0 : x ≤ 0
  · have hθ : 1 + x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
    have h := DFT.Lattice.KohnSham.numberEnsembleEnergy_adjacent E n hLower hθ
    have hArg : (n.val : ℝ) + (1 + x) = (n'.val : ℝ) + x := by
      rw [hNext]
      push_cast
      ring
    rw [← hArg, h, hMid]
    unfold pieceLinEnergy ionizationEnergy electronAffinity
    rw [if_pos hx0]
    ring
  · have hθ : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hx.2⟩
    have h := DFT.Lattice.KohnSham.numberEnsembleEnergy_adjacent E n' hUpper hθ
    rw [h]
    unfold pieceLinEnergy ionizationEnergy electronAffinity
    rw [if_neg hx0]
    ring

/-- **(CB-05.7) Three sectors.** For sectors with `0`, `1`, `2` particles and energies
`E(N-1)`, `E(N)`, `E(N+1)` (`N = 1`), convexity `A ≤ I` suffices: the ensemble energy at
`1 + x`, `x ∈ [-1, 1]`, is the piecewise-linear model. -/
theorem threeSector_numberEnsembleEnergy (Em E0 Ep : ℝ)
    (hConvex : electronAffinity E0 Ep ≤ ionizationEnergy Em E0) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    DFT.Lattice.KohnSham.numberEnsembleEnergy (threeSectorEnergies Em E0 Ep) (1 + x) =
      pieceLinEnergy Em E0 Ep x := by
  unfold electronAffinity ionizationEnergy at hConvex
  rw [show (1 : ℝ) + x = ((1 : Fin 2).val : ℝ) + x by norm_num]
  refine numberEnsembleEnergy_eq_pieceLinEnergy (threeSectorEnergies Em E0 Ep)
    (0 : Fin 2) (1 : Fin 2) rfl ?_ ?_ hx
  · intro k
    match k with
    | ⟨0, _⟩ =>
      show Em + (E0 - Em) * (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ Em
      norm_num <;> linarith
    | ⟨1, _⟩ =>
      show Em + (E0 - Em) * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ E0
      norm_num <;> linarith
    | ⟨2, _⟩ =>
      show Em + (E0 - Em) * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ Ep
      norm_num <;> linarith
    | ⟨m + 3, hm⟩ => exact absurd hm (by omega)
  · intro k
    match k with
    | ⟨0, _⟩ =>
      show E0 + (Ep - E0) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ≤ Em
      norm_num <;> linarith
    | ⟨1, _⟩ =>
      show E0 + (Ep - E0) * (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ≤ E0
      norm_num <;> linarith
    | ⟨2, _⟩ =>
      show E0 + (Ep - E0) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ≤ Ep
      norm_num <;> linarith
    | ⟨m + 3, hm⟩ => exact absurd hm (by omega)

end Coelestis.Bonding
