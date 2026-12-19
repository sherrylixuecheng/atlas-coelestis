import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# QA-37 · Landau levels: Landau-gauge generalized eigenfunctions, ladder structure and the `L²` lowest Landau level (statement)

**Theory.** A spinless nonrelativistic particle of charge `e > 0` and mass `m > 0` in the plane,
in a uniform magnetic field `B > 0` along the normal, has the magnetic Schrödinger operator
`H = (Πₓ² + Π_y²)/(2m)` with kinetic momenta `Π = −iħ∇ − e A`. Its spectrum consists of the Landau
levels `ħ ω_c (n + 1/2)`, `ω_c = e B / m`, each infinitely degenerate (Fock 1928, Landau 1930).
This entry proves the following parts of that picture; the full self-adjoint `L²` spectral
statement and the torus degeneracy count remain QA-19.

**Setting.** Wave functions are functions `ψ : ℝ → ℝ → ℂ` (`ψ x y`); partial derivatives are
Mathlib `deriv`s of the one-variable slices and all operators act pointwise (no operator domains).
The vector potential is `A = (−α B y, (1 − α) B x)`, whose curl is `B` for every real `α`;
`α = 0` is the Landau gauge and `α = 1/2` the symmetric gauge. Then `Πₓ = −iħ∂ₓ + α e B y` and
`Π_y = −iħ∂_y − (1 − α) e B x`. The constant `ħ` and the oscillator eigenfunctions `φₙ`
(Hermite functions) are Physlib's (`Constants.ℏ`,
`QuantumMechanics.OneDimension.HarmonicOscillator.eigenfunction`, the VR-03 import).
Ladder operators: `a = (Πₓ + iΠ_y)/√(2ħeB)`, `a† = (Πₓ − iΠ_y)/√(2ħeB)`.
`L²(ℝ²)` membership is `MeasureTheory.MemLp _ 2` for Lebesgue measure on `ℝ × ℝ`.

**Assumptions** (explicit hypotheses). `hMass : 0 < m`, `hCharge : 0 < e`, `hField : 0 < B` where
used; `hψ : ContDiff ℝ 2 (Function.uncurry ψ)` for the operator identities.

**Results.**
* `magneticHamiltonian_landauState` (Landau gauge): `ψ_{n,k}(x, y) = e^{iky} φₙ(x − ħk/(eB))`
  satisfies `H ψ_{n,k} = ħ ω_c (n + 1/2) ψ_{n,k}` pointwise, for every `n : ℕ`, `k : ℝ`.
* `landauState_linearIndependent`: for each `n`, `k ↦ ψ_{n,k}` is linearly independent over `ℂ`.
  These are plane waves in `y`, i.e. generalized eigenfunctions, not elements of `L²(ℝ²)`.
* `kinetic_commutator`: `[Πₓ, Π_y] ψ = iħeB ψ` for every gauge `α` and `C²` `ψ`.
* `magneticHamiltonian_eq_ladder`: `H ψ = ħ ω_c (a†a ψ + ψ/2)` for every gauge and `C²` `ψ`.
* `ladder_commutator`: `(a a† − a† a) ψ = ψ` for every gauge and `C²` `ψ`.
* `ladderLower_lowestLevelState` (symmetric gauge): `a ψ_j = 0` for
  `ψ_j(x, y) = (x + iy)^j exp(−eB(x² + y²)/(4ħ)) = z^j e^{−|z|²/(4ℓ²)}`, `ℓ² = ħ/(eB)`.
* `magneticHamiltonian_lowestLevelState`: `H ψ_j = (ħ ω_c/2) ψ_j` (lowest Landau level).
* `lowestLevelState_memLp`: each `ψ_j` lies in `L²(ℝ²)`.
* `lowestLevelState_linearIndependent`: `j ↦ ψ_j` is linearly independent, so the lowest Landau
  level contains infinitely many linearly independent `L²` eigenfunctions.

**Not covered.** Self-adjointness of `H` on `L²(ℝ²)`; that the spectrum is exactly
`{ħ ω_c (n + 1/2)}` and pure point; `L²` eigenfunctions of the higher levels `n ≥ 1` (e.g.
`(a†)ⁿ ψ_j`) and completeness; the degeneracy `e B / h` per unit area on a torus or finite
rectangle with integer flux; the spin Zeeman term and motion along `B`. These remain QA-19.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/LandauLevels.lean` under the same names.
-/

open Complex QuantumMechanics.OneDimension Constants

namespace Coelestis.AdvancedQuantum

/-- Partial derivative in `x` of a wave function `ψ x y` on the plane. -/
noncomputable def partialX (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => deriv (fun x' => ψ x' y) x

/-- Partial derivative in `y` of a wave function `ψ x y` on the plane. -/
noncomputable def partialY (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => deriv (fun y' => ψ x y') y

/-- Kinetic momentum `Πₓ = pₓ − e Aₓ = −iħ ∂ₓ + α e B y` for the vector potential
`A = (−α B y, (1 − α) B x)` (curl `B` for every `α`; `α = 0` is the Landau gauge, `α = 1/2` the
symmetric gauge), for a particle of charge `e` in the field `B`. -/
noncomputable def kineticX (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => -(I * (ℏ : ℝ)) * partialX ψ x y + ((α * e * B * y : ℝ) : ℂ) * ψ x y

/-- Kinetic momentum `Π_y = p_y − e A_y = −iħ ∂_y − (1 − α) e B x` for the vector potential
`A = (−α B y, (1 − α) B x)`. -/
noncomputable def kineticY (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => -(I * (ℏ : ℝ)) * partialY ψ x y - (((1 - α) * e * B * x : ℝ) : ℂ) * ψ x y

/-- The magnetic Schrödinger operator `H = (Πₓ² + Π_y²) / (2m)` in the gauge
`A = (−α B y, (1 − α) B x)`, acting pointwise on wave functions on the plane. -/
noncomputable def magneticHamiltonian (α m e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (kineticX α e B (kineticX α e B ψ) x y + kineticY α e B (kineticY α e B ψ) x y) /
    (2 * m)

/-- Cyclotron frequency `ω_c = e B / m`. -/
noncomputable def cyclotronFrequency (m e B : ℝ) : ℝ := e * B / m

/-- The `n`-th Landau level `ħ ω_c (n + 1/2)`. -/
noncomputable def landauLevel (m e B : ℝ) (n : ℕ) : ℝ :=
  (ℏ : ℝ) * cyclotronFrequency m e B * (n + 1 / 2)

/-- Guiding-centre position `x_k = ħ k / (e B)` of the Landau-gauge state with `p_y = ħ k`. -/
noncomputable def guidingCentre (e B k : ℝ) : ℝ := (ℏ : ℝ) * k / (e * B)

/-- The one-dimensional oscillator of mass `m` and frequency `ω_c` (Physlib). -/
noncomputable def cyclotronOscillator (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) : HarmonicOscillator where
  m := m
  ω := cyclotronFrequency m e B
  hω := div_pos (mul_pos hCharge hField) hMass
  hm := hMass

/-- The Landau-gauge state `ψ_{n,k}(x, y) = e^{iky} φₙ(x − x_k)`, a plane wave along `y` times
the `n`-th oscillator eigenfunction of frequency `ω_c` centred at the guiding centre `x_k`. -/
noncomputable def landauState (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) (k : ℝ) : ℝ → ℝ → ℂ :=
  fun x (y : ℝ) => exp (I * k * y) *
    (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n (x - guidingCentre e B k)

/-- **Landau levels (Landau gauge).** Each `ψ_{n,k}` satisfies the magnetic Schrödinger equation
`H ψ_{n,k} = ħ ω_c (n + 1/2) ψ_{n,k}` pointwise on the plane, for every `n` and every `k`. -/
theorem magneticHamiltonian_landauState (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) (k x y : ℝ) :
    magneticHamiltonian 0 m e B (landauState m e B hMass hCharge hField n k) x y =
      landauLevel m e B n * landauState m e B hMass hCharge hField n k x y := by
  sorry

/-- **Infinite degeneracy (Landau gauge).** For each level `n`, the states `ψ_{n,k}`, `k ∈ ℝ`,
are linearly independent over `ℂ` as functions on the plane. -/
theorem landauState_linearIndependent (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) :
    LinearIndependent ℂ (fun k : ℝ => landauState m e B hMass hCharge hField n k) := by
  sorry

section Ladder

lemma hasDerivAt_sliceX {G : ℝ × ℝ → ℂ} {G' : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (hG : HasFDerivAt G G' (x, y)) : HasDerivAt (fun x' => G (x', y)) (G' (1, 0)) x := by
  have hLine : HasDerivAt (fun x' : ℝ => ((x', y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hG.comp_hasDerivAt x hLine

lemma hasDerivAt_sliceY {G : ℝ × ℝ → ℂ} {G' : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (hG : HasFDerivAt G G' (x, y)) : HasDerivAt (fun y' => G (x, y')) (G' (0, 1)) y := by
  have hLine : HasDerivAt (fun y' : ℝ => ((x, y') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hG.comp_hasDerivAt y hLine

lemma kineticX_apply_of_hasDerivAt {α e B : ℝ} {g : ℝ → ℝ → ℂ} {x y : ℝ} {g' : ℂ}
    (hg : HasDerivAt (fun x' => g x' y) g' x) :
    kineticX α e B g x y = -(I * (ℏ : ℝ)) * g' + ((α * e * B * y : ℝ) : ℂ) * g x y := by
  simp [kineticX, partialX, hg.deriv]

lemma kineticY_apply_of_hasDerivAt {α e B : ℝ} {g : ℝ → ℝ → ℂ} {x y : ℝ} {g' : ℂ}
    (hg : HasDerivAt (fun y' => g x y') g' y) :
    kineticY α e B g x y = -(I * (ℏ : ℝ)) * g' - (((1 - α) * e * B * x : ℝ) : ℂ) * g x y := by
  simp [kineticY, partialY, hg.deriv]

variable {ψ : ℝ → ℝ → ℂ}

lemma hasFDerivAt_uncurry (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (p : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) p) p :=
  ((hψ.differentiable (by norm_num)) p).hasFDerivAt

/-- Pointwise form of `Πₓψ` in terms of the first derivative of `(Function.uncurry ψ)`. -/
lemma kineticX_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticX α e B ψ x y =
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0) + ((α * e * B * y : ℝ) : ℂ) * ψ x y :=
  kineticX_apply_of_hasDerivAt (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y)))

lemma kineticY_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticY α e B ψ x y =
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1) - (((1 - α) * e * B * x : ℝ) : ℂ) * ψ x y :=
  kineticY_apply_of_hasDerivAt (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y)))

/-- Normalization `1 / √(2ħeB)` of the ladder operators. -/
noncomputable def ladderScale (e B : ℝ) : ℝ := (√(2 * (ℏ : ℝ) * e * B))⁻¹

/-- Lowering operator `a = (Πₓ + iΠ_y) / √(2ħeB)`. -/
noncomputable def ladderLower (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (ladderScale e B : ℂ) * (kineticX α e B ψ x y + I * kineticY α e B ψ x y)

/-- Raising operator `a† = (Πₓ − iΠ_y) / √(2ħeB)`. -/
noncomputable def ladderRaise (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (ladderScale e B : ℂ) * (kineticX α e B ψ x y - I * kineticY α e B ψ x y)

/-- **Canonical commutator of the kinetic momenta.** For every gauge `A = (−α B y, (1 − α) B x)`
and every `C²` wave function, `[Πₓ, Π_y] ψ = iħ e B ψ` pointwise. -/
theorem kinetic_commutator (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x y : ℝ) :
    kineticX α e B (kineticY α e B ψ) x y - kineticY α e B (kineticX α e B ψ) x y =
      I * (ℏ : ℝ) * e * B * ψ x y := by
  sorry

/-- **Ladder form of the Hamiltonian.** For every gauge `A = (−α B y, (1 − α) B x)`, charge
`e > 0`, field `B > 0` and `C²` wave function, `H ψ = ħ ω_c (a†a + 1/2) ψ` pointwise, with
`a = (Πₓ + iΠ_y)/√(2ħeB)` and `a† = (Πₓ − iΠ_y)/√(2ħeB)`. -/
theorem magneticHamiltonian_eq_ladder (α m e B : ℝ) (hCharge : 0 < e) (hField : 0 < B)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    magneticHamiltonian α m e B ψ x y =
      ((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) *
        (ladderRaise α e B (ladderLower α e B ψ) x y + 1 / 2 * ψ x y) := by
  sorry

/-- **Ladder commutator.** `[a, a†] ψ = ψ` pointwise for every `C²` wave function. -/
theorem ladder_commutator (α e B : ℝ) (hCharge : 0 < e) (hField : 0 < B)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    ladderLower α e B (ladderRaise α e B ψ) x y - ladderRaise α e B (ladderLower α e B ψ) x y =
      ψ x y := by
  sorry

end Ladder

/-- Symmetric-gauge lowest-Landau-level state
`ψ_j(x, y) = (x + iy)^j exp(−e B (x² + y²) / (4ħ)) = z^j e^{−|z|²/(4ℓ²)}`, `ℓ² = ħ/(eB)`. -/
noncomputable def lowestLevelState (e B : ℝ) (j : ℕ) : ℝ → ℝ → ℂ :=
  fun x y => ((x : ℂ) + I * y) ^ j *
    (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) : ℂ)

/-- The lowering operator annihilates every symmetric-gauge lowest-level state. -/
theorem ladderLower_lowestLevelState (e B : ℝ) (j : ℕ) (x y : ℝ) :
    ladderLower (1 / 2) e B (lowestLevelState e B j) x y = 0 := by
  sorry

/-- **Lowest Landau level.** In the symmetric gauge `A = (−B y/2, B x/2)`, every
`ψ_j = z^j e^{−|z|²/(4ℓ²)}` satisfies `H ψ_j = (ħ ω_c / 2) ψ_j` pointwise. -/
theorem magneticHamiltonian_lowestLevelState (m e B : ℝ) (hCharge : 0 < e) (hField : 0 < B)
    (j : ℕ) (x y : ℝ) :
    magneticHamiltonian (1 / 2) m e B (lowestLevelState e B j) x y =
      landauLevel m e B 0 * lowestLevelState e B j x y := by
  sorry

/-- **Square integrability.** Every symmetric-gauge lowest-level state lies in `L²(ℝ²)`. -/
theorem lowestLevelState_memLp (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) (j : ℕ) :
    MeasureTheory.MemLp (Function.uncurry (lowestLevelState e B j)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
  sorry

/-- **Linear independence of the lowest-level functions.** The symmetric-gauge functions
`ψ_j`, `j ∈ ℕ`, are linearly independent over `ℂ`. This statement uses functions on the plane,
while `lowestLevelState_memLp` separately establishes square integrability for positive `e` and `B`. -/
theorem lowestLevelState_linearIndependent (e B : ℝ) :
    LinearIndependent ℂ (fun j : ℕ => lowestLevelState e B j) := by
  sorry

theorem landauLevel_spacing (m e B : ℝ) (n : ℕ) :
    landauLevel m e B (n + 1) - landauLevel m e B n = (ℏ : ℝ) * cyclotronFrequency m e B := by
  sorry

/-- The plane wave `y ↦ e^{iky}` as a character of the additive group of `ℝ`. -/
noncomputable def planeWaveChar (k : ℝ) : Multiplicative ℝ →* ℂ where
  toFun y := exp (I * k * (Multiplicative.toAdd y : ℝ))
  map_one' := by simp
  map_mul' a b := by simp [mul_add, Complex.exp_add]

end Coelestis.AdvancedQuantum
