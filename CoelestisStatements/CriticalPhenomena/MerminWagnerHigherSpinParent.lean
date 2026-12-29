import CertifiedGaps.Transfer.PiTensor
import CoelestisStatements.CondensedMatter.LiebMattisSpinRepresentation
import CoelestisStatements.CriticalPhenomena.MerminWagnerSignedGibbsBudget
import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinHalfRing
import CoelestisStatements.CriticalPhenomena.MerminWagnerLineFixedField
import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareJointLimit
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CP-11 · Isotropic Heisenberg exchange at general spin

The local dimension is `q + 1`, so the on-site spin is `q / 2` for an
arbitrary natural number `q`. The real ladder matrices of the existing
spin representation give Cartesian Hermitian operators on the complex
tensor product. Their Casimir controls the local second moments in the
finite Gibbs infrared argument.
-/

set_option autoImplicit false
open Matrix Filter CertifiedGaps
open scoped Matrix ComplexConjugate BigOperators Topology

namespace Coelestis.CriticalPhenomena

open Coelestis.CondensedMatter

/-- Positive ladder operator of spin `q / 2`, extended to complex coefficients. -/
noncomputable def mwHigherSpinPlus (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix (spinPlus (q + 1))

/-- Negative ladder operator of spin `q / 2`, extended to complex coefficients. -/
noncomputable def mwHigherSpinMinus (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix (spinMinus (q + 1))

/-- First Cartesian spin component. -/
noncomputable def mwHigherSpinX (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (1 / 2 : ℂ) • (mwHigherSpinPlus q + mwHigherSpinMinus q)

/-- Second Cartesian spin component. -/
noncomputable def mwHigherSpinY (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (Complex.I / 2) • (mwHigherSpinMinus q - mwHigherSpinPlus q)

/-- Third Cartesian spin component. -/
noncomputable def mwHigherSpinZ (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix (spinZ (q + 1))

/-- The eigenvalue of the squared angular momentum in the spin-`q / 2` representation. -/
noncomputable def mwHigherSpinCasimir (q : ℕ) : ℝ := ((q : ℝ) / 2) * ((q : ℝ) / 2 + 1)

/-- Tensor lift of a single-site matrix in the product occupation basis. -/
noncomputable def mwHigherSpinSite {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (j : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  piTensor fun i => if i = j then A else 1

section Hamiltonian

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The unit-coupling ferromagnetic Hamiltonian on a finite list of bonds with
uniform longitudinal field. One term is counted for each bond index. -/
noncomputable def mwHigherSpinHamiltonian (q : ℕ) (src dst : A → V) (b : ℝ) :
    Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  let X (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
  let Y (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
  let Z (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
  (∑ e, -(X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
    ∑ i, (b : ℂ) • (-Z i)

/-- Magnetization per site of the finite Gibbs state, computed in a Hermitian
spectral basis with weights proportional to `exp (-β E)`. -/
noncomputable def mwHigherSpinMagnetization (q : ℕ) (src dst : A → V) (β b : ℝ)
    (hH : (mwHigherSpinHamiltonian q src dst b).IsHermitian) : ℝ :=
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let E := hH.eigenvalues
  let p := fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
  (mwAverage p (c (∑ i, mwHigherSpinSite i (mwHigherSpinZ q)))).re / (Fintype.card V : ℝ)

end Hamiltonian

/-- The two outgoing square-torus bonds are enumerated by two copies of the site set. -/
def mwSquareBondSource {L : ℕ}
    (e : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) : ZMod L × ZMod L :=
  e.elim id id

/-- The first copy lists horizontal bonds, the second copy vertical bonds. -/
def mwSquareBondTarget {L : ℕ}
    (e : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) : ZMod L × ZMod L :=
  e.elim (fun x => x + (1, 0)) (fun x => x + (0, 1))

/-- Gibbs magnetization of the concrete higher-spin Heisenberg ring. -/
noncomputable def mwHigherSpinRingMagnetization {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinHamiltonian q (id : ZMod L → ZMod L) (fun x => x + 1) b).IsHermitian) : ℝ :=
  mwHigherSpinMagnetization q id (fun x => x + 1) β b hH

/-- Gibbs magnetization of the concrete higher-spin square torus. -/
noncomputable def mwHigherSpinSquareMagnetization {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinHamiltonian q (mwSquareBondSource (L := L)) mwSquareBondTarget b).IsHermitian) : ℝ :=
  mwHigherSpinMagnetization q mwSquareBondSource mwSquareBondTarget β b hH

/-- The Cartesian spin operators from the ladder representation are Hermitian and
satisfy the rotation identities and the Casimir bound used by the Gibbs argument. -/
theorem mw_higher_spin_cartesian (q : ℕ) :
    (mwHigherSpinX q)ᴴ = mwHigherSpinX q ∧
    (mwHigherSpinY q)ᴴ = mwHigherSpinY q ∧
    (mwHigherSpinZ q)ᴴ = mwHigherSpinZ q ∧
    ⁅mwHigherSpinX q, mwHigherSpinY q⁆ = Complex.I • mwHigherSpinZ q ∧
    ⁅mwHigherSpinX q, mwHigherSpinZ q⁆ = (-Complex.I) • mwHigherSpinY q ∧
    mwHigherSpinX q * mwHigherSpinX q + mwHigherSpinY q * mwHigherSpinY q +
      mwHigherSpinZ q * mwHigherSpinZ q = (mwHigherSpinCasimir q : ℂ) • 1 := by
  sorry

/-- At arbitrary spin, the concrete tensor-product site spins obey the
finite-temperature Mermin–Wagner commutator laws and the local Casimir identity. -/
theorem mw_higher_spin_tensor_sites {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) :
    let X (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
    let Y (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
    let Z (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
    MWSpinSites X Y Z ∧
    (∀ i, (Y i)ᴴ = Y i) ∧
    (∀ i, (Z i)ᴴ = Z i) ∧
    (∀ i, X i * X i + Y i * Y i + Z i * Z i = (mwHigherSpinCasimir q : ℂ) • 1) := by
  sorry

section FiniteGibbs

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The concrete finite spin Hamiltonian is self-adjoint for every real field. -/
theorem mw_higher_spin_hamiltonian_hermitian (q : ℕ) (src dst : A → V) (b : ℝ) :
    (mwHigherSpinHamiltonian q src dst b).IsHermitian := by
  sorry

/-- Infrared budget for concrete higher-spin Gibbs magnetization. The only
mode-dependent inputs are unit modulus, orthogonality, and an upper bound
on the sum of squared differences across the finite exchange bonds. -/
theorem mw_higher_spin_finite_gibbs_budget [Nonempty V] {K : Type*} [Fintype K]
    (q : ℕ) (src dst : A → V) (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwHigherSpinHamiltonian q src dst b).IsHermitian)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k, (∑ e, ‖u k (src e) - u k (dst e)‖ ^ 2) ≤ (Fintype.card V : ℝ) * a k) :
    (mwHigherSpinMagnetization q src dst β b hH) ^ 2 * (∑ k, (b + a k)⁻¹) ≤
      β * Fintype.card V * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

end FiniteGibbs

/-- The positive-field ring bound is uniform in the number of sites. -/
theorem mw_higher_spin_ring_finite {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinHamiltonian q (id : ZMod L → ZMod L) (fun x => x + 1) b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinRingMagnetization q β b hH) ^ 2 * merminWagnerLineResolvent N a b ≤
      β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

/-- The positive-field square-torus bound is uniform in side length. -/
theorem mw_higher_spin_square_finite {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinHamiltonian q (mwSquareBondSource (L := L)) mwSquareBondTarget b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinSquareMagnetization q β b hH) ^ 2 * (a ^ 2 * merminWagnerSquareModes N a b) ≤
      β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

/-- The higher-spin Gibbs magnetization vanishes jointly at diverging length and
vanishing positive field on the ring, without a fixed-field thermodynamic limit. -/
theorem mw_higher_spin_ring_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinHamiltonian q (id : ZMod (n + 1) → ZMod (n + 1))
      (fun x => x + 1) (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinRingMagnetization q β (b n) (hH n)) atTop (𝓝 0) := by
  sorry

/-- The higher-spin Gibbs magnetization vanishes jointly at diverging side length
and vanishing positive field on the square torus. -/
theorem mw_higher_spin_square_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinHamiltonian q (mwSquareBondSource (L := n + 1))
      mwSquareBondTarget (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinSquareMagnetization q β (b n) (hH n)) atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
