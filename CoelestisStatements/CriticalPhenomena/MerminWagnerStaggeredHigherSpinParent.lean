import CoelestisStatements.CriticalPhenomena.MerminWagnerHigherSpinParent

/-!
# CP-11 · Higher-spin isotropic antiferromagnet in a staggered field

The local spin is `q / 2`. The exchange has positive sign in the Hamiltonian
with unit magnitude. A real profile of magnitude one couples to the local
third spin component as a longitudinal source. Even rings and square tori
use the parity character of the site or of the sum of the two coordinates.
The finite Gibbs bound and the zero-field limit apply to the resulting
staggered magnetization.
-/

set_option autoImplicit false
open Matrix Filter CertifiedGaps
open scoped Matrix ComplexConjugate BigOperators Topology

namespace Coelestis.CriticalPhenomena

section Hamiltonian

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- Unit-coupling antiferromagnetic exchange in a signed longitudinal source. -/
noncomputable def mwHigherSpinAntiferroHamiltonian (q : ℕ) (src dst : A → V)
    (σ : V → ℝ) (b : ℝ) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  let X (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
  let Y (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
  let Z (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
  (∑ e, (X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
    ∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i)

/-- Signed Gibbs magnetization of the antiferromagnet, divided by the number of sites. -/
noncomputable def mwHigherSpinAntiferroMagnetization (q : ℕ) (src dst : A → V)
    (σ : V → ℝ) (β b : ℝ) (hH : (mwHigherSpinAntiferroHamiltonian q src dst σ b).IsHermitian) : ℝ :=
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let E := hH.eigenvalues
  let p := fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
  (mwAverage p (c (∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)))).re /
    (Fintype.card V : ℝ)

end Hamiltonian

/-- Parity character at a site of an even periodic one-dimensional lattice. -/
def mwEvenRingSign {L : ℕ} (hL : 2 ∣ L) (x : ZMod L) : ℝ :=
  if ZMod.castHom hL (ZMod 2) x = 0 then 1 else -1

/-- Parity character of the coordinate sum on an even square torus. -/
def mwEvenSquareSign {L : ℕ} (hL : 2 ∣ L) (x : ZMod L × ZMod L) : ℝ :=
  mwEvenRingSign hL (x.1 + x.2)

/-- Gibbs magnetization of the concrete higher-spin antiferromagnetic ring in a staggered field. -/
noncomputable def mwHigherSpinStaggeredRingMagnetization {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinAntiferroHamiltonian q (id : ZMod L → ZMod L)
      (fun x => x + 1) (mwEvenRingSign hEven) b).IsHermitian) : ℝ :=
  mwHigherSpinAntiferroMagnetization q id (fun x => x + 1) (mwEvenRingSign hEven) β b hH

/-- Gibbs magnetization of the concrete higher-spin antiferromagnetic square torus in a staggered field. -/
noncomputable def mwHigherSpinStaggeredSquareMagnetization {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinAntiferroHamiltonian q (mwSquareBondSource (L := L))
      mwSquareBondTarget (mwEvenSquareSign hEven) b).IsHermitian) : ℝ :=
  mwHigherSpinAntiferroMagnetization q mwSquareBondSource mwSquareBondTarget (mwEvenSquareSign hEven) β b hH

/-- Checkerboard signs square to one and reverse across every nearest-neighbor bond. -/
theorem mw_even_checkerboard_signs {L : ℕ} (hL : 2 ∣ L) :
    (∀ x : ZMod L, mwEvenRingSign hL x ^ 2 = 1) ∧
    (∀ x : ZMod L, mwEvenRingSign hL (x + 1) = -mwEvenRingSign hL x) ∧
    (∀ x : ZMod L × ZMod L, mwEvenSquareSign hL x ^ 2 = 1) ∧
    (∀ x : ZMod L × ZMod L, mwEvenSquareSign hL (x + (1, 0)) = -mwEvenSquareSign hL x) ∧
    (∀ x : ZMod L × ZMod L, mwEvenSquareSign hL (x + (0, 1)) = -mwEvenSquareSign hL x) := by
  sorry

section FiniteGibbs

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The antiferromagnetic Hamiltonian with a real source profile is Hermitian. -/
theorem mw_higher_spin_antiferro_hermitian (q : ℕ) (src dst : A → V) (σ : V → ℝ) (b : ℝ) :
    (mwHigherSpinAntiferroHamiltonian q src dst σ b).IsHermitian := by
  sorry

/-- Infrared budget for the actual finite antiferromagnetic Gibbs state with a
unit-magnitude signed field. The exchange estimate uses both signs of the
two-site correlator, and the source term uses the signed one-site moment. -/
theorem mw_higher_spin_antiferro_gibbs_budget [Nonempty V] {K : Type*} [Fintype K]
    (q : ℕ) (src dst : A → V) (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwHigherSpinAntiferroHamiltonian q src dst σ b).IsHermitian)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k, (∑ e, ‖u k (src e) - u k (dst e)‖ ^ 2) ≤ (Fintype.card V : ℝ) * a k) :
    (mwHigherSpinAntiferroMagnetization q src dst σ β b hH) ^ 2 * (∑ k, (b + a k)⁻¹) ≤
      β * Fintype.card V * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

end FiniteGibbs

/-- The staggered-field ring bound is uniform in the number of sites. -/
theorem mw_higher_spin_staggered_ring_finite {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinAntiferroHamiltonian q (id : ZMod L → ZMod L)
      (fun x => x + 1) (mwEvenRingSign hEven) b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinStaggeredRingMagnetization hEven q β b hH) ^ 2 * merminWagnerLineResolvent N a b ≤
      β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

/-- The staggered-field square-torus bound is uniform in side length. -/
theorem mw_higher_spin_staggered_square_finite {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinAntiferroHamiltonian q (mwSquareBondSource (L := L))
      mwSquareBondTarget (mwEvenSquareSign hEven) b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinStaggeredSquareMagnetization hEven q β b hH) ^ 2 * (a ^ 2 * merminWagnerSquareModes N a b) ≤
      β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

/-- The staggered Gibbs magnetization vanishes on diverging even rings along
every eventually positive field sequence tending to zero. -/
theorem mw_higher_spin_staggered_ring_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinAntiferroHamiltonian q
      (id : ZMod (2 * (n + 1)) → ZMod (2 * (n + 1))) (fun x => x + 1)
      (mwEvenRingSign ⟨n + 1, rfl⟩) (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinStaggeredRingMagnetization ⟨n + 1, rfl⟩ q β (b n) (hH n))
      atTop (𝓝 0) := by
  sorry

/-- The staggered Gibbs magnetization vanishes on diverging even square tori
along every eventually positive field sequence tending to zero. -/
theorem mw_higher_spin_staggered_square_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinAntiferroHamiltonian q
      (mwSquareBondSource (L := 2 * (n + 1))) mwSquareBondTarget
      (mwEvenSquareSign ⟨n + 1, rfl⟩) (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinStaggeredSquareMagnetization ⟨n + 1, rfl⟩ q β (b n) (hH n))
      atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
