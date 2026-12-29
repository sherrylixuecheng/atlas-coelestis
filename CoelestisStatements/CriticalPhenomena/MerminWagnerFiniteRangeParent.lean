import CoelestisStatements.CriticalPhenomena.MerminWagnerStaggeredHigherSpinParent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# CP-11 · Signed-field infrared budget for finite-range exchange

Real exchange weights of either sign are allowed. The exchange double
commutator is bounded by the weighted squared Fourier differences using
absolute coupling values. For shifts on a periodic line or square torus,
that weighted sum is bounded by the squared momentum times the finite
second moment of the coupling displacements.
-/

set_option autoImplicit false
open Matrix Filter
open scoped Matrix ComplexConjugate BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- Add an integer displacement to a square-torus site, reducing both coordinates. -/
def mwFiniteRangeSquareShift {L : ℕ} (r : ℤ × ℤ) (x : ZMod L × ZMod L) : ZMod L × ZMod L :=
  (x.1 + (r.1 : ZMod L), x.2 + (r.2 : ZMod L))

section Weighted

variable {V A ι : Type*} [Fintype V] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Finite isotropic Heisenberg Hamiltonian with real exchange weights and a
longitudinal field profile. The exchange sign convention is `-J Sᵢ ⋅ Sⱼ`. -/
noncomputable def mwWeightedSignedHamiltonian (src dst : A → V) (J : A → ℝ)
    (σ : V → ℝ) (b : ℝ) (X Y Z : V → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (∑ e, (J e : ℂ) • -(X (src e) * X (dst e) + Y (src e) * Y (dst e) +
    Z (src e) * Z (dst e))) + ∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i)

end Weighted

section FiniteRange

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]

/-- Occupation-basis Hamiltonian for finitely many weighted displacements per
site. Each displacement label contributes once per site. -/
noncomputable def mwFiniteRangeHamiltonian (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (b : ℝ) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  mwWeightedSignedHamiltonian Prod.fst (fun e : V × D => shift e.1 e.2) (fun e => J e.2) σ b
    (fun i => mwHigherSpinSite i (mwHigherSpinX q))
    (fun i => mwHigherSpinSite i (mwHigherSpinY q))
    (fun i => mwHigherSpinSite i (mwHigherSpinZ q))

/-- Signed Gibbs magnetization per site of the concrete weighted model. -/
noncomputable def mwFiniteRangeMagnetization (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β b : ℝ) (hH : (mwFiniteRangeHamiltonian q shift J σ b).IsHermitian) : ℝ :=
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let E := hH.eigenvalues
  let p := fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
  (mwAverage p (c (∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)))).re /
    (Fintype.card V : ℝ)

end FiniteRange

section Weighted

variable {V A ι : Type*} [Fintype V] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Exact double-commutator identity for weighted isotropic exchange and a
site-dependent longitudinal source. -/
theorem mw_weighted_signed_double (src dst : A → V) (J : A → ℝ)
    (σ : V → ℝ) (b : ℝ) {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (u : V → ℂ) :
    ⁅mwSpinMode u X, ⁅mwWeightedSignedHamiltonian src dst J σ b X Y Z,
      (mwSpinMode u X)ᴴ⁆⁆ =
      (∑ e, (J e : ℂ) • (((‖u (src e) - u (dst e)‖ ^ 2 : ℝ) : ℂ) •
        (Y (src e) * Y (dst e) + Z (src e) * Z (dst e)))) +
      ∑ i, ((b * σ i : ℝ) : ℂ) • (((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i) := by
  sorry

/-- A uniform local Gibbs second-moment bound controls the weighted double
commutator through absolute exchange weights. It applies without a common sign
for the couplings. -/
theorem mw_weighted_signed_double_le (src dst : A → V) (J : A → ℝ)
    (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (b : ℝ) (hb : 0 ≤ b)
    {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hpTotal : ∑ i, p i = 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hY : ∀ i, (Y i)ᴴ = Y i) (hZ : ∀ i, (Z i)ᴴ = Z i)
    (hYY : ∀ i, (mwAverage p (Y i * Y i)).re ≤ B)
    (hZZ : ∀ i, (mwAverage p (Z i * Z i)).re ≤ B)
    (u : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    (mwAverage p ⁅mwSpinMode u X, ⁅mwWeightedSignedHamiltonian src dst J σ b X Y Z,
      (mwSpinMode u X)ᴴ⁆⁆).re ≤
      2 * (1 + B) * ((Fintype.card V : ℝ) * b +
        ∑ e, |J e| * ‖u (src e) - u (dst e)‖ ^ 2) := by
  sorry

/-- Uniform finite Gibbs infrared budget for signed magnetization with weighted
isotropic exchange. The positive dispersion upper bound is normalized per site. -/
theorem mw_weighted_signed_gibbs_budget [DecidableEq V] [Nonempty V] {K : Type*} [Fintype K]
    (src dst : A → V) (J : A → ℝ) (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (p E : ι → ℝ) (hp : ∀ i, 0 < p i) (hpTotal : ∑ i, p i = 1)
    (hgibbs : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (hEnergy : mwWeightedSignedHamiltonian src dst J σ b X Y Z = diagonal (fun i => (E i : ℂ)))
    (B : ℝ) (hB : 0 ≤ B)
    (hY : ∀ i, (Y i)ᴴ = Y i) (hZ : ∀ i, (Z i)ᴴ = Z i)
    (hYY : ∀ i, (mwAverage p (Y i * Y i)).re ≤ B)
    (hZZ : ∀ i, (mwAverage p (Z i * Z i)).re ≤ B)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k, (∑ e, |J e| * ‖u k (src e) - u k (dst e)‖ ^ 2) ≤ (Fintype.card V : ℝ) * a k) :
    let m := (mwAverage p (∑ i, (σ i : ℂ) • Z i)).re / (Fintype.card V : ℝ)
    m ^ 2 * (∑ k, (b + a k)⁻¹) ≤ β * Fintype.card V * (2 * (1 + B)) * B := by
  sorry

end Weighted

/-- A finite displacement list on the ring has quadratic Fourier dispersion
with coefficient equal to the absolute-coupling second moment. -/
theorem mw_ring_exchange_second_moment {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (J : D → ℝ) (r : D → ℤ) (n : ℤ) (x : ZMod L) :
    let t := 2 * Real.pi / (L : ℝ)
    (∑ j, |J j| * ‖mwRingCharacter (n : ZMod L) x -
      mwRingCharacter (n : ZMod L) (x + (r j : ZMod L))‖ ^ 2) ≤
      (∑ j, |J j| * (r j : ℝ) ^ 2) * (t * (n : ℝ)) ^ 2 := by
  sorry

/-- A finite displacement list on the square torus has quadratic Fourier
dispersion controlled by the absolute-coupling Euclidean second moment. -/
theorem mw_square_exchange_second_moment {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (J : D → ℝ) (r : D → ℤ × ℤ) (n m : ℤ) (x : ZMod L × ZMod L) :
    let t := 2 * Real.pi / (L : ℝ)
    let k : ZMod L × ZMod L := (n, m)
    (∑ j, |J j| * ‖mwTorusCharacter k x -
      mwTorusCharacter k (mwFiniteRangeSquareShift (r j) x)‖ ^ 2) ≤
      (∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)) *
        (t ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
  sorry

section FiniteRange

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]

/-- The real weighted Heisenberg Hamiltonian is Hermitian at every field strength. -/
theorem mw_finite_range_hermitian (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (b : ℝ) : (mwFiniteRangeHamiltonian q shift J σ b).IsHermitian := by
  sorry

/-- The weighted infrared budget for the actual arbitrary-spin Gibbs state.
The mode estimate is only required at one site at a time, uniformly in position. -/
theorem mw_finite_range_gibbs_budget [Nonempty V] {K : Type*} [Fintype K]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q shift J σ b).IsHermitian)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k x, (∑ j, |J j| * ‖u k x - u k (shift x j)‖ ^ 2) ≤ a k) :
    (mwFiniteRangeMagnetization q shift J σ β b hH) ^ 2 * (∑ k, (b + a k)⁻¹) ≤
      β * Fintype.card V * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

end FiniteRange

/-- Finite-range ring Gibbs magnetization obeys the infrared budget with an
explicit squared-displacement exchange moment. -/
theorem mw_finite_range_ring_budget {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (σ : ZMod L → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q (fun (x : ZMod L) j => x + (r j : ZMod L)) J σ b).IsHermitian) :
    let t := 2 * Real.pi / (L : ℝ)
    let M := ∑ j, |J j| * (r j : ℝ) ^ 2
    (mwFiniteRangeMagnetization q (fun x j => x + (r j : ZMod L)) J σ β b hH) ^ 2 *
        (∑ k : ZMod L, (b + M * (t * (k.val : ℝ)) ^ 2)⁻¹) ≤
      β * L * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

/-- Finite-range square-torus Gibbs magnetization obeys the infrared budget
with an explicit squared-displacement exchange moment. -/
theorem mw_finite_range_square_budget {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (σ : ZMod L × ZMod L → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q (fun (x : ZMod L × ZMod L) j =>
      mwFiniteRangeSquareShift (r j) x) J σ b).IsHermitian) :
    let t := 2 * Real.pi / (L : ℝ)
    let M := ∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)
    (mwFiniteRangeMagnetization q (fun (x : ZMod L × ZMod L) j => mwFiniteRangeSquareShift (r j) x)
      J σ β b hH) ^ 2 *
        (∑ k : ZMod L × ZMod L, (b + M * (t ^ 2 * ((k.1.val : ℝ) ^ 2 + (k.2.val : ℝ) ^ 2)))⁻¹) ≤
      β * (L : ℝ) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  sorry

/-- The actual finite-range ring Gibbs magnetization tends to zero jointly
along any divergent sequence of lengths and eventually positive fields tending
to zero. The signed profile may vary with the length. -/
theorem mw_finite_range_ring_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, ZMod (N n + 1) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwFiniteRangeHamiltonian q (fun (x : ZMod (N n + 1)) j =>
      x + (r j : ZMod (N n + 1))) J (σ n) (b n)).IsHermitian) :
    Tendsto (fun n => mwFiniteRangeMagnetization q (fun (x : ZMod (N n + 1)) j =>
      x + (r j : ZMod (N n + 1))) J (σ n) β (b n) (hH n)) atTop (𝓝 0) := by
  sorry

/-- The actual finite-range square-torus Gibbs magnetization tends to zero
jointly along any divergent sequence of side lengths and eventually positive
fields tending to zero. The signed profile may vary with the side length. -/
theorem mw_finite_range_square_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, ZMod (N n + 1) × ZMod (N n + 1) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwFiniteRangeHamiltonian q (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j =>
      mwFiniteRangeSquareShift (r j) x) J (σ n) (b n)).IsHermitian) :
    Tendsto (fun n => mwFiniteRangeMagnetization q (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j =>
      mwFiniteRangeSquareShift (r j) x) J (σ n) β (b n) (hH n)) atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
