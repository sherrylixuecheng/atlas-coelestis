import CoelestisStatements.NuclearPhysics.IsobaricMultipletMass
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# NP-18 · Second-order mixing of two equal-isospin multiplets

The two multiplets share the same nonzero raising coefficients. Complex amplitudes are
represented by real and imaginary parts on two copies of the real weight space for each
multiplet. The full perturbation preserves each paired weight sector and its triple
commutator with the full raising operator vanishes. Compressing to the real and imaginary
parts of the off-diagonal coupling gives the first-order quadratic law on each copy.

At each weight the Hermitian two-state Hamiltonian has unperturbed levels `e₀ < e₁`,
real diagonal perturbations `a,b`, complex lower-left coupling `z`, and strength `strength`.
The exact diagonal gap is `e₁ − e₀ + strength(b−a)`. The second-order coefficient about the
lower unperturbed level is `−|z|²/(e₁−e₀)`. Inserting the quadratic coupling gives the
explicit cubic and quartic coefficients of the mixed mass shift. The model is confined to
two equal-isospin multiplets and does not model unequal isospins or multiple gaps.

Catalogue id: NP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex Filter Matrix Topology
open scoped ComplexConjugate

/-- Two complex multiplet amplitudes represented as four copies of the real weight space. -/
abbrev IsobaricPairSpace (V : Type*) := (V × V) × (V × V)

/-- Realification of the lower and upper amplitudes at one weight vector. -/
def isobaricPairState {V : Type*} [SMul ℝ V] (s : V) (u v : ℂ) : IsobaricPairSpace V :=
  ((u.re • s, u.im • s), (v.re • s, v.im • s))

/-- The full raising operator acts by the same real weight operator in every copy. -/
def isobaricPairRaise {V : Type*} [AddCommGroup V] [Module ℝ V]
    (raise : Module.End ℝ V) : Module.End ℝ (IsobaricPairSpace V) :=
  (raise.prodMap raise).prodMap (raise.prodMap raise)

/-- The charge-preserving Hermitian matrix in one paired sector. -/
noncomputable def isobaricMixedBlock (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((e₀ + strength * a : ℝ) : ℂ), (strength : ℂ) * conj z;
    (strength : ℂ) * z, ((e₁ + strength * b : ℝ) : ℂ)]

/-- The exact diagonal separation at strength `strength`, retaining diagonal shifts. -/
noncomputable def isobaricMixedGap (e₀ e₁ a b strength : ℝ) : ℝ := e₁ - e₀ + strength * (b - a)

/-- The square-root discriminant of the two-state Hamiltonian. -/
noncomputable def isobaricMixedDiscriminant (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : ℝ :=
  Real.sqrt ((isobaricMixedGap e₀ e₁ a b strength) ^ 2 + 4 * strength ^ 2 * Complex.normSq z)

/-- Lower exact eigenvalue of the two-state Hamiltonian. -/
noncomputable def isobaricMixedLower (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : ℝ :=
  e₀ + strength * a + (isobaricMixedGap e₀ e₁ a b strength - isobaricMixedDiscriminant e₀ e₁ a b z strength) / 2

/-- Upper exact eigenvalue of the two-state Hamiltonian. -/
noncomputable def isobaricMixedUpper (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : ℝ :=
  e₀ + strength * a + (isobaricMixedGap e₀ e₁ a b strength + isobaricMixedDiscriminant e₀ e₁ a b z strength) / 2

/-- The explicit real quartic from the squared modulus of a quadratic coupling. -/
noncomputable def isobaricMixQuartic (A B C : ℂ) (gap t : ℝ) : ℝ :=
  -(Complex.normSq A + 2 * (A * conj B).re * t +
    (Complex.normSq B + 2 * (A * conj C).re) * t ^ 2 +
    2 * (B * conj C).re * t ^ 3 + Complex.normSq C * t ^ 4) / gap

/-- Compression of the actual full rank condition forces the coupling's real and imaginary
parts to be quadratic in the same centered isospin projection. -/
theorem isobaric_equal_ladders_coupling_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (raise : Module.End ℝ V) (K : Module.End ℝ (IsobaricPairSpace V))
    (state : ℕ → V) (ladder : ℕ → ℝ) (z : ℕ → ℂ)
    (hState : ∀ i ≤ n, state i ≠ 0) (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hCoupling : ∀ i ≤ n, (K (isobaricPairState (state i) 1 0)).2 =
      ((z i).re • state i, (z i).im • state i))
    (hRank : ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, K⁆⁆⁆ = 0) :
    ∃ A B C : ℂ, ∀ i ≤ n,
      let t := (i : ℝ) - (n : ℝ) / 2
      z i = A + B * (t : ℂ) + C * (t : ℂ) ^ 2 := by
  sorry

/-- The actual paired sector of the full realified Hamiltonian acts by the displayed
Hermitian matrix on its complex amplitudes. -/
theorem isobaric_mixed_block_realization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H₀ K : Module.End ℝ (IsobaricPairSpace V)) (s : V) (e₀ e₁ a b : ℝ) (z : ℂ)
    (hUnperturbed : ∀ u v : ℂ, H₀ (isobaricPairState s u v) =
      isobaricPairState s ((e₀ : ℂ) * u) ((e₁ : ℂ) * v))
    (hPerturbation : ∀ u v : ℂ, K (isobaricPairState s u v) =
      isobaricPairState s ((a : ℂ) * u + conj z * v) (z * u + (b : ℂ) * v))
    (strength : ℝ) (p : Fin 2 → ℂ) :
    let q := (isobaricMixedBlock e₀ e₁ a b z strength).mulVec p
    (H₀ + strength • K) (isobaricPairState s (p 0) (p 1)) = isobaricPairState s (q 0) (q 1) := by
  sorry

/-- The exact characteristic polynomial has the two displayed real roots, in the stated order. -/
theorem isobaric_mixed_block_charpoly (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) :
    let lo := isobaricMixedLower e₀ e₁ a b z strength
    let hi := isobaricMixedUpper e₀ e₁ a b z strength
    lo ≤ hi ∧ (isobaricMixedBlock e₀ e₁ a b z strength).charpoly =
      (Polynomial.X - Polynomial.C (lo : ℂ)) * (Polynomial.X - Polynomial.C (hi : ℂ)) := by
  sorry

/-- Rationalization retains the shifted diagonal separation at finite strength, and the
punctured second-order limit uses the positive unperturbed gap. -/
theorem isobaric_mixed_lower_second_order {e₀ e₁ : ℝ} (hGap : e₀ < e₁) (a b : ℝ) (z : ℂ) :
    let W := isobaricMixedGap e₀ e₁ a b
    let D := isobaricMixedDiscriminant e₀ e₁ a b z
    let rem := fun strength => (isobaricMixedLower e₀ e₁ a b z strength - (e₀ + strength * a)) / strength ^ 2
    (∀ strength, strength ≠ 0 → 0 < W strength → rem strength = -(2 * Complex.normSq z) / (D strength + W strength)) ∧
    Tendsto rem (𝓝[≠] (0 : ℝ)) (𝓝 (-Complex.normSq z / (e₁ - e₀))) := by
  sorry

/-- The quadratic coupling and quartic second-order coefficient both belong to the actual
full Hamiltonian restricted to each paired weight sector. The lower exact block eigenvalue
is attained by a nonzero state in that sector for every strength. -/
theorem isobaric_equal_ladders_mixing_quartic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (raise : Module.End ℝ V) (H₀ K : Module.End ℝ (IsobaricPairSpace V))
    (state : ℕ → V) (ladder a b : ℕ → ℝ) (z : ℕ → ℂ) {e₀ e₁ : ℝ} (hGap : e₀ < e₁)
    (hState : ∀ i ≤ n, state i ≠ 0) (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hUnperturbed : ∀ i ≤ n, ∀ u v : ℂ, H₀ (isobaricPairState (state i) u v) =
      isobaricPairState (state i) ((e₀ : ℂ) * u) ((e₁ : ℂ) * v))
    (hPerturbation : ∀ i ≤ n, ∀ u v : ℂ, K (isobaricPairState (state i) u v) =
      isobaricPairState (state i) ((a i : ℂ) * u + conj (z i) * v) (z i * u + (b i : ℂ) * v))
    (hRank : ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, K⁆⁆⁆ = 0) :
    ∃ A B C : ℂ, ∀ i ≤ n,
      let t := (i : ℝ) - (n : ℝ) / 2
      let lo := isobaricMixedLower e₀ e₁ (a i) (b i) (z i)
      z i = A + B * (t : ℂ) + C * (t : ℂ) ^ 2 ∧
      (∀ strength : ℝ, ∃ u v : ℂ, let ψ := isobaricPairState (state i) u v
        ψ ≠ 0 ∧ (H₀ + strength • K) ψ = lo strength • ψ) ∧
      Tendsto (fun strength => (lo strength - (e₀ + strength * a i)) / strength ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (isobaricMixQuartic A B C (e₁ - e₀) t)) := by
  sorry

end Coelestis.NuclearPhysics
