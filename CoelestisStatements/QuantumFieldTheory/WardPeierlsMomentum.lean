import CoelestisStatements.QuantumFieldTheory.WardLatticeBackground

/-!
# QF-158 · A continuous Peierls twist and the longitudinal momentum vertex

For finitely many sites and configurations, twist each link by the real
momentum parameter times the coordinate difference. The vertex is the
incoming inverse kernel times the divided difference of the endpoint
phase. Its value at zero transfer is the infinitesimal phase response.
The partition sum and the full propagator at zero twist are nonsingular.

Diagonal conjugation preserves the determinant weights and transports the
full inverse. The phase difference then gives the contracted identity.
Differentiation at zero transfer gives the commutator and continuity.
For a translation-invariant kernel with internal labels, the origin row
gives a Fourier symbol with the specified real displacement representatives.
These representatives define an interpolation between periodic momenta.
The interpolation need not preserve translation invariance at other twists.
No infinite-volume limit or identification with a continuum QED vertex is used.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Full two-point matrix in a constant longitudinal background. -/
noncomputable def wardTwist (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p : ℝ) : Matrix ι ι ℂ :=
  wardFullPropagator w D (fun i j => p * (x i - x j))

/-- Endpoint phase response per unit transfer, with the incoming kernel held fixed. -/
noncomputable def wardTwistVertex (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p q : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    dslope (fun t : ℝ => Complex.exp (Complex.I * ((x i : ℂ) - x j) * t)) 0 q *
      (wardTwist w D x p)⁻¹ i j

/-- The phase response contracts to the difference of the actual inverse
propagators and is continuous at zero transfer. -/
theorem ward_peierls_momentum_vertex (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p : ℝ) (hZ : ∑ s, w s * (D s).det ≠ 0)
    (hS : IsUnit (wardTwist w D x 0).det) :
    (∀ k : ℝ, ∑ s, w s * (wardPeierls (D s) (fun i j => k * (x i - x j))).det ≠ 0) ∧
    (∀ k, wardTwist w D x k * (wardTwist w D x k)⁻¹ = 1 ∧
      (wardTwist w D x k)⁻¹ * wardTwist w D x k = 1) ∧
    (∀ k : ℝ, ∀ i j, (wardTwist w D x k)⁻¹ i j =
      Complex.exp (Complex.I * ((x i : ℂ) - x j) * k) * (wardTwist w D x 0)⁻¹ i j) ∧
    (∀ q : ℝ, (q : ℂ) • wardTwistVertex w D x p q =
      (wardTwist w D x (p + q))⁻¹ - (wardTwist w D x p)⁻¹) ∧
    ContinuousAt (wardTwistVertex w D x p) 0 ∧
    HasDerivAt (fun k => (wardTwist w D x k)⁻¹) (wardTwistVertex w D x p 0) p := by
  sorry

/-- The zero-transfer vertex is the position commutator of the incoming
inverse, including the factor of i from the Peierls phase. -/
theorem ward_peierls_forward_commutator (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (x : ι → ℝ) (p : ℝ) :
    wardTwistVertex w D x p 0 =
      Complex.I • (Matrix.diagonal (fun i => (x i : ℂ)) * (wardTwist w D x p)⁻¹ -
        (wardTwist w D x p)⁻¹ * Matrix.diagonal (fun i => (x i : ℂ))) := by
  sorry

/-- Sum the origin row over cells, retaining both internal indices. -/
def wardOriginBlock {G n : Type*} [Fintype G] [AddCommGroup G]
    (M : Matrix (G × n) (G × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun a b => ∑ r, M (0, a) (r, b)

/-- At a momentum whose phase is a character, the origin block is the
Fourier multiplier of the translation-invariant inverse kernel. The
real displacement lift specifies the vertex at arbitrary transfers. -/
theorem ward_peierls_fourier_vertex {G n : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] [Fintype n] [DecidableEq n]
    (w : σ → ℂ) (D : σ → Matrix (G × n) (G × n) ℂ) (x : G → ℝ) (p : ℝ)
    (hZ : ∑ s, w s * (D s).det ≠ 0)
    (hS : IsUnit (wardTwist w D (fun i => x i.1) 0).det)
    (hTrans : ∀ r s a b, (wardTwist w D (fun i => x i.1) 0)⁻¹ (r, a) (s, b) =
      (wardTwist w D (fun i => x i.1) 0)⁻¹ (0, a) (s - r, b))
    (χ : AddChar G ℂ)
    (hχ : ∀ r, χ r = Complex.exp (Complex.I * ((x 0 : ℂ) - x r) * p)) :
    let K (k : ℝ) := wardOriginBlock (wardTwist w D (fun i => x i.1) k)⁻¹
    let Γ (q : ℝ) := wardOriginBlock (wardTwistVertex w D (fun i => x i.1) p q)
    (∀ r a b, ∑ s, (wardTwist w D (fun i => x i.1) 0)⁻¹ (r, a) (s, b) * χ s =
      χ r * K p a b) ∧
    (∀ q : ℝ, (q : ℂ) • Γ q = K (p + q) - K p) ∧
    ContinuousAt Γ 0 ∧ HasDerivAt K (Γ 0) p := by
  sorry

end Coelestis.QuantumFieldTheory
