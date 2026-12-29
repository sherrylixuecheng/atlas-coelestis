import CoelestisStatements.Response.ClosedShellTDHFLinearization
import CoelestisStatements.Response.RPACasidaPoleExpansion

/-!
# RS-09 · Monochromatic forcing of the linearized closed-shell TDHF equation

The time-domain equation can be written for any real virtual–occupied
drive. A real symmetric one-body perturbation realizes that drive as a
Hermitian cosine potential in the closed-shell commutator. Away from the Casida spectrum the
linearized equation has a single-frequency real tangent, with uniquely
determined cosine and sine amplitudes at nonzero real frequency. The
in-phase directional response is the weighted Casida resolvent.

The proof evaluates the actual perturbation commutator at the occupied
reference and uses the unique driven RPA amplitudes. Differentiating the
sinusoidal profiles proves the time-domain equations. Evaluating those
equations at zero and at a quarter period identifies both phase pairs.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix MatrixOrder

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The Hermitian one-body perturbation with sign convention −V cos(ωt). -/
noncomputable def closedShellTDHFCosinePerturbation
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℂ :=
  Matrix.of fun p q => (-(Real.cos (ω * t) * V p q) : ℝ)

/-- A real occupied–virtual profile with one cosine and one sine component. -/
noncomputable def closedShellTDHFHarmonicProfile
    (ω : ℝ) (c s : v × o → ℝ) (t : ℝ) : v × o → ℝ :=
  Real.cos (ω * t) • c + Real.sin (ω * t) • s

/-- The linearized time-domain equation for the real and imaginary parts of
the occupied–virtual tangent, with the one-body cosine force. -/
def IsClosedShellTDHFForcedResponse
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω : ℝ) (x y : ℝ → v × o → ℝ) : Prop :=
  let A := closedShellTDHFBlockA ε g
  let B := closedShellTDHFBlockB g
  ∀ (t : ℝ) (i : v × o),
    HasDerivAt (fun u => x u i) (((A - B) *ᵥ y t) i) t ∧
    HasDerivAt (fun u => y u i)
      (-((A + B) *ᵥ x t) i + Real.cos (ω * t) * voBlock V i) t

/-- The actual perturbation commutator is the pure imaginary cosine force
in virtual–occupied coordinates. -/
theorem closedShellTDHF_cosine_force_vo
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω t : ℝ) (hV : V.IsSymm) :
    let W := closedShellTDHFCosinePerturbation V ω t
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    W.IsHermitian ∧ ∀ a i, ((-Complex.I) • (W * P - P * W)) (Sum.inr a) (Sum.inl i) =
      Complex.mk 0 (Real.cos (ω * t) * voBlock V (a, i)) := by
  sorry

/-- Off resonance the linearized closed-shell field has a time-harmonic
solution with unique single-frequency coefficients and the Casida response. -/
theorem closedShellTDHF_exists_unique_harmonic_response
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (ω : ℝ) (hV : V.IsSymm) (hω : ω ≠ 0)
    (hS : (closedShellTDHFBlockA ε g - closedShellTDHFBlockB g).PosDef)
    (hOff : IsUnit (QM.ManyBody.casidaMatrix (closedShellTDHFBlockA ε g) (closedShellTDHFBlockB g) -
      ω ^ 2 • (1 : Matrix (v × o) (v × o) ℝ))) :
    ∃ s d : v × o → ℝ,
      IsClosedShellTDHFForcedResponse ε g V ω
        (closedShellTDHFHarmonicProfile ω s 0) (closedShellTDHFHarmonicProfile ω 0 (-d)) ∧
      (∀ xc xs yc ys : v × o → ℝ,
        IsClosedShellTDHFForcedResponse ε g V ω
          (closedShellTDHFHarmonicProfile ω xc xs) (closedShellTDHFHarmonicProfile ω yc ys) →
        xc = s ∧ xs = 0 ∧ yc = 0 ∧ ys = -d) ∧
      (∀ t, 4 * (voBlock V ⬝ᵥ closedShellTDHFHarmonicProfile ω s 0 t) =
        Real.cos (ω * t) * rpaCasidaSpectralResponse
          (closedShellTDHFBlockA ε g) (closedShellTDHFBlockB g) (voBlock V) (ω ^ 2)) ∧
      ∀ t : ℝ,
        let W := closedShellTDHFCosinePerturbation V ω t
        let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
        W.IsHermitian ∧ ∀ a i, ((-Complex.I) • (W * P - P * W)) (Sum.inr a) (Sum.inl i) =
          Complex.mk 0 (Real.cos (ω * t) * voBlock V (a, i)) := by
  sorry

end Coelestis.Response
