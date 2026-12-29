import CoelestisStatements.Microstructure.AllenCahnRadialAnnulusConjugation

/-!
# MK-14 · Nonlinear forcing bounds for the conjugated radial equation

Clamp the physical Allen–Cahn field to a bounded interval only inside
the cubic reaction. The clipped source and the original source agree
whenever the physical field lies in that interval. The positive
radial weight cancels in the difference of reaction terms, giving a
uniform Lipschitz estimate in the conjugated unknown away from the
origin. The corresponding amplitude bound controls the source on a
supremum-norm ball. A pure constant phase near a positive endpoint
gives zero source there when the conjugated unknown vanishes.

These bounds concern the forcing term for a prospective Dirichlet heat
integral equation. The interval heat construction and subsequent
existence and regularity arguments are separate. The radial
sharp-interface setting is that of Evans, Soner and Souganidis (1992),
`evans1992phase`, doi:10.1002/cpa.3160450903.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped Topology

namespace Coelestis.Microstructure

/-- The conjugated source with the physical field clipped only in its cubic reaction. -/
noncomputable def allenCahnAnnulusClippedSource (ε m M : ℝ) (f : ℝ → ℝ)
    (x z : ℝ) : ℝ :=
  let w := x ^ (-m / 2)
  let u := max (-M) (min M (f x + w * z))
  m * (2 - m) / (4 * x ^ 2) * z +
    (deriv (deriv f) x + m / x * deriv f x + 1 / ε ^ 2 * (u - u ^ 3)) / w

/-- Clipping has no effect in the physical interval where the untruncated
source is evaluated. -/
theorem allenCahn_annulus_clipped_source_eq (ε m M : ℝ) (f : ℝ → ℝ) (x z : ℝ)
    (hRange : |f x + x ^ (-m / 2) * z| ≤ M) :
    allenCahnAnnulusClippedSource ε m M f x z = allenCahnAnnulusLiftSource ε m f x z := by
  sorry

/-- A single constant bounds source differences at every radius
at least `a`. The magnitude bound supplies the source estimate on
a supremum-norm ball about zero. -/
theorem allenCahn_annulus_clipped_source_bounds (ε m M a : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hε : 0 < ε) :
    let L := |m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2
    (∀ x ≥ a, ∀ z z', |allenCahnAnnulusClippedSource ε m M f x z -
        allenCahnAnnulusClippedSource ε m M f x z'| ≤ L * |z - z'|) ∧
    ∀ x ≥ a, ∀ z, |allenCahnAnnulusClippedSource ε m M f x z| ≤
      |allenCahnAnnulusClippedSource ε m M f x 0| + L * |z| := by
  sorry

/-- At a pure phase whose lift is constant in a neighborhood, the clipped
forcing vanishes for zero conjugated Dirichlet value. -/
theorem allenCahn_annulus_clipped_source_pure_endpoint (ε m M : ℝ) (f : ℝ → ℝ)
    (x σ : ℝ) (hM : 1 ≤ M) (hσ : σ = -1 ∨ σ = 1)
    (hPhase : f =ᶠ[𝓝 x] (fun _ => σ)) :
    allenCahnAnnulusClippedSource ε m M f x 0 = 0 := by
  sorry

end Coelestis.Microstructure
