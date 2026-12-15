module

public import AsteroidPairs.EuclideanGeometry

public section

/-!
# Exclusion Windows: Euclidean effective-potential guard (preparatory)

A nonzero angular-momentum lower bound enforces a lower bound for
the kinetic energy at a *specific positive guard radius*. This is an
algebraic, norm-consistent physical L² statement. It does not posit a
uniform bound on speed, and it does not bound speed a posteriori.

The theorem below is intentionally pointwise. To obtain an Exclusion
Window from initial data, the project must still derive the energy and
angular-momentum budgets on the portion of a trajectory preceding a
first guard crossing, establish the continuation/first-exit step, and
certify the external-force envelope from the physical scenarios.

No new numbered research result or astronomical validation is claimed.
The optional sharp Palomar constant is not imported.
-/

namespace AsteroidPairs

/-- At separation radius ρ > 0, a Euclidean angular-momentum lower
bound hmin >= 0 forces the usual effective-potential lower bound

  hmin² / (2 ρ²) - μ / ρ <= speed² / 2 - μ / radius.

The statement is entirely algebraic and does not assume any speed
bound or any sign restriction on μ. The physical L² cross-product
inequality is essential: a Cartesian/sup norm replacement would not
preserve the sharp unit cross-product constant. -/
theorem effective_potential_lower_at_guard
    (q v : PhysicalVec3) (μ ρ hmin : ℝ)
    (hρ : 0 < ρ)
    (hguard : ‖q‖ = ρ)
    (hhmin : 0 ≤ hmin)
    (hangular : hmin ≤ ‖physicalCross q v‖) :
    hmin ^ 2 / (2 * ρ ^ 2) - μ / ρ ≤
      ‖v‖ ^ 2 / 2 - μ / ‖q‖ := by
  have hcross : ‖physicalCross q v‖ ≤ ‖q‖ * ‖v‖ :=
    physicalCross_norm_le q v
  have hangular' : hmin ≤ ρ * ‖v‖ := by
    calc
      hmin ≤ ‖physicalCross q v‖ := hangular
      _ ≤ ‖q‖ * ‖v‖ := hcross
      _ = ρ * ‖v‖ := by rw [hguard]
  have hangular'' : hmin ≤ ‖v‖ * ρ := by
    calc
      hmin ≤ ρ * ‖v‖ := hangular'
      _ = ‖v‖ * ρ := mul_comm _ _
  have hratio : hmin / ρ ≤ ‖v‖ :=
    (div_le_iff₀ hρ).2 hangular''
  have hratio_nonneg : 0 ≤ hmin / ρ :=
    div_nonneg hhmin (le_of_lt hρ)
  have hsq : (hmin / ρ) ^ 2 ≤ ‖v‖ ^ 2 := by
    have hprod :
        0 ≤ (‖v‖ - hmin / ρ) * (‖v‖ + hmin / ρ) :=
      mul_nonneg (sub_nonneg.mpr hratio)
        (add_nonneg (norm_nonneg v) hratio_nonneg)
    nlinarith only [hprod]
  have heq : hmin ^ 2 / (2 * ρ ^ 2) = (hmin / ρ) ^ 2 / 2 := by
    have hρne : ρ ≠ 0 := ne_of_gt hρ
    field_simp [hρne]
    <;> ring
  calc
    hmin ^ 2 / (2 * ρ ^ 2) - μ / ρ =
        (hmin / ρ) ^ 2 / 2 - μ / ρ := by rw [heq]
    _ ≤ ‖v‖ ^ 2 / 2 - μ / ρ := by linarith only [hsq]
    _ = ‖v‖ ^ 2 / 2 - μ / ‖q‖ := by rw [hguard]

/-- At a positive guard radius, a certified upper energy budget
strictly below the effective-potential threshold excludes contact.

The angular-momentum and energy budgets are independent hypotheses:
deriving them from initial data *up to the first crossing* is the
remaining dynamical task, not part of this algebraic lemma. -/
theorem no_guard_contact_of_energy_angular_budgets
    (q v : PhysicalVec3) (μ ρ hmin Emax : ℝ)
    (hρ : 0 < ρ)
    (hhmin : 0 ≤ hmin)
    (hangular : hmin ≤ ‖physicalCross q v‖)
    (henergy : ‖v‖ ^ 2 / 2 - μ / ‖q‖ ≤ Emax)
    (hgap : Emax < hmin ^ 2 / (2 * ρ ^ 2) - μ / ρ) :
    ‖q‖ ≠ ρ := by
  intro hguard
  have hlower :=
    effective_potential_lower_at_guard q v μ ρ hmin
      hρ hguard hhmin hangular
  linarith only [hlower, henergy, hgap]

end AsteroidPairs
