import Stoodfast.Chemistry.DebyeHuckel
import Mathlib.Tactic

/-!
# EC-20 · Debye–Hückel–Onsager limiting molar conductivity

A single fully dissociated 1:1 electrolyte at fixed temperature, permittivity, and viscosity,
in the weak-field (linear-response) regime. Conductivity here means the zero-field response;
finite-field behavior is not represented. Write ε = ε₀ εᵣ for absolute permittivity. With
concentration c in mol m⁻³, the ionic strength is c as well, so the inverse Debye length κ is
Stoodfast's Debye–Hückel screening constant at c. The `lambdaPlus` and `lambdaMinus` inputs are
limiting ionic molar conductivities in S m² mol⁻¹. Lean documents these SI units in prose; its
real-valued types do not carry dimensions.

The leading-order model takes as input the electrophoretic decrease N_A e² κ/(6πη) per ion
and the fractional relaxation-field decrease (e²/(12πε k_B T)) q κ/(1 + √q) with q = 1/2.
These are the SI forms of Robinson and Stokes, *Electrolyte Solutions*, §7, equations
(7.9), (7.10), and (7.25)–(7.29), which describe the Onsager (1927) limiting law.
Adding the two ionic contributions and factoring κ gives the Kohlrausch line in √c.
The slope remains the same with an o(√c) remainder, and the limiting conductivity is the
sum of the two independent ionic conductivities. The microscopic derivation of the input
corrections, finite-size effects, and ion association are outside this model.
-/

namespace Coelestis.Electrochemistry

open Filter Stoodfast.Chemistry.DebyeHuckel
open scoped Topology

set_option autoImplicit false

/-- Electrophoretic decrement per ion per unit inverse Debye length. -/
noncomputable def onsagerElectrophoreticFactor (N_A e η : ℝ) : ℝ :=
  N_A * e ^ 2 / (6 * Real.pi * η)

/-- Magnitude of the fractional relaxation-field decrement per unit inverse Debye length. -/
noncomputable def onsagerRelaxationFactor (eps0 epsr k_B T e : ℝ) : ℝ :=
  e ^ 2 / (12 * Real.pi * (eps0 * epsr) * k_B * T) *
    ((1 / 2) / (1 + Real.sqrt (1 / 2)))

/-- The two ionic conductivities with the additive leading-order corrections at inverse
Debye length κ. The product of the electrophoretic and relaxation corrections is higher order. -/
noncomputable def onsagerMolarConductivity (lambdaPlus lambdaMinus electrophoretic relaxation κ : ℝ) : ℝ :=
  (lambdaPlus * (1 - relaxation * κ) - electrophoretic * κ) +
    (lambdaMinus * (1 - relaxation * κ) - electrophoretic * κ)

/-- The factor κ/√c for a 1:1 electrolyte, using the screening constant at unit concentration. -/
theorem onsager_screening_sqrt (eps0 epsr k_B T N_A e c : ℝ) (hc : 0 ≤ c) :
    kappa eps0 epsr k_B T N_A e c =
      kappa eps0 epsr k_B T N_A e 1 * Real.sqrt c := by
  sorry

/-- The leading-order conductivity is the Kohlrausch line with separate electrophoretic and
relaxation contributions to the slope. -/
theorem onsager_limiting_law (eps0 epsr k_B T N_A e η lambdaPlus lambdaMinus c : ℝ) (hc : 0 ≤ c) :
    onsagerMolarConductivity lambdaPlus lambdaMinus
        (onsagerElectrophoreticFactor N_A e η) (onsagerRelaxationFactor eps0 epsr k_B T e)
        (kappa eps0 epsr k_B T N_A e c) =
      (lambdaPlus + lambdaMinus) -
        (2 * onsagerElectrophoreticFactor N_A e η * kappa eps0 epsr k_B T N_A e 1 +
          onsagerRelaxationFactor eps0 epsr k_B T e * kappa eps0 epsr k_B T N_A e 1 *
            (lambdaPlus + lambdaMinus)) * Real.sqrt c := by
  sorry

/-- If the unmodelled correction is o(√c), the slope on the Kohlrausch plot converges to
the coefficient of the leading line, with its negative sign. -/
theorem onsager_kohlrausch_slope (eps0 epsr k_B T N_A e η lambdaPlus lambdaMinus : ℝ)
    (conductivity remainder : ℝ → ℝ)
    (hModel : ∀ᶠ c in 𝓝[Set.Ioi (0 : ℝ)] 0,
      conductivity c = onsagerMolarConductivity lambdaPlus lambdaMinus
        (onsagerElectrophoreticFactor N_A e η) (onsagerRelaxationFactor eps0 epsr k_B T e)
        (kappa eps0 epsr k_B T N_A e c) + remainder c)
    (hRemainder : Tendsto (fun c => remainder c / Real.sqrt c) (𝓝[Set.Ioi 0] 0) (𝓝 0)) :
    Tendsto (fun c => (conductivity c - (lambdaPlus + lambdaMinus)) / Real.sqrt c) (𝓝[Set.Ioi 0] 0)
      (𝓝 (-(2 * onsagerElectrophoreticFactor N_A e η * kappa eps0 epsr k_B T N_A e 1 +
        onsagerRelaxationFactor eps0 epsr k_B T e * kappa eps0 epsr k_B T N_A e 1 *
          (lambdaPlus + lambdaMinus)))) := by
  sorry

/-- A finite Kohlrausch slope implies that the conductivity tends to the sum of the two ionic
limiting conductivities. -/
theorem onsager_infinite_dilution (lambdaPlus lambdaMinus slope : ℝ) (conductivity : ℝ → ℝ)
    (hSlope : Tendsto (fun c => (conductivity c - (lambdaPlus + lambdaMinus)) / Real.sqrt c)
      (𝓝[Set.Ioi 0] 0) (𝓝 slope)) :
    Tendsto conductivity (𝓝[Set.Ioi 0] 0) (𝓝 (lambdaPlus + lambdaMinus)) := by
  sorry

end Coelestis.Electrochemistry
