import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pauling's second rule and bond-valence accounting (IC-12)

A finite bipartite bond graph is specified by the cation and anion endpoints
of each bond. Distinct bonds can share endpoints. Both endpoint sums count
the same bond valence in units of elementary charge. Their exact agreement
with the respective charge magnitudes is an idealized empirical hypothesis.
Summing over either endpoint partition gives electroneutrality. For equal
bond valences around each cation, counting incident bonds gives the Pauling
strength and hence the exact form of the anion rule. The exponential
Brown–Altermatt parametrization is available for positive scale parameters.
Parameter estimation, crystal stability and empirical deviations are outside
this model.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Inorganic

variable {E C A V : Type*}

/-- Brown–Altermatt bond valence at distance `r`, with reference length `r₀`
and empirical scale `b` (physically positive). -/
noncomputable def exponentialBondValence (r₀ b r : ℝ) : ℝ :=
  Real.exp ((r₀ - r) / b)

/-- Sum of the bond valences incident to a vertex on one side of the graph. -/
noncomputable def bondValenceSum [Fintype E] [DecidableEq V]
    (endpoint : E → V) (weight : E → ℝ) (v : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => endpoint e = v), weight e

/-- Pauling's strength for an individual bond is the cation charge magnitude
divided by the number of incident bonds, counted with multiplicity. -/
noncomputable def paulingBondStrength [Fintype E] [DecidableEq C]
    (cation : E → C) (charge : C → ℝ) (e : E) : ℝ :=
  charge (cation e) /
    ((Finset.univ.filter (fun f => cation f = cation e)).card : ℝ)

/-- The exponential bond valence decreases strictly with bond length for positive scale. -/
theorem exponentialBondValence_strictAnti (r₀ b : ℝ) (hb : 0 < b) :
    StrictAnti (exponentialBondValence r₀ b) := by
  sorry

/-- Exact bond-valence sums imply equality of total cation and anion charge magnitudes. -/
theorem bondValenceSums_electroneutral [Fintype E] [Fintype C] [Fintype A]
    [DecidableEq C] [DecidableEq A]
    (cation : E → C) (anion : E → A) (weight : E → ℝ) (zC : C → ℝ) (zA : A → ℝ)
    (hCation : ∀ c, bondValenceSum cation weight c = zC c)
    (hAnion : ∀ a, bondValenceSum anion weight a = zA a) :
    (∑ c, zC c) = ∑ a, zA a := by
  sorry

/-- With exact cation sums and uniform incident valences per cation,
the exact anion valence-sum rule is equivalent to Pauling's anion rule. -/
theorem bondValenceSums_pauling_iff [Fintype E] [DecidableEq C] [DecidableEq A]
    (cation : E → C) (anion : E → A) (weight : E → ℝ) (zC : C → ℝ) (zA : A → ℝ)
    (strength : C → ℝ) (hUniform : ∀ e, weight e = strength (cation e))
    (hCation : ∀ c, bondValenceSum cation weight c = zC c) :
    (∀ a, bondValenceSum anion weight a = zA a) ↔
      ∀ a, bondValenceSum anion (paulingBondStrength cation zC) a = zA a := by
  sorry

end Coelestis.Inorganic
