import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic

/-!
# PP-25 · The spectator argument for the cubic U(1) anomaly

Consider an unbroken global U(1) in four dimensions, with integer charges in a
fixed normalization. Each list entry is one left-handed Weyl fermion, with
right-handed fermions written as their left-handed conjugates. The normalized
pure perturbative anomaly coefficient is the sum of the cubes of the charges.

In the spectator argument, the original gauge sector is consistent, and the
same spectator fermions occur in the weakly gauged UV and IR descriptions.
Assume the fermionic lists exhaust this coefficient and that the combined
coefficient vanishes in both descriptions. At the level of this coefficient,
subtracting the two cancellation equations gives matching. Conversely, if
the coefficients match, the conjugate UV list supplies algebraic spectators.
An IR spectrum made entirely of opposite-charge pairs, with optional neutral
fermions, cannot saturate a nonzero UV coefficient.

The derivation of the coefficient from triangle diagrams and the persistence
of gauge consistency and the spectator contribution under RG flow are physical
inputs. The model does not treat other anomaly coefficients, other IR sectors,
or spontaneous breaking of U(1).
-/

namespace Coelestis.ParticlePhysics

/-- The normalized pure cubic U(1) coefficient of a finite list of Weyl charges. -/
def u1CubicAnomaly (charges : List ℤ) : ℤ :=
  (charges.map (fun q => q ^ 3)).sum

/-- PP-25.1. A common spectator list cancels both cubic coefficients exactly
when the UV and IR coefficients match. -/
theorem u1_cubic_anomaly_matching_iff_common_spectators (uv ir : List ℤ) :
    u1CubicAnomaly uv = u1CubicAnomaly ir ↔
      ∃ spectators : List ℤ,
        u1CubicAnomaly (uv ++ spectators) = 0 ∧
        u1CubicAnomaly (ir ++ spectators) = 0 := by
  sorry

/-- PP-25.2. A nonzero UV cubic anomaly rules out an IR list consisting of
opposite-charge pairs and neutral fermions in the common spectator model. -/
theorem u1_cubic_anomaly_rules_out_vectorlike_ir
    (uv ir spectators pairs : List ℤ) (neutral : ℕ)
    (hUV : u1CubicAnomaly (uv ++ spectators) = 0)
    (hIR : u1CubicAnomaly (ir ++ spectators) = 0)
    (hAnomaly : u1CubicAnomaly uv ≠ 0) :
    ¬ ir.Perm (pairs ++ pairs.map Neg.neg ++ List.replicate neutral 0) := by
  sorry

end Coelestis.ParticlePhysics
