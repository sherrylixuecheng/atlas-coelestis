import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic

/-!
# PP-27 · The spectator argument for the cubic U(1) anomaly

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

private theorem u1CubicAnomaly_append (charges spectators : List ℤ) :
    u1CubicAnomaly (charges ++ spectators) =
      u1CubicAnomaly charges + u1CubicAnomaly spectators := by
  simp [u1CubicAnomaly, List.sum_append]

private theorem u1CubicAnomaly_conjugate (charges : List ℤ) :
    u1CubicAnomaly (charges.map Neg.neg) = -u1CubicAnomaly charges := by
  induction charges with
  | nil => simp [u1CubicAnomaly]
  | cons q charges ih =>
      simp only [u1CubicAnomaly, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- PP-27.1. A common spectator list cancels both cubic coefficients exactly
when the UV and IR coefficients match. -/
theorem u1_cubic_anomaly_matching_iff_common_spectators (uv ir : List ℤ) :
    u1CubicAnomaly uv = u1CubicAnomaly ir ↔
      ∃ spectators : List ℤ,
        u1CubicAnomaly (uv ++ spectators) = 0 ∧
        u1CubicAnomaly (ir ++ spectators) = 0 := by
  constructor
  · intro hMatch
    refine ⟨uv.map Neg.neg, ?_, ?_⟩
    · rw [u1CubicAnomaly_append, u1CubicAnomaly_conjugate, add_neg_cancel]
    · rw [u1CubicAnomaly_append, u1CubicAnomaly_conjugate, hMatch, add_neg_cancel]
  · rintro ⟨spectators, hUV, hIR⟩
    rw [u1CubicAnomaly_append] at hUV hIR
    exact add_right_cancel (hUV.trans hIR.symm)

/-- PP-27.2. A nonzero UV cubic anomaly rules out an IR list consisting of
opposite-charge pairs and neutral fermions in the common spectator model. -/
theorem u1_cubic_anomaly_rules_out_vectorlike_ir
    (uv ir spectators pairs : List ℤ) (neutral : ℕ)
    (hUV : u1CubicAnomaly (uv ++ spectators) = 0)
    (hIR : u1CubicAnomaly (ir ++ spectators) = 0)
    (hAnomaly : u1CubicAnomaly uv ≠ 0) :
    ¬ ir.Perm (pairs ++ pairs.map Neg.neg ++ List.replicate neutral 0) := by
  intro hPerm
  apply hAnomaly
  rw [(u1_cubic_anomaly_matching_iff_common_spectators uv ir).mpr ⟨spectators, hUV, hIR⟩]
  have hSame := (hPerm.map (fun q => q ^ 3)).sum_eq
  change u1CubicAnomaly ir =
    u1CubicAnomaly (pairs ++ pairs.map Neg.neg ++ List.replicate neutral 0) at hSame
  have hNeutral : u1CubicAnomaly (List.replicate neutral 0) = 0 := by
    simp [u1CubicAnomaly, List.map_replicate, List.sum_replicate]
  rw [hSame, u1CubicAnomaly_append, u1CubicAnomaly_append, u1CubicAnomaly_conjugate,
    add_neg_cancel, hNeutral, add_zero]

end Coelestis.ParticlePhysics
