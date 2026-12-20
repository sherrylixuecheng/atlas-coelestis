import Coelestis.Elasticity.EshelbyEllipsoidTractionMatching
namespace Coelestis.Elasticity
example (a b c : ℝ) (x : Fin 3 → ℝ) :
    ellipsoidNormalNumerator a b c x =
      ![2 * x 0 / a ^ 2, 2 * x 1 / b ^ 2, 2 * x 2 / c ^ 2] := by rfl
end Coelestis.Elasticity
