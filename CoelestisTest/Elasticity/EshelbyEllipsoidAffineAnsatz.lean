import Coelestis.Elasticity.EshelbyEllipsoidAffineAnsatz
namespace Coelestis.Elasticity
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ellipsoidQuadratic a b c (fun _ => 0) = 0 := by simp [ellipsoidQuadratic]
example (M : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    deriv (fun t => affineEllipsoidDisplacement M (update x j t) i) 0 = M i j := by
  exact affineEllipsoidDisplacement_gradient M x i j
end Coelestis.Elasticity
