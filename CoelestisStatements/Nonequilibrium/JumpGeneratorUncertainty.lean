import CoelestisStatements.Nonequilibrium.StationaryJumpUncertainty

/-!
# NE-16 · Generator tests for the finite-time uncertainty bound

For a path with integrated current X and compensated jump count Z, use
the polynomial A X + B Z² + C X Z + u(state) Z. At a jump the state,
X and Z all change. Between jumps only the compensator acts. The jump
difference is affine, so evaluation at conditional first moments is
exact. The input is the weak generator equation for these tests, not
an assumed current variance, Fisher information or current response.
-/

set_option autoImplicit false
open Set
open scoped InnerProductSpace
namespace Coelestis.Nonequilibrium

/-- One jump from a state with test coefficient u to one with coefficient v.
The last term subtracts the drift from compensating the count. -/
noncomputable def jumpTestIncrement (A B C u v x y w z : ℝ) : ℝ :=
  (A*(x+w) + B*(y+z)^2 + C*(x+w)*(y+z) + v*(y+z)) -
  (A*x + B*y^2 + C*x*y + u*y) - z*(2*B*y + C*x + u)

/-- Cancellation of the pre-jump current in the compensated generator. -/
theorem jump_test_affine (A B C u v x y w z : ℝ) :
    jumpTestIncrement A B C u v x y w z =
      A*w + B*z^2 + C*w*(y+z) + (v-u)*(y+z) := by
  sorry

/-- The two endpoint laws are stationary. j and m denote conditional
means of X and Z. Only the conditional score needs time regularity. -/
theorem jump_uncertainty_of_generator {V E H : Type*} [Fintype V] [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (src dst : E → V) (a b w : E → ℝ) (π : V → ℝ) (one : H)
    (X Z : ℝ → H) (j m dm : ℝ → V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (hp : ∀ i, 0 < π i)
    (hstat : ∀ u : V → ℝ, (∑ e, (a e-b e)*(u (dst e)-u (src e))) = 0)
    (hunit : ‖one‖ = 1) (hx : X 0 = 0) (hz : Z 0 = 0) (hm : ∀ i, m 0 i = 0)
    (hc : ∀ i, ContinuousOn (fun t => m t i) (Ici 0))
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => m s i) (dm t i) t)
    (htot : ∀ t, 0 < t → ⟪one,Z t⟫_ℝ = ∑ i, π i * m t i)
    (hX : ContinuousOn (fun t => ⟪one,X t⟫_ℝ) (Ici 0))
    (hZ : ContinuousOn (fun t => ‖Z t‖^2) (Ici 0))
    (hXZ : ContinuousOn (fun t => ⟪X t,Z t⟫_ℝ) (Ici 0))
    (hgen : ∀ t, 0 < t → ∀ A B C : ℝ, ∀ u : V → ℝ,
      HasDerivAt (fun s => A * ⟪one,X s⟫_ℝ + B * ‖Z s‖^2 + C * ⟪X s,Z s⟫_ℝ +
        ∑ i, π i * m s i * u i)
        ((∑ e, a e * jumpTestIncrement A B C (u (src e)) (u (dst e))
          (j t (src e)) (m t (src e)) (w e) (networkScore (a e) (b e))) +
          ∑ e, b e * jumpTestIncrement A B C (u (dst e)) (u (src e))
          (j t (dst e)) (m t (dst e)) (-w e) (-networkScore (a e) (b e))) t)
    (T : ℝ) (hT : 0 < T) :
    2 * ⟪one,X T⟫_ℝ ^ 2 ≤ ‖X T - ⟪one,X T⟫_ℝ • one‖^2 *
      (T * ∑ e, (a e-b e) * Real.log (a e/b e)) := by
  sorry

end Coelestis.Nonequilibrium
