import Coelestis.Nonequilibrium.StationaryJumpUncertainty

/-!
# NE-16 · Generator tests for the finite-time uncertainty bound

For a path with integrated current X and compensated jump count Z, use
the polynomial A X + B Z² + C X Z + u(state) Z. At a jump the state,
X and Z all change. Between jumps only the compensator acts. The jump
difference is affine, so evaluation at conditional first moments is
exact. Pair the two orientations of each edge and collect the coefficients
of the resulting generator. Evaluating those coefficients gives the
input to the stationary jump uncertainty bound.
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
  have hSquare : (y + z)^2 - y^2 - z * (2 * y) = z^2 := by
    rw [add_sq]
    ring
  have hMixed : (x + w) * (y + z) - x * y - z * x = w * (y + z) := by
    rw [add_mul, mul_add x]
    ring
  have hState : v * (y + z) - u * y - z * u = (v - u) * (y + z) := by
    rw [sub_mul, mul_add u]
    ring
  unfold jumpTestIncrement
  linear_combination B * hSquare + C * hMixed + hState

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
  let z (e : E) := networkScore (a e) (b e)
  let currentRate := ∑ e, w e * (a e - b e)
  let bracketRate := ∑ e, z e ^ 2 * (a e + b e)
  let mixedRate (t : ℝ) :=
    ∑ e, w e * (a e * (m t (src e) + z e) - b e * (m t (dst e) - z e))
  let stateRate (t : ℝ) (u : V → ℝ) :=
    ∑ e, (a e * m t (src e) - b e * m t (dst e) + z e * (a e + b e)) *
      (u (dst e) - u (src e))
  -- Collect the coefficients for arbitrary tests before extracting the moment equations.
  have coefficients (t : ℝ) (ht : 0 < t) (A B C : ℝ) (u : V → ℝ) :
      HasDerivAt (fun s => A * ⟪one,X s⟫_ℝ + B * ‖Z s‖^2 + C * ⟪X s,Z s⟫_ℝ +
        ∑ i, π i * m s i * u i)
        (A * currentRate + B * bracketRate + C * mixedRate t + stateRate t u) t := by
    apply (hgen t ht A B C u).congr_deriv
    unfold currentRate bracketRate mixedRate stateRate
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [jump_test_affine, jump_test_affine]
    dsimp only [z]
    ring
  have hLaw : JumpMomentLaw src dst a b w z π one X Z m dm := {
    unit := hunit
    initial := hx
    score_initial := hz
    cond_initial := hm
    cond_cont := hc
    cond_deriv := hd
    forward := by
      intro t ht u
      have hConditional : HasDerivAt (fun s => ∑ i, π i * m s i * u i)
          (∑ i, π i * dm t i * u i) t :=
        HasDerivAt.fun_sum fun i _ => ((hd t ht i).const_mul (π i)).mul_const (u i)
      have hTest : HasDerivAt (fun s => ∑ i, π i * m s i * u i) (stateRate t u) t :=
        by simpa using coefficients t ht 0 0 0 u
      exact hConditional.unique hTest
    total := htot
    mean_cont := hX
    mean := fun t ht => by
      simpa [stateRate] using coefficients t ht 1 0 0 (fun _ => 0)
    bracket_cont := hZ
    bracket := fun t ht => by
      simpa [stateRate] using coefficients t ht 0 1 0 (fun _ => 0)
    mixed_cont := hXZ
    mixed := fun t ht => by
      simpa [stateRate] using coefficients t ht 0 0 1 (fun _ => 0)
  }
  exact stationary_jump_uncertainty src dst a b w π one X Z m dm ha hb hp hstat hLaw T hT

end Coelestis.Nonequilibrium
