import Coelestis.Nonequilibrium.MaxwellReflectionSupport
import Coelestis.Nonequilibrium.CartesianMaxwellInvariant
import Coelestis.Nonequilibrium.CollisionSymmetrization

/-!
# NE-19 · Equality in the homogeneous Boltzmann H-theorem

Use strictly positive densities, a full-support collision measure and
a kernel positive almost everywhere. Twice differentiable log densities
on the coordinate axes suffice. The only tail test needed is that the
density at two opposite velocities is below its value at rest, as holds
for rapidly decaying densities. No symmetry about zero drift is imposed.
-/

set_option autoImplicit false
open MeasureTheory BoltzmannGaussian Filter
namespace Coelestis.Nonequilibrium

noncomputable def gasVelocity (x y z : ℝ) : Velocity3 := WithLp.toLp 2 ![x,y,z]

abbrev GasCollision := Velocity3 × Velocity3 × Direction3

noncomputable def gasIncoming (f : Velocity3 → ℝ) (p : GasCollision) :=
  f p.1 * f p.2.1

noncomputable def gasOutgoing (f : Velocity3 → ℝ) (p : GasCollision) :=
  f (postVelocity p.1 p.2.1 p.2.2) * f (postPartnerVelocity p.1 p.2.1 p.2.2)

/-- The exponential form includes arbitrary drift and strictly negative curvature. -/
def GasMaxwellian (f : Velocity3 → ℝ) : Prop :=
  ∃ a b c d β : ℝ, 0 < β ∧ ∀ v, f v =
    Real.exp (a + b * v 0 + c * v 1 + d * v 2 - β * ‖v‖^2)

/-- Regularity and a weak tail condition on a snapshot of the gas. -/
structure GasRegular (f : Velocity3 → ℝ) : Prop where
  pos : ∀ v, 0 < f v
  cont : Continuous f
  smooth : ∀ u : ℝ → Velocity3, (u = (fun x => gasVelocity x 0 0) ∨
    u = (fun x => gasVelocity 0 x 0) ∨ u = (fun x => gasVelocity 0 0 x)) →
    Differentiable ℝ (fun x => Real.log (f (u x))) ∧
    Differentiable ℝ (deriv (fun x => Real.log (f (u x))))
  tail : ∃ r : ℝ, f (gasVelocity r 0 0) < f (gasVelocity 0 0 0) ∧
    f (gasVelocity (-r) 0 0) < f (gasVelocity 0 0 0)

/-- The usual Euclidean norm in the coordinates used by the invariant lemma. -/
theorem gas_velocity_energy (x y z : ℝ) :
    ‖gasVelocity x y z‖^2 = x^2 + y^2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- Detailed balance almost everywhere implies a drifting Maxwellian.
The sign follows by cancelling the odd part at opposite tail velocities. -/
theorem gas_maxwellian_of_balance (μ : Measure GasCollision) [μ.IsOpenPosMeasure]
    (f : Velocity3 → ℝ) (h : GasRegular f) (he : gasIncoming f =ᵐ[μ] gasOutgoing f) :
    GasMaxwellian f := by
  let F (x y z : ℝ) := Real.log (f (gasVelocity x y z))
  have hlog : ∀ᵐ p ∂μ, Real.log (f p.1) + Real.log (f p.2.1) =
      Real.log (f (postVelocity p.1 p.2.1 p.2.2)) +
        Real.log (f (postPartnerVelocity p.1 p.2.1 p.2.2)) := by
    filter_upwards [he] with p hp
    simpa only [gasIncoming, gasOutgoing, Real.log_mul (h.pos _).ne' (h.pos _).ne'] using
      congrArg Real.log hp
  have hmomentum (x y z u v w a b c d e g : ℝ)
      (hx : x + u = a + d) (hy : y + v = b + e) (hz : z + w = c + g) :
      gasVelocity x y z + gasVelocity u v w = gasVelocity a b c + gasVelocity d e g := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨hx, hxx⟩ := h.smooth (fun x => gasVelocity x 0 0) (Or.inl rfl)
  obtain ⟨hy, hyy⟩ := h.smooth (fun y => gasVelocity 0 y 0) (Or.inr (Or.inl rfl))
  obtain ⟨hz, hzz⟩ := h.smooth (fun z => gasVelocity 0 0 z) (Or.inr (Or.inr rfl))
  let X := deriv (fun x => F x 0 0)
  let Y := deriv (fun y => F 0 y 0)
  let Z := deriv (fun z => F 0 0 z)
  let β := -(deriv X 0 / 2)
  have form (x y z : ℝ) :
      F x y z = F 0 0 0 + X 0 * x + Y 0 * y + Z 0 * z - β * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have hc := cartesian_maxwell_invariant F X Y Z (deriv X) (deriv Y) (deriv Z)
      (fun t => (hx t).hasDerivAt) (fun t => (hy t).hasDerivAt) (fun t => (hz t).hasDerivAt)
      (fun t => (hxx t).hasDerivAt) (fun t => (hyy t).hasDerivAt)
      (fun t => (hzz t).hasDerivAt) (fun x y z u v w a b c d e g hmx hmy hmz henergy => by
        exact maxwell_reflection_all_pairs μ (fun v => Real.log (f v))
          (h.cont.log fun v => (h.pos v).ne') hlog _ _ _ _
          (hmomentum x y z u v w a b c d e g hmx hmy hmz)
          (by simpa only [gas_velocity_energy] using henergy)) x y z
    simpa only [β, neg_mul, sub_neg_eq_add] using hc
  obtain ⟨r, hright, hleft⟩ := h.tail
  have hsum : F r 0 0 + F (-r) 0 0 < 2 * F 0 0 0 := by
    simpa only [two_mul] using add_lt_add
      (Real.log_lt_log (h.pos _) hright) (Real.log_lt_log (h.pos _) hleft)
  have hbeta : 0 < β := by
    have hgap : 0 < β * r ^ 2 := by
      rw [form r 0 0, form (-r) 0 0] at hsum
      nlinarith only [hsum]
    exact pos_of_mul_pos_left hgap (sq_nonneg r)
  refine ⟨F 0 0 0, X 0, Y 0, Z 0, β, hbeta, fun v => ?_⟩
  have hcoord : gasVelocity (v 0) (v 1) (v 2) = v := by
    ext j
    fin_cases j <;> rfl
  calc
    f v = Real.exp (F (v 0) (v 1) (v 2)) := by
      dsimp [F]
      rw [hcoord, Real.exp_log (h.pos v)]
    _ = _ := by
      rw [form, ← gas_velocity_energy, hcoord]

/-- The converse uses the actual reflection map and both conservation laws. -/
theorem gas_balance_of_maxwellian {f : Velocity3 → ℝ} (h : GasMaxwellian f)
    (p : GasCollision) : gasIncoming f p = gasOutgoing f p := by
  obtain ⟨a, b, c, d, β, _, hf⟩ := h
  obtain ⟨v, w, ω⟩ := p
  let drift (v : Velocity3) := b * v 0 + c * v 1 + d * v 2
  have hdrift (v w : Velocity3) : drift v + drift w = drift (v + w) := by
    simp only [drift, PiLp.add_apply]
    ring
  have hvelocity (v w : Velocity3) : f v * f w =
      Real.exp (2 * a + drift (v + w) - β * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
    rw [hf v, hf w, ← Real.exp_add, ← hdrift]
    apply congrArg Real.exp
    dsimp [drift]
    ring
  change f v * f w = f (postVelocity v w ω) * f (postPartnerVelocity v w ω)
  rw [hvelocity v w, hvelocity (postVelocity v w ω) (postPartnerVelocity v w ω),
    postVelocity_add_postPartnerVelocity, postVelocity_energy]

/-- Equality criterion for the actual collision integral. -/
theorem gas_dissipation_eq_zero (μ : Measure GasCollision) [μ.IsOpenPosMeasure]
    (K : GasCollision → ℝ) (hk : ∀ᵐ p ∂μ, 0 < K p)
    (f : Velocity3 → ℝ) (h : GasRegular f)
    (hi : Integrable (fun p => K p * collisionEntropyPair (gasIncoming f p) (gasOutgoing f p)) μ) :
    collisionEntropyDissipation μ K (gasIncoming f) (gasOutgoing f) = 0 ↔ GasMaxwellian f := by
  have hIn (p : GasCollision) : 0 < gasIncoming f p := mul_pos (h.pos _) (h.pos _)
  have hOut (p : GasCollision) : 0 < gasOutgoing f p := mul_pos (h.pos _) (h.pos _)
  calc
    _ ↔ gasIncoming f =ᵐ[μ] gasOutgoing f := by
      refine (collisionEntropyDissipation_eq_zero_iff μ K _ _
        (hk.mono fun _ hp => hp.le) (Eventually.of_forall hIn) (Eventually.of_forall hOut) hi).trans ?_
      apply eventually_congr
      filter_upwards [hk] with p hp
      exact ⟨fun he => he hp, fun he _ => he⟩
    _ ↔ GasMaxwellian f :=
      ⟨gas_maxwellian_of_balance μ f h, fun hf => Eventually.of_forall (gas_balance_of_maxwellian hf)⟩

end Coelestis.Nonequilibrium
