import ClassicalMechanics.Noether

/-!
# Noether's theorem for time-dependent Lagrangians and divergence symmetries (CM-13)

Theory: Noether's first theorem for a finite-dimensional Lagrangian system (Noether 1918, with
the divergence term of Bessel-Hagen). A one-parameter family of transformations of time and
position whose infinitesimal generator `X = τ ∂_t + ξ · ∂_q` leaves the action invariant up to a
boundary term, `pr X L + L D_t τ = D_t F`, yields the conserved charge
`Q = L_v · (ξ - τ v) + L τ - F` along every solution of the Euler–Lagrange equations.

Setting and assumptions (all explicit hypotheses of `noether_divergence_symmetry`):
* a time-dependent Lagrangian `L(t, q, v)` on `ℝ × ℝⁿ × ℝⁿ`, Fréchet differentiable at every
  point with partial derivative `L_t` and gradients `L_q`, `L_v` (`hL`);
* a motion `γ` (vendored `MotionN`: `q̇ = v`, `v̇ = a` on all of `ℝ`) solving the Euler–Lagrange
  equations `d/dt L_v(t, q, q̇) = L_q(t, q, q̇)` (`hEL`);
* a generator: time component `τ(t, q, v)`, space component `ξ(t, q, v)` and gauge term
  `F(t, q, v)`, each Fréchet differentiable on `ℝ × ℝⁿ × ℝⁿ` with derivatives `Dτ`, `Dξ`, `DF`
  (`hτ`, `hξ`, `hF`). The total time derivative of `f(t, q, v)` along a jet `(t, q, v, a)` is
  `Df(1, v, a)`;
* the divergence-symmetry condition (`hInv`), required identically in `(t, q, v, a)`:
  `L_t τ + L_q · ξ + L_v · (D_t ξ - (D_t τ) v) + L D_t τ = D_t F`.

Version: generators may depend on time, position and velocity (point symmetries, symmetries
moving time, and generalized first-order symmetries such as the Runge–Lenz generator), with a
gauge term `F`; this contains the time-independent point-symmetry form of CM-13.1 as the case
`τ = 0`, `ξ = ξ(q)`, `F = 0`. Configuration space is `ℝⁿ`.

Proof sketch: along the motion, by the chain rule and the Euler–Lagrange equation,
`dQ/dt = L_q · ξ + L_v · (D_t ξ - (D_t τ) v) + L_t τ + L D_t τ - D_t F`, the terms
`τ (L_q · v + L_v · a)` cancelling; this vanishes by `hInv`, so `Q` is constant on `ℝ`.

Not covered: the converse (conserved quantities give symmetries), generators depending on
acceleration, Lagrangians on manifolds, higher-order Lagrangians and field theories (Noether's
second theorem).

Catalogue id: CM-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix ClassicalMechanics

namespace Coelestis.ClassicalMechanics

variable {n : ℕ}

/-- The total derivative `L_t s + L_q · w + L_v · b` of a time-dependent Lagrangian at
`(t, q, v)` in the direction `(s, w, b)`. -/
noncomputable def lagrangianDeriv (Lt : ℝ) (Lq Lv : Fin n → ℝ) :
    ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
  Lt • ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ)) +
    (dotCLM Lq).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ)))) +
    (dotCLM Lv).comp ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))))

theorem lagrangianDeriv_apply (Lt : ℝ) (Lq Lv : Fin n → ℝ) (s : ℝ) (w b : Fin n → ℝ) :
    lagrangianDeriv Lt Lq Lv (s, w, b) = Lt * s + Lq ⬝ᵥ w + Lv ⬝ᵥ b := by
  simp [lagrangianDeriv]

/-- The Noether charge `Q = L_v · (ξ - τ v) + L τ - F` of a divergence symmetry, evaluated at
`(t, q, v)`. -/
noncomputable def noetherCharge (L τ F : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (Lv ξ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  Lv t q v ⬝ᵥ (ξ t q v - τ t q v • v) + L t q v * τ t q v - F t q v

/-- **Noether's theorem with time-dependent Lagrangian and divergence symmetries.** If the
generator `(τ, ξ)` with gauge term `F` satisfies `pr X L + L D_t τ = D_t F` identically on jets
`(t, q, v, a)`, the charge `L_v · (ξ - τ q̇) + L τ - F` is constant along every solution of the
Euler–Lagrange equations of the time-dependent Lagrangian `L`. -/
theorem noether_divergence_symmetry
    (L Lt : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (Lq Lv : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hL : ∀ t q v, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (lagrangianDeriv (Lt t q v) (Lq t q v) (Lv t q v)) (t, q, v))
    (τ F : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (ξ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (Dτ DF : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ)
    (Dξ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →
      (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ))
    (hτ : ∀ t q v, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => τ p.1 p.2.1 p.2.2)
      (Dτ t q v) (t, q, v))
    (hξ : ∀ t q v, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => ξ p.1 p.2.1 p.2.2)
      (Dξ t q v) (t, q, v))
    (hF : ∀ t q v, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2.1 p.2.2)
      (DF t q v) (t, q, v))
    (hInv : ∀ t q v a,
      Lt t q v * τ t q v + Lq t q v ⬝ᵥ ξ t q v +
          Lv t q v ⬝ᵥ (Dξ t q v (1, v, a) - Dτ t q v (1, v, a) • v) +
          L t q v * Dτ t q v (1, v, a) = DF t q v (1, v, a))
    (γ : MotionN n)
    (hEL : ∀ t, HasDerivAt (fun s => Lv s (γ.q s) (γ.v s)) (Lq t (γ.q t) (γ.v t)) t)
    (s t : ℝ) :
    noetherCharge L τ F Lv ξ s (γ.q s) (γ.v s) = noetherCharge L τ F Lv ξ t (γ.q t) (γ.v t) := by
  refine eq_of_hasDerivAt_zero
    (F := fun s => noetherCharge L τ F Lv ξ s (γ.q s) (γ.v s)) (fun t => ?_) s t
  have hc : HasDerivAt (fun s : ℝ => (s, γ.q s, γ.v s)) ((1 : ℝ), γ.v t, γ.a t) t :=
    (hasDerivAt_id t).prodMk ((γ.hasDerivAt_q t).prodMk (γ.hasDerivAt_v t))
  have hLt := (hL t (γ.q t) (γ.v t)).comp_hasDerivAt t hc
  have hτt := (hτ t (γ.q t) (γ.v t)).comp_hasDerivAt t hc
  have hξt := (hξ t (γ.q t) (γ.v t)).comp_hasDerivAt t hc
  have hFt := (hF t (γ.q t) (γ.v t)).comp_hasDerivAt t hc
  have hvec := hξt.sub (hτt.smul (γ.hasDerivAt_v t))
  have hdot := hasDerivAt_dotN (hEL t) hvec
  have htot := (hdot.add (hLt.mul hτt)).sub hFt
  convert htot using 1
  · funext u
    simp only [noetherCharge, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.smul_apply']
  · have hI := hInv t (γ.q t) (γ.v t) (γ.a t)
    rw [lagrangianDeriv_apply]
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply', dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hI ⊢
    linear_combination -hI

/-- **Time-independent point symmetries (CM-13.1 as a special case).** A generator `ξ(q)` with
`L_q · ξ + L_v · Dξ v = 0` has the conserved charge `L_v · ξ(q)`: the case `τ = 0`, `F = 0` of
`noether_divergence_symmetry`. -/
theorem noether_point_symmetry_time_dependent
    (L Lt : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (Lq Lv : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hL : ∀ t q v, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (lagrangianDeriv (Lt t q v) (Lq t q v) (Lv t q v)) (t, q, v))
    (ξ : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (Dξ : ℝ → (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ))
    (hξ : ∀ t q, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) => ξ p.1 p.2) (Dξ t q) (t, q))
    (hInv : ∀ t q v, Lq t q v ⬝ᵥ ξ t q + Lv t q v ⬝ᵥ Dξ t q (1, v) = 0)
    (γ : MotionN n)
    (hEL : ∀ t, HasDerivAt (fun s => Lv s (γ.q s) (γ.v s)) (Lq t (γ.q t) (γ.v t)) t)
    (s t : ℝ) :
    Lv s (γ.q s) (γ.v s) ⬝ᵥ ξ s (γ.q s) = Lv t (γ.q t) (γ.v t) ⬝ᵥ ξ t (γ.q t) := by
  let P : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ × (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).prod
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))))
  have hP : ∀ x, HasFDerivAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => (p.1, p.2.1)) P x :=
    fun x => P.hasFDerivAt
  have h := noether_divergence_symmetry L Lt Lq Lv hL (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun t q _ => ξ t q) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun t q _ => (Dξ t q).comp P)
    (fun _ _ _ => hasFDerivAt_const _ _) (fun t q v => by exact (hξ t q).comp (t, q, v) (hP (t, q, v)))
    (fun _ _ _ => hasFDerivAt_const _ _)
    (fun t q v a => by simpa [P] using hInv t q v) γ hEL s t
  simpa [noetherCharge] using h

end Coelestis.ClassicalMechanics
