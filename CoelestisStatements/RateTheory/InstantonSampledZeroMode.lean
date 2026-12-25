import CoelestisStatements.RateTheory.InstantonPeriodicGY

/-!
# The near-zero mode of the sampled periodic bounce (RT-13)

Theory. The continuum fluctuation operator `−m d²/dτ² + V''(q(τ))` of a periodic instanton `q`
has the exact zero mode `q̇`. For the ring polymer with `n` beads sampled from `q`, the periodic
fluctuation matrix `J_n` (diagonal `2m/Δτ² + V''(q(kΔτ))`, off-diagonal `−m/Δτ²`, cyclic) has
no exact zero mode, but the discrete translation vector `u_k = x_{k+1} − x_k` is an approximate
one: `‖J_n u‖ ≤ ε ‖u‖` for every `ε > 0` once `n` is large. With RT-13.38 this gives an
eigenvalue `λ_n → 0` and `det J_n = λ_n det' J_n`.

Setting and assumptions (explicit hypotheses): `m > 0`, period `P > 0`; `q` with
`q̇ = q'`, `m q̈' = V'(q)` on `ℝ` (`V' = V1` with derivative `V'' = V2` continuous); `q` is
`P`-periodic and `q'` does not vanish on all of `[0, P]`. Beads `x_k = q(kΔτ)`,
`Δτ = P/n`, `n = N + 3`. `J_n` is `periodicJacobiMatrix` with the potential
`W(τ) = V''(q(τ − Δτ))`, which puts `V''(q(kΔτ))` at bead `k`.

Proof sketch. `(J u)_k` is a second difference of `D(τ) = q(τ + Δτ) − q(τ)`. Its consistency
error is `O(Δτ · ω)` with `ω` a modulus of continuity of `(V'(q))'` (second-difference
Taylor bound), and the linearisation error of `V'` is `O(Δτ · ω')` with `ω'` a modulus of
`V''`. So `‖J u‖² ≤ P Δτ ρ²` with `ρ → 0`. Meanwhile `‖u‖²/Δτ → ∫_0^P q̇² > 0`
(ring-polymer Riemann sum, `ringPolymerAction_tendsto`).

Contents.
* `cycNext`, `cycPrev`, `cyclicTridiag_mulVec`: `(C v)_i = d_i v_i + b (v_{i+1} + v_{i−1})`
  cyclically.
* `near_zero_component`: the bound for one component.
* `sampled_bounce_near_zero_mode`: `u ≠ 0` and `(J u)·(J u) ≤ ε² (u·u)` eventually.
* `sampled_bounce_small_eigenvalue`: eventually an eigenvalue `λ` with `|λ| ≤ ε` and
  `det J_n = λ · det' J_n`.

Not covered: identification of `J_n` with `1/Δτ` times the Hessian of `ringPolymerAction`
(it is that matrix by inspection; the Hessian computation is not formalised); the global
smoothness of the periodic continuation of a particular `IsBounce` solution (assumed here
through the hypotheses on `q`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- The next index on the cycle `0, …, n − 1`. -/
def cycNext (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

/-- The previous index on the cycle `0, …, n − 1`. -/
def cycPrev (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

theorem sum_ite_val_eq (n c : ℕ) (hc : c < n) (x : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) = c then x else 0) = x := by
  sorry

/-- Action of the cyclic tridiagonal matrix on a vector. -/
theorem cyclicTridiag_mulVec (k : ℕ) (d : ℕ → ℝ) (b : ℝ) (f : ℕ → ℝ) (i : Fin (k + 3)) :
    (cyclicTridiag (k + 3) d b *ᵥ fun j => f j) i =
      d i * f i + b * (f (cycNext (k + 3) i) + f (cycPrev (k + 3) i)) := by
  sorry

/-- **One component of `J u`.** With `D(s) = q(s + Δ) − q(s)`, the combination
`(2m/Δ² + V''(q t)) D(t) − (m/Δ²)(D(t + Δ) + D(t − Δ))` is at most `Δ (2m ω₁ + Q₁ ω₂)`. -/
theorem near_zero_component (m Δ t ω₁ ω₂ Q₁ : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hΔ : 0 < Δ) (hq : ∀ s, HasDerivAt q (q' s) s) (hq' : ∀ s, HasDerivAt q' (V1 (q s) / m) s)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (hW1 : ∀ r ∈ Icc (t - Δ) (t + Δ),
      |V2 (q (r + Δ)) * q' (r + Δ) / m - V2 (q r) * q' r / m| ≤ ω₁)
    (hW2 : ∀ x ∈ uIcc (q t) (q (t + Δ)), |V2 x - V2 (q t)| ≤ ω₂)
    (hQ1 : |q (t + Δ) - q t| ≤ Q₁ * Δ) :
    |(2 * m / Δ ^ 2 + V2 (q t)) * (q (t + Δ) - q t) -
        m / Δ ^ 2 * ((q (t + Δ + Δ) - q (t + Δ)) + (q (t - Δ + Δ) - q (t - Δ)))| ≤
      Δ * (2 * m * ω₁ + Q₁ * ω₂) := by
  sorry

/-- The sampled translation vector `u_k = x_{k+1} − x_k` of the ring `x_k = q(kΔτ)`. -/
noncomputable def sampledTranslation (N : ℕ) (P : ℝ) (q : ℝ → ℝ) : Fin (N + 1) → ℝ :=
  fun k => sampledPath N P q (k + 1) - sampledPath N P q k

/-- The periodic fluctuation matrix of the ring sampled from `q`, with `n = N + 3` beads and
`V''(q(kΔτ))` at bead `k`. -/
noncomputable def sampledFluctuation (N : ℕ) (m P : ℝ) (q V2 : ℝ → ℝ) :
    Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ :=
  periodicJacobiMatrix (N + 3) m (P / (N + 3)) (fun τ => V2 (q (τ - P / (N + 3))))

set_option maxHeartbeats 1000000 in
/-- **Near-zero mode of the sampled periodic bounce.** For every `ε > 0`, once the ring is fine
enough the sampled translation vector is nonzero and `‖J u‖ ≤ ε ‖u‖`. -/
theorem sampled_bounce_near_zero_mode (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, sampledTranslation (N + 2) P q ≠ 0 ∧
      (sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) ⬝ᵥ
        (sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) ≤
        ε ^ 2 * (sampledTranslation (N + 2) P q ⬝ᵥ sampledTranslation (N + 2) P q) := by
  sorry

/-- **Small eigenvalue of the sampled ring.** For every `ε > 0`, once the ring is fine enough
the periodic fluctuation matrix has an eigenvalue `λ` with `|λ| ≤ ε`, and
`det J_n = λ · det' J_n` (removal of the near-zero translation mode). -/
theorem sampled_bounce_small_eigenvalue (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i| ≤ ε ∧
      (sampledFluctuation N m P q V2).det =
        (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))) i := by
  sorry

end Coelestis.RateTheory
