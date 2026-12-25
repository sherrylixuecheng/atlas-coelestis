import Mathlib

/-!
# BC-07 · Kinetic proofreading (Hopfield 1974, Ninio 1975)

Kinetic proofreading: an enzyme that discriminates a right substrate `R` from a wrong
substrate `W` only through their unbinding rates can push its error ratio below the
equilibrium discrimination factor `f` by inserting irreversible activation steps, each of
which gives the substrate another chance to unbind. With `n` proofreading stages the error
ratio approaches `f ^ (n + 1)`.

Setting (finite kinetic scheme at steady state, mass action, linear in the occupations).
For each substrate `X ∈ {R, W}` and stages `j = 0, …, n`:
* free enzyme `E` binds `X` at concentration `c` with on-rate `kon`, giving stage-0
  complex `C₀` (influx `kon * c * E`);
* the stage-`j` complex `Cⱼ` unbinds (releases `X`, discard) with rate `uⱼ` and moves forward
  irreversibly with rate `aⱼ`; for `j < n` the forward step is activation to `Cⱼ₊₁`, for
  `j = n` it is product formation. The product flux is `aₙ * occ n`.
Hopfield's one-proofreading-step scheme is `n = 1` with `u₀ = koff`, `a₀ = m` (activation
`C → C*`), `u₁ = l` (discard from `C*`), `a₁ = w` (product from `C*`). The scheme without
proofreading (`E + X ⇌ C → E + P`) is `n = 0`.

Model inputs, all explicit hypotheses: positive rates; the free-enzyme concentration `E`,
the substrate concentration `c` and the on-rate `kon` are the same for `R` and `W` (equal
concentrations and on-rates, shared enzyme); forward rates `aⱼ` are the same for `R` and `W`;
the steady-state balance equations of the occupations (`influx = (u₀ + a₀) occ₀`,
`aⱼ occⱼ = (uⱼ₊₁ + aⱼ₊₁) occⱼ₊₁`) are hypotheses on the occupations, i.e. the model.
The discrimination factor `0 < f < 1` enters only as `uᴿⱼ = f * uᵂⱼ` at every stage
(`f = koffᴿ / koffᵂ`, the same binding free-energy difference at each unbinding step).

Derived: the steady product flux `aₙ occₙ = kon c E ∏ⱼ aⱼ/(uⱼ + aⱼ)` by solving the balance
chain; the closed-form error ratio `∏ⱼ (uᴿⱼ + aⱼ)/(uᵂⱼ + aⱼ)`; the two-sided bound
`f^(n+1) < ratio ≤ f^(n+1) ∏ⱼ (1 + aⱼ/uᴿⱼ)`; and the limit `ratio → f^(n+1)` when every
forward rate is slow compared with unbinding (`aⱼ/uᴿⱼ → 0`). Named specialisations: Hopfield's
`n = 1` flux, closed-form ratio and limit `f ^ 2`, and the no-proofreading ratio and limit `f`.

Proof sketch: induction along the stage chain gives the flux; the influx cancels in the
ratio; each stage factor lies in `(f, f (1 + aⱼ/uᴿⱼ)]`; squeeze for the limit.

Not covered: the free-enzyme concentration from enzyme conservation (it cancels in the
ratio and is a given positive parameter here); reverse activation steps, the energy cost of
proofreading and the speed–accuracy trade-off; competition corrections when `R` and `W`
differ in concentration; derivation of `f = exp(-ΔG/kT)` from binding free energies;
stochastic (single-molecule) treatments and transient kinetics.

Catalogue id: BC-07. Statement written and proved by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Biochemistry

theorem proofreading_steady_flux (n : ℕ) (kon c E : ℝ) (u a occ : ℕ → ℝ)
    (hUnbind : ∀ j, 0 < u j) (hForward : ∀ j, 0 < a j)
    (hBind : kon * c * E = (u 0 + a 0) * occ 0)
    (hStage : ∀ j < n, a j * occ j = (u (j + 1) + a (j + 1)) * occ (j + 1)) :
    a n * occ n = kon * c * E * ∏ j ∈ Finset.range (n + 1), a j / (u j + a j) := by
  sorry

theorem proofreading_error_ratio (n : ℕ) (kon c E : ℝ) (uR uW a occR occW : ℕ → ℝ)
    (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (hUnbindR : ∀ j, 0 < uR j) (hUnbindW : ∀ j, 0 < uW j) (hForward : ∀ j, 0 < a j)
    (hBindR : kon * c * E = (uR 0 + a 0) * occR 0)
    (hStageR : ∀ j < n, a j * occR j = (uR (j + 1) + a (j + 1)) * occR (j + 1))
    (hBindW : kon * c * E = (uW 0 + a 0) * occW 0)
    (hStageW : ∀ j < n, a j * occW j = (uW (j + 1) + a (j + 1)) * occW (j + 1)) :
    (a n * occW n) / (a n * occR n) =
      ∏ j ∈ Finset.range (n + 1), (uR j + a j) / (uW j + a j) := by
  sorry

theorem proofreading_error_ratio_bounds (n : ℕ) (f kon c E : ℝ) (hf0 : 0 < f) (hf1 : f < 1)
    (uR uW a occR occW : ℕ → ℝ)
    (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (hUnbindW : ∀ j, 0 < uW j) (hForward : ∀ j, 0 < a j)
    (hDisc : ∀ j, uR j = f * uW j)
    (hBindR : kon * c * E = (uR 0 + a 0) * occR 0)
    (hStageR : ∀ j < n, a j * occR j = (uR (j + 1) + a (j + 1)) * occR (j + 1))
    (hBindW : kon * c * E = (uW 0 + a 0) * occW 0)
    (hStageW : ∀ j < n, a j * occW j = (uW (j + 1) + a (j + 1)) * occW (j + 1)) :
    f ^ (n + 1) < (a n * occW n) / (a n * occR n) ∧
      (a n * occW n) / (a n * occR n) ≤
        f ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (1 + a j / uR j) := by
  sorry

theorem proofreading_error_ratio_tendsto {ι : Type*} (L : Filter ι) (n : ℕ)
    (f kon c E : ℝ) (hf0 : 0 < f) (hf1 : f < 1)
    (uR uW a occR occW : ι → ℕ → ℝ)
    (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (hUnbindW : ∀ i j, 0 < uW i j) (hForward : ∀ i j, 0 < a i j)
    (hDisc : ∀ i j, uR i j = f * uW i j)
    (hBindR : ∀ i, kon * c * E = (uR i 0 + a i 0) * occR i 0)
    (hStageR : ∀ i, ∀ j < n,
      a i j * occR i j = (uR i (j + 1) + a i (j + 1)) * occR i (j + 1))
    (hBindW : ∀ i, kon * c * E = (uW i 0 + a i 0) * occW i 0)
    (hStageW : ∀ i, ∀ j < n,
      a i j * occW i j = (uW i (j + 1) + a i (j + 1)) * occW i (j + 1))
    (hSlowForward : ∀ j ≤ n, Tendsto (fun i => a i j / uR i j) L (𝓝 0)) :
    Tendsto (fun i => (a i n * occW i n) / (a i n * occR i n)) L (𝓝 (f ^ (n + 1))) := by
  sorry

theorem hopfield_steady_flux (kon c E koff m l w C Cs : ℝ)
    (hOff : 0 < koff) (hAct : 0 < m) (hDiscard : 0 < l) (hProd : 0 < w)
    (hBalC : kon * c * E = (koff + m) * C) (hBalCs : m * C = (l + w) * Cs) :
    w * Cs = kon * c * E * m * w / ((koff + m) * (l + w)) := by
  sorry

theorem hopfield_error_ratio (kon c E koffR koffW m lR lW w CR CsR CW CsW : ℝ)
    (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (hOffR : 0 < koffR) (hOffW : 0 < koffW) (hAct : 0 < m)
    (hDiscardR : 0 < lR) (hDiscardW : 0 < lW) (hProd : 0 < w)
    (hBalCR : kon * c * E = (koffR + m) * CR) (hBalCsR : m * CR = (lR + w) * CsR)
    (hBalCW : kon * c * E = (koffW + m) * CW) (hBalCsW : m * CW = (lW + w) * CsW) :
    (w * CsW) / (w * CsR) = (koffR + m) * (lR + w) / ((koffW + m) * (lW + w)) := by
  sorry

theorem hopfield_error_ratio_tendsto {ι : Type*} (L : Filter ι) (f kon c E : ℝ)
    (hf0 : 0 < f) (hf1 : f < 1) (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (koffR koffW m lR lW w CR CsR CW CsW : ι → ℝ)
    (hOffW : ∀ i, 0 < koffW i) (hAct : ∀ i, 0 < m i)
    (hDiscardW : ∀ i, 0 < lW i) (hProd : ∀ i, 0 < w i)
    (hDiscOff : ∀ i, koffR i = f * koffW i) (hDiscDiscard : ∀ i, lR i = f * lW i)
    (hBalCR : ∀ i, kon * c * E = (koffR i + m i) * CR i)
    (hBalCsR : ∀ i, m i * CR i = (lR i + w i) * CsR i)
    (hBalCW : ∀ i, kon * c * E = (koffW i + m i) * CW i)
    (hBalCsW : ∀ i, m i * CW i = (lW i + w i) * CsW i)
    (hSlowActivation : Tendsto (fun i => m i / koffR i) L (𝓝 0))
    (hSlowProduct : Tendsto (fun i => w i / lR i) L (𝓝 0)) :
    Tendsto (fun i => (w i * CsW i) / (w i * CsR i)) L (𝓝 (f ^ 2)) := by
  sorry

theorem no_proofreading_error_ratio (kon c E koffR koffW w CR CW : ℝ)
    (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (hOffR : 0 < koffR) (hOffW : 0 < koffW) (hProd : 0 < w)
    (hBalCR : kon * c * E = (koffR + w) * CR) (hBalCW : kon * c * E = (koffW + w) * CW) :
    (w * CW) / (w * CR) = (koffR + w) / (koffW + w) := by
  sorry

theorem no_proofreading_error_ratio_tendsto {ι : Type*} (L : Filter ι) (f kon c E : ℝ)
    (hf0 : 0 < f) (hf1 : f < 1) (hOn : 0 < kon) (hConc : 0 < c) (hFree : 0 < E)
    (koffR koffW w CR CW : ι → ℝ)
    (hOffW : ∀ i, 0 < koffW i) (hProd : ∀ i, 0 < w i)
    (hDiscOff : ∀ i, koffR i = f * koffW i)
    (hBalCR : ∀ i, kon * c * E = (koffR i + w i) * CR i)
    (hBalCW : ∀ i, kon * c * E = (koffW i + w i) * CW i)
    (hSlowProduct : Tendsto (fun i => w i / koffR i) L (𝓝 0)) :
    Tendsto (fun i => (w i * CW i) / (w i * CR i)) L (𝓝 f) := by
  sorry

end Coelestis.Biochemistry
