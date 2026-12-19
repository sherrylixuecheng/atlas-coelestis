import Mathlib
import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Basic

/-!
# CM-26 · Toda lattice: Lax pair and Liouville integrability (finite nonperiodic chain) (statement)

**Setting.** `n` particles of unit mass on a line with positions `qᵢ` and momenta `pᵢ`
(`i = 0, …, n − 1`), coupled only to their nearest neighbours by the exponential (Toda)
interaction, with free ends (nonperiodic, open chain) and all coupling constants normalised
to `1`:

  `H(q, p) = Σᵢ pᵢ²/2 + Σ_{i=0}^{n−2} exp(qᵢ − qᵢ₊₁)`.

Hamilton's equations are `q̇ᵢ = pᵢ`, `ṗᵢ = Fᵢ` with the force
`Fᵢ = exp(qᵢ₋₁ − qᵢ) − exp(qᵢ − qᵢ₊₁)` (absent terms at the two ends are zero).

**Flaschka variables.** We use `aᵢ = ½ exp((qᵢ − qᵢ₊₁)/2)` (`i ≤ n − 2`) and `bᵢ = −pᵢ/2`. The
Lax matrix `L = todaLax q p` is the real symmetric tridiagonal matrix with diagonal `bᵢ` and
off-diagonal entries `L_{i,i+1} = L_{i+1,i} = aᵢ`; `B = todaLaxB q` is the antisymmetric
tridiagonal matrix with `B_{i,i+1} = aᵢ = −B_{i+1,i}`. Other normalisations in the literature
differ from this one by signs and constant factors; the statements below are for this one.

**Results.**
* `todaHamiltonian_eq_trace`: `H = 2 tr L²`.
* `todaPhaseHamiltonian_hasGradientAt`: the gradients of `H` are `∂H/∂p = p` and
  `∂H/∂q = −F`, so `q̇ = p, ṗ = F` are exactly Hamilton's equations for `H`.
* `toda_lax_equation` (Lax pair): along any differentiable solution of `q̇ = p, ṗ = F`,
  `dL/dt = B L − L B`.
* `toda_trace_pow_const`: hence every `tr L(t)^k`, `k ∈ ℕ`, is constant in time.
* `todaTrace_poissonBracket` (involution): for all `m, k` and constants `c, c'`, the canonical
  Poisson bracket (Physlib's `ClassicalMechanics.poissonBracket` on
  `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, points read as `(p, q)`) of
  `c · tr L^(m+1)` and `c' · tr L^(k+1)` vanishes at every phase-space point.
* `todaTrace_gradients_linearIndependent` (functional independence): at every phase-space
  point the phase-space gradients of `c₀ tr L, c₁ tr L², …, c_{n−1} tr Lⁿ` (all `cₖ ≠ 0`) are
  linearly independent.
* `toda_liouvilleIntegrable`: for `n ≥ 2` the Toda Hamiltonian is Liouville integrable on the
  whole phase space in the sense of PhyslibAlpha's `LiouvilleIntegrableOn` (open dense domain,
  smooth integrals, the Hamiltonian among them, pairwise involution, independent gradients),
  with integrals `tr L^(k+1)` for `k ≠ 1` and `H = 2 tr L²` for `k = 1`.

**Not covered.** The periodic Toda lattice. The eigenvalue formulation: conservation of the
spectrum of `L` is only obtained through the conserved power sums `tr Lᵏ` (the passage to the
characteristic polynomial by Newton's identities is not formalised). Existence or uniqueness of
solutions, the converse of the Lax equation (it fixes only the differences `q̇ᵢ − q̇ᵢ₊₁`),
action–angle variables, the Liouville–Arnold theorem itself, Moser's scattering analysis and
Hénon's explicit integrals. For `n = 1` the system is a free particle and `∇H` vanishes at
`p = 0`, so `toda_liouvilleIntegrable` assumes `n ≥ 2`.

**Proof sketch.** Each entry of `L` along a curve has an explicit derivative; the derivative of
`tr L^(k+1)` is `(k+1) tr(Lᵏ L̇)` by the product rule and cyclicity of the trace. Along the
Toda flow `L̇ = [B, L]` entrywise, and `tr(Lᵏ [B, L]) = 0`. For the brackets, the partial
derivatives are `∂L/∂pᵢ = −½ Eᵢᵢ` and `∂L/∂qᵢ = ½ [Eᵢᵢ, B]`, so
`∂ tr L^(k+1)/∂pᵢ = −(k+1)(Lᵏ)ᵢᵢ/2` and `∂ tr L^(k+1)/∂qᵢ = (k+1)[B, Lᵏ]ᵢᵢ/2`; a coordinate-wise
partial-derivative criterion turns these into Fréchet gradients. The bracket reduces to
`Σᵢ (Mᵢᵢ [B, N]ᵢᵢ − Nᵢᵢ [B, M]ᵢᵢ)` with `M, N` powers of `L`. With
`R(N) = N₊ − N₋` (strictly upper minus strictly lower part), `[R(N), L]` has diagonal
`[B, N]ᵢᵢ` and, when `N` commutes with the tridiagonal `L`, off-diagonal entries
`(N_cc − N_rr) B_rc`; then `0 = tr(M [R(N), L])` is exactly the required identity. For
independence, a vanishing combination gives `X = Σ αₖ Lᵏ` (`k < n`) with zero diagonal and
`[B, X]ᵢᵢ = 0`, hence zero first off-diagonal because all `aᵢ > 0`; since `X` commutes with `L`,
induction over the diagonals gives `X = 0`, and the first column of `Lᵏ` (nonzero in row `k`,
zero below it) forces all `αₖ = 0`.

Catalogue: CM-26.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : ℕ}

/-- Flaschka's Lax matrix: diagonal `−pᵢ/2`, off-diagonal `½ exp((qᵢ − qᵢ₊₁)/2)`. -/
noncomputable def todaLax (q p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then -(p i / 2)
    else if j.val = i.val + 1 then Real.exp ((q i - q j) / 2) / 2
    else if i.val = j.val + 1 then Real.exp ((q j - q i) / 2) / 2 else 0

/-- The antisymmetric partner `B` with `B_{i,i+1} = ½ exp((qᵢ − qᵢ₊₁)/2) = −B_{i+1,i}`. -/
noncomputable def todaLaxB (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then Real.exp ((q i - q j) / 2) / 2
    else if i.val = j.val + 1 then -(Real.exp ((q j - q i) / 2) / 2) else 0

/-- Toda Hamiltonian `Σ pᵢ²/2 + Σ_{j = i+1} exp(qᵢ − q_j)` of the open chain. -/
noncomputable def todaHamiltonian (q p : Fin n → ℝ) : ℝ :=
  ∑ i, p i ^ 2 / 2 + ∑ i, ∑ j, if j.val = i.val + 1 then Real.exp (q i - q j) else 0

/-- Toda force `Fᵢ = exp(qᵢ₋₁ − qᵢ) − exp(qᵢ − qᵢ₊₁)` (missing neighbours contribute `0`). -/
noncomputable def todaForce (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, if i.val = j.val + 1 then Real.exp (q j - q i) else 0) -
    ∑ j, if j.val = i.val + 1 then Real.exp (q i - q j) else 0

/-- `c · tr L^(k+1)` as a phase-space function of `(p, q)`. -/
noncomputable def todaTrace (c : ℝ) (k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * trace (todaLax q p ^ (k + 1))

/-- The Toda Hamiltonian as a phase-space function of `(p, q)` (Physlib's argument order). -/
noncomputable def todaPhaseHamiltonian (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  todaHamiltonian q p

/-- The `n` integrals: `tr L^(k+1)` for `k ≠ 1` and the Hamiltonian `2 tr L²` for `k = 1`. -/
noncomputable def todaIntegral (k : Fin n) (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  todaTrace (if k.val = 1 then 2 else 1) k.val p q

/-- The Toda Hamiltonian is `2 tr L²`. -/
theorem todaHamiltonian_eq_trace (q p : Fin n → ℝ) :
    todaHamiltonian q p = 2 * trace (todaLax q p ^ 2) := by
  sorry

/-- Hamilton's equations for `H` are the Toda equations: `∇ₚH = p` and `∇_qH = −F`. -/
theorem todaPhaseHamiltonian_hasGradientAt (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun p' => todaPhaseHamiltonian p' q) p p ∧
      HasGradientAt (fun q' => todaPhaseHamiltonian p q')
        (WithLp.toLp 2 fun i => -todaForce q i) q := by
  sorry

/-- **Lax pair.** Along a differentiable solution of `q̇ = p`, `ṗ = F`, `dL/dt = B L − L B`. -/
theorem toda_lax_equation (q p : ℝ → Fin n → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce (q t)) t) (t : ℝ) :
    HasDerivAt (fun s => todaLax (q s) (p s))
      (todaLaxB (q t) * todaLax (q t) (p t) - todaLax (q t) (p t) * todaLaxB (q t)) t := by
  sorry

/-- Every `tr L^k` is constant along a differentiable solution of the Toda equations. -/
theorem toda_trace_pow_const (q p : ℝ → Fin n → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce (q t)) t)
    (k : ℕ) (t : ℝ) :
    trace (todaLax (q t) (p t) ^ k) = trace (todaLax (q 0) (p 0) ^ k) := by
  sorry

/-- **Involution.** `{c tr L^(m+1), c' tr L^(k+1)} = 0` at every phase-space point. -/
theorem todaTrace_poissonBracket (c c' : ℝ) (m k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    ClassicalMechanics.poissonBracket (todaTrace c m) (todaTrace c' k) p q = 0 := by
  sorry

/-- **Independence.** The gradients of `c₀ tr L, …, c_{n−1} tr Lⁿ` (`cₖ ≠ 0`) are linearly
independent at every phase-space point. -/
theorem todaTrace_gradients_linearIndependent (c : Fin n → ℝ) (hc : ∀ k, c k ≠ 0)
    (p q : EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun k : Fin n =>
      (gradient (fun p' => todaTrace (c k) k.val p' q) p,
        gradient (fun q' => todaTrace (c k) k.val p q') q)) := by
  sorry

/-- **Liouville integrability** of the open Toda chain with `n ≥ 2` particles on the whole
phase space, in the sense of PhyslibAlpha's `LiouvilleIntegrableOn`. -/
theorem toda_liouvilleIntegrable (hn : 2 ≤ n) :
    ∃ I : ClassicalMechanics.LiouvilleIntegrableOn Set.univ (todaPhaseHamiltonian (n := n)),
      I.f = todaIntegral := by
  sorry

/-- Powers of the Toda Lax matrix have time-independent traces along the equations of motion. -/
theorem toda_trace_pow_hasDerivAt (q p : ℝ → Fin n → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce (q t)) t)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => trace (todaLax (q s) (p s) ^ k)) 0 t := by
  sorry

/-- Formalization result · Position gradient of a Toda trace invariant. -/
theorem todaTrace_hasGradientAt_q (c : ℝ) (k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun q' => todaTrace c k p q')
      (WithLp.toLp 2 fun i => c * ((k + 1) * ((todaLaxB q * todaLax q p ^ k -
        todaLax q p ^ k * todaLaxB q) i i / 2))) q := by
  sorry

/-- Formalization result · Momentum gradient of a Toda trace invariant. -/
theorem todaTrace_hasGradientAt_p (c : ℝ) (k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun p' => todaTrace c k p' q)
      (WithLp.toLp 2 fun i => c * ((k + 1) * -((todaLax q p ^ k) i i / 2))) p := by
  sorry

end Coelestis.ClassicalMechanics
