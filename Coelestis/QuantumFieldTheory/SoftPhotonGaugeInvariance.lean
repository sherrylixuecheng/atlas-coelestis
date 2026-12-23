import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# QF-147 · Gauge invariance of Weinberg's soft-photon factor and charge conservation

Theory: when a photon of momentum `k → 0` and polarization `ε` is attached to the external
lines of a process with momenta `p_i`, charges `e_i` and signs `η_i` (`+1` outgoing, `−1`
incoming), the amplitude factorizes with the eikonal soft factor
`S(ε, k) = Σ_i η_i e_i (p_i·ε)/(p_i·k)`. Lorentz (gauge) invariance demands that `S` be unchanged
under `ε → ε + c k`; since each term shifts by `c η_i e_i`, this holds exactly when
`Σ_i η_i e_i = 0`, i.e. when charge is conserved in the hard process (Weinberg 1965).

Setting and assumptions: finitely many external lines `Fin n`; four-vectors are `Fin 4 → ℝ`
with the Minkowski product of signature `(+, −, −, −)`. The signs `η_i` and charges `e_i` are
arbitrary real weights. The only hypothesis is that no eikonal denominator vanishes,
`p_i·k ≠ 0` for every `i` (`hEikonal`), as holds for a massive `p_i` or a non-collinear one.
Version: the leading (eikonal) soft factor as a given expression; tree-level, single soft
photon. Results: the shift formula `S(ε + c k) = S(ε) + c Σ η_i e_i` and the equivalence of
gauge invariance with charge conservation.
Proof sketch: `(p_i·(ε + c k))/(p_i·k) = (p_i·ε)/(p_i·k) + c` by bilinearity; sum over `i`.
Not covered: the derivation of soft factorization from Feynman rules or from S-matrix theory,
the soft-graviton analogue (universality of gravitational coupling), loop corrections,
subleading soft theorems.
Reference: Weinberg (1965), doi:10.1103/PhysRev.140.B516.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Finset

/-- Minkowski product of signature `(+, −, −, −)` on `Fin 4 → ℝ`. -/
def minkowskiDot (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Weinberg's eikonal soft-photon factor `S(ε, k) = Σ_i η_i e_i (p_i·ε)/(p_i·k)`. -/
noncomputable def softPhotonFactor {n : ℕ} (η e : Fin n → ℝ) (p : Fin n → Fin 4 → ℝ)
    (ε k : Fin 4 → ℝ) : ℝ :=
  ∑ i, η i * e i * minkowskiDot (p i) ε / minkowskiDot (p i) k

/-- Gauge shift of the soft factor: `S(ε + c k) = S(ε) + c Σ_i η_i e_i`. -/
theorem softPhotonFactor_gauge_shift {n : ℕ} (η e : Fin n → ℝ) (p : Fin n → Fin 4 → ℝ)
    (ε k : Fin 4 → ℝ) (c : ℝ) (hEikonal : ∀ i, minkowskiDot (p i) k ≠ 0) :
    softPhotonFactor η e p (ε + c • k) k
      = softPhotonFactor η e p ε k + c * ∑ i, η i * e i := by
  rw [softPhotonFactor, softPhotonFactor, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hk := hEikonal i
  have hLin : minkowskiDot (p i) (ε + c • k)
      = minkowskiDot (p i) ε + c * minkowskiDot (p i) k := by
    simp only [minkowskiDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hLin]
  field_simp

/-- Soft-photon gauge invariance holds iff charge is conserved:
`(∀ ε c, S(ε + c k) = S(ε)) ↔ Σ_i η_i e_i = 0`. -/
theorem softPhotonFactor_gauge_invariant_iff {n : ℕ} (η e : Fin n → ℝ)
    (p : Fin n → Fin 4 → ℝ) (k : Fin 4 → ℝ) (hEikonal : ∀ i, minkowskiDot (p i) k ≠ 0) :
    (∀ (ε : Fin 4 → ℝ) (c : ℝ),
        softPhotonFactor η e p (ε + c • k) k = softPhotonFactor η e p ε k) ↔
      ∑ i, η i * e i = 0 := by
  constructor
  · intro hInv
    have h := hInv 0 1
    rw [softPhotonFactor_gauge_shift η e p 0 k 1 hEikonal] at h
    linarith
  · intro hCons ε c
    rw [softPhotonFactor_gauge_shift η e p ε k c hEikonal, hCons, mul_zero, add_zero]

end Coelestis.QuantumFieldTheory
