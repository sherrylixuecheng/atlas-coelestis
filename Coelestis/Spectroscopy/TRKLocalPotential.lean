import Coelestis.Spectroscopy.TRKSumRule
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-!
# SP-06 · Thomas–Reiche–Kuhn sum rule from a local potential and the canonical commutator (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/TRKLocalPotential.lean`, under the
same names; the setting is documented there.

Proof sketch for `doubleCommutator_apply_self_of_local`:
1. `⁅V, X⁆ = 0` (locality), so `⁅X, ⁅H, X⁆⁆ = (1/2m) ⁅X, ⁅P², X⁆⁆`.
2. With `C = ⁅X, P⁆`, the ring identity
   `⁅X, ⁅P², X⁆⁆ = −(2 C² + P X C − P C X + X C P − C X P)` holds for all matrices.
3. `C` is anti-Hermitian. Column `g` of `C` is `iħ e_g` (hypothesis), hence so is row `g`;
   column `g` of `C X` is `iħ X e_g` (hypothesis), hence row `g` of `X C` is `iħ` times row `g` of
   `X`. Taking the `(g, g)` entry, the four mixed terms cancel in pairs and `C²` gives `−ħ²`.

Proof sketch for `doubleCommutator_schrodinger` (continuum): `(rψ)'' = 2ψ' + rψ''` and
`(r²ψ)'' = 2ψ + 4rψ' + r²ψ''`; the potential terms cancel because `V` multiplies pointwise, and the
kinetic terms leave `−(ħ²/2m)(−2ψ) = (ħ²/m)ψ`.

Catalogue id SP-06.
-/

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **TRK double-commutator value from `H = P²/2m + V` with a local potential.** Let `X`, `P` be
Hermitian, `V` commute with `X` (a local potential `V(x)`), and `H = diagonal e = P²/(2m) + V`.
If the canonical commutator `[X, P] = iħ` holds on the two vectors `|g⟩` and `X|g⟩`, then
`⟨g|[X,[H,X]]|g⟩ = ħ²/m`, the hypothesis `hTRK` of `trk_sum_rule`. -/
theorem doubleCommutator_apply_self_of_local (m ħ : ℝ) (hm : m ≠ 0) (e : ι → ℝ)
    (X P V : Matrix ι ι ℂ) (hX : X.IsHermitian) (hP : P.IsHermitian) (hLocal : V * X = X * V)
    (hHam : diagonal (fun n => (e n : ℂ)) = ((1 / (2 * m) : ℝ) : ℂ) • (P * P) + V) (g : ι)
    (hCCR : ∀ i, ⁅X, P⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ i, (⁅X, P⁆ * X) i g = (Complex.I * ħ) * X i g) :
    ⁅X, ⁅diagonal (fun n => (e n : ℂ)), X⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ) := by
  set C : Matrix ι ι ℂ := ⁅X, P⁆ with hCdef
  set c : ℂ := Complex.I * ħ with hcdef
  -- Step 1: the local potential drops out.
  have hV : ⁅V, X⁆ = 0 := by rw [Ring.lie_def, hLocal, sub_self]
  have hstep1 : ⁅X, ⁅diagonal (fun n => (e n : ℂ)), X⁆⁆ =
      ((1 / (2 * m) : ℝ) : ℂ) • ⁅X, ⁅P * P, X⁆⁆ := by
    have hadd : ∀ A B : Matrix ι ι ℂ, ⁅X, ⁅A + B, X⁆⁆ = ⁅X, ⁅A, X⁆⁆ + ⁅X, ⁅B, X⁆⁆ := by
      intro A B; simp only [Ring.lie_def]; noncomm_ring
    have hsmul : ∀ (k : ℂ) (A : Matrix ι ι ℂ), ⁅X, ⁅k • A, X⁆⁆ = k • ⁅X, ⁅A, X⁆⁆ := by
      intro k A; simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub, mul_sub, sub_mul]
    rw [hHam, hadd, hsmul, hV]
    simp [Ring.lie_def]
  -- Step 2: ring identity.
  have hstep2 : ⁅X, ⁅P * P, X⁆⁆ =
      -(C * C + C * C + P * X * C - P * (C * X) + X * C * P - C * (X * P)) := by
    simp only [hCdef, Ring.lie_def]; noncomm_ring
  -- Step 3: row and column facts.
  have hCanti : Cᴴ = -C := by
    rw [hCdef, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.eq, hP.eq,
      neg_sub]
  have hcol : ∀ i, C i g = if i = g then c else 0 := by
    intro i; rw [hCCR i, Matrix.one_apply]; split_ifs <;> simp
  have hrow : ∀ i, C g i = if i = g then c else 0 := by
    intro i
    have h1 : C g i = -(Cᴴ g i) := by rw [hCanti]; simp
    rw [h1, conjTranspose_apply, hcol i]
    split_ifs <;> simp [hcdef, Complex.conj_ofReal]
  have hXC : ∀ i, (X * C) g i = c * X g i := by
    intro i
    have h1 : (X * C) g i = star ((X * C)ᴴ i g) := by simp
    rw [h1, conjTranspose_mul, hCanti, hX.eq, neg_mul, Matrix.neg_apply, hCCRx i,
      ← hX.apply g i]
    simp [hcdef, Complex.conj_ofReal]
  have hsum_col : ∀ (A : Matrix ι ι ℂ), (A * C) g g = A g g * c := by
    intro A; rw [Matrix.mul_apply]; simp [hcol, mul_ite]
  have hsum_row : ∀ (A : Matrix ι ι ℂ), (C * A) g g = c * A g g := by
    intro A; rw [Matrix.mul_apply]; simp [hrow, ite_mul]
  have hPCX : (P * (C * X)) g g = c * (P * X) g g := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (C * X) i g = (⁅X, P⁆ * X) i g from rfl, hCCRx i]; ring
  have hXCP : (X * C * P) g g = c * (X * P) g g := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hXC i]; ring
  have hCC : (C * C) g g = c * c := by rw [hsum_col, hrow]; simp
  have hc2 : c * c = -((ħ : ℂ) ^ 2) := by
    rw [hcdef]; ring_nf; rw [Complex.I_sq]; ring
  rw [hstep1, hstep2, Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply,
    hCC, hsum_col, hPCX, hXCP, hsum_row, hc2, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Thomas–Reiche–Kuhn sum rule for `H = P²/2m + V(x)` (local potential, finite basis).** Under the
hypotheses of `doubleCommutator_apply_self_of_local` and `ħ ≠ 0`, the oscillator strengths of `X`
from the reference level `g` sum to one: `Σ_{n≠g} f_n = 1`. The hypothesis `hTRK` of
`trk_sum_rule` is no longer assumed. -/
theorem trk_sum_rule_of_local (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (X P V : Matrix ι ι ℂ) (hX : X.IsHermitian) (hP : P.IsHermitian) (hLocal : V * X = X * V)
    (hHam : diagonal (fun n => (e n : ℂ)) = ((1 / (2 * m) : ℝ) : ℂ) • (P * P) + V) (g : ι)
    (hCCR : ∀ i, ⁅X, P⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ i, (⁅X, P⁆ * X) i g = (Complex.I * ħ) * X i g) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e X g n = 1 :=
  trk_sum_rule m ħ hm hħ e X hX g
    (doubleCommutator_apply_self_of_local m ħ hm e X P V hX hP hLocal hHam g hCCR hCCRx)

/-- **The TRK hypothesis cannot simply be dropped.** Two levels with energies `0, 1`, ground state
`0`, `m = ħ = 1`, and the Hermitian position matrix `diag(0, 1)`: every oscillator strength from `0`
vanishes, so `Σ_{n≠0} f_n = 0 ≠ 1`. Hermiticity and a simple ground state alone do not give the
sum rule. -/
theorem trk_sum_rule_fails_without_hTRK :
    ∃ (e : Fin 2 → ℝ) (x : Matrix (Fin 2) (Fin 2) ℂ), x.IsHermitian ∧ IsSimpleGround e 0 ∧
      (∀ n, oscillatorStrength 1 1 e x 0 n = 0) ∧
      ∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 1 e x 0 n ≠ 1 := by
  refine ⟨![0, 1], diagonal ![0, 1], ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, diagonal]
  · intro n hn; fin_cases n
    · exact absurd rfl hn
    · simp
  · intro n; fin_cases n <;> simp [oscillatorStrength, diagonal]
  · have h : ∀ n, oscillatorStrength 1 1 ![0, 1] (diagonal ![(0 : ℂ), 1]) 0 n = 0 := by
      intro n; fin_cases n <;> simp [oscillatorStrength, diagonal]
    simp [h]

/-! ### Continuum model on twice-differentiable wave functions

`H ψ = −(ħ²/2m) ψ'' + V ψ` with a local potential `V : ℝ → ℂ` (multiplication operator, no
regularity assumed) and `(x ψ)(r) = r ψ(r)`, acting on `ψ : ℝ → ℂ`. On the common domain of
twice-differentiable functions (which contains the Schwartz space and `C_c^∞(ℝ)`) the operator
identity `[x,[H,x]] ψ = (ħ²/m) ψ` holds pointwise. -/

/-- One-dimensional Schrödinger operator with a local potential:
`(H ψ)(r) = −(ħ²/2m) ψ''(r) + V(r) ψ(r)`. -/
noncomputable def schrodingerOp (m ħ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun r => -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv ψ) r + V r * ψ r

/-- Position operator `(x ψ)(r) = r ψ(r)`. -/
def positionOp (ψ : ℝ → ℂ) : ℝ → ℂ := fun r => (r : ℂ) * ψ r

/-- **Canonical double commutator in the continuum (local potential).** For any `m, ħ`, any local
potential `V : ℝ → ℂ` and any twice-differentiable `ψ : ℝ → ℂ`,
`[x,[H,x]] ψ = x([H,x]ψ) − [H,x](xψ) = (ħ²/m) ψ`, where `[H,x]φ = H(xφ) − x(Hφ)` and
`H = −(ħ²/2m) d²/dr² + V`. The potential drops out because it commutes with `x`. -/
theorem doubleCommutator_schrodinger (m ħ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) :
    positionOp (schrodingerOp m ħ V (positionOp ψ) - positionOp (schrodingerOp m ħ V ψ)) -
      (schrodingerOp m ħ V (positionOp (positionOp ψ)) -
        positionOp (schrodingerOp m ħ V (positionOp ψ))) =
      fun r => ((ħ ^ 2 / m : ℝ) : ℂ) * ψ r := by
  have hX : ∀ φ : ℝ → ℂ, Differentiable ℝ φ → Differentiable ℝ (positionOp φ) := by
    intro φ hφ r
    have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    exact h0.differentiableAt.mul (hφ r)
  have hD : ∀ φ : ℝ → ℂ, Differentiable ℝ φ →
      deriv (positionOp φ) = fun r => φ r + (r : ℂ) * deriv φ r := by
    intro φ hφ; funext r
    have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have h := h0.mul (hφ r).hasDerivAt
    have h' := h.deriv
    rw [one_mul] at h'
    exact h'
  have hD2 : ∀ φ : ℝ → ℂ, Differentiable ℝ φ → Differentiable ℝ (deriv φ) →
      deriv (deriv (positionOp φ)) =
        fun r => 2 * deriv φ r + (r : ℂ) * deriv (deriv φ) r := by
    intro φ hφ hφ'
    rw [hD φ hφ]; funext r
    have hsplit : (fun r : ℝ => φ r + (r : ℂ) * deriv φ r) =
        fun r => φ r + positionOp (deriv φ) r := rfl
    have hadd : HasDerivAt (fun y => φ y + positionOp (deriv φ) y)
        (deriv φ r + deriv (positionOp (deriv φ)) r) r :=
      (hφ r).hasDerivAt.add (hX _ hφ' r).hasDerivAt
    rw [hsplit, hadd.deriv, hD _ hφ']
    ring
  have hXψ := hX ψ hψ
  have hXψ' : Differentiable ℝ (deriv (positionOp ψ)) := by
    rw [hD ψ hψ]
    exact fun r => (hψ r).add (hX _ hψ' r)
  have hS : ∀ φ : ℝ → ℂ, schrodingerOp m ħ V φ =
      fun r => -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv φ) r + V r * φ r := fun _ => rfl
  simp only [hS]
  rw [hD2 (positionOp ψ) hXψ hXψ', hD2 ψ hψ hψ', hD ψ hψ]
  funext r
  simp only [positionOp, Pi.sub_apply]
  push_cast
  ring

end Coelestis.Spectroscopy
