import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PP-48 · The weak mixing angle `sin²θ_W = 3/8` at the SU(5) unification scale

Theory: in Georgi–Glashow SU(5) the weak isospin `T₃` and the electric charge `Q` are both
generators of SU(5). The weak mixing angle at the unification scale is fixed by group theory:
`sin²θ_W = Tr(T₃²)/Tr(Q²) = 3/8`, the trace running over any complete SU(5) multiplet. In
coupling language, the hypercharge `Y = Q − T₃` must be rescaled to `T_Y = √(3/5) Y` to have the
same trace normalization as `T₃`, so `g' = √(3/5) g₁`, and with `g₁ = g` (unification)
`sin²θ_W = g'²/(g² + g'²) = 3/8` (Georgi, Quinn and Weinberg 1974).

Setting and conventions (those of PP-24, `ParticlePhysics.SU5ChargeQuantization`): the `5` has
slots `Fin 5`, colour on `0, 1, 2` and the weak doublet on `3, 4`, with `5 = (d, d, d, e⁺, ν̄)`.
Weak isospin acts on the `5` as `T₃ = diag(0, 0, 0, 1/2, −1/2)` (`su5IsospinT3`). The charge is
a real diagonal `Q = diag q`. Its weights on the `5̄` are `−q i` and on the `10 = Λ²5` are
`q i + q j` for `i < j`; a full generation is `5̄ ⊕ 10`.
Hypotheses (as in PP-24): `Q` is colour blind (`hColourBlind`), traceless (`hTraceless`), the
antineutrino is neutral (`hNeutral`), and the hypercharge `Q − T₃` is constant on the weak
doublet (`hDoublet`), i.e. `Y` commutes with SU(2). These force `q = (−1/3, −1/3, −1/3, 1, 0)`.
For the coupling version, `c` is the hypercharge normalization: `c² Tr_{5̄}(Y²) = Tr_{5̄}(T₃²)`
(`hNorm`), `g' = c g₁` (`hCoupling`) and `g₁ = g` (`hUnify`), with `g ≠ 0`.
Version: tree-level boundary condition at the unification scale, one generation, real diagonal
generators. Results: `Tr(T₃²)/Tr(Q²) = 3/8` over the `5̄` and over a full generation; `c² = 3/5`;
`sin²θ_W = 3/8`.
Proof sketch: the hypotheses fix `q`; then `Tr_{5̄}(T₃²) = 1/2`, `Tr_{5̄}(Q²) = 4/3`,
`Tr_{gen}(T₃²) = 2`, `Tr_{gen}(Q²) = 16/3`, `Tr_{5̄}(Y²) = 5/6`.
Not covered: renormalization-group running to the electroweak scale (`sin²θ_W ≈ 0.21`
in minimal SU(5)), threshold corrections, the embedding of SU(2) itself (taken as `T₃` above),
non-diagonal generators.
References: Georgi, Quinn and Weinberg (1974), doi:10.1103/PhysRevLett.33.451; Georgi and
Glashow (1974), catalogue key `georgi1974unity`.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

/-- Weak isospin on the `5 = (d, d, d, e⁺, ν̄)`: `T₃ = diag(0, 0, 0, 1/2, −1/2)`. -/
noncomputable def su5IsospinT3 : Fin 5 → ℝ := ![0, 0, 0, 1 / 2, -1 / 2]

/-- `Tr_{5̄}(X²)` for a diagonal generator with weights `w` on the `5` (weights `−w i` on the `5̄`). -/
def su5TraceSqFiveBar (w : Fin 5 → ℝ) : ℝ := ∑ i, (-w i) ^ 2

/-- `Tr_{10}(X²)` for a diagonal generator with weights `w` on the `5`; the `10 = Λ²5` has
weights `w i + w j` for `i < j`. -/
def su5TraceSqTen (w : Fin 5 → ℝ) : ℝ := ∑ i, ∑ j, if i < j then (w i + w j) ^ 2 else 0

/-- `Tr(X²)` over one generation `5̄ ⊕ 10`. -/
def su5TraceSqGeneration (w : Fin 5 → ℝ) : ℝ := su5TraceSqFiveBar w + su5TraceSqTen w

/-- Weak mixing angle from the couplings: `sin²θ_W = g'²/(g² + g'²)`. -/
noncomputable def weinbergSinSq (g g' : ℝ) : ℝ := g' ^ 2 / (g ^ 2 + g' ^ 2)

private lemma charges_eq {q : Fin 5 → ℝ} (hColourBlind : q 0 = q 1 ∧ q 1 = q 2)
    (hTraceless : ∑ i, q i = 0) (hNeutral : q 4 = 0)
    (hDoublet : q 3 - su5IsospinT3 3 = q 4 - su5IsospinT3 4) :
    q 0 = -1 / 3 ∧ q 1 = -1 / 3 ∧ q 2 = -1 / 3 ∧ q 3 = 1 ∧ q 4 = 0 := by
  rw [Fin.sum_univ_five] at hTraceless
  simp only [su5IsospinT3, Matrix.cons_val] at hDoublet
  obtain ⟨h01, h12⟩ := hColourBlind
  refine ⟨?_, ?_, ?_, ?_, hNeutral⟩ <;> linarith

/-- `sin²θ_W = Tr(T₃²)/Tr(Q²) = 3/8` over the `5̄` and over a full generation `5̄ ⊕ 10`. -/
theorem su5_trace_ratio_three_eighths {q : Fin 5 → ℝ} (hColourBlind : q 0 = q 1 ∧ q 1 = q 2)
    (hTraceless : ∑ i, q i = 0) (hNeutral : q 4 = 0)
    (hDoublet : q 3 - su5IsospinT3 3 = q 4 - su5IsospinT3 4) :
    su5TraceSqFiveBar su5IsospinT3 / su5TraceSqFiveBar q = 3 / 8 ∧
      su5TraceSqGeneration su5IsospinT3 / su5TraceSqGeneration q = 3 / 8 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := charges_eq hColourBlind hTraceless hNeutral hDoublet
  simp only [su5TraceSqGeneration, su5TraceSqFiveBar, su5TraceSqTen, Fin.sum_univ_five,
    su5IsospinT3, h0, h1, h2, h3, h4, Matrix.cons_val, Fin.isValue, Fin.reduceLT,
    ite_true, ite_false]
  norm_num

/-- Coupling version: the hypercharge normalization is `c² = 3/5`, and with `g' = c g₁` and
`g₁ = g` the weak mixing angle is `sin²θ_W = g'²/(g² + g'²) = 3/8`. -/
theorem su5_weinberg_angle {q : Fin 5 → ℝ} {c g g₁ g' : ℝ}
    (hColourBlind : q 0 = q 1 ∧ q 1 = q 2) (hTraceless : ∑ i, q i = 0) (hNeutral : q 4 = 0)
    (hDoublet : q 3 - su5IsospinT3 3 = q 4 - su5IsospinT3 4)
    (hNorm : c ^ 2 * su5TraceSqFiveBar (q - su5IsospinT3) = su5TraceSqFiveBar su5IsospinT3)
    (hCoupling : g' = c * g₁) (hUnify : g₁ = g) (hg : g ≠ 0) :
    c ^ 2 = 3 / 5 ∧ weinbergSinSq g g' = 3 / 8 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := charges_eq hColourBlind hTraceless hNeutral hDoublet
  have hc : c ^ 2 = 3 / 5 := by
    simp only [su5TraceSqFiveBar, Fin.sum_univ_five, su5IsospinT3, Pi.sub_apply, h0, h1, h2, h3,
      h4, Matrix.cons_val, Fin.isValue] at hNorm
    norm_num at hNorm
    linarith
  refine ⟨hc, ?_⟩
  rw [weinbergSinSq, hCoupling, hUnify, mul_pow, hc]
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  field_simp
  ring

end Coelestis.ParticlePhysics
