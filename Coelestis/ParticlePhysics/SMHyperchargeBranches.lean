import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# PP-33 · Hypercharge branches from local anomalies without Yukawa hypotheses

For one Standard Model generation without a right-handed neutrino, q,u,d,l,e
are left-handed hypercharges, so u,d,e are charges of conjugate singlets.
The mixed color, weak and gravitational equations determine d,l,e in terms of
q,u. The cubic U(1) equation factors as q(u+4q)(u−2q)=0. Thus for q≠0 the
quark singlet charges are fixed up to exchange, without imposing Yukawa
charge relations. The q=0 branch remains algebraically distinct.

SU(3)³ supplement (PP-33.2–PP-33.4, appended 2026-12-25 by Claude Opus 5.5 medium for the PP-12
restore). The cubic coefficient `tr(ρ(a){ρ(b), ρ(c)})` is evaluated on the colour
representations of the left-handed fields of one generation, `Q ~ (3,2)` as `X ⊗ 1₂`,
`u^c, d^c ~ 3̄` as `−Xᵀ`, `L, e^c` as colour singlets (`0`), for arbitrary complex `3 × 3`
generators. It vanishes as `2 A(3) − A(3) − A(3) = 0`. The representation content is a hypothesis
of the model; the triangle-diagram derivation of the coefficient is not covered.
-/

namespace Coelestis.ParticlePhysics

/-- The four local anomaly equations determine the nonzero-doublet branch up to scale and exchange. -/
theorem sm_hypercharge_local_anomaly_branches (q u d l e : ℚ)
    (hColor : 2 * q + u + d = 0) (hWeak : 3 * q + l = 0)
    (hGrav : 6 * q + 3 * u + 3 * d + 2 * l + e = 0)
    (hCube : 6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0) :
    l = -3 * q ∧ e = 6 * q ∧
      ((q = 0 ∧ d = -u) ∨ (u = -4 * q ∧ d = 2 * q) ∨ (u = 2 * q ∧ d = -4 * q)) := by
  have hl : l = -3 * q := by linarith
  have he : e = 6 * q := by linarith
  have hd : d = -2 * q - u := by linarith
  rw [hl, he, hd] at hCube
  have hf : q * ((u + 4 * q) * (u - 2 * q)) = 0 := by
    linear_combination -(1 / 18 : ℚ) * hCube
  refine ⟨hl, he, ?_⟩
  rcases mul_eq_zero.mp hf with hq | hUD
  · exact Or.inl ⟨hq, by linarith⟩
  rcases mul_eq_zero.mp hUD with hu | hu
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-! ## PP-12 restore (appended 2026-12-25, Claude Opus 5.5 medium): SU(3)³ anomaly cancellation
in one generation. -/

section SU3Cubic

open Matrix Kronecker

/-- Symmetrized cubic anomaly coefficient `tr(ρ(a) {ρ(b), ρ(c)})`. -/
def cubicAnomaly {ι : Type*} [Fintype ι] (a b c : Matrix ι ι ℂ) : ℂ :=
  trace (a * (b * c + c * b))

/-- The colour generator on the `(3, 2)` quark doublet `Q`: `X ⊗ 1₂`. -/
def quarkDoubletColour (a : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The colour generator on an antitriplet `3̄`: `-Xᵀ`. -/
def antitripletColour (a : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := -aᵀ

/-- Sum of the SU(3)³ anomaly coefficients over the left-handed Weyl fields of one generation:
`Q ~ (3,2)`, `u^c ~ 3̄`, `d^c ~ 3̄`, `L ~ (1,2)`, `e^c ~ 1`. -/
def smGenerationSU3CubicAnomaly (a b c : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  cubicAnomaly (quarkDoubletColour a) (quarkDoubletColour b) (quarkDoubletColour c) +
  cubicAnomaly (antitripletColour a) (antitripletColour b) (antitripletColour c) +
  cubicAnomaly (antitripletColour a) (antitripletColour b) (antitripletColour c) +
  cubicAnomaly (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
  cubicAnomaly (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0

/-- **PP-33.2.** On `Q ~ (3, 2)` the colour generator `X ⊗ 1₂` gives twice the triplet
coefficient. -/
theorem cubicAnomaly_quarkDoublet (a b c : Matrix (Fin 3) (Fin 3) ℂ) :
    cubicAnomaly (quarkDoubletColour a) (quarkDoubletColour b) (quarkDoubletColour c) =
      2 * cubicAnomaly a b c := by
  simp only [cubicAnomaly, quarkDoubletColour, ← mul_kronecker_mul, ← add_kronecker,
    trace_kronecker, Matrix.mul_one, trace_one, Fintype.card_fin]
  push_cast; ring

/-- **PP-33.3.** On an antitriplet (`X ↦ -Xᵀ`) the cubic coefficient is minus the triplet
one, for all complex `3 × 3` matrices. -/
theorem cubicAnomaly_antitriplet (a b c : Matrix (Fin 3) (Fin 3) ℂ) :
    cubicAnomaly (antitripletColour a) (antitripletColour b) (antitripletColour c) =
      -cubicAnomaly a b c := by
  simp only [cubicAnomaly, antitripletColour, neg_mul_neg, Matrix.neg_mul, Matrix.mul_add,
    trace_neg, trace_add, ← Matrix.transpose_mul, trace_transpose]
  rw [Matrix.trace_mul_cycle c b a, Matrix.trace_mul_cycle b c a, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  ring

/-- **PP-33.4 · SU(3)³ anomaly cancellation in one generation.** `2·A(3) − A(3) − A(3) + 0 + 0
= 0` for every triple of colour generators. -/
theorem sm_generation_su3_cubic_anomaly_cancels (a b c : Matrix (Fin 3) (Fin 3) ℂ) :
    smGenerationSU3CubicAnomaly a b c = 0 := by
  rw [smGenerationSU3CubicAnomaly, cubicAnomaly_quarkDoublet, cubicAnomaly_antitriplet]
  simp [cubicAnomaly]
  ring

end SU3Cubic

end Coelestis.ParticlePhysics
