import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# PP-04 · Gell-Mann–Okubo mass relations for baryons

Assume the first-order flavour SU(3) breaking ansatz
`M = a + b Y + c (I (I + 1) - Y^2 / 4)` on each multiplet, with real coefficients shared by
that multiplet. Here `M` is the isospin-symmetric baryon mass in common units, `Y` is
hypercharge (`Y = 1 + S` for these baryons, where `S` is strangeness), and `I` is total
isospin. The octet and decuplet may use independent coefficients.

Substitute the corresponding `(Y, I)` labels. In the octet a linear combination cancels
all three coefficients. In the decuplet `I = 1 + Y / 2` makes the ansatz affine in `Y`,
which drops by one between successive isospin multiplets. The formula and labels are
inputs. This formalization gives no QCD derivation or estimate of higher-order corrections.
-/

namespace Coelestis.ParticlePhysics

/-- The first-order mass ansatz evaluated at hypercharge `Y` and total isospin `I`. -/
noncomputable def gellMannOkuboMass (a b c Y I : ℝ) : ℝ :=
  a + b * Y + c * (I * (I + 1) - Y ^ 2 / 4)

/-- The spin-`1/2` baryon octet obeys the Gell-Mann–Okubo mass relation. -/
theorem gellMannOkubo_octet (a b c mN mLambda mSigma mXi : ℝ)
    (hN : mN = gellMannOkuboMass a b c 1 (1 / 2))
    (hLambda : mLambda = gellMannOkuboMass a b c 0 0)
    (hSigma : mSigma = gellMannOkuboMass a b c 0 1)
    (hXi : mXi = gellMannOkuboMass a b c (-1) (1 / 2)) :
    2 * (mN + mXi) = 3 * mLambda + mSigma := by
  rw [hN, hLambda, hSigma, hXi]
  unfold gellMannOkuboMass
  ring

/-- The spin-`3/2` baryon decuplet has equal mass steps in order of decreasing hypercharge. -/
theorem gellMannOkubo_decuplet (a b c mDelta mSigmaStar mXiStar mOmega : ℝ)
    (hDelta : mDelta = gellMannOkuboMass a b c 1 (3 / 2))
    (hSigmaStar : mSigmaStar = gellMannOkuboMass a b c 0 1)
    (hXiStar : mXiStar = gellMannOkuboMass a b c (-1) (1 / 2))
    (hOmega : mOmega = gellMannOkuboMass a b c (-2) 0) :
    mSigmaStar - mDelta = -(b + 3 * c / 2) ∧
      mXiStar - mSigmaStar = -(b + 3 * c / 2) ∧
      mOmega - mXiStar = -(b + 3 * c / 2) := by
  rw [hDelta, hSigmaStar, hXiStar, hOmega]
  unfold gellMannOkuboMass
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Coelestis.ParticlePhysics

/-!
## PP-04 · Gell-Mann–Okubo mass formula from first-order spurion breaking

Theory: flavour SU(3) with first-order breaking by the strange-quark mass. The breaking is a
spurion `S = diag(0, 0, 1)` in the flavour space `(u, d, s)`, which transforms as a singlet plus
the eighth octet component.

Setting, octet: the spin-1/2 baryon octet is the real traceless `3 × 3` matrix `B` in the
standard positions (`p` at `(1,3)`, `Σ⁺` at `(1,2)`, `Ξ⁰` at `(3,2)`, `Σ⁰ ∝ diag(1,-1,0)`,
`Λ ∝ diag(1,1,-2)`). The mass Lagrangian to first order in `S` is the combination of the three
invariants `Tr(Bᵀ B)`, `Tr(Bᵀ S B)` and `Tr(Bᵀ B S)` with real coefficients `α, β, γ` (the
singlet mass and the two independent `F`/`D` couplings). The mass of a state is the quadratic
form divided by its norm `Tr(Bᵀ B)`.

Setting, decuplet: the spin-3/2 decuplet is a real symmetric tensor `T_{ijk}`, and the only
first-order invariant besides the norm is `T_{ijk} S_{kl} T_{ijl}`, with coefficients `α, β`.
We evaluate the highest-isospin member of each multiplet (`Δ⁺⁺ = uuu`, `Σ*⁺ ∼ uus`,
`Ξ*⁰ ∼ uss`, `Ω⁻ = sss`).

Result: the octet masses are `m_N = α + γ`, `m_Σ = α`, `m_Λ = α + 2(β+γ)/3`, `m_Ξ = α + β`.
These have the Gell-Mann–Okubo form `a + bY + c(I(I+1) - Y²/4)` with
`a = α + 2(β+γ)/3`, `b = (γ-β)/2`, `c = -(β+γ)/3`, so the hypotheses of
`gellMannOkubo_octet` are derived rather than assumed, and `2(m_N + m_Ξ) = 3 m_Λ + m_Σ`
follows. The decuplet masses are `α + β n_s / 3` with `n_s` strange quarks, which has the GMO
form with `a = α + β/3`, `b = -β/3`, `c = 0`, giving equal spacing `β/3`.

Not covered: the proof that these invariants exhaust the SU(3)-invariant terms linear in the
spurion (the Wigner–Eckart counting), isospin breaking, second-order breaking, and any QCD
derivation of the coefficients. The Gell-Mann–Okubo form is an output here, not an input.

Proof sketch: expand each trace or tensor contraction entrywise over `Fin 3`, divide by the
norm, and substitute into the theorems of `GellMannOkubo`.

Catalogue: PP-04. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix

/-- The strange-quark mass spurion `diag(0, 0, 1)` in flavour space `(u, d, s)`. -/
noncomputable def flavourStrangeSpurion : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- First-order SU(3)-breaking quadratic form on the octet matrix `B`:
`α Tr(Bᵀ B) + β Tr(Bᵀ S B) + γ Tr(Bᵀ B S)`. -/
noncomputable def octetSpurionForm (α β γ : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  α * trace (Bᵀ * B) + β * trace (Bᵀ * flavourStrangeSpurion * B) +
    γ * trace (Bᵀ * B * flavourStrangeSpurion)

/-- The mass of an octet state: the breaking form divided by the norm `Tr(Bᵀ B)`. -/
noncomputable def octetSpurionMass (α β γ : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  octetSpurionForm α β γ B / trace (Bᵀ * B)

/-- The proton in the octet matrix. -/
noncomputable def octetProton : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- The `Σ⁺` in the octet matrix. -/
noncomputable def octetSigmaPlus : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The `Σ⁰` in the octet matrix, unnormalized. -/
noncomputable def octetSigmaZero : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

/-- The `Λ` in the octet matrix, unnormalized. -/
noncomputable def octetLambda : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- The `Ξ⁰` in the octet matrix. -/
noncomputable def octetXiZero : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 1, 0]

/-- First-order SU(3)-breaking form on a decuplet tensor:
`∑ T_{ijk} (α δ_{kl} + β S_{kl}) T_{ijl}`. -/
noncomputable def decupletSpurionForm (α β : ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    T i j k * (α * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l + β * flavourStrangeSpurion k l) * T i j l

/-- The norm `∑ T_{ijk}²` of a decuplet tensor. -/
noncomputable def decupletNorm (T : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, T i j k ^ 2

/-- The mass of a decuplet state: the breaking form divided by the norm. -/
noncomputable def decupletSpurionMass (α β : ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  decupletSpurionForm α β T / decupletNorm T

/-- `Δ⁺⁺ = uuu`. -/
noncomputable def decupletDelta (i j k : Fin 3) : ℝ :=
  if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0

/-- `Σ*⁺ ∼ uus`, symmetrized and unnormalized. -/
noncomputable def decupletSigmaStar (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 0) then 1 else 0

/-- `Ξ*⁰ ∼ uss`, symmetrized and unnormalized. -/
noncomputable def decupletXiStar (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 2 ∧ k = 0) then 1 else 0

/-- `Ω⁻ = sss`. -/
noncomputable def decupletOmega (i j k : Fin 3) : ℝ :=
  if i = 2 ∧ j = 2 ∧ k = 2 then 1 else 0

/-- The three octet traces of the proton. -/
theorem octetProton_traces :
    trace (octetProtonᵀ * octetProton) = 1 ∧
      trace (octetProtonᵀ * flavourStrangeSpurion * octetProton) = 0 ∧
      trace (octetProtonᵀ * octetProton * flavourStrangeSpurion) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [octetProton, flavourStrangeSpurion, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num

/-- The three octet traces of `Σ⁺`. -/
theorem octetSigmaPlus_traces :
    trace (octetSigmaPlusᵀ * octetSigmaPlus) = 1 ∧
      trace (octetSigmaPlusᵀ * flavourStrangeSpurion * octetSigmaPlus) = 0 ∧
      trace (octetSigmaPlusᵀ * octetSigmaPlus * flavourStrangeSpurion) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [octetSigmaPlus, flavourStrangeSpurion, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num

/-- The three octet traces of `Σ⁰`. -/
theorem octetSigmaZero_traces :
    trace (octetSigmaZeroᵀ * octetSigmaZero) = 2 ∧
      trace (octetSigmaZeroᵀ * flavourStrangeSpurion * octetSigmaZero) = 0 ∧
      trace (octetSigmaZeroᵀ * octetSigmaZero * flavourStrangeSpurion) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [octetSigmaZero, flavourStrangeSpurion, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num

/-- The three octet traces of `Λ`. -/
theorem octetLambda_traces :
    trace (octetLambdaᵀ * octetLambda) = 6 ∧
      trace (octetLambdaᵀ * flavourStrangeSpurion * octetLambda) = 4 ∧
      trace (octetLambdaᵀ * octetLambda * flavourStrangeSpurion) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [octetLambda, flavourStrangeSpurion, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num

/-- The three octet traces of `Ξ⁰`. -/
theorem octetXiZero_traces :
    trace (octetXiZeroᵀ * octetXiZero) = 1 ∧
      trace (octetXiZeroᵀ * flavourStrangeSpurion * octetXiZero) = 1 ∧
      trace (octetXiZeroᵀ * octetXiZero * flavourStrangeSpurion) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [octetXiZero, flavourStrangeSpurion, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num

/-- Octet masses from first-order spurion breaking. The two `Σ` states are degenerate. -/
theorem octet_spurion_masses (α β γ : ℝ) :
    octetSpurionMass α β γ octetProton = α + γ ∧
      octetSpurionMass α β γ octetSigmaPlus = α ∧
      octetSpurionMass α β γ octetSigmaZero = α ∧
      octetSpurionMass α β γ octetLambda = α + 2 * (β + γ) / 3 ∧
      octetSpurionMass α β γ octetXiZero = α + β := by
  obtain ⟨hN₁, hN₂, hN₃⟩ := octetProton_traces
  obtain ⟨hSp₁, hSp₂, hSp₃⟩ := octetSigmaPlus_traces
  obtain ⟨hS0₁, hS0₂, hS0₃⟩ := octetSigmaZero_traces
  obtain ⟨hL₁, hL₂, hL₃⟩ := octetLambda_traces
  obtain ⟨hX₁, hX₂, hX₃⟩ := octetXiZero_traces
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold octetSpurionMass octetSpurionForm
  · rw [hN₁, hN₂, hN₃]; ring
  · rw [hSp₁, hSp₂, hSp₃]; ring
  · rw [hS0₁, hS0₂, hS0₃]; ring
  · rw [hL₁, hL₂, hL₃]; ring
  · rw [hX₁, hX₂, hX₃]; ring

/-- The spurion octet masses have the Gell-Mann–Okubo form, with derived coefficients. -/
theorem octet_spurion_gellMannOkubo_form (α β γ : ℝ) :
    octetSpurionMass α β γ octetProton =
        gellMannOkuboMass (α + 2 * (β + γ) / 3) ((γ - β) / 2) (-(β + γ) / 3) 1 (1 / 2) ∧
      octetSpurionMass α β γ octetLambda =
        gellMannOkuboMass (α + 2 * (β + γ) / 3) ((γ - β) / 2) (-(β + γ) / 3) 0 0 ∧
      octetSpurionMass α β γ octetSigmaPlus =
        gellMannOkuboMass (α + 2 * (β + γ) / 3) ((γ - β) / 2) (-(β + γ) / 3) 0 1 ∧
      octetSpurionMass α β γ octetXiZero =
        gellMannOkuboMass (α + 2 * (β + γ) / 3) ((γ - β) / 2) (-(β + γ) / 3) (-1) (1 / 2) := by
  obtain ⟨hN, hSp, -, hL, hX⟩ := octet_spurion_masses α β γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hN]; simp only [gellMannOkuboMass]; ring
  · rw [hL]; simp only [gellMannOkuboMass]; ring
  · rw [hSp]; simp only [gellMannOkuboMass]; ring
  · rw [hX]; simp only [gellMannOkuboMass]; ring

/-- The Gell-Mann–Okubo octet relation `2(m_N + m_Ξ) = 3 m_Λ + m_Σ`, derived from first-order
spurion breaking rather than assumed in Gell-Mann–Okubo form. -/
theorem gellMannOkubo_octet_of_spurion (α β γ : ℝ) :
    2 * (octetSpurionMass α β γ octetProton + octetSpurionMass α β γ octetXiZero) =
      3 * octetSpurionMass α β γ octetLambda + octetSpurionMass α β γ octetSigmaPlus := by
  obtain ⟨hN, hL, hS, hX⟩ := octet_spurion_gellMannOkubo_form α β γ
  exact gellMannOkubo_octet _ _ _ _ _ _ _ hN hL hS hX

/-- Norm and breaking form of `Δ⁺⁺`. -/
theorem decupletDelta_values (α β : ℝ) :
    decupletNorm decupletDelta = 1 ∧ decupletSpurionForm α β decupletDelta = α := by
  constructor <;>
    simp only [decupletNorm, decupletSpurionForm, Fin.sum_univ_three] <;>
    simp [decupletDelta, flavourStrangeSpurion, Matrix.one_apply] <;> ring

/-- Norm and breaking form of `Σ*⁺`. -/
theorem decupletSigmaStar_values (α β : ℝ) :
    decupletNorm decupletSigmaStar = 3 ∧
      decupletSpurionForm α β decupletSigmaStar = 3 * α + β := by
  constructor <;>
    simp only [decupletNorm, decupletSpurionForm, Fin.sum_univ_three] <;>
    simp [decupletSigmaStar, flavourStrangeSpurion, Matrix.one_apply] <;> ring

/-- Norm and breaking form of `Ξ*⁰`. -/
theorem decupletXiStar_values (α β : ℝ) :
    decupletNorm decupletXiStar = 3 ∧
      decupletSpurionForm α β decupletXiStar = 3 * α + 2 * β := by
  constructor <;>
    simp only [decupletNorm, decupletSpurionForm, Fin.sum_univ_three] <;>
    simp [decupletXiStar, flavourStrangeSpurion, Matrix.one_apply] <;> ring

/-- Norm and breaking form of `Ω⁻`. -/
theorem decupletOmega_values (α β : ℝ) :
    decupletNorm decupletOmega = 1 ∧ decupletSpurionForm α β decupletOmega = α + β := by
  constructor <;>
    simp only [decupletNorm, decupletSpurionForm, Fin.sum_univ_three] <;>
    simp [decupletOmega, flavourStrangeSpurion, Matrix.one_apply] <;> ring

/-- Decuplet masses from first-order spurion breaking: `α + β n_s / 3`. -/
theorem decuplet_spurion_masses (α β : ℝ) :
    decupletSpurionMass α β decupletDelta = α ∧
      decupletSpurionMass α β decupletSigmaStar = α + β / 3 ∧
      decupletSpurionMass α β decupletXiStar = α + 2 * β / 3 ∧
      decupletSpurionMass α β decupletOmega = α + β := by
  obtain ⟨hD₁, hD₂⟩ := decupletDelta_values α β
  obtain ⟨hS₁, hS₂⟩ := decupletSigmaStar_values α β
  obtain ⟨hX₁, hX₂⟩ := decupletXiStar_values α β
  obtain ⟨hO₁, hO₂⟩ := decupletOmega_values α β
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold decupletSpurionMass
  · rw [hD₁, hD₂]; ring
  · rw [hS₁, hS₂]; ring
  · rw [hX₁, hX₂]; ring
  · rw [hO₁, hO₂]; ring

/-- Decuplet equal spacing `β/3`, derived from first-order spurion breaking through the
Gell-Mann–Okubo form with `a = α + β/3`, `b = -β/3`, `c = 0`. -/
theorem gellMannOkubo_decuplet_of_spurion (α β : ℝ) :
    decupletSpurionMass α β decupletSigmaStar - decupletSpurionMass α β decupletDelta = β / 3 ∧
      decupletSpurionMass α β decupletXiStar - decupletSpurionMass α β decupletSigmaStar =
        β / 3 ∧
      decupletSpurionMass α β decupletOmega - decupletSpurionMass α β decupletXiStar = β / 3 := by
  obtain ⟨hD, hS, hX, hO⟩ := decuplet_spurion_masses α β
  have hForm := gellMannOkubo_decuplet (α + β / 3) (-β / 3) 0
    (decupletSpurionMass α β decupletDelta) (decupletSpurionMass α β decupletSigmaStar)
    (decupletSpurionMass α β decupletXiStar) (decupletSpurionMass α β decupletOmega)
    (by rw [hD]; simp only [gellMannOkuboMass]; ring)
    (by rw [hS]; simp only [gellMannOkuboMass]; ring)
    (by rw [hX]; simp only [gellMannOkuboMass]; ring)
    (by rw [hO]; simp only [gellMannOkuboMass]; ring)
  obtain ⟨h₁, h₂, h₃⟩ := hForm
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁]; ring
  · rw [h₂]; ring
  · rw [h₃]; ring

-- ==== appended: R-POOL-1 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## PP-04.5 · Octet relation from an SU(3)-equivariant mass operator

Version: first-order breaking by an SU(3)-equivariant mass operator, linear in the spurion, with
no choice of invariants. The proof uses only a few group elements. Diagonal phases remove cross
terms. Signed permutation matrices of determinant one move the indices and the spurion. Unitaries
with entries `(1 ± i)/2` rotate a diagonal state `diag(1,-1)` in one plane into `i E_ij - i E_ji`.
The parallelogram identity gives the value on `Λ`. Linearity in the spurion splits
`diag(x, x, z) = x 1 + (z - x) E₃₃`. Added by Claude Opus 5.5 medium (R-POOL-1, 2026-12-25).
-/

section GMOEquivariant

open Complex


/-- `q Y B' B = tr (B'† Φ_Y B)`. -/
private noncomputable def gmoQ
    (Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (Y B' B : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  Matrix.trace (star B' * Φ Y B)

section GMOProofA

variable (Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
variable (hEquiv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ X B : Matrix (Fin 3) (Fin 3) ℂ,
      Φ (U * X * star U) (U * B * star U) = U * Φ X B * star U)

include hEquiv in
private lemma gmoQ_conj {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    {Y Y' B₁ B₁' B₂ B₂' : Matrix (Fin 3) (Fin 3) ℂ} (hY : U * Y * star U = Y')
    (h₁ : U * B₁ * star U = B₁') (h₂ : U * B₂ * star U = B₂') :
    gmoQ Φ Y' B₁' B₂' = gmoQ Φ Y B₁ B₂ := by
  subst hY h₁ h₂
  have hu : star U * U = 1 :=
    mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hU).1
  unfold gmoQ
  rw [hEquiv U hU]
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hu, Matrix.one_mul, Matrix.trace_mul_comm U,
    Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]

private lemma mem_su3 {U : Matrix (Fin 3) (Fin 3) ℂ} (h₁ : U * star U = 1) (h₂ : U.det = 1) :
    U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr h₁, h₂⟩

/-- Additivity of `q` in the operator argument. -/
private lemma gmoQ_add_left (Y₁ Y₂ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    gmoQ Φ (Y₁ + Y₂) B₁ B₂ = gmoQ Φ Y₁ B₁ B₂ + gmoQ Φ Y₂ B₁ B₂ := by
  simp [gmoQ, Matrix.mul_add, Matrix.trace_add]

private lemma gmoQ_smul_left (c : ℂ) (Y B₁ B₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    gmoQ Φ (c • Y) B₁ B₂ = c * gmoQ Φ Y B₁ B₂ := by
  simp [gmoQ, Matrix.mul_smul, Matrix.trace_smul]

/-- Sesquilinear expansion of `q Y (a A + b B) (a A + b B)`. -/
private lemma gmoQ_expand (Y A B : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    gmoQ Φ Y (a • A + b • B) (a • A + b • B) =
      star a * a * gmoQ Φ Y A A + star b * b * gmoQ Φ Y B B +
        star a * b * gmoQ Φ Y A B + star b * a * gmoQ Φ Y B A := by
  simp only [gmoQ, star_add, star_smul, map_add, map_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

end GMOProofA


/-! ### Concrete matrices -/

local notation "M3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "E₁₂" => (!![0, 1, 0; 0, 0, 0; 0, 0, 0] : M3)
local notation "E₂₁" => (!![0, 0, 0; 1, 0, 0; 0, 0, 0] : M3)
local notation "E₁₃" => (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : M3)
local notation "E₃₁" => (!![0, 0, 0; 0, 0, 0; 1, 0, 0] : M3)
local notation "E₂₃" => (!![0, 0, 0; 0, 0, 1; 0, 0, 0] : M3)
local notation "E₃₂" => (!![0, 0, 0; 0, 0, 0; 0, 1, 0] : M3)
local notation "E₁₁" => (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : M3)
local notation "E₂₂" => (!![0, 0, 0; 0, 1, 0; 0, 0, 0] : M3)
local notation "E₃₃" => (!![0, 0, 0; 0, 0, 0; 0, 0, 1] : M3)
local notation "D₁₂" => (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : M3)
local notation "D₁₃" => (!![1, 0, 0; 0, 0, 0; 0, 0, -1] : M3)
local notation "D₂₃" => (!![0, 0, 0; 0, 1, 0; 0, 0, -1] : M3)
local notation "W₁₂" => (!![(1 + I) / 2, (1 - I) / 2, 0; (1 - I) / 2, (1 + I) / 2, 0; 0, 0, -I] : M3)
local notation "W₁₃" => (!![(1 + I) / 2, 0, (1 - I) / 2; 0, -I, 0; (1 - I) / 2, 0, (1 + I) / 2] : M3)
local notation "W₂₃" => (!![-I, 0, 0; 0, (1 + I) / 2, (1 - I) / 2; 0, (1 - I) / 2, (1 + I) / 2] : M3)
local notation "P₁₂" => (!![I, 0, 0; 0, 1, 0; 0, 0, -I] : M3)
local notation "P₁₃" => (!![I, 0, 0; 0, -I, 0; 0, 0, 1] : M3)
local notation "P₂₃" => (!![-I, 0, 0; 0, I, 0; 0, 0, 1] : M3)
local notation "S₁₂" => (!![0, -1, 0; -1, 0, 0; 0, 0, -1] : M3)
local notation "S₁₃" => (!![0, 0, -1; 0, -1, 0; -1, 0, 0] : M3)
local notation "S₂₃" => (!![-1, 0, 0; 0, 0, -1; 0, -1, 0] : M3)

/-- Entry-by-entry evaluation of a `3 × 3` complex matrix identity. -/
local macro "mat3" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq]) <;> (try ring_nf)))

/-- Determinant evaluation of a `3 × 3` complex matrix. -/
local macro "det3" : tactic =>
  `(tactic| (simp [Matrix.det_fin_three] <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;>
    (try ring_nf)))

private lemma su3_W₁₂ : W₁₂ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_W₁₃ : W₁₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_W₂₃ : W₂₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_P₁₂ : P₁₂ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_P₁₃ : P₁₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_P₂₃ : P₂₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_S₁₂ : S₁₂ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_S₁₃ : S₁₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)
private lemma su3_S₂₃ : S₂₃ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mem_su3 (by mat3) (by det3)

section GMOProof2

variable (Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
variable (hEquiv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ X B : Matrix (Fin 3) (Fin 3) ℂ,
      Φ (U * X * star U) (U * B * star U) = U * Φ X B * star U)

include hEquiv in
/-- A cross term between two states that a diagonal phase scales by `i` and `-i` vanishes. -/
private lemma gmoQ_cross_zero {U Y A B : M3} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hY : U * Y * star U = Y) (hA : U * A * star U = I • A) (hB : U * B * star U = (-I) • B) :
    gmoQ Φ Y A B = 0 := by
  have h := gmoQ_conj Φ hEquiv hU hY hA hB
  have hs : gmoQ Φ Y (I • A) ((-I) • B) = -gmoQ Φ Y A B := by
    simp only [gmoQ, star_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  rw [hs] at h
  linear_combination (-1 / 2 : ℂ) * h

include hEquiv in
/-- Rotation step: if `W` fixes `Y` and turns the diagonal `D` into `i A - i B`, and a phase `P`
fixing `Y` scales `A` by `i` and `B` by `-i`, then `q(D) = q(A) + q(B)`. -/
private lemma gmoQ_rotate {W P Y D A B : M3} (hW : W ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (hWY : W * Y * star W = Y)
    (hWD : W * D * star W = I • A + (-I) • B) (hPY : P * Y * star P = Y)
    (hPA : P * A * star P = I • A) (hPB : P * B * star P = (-I) • B) :
    gmoQ Φ Y D D = gmoQ Φ Y A A + gmoQ Φ Y B B := by
  have h := gmoQ_conj Φ hEquiv hW hWY hWD hWD
  rw [gmoQ_expand] at h
  have hAB := gmoQ_cross_zero Φ hEquiv hP hPY hPA hPB
  have hBA : gmoQ Φ Y B A = 0 := by
    have h' := gmoQ_conj Φ hEquiv hP hPY hPB hPA
    have hs : gmoQ Φ Y ((-I) • B) (I • A) = -gmoQ Φ Y B A := by
      simp only [gmoQ, star_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def, map_neg, Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
    rw [hs] at h'
    linear_combination (-1 / 2 : ℂ) * h'
  rw [hAB, hBA] at h
  simp only [Complex.star_def, map_neg, Complex.conj_I] at h
  ring_nf at h
  simp only [Complex.I_sq] at h
  linear_combination -h


/-- Sign flip of a state does not change its diagonal value. -/
private lemma gmoQ_neg (Y B : M3) : gmoQ Φ Y (-B) (-B) = gmoQ Φ Y B B := by
  simp [gmoQ, star_neg, map_neg, Matrix.neg_mul, Matrix.mul_neg]

/-- Parallelogram identity: `q(Λ) = 2 q(D₁₃) + 2 q(D₂₃) − q(D₁₂)`. -/
private lemma gmoQ_lambda (Y : M3) :
    gmoQ Φ Y !![1, 0, 0; 0, 1, 0; 0, 0, -2] !![1, 0, 0; 0, 1, 0; 0, 0, -2] =
      2 * gmoQ Φ Y D₁₃ D₁₃ + 2 * gmoQ Φ Y D₂₃ D₂₃ - gmoQ Φ Y D₁₂ D₁₂ := by
  have hΛ : (!![1, 0, 0; 0, 1, 0; 0, 0, -2] : M3) = (1 : ℂ) • D₁₃ + (1 : ℂ) • D₂₃ := by mat3
  have hD : D₁₂ = (1 : ℂ) • D₁₃ + (-1 : ℂ) • D₂₃ := by mat3
  rw [hΛ, hD, gmoQ_expand, gmoQ_expand]
  simp only [star_one, star_neg]
  ring

set_option maxHeartbeats 1000000 in
include hEquiv in
/-- The linear octet relation for the symmetric operator `Φ 1`. -/
private lemma gmo_identity_part :
    2 * (gmoQ Φ 1 E₁₃ E₁₃ + gmoQ Φ 1 E₃₂ E₃₂) =
      gmoQ Φ 1 !![1, 0, 0; 0, 1, 0; 0, 0, -2] !![1, 0, 0; 0, 1, 0; 0, 0, -2] / 2 +
        gmoQ Φ 1 E₁₂ E₁₂ := by
  have h1 : ∀ U : M3, U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ → U * 1 * star U = 1 :=
    fun U hU => by
      rw [Matrix.mul_one]; exact mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hU).1
  have h21 : gmoQ Φ 1 E₂₁ E₂₁ = gmoQ Φ 1 E₁₂ E₁₂ :=
    gmoQ_conj Φ hEquiv su3_S₁₂ (h1 _ su3_S₁₂) (by mat3) (by mat3)
  have h13 : gmoQ Φ 1 E₁₃ E₁₃ = gmoQ Φ 1 E₁₂ E₁₂ :=
    gmoQ_conj Φ hEquiv su3_S₂₃ (h1 _ su3_S₂₃) (by mat3) (by mat3)
  have h31 : gmoQ Φ 1 E₃₁ E₃₁ = gmoQ Φ 1 E₂₁ E₂₁ :=
    gmoQ_conj Φ hEquiv su3_S₂₃ (h1 _ su3_S₂₃) (by mat3) (by mat3)
  have h23 : gmoQ Φ 1 E₂₃ E₂₃ = gmoQ Φ 1 E₁₃ E₁₃ :=
    gmoQ_conj Φ hEquiv su3_S₁₂ (h1 _ su3_S₁₂) (by mat3) (by mat3)
  have h32 : gmoQ Φ 1 E₃₂ E₃₂ = gmoQ Φ 1 E₃₁ E₃₁ :=
    gmoQ_conj Φ hEquiv su3_S₁₂ (h1 _ su3_S₁₂) (by mat3) (by mat3)
  have r12 : gmoQ Φ 1 D₁₂ D₁₂ = gmoQ Φ 1 E₁₂ E₁₂ + gmoQ Φ 1 E₂₁ E₂₁ :=
    gmoQ_rotate Φ hEquiv su3_W₁₂ su3_P₁₂ (h1 _ su3_W₁₂) (by mat3) (h1 _ su3_P₁₂) (by mat3)
      (by mat3)
  have r13 : gmoQ Φ 1 D₁₃ D₁₃ = gmoQ Φ 1 E₁₃ E₁₃ + gmoQ Φ 1 E₃₁ E₃₁ :=
    gmoQ_rotate Φ hEquiv su3_W₁₃ su3_P₁₃ (h1 _ su3_W₁₃) (by mat3) (h1 _ su3_P₁₃) (by mat3)
      (by mat3)
  have r23 : gmoQ Φ 1 D₂₃ D₂₃ = gmoQ Φ 1 E₂₃ E₂₃ + gmoQ Φ 1 E₃₂ E₃₂ :=
    gmoQ_rotate Φ hEquiv su3_W₂₃ su3_P₂₃ (h1 _ su3_W₂₃) (by mat3) (h1 _ su3_P₂₃) (by mat3)
      (by mat3)
  rw [gmoQ_lambda, r12, r13, r23, h32, h31, h23, h13, h21]
  ring

set_option maxHeartbeats 1000000 in
include hEquiv in
/-- The linear octet relation for the strange-spurion operator `Φ E₃₃`. -/
private lemma gmo_spurion_part :
    2 * (gmoQ Φ E₃₃ E₁₃ E₁₃ + gmoQ Φ E₃₃ E₃₂ E₃₂) =
      gmoQ Φ E₃₃ !![1, 0, 0; 0, 1, 0; 0, 0, -2] !![1, 0, 0; 0, 1, 0; 0, 0, -2] / 2 +
        gmoQ Φ E₃₃ E₁₂ E₁₂ := by
  -- the `1–2` plane fixes `E₃₃`
  have r12 : gmoQ Φ E₃₃ D₁₂ D₁₂ = gmoQ Φ E₃₃ E₁₂ E₁₂ + gmoQ Φ E₃₃ E₂₁ E₂₁ :=
    gmoQ_rotate Φ hEquiv su3_W₁₂ su3_P₁₂ (by mat3) (by mat3) (by mat3) (by mat3) (by mat3)
  have s21 : gmoQ Φ E₃₃ E₂₁ E₂₁ = gmoQ Φ E₃₃ E₁₂ E₁₂ :=
    gmoQ_conj Φ hEquiv su3_S₁₂ (by mat3) (by mat3) (by mat3)
  have s32 : gmoQ Φ E₃₃ E₃₂ E₃₂ = gmoQ Φ E₃₃ E₃₁ E₃₁ :=
    gmoQ_conj Φ hEquiv su3_S₁₂ (by mat3) (by mat3) (by mat3)
  have s23 : gmoQ Φ E₃₃ E₂₃ E₂₃ = gmoQ Φ E₃₃ E₁₃ E₁₃ :=
    gmoQ_conj Φ hEquiv su3_S₁₂ (by mat3) (by mat3) (by mat3)
  -- the `1–3` plane fixes `E₁₁ + E₃₃`
  have hY13 : (!![1, 0, 0; 0, 0, 0; 0, 0, 1] : M3) = E₁₁ + E₃₃ := by mat3
  have r13 := gmoQ_rotate Φ hEquiv (Y := !![1, 0, 0; 0, 0, 0; 0, 0, 1]) (D := D₁₃) (A := E₁₃)
    (B := E₃₁) su3_W₁₃ su3_P₁₃ (by mat3) (by mat3) (by mat3) (by mat3) (by mat3)
  rw [hY13, gmoQ_add_left, gmoQ_add_left, gmoQ_add_left] at r13
  have t13 : gmoQ Φ E₁₁ !![-1, 0, 0; 0, 0, 0; 0, 0, 1] !![-1, 0, 0; 0, 0, 0; 0, 0, 1] =
      gmoQ Φ E₃₃ D₁₃ D₁₃ :=
    gmoQ_conj Φ hEquiv su3_S₁₃ (by mat3) (by mat3) (by mat3)
  have n13 : (!![-1, 0, 0; 0, 0, 0; 0, 0, 1] : M3) = -D₁₃ := by mat3
  rw [n13, gmoQ_neg Φ] at t13
  have u13 : gmoQ Φ E₁₁ E₁₃ E₁₃ = gmoQ Φ E₃₃ E₃₁ E₃₁ :=
    gmoQ_conj Φ hEquiv su3_S₁₃ (by mat3) (by mat3) (by mat3)
  have u31 : gmoQ Φ E₁₁ E₃₁ E₃₁ = gmoQ Φ E₃₃ E₁₃ E₁₃ :=
    gmoQ_conj Φ hEquiv su3_S₁₃ (by mat3) (by mat3) (by mat3)
  -- the `2–3` plane fixes `E₂₂ + E₃₃`
  have hY23 : (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : M3) = E₂₂ + E₃₃ := by mat3
  have r23 := gmoQ_rotate Φ hEquiv (Y := !![0, 0, 0; 0, 1, 0; 0, 0, 1]) (D := D₂₃) (A := E₂₃)
    (B := E₃₂) su3_W₂₃ su3_P₂₃ (by mat3) (by mat3) (by mat3) (by mat3) (by mat3)
  rw [hY23, gmoQ_add_left, gmoQ_add_left, gmoQ_add_left] at r23
  have t23 : gmoQ Φ E₂₂ !![0, 0, 0; 0, -1, 0; 0, 0, 1] !![0, 0, 0; 0, -1, 0; 0, 0, 1] =
      gmoQ Φ E₃₃ D₂₃ D₂₃ :=
    gmoQ_conj Φ hEquiv su3_S₂₃ (by mat3) (by mat3) (by mat3)
  have n23 : (!![0, 0, 0; 0, -1, 0; 0, 0, 1] : M3) = -D₂₃ := by mat3
  rw [n23, gmoQ_neg Φ] at t23
  have u23 : gmoQ Φ E₂₂ E₂₃ E₂₃ = gmoQ Φ E₃₃ E₃₂ E₃₂ :=
    gmoQ_conj Φ hEquiv su3_S₂₃ (by mat3) (by mat3) (by mat3)
  have u32 : gmoQ Φ E₂₂ E₃₂ E₃₂ = gmoQ Φ E₃₃ E₂₃ E₂₃ :=
    gmoQ_conj Φ hEquiv su3_S₂₃ (by mat3) (by mat3) (by mat3)
  rw [t13, u13, u31] at r13
  rw [t23, u23, u32] at r23
  rw [gmoQ_lambda, r12, s21]
  linear_combination (-1 / 2 : ℂ) * r13 - (1 / 2 : ℂ) * r23 + s32 - s23

include hEquiv in
/-- The octet relation for `X = diag(x, x, z) = x 1 + (z − x) E₃₃`, before dividing by norms. -/
private lemma gmo_octet_core (x z : ℂ) :
    2 * (gmoQ Φ !![x, 0, 0; 0, x, 0; 0, 0, z] E₁₃ E₁₃ +
        gmoQ Φ !![x, 0, 0; 0, x, 0; 0, 0, z] E₃₂ E₃₂) =
      gmoQ Φ !![x, 0, 0; 0, x, 0; 0, 0, z] !![1, 0, 0; 0, 1, 0; 0, 0, -2]
          !![1, 0, 0; 0, 1, 0; 0, 0, -2] / 2 +
        gmoQ Φ !![x, 0, 0; 0, x, 0; 0, 0, z] E₁₂ E₁₂ := by
  have hX : (!![x, 0, 0; 0, x, 0; 0, 0, z] : M3) = x • (1 : M3) + (z - x) • E₃₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
  have h1 := gmo_identity_part Φ hEquiv
  have h2 := gmo_spurion_part Φ hEquiv
  rw [hX]
  simp only [gmoQ_add_left, gmoQ_smul_left]
  linear_combination x * h1 + (z - x) * h2

end GMOProof2

/-- **Gell-Mann–Okubo octet relation from SU(3) equivariance.** Let the mass operator be a
complex bilinear map `Φ` (spurion `X`, state `B`) on `3 × 3` flavour matrices that is equivariant
under `SU(3)` acting by conjugation on both arguments. Take the isospin-symmetric spurion
`X = diag(x, x, z)` (singlet plus the eighth octet component, so first-order breaking), and let the
mass of a state be `tr(B† Φ_X B) / tr(B† B)`. Then the octet states `p` (at `(1,3)`), `Ξ⁰` (at
`(3,2)`), `Λ ∝ diag(1,1,-2)` and `Σ⁺` (at `(1,2)`) obey `2(m_N + m_Ξ) = 3 m_Λ + m_Σ`.
No list of invariants is assumed: only equivariance and linearity. -/
theorem gellMannOkubo_octet_of_equivariant
    (Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hEquiv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ X B : Matrix (Fin 3) (Fin 3) ℂ,
      Φ (U * X * star U) (U * B * star U) = U * Φ X B * star U)
    (x z : ℂ) :
    let X : Matrix (Fin 3) (Fin 3) ℂ := !![x, 0, 0; 0, x, 0; 0, 0, z]
    let mass : Matrix (Fin 3) (Fin 3) ℂ → ℂ := fun B =>
      Matrix.trace (star B * Φ X B) / Matrix.trace (star B * B)
    2 * (mass !![0, 0, 1; 0, 0, 0; 0, 0, 0] + mass !![0, 0, 0; 0, 0, 0; 0, 1, 0]) =
      3 * mass !![1, 0, 0; 0, 1, 0; 0, 0, -2] + mass !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
  intro X mass
  have hn₁ : Matrix.trace (star E₁₃ * E₁₃) = 1 := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  have hn₂ : Matrix.trace (star E₃₂ * E₃₂) = 1 := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  have hn₃ : Matrix.trace (star E₁₂ * E₁₂) = 1 := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  have hn₄ : Matrix.trace (star (!![1, 0, 0; 0, 1, 0; 0, 0, -2] : M3) *
      !![1, 0, 0; 0, 1, 0; 0, 0, -2]) = 6 := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, map_ofNat]
    norm_num
  have core := gmo_octet_core Φ hEquiv x z
  change 2 * (gmoQ Φ X E₁₃ E₁₃ / Matrix.trace (star E₁₃ * E₁₃) +
      gmoQ Φ X E₃₂ E₃₂ / Matrix.trace (star E₃₂ * E₃₂)) =
    3 * (gmoQ Φ X !![1, 0, 0; 0, 1, 0; 0, 0, -2] !![1, 0, 0; 0, 1, 0; 0, 0, -2] /
      Matrix.trace (star (!![1, 0, 0; 0, 1, 0; 0, 0, -2] : M3) * !![1, 0, 0; 0, 1, 0; 0, 0, -2])) +
      gmoQ Φ X E₁₂ E₁₂ / Matrix.trace (star E₁₂ * E₁₂)
  rw [hn₁, hn₂, hn₃, hn₄]
  linear_combination core



end GMOEquivariant

end Coelestis.ParticlePhysics
