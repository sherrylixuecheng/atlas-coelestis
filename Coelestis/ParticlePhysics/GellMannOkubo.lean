import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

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

end Coelestis.ParticlePhysics
