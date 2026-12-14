import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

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
