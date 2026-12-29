import Coelestis.Plasma.WoltjerTorusMinimum

/-!
# Woltjer's energy bound under strong L² convergence on the unit three-torus (PL-12)

For each truncation, the real magnetic Fourier polynomial has distinct
nonzero integer frequencies, uses at most one representative of each
opposite pair and has transverse coefficients. Its vector potential is
the corresponding modal Coulomb inverse. If both fields converge strongly
on the unit cell, the limit of the integrated potential–field pairing is
bounded in absolute value by the limit magnetic squared norm divided by
(2π). The proof transfers the finite fixed-helicity estimate via the
continuous real L² inner product. Magnetic permeability is normalized
to one, so the squared norm is twice the magnetic energy.

The result takes the approximating sequence as input. It leaves the
construction of approximations for arbitrary solenoidal fields, the
identification of the limiting potential with an independently defined
weak curl inverse, and other boundary conditions open.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))

private theorem woltjer_l2_inner_eq_cell_pairing
    (F G : Point → Point)
    (hF : MemLp (fun x => asVector (F x)) 2 cellMeasure)
    (hG : MemLp (fun x => asVector (G x)) 2 cellMeasure) :
    inner ℝ (hF.toLp _) (hG.toLp _) = torusIntegral (fun x => F x ⬝ᵥ G x) := by
  rw [MeasureTheory.L2.inner_def, torusIntegral]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

/-- On the strong L² closure of the periodic Fourier potential–field pairs,
twice the magnetic energy bounds (2π) times the absolute helicity. -/
theorem woltjer_torus_l2_limit_helicity_bound {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    (m : ∀ n, ι n → Fin 3 → ℤ)
    (hInj : ∀ n, Function.Injective (m n))
    (hOpp : ∀ n j l, m n j ≠ -m n l)
    (coeff : ∀ n, ι n → Point × Point)
    (hCos : ∀ n j, woltjerWaveVector (m n j) ⬝ᵥ (coeff n j).1 = 0)
    (hSin : ∀ n j, woltjerWaveVector (m n j) ⬝ᵥ (coeff n j).2 = 0)
    (A B : Point → Point)
    (Aₙ Bₙ : ℕ → Point → Point)
    (hExpansionA : ∀ n, Aₙ n =
      woltjerSynthesis (fun j => woltjerWaveVector (m n j))
        (fun j => woltjerModePotential (woltjerWaveVector (m n j)) (coeff n j)))
    (hExpansionB : ∀ n, Bₙ n = woltjerSynthesis (fun j => woltjerWaveVector (m n j)) (coeff n))
    (hA : MemLp (fun x => asVector (A x)) 2 cellMeasure)
    (hB : MemLp (fun x => asVector (B x)) 2 cellMeasure)
    (hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure)
    (hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure)
    (hLimitA : Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)))
    (hLimitB : Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _))) :
    (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
      torusIntegral (fun x => B x ⬝ᵥ B x) := by
  have hHelicity : Tendsto (fun n => torusIntegral (fun x => Aₙ n x ⬝ᵥ Bₙ n x))
      atTop (𝓝 (torusIntegral (fun x => A x ⬝ᵥ B x))) := by
    simpa only [woltjer_l2_inner_eq_cell_pairing] using
      (hLimitA.inner (𝕜 := ℝ) hLimitB)
  have hEnergy : Tendsto (fun n => torusIntegral (fun x => Bₙ n x ⬝ᵥ Bₙ n x))
      atTop (𝓝 (torusIntegral (fun x => B x ⬝ᵥ B x))) := by
    simpa only [woltjer_l2_inner_eq_cell_pairing] using
      (hLimitB.inner (𝕜 := ℝ) hLimitB)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hHelicity.abs) hEnergy
  filter_upwards [] with n
  rw [hExpansionA n, hExpansionB n]
  exact woltjer_torus_polynomial_fixed_helicity_minimum (m n) (hInj n) (hOpp n)
    (coeff n) (hCos n) (hSin n) _ rfl

end Coelestis.Plasma
