import CoelestisStatements.CriticalPhenomena.IsingKaufmanBlock

/-!
# CP-05 · Antiperiodic Fourier modes of the Kaufman vector rotation

For N = w + 1 cells, the link joining the last cell to the first has
the negative sign of the even spin-flip sector. A plane wave at
t = (k + 1/2)/N intertwines the spatial rotation with the two-component
Fourier block. Evaluation at the first cell recovers the amplitude.
Both block eigenvalues therefore occur in the spatial operator.

This is the vector rotation of Kastening, arXiv:cond-mat/0111380v2,
p. 3, equations (32)–(37), with the onsite half steps combined cyclically.
The passage to the spinor representation and parity multiplicities
in the physical transfer spectrum remain separate.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

/-- The signed forward shift, evaluated at cell j. -/
def isingKaufmanForward {w : ℕ} (j : Fin (w + 1)) :
    (Fin (w + 1) → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  if h : j.val + 1 < w + 1 then LinearMap.proj ⟨j.val + 1, h⟩ else -LinearMap.proj 0

/-- The signed backward shift, evaluated at cell j. -/
def isingKaufmanBackward {w : ℕ} (j : Fin (w + 1)) :
    (Fin (w + 1) → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  if j.val = 0 then -LinearMap.proj (Fin.last w)
  else LinearMap.proj ⟨j.val - 1, by omega⟩

/-- The bond rotation mixes the first component with the preceding second
component and the second component with the following first component. -/
noncomputable def isingKaufmanSpatial (w : ℕ) (K : ℝ) :
    Module.End ℂ (Fin (w + 1) → Fin 2 → ℂ) :=
  let component (a : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj a
  LinearMap.pi fun j => (isingKaufmanOnsite K).mulVecLin.comp
    (LinearMap.pi fun a =>
      (Real.cosh (2 * K) : ℂ) • (component a).comp (LinearMap.proj j) +
      if a = 0 then
        (-Complex.I * (Real.sinh (2 * K) : ℂ)) • (component 1).comp (isingKaufmanBackward j)
      else
        (Complex.I * (Real.sinh (2 * K) : ℂ)) • (component 0).comp (isingKaufmanForward j))

noncomputable def isingKaufmanMomentum {w : ℕ} (k : Fin (w + 1)) : ℝ :=
  ((k.val : ℝ) + 1 / 2) / ((w : ℝ) + 1)

noncomputable def isingKaufmanWave {w : ℕ} (t : ℝ) (v : Fin 2 → ℂ) :
    Fin (w + 1) → Fin 2 → ℂ :=
  fun j => Complex.exp (↑(2 * Real.pi * t) * Complex.I * j.val) • v

theorem ising_kaufman_mode_intertwines (w : ℕ) (K : ℝ) (k : Fin (w + 1)) (v : Fin 2 → ℂ) :
    isingKaufmanSpatial w K (isingKaufmanWave (isingKaufmanMomentum k) v) =
      isingKaufmanWave (isingKaufmanMomentum k)
        (isingKaufmanBlock K (isingKaufmanMomentum k) *ᵥ v) := by
  sorry

theorem ising_kaufman_spatial_eigenvalues (w : ℕ) (K : ℝ) (hK : 0 < K)
    (k : Fin (w + 1)) :
    (isingKaufmanSpatial w K).HasEigenvalue
      (Real.exp (onsagerDispersion K (isingKaufmanMomentum k)) : ℂ) ∧
    (isingKaufmanSpatial w K).HasEigenvalue
      (Real.exp (-onsagerDispersion K (isingKaufmanMomentum k)) : ℂ) := by
  sorry

end Coelestis.CriticalPhenomena
