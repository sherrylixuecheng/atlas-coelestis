import Coelestis.CriticalPhenomena.IsingKaufmanBlock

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
  let t := isingKaufmanMomentum k
  let q := (↑(2 * Real.pi * t) : ℂ) * Complex.I
  let p := fun j : ℕ => Complex.exp (q * j)
  have step (j : ℕ) : p (j + 1) = Complex.exp q * p j := by
    simp only [p, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Complex.exp_add]
    exact mul_comm _ _
  have wrap : p (w + 1) = -1 := by
    have hq : q * ↑(w + 1 : ℕ) = (k.val : ℂ) * (2 * Real.pi * Complex.I) +
        Real.pi * Complex.I := by
      unfold q t isingKaufmanMomentum
      push_cast
      field_simp
      <;> ring
    rw [show p (w + 1) = Complex.exp (q * ↑(w + 1 : ℕ)) from rfl, hq,
      Complex.exp_add_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]
  have prev (j : ℕ) : Complex.exp (-q) * p (j + 1) = p j := by
    rw [step, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  let wave : Fin (w + 1) → Fin 2 → ℂ := isingKaufmanWave t v
  have hforward (j : Fin (w + 1)) : isingKaufmanForward j wave = Complex.exp q • wave j := by
    unfold isingKaufmanForward
    split
    · change p (j.val + 1) • v = Complex.exp q • p j.val • v
      rw [step, mul_smul]
    · have hj : j.val = w := by omega
      change -(p 0 • v) = Complex.exp q • p j.val • v
      rw [hj, ← mul_smul, ← step, wrap]
      simp [p]
  have hbackward (j : Fin (w + 1)) : isingKaufmanBackward j wave = Complex.exp (-q) • wave j := by
    unfold isingKaufmanBackward
    split
    · have hj : j.val = 0 := by assumption
      change -(p w • v) = Complex.exp (-q) • p j.val • v
      rw [hj, ← mul_smul, show p 0 = 1 by simp [p]]
      have hw := prev w
      rw [wrap] at hw
      rw [← hw, mul_neg, neg_smul, neg_neg]
    · change p (j.val - 1) • v = Complex.exp (-q) • p j.val • v
      rw [← mul_smul, ← prev (j.val - 1), show j.val - 1 + 1 = j.val by omega]
  funext j
  simp only [isingKaufmanSpatial, LinearMap.pi_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    isingKaufmanWave, isingKaufmanBlock]
  rw [← mulVec_mulVec, ← mulVec_smul]
  congr 1
  change _ = p j.val • (isingKaufmanBond K t *ᵥ v)
  funext a
  dsimp only [wave, t] at hforward hbackward
  fin_cases a <;>
    simp [LinearMap.pi_apply, LinearMap.comp_apply, hforward, hbackward,
      isingKaufmanBond, dotProduct, Fin.sum_univ_two, isingKaufmanWave, p, q, t] <;> ring

theorem ising_kaufman_spatial_eigenvalues (w : ℕ) (K : ℝ) (hK : 0 < K)
    (k : Fin (w + 1)) :
    (isingKaufmanSpatial w K).HasEigenvalue
      (Real.exp (onsagerDispersion K (isingKaufmanMomentum k)) : ℂ) ∧
    (isingKaufmanSpatial w K).HasEigenvalue
      (Real.exp (-onsagerDispersion K (isingKaufmanMomentum k)) : ℂ) := by
  let t := isingKaufmanMomentum k
  have lift (z : ℂ) (hz : Module.End.HasEigenvalue (isingKaufmanBlock K t).mulVecLin z) :
      (isingKaufmanSpatial w K).HasEigenvalue z := by
    obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp hz)
    have he : isingKaufmanBlock K t *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := isingKaufmanWave t v)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · rw [ising_kaufman_mode_intertwines w K k v, he]
      funext j
      exact smul_comm _ _ _
    · intro h
      apply hvne
      simpa [isingKaufmanWave] using congrFun h 0
  exact ⟨lift _ ((ising_kaufman_block_eigenvalue_iff K t hK _).mpr (Or.inl rfl)),
    lift _ ((ising_kaufman_block_eigenvalue_iff K t hK _).mpr (Or.inr rfl))⟩

end Coelestis.CriticalPhenomena
