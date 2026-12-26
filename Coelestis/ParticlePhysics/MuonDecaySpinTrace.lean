import Mathlib
import Coelestis.ParticlePhysics.MuonDecay

/-!
# PP-17 · Spin trace of the V−A muon-decay amplitude

PP-17 (`ParticlePhysics.MuonDecay`) takes the spin-averaged squared amplitude
`16 G² m⁴ y(1 − y)` as a physical input (`hDalitz`). This module derives it from the Fermi
V−A contact interaction.

Setting. `μ⁻(p_μ) → ν_μ(p_ν) e⁻(p_e) ν̄_e(p_ν̄)` with amplitude
`M = (G/√2) [ū(ν_μ) γ^α(1−γ⁵) u(μ)] [ū(e) γ_α(1−γ⁵) v(ν̄_e)]`. Dirac matrices are the explicit
chiral-representation 4×4 matrices (`chiralGamma`, the convention of Physlib's QED gamma
matrices), metric `(+, −, −, −)`. Summing `|M|²` over spins with the completeness relations
`Σ u ū = p̸ + m`, `Σ v v̄ = p̸ − m` turns it into the product of two traces
(`muonSpinSummedSquare`); the electron and both neutrinos are massless.

Results.
* `muon_spin_sum_trace`: `Σ|M|² = 128 G² (p_μ·p_ν̄)(p_e·p_ν)` for all four-momenta and every muon
  mass (computed entry by entry; the mass term cancels).
* `muon_rest_frame_spin_average`: for a muon at rest, four-momentum conservation and massless
  final leptons with `E_ν̄ = m y/2`, the spin average `½ Σ|M|²` is `16 G² m⁴ y(1 − y)`.
* `muon_dalitz_density_from_trace`: with the reduced measure `m²/(128π³)` and the factor
  `1/(2m)`, this is `muonDalitzDensity G m y`, the density PP-17.1/PP-17.2 integrate.

Not covered: the spin-sum completeness relations themselves (the trace form is the definition of
the spin sum here), the reduction of the Lorentz-invariant three-body phase space to the flat
Dalitz measure (still assumed in PP-17), lepton masses, the W propagator and radiative
corrections.

Catalogue: PP-17 (spin trace). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix Complex

/-- Dirac matrices `γ^μ` in the chiral (Weyl) representation, `μ = 0, 1, 2, 3`:
`γ⁰ = [[0, 1], [1, 0]]`, `γⁱ = [[0, σⁱ], [−σⁱ, 0]]` in 2×2 blocks. -/
noncomputable def chiralGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- `γ⁵ = i γ⁰γ¹γ²γ³`. -/
noncomputable def chiralGamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  I • (chiralGamma 0 * chiralGamma 1 * chiralGamma 2 * chiralGamma 3)

/-- Diagonal of the Minkowski metric, signature `(+, −, −, −)`. -/
noncomputable def lorentzSign4 (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

/-- Minkowski product `p·q = p⁰q⁰ − p¹q¹ − p²q² − p³q³`. -/
noncomputable def lorentzDot4 (p q : Fin 4 → ℝ) : ℝ := p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3

/-- Feynman slash `p̸ = γ^μ p_μ = γ⁰p⁰ − γⁱpⁱ` of a contravariant four-vector. -/
noncomputable def feynmanSlash4 (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, ((lorentzSign4 μ * p μ : ℝ) : ℂ) • chiralGamma μ

/-- Dirac conjugate of a vertex matrix, `Γ̄ = γ⁰ Γ† γ⁰`. -/
noncomputable def diracBar4 (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  chiralGamma 0 * Aᴴ * chiralGamma 0

/-- The V−A vertex `γ^α (1 − γ⁵)`. -/
noncomputable def vMinusAVertex (α : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := chiralGamma α * (1 - chiralGamma5)

/-- Spin-summed muon current tensor `Tr[p̸_ν γ^α(1−γ⁵) (p̸_μ + m) \overline{γ^β(1−γ⁵)}]`,
from `Σ u ū = p̸ + m` for the muon and `Σ u ū = p̸` for the massless muon neutrino. -/
noncomputable def muonCurrentTrace (pnu pmu : Fin 4 → ℝ) (m : ℝ) (α β : Fin 4) : ℂ :=
  trace (feynmanSlash4 pnu * vMinusAVertex α * (feynmanSlash4 pmu + (m : ℂ) • 1) *
    diracBar4 (vMinusAVertex β))

/-- Spin-summed electron current tensor `Tr[p̸_e γ^α(1−γ⁵) p̸_ν̄ \overline{γ^β(1−γ⁵)}]` for massless
electron and electron antineutrino (`Σ v v̄ = p̸` at zero mass). -/
noncomputable def electronCurrentTrace (pe pnubar : Fin 4 → ℝ) (α β : Fin 4) : ℂ :=
  trace (feynmanSlash4 pe * vMinusAVertex α * feynmanSlash4 pnubar * diracBar4 (vMinusAVertex β))

/-- Sum over all spins of `|M|²` for `μ⁻ → ν_μ e⁻ ν̄_e` with the Fermi V−A amplitude
`M = (G/√2) [ū(ν_μ) γ^α(1−γ⁵) u(μ)] [ū(e) γ_α(1−γ⁵) v(ν̄_e)]`: `(G²/2) T_μ^{αβ} T^e_{αβ}`, the
indices lowered with the metric. -/
noncomputable def muonSpinSummedSquare (G m : ℝ) (pmu pnumu pe pnubar : Fin 4 → ℝ) : ℂ :=
  ((G ^ 2 / 2 : ℝ) : ℂ) * ∑ α, ∑ β, ((lorentzSign4 α * lorentzSign4 β : ℝ) : ℂ) *
    muonCurrentTrace pnumu pmu m α β * electronCurrentTrace pe pnubar α β

/-! Proof-only lemmas: explicit matrices. -/

private theorem gamma5_eq : chiralGamma5 = !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiralGamma5, chiralGamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq]

private theorem slash_eq (p : Fin 4 → ℝ) : feynmanSlash4 p =
    !![0, 0, (p 0 - p 3 : ℂ), (-p 1 + I * p 2 : ℂ);
       0, 0, (-p 1 - I * p 2 : ℂ), (p 0 + p 3 : ℂ);
       (p 0 + p 3 : ℂ), (p 1 - I * p 2 : ℂ), 0, 0;
       (p 1 + I * p 2 : ℂ), (p 0 - p 3 : ℂ), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [feynmanSlash4, chiralGamma, lorentzSign4, Fin.sum_univ_four] <;> ring

private theorem vaVertex_eq (α : Fin 4) : vMinusAVertex α = chiralGamma α * !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [vMinusAVertex, gamma5_eq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> norm_num

private theorem vaVertex_zero : vMinusAVertex 0 = !![0, 0, 0, 0; 0, 0, 0, 0; 2, 0, 0, 0; 0, 2, 0, 0] := by
  rw [vaVertex_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem vaVertex_one : vMinusAVertex 1 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, -2, 0, 0; -2, 0, 0, 0] := by
  rw [vaVertex_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem vaVertex_two : vMinusAVertex 2 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 2 * I, 0, 0; -2 * I, 0, 0, 0] := by
  rw [vaVertex_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem vaVertex_three : vMinusAVertex 3 = !![0, 0, 0, 0; 0, 0, 0, 0; -2, 0, 0, 0; 0, 2, 0, 0] := by
  rw [vaVertex_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem adjoint_vaVertex (β : Fin 4) : diracBar4 (vMinusAVertex β) = vMinusAVertex β := by
  fin_cases β
  · simp only [Fin.zero_eta, Fin.isValue]; rw [diracBar4, vaVertex_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_ofNat]
  · simp only [Fin.mk_one, Fin.isValue]; rw [diracBar4, vaVertex_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_ofNat]
  · show diracBar4 (vMinusAVertex 2) = vMinusAVertex 2
    rw [diracBar4, vaVertex_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_ofNat]
  · show diracBar4 (vMinusAVertex 3) = vMinusAVertex 3
    rw [diracBar4, vaVertex_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_ofNat]

set_option maxHeartbeats 2000000 in
/-- **PP-17 spin trace.** The spin-summed squared V−A amplitude of muon decay is
`Σ|M|² = 128 G² (p_μ·p_ν̄)(p_e·p_ν)` for every muon mass and all four-momenta (massless
neutrinos and electron in the spin sums). The muon-mass term drops out. -/
theorem muon_spin_sum_trace (G m : ℝ) (pmu pnumu pe pnubar : Fin 4 → ℝ) :
    muonSpinSummedSquare G m pmu pnumu pe pnubar =
      ((128 * G ^ 2 * lorentzDot4 pmu pnubar * lorentzDot4 pe pnumu : ℝ) : ℂ) := by
  simp only [muonSpinSummedSquare, muonCurrentTrace, electronCurrentTrace, adjoint_vaVertex, Fin.sum_univ_four,
    vaVertex_zero, vaVertex_one, vaVertex_two, vaVertex_three, slash_eq]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, lorentzSign4, lorentzDot4,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]
  have hI6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hI8 : I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Complex.I_sq]; norm_num
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, hI6, hI8]
  ring

/-- **Muon rest frame.** For a muon at rest (`p_μ = (m, 0, 0, 0)`), four-momentum conservation
`p_μ = p_e + p_ν + p_ν̄`, massless final leptons and antineutrino energy `E_ν̄ = m y/2`, the
spin-averaged squared amplitude `½ Σ|M|²` equals `16 G² m⁴ y(1 − y)`. -/
theorem muon_rest_frame_spin_average (G m y : ℝ) (pmu pnumu pe pnubar : Fin 4 → ℝ)
    (hRest : pmu = ![m, 0, 0, 0])
    (hConservation : ∀ μ, pmu μ = pe μ + pnumu μ + pnubar μ)
    (hMasslessE : lorentzDot4 pe pe = 0) (hMasslessNu : lorentzDot4 pnumu pnumu = 0)
    (hMasslessNuBar : lorentzDot4 pnubar pnubar = 0)
    (hEnergy : pnubar 0 = m * y / 2) :
    (1 / 2 : ℂ) * muonSpinSummedSquare G m pmu pnumu pe pnubar =
      ((16 * G ^ 2 * m ^ 4 * (y * (1 - y)) : ℝ) : ℂ) := by
  rw [muon_spin_sum_trace]
  have hpe : ∀ μ, pe μ = pmu μ - pnumu μ - pnubar μ := fun μ => by linarith [hConservation μ]
  have h0 : pmu 0 = m := by rw [hRest]; rfl
  have h1 : pmu 1 = 0 := by rw [hRest]; rfl
  have h2 : pmu 2 = 0 := by rw [hRest]; rfl
  have h3 : pmu 3 = 0 := by rw [hRest]; rfl
  have hdot1 : lorentzDot4 pmu pnubar = m * pnubar 0 := by
    simp only [lorentzDot4, h0, h1, h2, h3]; ring
  have hdot2 : 2 * lorentzDot4 pe pnumu = m ^ 2 - 2 * m * pnubar 0 := by
    simp only [lorentzDot4, hpe, h0, h1, h2, h3] at hMasslessE ⊢
    simp only [lorentzDot4] at hMasslessNu hMasslessNuBar
    linear_combination (-1 : ℝ) * hMasslessE - hMasslessNu + hMasslessNuBar
  have hval : 128 * G ^ 2 * lorentzDot4 pmu pnubar * lorentzDot4 pe pnumu =
      2 * (16 * G ^ 2 * m ^ 4 * (y * (1 - y))) := by
    rw [hdot1]
    have : lorentzDot4 pe pnumu = (m ^ 2 - 2 * m * pnubar 0) / 2 := by linarith
    rw [this, hEnergy]
    ring
  rw [hval]
  push_cast
  ring

/-- **The PP-17 Dalitz density from the spin trace.** With the rest-frame factor `1/(2m)` and the
reduced massless three-body measure `m²/(128π³)`, the spin average of the V−A amplitude is the
density `muonDalitzDensity G m y` that PP-17.1 and PP-17.2 integrate. -/
theorem muon_dalitz_density_from_trace (G m y : ℝ) (pmu pnumu pe pnubar : Fin 4 → ℝ)
    (hRest : pmu = ![m, 0, 0, 0])
    (hConservation : ∀ μ, pmu μ = pe μ + pnumu μ + pnubar μ)
    (hMasslessE : lorentzDot4 pe pe = 0) (hMasslessNu : lorentzDot4 pnumu pnumu = 0)
    (hMasslessNuBar : lorentzDot4 pnubar pnubar = 0)
    (hEnergy : pnubar 0 = m * y / 2) :
    1 / (2 * m) * ((1 / 2 : ℂ) * muonSpinSummedSquare G m pmu pnumu pe pnubar).re *
        (m ^ 2 / (128 * Real.pi ^ 3)) = muonDalitzDensity G m y := by
  rw [muon_rest_frame_spin_average G m y pmu pnumu pe pnubar hRest hConservation hMasslessE
    hMasslessNu hMasslessNuBar hEnergy, Complex.ofReal_re, muonDalitzDensity]

end Coelestis.ParticlePhysics
