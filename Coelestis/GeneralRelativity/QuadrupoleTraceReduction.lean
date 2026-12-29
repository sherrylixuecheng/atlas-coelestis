import Coelestis.GeneralRelativity.QuadrupoleRadiation

/-!
# GR-09 · Trace reduction of the quadrupole formula

The linearized retarded solution in the slow-motion wave zone gives the spatial strain from the
second time derivative of the full mass second moment `Iᵢⱼ = ∫ ρ xᵢ xⱼ d³x`, whose trace is not
zero. The transverse-traceless projection removes any multiple of `δᵢⱼ`, because `P δ P = P` and
`tr P = 2` for the transverse projector `P = 1 − n nᵀ`. Hence the TT strain, the radial flux and the
luminosity depend only on the trace-free moment `Qᵢⱼ = Iᵢⱼ − δᵢⱼ tr I / 3` (Blanchet, Living Rev.
Relativ., gr-qc/0202016v4, §1.1 eqs. (2)–(4)).

This removes the hypothesis `trace A = 0` of GR-09.6 (`einsteinQuadrupolePower_isotropic`): for
any symmetric third derivative `I` of the full second moment, the luminosity is
`G/(5c⁵) tr(Q²) = G/(5c⁵) (tr(I²) − (tr I)²/3)`. The strain and flux law remain inputs (through
`quadrupoleFlux`); the waveform derivation from the field equations is not covered.
-/

namespace Coelestis.GeneralRelativity

open Matrix MeasureTheory

/-- The TT projection annihilates pure-trace tensors: adding `t δᵢⱼ` does not change `Aᵀᵀ`. -/
theorem quadrupoleTT_add_smul_one (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) : quadrupoleTT n (A + t • 1) = quadrupoleTT n A := by
  let N := vecMulVec n.1 n.1
  let P := quadrupoleTransverse n
  have hn : n.1 ⬝ᵥ n.1 = 1 := by simpa only [dotProduct, pow_two] using n.2
  have hN : N * N = N := by
    simp [N, vecMulVec_mul_vecMulVec, hn]
  have hP : P * P = P := by
    change (1 - N) * (1 - N) = 1 - N
    simp only [sub_mul, mul_sub, one_mul, mul_one, hN, sub_self, sub_zero]
  have hPT : trace P = 2 := by
    change trace (1 - N) = 2
    norm_num [N, trace_vecMulVec, hn]
  change P * (A + t • 1) * P - (trace (P * (A + t • 1)) / 2) • P =
    P * A * P - (trace (P * A) / 2) • P
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hP, trace_add, trace_smul,
    hPT, smul_eq_mul]
  rw [show (trace (P * A) + t * 2) / 2 = trace (P * A) / 2 + t by ring, add_smul]
  abel

/-- The TT part of a tensor equals the TT part of its trace-free part. -/
theorem quadrupoleTT_traceFree (n : QuadrupoleDirection) (I : Matrix (Fin 3) (Fin 3) ℝ) :
    quadrupoleTT n (I - (trace I / 3) • 1) = quadrupoleTT n I := by
  rw [sub_eq_add_neg, ← neg_smul, quadrupoleTT_add_smul_one]

/-- `tr(Q²) = tr(I²) − (tr I)²/3` for the trace-free part `Q = I − (tr I/3) δ`. -/
theorem quadrupoleTraceFree_sq_trace (I : Matrix (Fin 3) (Fin 3) ℝ) :
    trace ((I - (trace I / 3) • 1) * (I - (trace I / 3) • 1)) =
      trace (I * I) - trace I ^ 2 / 3 := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, smul_smul,
    trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- **GR-09.7.** Einstein's quadrupole luminosity for the full second moment: for any symmetric
`I` (the third retarded-time derivative of `∫ ρ xᵢ xⱼ`, trace included), the wave-zone flux
averaged over a rotation-invariant law of directions gives
`4πr² ∫ F dΩ/(4π) = G/(5c⁵) tr(Q²)` with `Q = I − (tr I/3) δ`, and
`tr(Q²) = tr(I²) − (tr I)²/3`. The trace-free hypothesis of GR-09.6 is derived. -/
theorem einsteinQuadrupolePower_isotropic_moment (G c r : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hr : 0 < r) (μ : Measure QuadrupoleDirection) [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (I : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : Iᵀ = I) :
    4 * Real.pi * r ^ 2 * ∫ n, quadrupoleFlux G c r I n ∂μ =
        G / (5 * c ^ 5) * trace ((I - (trace I / 3) • 1) * (I - (trace I / 3) • 1)) ∧
      G / (5 * c ^ 5) * trace ((I - (trace I / 3) • 1) * (I - (trace I / 3) • 1)) =
        G / (5 * c ^ 5) * (trace (I * I) - trace I ^ 2 / 3) := by
  refine ⟨?_, by rw [quadrupoleTraceFree_sq_trace]⟩
  have hFlux : quadrupoleFlux G c r I = quadrupoleFlux G c r (I - (trace I / 3) • 1) := by
    funext n
    simp only [quadrupoleFlux, quadrupoleTT_traceFree]
  have hQSymm : (I - (trace I / 3) • 1)ᵀ = I - (trace I / 3) • 1 := by
    rw [transpose_sub, transpose_smul, transpose_one, hSymm]
  have hQTrace : trace (I - (trace I / 3) • 1) = 0 := by
    simp only [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  rw [hFlux]
  exact einsteinQuadrupolePower_isotropic G c r hG hc hr μ hIso _ hQSymm hQTrace

end Coelestis.GeneralRelativity
