import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# GR-08 · Linearized gravity: two transverse-traceless polarizations (proof)

Proofs of the statements in
`CoelestisStatements/GeneralRelativity/GravitationalWavePolarizations.lean`, under the same names. Catalogue id GR-08.

**Proof sketch.** Expanding `k^μ h̄_μν = 0` for `k^μ = (ω, 0, 0, ω)` and dividing by `ω ≠ 0`, a
symmetric `h` is in harmonic gauge exactly when `h_xx + h_yy = 0`, `h_tx + h_zx = 0`,
`h_ty + h_zy = 0` and `2 h_tz + h_tt + h_zz = 0`. So `(h_tt, h_zz, h_tx, h_ty, h_xx, h_xy)` are free
coordinates and give a linear equivalence with `ℝ⁶`. The gauge shift `δh = k ⊗ ξ + ξ ⊗ k` is
symmetric and in harmonic gauge because `k` is null; it is injective since
`δh_tt = −2ωξ_t`, `δh_tx = −ωξ_x`, `δh_ty = −ωξ_y`, `δh_zz = 2ωξ_z`, so its image has dimension 4
and rank–nullity gives a quotient of dimension `6 − 4 = 2`. For the representative take
`ξ = (h_tt / 2ω, h_tx / ω, h_ty / ω, −h_zz / 2ω)`, which clears every entry outside the `xy` block;
since `δh_xx = δh_xy = 0`, the coefficients must be `a = h_xx`, `b = h_xy`.
-/

namespace Coelestis.GeneralRelativity

open Matrix

/-- Minkowski metric `η = diag(−1, 1, 1, 1)`, signature `(−, +, +, +)`; it is its own inverse. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]

/-- Contravariant wave vector `k^μ = (ω, 0, 0, ω)` of a plane wave moving along `+z`. -/
def kUp (ω : ℝ) : Fin 4 → ℝ := ![ω, 0, 0, ω]

/-- Covariant wave vector `k_μ = η_μν k^ν = (−ω, 0, 0, ω)`. -/
def kDown (ω : ℝ) : Fin 4 → ℝ := eta *ᵥ kUp ω

/-- Trace reverse `h̄_μν = h_μν − ½ η_μν h`, with trace `h = η^μν h_μν = tr (η h)`. -/
noncomputable def traceReverse (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h - ((1 / 2 : ℝ) * trace (eta * h)) • eta

/-- Symmetric amplitudes `h_μν` obeying the harmonic (Lorenz) gauge `k^μ h̄_μν = 0`. -/
def harmonicGauge (ω : ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {h | hᵀ = h ∧ kUp ω ᵥ* traceReverse h = 0}
  add_mem' := by
    rintro h g ⟨hS, hG⟩ ⟨gS, gG⟩
    refine ⟨by rw [transpose_add, hS, gS], ?_⟩
    simp only [traceReverse, trace_add, mul_add, add_smul] at hG gG ⊢
    rw [show h + g - (((1 / 2 : ℝ) * trace (eta * h)) • eta + ((1 / 2 : ℝ) * trace (eta * g)) • eta)
      = (h - ((1 / 2 : ℝ) * trace (eta * h)) • eta) + (g - ((1 / 2 : ℝ) * trace (eta * g)) • eta)
      by abel, vecMul_add, hG, gG, add_zero]
  zero_mem' := by simp [traceReverse]
  smul_mem' := by
    rintro c h ⟨hS, hG⟩
    refine ⟨by rw [transpose_smul, hS], ?_⟩
    simp only [traceReverse, Matrix.mul_smul, trace_smul, smul_eq_mul] at hG ⊢
    rw [show c • h - ((1 / 2 : ℝ) * (c * trace (eta * h))) • eta
      = c • (h - ((1 / 2 : ℝ) * trace (eta * h)) • eta) by
        rw [smul_sub, smul_smul]; ring_nf, vecMul_smul, hG, smul_zero]

/-- Residual gauge transformation `ξ ↦ k_μ ξ_ν + k_ν ξ_μ` (the Fourier image of
`∂_μ ξ_ν + ∂_ν ξ_μ`, up to a factor `i`). -/
def gaugeShift (ω : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun ξ := vecMulVec (kDown ω) ξ + vecMulVec ξ (kDown ω)
  map_add' ξ ζ := by ext μ ν; simp [vecMulVec_apply]; ring
  map_smul' c ξ := by ext μ ν; simp [vecMulVec_apply]; ring

/-- Pure-gauge amplitudes: the image of `gaugeShift`. -/
def pureGauge (ω : ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) := LinearMap.range (gaugeShift ω)

/-- Plus polarization: `h_xx = −h_yy = 1`, all other entries zero. -/
def hPlus : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]

/-- Cross polarization: `h_xy = h_yx = 1`, all other entries zero. -/
def hCross : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

private theorem gauge_eqs (ω : ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    kUp ω ᵥ* traceReverse h = ![ω * (h 0 0 + h 3 0 + (1/2) * (-h 0 0 + h 1 1 + h 2 2 + h 3 3)),
      ω * (h 0 1 + h 3 1), ω * (h 0 2 + h 3 2),
      ω * (h 0 3 + h 3 3 - (1/2) * (-h 0 0 + h 1 1 + h 2 2 + h 3 3))] := by
  ext ν
  fin_cases ν <;>
    simp [vecMul, dotProduct, Fin.sum_univ_four, traceReverse, kUp, eta, trace, diagonal_mul,
      diagonal_apply] <;> ring


private theorem mem_iff (ω : ℝ) (hω : ω ≠ 0) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    h ∈ harmonicGauge ω ↔ hᵀ = h ∧ h 1 1 + h 2 2 = 0 ∧ h 0 1 + h 3 1 = 0 ∧
      h 0 2 + h 3 2 = 0 ∧ 2 * h 0 3 + h 0 0 + h 3 3 = 0 := by
  show (hᵀ = h ∧ _) ↔ _
  rw [gauge_eqs]
  constructor
  · rintro ⟨hS, hG⟩
    have e0 := congrFun hG 0
    have e1 := congrFun hG 1
    have e2 := congrFun hG 2
    have e3 := congrFun hG 3
    have s30 : h 3 0 = h 0 3 := congrFun (congrFun hS 0) 3
    simp only [Matrix.cons_val, Pi.zero_apply, mul_eq_zero, hω, false_or] at e0 e1 e2 e3
    refine ⟨hS, by linarith, e1, e2, by linarith⟩
  · rintro ⟨hS, h12, h13, h23, h03⟩
    have s30 : h 3 0 = h 0 3 := congrFun (congrFun hS 0) 3
    refine ⟨hS, ?_⟩
    ext ν
    fin_cases ν <;> simp <;> right <;> linarith

private theorem gaugeShift_apply (ω : ℝ) (ξ : Fin 4 → ℝ) (μ ν : Fin 4) :
    gaugeShift ω ξ μ ν = ![-ω, 0, 0, ω] μ * ξ ν + ξ μ * ![-ω, 0, 0, ω] ν := by
  have hk : kDown ω = ![-ω, 0, 0, ω] := by
    ext i; fin_cases i <;> simp [kDown, eta, kUp, mulVec_diagonal]
  show vecMulVec (kDown ω) ξ μ ν + vecMulVec ξ (kDown ω) μ ν = _
  rw [hk, vecMulVec_apply, vecMulVec_apply]

private theorem gaugeShift_mem (ω : ℝ) (ξ : Fin 4 → ℝ) : gaugeShift ω ξ ∈ harmonicGauge ω := by
  refine ⟨?_, ?_⟩
  · ext i j; simp only [transpose_apply, gaugeShift_apply]; ring
  · rw [gauge_eqs]; ext ν
    fin_cases ν <;> simp [gaugeShift_apply] <;> ring_nf <;> simp

/-- **Residual gauge freedom.** A gauge transformation preserves the harmonic gauge condition,
in both directions. -/
theorem add_gaugeShift_mem_iff (ω : ℝ) (ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) :
    h + gaugeShift ω ξ ∈ harmonicGauge ω ↔ h ∈ harmonicGauge ω :=
  Submodule.add_mem_iff_left _ (gaugeShift_mem ω ξ)

/-- Pure-gauge amplitudes satisfy the harmonic gauge (null `k`). -/
theorem pureGauge_le (ω : ℝ) : pureGauge ω ≤ harmonicGauge ω := by
  rintro _ ⟨ξ, rfl⟩; exact gaugeShift_mem ω ξ

/-- The residual gauge directions form a 4-dimensional space. -/
theorem finrank_pureGauge (ω : ℝ) (hω : ω ≠ 0) : Module.finrank ℝ (pureGauge ω) = 4 := by
  have hinj : Function.Injective (gaugeShift ω) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    have e00 := congrFun (congrFun hξ 0) 0
    have e01 := congrFun (congrFun hξ 0) 1
    have e02 := congrFun (congrFun hξ 0) 2
    have e33 := congrFun (congrFun hξ 3) 3
    simp [gaugeShift_apply, hω] at e00 e01 e02 e33
    have z0 : ω * ξ 0 = 0 := by linarith
    have z3 : ω * ξ 3 = 0 := by linarith
    simp only [mul_eq_zero, hω, false_or] at z0 z3
    ext i; fin_cases i <;> simp [z0, z3, e01, e02]
  rw [pureGauge, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Coordinates `(h₀₀, h₃₃, h₀₁, h₀₂, h₁₁, h₁₂)` reconstruct a gauge-compliant `h`. -/
private noncomputable def build (c : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c 0, c 2, c 3, -(c 0 + c 1) / 2; c 2, c 4, c 5, -c 2; c 3, c 5, -c 4, -c 3;
    -(c 0 + c 1) / 2, -c 2, -c 3, c 1]

private theorem build_mem (ω : ℝ) (hω : ω ≠ 0) (c : Fin 6 → ℝ) : build c ∈ harmonicGauge ω := by
  rw [mem_iff ω hω]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [build]
  all_goals simp [build]
  ring

private noncomputable def coordEquiv (ω : ℝ) (hω : ω ≠ 0) : harmonicGauge ω ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun h := ![h.1 0 0, h.1 3 3, h.1 0 1, h.1 0 2, h.1 1 1, h.1 1 2]
  map_add' h g := by ext i; fin_cases i <;> simp
  map_smul' c h := by ext i; fin_cases i <;> simp
  invFun c := ⟨build c, build_mem ω hω c⟩
  left_inv h := by
    obtain ⟨h, hh⟩ := h
    obtain ⟨hS, h12, h13, h23, h03⟩ := (mem_iff ω hω h).1 hh
    have s : ∀ i j, h j i = h i j := fun i j => congrFun (congrFun hS i) j
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [build] <;>
      linarith [s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3]
  right_inv c := by ext i; fin_cases i <;> simp [build]

/-- **10 → 6.** The harmonic gauge leaves a 6-dimensional space of symmetric amplitudes. -/
theorem finrank_harmonicGauge (ω : ℝ) (hω : ω ≠ 0) :
    Module.finrank ℝ (harmonicGauge ω) = 6 := by
  rw [(coordEquiv ω hω).finrank_eq, Module.finrank_fin_fun]

/-- **Two physical polarizations.** Harmonic-gauge amplitudes modulo residual gauge
transformations form a 2-dimensional space. -/
theorem finrank_harmonicGauge_quotient_pureGauge (ω : ℝ) (hω : ω ≠ 0) :
    Module.finrank ℝ (harmonicGauge ω ⧸ (pureGauge ω).comap (harmonicGauge ω).subtype) = 2 := by
  have hsum :=
    Submodule.finrank_quotient_add_finrank ((pureGauge ω).comap (harmonicGauge ω).subtype)
  rw [finrank_harmonicGauge ω hω, (Submodule.comapSubtypeEquivOfLe (pureGauge_le ω)).finrank_eq,
    finrank_pureGauge ω hω] at hsum
  omega

/-- **Transverse-traceless representative.** Every harmonic-gauge amplitude is gauge-equivalent
to exactly one combination `a · h₊ + b · h×`. -/
theorem exists_unique_polarization (ω : ℝ) (hω : ω ≠ 0) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : h ∈ harmonicGauge ω) :
    ∃! ab : ℝ × ℝ, ∃ ξ : Fin 4 → ℝ, h + gaugeShift ω ξ = ab.1 • hPlus + ab.2 • hCross := by
  obtain ⟨hS, h12, h13, h23, h03⟩ := (mem_iff ω hω h).1 hh
  have s : ∀ i j, h j i = h i j := fun i j => congrFun (congrFun hS i) j
  refine ⟨(h 1 1, h 1 2), ⟨![h 0 0 / (2 * ω), h 0 1 / ω, h 0 2 / ω, -h 3 3 / (2 * ω)], ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gaugeShift_apply, hPlus, hCross] <;> (try field_simp) <;>
      linarith [s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3]
  · rintro ⟨a, b⟩ ⟨ξ, hξ⟩
    have e11 := congrFun (congrFun hξ 1) 1
    have e12 := congrFun (congrFun hξ 1) 2
    simp [gaugeShift_apply, hPlus, hCross] at e11 e12
    simp [e11, e12]

end Coelestis.GeneralRelativity
