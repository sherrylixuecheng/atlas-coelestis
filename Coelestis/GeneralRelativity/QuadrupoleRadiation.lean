import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# GR-09 · Einstein quadrupole radiation formula

In the linearized, slow-motion, isolated-source wave zone, let `A` be the third
retarded-time derivative of the symmetric trace-free mass moment in the
convention `Qᵢⱼ = ∫ ρ(x) (xᵢ xⱼ − δᵢⱼ |x|²/3) d³x`.
The leading strain derivative and radial flux normalization are inputs:
`ḣᵀᵀ = (2G/(c⁴r)) Aᵀᵀ` and `F = c³ tr((ḣᵀᵀ)²)/(32πG)`.
These inputs use the modern normalization of the quadrupole formula.

Angular integration is represented by a linear functional normalized by
`4π`, with the usual isotropic second and fourth moments on unit directions.
The calculation first contracts the TT projection using `P² = P`, then uses
the angular moments to obtain the factor `2/5`. Multiplication by the area
`4πr²` gives the luminosity coefficient `G/(5c⁵)`.
The angular calculation is at one retarded time; any subsequent wave-cycle
average acts on both sides. GR-09.3–GR-09.6 replace the assumed moments by any
probability law of directions invariant under all orthogonal maps (the normalized
surface measure `dΩ/(4π)`), and derive the second and fourth moments from
reflections, the cyclic permutation and one rotation. The field equation and the
wave-zone approximations (the strain and flux law) are outside this statement.
-/

namespace Coelestis.GeneralRelativity

open Matrix
open scoped BigOperators

/-- Spatial propagation directions with Euclidean length one. -/
abbrev QuadrupoleDirection := {n : Fin 3 → ℝ // ∑ i, n i ^ 2 = 1}

/-- The orthogonal projection onto the plane perpendicular to the line of sight. -/
noncomputable def quadrupoleTransverse (n : QuadrupoleDirection) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - vecMulVec n.1 n.1

/-- The transverse-traceless part of a symmetric spatial tensor. -/
noncomputable def quadrupoleTT (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let P := quadrupoleTransverse n
  P * A * P - (trace (P * A) / 2) • P

/-- A coordinate function on unit directions. -/
def quadrupoleCoord (i : Fin 3) (n : QuadrupoleDirection) : ℝ := n.1 i

/-- Kronecker delta for the spatial coordinate indices. -/
noncomputable def quadrupoleDelta (i j : Fin 3) : ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j

/-- The normalized solid-angle moments required by the TT average. -/
structure QuadrupoleAngularMoments (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ) : Prop where
  constant : mean 1 = 1
  second (i j : Fin 3) :
    mean (quadrupoleCoord i * quadrupoleCoord j) = quadrupoleDelta i j / 3
  fourth (i j k l : Fin 3) :
    mean (quadrupoleCoord i * quadrupoleCoord j * quadrupoleCoord k * quadrupoleCoord l) =
      (quadrupoleDelta i j * quadrupoleDelta k l + quadrupoleDelta i k * quadrupoleDelta j l +
        quadrupoleDelta i l * quadrupoleDelta j k) / 15

/-- The radial flux density before a wave-cycle average, from the leading TT strain derivative. -/
noncomputable def quadrupoleFlux (G c r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : QuadrupoleDirection) : ℝ :=
  let strainRate := (2 * G / (c ^ 4 * r)) • quadrupoleTT n A
  c ^ 3 / (32 * Real.pi * G) * trace (strainRate * strainRate)

/-- A probability law of propagation directions is *isotropic* when it is invariant under every
orthogonal transformation of `ℝ³` (rotations and reflections). The normalized surface measure
`dΩ/(4π)` on the unit sphere is the unique such law. -/
def QuadrupoleIsotropic (μ : MeasureTheory.Measure QuadrupoleDirection) : Prop :=
  ∀ O ∈ Matrix.orthogonalGroup (Fin 3) ℝ, μ.map (fun n => O *ᵥ n.1) = μ.map (fun n => n.1)

private theorem trace_tt_sq (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    trace (quadrupoleTT n A * quadrupoleTT n A) = trace (A * quadrupoleTT n A) := by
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
  let B := P * A * P
  let a := trace (P * A) / 2
  have hBP : B * P = B := by simp only [B, mul_assoc, hP]
  have hPB : P * B = B := by
    simp only [B, ← mul_assoc, hP]
  have hBT : trace B = trace (P * A) := by
    dsimp only [B]
    rw [trace_mul_cycle, hP]
  have hBB : trace (B * B) = trace (A * B) := by
    rw [show B * B = P * (A * B) by
      calc
        B * B = P * A * (P * B) := by simp only [B, mul_assoc]
        _ = P * (A * B) := by rw [hPB, mul_assoc]]
    rw [trace_mul_comm, mul_assoc, hBP]
  change trace ((B - a • P) * (B - a • P)) = trace (A * (B - a • P))
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hBP, hPB, hP,
    trace_sub, trace_smul, smul_eq_mul, hBT, hBB, trace_mul_comm A P, hPT, a]
  ring

private theorem trace_tt_expansion (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hTrace : trace A = 0) :
    trace (A * quadrupoleTT n A) =
      trace (A * A) - 2 * (∑ i, ∑ j, (A * A) i j * (n.1 i * n.1 j)) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l,
          (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l)) := by
  have h22 : A 2 2 = -A 0 0 - A 1 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_three] at hTrace
    linarith
  simp only [quadrupoleTT, quadrupoleTransverse, mul_sub, sub_mul, one_mul, mul_one,
    trace_sub, trace_smul, Matrix.mul_smul, smul_eq_mul, hTrace]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, h22]
  ring

/-- Normalized angular average of the squared TT amplitude of a symmetric trace-free tensor. -/
theorem quadrupoleTT_mean_sq (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ)
    (hm : QuadrupoleAngularMoments mean) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    mean (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) =
      (2 / 5 : ℝ) * trace (A * A) := by
  have hf :
      (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) =
        trace (A * A) • (1 : QuadrupoleDirection → ℝ) -
          (2 : ℝ) • (∑ i, ∑ j, (A * A) i j • (quadrupoleCoord i * quadrupoleCoord j)) +
          (1 / 2 : ℝ) • (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) •
            (quadrupoleCoord i * quadrupoleCoord j * quadrupoleCoord k * quadrupoleCoord l)) := by
    funext n
    rw [trace_tt_sq, trace_tt_expansion n A hTrace]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      Pi.mul_apply, smul_eq_mul, mul_one, quadrupoleCoord]
  rw [hf]
  simp only [map_add, map_sub, map_smul, map_sum, smul_eq_mul, hm.constant, hm.second, hm.fourth]
  have hs (i j : Fin 3) : A i j = A j i := by
    exact congrFun (congrFun hSymm j) i
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have h22 : A 2 2 = -A 0 0 - A 1 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_three] at hTrace
    linarith
  norm_num [quadrupoleDelta, Matrix.one_apply, trace, Matrix.mul_apply, Fin.sum_univ_three,
    h10, h20, h21, h22]
  ring

/-- Leading quadrupole luminosity through a wave-zone sphere in the trace-free moment convention. -/
theorem einsteinQuadrupolePower (G c r : ℝ) (hG : 0 < G) (hc : 0 < c) (hr : 0 < r)
    (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ) (hm : QuadrupoleAngularMoments mean)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    4 * Real.pi * r ^ 2 * mean (quadrupoleFlux G c r A) =
      G / (5 * c ^ 5) * trace (A * A) := by
  have hf : quadrupoleFlux G c r A =
      (c ^ 3 / (32 * Real.pi * G) * (2 * G / (c ^ 4 * r)) ^ 2) •
        (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) := by
    funext n
    simp only [quadrupoleFlux, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      smul_eq_mul, Pi.smul_apply]
    ring
  rw [hf, map_smul, smul_eq_mul, quadrupoleTT_mean_sq mean hm A hSymm hTrace]
  field_simp [ne_of_gt hG, ne_of_gt hc, ne_of_gt hr, Real.pi_ne_zero]
  ring

-- ==== appended: R-GR09-GR20-NE07 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## GR-09.3–GR-09.6 · The angular average from the rotation-invariant law on directions -/

section Isotropic

open MeasureTheory

private lemma quadrupoleSphere_isCompact : IsCompact {x : Fin 3 → ℝ | ∑ i, x i ^ 2 = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : x i ^ 2 ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

private lemma quadrupole_integrable (μ : Measure QuadrupoleDirection) [IsFiniteMeasure μ]
    (g : (Fin 3 → ℝ) → ℝ) (hg : Continuous g) :
    Integrable (fun n : QuadrupoleDirection => g n.1) μ := by
  obtain ⟨C, hC⟩ := quadrupoleSphere_isCompact.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono' (integrable_const C)
    (hg.comp continuous_subtypeVal).aestronglyMeasurable (ae_of_all _ fun n => hC n.1 n.2)

private lemma quadrupole_invariant {μ : Measure QuadrupoleDirection} (hIso : QuadrupoleIsotropic μ)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (g : (Fin 3 → ℝ) → ℝ) (hg : Continuous g) :
    ∫ n, g (O *ᵥ n.1) ∂μ = ∫ n, g n.1 ∂μ := by
  have hc : Continuous (fun n : QuadrupoleDirection => O *ᵥ n.1) := by
    refine continuous_pi fun i => ?_
    have hv : ∀ k, Continuous fun a : QuadrupoleDirection => a.1 k :=
      fun k => (continuous_apply k).comp continuous_subtypeVal
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact ((continuous_const.mul (hv 0)).add (continuous_const.mul (hv 1))).add
      (continuous_const.mul (hv 2))
  have hm1 : AEMeasurable (fun n : QuadrupoleDirection => O *ᵥ n.1) μ :=
    hc.measurable.aemeasurable
  have hm2 : AEMeasurable (fun n : QuadrupoleDirection => n.1) μ :=
    measurable_subtypeVal.aemeasurable
  rw [← integral_map hm1 hg.aestronglyMeasurable, ← integral_map hm2 hg.aestronglyMeasurable,
    hIso O hO]

/-- Average of `g` and its reflection by the sign pattern `d`. -/
private noncomputable def flipMean (d : Fin 3 → ℝ) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (g x + g (fun i => d i * x i)) / 2

private lemma flipMean_continuous (d : Fin 3 → ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (flipMean d g) := by
  unfold flipMean; fun_prop

private lemma quadrupole_flip {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (d : Fin 3 → ℝ) (hd : ∀ i, d i * d i = 1)
    (g : (Fin 3 → ℝ) → ℝ) (hg : Continuous g) :
    ∫ n, g n.1 ∂μ = ∫ n, flipMean d g n.1 ∂μ := by
  have hO : Matrix.diagonal d ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [hd]
    · simp [Matrix.diagonal_apply, h]
  have hinv := quadrupole_invariant hIso _ hO g hg
  have hcomp : (fun n : QuadrupoleDirection => g (Matrix.diagonal d *ᵥ n.1)) =
      fun n => g (fun i => d i * n.1 i) := by
    funext n; congr 1; funext i; simp [Matrix.mulVec_diagonal]
  rw [hcomp] at hinv
  have hsum : ∫ n, (g n.1 + g (fun i => d i * n.1 i)) ∂μ =
      ∫ n, g n.1 ∂μ + ∫ n, g (fun i => d i * n.1 i) ∂μ :=
    integral_add (quadrupole_integrable μ g hg)
      (quadrupole_integrable μ (fun x => g (fun i => d i * x i)) (by fun_prop))
  unfold flipMean
  rw [integral_div, hsum, hinv]
  ring

private lemma quadrupole_flipAll {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (g : (Fin 3 → ℝ) → ℝ) (hg : Continuous g) :
    ∫ n, g n.1 ∂μ =
      ∫ n, flipMean ![1, 1, -1] (flipMean ![1, -1, 1] (flipMean ![-1, 1, 1] g)) n.1 ∂μ := by
  have hd : ∀ d : Fin 3 → ℝ, (∀ i, d i = 1 ∨ d i = -1) → ∀ i, d i * d i = 1 := by
    intro d h i; rcases h i with h | h <;> rw [h] <;> norm_num
  have h0 := quadrupole_flip hIso ![-1, 1, 1]
    (hd _ (fun i => by fin_cases i <;> simp)) g hg
  have h1 := quadrupole_flip hIso ![1, -1, 1]
    (hd _ (fun i => by fin_cases i <;> simp)) _ (flipMean_continuous ![-1, 1, 1] hg)
  have h2 := quadrupole_flip hIso ![1, 1, -1]
    (hd _ (fun i => by fin_cases i <;> simp)) _
    (flipMean_continuous ![1, -1, 1] (flipMean_continuous ![-1, 1, 1] hg))
  rw [h0, h1, h2]

/-- The cyclic permutation `(x₀, x₁, x₂) ↦ (x₁, x₂, x₀)`. -/
private def cyclicMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The rotation by the angle with cosine `3/5` in the `(x₀, x₁)` plane. -/
private noncomputable def rotMat : Matrix (Fin 3) (Fin 3) ℝ := !![3/5, 4/5, 0; -4/5, 3/5, 0; 0, 0, 1]

private lemma cyclicMat_mem : cyclicMat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private lemma rotMat_mem : rotMat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private lemma cyclicMat_mulVec (x : Fin 3 → ℝ) :
    cyclicMat *ᵥ x = ![x 1, x 2, x 0] := by
  ext i
  fin_cases i <;> simp [cyclicMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma rotMat_mulVec (x : Fin 3 → ℝ) :
    rotMat *ᵥ x = ![3/5 * x 0 + 4/5 * x 1, -4/5 * x 0 + 3/5 * x 1, x 2] := by
  ext i
  fin_cases i <;> simp [rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma quadrupole_integral_one {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (g : (Fin 3 → ℝ) → ℝ) (hg : ∀ x, ∑ i, x i ^ 2 = 1 → g x = 1) :
    ∫ n, g n.1 ∂μ = 1 := by
  calc ∫ n, g n.1 ∂μ = ∫ _n : QuadrupoleDirection, (1 : ℝ) ∂μ :=
        integral_congr_ae (ae_of_all _ fun n => hg n.1 n.2)
    _ = 1 := by simp

private lemma quadrupole_integral_lin3 {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (f g h : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (a b c : ℝ) :
    ∫ n, (a * f n.1 + b * g n.1 + c * h n.1) ∂μ =
      a * ∫ n, f n.1 ∂μ + b * ∫ n, g n.1 ∂μ + c * ∫ n, h n.1 ∂μ := by
  have i1 := (quadrupole_integrable μ f hf).const_mul a
  have i2 := (quadrupole_integrable μ g hg).const_mul b
  have i3 := (quadrupole_integrable μ h hh).const_mul c
  have i12 : Integrable (fun n : QuadrupoleDirection => a * f n.1 + b * g n.1) μ := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- **GR-09.3.** Isotropic second moments: `⟨nᵢ nⱼ⟩ = δᵢⱼ/3` for a rotation-invariant law of
directions. -/
theorem quadrupoleIsotropic_second {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (i j : Fin 3) :
    ∫ n, n.1 i * n.1 j ∂μ = quadrupoleDelta i j / 3 := by
  have e01 : ∫ n, n.1 1 * n.1 1 ∂μ = ∫ n, n.1 0 * n.1 0 ∂μ := by
    have h := quadrupole_invariant hIso cyclicMat cyclicMat_mem (fun x => x 0 * x 0)
      (by fun_prop)
    simpa [cyclicMat_mulVec] using h
  have e12 : ∫ n, n.1 2 * n.1 2 ∂μ = ∫ n, n.1 1 * n.1 1 ∂μ := by
    have h := quadrupole_invariant hIso cyclicMat cyclicMat_mem (fun x => x 1 * x 1)
      (by fun_prop)
    simpa [cyclicMat_mulVec] using h
  have hsum : ∫ n, n.1 0 * n.1 0 ∂μ + ∫ n, n.1 1 * n.1 1 ∂μ + ∫ n, n.1 2 * n.1 2 ∂μ = 1 := by
    have h := quadrupole_integral_lin3 (μ := μ) (fun x => x 0 * x 0) (fun x => x 1 * x 1)
      (fun x => x 2 * x 2) (by fun_prop) (by fun_prop) (by fun_prop) 1 1 1
    have h1 := quadrupole_integral_one (μ := μ)
      (fun x => 1 * (x 0 * x 0) + 1 * (x 1 * x 1) + 1 * (x 2 * x 2))
      (fun x hx => by simp only [Fin.sum_univ_three] at hx; linear_combination hx)
    beta_reduce at h h1
    linarith
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [quadrupoleDelta] <;> linarith
  · have hd : ∀ k, (fun k => if k = i then (-1 : ℝ) else 1) k *
        (fun k => if k = i then (-1 : ℝ) else 1) k = 1 := by
      intro k; by_cases hk : k = i <;> simp [hk]
    have h := quadrupole_flip hIso _ hd (fun x => x i * x j) (by fun_prop)
    have hji : j ≠ i := Ne.symm hij
    have hzero : ∀ n : QuadrupoleDirection,
        flipMean (fun k => if k = i then (-1 : ℝ) else 1) (fun x => x i * x j) n.1 = 0 := by
      intro n
      simp only [flipMean, if_neg hji, if_true]
      ring
    rw [integral_congr_ae (ae_of_all _ hzero), integral_zero] at h
    rw [h]
    simp [quadrupoleDelta, Matrix.one_apply, hij]

/-- **GR-09.4.** Isotropic fourth moments: `⟨n_c⁴⟩ = 1/5` and, for `c ≠ d`,
`⟨n_c² n_d²⟩ = 1/15`. -/
theorem quadrupoleIsotropic_fourth {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) :
    (∀ c, ∫ n, n.1 c ^ 2 * n.1 c ^ 2 ∂μ = 1 / 5) ∧
      ∀ c d, c ≠ d → ∫ n, n.1 c ^ 2 * n.1 d ^ 2 ∂μ = 1 / 15 := by
  have hcyc : ∀ g : (Fin 3 → ℝ) → ℝ, Continuous g →
      ∫ n, g (cyclicMat *ᵥ n.1) ∂μ = ∫ n, g n.1 ∂μ :=
    fun g hg => quadrupole_invariant hIso cyclicMat cyclicMat_mem g hg
  have eA1 : ∫ n, n.1 1 ^ 2 * n.1 1 ^ 2 ∂μ = ∫ n, n.1 0 ^ 2 * n.1 0 ^ 2 ∂μ := by
    simpa [cyclicMat_mulVec] using hcyc (fun x => x 0 ^ 2 * x 0 ^ 2) (by fun_prop)
  have eA2 : ∫ n, n.1 2 ^ 2 * n.1 2 ^ 2 ∂μ = ∫ n, n.1 1 ^ 2 * n.1 1 ^ 2 ∂μ := by
    simpa [cyclicMat_mulVec] using hcyc (fun x => x 1 ^ 2 * x 1 ^ 2) (by fun_prop)
  have eB12 : ∫ n, n.1 1 ^ 2 * n.1 2 ^ 2 ∂μ = ∫ n, n.1 0 ^ 2 * n.1 1 ^ 2 ∂μ := by
    simpa [cyclicMat_mulVec] using hcyc (fun x => x 0 ^ 2 * x 1 ^ 2) (by fun_prop)
  have eB20 : ∫ n, n.1 2 ^ 2 * n.1 0 ^ 2 ∂μ = ∫ n, n.1 1 ^ 2 * n.1 2 ^ 2 ∂μ := by
    simpa [cyclicMat_mulVec] using hcyc (fun x => x 1 ^ 2 * x 2 ^ 2) (by fun_prop)
  have hcomm : ∀ c d : Fin 3,
      ∫ n, n.1 c ^ 2 * n.1 d ^ 2 ∂μ = ∫ n, n.1 d ^ 2 * n.1 c ^ 2 ∂μ :=
    fun c d => integral_congr_ae (ae_of_all _ fun n => by ring)
  have eB02 := hcomm 0 2
  -- `⟨n₀² |n|²⟩ = ⟨n₀²⟩ = 1/3`.
  have hrow : ∫ n, n.1 0 ^ 2 * n.1 0 ^ 2 ∂μ + ∫ n, n.1 0 ^ 2 * n.1 1 ^ 2 ∂μ +
      ∫ n, n.1 0 ^ 2 * n.1 2 ^ 2 ∂μ = 1 / 3 := by
    have h2 := quadrupoleIsotropic_second hIso 0 0
    simp only [quadrupoleDelta, Matrix.one_apply_eq] at h2
    have h := quadrupole_integral_lin3 (μ := μ) (fun x => x 0 ^ 2 * x 0 ^ 2)
      (fun x => x 0 ^ 2 * x 1 ^ 2) (fun x => x 0 ^ 2 * x 2 ^ 2)
      (by fun_prop) (by fun_prop) (by fun_prop) 1 1 1
    beta_reduce at h
    have hpt : ∀ n : QuadrupoleDirection,
        1 * (n.1 0 ^ 2 * n.1 0 ^ 2) + 1 * (n.1 0 ^ 2 * n.1 1 ^ 2) +
          1 * (n.1 0 ^ 2 * n.1 2 ^ 2) = n.1 0 * n.1 0 := by
      intro n
      have hn := n.2
      simp only [Fin.sum_univ_three] at hn
      linear_combination (n.1 0 ^ 2) * hn
    rw [integral_congr_ae (ae_of_all _ hpt), h2] at h
    linarith
  -- The rotation by `arccos (3/5)` in the `(x₀, x₁)` plane, then the reflection `x₀ ↦ −x₀`.
  have hrot : 81 * ∫ n, n.1 0 ^ 2 * n.1 0 ^ 2 ∂μ + 864 * ∫ n, n.1 0 ^ 2 * n.1 1 ^ 2 ∂μ +
      256 * ∫ n, n.1 1 ^ 2 * n.1 1 ^ 2 ∂μ = 625 * ∫ n, n.1 0 ^ 2 * n.1 0 ^ 2 ∂μ := by
    have hr := quadrupole_invariant hIso rotMat rotMat_mem (fun x => x 0 ^ 2 * x 0 ^ 2)
      (by fun_prop)
    have hf := quadrupole_flip hIso ![-1, 1, 1] (fun i => by fin_cases i <;> norm_num)
      (fun x => (3 / 5 * x 0 + 4 / 5 * x 1) ^ 2 * (3 / 5 * x 0 + 4 / 5 * x 1) ^ 2) (by fun_prop)
    have hpt : ∀ n : QuadrupoleDirection,
        flipMean ![-1, 1, 1]
          (fun x => (3 / 5 * x 0 + 4 / 5 * x 1) ^ 2 * (3 / 5 * x 0 + 4 / 5 * x 1) ^ 2) n.1 =
        81 / 625 * (n.1 0 ^ 2 * n.1 0 ^ 2) + 864 / 625 * (n.1 0 ^ 2 * n.1 1 ^ 2) +
          256 / 625 * (n.1 1 ^ 2 * n.1 1 ^ 2) := by
      intro n
      simp only [flipMean, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have hlin := quadrupole_integral_lin3 (μ := μ) (fun x => x 0 ^ 2 * x 0 ^ 2)
      (fun x => x 0 ^ 2 * x 1 ^ 2) (fun x => x 1 ^ 2 * x 1 ^ 2)
      (by fun_prop) (by fun_prop) (by fun_prop) (81 / 625) (864 / 625) (256 / 625)
    beta_reduce at hlin
    have hrv : ∫ n, (fun x : Fin 3 → ℝ => x 0 ^ 2 * x 0 ^ 2) (rotMat *ᵥ n.1) ∂μ =
        ∫ n, (fun x : Fin 3 → ℝ =>
          (3 / 5 * x 0 + 4 / 5 * x 1) ^ 2 * (3 / 5 * x 0 + 4 / 5 * x 1) ^ 2) n.1 ∂μ := by
      simp only [rotMat_mulVec, Matrix.cons_val_zero]
    rw [hrv, hf, integral_congr_ae (ae_of_all _ hpt), hlin] at hr
    beta_reduce at hr
    linarith
  have f00 : ∫ n, n.1 0 ^ 2 * n.1 0 ^ 2 ∂μ = 1 / 5 := by linarith
  have f01 : ∫ n, n.1 0 ^ 2 * n.1 1 ^ 2 ∂μ = 1 / 15 := by linarith
  have f10 : ∫ n, n.1 1 ^ 2 * n.1 0 ^ 2 ∂μ = 1 / 15 := by rw [hcomm]; exact f01
  have f12 : ∫ n, n.1 1 ^ 2 * n.1 2 ^ 2 ∂μ = 1 / 15 := by linarith
  have f21 : ∫ n, n.1 2 ^ 2 * n.1 1 ^ 2 ∂μ = 1 / 15 := by rw [hcomm]; exact f12
  have f02 : ∫ n, n.1 0 ^ 2 * n.1 2 ^ 2 ∂μ = 1 / 15 := by linarith
  have f20 : ∫ n, n.1 2 ^ 2 * n.1 0 ^ 2 ∂μ = 1 / 15 := by rw [hcomm]; exact f02
  refine ⟨fun c => ?_, fun c d hcd => ?_⟩
  · fin_cases c
    · exact f00
    · simp only [Fin.mk_one]; linarith
    · simp only [Fin.reduceFinMk]; linarith
  · fin_cases c <;> fin_cases d <;> first
      | exact absurd rfl hcd
      | exact f01 | exact f10 | exact f12 | exact f21 | exact f02 | exact f20

private lemma quadrupole_Q2 {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ n, (∑ i, ∑ j, S i j * (n.1 i * n.1 j)) ∂μ = trace S / 3 := by
  have hI : ∀ i j : Fin 3, Integrable (fun n : QuadrupoleDirection => S i j * (n.1 i * n.1 j)) μ :=
    fun i j => (quadrupole_integrable μ (fun x => x i * x j) (by fun_prop)).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ fun j _ => hI _ j, integral_const_mul,
    quadrupoleIsotropic_second hIso]
  simp only [trace, diag_apply, quadrupoleDelta, Matrix.one_apply, Fin.sum_univ_three]
  norm_num
  ring

private lemma quadrupole_Q4 {μ : Measure QuadrupoleDirection} [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ n, (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l)) ∂μ =
      1 / 5 * (A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2) +
        1 / 15 * (((A 0 1 + A 1 0) ^ 2 + 2 * A 0 0 * A 1 1) +
          ((A 0 2 + A 2 0) ^ 2 + 2 * A 0 0 * A 2 2) +
          ((A 1 2 + A 2 1) ^ 2 + 2 * A 1 1 * A 2 2)) := by
  set Q4 : (Fin 3 → ℝ) → ℝ := fun x =>
    ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (x i * x j * x k * x l) with hQ4
  have hQc : Continuous Q4 := by
    rw [hQ4]; simp only [Fin.sum_univ_three]; fun_prop
  have hflip := quadrupole_flipAll hIso Q4 hQc
  have hpt : ∀ n : QuadrupoleDirection,
      flipMean ![1, 1, -1] (flipMean ![1, -1, 1] (flipMean ![-1, 1, 1] Q4)) n.1 =
        (A 0 0 ^ 2 * (n.1 0 ^ 2 * n.1 0 ^ 2) + A 1 1 ^ 2 * (n.1 1 ^ 2 * n.1 1 ^ 2) +
          A 2 2 ^ 2 * (n.1 2 ^ 2 * n.1 2 ^ 2)) +
        (((A 0 1 + A 1 0) ^ 2 + 2 * A 0 0 * A 1 1) * (n.1 0 ^ 2 * n.1 1 ^ 2) +
          ((A 0 2 + A 2 0) ^ 2 + 2 * A 0 0 * A 2 2) * (n.1 0 ^ 2 * n.1 2 ^ 2) +
          ((A 1 2 + A 2 1) ^ 2 + 2 * A 1 1 * A 2 2) * (n.1 1 ^ 2 * n.1 2 ^ 2)) := by
    intro n
    simp only [flipMean, hQ4, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have l1 := quadrupole_integral_lin3 (μ := μ) (fun x => x 0 ^ 2 * x 0 ^ 2)
    (fun x => x 1 ^ 2 * x 1 ^ 2) (fun x => x 2 ^ 2 * x 2 ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (A 0 0 ^ 2) (A 1 1 ^ 2) (A 2 2 ^ 2)
  have l2 := quadrupole_integral_lin3 (μ := μ) (fun x => x 0 ^ 2 * x 1 ^ 2)
    (fun x => x 0 ^ 2 * x 2 ^ 2) (fun x => x 1 ^ 2 * x 2 ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) ((A 0 1 + A 1 0) ^ 2 + 2 * A 0 0 * A 1 1)
    ((A 0 2 + A 2 0) ^ 2 + 2 * A 0 0 * A 2 2) ((A 1 2 + A 2 1) ^ 2 + 2 * A 1 1 * A 2 2)
  beta_reduce at l1 l2
  have i1 : Integrable (fun n : QuadrupoleDirection =>
      A 0 0 ^ 2 * (n.1 0 ^ 2 * n.1 0 ^ 2) + A 1 1 ^ 2 * (n.1 1 ^ 2 * n.1 1 ^ 2) +
        A 2 2 ^ 2 * (n.1 2 ^ 2 * n.1 2 ^ 2)) μ :=
    quadrupole_integrable μ (fun x => A 0 0 ^ 2 * (x 0 ^ 2 * x 0 ^ 2) +
      A 1 1 ^ 2 * (x 1 ^ 2 * x 1 ^ 2) + A 2 2 ^ 2 * (x 2 ^ 2 * x 2 ^ 2)) (by fun_prop)
  have i2 : Integrable (fun n : QuadrupoleDirection =>
      ((A 0 1 + A 1 0) ^ 2 + 2 * A 0 0 * A 1 1) * (n.1 0 ^ 2 * n.1 1 ^ 2) +
        ((A 0 2 + A 2 0) ^ 2 + 2 * A 0 0 * A 2 2) * (n.1 0 ^ 2 * n.1 2 ^ 2) +
        ((A 1 2 + A 2 1) ^ 2 + 2 * A 1 1 * A 2 2) * (n.1 1 ^ 2 * n.1 2 ^ 2)) μ :=
    quadrupole_integrable μ (fun x =>
      ((A 0 1 + A 1 0) ^ 2 + 2 * A 0 0 * A 1 1) * (x 0 ^ 2 * x 1 ^ 2) +
        ((A 0 2 + A 2 0) ^ 2 + 2 * A 0 0 * A 2 2) * (x 0 ^ 2 * x 2 ^ 2) +
        ((A 1 2 + A 2 1) ^ 2 + 2 * A 1 1 * A 2 2) * (x 1 ^ 2 * x 2 ^ 2)) (by fun_prop)
  obtain ⟨hA, hB⟩ := quadrupoleIsotropic_fourth hIso
  have e : ∫ n, (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l)) ∂μ =
      ∫ n, Q4 n.1 ∂μ := rfl
  rw [e, hflip, integral_congr_ae (ae_of_all _ hpt), integral_add i1 i2, l1, l2, hA 0, hA 1, hA 2,
    hB 0 1 (by decide), hB 0 2 (by decide), hB 1 2 (by decide)]
  ring

/-- **GR-09.5.** Angular average of the squared transverse-traceless amplitude over a
rotation-invariant law of directions (the normalized solid angle): for a symmetric trace-free `A`,
`∫ tr((Aᵀᵀ)²) dΩ/(4π) = (2/5) tr(A²)`. The angular moments are derived, not assumed. -/
theorem quadrupoleTT_isotropic_mean_sq (μ : Measure QuadrupoleDirection) [IsProbabilityMeasure μ]
    (hIso : QuadrupoleIsotropic μ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    ∫ n, trace (quadrupoleTT n A * quadrupoleTT n A) ∂μ = (2 / 5 : ℝ) * trace (A * A) := by
  have hI2 : Integrable (fun n : QuadrupoleDirection =>
      ∑ i, ∑ j, (A * A) i j * (n.1 i * n.1 j)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (quadrupole_integrable μ (fun x => x i * x j) (by fun_prop)).const_mul _
  have hI4 : Integrable (fun n : QuadrupoleDirection =>
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        (quadrupole_integrable μ (fun x => x i * x j * x k * x l) (by fun_prop)).const_mul _
  have hpt : ∀ n : QuadrupoleDirection, trace (quadrupoleTT n A * quadrupoleTT n A) =
      (trace (A * A) - 2 * (∑ i, ∑ j, (A * A) i j * (n.1 i * n.1 j))) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l)) :=
    fun n => by rw [trace_tt_sq, trace_tt_expansion n A hTrace]
  have i12 : Integrable (fun n : QuadrupoleDirection =>
      trace (A * A) - 2 * (∑ i, ∑ j, (A * A) i j * (n.1 i * n.1 j))) μ :=
    (integrable_const _).sub (hI2.const_mul 2)
  have i2 : Integrable (fun n : QuadrupoleDirection =>
      2 * (∑ i, ∑ j, (A * A) i j * (n.1 i * n.1 j))) μ := hI2.const_mul 2
  have i4 : Integrable (fun n : QuadrupoleDirection => (1 / 2 : ℝ) *
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l))) μ :=
    hI4.const_mul _
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add i12 i4,
    integral_sub (integrable_const _) i2,
    integral_const_mul, integral_const_mul, integral_const, quadrupole_Q2 hIso,
    quadrupole_Q4 hIso]
  have hs (i j : Fin 3) : A i j = A j i := congrFun (congrFun hSymm j) i
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have h22 : A 2 2 = -A 0 0 - A 1 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_three] at hTrace
    linarith
  simp only [probReal_univ, smul_eq_mul, one_mul]
  norm_num [trace, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, h22]
  ring

/-- **GR-09.6.** Einstein's quadrupole luminosity from the wave-zone flux law, averaged over a
rotation-invariant law of directions: `4πr² ∫ F dΩ/(4π) = (G/(5c⁵)) tr(A²)`. -/
theorem einsteinQuadrupolePower_isotropic (G c r : ℝ) (hG : 0 < G) (hc : 0 < c) (hr : 0 < r)
    (μ : Measure QuadrupoleDirection) [IsProbabilityMeasure μ] (hIso : QuadrupoleIsotropic μ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    4 * Real.pi * r ^ 2 * ∫ n, quadrupoleFlux G c r A n ∂μ =
      G / (5 * c ^ 5) * trace (A * A) := by
  have hf : ∀ n, quadrupoleFlux G c r A n =
      (c ^ 3 / (32 * Real.pi * G) * (2 * G / (c ^ 4 * r)) ^ 2) *
        trace (quadrupoleTT n A * quadrupoleTT n A) := by
    intro n
    simp only [quadrupoleFlux, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    ring
  rw [integral_congr_ae (ae_of_all _ hf), integral_const_mul,
    quadrupoleTT_isotropic_mean_sq μ hIso A hSymm hTrace]
  field_simp [ne_of_gt hG, ne_of_gt hc, ne_of_gt hr, Real.pi_ne_zero]
  ring

end Isotropic

end Coelestis.GeneralRelativity
