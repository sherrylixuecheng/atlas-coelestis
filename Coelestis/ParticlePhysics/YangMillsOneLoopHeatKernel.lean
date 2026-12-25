import Coelestis.ParticlePhysics.SU3CasimirOneLoop
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Physlib.Relativity.Fermions.Dirac.GammaMatrices

set_option autoImplicit false

/-!
# Asymptotic freedom from the heat kernel: the one-loop Yang–Mills coefficient (PP-13)

Theory. In the background-field method the one-loop effective action of a gauge theory is a sum
of functional determinants, `Γ = Σ_i w_i · ½ log det Δ_i`, of Laplace-type operators
`Δ = -D² - E` acting on bundles `V` with curvature `Ω_{μν}`. With proper-time regularisation the
logarithmic divergence is governed by the Seeley–DeWitt coefficient
`a₂ = (1/(16π²)) tr_V((1/12) Ω_{μν}Ω_{μν} + ½ E²)` (flat 4-dimensional space; total derivatives
dropped). Summing gluon, ghost and quark contributions gives the coefficient of `F^a_{μν}F^a_{μν}`
and hence `b₀ = (11/3) C_A - (4/3) T_F n_f`; for SU(3), `b₀ = 11 - 2 n_f/3`.

Setting (Euclidean, at a point, flat space). A background field strength
`F : ι → Fin 4 → Fin 4 → ℝ`, antisymmetric in its Lorentz indices (`hAnti`), and representation
generators `t : ι → Matrix n n ℂ` normalised by `tr(t^a t^b) = T δ^{ab}`. The gauge curvature is
`Ω_{μν} = -i F^a_{μν} t^a`. The three fluctuation operators (background Feynman gauge):
* gluon: bundle `ℝ⁴ ⊗ adjoint`, curvature `1 ⊗ Ω`, `E_{ρσ} = 2 Ω_{ρσ}` (`gluonPotential`);
* Faddeev–Popov ghost: adjoint scalar, curvature `Ω`, `E = 0`;
* Dirac quark: `D̸² = -(−D² − E)` on spinor ⊗ fundamental, `E = ½ γ^μγ^ν Ω_{μν}`
  (`diracPotential`), justified by the algebraic identity `dirac_operator_sq`, with Euclidean
  gamma matrices assumed only through the Clifford relation `hCliff`.
The weights (statistics) are gluon `+1`, ghosts `-2` (`Γ_gh = -log det`) and each Dirac flavour
`-1` (`Γ_q = -log det D̸ = -½ log det D̸²`), in units of `½ log det` (`oneLoopWeightedA2`).

Named inputs (not derived here):
* `seeleyDeWittA2`: the Gilkey–Seeley–DeWitt formula for the `t⁰` heat-trace coefficient
  of a Laplace-type operator, and the proper-time representation
  `½ log det Δ ⊃ -(1/(32π²)) ∫ a₂ · ∫_{1/Λ²}^{1/μ²} ds/s`;
* the forms of the fluctuation operators listed above and their statistical weights;
* the matching `1/g²(μ) = 1/g₀² − (C/(8π²)) ∫_{1/Λ²}^{1/μ²} ds/s` of the divergent term
  `-(C/(32π²)) F^aF^a ∫ ds/s` to the classical action `F^aF^a/(4g₀²)` (`effectiveInvCouplingSq`).

Derived: the curvature traces; the 4-gamma trace from the Clifford relation; each `a₂`
(gluon `(5/3) T`, ghost `-(1/12) T`, Dirac `(2/3) T`, times `F^aF^a`); the weighted sum
`= (b₀/2) F^aF^a` with `b₀ = (11/3) C_A − (4/3) T_F n_f` for any generators with the stated
normalisations; the SU(3) adjoint generators `(t^a_A)_{bc} = -i f_{abc}` with
`tr(t^a_A t^b_A) = C_A δ^{ab}`, `C_A = 3` from `SU3CasimirOneLoop`; the proper-time integral;
and that the resulting running coupling obeys `dg/d log μ = −b₀ g³/(16π²)`, negative iff `n_f ≤ 16`.

Gamma matrices: the general results assume only the Clifford relation; they are instantiated with
Euclidean gammas `γ_E^k = i γ^k`, `γ_E^4 = γ^0` built from Physlib's `Fermion.Dirac.gamma`, whose
Euclidean Clifford relation is derived from Physlib's `gamma_anticomm`.

Not covered: the derivation of the heat-kernel coefficient itself, the Gaussian path integral and
gauge fixing that produce the fluctuation operators and weights, the representation property of
`t_A` (only its trace normalisation is used), curved space, higher loops and scheme dependence.

Catalogue id: PP-13 (propositions from PP-13.8). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.ParticlePhysics

open Matrix
open scoped Kronecker

/-- **Named analytic input.** The `F²`-relevant part of the Seeley–DeWitt coefficient `a₂`
  (times `16π²`) of a Laplace-type operator `Δ = -D² - E` on a bundle `V` in flat four-dimensional
  space, with curvature `Ω_{μν}`: `tr_V((1/12) Σ Ω_{μν}Ω_{μν} + ½ E²)`. -/
noncomputable def seeleyDeWittA2 {V : Type*} [Fintype V]
    (Ω : Fin 4 → Fin 4 → Matrix V V ℂ) (E : Matrix V V ℂ) : ℂ :=
  1 / 12 * ∑ μ, ∑ ν, trace (Ω μ ν * Ω μ ν) + 1 / 2 * trace (E * E)

/-- Lichnerowicz-type identity: if `γ_μ` satisfy the Clifford relation and commute with the
  covariant derivatives `D_μ`, then `(γ·D)² = D·D + ½ Σ γ_μγ_ν [D_μ, D_ν]`; with `[D_μ, D_ν] = Ω_{μν}`
  this is `-D̸² = -D² - E` with `E = ½ γ^μγ^ν Ω_{μν}`. -/
theorem dirac_operator_sq {R : Type*} [Ring R] [Algebra ℂ R] (g d : Fin 4 → R)
    (hCliff : ∀ μ ν, g μ * g ν + g ν * g μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (hComm : ∀ μ ν, d μ * g ν = g ν * d μ) :
    (∑ μ, g μ * d μ) * (∑ ν, g ν * d ν) =
      ∑ μ, d μ * d μ + (1 / 2 : ℂ) • ∑ μ, ∑ ν, g μ * g ν * (d μ * d ν - d ν * d μ) := by
  have hL : (∑ μ, g μ * d μ) * (∑ ν, g ν * d ν) = ∑ μ, ∑ ν, g μ * g ν * (d μ * d ν) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_assoc, ← mul_assoc (d μ), hComm μ ν, mul_assoc, ← mul_assoc]
  have hSwap : ∑ μ, ∑ ν, g μ * g ν * (d ν * d μ) = ∑ μ, ∑ ν, g ν * g μ * (d μ * d ν) :=
    Finset.sum_comm
  have hDiag : ∑ μ, d μ * d μ =
      (1 / 2 : ℂ) • ∑ μ, ∑ ν, (g μ * g ν + g ν * g μ) * (d μ * d ν) := by
    simp only [hCliff, smul_mul_assoc, one_mul, Finset.smul_sum, smul_smul]
    simp [ite_smul]
  set S1 := ∑ μ, ∑ ν, g μ * g ν * (d μ * d ν)
  set S2 := ∑ μ, ∑ ν, g ν * g μ * (d μ * d ν)
  have hSplit : ∑ μ, ∑ ν, (g μ * g ν + g ν * g μ) * (d μ * d ν) = S1 + S2 := by
    simp only [add_mul, Finset.sum_add_distrib, S1, S2]
  have hDiff : ∑ μ, ∑ ν, g μ * g ν * (d μ * d ν - d ν * d μ) = S1 - S2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, S1]
    rw [hSwap]
  rw [hL, hDiag, hSplit, hDiff, ← smul_add,
    show S1 + S2 + (S1 - S2) = (2 : ℂ) • S1 by rw [two_smul]; abel, smul_smul]
  norm_num

section Background

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The curvature of the background connection in a representation, `Ω_{μν} = -i F^a_{μν} t^a`. -/
noncomputable def gaugeCurvature (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) : Matrix n n ℂ :=
  (-Complex.I) • ∑ a, (F a μ ν : ℂ) • t a

/-- `F^a_{μν} F^a_{μν}`, summed over all indices. -/
def fieldStrengthSq (F : ι → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2

/-- The curvature `1 ⊗ Ω_{μν}` on `C⁴ ⊗ V` (vector or spinor index; flat space). -/
noncomputable def liftedCurvature (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) : Matrix (Fin 4 × n) (Fin 4 × n) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ gaugeCurvature t F μ ν

/-- Model input: the gluon endomorphism in background Feynman gauge, `E_{ρσ} = 2 Ω_{ρσ}`
  (`Σ_{ρσ} e_{ρσ} ⊗ 2Ω_{ρσ}`). -/
noncomputable def gluonPotential (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) :
    Matrix (Fin 4 × n) (Fin 4 × n) ℂ :=
  ∑ ρ, ∑ σ, single ρ σ (1 : ℂ) ⊗ₖ ((2 : ℂ) • gaugeCurvature t F ρ σ)

/-- The Dirac endomorphism `E = ½ Σ γ^μγ^ν ⊗ Ω_{μν}` of `D̸²` (see `dirac_operator_sq`). -/
noncomputable def diracPotential (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) :
    Matrix (Fin 4 × n) (Fin 4 × n) ℂ :=
  ∑ μ, ∑ ν, (γ μ * γ ν) ⊗ₖ ((1 / 2 : ℂ) • gaugeCurvature t F μ ν)

/-- Model input (statistics): the one-loop `a₂` total in units of `½ log det`: gluon `+1`,
  two ghost determinants `-2`, `n_f` Dirac flavours `-1` each. -/
noncomputable def oneLoopWeightedA2 {m : Type*} [Fintype m] [DecidableEq m]
    (tA : ι → Matrix m m ℂ) (tF : ι → Matrix n n ℂ) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : ι → Fin 4 → Fin 4 → ℝ) (nf : ℕ) : ℂ :=
  seeleyDeWittA2 (liftedCurvature tA F) (gluonPotential tA F)
    - 2 * seeleyDeWittA2 (gaugeCurvature tA F) 0
    - nf * seeleyDeWittA2 (liftedCurvature tF F) (diracPotential γ tF F)

/-- `Σ tr(Ω_{μν}Ω_{μν}) = -T F^aF^a` for generators with `tr(t^a t^b) = T δ^{ab}`. -/
theorem sum_trace_gaugeCurvature_sq (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ)
    (T : ℝ) (hNorm : ∀ a b, trace (t a * t b) = (T : ℂ) * if a = b then 1 else 0) :
    ∑ μ, ∑ ν, trace (gaugeCurvature t F μ ν * gaugeCurvature t F μ ν) =
      -(T : ℂ) * fieldStrengthSq F := by
  have hTerm : ∀ μ ν, trace (gaugeCurvature t F μ ν * gaugeCurvature t F μ ν) =
      -(T : ℂ) * ∑ a, (F a μ ν : ℂ) ^ 2 := by
    intro μ ν
    simp only [gaugeCurvature, smul_mul_smul_comm, Finset.sum_mul_sum, trace_smul, trace_sum,
      hNorm, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [hTerm, fieldStrengthSq, ← Finset.mul_sum]
  push_cast
  congr 1
  conv_rhs => rw [Finset.sum_comm]; enter [2, μ]; rw [Finset.sum_comm]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private lemma gaugeCurvature_swap (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) (μ ν : Fin 4) :
    gaugeCurvature t F ν μ = -gaugeCurvature t F μ ν := by
  simp only [gaugeCurvature]
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hAnti, Complex.ofReal_neg, neg_smul]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
private lemma gaugeCurvature_diag (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) (μ : Fin 4) :
    gaugeCurvature t F μ μ = 0 := by
  have h := gaugeCurvature_swap t F hAnti μ μ
  have h2 : (2 : ℂ) • gaugeCurvature t F μ μ = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; rw [neg_add_cancel]
  simpa using h2

private lemma trace_lifted_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    trace (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B)) =
      4 * trace (A * B) := by
  rw [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, trace_one, Fintype.card_fin]
  norm_num

private lemma trace_single_mul_single (ρ σ ρ' σ' : Fin 4) :
    trace (single ρ σ (1 : ℂ) * single ρ' σ' (1 : ℂ)) =
      (if σ = ρ' then 1 else 0) * (if σ' = ρ then 1 else 0) := by
  by_cases hσ : σ = ρ'
  · subst hσ
    rw [single_mul_single_same]
    by_cases hρ : σ' = ρ
    · subst hρ; simp [trace_single_eq_same]
    · simp [trace_single_eq_of_ne _ _ _ (Ne.symm hρ), hρ]
  · rw [single_mul_single_of_ne (h := hσ)]; simp [hσ]

/-- Collapse of the Kronecker deltas over four vector indices (brute force over `Fin 4`). -/
private lemma collapse_swap (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (if d = a then (1 : ℂ) else 0) * (if b = c then 1 else 0) *
      P c d a b = ∑ a, ∑ b, P a b b a := by
  simp [Fin.sum_univ_four]
  ring

/-- Gluon: `a₂ = (5/3) T_A F^aF^a` (`-1/3` diamagnetic plus `2` paramagnetic). -/
theorem gluon_seeleyDeWittA2 (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) (T : ℝ)
    (hNorm : ∀ a b, trace (t a * t b) = (T : ℂ) * if a = b then 1 else 0)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) :
    seeleyDeWittA2 (liftedCurvature t F) (gluonPotential t F) = 5 / 3 * T * fieldStrengthSq F := by
  have hSq := sum_trace_gaugeCurvature_sq t F T hNorm
  have hE : trace (gluonPotential t F * gluonPotential t F) =
      -4 * ∑ ρ, ∑ σ, trace (gaugeCurvature t F ρ σ * gaugeCurvature t F ρ σ) := by
    simp only [gluonPotential, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, trace_sum,
      trace_kronecker, trace_single_mul_single]
    refine (collapse_swap (fun c d a b =>
      trace ((2 : ℂ) • gaugeCurvature t F c d * (2 : ℂ) • gaugeCurvature t F a b))).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gaugeCurvature_swap t F hAnti a b, smul_mul_smul_comm, trace_smul, Matrix.mul_neg,
      trace_neg, smul_eq_mul]
    ring
  simp only [seeleyDeWittA2, liftedCurvature, trace_lifted_mul, hE, ← Finset.mul_sum, hSq]
  ring

/-- Ghost (adjoint scalar): `a₂ = -(T/12) F^aF^a`. -/
theorem ghost_seeleyDeWittA2 (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) (T : ℝ)
    (hNorm : ∀ a b, trace (t a * t b) = (T : ℂ) * if a = b then 1 else 0) :
    seeleyDeWittA2 (gaugeCurvature t F) 0 = -(T / 12) * fieldStrengthSq F := by
  simp only [seeleyDeWittA2, sum_trace_gaugeCurvature_sq t F T hNorm, Matrix.mul_zero, trace_zero]
  ring

private lemma trace_gamma_two (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (μ ν : Fin 4) : trace (γ μ * γ ν) = 4 * if μ = ν then 1 else 0 := by
  have h := congrArg trace (hCliff μ ν)
  rw [trace_add, trace_mul_comm (γ ν), trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h
  push_cast at h
  linear_combination h / 2

/-- `tr(γ_μγ_νγ_ργ_σ) = 4(δ_{μν}δ_{ρσ} - δ_{μρ}δ_{νσ} + δ_{μσ}δ_{νρ})`, from the Clifford relation alone. -/
theorem trace_gamma_four (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (μ ν ρ σ : Fin 4) :
    trace (γ μ * γ ν * (γ ρ * γ σ)) =
      4 * ((if μ = ν then 1 else 0) * (if ρ = σ then 1 else 0)
        - (if μ = ρ then 1 else 0) * (if ν = σ then 1 else 0)
        + (if μ = σ then 1 else 0) * (if ν = ρ then 1 else 0)) := by
  have hSwap : ∀ α β, γ α * γ β = (2 * if α = β then (1 : ℂ) else 0) • 1 - γ β * γ α :=
    fun α β => eq_sub_of_add_eq (hCliff α β)
  have e1 : γ μ * γ ν * (γ ρ * γ σ) =
      (2 * if μ = ν then (1 : ℂ) else 0) • (γ ρ * γ σ) - γ ν * (γ μ * γ ρ) * γ σ := by
    rw [hSwap μ ν, sub_mul, smul_mul_assoc, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have e2 : γ ν * (γ μ * γ ρ) * γ σ =
      (2 * if μ = ρ then (1 : ℂ) else 0) • (γ ν * γ σ) - γ ν * γ ρ * (γ μ * γ σ) := by
    rw [hSwap μ ρ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e3 : γ ν * γ ρ * (γ μ * γ σ) =
      (2 * if μ = σ then (1 : ℂ) else 0) • (γ ν * γ ρ) - γ ν * γ ρ * γ σ * γ μ := by
    rw [hSwap μ σ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hCyc : trace (γ ν * γ ρ * γ σ * γ μ) = trace (γ μ * γ ν * (γ ρ * γ σ)) := by
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hT := congrArg trace e1
  rw [e2, e3, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, hCyc,
    trace_gamma_two γ hCliff, trace_gamma_two γ hCliff, trace_gamma_two γ hCliff,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at hT
  linear_combination hT / 2

private lemma collapse_dirac (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, 4 * ((if c = d then (1 : ℂ) else 0) * (if a = b then 1 else 0)
        - (if c = a then 1 else 0) * (if d = b then 1 else 0)
        + (if c = b then 1 else 0) * (if d = a then 1 else 0)) * P c d a b =
      4 * (∑ c, ∑ a, P c c a a - ∑ c, ∑ d, P c d c d + ∑ c, ∑ d, P c d d c) := by
  simp [Fin.sum_univ_four]
  ring

/-- Dirac fermion (squared Dirac operator): `a₂ = (2/3) T F^aF^a`. -/
theorem dirac_seeleyDeWittA2 (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) (T : ℝ)
    (hNorm : ∀ a b, trace (t a * t b) = (T : ℂ) * if a = b then 1 else 0)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) :
    seeleyDeWittA2 (liftedCurvature t F) (diracPotential γ t F) =
      2 / 3 * T * fieldStrengthSq F := by
  have hSq := sum_trace_gaugeCurvature_sq t F T hNorm
  have hE : trace (diracPotential γ t F * diracPotential γ t F) =
      -2 * ∑ ρ, ∑ σ, trace (gaugeCurvature t F ρ σ * gaugeCurvature t F ρ σ) := by
    simp only [diracPotential, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, trace_sum,
      trace_kronecker, trace_gamma_four γ hCliff]
    refine (collapse_dirac (fun c d a b =>
      trace ((1 / 2 : ℂ) • gaugeCurvature t F c d * (1 / 2 : ℂ) • gaugeCurvature t F a b))).trans ?_
    simp only [gaugeCurvature_diag t F hAnti, smul_zero, Matrix.zero_mul, trace_zero,
      Finset.sum_const_zero, zero_sub]
    have hPair : ∀ c d, trace ((1 / 2 : ℂ) • gaugeCurvature t F c d *
        (1 / 2 : ℂ) • gaugeCurvature t F d c) =
          -(1 / 4) * trace (gaugeCurvature t F c d * gaugeCurvature t F c d) := by
      intro c d
      rw [gaugeCurvature_swap t F hAnti c d, smul_mul_smul_comm, trace_smul, Matrix.mul_neg,
        trace_neg, smul_eq_mul]
      ring
    have hSame : ∀ c d, trace ((1 / 2 : ℂ) • gaugeCurvature t F c d *
        (1 / 2 : ℂ) • gaugeCurvature t F c d) =
          1 / 4 * trace (gaugeCurvature t F c d * gaugeCurvature t F c d) := by
      intro c d
      rw [smul_mul_smul_comm, trace_smul, smul_eq_mul]
      ring
    simp only [hPair, hSame, ← Finset.mul_sum]
    ring
  simp only [seeleyDeWittA2, liftedCurvature, trace_lifted_mul, hE, ← Finset.mul_sum, hSq]
  ring

/-- The weighted one-loop total is `(b₀/2) F^aF^a` with `b₀ = (11/3) C_A - (4/3) T_F n_f`: the
  loop factors `11/3` and `4/3` of `oneLoopCoeff` are derived here from the heat kernel. -/
theorem oneLoopWeightedA2_eq {m : Type*} [Fintype m] [DecidableEq m]
    (tA : ι → Matrix m m ℂ) (tF : ι → Matrix n n ℂ) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : ι → Fin 4 → Fin 4 → ℝ) (nf : ℕ) (casimirAdj indexFund : ℝ)
    (hAdj : ∀ a b, trace (tA a * tA b) = (casimirAdj : ℂ) * if a = b then 1 else 0)
    (hFund : ∀ a b, trace (tF a * tF b) = (indexFund : ℂ) * if a = b then 1 else 0)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) :
    oneLoopWeightedA2 tA tF γ F nf =
      ((oneLoopCoeff casimirAdj indexFund nf / 2 : ℝ) : ℂ) * fieldStrengthSq F := by
  rw [oneLoopWeightedA2, gluon_seeleyDeWittA2 tA F casimirAdj hAdj hAnti,
    ghost_seeleyDeWittA2 tA F casimirAdj hAdj,
    dirac_seeleyDeWittA2 γ hCliff tF F indexFund hFund hAnti, oneLoopCoeff]
  push_cast
  ring

end Background

/-- The SU(3) adjoint generators `(t^a_A)_{bc} = -i f_{abc}`. -/
noncomputable def su3AdjGen (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun b c => -Complex.I * su3StructureConst a b c

/-- The structure constants are antisymmetric in their last two indices. -/
theorem su3StructureConst_swap_last (a b c : Fin 8) :
    su3StructureConst a c b = -su3StructureConst a b c := by
  simp only [su3StructureConst, Matrix.sub_mul, trace_sub]
  have h1 : trace (su3Gen a * su3Gen c * su3Gen b) = trace (su3Gen b * su3Gen a * su3Gen c) := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  have h2 : trace (su3Gen c * su3Gen a * su3Gen b) = trace (su3Gen a * su3Gen b * su3Gen c) := by
    rw [Matrix.mul_assoc, trace_mul_comm]
  rw [h1, h2]
  ring

/-- `tr(t^a_A t^b_A) = C_A δ^{ab}` with the derived `C_A`. -/
theorem trace_su3AdjGen_mul (a b : Fin 8) :
    trace (su3AdjGen a * su3AdjGen b) = (su3AdjointCasimir : ℂ) * if a = b then 1 else 0 := by
  have hTerm : ∀ c d, -Complex.I * su3StructureConst a c d * (-Complex.I * su3StructureConst b d c)
      = su3StructureConst a c d * su3StructureConst b c d := by
    intro c d
    rw [su3StructureConst_swap_last b c d]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, su3AdjGen, of_apply, hTerm]
  rw [su3_adjoint_casimir, su3AdjointCasimir_eq]
  push_cast
  ring

/-- `tr(T_a T_b) = T_F δ_{ab}` with the derived `T_F`. -/
theorem trace_su3Gen_mul_index (a b : Fin 8) :
    trace (su3Gen a * su3Gen b) = (su3FundamentalIndex : ℂ) * if a = b then 1 else 0 := by
  rw [trace_su3Gen_mul, su3FundamentalIndex_eq]
  split_ifs <;> push_cast <;> ring

/-- SU(3): the heat-kernel total is `((11 - 2n_f/3)/2) F^aF^a` for every background. -/
theorem su3_oneLoopWeightedA2 (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (F : Fin 8 → Fin 4 → Fin 4 → ℝ) (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) (nf : ℕ) :
    oneLoopWeightedA2 su3AdjGen su3Gen γ F nf =
      (((11 - 2 * nf / 3) / 2 : ℝ) : ℂ) * fieldStrengthSq F := by
  rw [oneLoopWeightedA2_eq su3AdjGen su3Gen γ F nf su3AdjointCasimir su3FundamentalIndex
    trace_su3AdjGen_mul trace_su3Gen_mul_index hCliff hAnti, su3_oneLoopCoeff]

/-- The proper-time integral between the cut-offs: `∫_{1/Λ²}^{1/μ²} ds/s = log(Λ²/μ²)`. -/
theorem properTime_log (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : 0 < Λ) :
    ∫ s in (1 / Λ ^ 2)..(1 / μ ^ 2), s⁻¹ = Real.log (Λ ^ 2 / μ ^ 2) := by
  rw [integral_inv_of_pos (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Model input (matching): the effective inverse coupling squared at scale `μ`,
  `1/g₀² - (C/(8π²)) ∫_{1/Λ²}^{1/μ²} ds/s`, where `C F^aF^a` is the weighted one-loop `a₂`. -/
noncomputable def effectiveInvCouplingSq (g₀ Λ C μ : ℝ) : ℝ :=
  1 / g₀ ^ 2 - C / (8 * Real.pi ^ 2) * ∫ s in (1 / Λ ^ 2)..(1 / μ ^ 2), s⁻¹

/-- The running coupling as a function of `t = log μ`. -/
noncomputable def runningCoupling (g₀ Λ C t : ℝ) : ℝ :=
  effectiveInvCouplingSq g₀ Λ C (Real.exp t) ^ (-(1 / 2 : ℝ))

/-- The running coupling obeys `dg/dt = -2C g³/(16π²)`. -/
theorem runningCoupling_hasDerivAt (g₀ Λ C t : ℝ) (hScale : 0 < Λ)
    (hPos : 0 < effectiveInvCouplingSq g₀ Λ C (Real.exp t)) :
    HasDerivAt (runningCoupling g₀ Λ C)
      (-(2 * C) * runningCoupling g₀ Λ C t ^ 3 / (16 * Real.pi ^ 2)) t := by
  have hLin : ∀ s, effectiveInvCouplingSq g₀ Λ C (Real.exp s) =
      (1 / g₀ ^ 2 - C / (8 * Real.pi ^ 2) * (2 * Real.log Λ)) + C / (4 * Real.pi ^ 2) * s := by
    intro s
    rw [effectiveInvCouplingSq, properTime_log _ _ (Real.exp_pos s) hScale,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    field_simp
    ring
  have hU : HasDerivAt (fun s => effectiveInvCouplingSq g₀ Λ C (Real.exp s))
      (C / (4 * Real.pi ^ 2)) t := by
    simp_rw [hLin]
    simpa using ((hasDerivAt_id t).const_mul (C / (4 * Real.pi ^ 2))).const_add
      (1 / g₀ ^ 2 - C / (8 * Real.pi ^ 2) * (2 * Real.log Λ))
  have hR := hU.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hPos.ne')
  unfold runningCoupling
  convert hR using 1
  have hPow : (effectiveInvCouplingSq g₀ Λ C (Real.exp t) ^ (-(1 / 2 : ℝ))) ^ 3 =
      effectiveInvCouplingSq g₀ Λ C (Real.exp t) ^ (-(1 / 2 : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPos.le]
    norm_num
  rw [hPow]
  field_simp
  ring

/-- Asymptotic freedom from the heat kernel: for SU(3) with `n_f` flavours, if `C` is the
  coefficient of the weighted one-loop `a₂` in some nonzero background, the running coupling obeys
  `dg/d log μ = β(g) = -(11 - 2n_f/3) g³/(16π²)`, and `β(g) < 0` iff `n_f ≤ 16`. -/
theorem su3_heatKernel_asymptotic_freedom (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (nf : ℕ) (C : ℝ)
    (hCoeff : ∃ F : Fin 8 → Fin 4 → Fin 4 → ℝ, (∀ a μ ν, F a ν μ = -F a μ ν) ∧
      fieldStrengthSq F ≠ 0 ∧ oneLoopWeightedA2 su3AdjGen su3Gen γ F nf = (C : ℂ) * fieldStrengthSq F)
    (g₀ Λ t : ℝ) (hScale : 0 < Λ) (hPos : 0 < effectiveInvCouplingSq g₀ Λ C (Real.exp t)) :
    HasDerivAt (runningCoupling g₀ Λ C)
        (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf (runningCoupling g₀ Λ C t)) t ∧
      (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf (runningCoupling g₀ Λ C t) < 0 ↔
        nf ≤ 16) := by
  obtain ⟨F, hAnti, hNonzero, hWeighted⟩ := hCoeff
  rw [su3_oneLoopWeightedA2 γ hCliff F hAnti nf] at hWeighted
  have hC : C = (11 - 2 * nf / 3) / 2 := by
    have hNe : ((fieldStrengthSq F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNonzero
    have h := mul_right_cancel₀ hNe hWeighted
    exact_mod_cast h.symm
  have hCoupling : 0 < runningCoupling g₀ Λ C t := Real.rpow_pos_of_pos hPos _
  refine ⟨?_, su3_asymptotic_freedom nf _ hCoupling⟩
  convert runningCoupling_hasDerivAt g₀ Λ C t hScale hPos using 1
  rw [oneLoopBeta, su3_oneLoopCoeff, hC]
  ring

/-! ## Euclidean gamma matrices from Physlib's Dirac gamma matrices -/

/-- Wick rotation of the index: Euclidean `1, 2, 3 ↦` Physlib's spatial `1, 2, 3`, Euclidean
  `4 ↦` time. -/
def euclidIndex : Fin 4 → Fin 1 ⊕ Fin 3 := ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0]

/-- Factor of the Wick rotation: `i` for the spatial indices, `1` for the time index. -/
noncomputable def euclidFactor : Fin 4 → ℂ := ![Complex.I, Complex.I, Complex.I, 1]

/-- Euclidean gamma endomorphisms `γ_E^k = i γ^k`, `γ_E^4 = γ^0`, built from Physlib's
  `Fermion.Dirac.gamma` (signature `(+,-,-,-)`). -/
noncomputable def physlibEuclidGammaEnd (μ : Fin 4) : Module.End ℂ Fermion.Dirac :=
  euclidFactor μ • Fermion.Dirac.gamma (euclidIndex μ)

/-- The Euclidean gamma matrices: Physlib's endomorphisms in its chiral basis. -/
noncomputable def physlibEuclidGamma (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrixAlgEquiv Fermion.Dirac.chiralBasis (physlibEuclidGammaEnd μ)

/-- Euclidean Clifford relation `{γ_E^μ, γ_E^ν} = 2δ^{μν}`, from Physlib's `gamma_anticomm`. -/
theorem physlibEuclidGammaEnd_anticomm (μ ν : Fin 4) :
    physlibEuclidGammaEnd μ * physlibEuclidGammaEnd ν +
        physlibEuclidGammaEnd ν * physlibEuclidGammaEnd μ =
      (2 * if μ = ν then (1 : ℂ) else 0) • 1 := by
  simp only [physlibEuclidGammaEnd, smul_mul_smul_comm, mul_comm (euclidFactor ν), ← smul_add,
    Fermion.Dirac.gamma_anticomm, smul_smul]
  congr 1
  fin_cases μ <;> fin_cases ν <;>
    simp [euclidFactor, euclidIndex, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i,
      minkowskiMatrix.off_diag_zero]

/-- The Euclidean Clifford relation for the matrices. -/
theorem physlibEuclidGamma_anticomm (μ ν : Fin 4) :
    physlibEuclidGamma μ * physlibEuclidGamma ν + physlibEuclidGamma ν * physlibEuclidGamma μ =
      (2 * if μ = ν then (1 : ℂ) else 0) • 1 := by
  simp only [physlibEuclidGamma, ← map_mul, ← map_add, physlibEuclidGammaEnd_anticomm, map_smul,
    map_one]

/-- `dirac_operator_sq` for Physlib's Euclidean gamma endomorphisms. -/
theorem physlib_dirac_operator_sq (d : Fin 4 → Module.End ℂ Fermion.Dirac)
    (hComm : ∀ μ ν, d μ * physlibEuclidGammaEnd ν = physlibEuclidGammaEnd ν * d μ) :
    (∑ μ, physlibEuclidGammaEnd μ * d μ) * (∑ ν, physlibEuclidGammaEnd ν * d ν) =
      ∑ μ, d μ * d μ + (1 / 2 : ℂ) • ∑ μ, ∑ ν,
        physlibEuclidGammaEnd μ * physlibEuclidGammaEnd ν * (d μ * d ν - d ν * d μ) :=
  dirac_operator_sq physlibEuclidGammaEnd d physlibEuclidGammaEnd_anticomm hComm

/-- The four-gamma trace for Physlib's Euclidean gamma matrices. -/
theorem trace_physlibEuclidGamma_four (μ ν ρ σ : Fin 4) :
    trace (physlibEuclidGamma μ * physlibEuclidGamma ν *
        (physlibEuclidGamma ρ * physlibEuclidGamma σ)) =
      4 * ((if μ = ν then 1 else 0) * (if ρ = σ then 1 else 0)
        - (if μ = ρ then 1 else 0) * (if ν = σ then 1 else 0)
        + (if μ = σ then 1 else 0) * (if ν = ρ then 1 else 0)) :=
  trace_gamma_four physlibEuclidGamma physlibEuclidGamma_anticomm μ ν ρ σ

/-- Dirac `a₂ = (2/3) T F^aF^a` with Physlib's Euclidean gamma matrices. -/
theorem physlib_dirac_seeleyDeWittA2 {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) (T : ℝ)
    (hNorm : ∀ a b, trace (t a * t b) = (T : ℂ) * if a = b then 1 else 0)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) :
    seeleyDeWittA2 (liftedCurvature t F) (diracPotential physlibEuclidGamma t F) =
      2 / 3 * T * fieldStrengthSq F :=
  dirac_seeleyDeWittA2 physlibEuclidGamma physlibEuclidGamma_anticomm t F T hNorm hAnti

/-- Asymptotic freedom from the heat kernel with Physlib's gamma matrices (no Clifford
  hypothesis): with `C` read off from the weighted `a₂` in a nonzero background, the SU(3) running
  coupling obeys `dg/d log μ = β(g)`, and `β(g) < 0` iff `n_f ≤ 16`. -/
theorem su3_heatKernel_asymptotic_freedom_physlib (nf : ℕ) (C : ℝ)
    (hCoeff : ∃ F : Fin 8 → Fin 4 → Fin 4 → ℝ, (∀ a μ ν, F a ν μ = -F a μ ν) ∧
      fieldStrengthSq F ≠ 0 ∧
      oneLoopWeightedA2 su3AdjGen su3Gen physlibEuclidGamma F nf = (C : ℂ) * fieldStrengthSq F)
    (g₀ Λ t : ℝ) (hScale : 0 < Λ) (hPos : 0 < effectiveInvCouplingSq g₀ Λ C (Real.exp t)) :
    HasDerivAt (runningCoupling g₀ Λ C)
        (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf (runningCoupling g₀ Λ C t)) t ∧
      (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf (runningCoupling g₀ Λ C t) < 0 ↔
        nf ≤ 16) :=
  su3_heatKernel_asymptotic_freedom physlibEuclidGamma physlibEuclidGamma_anticomm nf C hCoeff g₀ Λ t
    hScale hPos

end Coelestis.ParticlePhysics
