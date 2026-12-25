import Coelestis.ParticlePhysics.SU3CasimirOneLoop
import Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel
import Coelestis.ParticlePhysics.YangMillsConstantBackground
import Coelestis.ParticlePhysics.YangMillsRegularizedLimit
import Coelestis.ParticlePhysics.YangMillsSectorNormalForm
import Coelestis.ParticlePhysics.YangMillsModeGaussian
import Coelestis.ParticlePhysics.YangMillsRotationCovariance
import Coelestis.ParticlePhysics.YangMillsCutoffComparison

/-!
# Asymptotic freedom of SU(3): assembly of the PP-13 modules

Theory: the one-loop beta function of SU(3) Yang–Mills theory with `n_f` Dirac flavours,
`β(g) = -(11 - 2n_f/3) g³/(16π²)`, negative exactly when `n_f ≤ 16`.

Components.
* `SU3CasimirOneLoop`: the Lie-algebra data `T_F = 1/2`, `C_A = 3`, `C_F = 4/3` from the
  Gell-Mann matrices.
* `YangMillsOneLoopHeatKernel`: the weighted Seeley–DeWitt sum over gluon, ghost and quark
  operators gives `b₀ = (11/3) C_A - (4/3) T_F n_f`, and the proper-time running coupling obeys
  `dg/dt = β(g)`. The derived headline of PP-13 is `su3_heatKernel_asymptotic_freedom_physlib`
  there: with `C` read off from the weighted `a₂`, the heat-kernel running coupling has derivative
  `oneLoopBeta`, which is negative iff `n_f ≤ 16`.
* `YangMillsConstantBackground`: in a covariantly constant background the inputs of the
  heat-kernel module are derived: the fluctuation operator from the second variation, the
  coefficient `seeleyDeWittA2` from the Landau spectrum, the proper-time logarithm (Frullani),
  and the boson, Grassmann and Dirac determinant weights from finite-dimensional integrals.
* `YangMillsRegularizedLimit`: the proper-time-regularised mode sum on a growing torus converges
  to the continuum action, whose `log Λ` coefficient is `-a₂/(16π²)`; every covariantly constant
  background reduces unitarily to Cartan sectors with the same `a₂`; the matching definition is
  equivalent to `μ dg/dμ = β(g)`; the regularised action is the sum over torus modes of the
  per-mode weights `-½ ∫ ds/s e^{-sλ}`.
* `YangMillsSectorNormalForm`: every sector's field strength is orthogonally conjugate to the
  two-plane form, so the spectral coefficient covers every covariantly constant background.
* `YangMillsModeGaussian`: the sector heat trace, built from the rotation invariants of the
  field, is unchanged by orthogonal rotations for every proper time and equals the two-plane heat
  trace of the normal form; for every finite truncation with positive eigenvalues the Gaussian
  integral is the product of the per-mode weights; the matching condition defines the unique
  solution of the β-function equation with `g(Λ) = g₀`.

Setting: flat Euclidean four dimensions, natural units. Not covered: unitary equivalence of the
continuum Laplacians under frame rotations (rotation invariance is proved for the heat trace at
every proper time), Gaussian truncations containing non-positive (Nielsen–Olesen) modes, the
infinite-dimensional Gaussian integral other than as the limit over truncations, the running
coupling beyond the Landau pole, and the Landau plane at non-quantised torus sizes.

* `YangMillsRotationCovariance`: the Fock–Schwinger gauge and the covariant Laplacian; a frame
  rotation intertwines `−D² − e` on a `C² ∩ L²` core (not an operator equivalence, and not
  linked to the heat trace).
* `YangMillsCutoffComparison`: explicit finite-cut-off error bounds, the comparison with a sharp
  eigenvalue cut-off, and the Nielsen–Olesen modes with the `+i0` prescription.

Proposition wrappers. The namespace `Coelestis.ParticlePhysics.AsymptoticFreedom` at the end of
this file re-exposes, one theorem per catalogue proposition PP-13.2–PP-13.47, the results of the
component modules with their hypotheses unchanged (each docstring names the proposition and the
component theorem). PP-13.17 and PP-13.39 are `su3_oneLoop_assembly` and
`su3_running_coupling_assembly` above. The headline is PP-13.12. PP-13.7 and PP-13.17 concern
`oneLoopBeta`, whose loop factors are definitional; PP-13.28 holds by construction.

Catalogue id: PP-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Filter Topology Matrix

/-- **PP-13, spectral `a₂` and the sign of `β`.** For an abelian constant background the spectral
  heat-trace coefficient is the Seeley–DeWitt `a₂`; separately, the SU(3) one-loop beta function
  is negative for `g > 0` exactly when `n_f ≤ 16`. The second conjunct is about `oneLoopBeta`,
  whose coefficients `11/3` and `4/3` are typed into `oneLoopCoeff`; it is not derived from the
  first. The derived statement is `su3_heatKernel_asymptotic_freedom_physlib`. -/
theorem su3_oneLoop_assembly {k : ℕ} (b e : Fin k → ℝ) (nf : ℕ) (g : ℝ) (hCoupling : 0 < g) :
    Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s - k
        - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (seeleyDeWittA2 (planeCurvature b) (diagonal fun j => (e j : ℂ)))) ∧
    (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf g < 0 ↔ nf ≤ 16) :=
  ⟨constantBackground_heatKernel_coefficient b e, su3_asymptotic_freedom nf g hCoupling⟩

/-- The weighted Seeley–DeWitt sum with Physlib's gamma matrices for SU(3):
  `Σ_i w_i a₂(Δ_i) = ((11 - 2n_f/3)/2) F^a_{μν}F^a_{μν}`, and the coefficient `11 - 2n_f/3`
  is positive exactly when `n_f ≤ 16`. -/
theorem su3_weightedA2_assembly (F : Fin 8 → Fin 4 → Fin 4 → ℝ)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) (nf : ℕ) :
    oneLoopWeightedA2 su3AdjGen su3Gen physlibEuclidGamma F nf =
      (((11 - 2 * nf / 3) / 2 : ℝ) : ℂ) * fieldStrengthSq F ∧
    (0 < oneLoopCoeff su3AdjointCasimir su3FundamentalIndex nf ↔ nf ≤ 16) := by
  refine ⟨su3_oneLoopWeightedA2 physlibEuclidGamma physlibEuclidGamma_anticomm F hAnti nf, ?_⟩
  rw [su3_oneLoopCoeff]
  constructor
  · intro hPos
    by_contra hNot
    have hBig : (17 : ℝ) ≤ nf := by exact_mod_cast Nat.lt_of_not_le hNot
    linarith
  · intro hLe
    have hSmall : (nf : ℝ) ≤ 16 := by exact_mod_cast hLe
    linarith

/-- **PP-13 continuum headline.** The regularised mode-sum action converges to the continuum
  action as the torus grows, and the continuum action's `log Λ` coefficient is the spectral `a₂`. -/
theorem su3_regularized_limit_assembly {k : ℕ} (b e : Fin k → ℝ) {Λ μ : ℝ} (hΛ : 0 < Λ)
    (hμ : 0 < μ) :
    Tendsto (fun L => modeAction b e L Λ μ) atTop (𝓝 (continuumAction b e Λ μ)) ∧
    HasDerivAt (fun Λ' => continuumAction b e Λ' μ)
      (-constantBackgroundHeatTrace b e (1 / Λ ^ 2) / Λ) Λ ∧
    Tendsto (fun Λ : ℝ => 16 * Real.pi ^ 2 * (-constantBackgroundHeatTrace b e (1 / Λ ^ 2)) +
        k * Λ ^ 4 + Λ ^ 2 * ∑ j, e j) atTop (𝓝 (-∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2))) :=
  ⟨modeAction_tendsto b e hΛ hμ, continuumAction_hasDerivAt b e hΛ hμ,
    continuumAction_log_coefficient b e⟩

/-- **PP-13, general covariantly constant background.** For every background with antisymmetric,
  skew-Hermitian, pairwise commuting curvature and a commuting Hermitian `E`, real two-plane data
  exist whose spectral heat-trace coefficient is `seeleyDeWittA2 Ω E`. -/
theorem su3_general_background_assembly {k : ℕ}
    (Ω : Fin 4 → Fin 4 → Matrix (Fin k) (Fin k) ℂ) (E : Matrix (Fin k) (Fin k) ℂ)
    (hAntiΩ : ∀ μ ν, Ω ν μ = -Ω μ ν) (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν)
    (hEHerm : E.IsHermitian) (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ))
    (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ b c e : Fin k → ℝ,
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
          - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (seeleyDeWittA2 Ω E)) :=
  covariantlyConstant_heatKernel_coefficient Ω E hAntiΩ hSkew hEHerm hComm hCommE

/-- **PP-13, mode sum.** The regularised action is the sum over torus modes of the per-mode
  proper-time weights. -/
theorem su3_mode_sum_assembly {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    HasSum (fun x : ℕ × ℤ × ℤ =>
        ∑ j, b j / (2 * Real.pi * L ^ 2) *
          modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      (modeAction b e L Λ μ) :=
  modeAction_eq_sum_modeWeights b e hb hL hΛ hμ

/-- **PP-13, rotation.** The heat trace of every abelian sector is unchanged by orthogonal
  rotations of the field, for every proper time, and equals the two-plane heat trace of its
  normal form. -/
theorem su3_sector_rotation_assembly (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    (∀ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 → ∀ s, sectorHeatTrace (Qᵀ * M * Q) e s =
      sectorHeatTrace M e s) ∧
    ∃ b c : ℝ, ∀ s, sectorHeatTrace M e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) :=
  ⟨fun Q hQQ s => sectorHeatTrace_rotation M Q hQQ e s, sectorHeatTrace_eq_normalForm M hAnti e⟩

/-- **PP-13, finite Gaussian.** For a positive-definite operator on finitely many modes, `-log` of
  the normalised Gaussian integral is `Σ ½ log λᵢ`, and the per-mode proper-time weights sum to it
  once the cut-offs are removed. -/
theorem su3_gaussian_truncation_assembly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) =
      ∑ i, 1 / 2 * Real.log (hA.1.eigenvalues i) ∧
    Tendsto (fun p : ℝ × ℝ =>
        ∑ i, (modeWeight (hA.1.eigenvalues i) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)))) :=
  ⟨gaussian_neg_log_eq_sum_eigenvalues A hA, truncated_modeWeights_gaussian_posDef A hA⟩

/-- **PP-13, the running coupling is forced.** On `μ > a` below the Landau pole, every positive
  solution of `μ dg/dμ = -b₀ g³/(16π²)` with `g(Λ) = g₀` is the explicit matching coupling. -/
theorem su3_running_coupling_assembly (g g' : ℝ → ℝ) (g₀ Λ b₀ a : ℝ) (hg₀ : 0 < g₀)
    (ha : 0 ≤ a) (haΛ : a < Λ)
    (hBracket : ∀ μ, a < μ → 0 < 1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (μ / Λ))
    (hPos : ∀ μ, a < μ → 0 < g μ) (hDeriv : ∀ μ, a < μ → HasDerivAt g (g' μ) μ)
    (hBeta : ∀ μ, a < μ → μ * g' μ = -b₀ * g μ ^ 3 / (16 * Real.pi ^ 2))
    (hInit : g Λ = g₀) : ∀ μ, a < μ → g μ = oneLoopRunning g₀ Λ b₀ μ := by
  have hΛ : 0 < Λ := lt_of_le_of_lt ha haΛ
  have hSol := oneLoopRunning_solves g₀ Λ b₀ hg₀ hΛ
  refine beta_solution_unique g (oneLoopRunning g₀ Λ b₀) g'
    (fun μ => -b₀ * oneLoopRunning g₀ Λ b₀ μ ^ 3 / (16 * Real.pi ^ 2) / μ) Λ b₀ a ha haΛ hPos
    (fun μ hμ => Real.rpow_pos_of_pos (hBracket μ hμ) _) hDeriv
    (fun μ hμ => hSol.2 μ (lt_of_le_of_lt ha hμ) (hBracket μ hμ)) hBeta
    (fun μ hμ => ?_) (by rw [hInit, hSol.1])
  have hμ0 : 0 < μ := lt_of_le_of_lt ha hμ
  field_simp

end Coelestis.ParticlePhysics

namespace Coelestis.ParticlePhysics.AsymptoticFreedom

section
open Matrix SULieAlgebra

/-- PP-13.2: SU(3) fundamental generators T_a = λ_a/2 satisfy tr(T_a T_b) = δ_ab/2 (T_F = 1/2)

Re-exposes `Coelestis.ParticlePhysics.trace_su3Gen_mul` (`Coelestis.ParticlePhysics.SU3CasimirOneLoop`) with its hypotheses unchanged. -/
theorem trace_su3Gen_mul (a b : Fin 8) :
    trace (su3Gen a * su3Gen b) = if a = b then 1 / 2 else 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.trace_su3Gen_mul (a := a) (b := b) <;> assumption

end

section
open Matrix SULieAlgebra

/-- PP-13.3: SU(3) completeness (Fierz) relation of the fundamental generators

Re-exposes `Coelestis.ParticlePhysics.su3Gen_fierz` (`Coelestis.ParticlePhysics.SU3CasimirOneLoop`) with its hypotheses unchanged. -/
theorem su3Gen_fierz (i j k l : Fin 3) :
    ∑ c, su3Gen c i j * su3Gen c k l =
      1 / 2 * ((if i = l ∧ j = k then 1 else 0) - 1 / 3 * (if i = j ∧ k = l then 1 else 0)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.su3Gen_fierz (i := i) (j := j) (k := k) (l := l) <;> assumption

end

section
open Matrix SULieAlgebra

/-- PP-13.4: SU(3) fundamental Casimir Σ_a T_a T_a = (4/3) I

Re-exposes `Coelestis.ParticlePhysics.su3_fundamental_casimir` (`Coelestis.ParticlePhysics.SU3CasimirOneLoop`) with its hypotheses unchanged. -/
theorem su3_fundamental_casimir :
    ∑ a, su3Gen a * su3Gen a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  intros; apply _root_.Coelestis.ParticlePhysics.su3_fundamental_casimir <;> assumption

end

section
open Matrix SULieAlgebra

/-- PP-13.5: SU(3) commutators [T_a, T_b] = i Σ_c f_abc T_c

Re-exposes `Coelestis.ParticlePhysics.su3Gen_commutator` (`Coelestis.ParticlePhysics.SU3CasimirOneLoop`) with its hypotheses unchanged. -/
theorem su3Gen_commutator (a b : Fin 8) :
    su3Gen a * su3Gen b - su3Gen b * su3Gen a =
      Complex.I • ∑ c, su3StructureConst a b c • su3Gen c := by
  intros; apply _root_.Coelestis.ParticlePhysics.su3Gen_commutator (a := a) (b := b) <;> assumption

end

section
open Matrix SULieAlgebra

/-- PP-13.6: SU(3) adjoint Casimir Σ_{c,d} f_acd f_bcd = 3 δ_ab (C_A = 3)

Re-exposes `Coelestis.ParticlePhysics.su3_adjoint_casimir` (`Coelestis.ParticlePhysics.SU3CasimirOneLoop`) with its hypotheses unchanged. -/
theorem su3_adjoint_casimir (a b : Fin 8) :
    ∑ c, ∑ d, su3StructureConst a c d * su3StructureConst b c d =
      3 * (if a = b then 1 else 0) := by
  intros; apply _root_.Coelestis.ParticlePhysics.su3_adjoint_casimir (a := a) (b := b) <;> assumption

end

section
open Matrix SULieAlgebra

/-- PP-13.7: Sign of the SU(3) one-loop coefficient 11 − 2n_f/3 with the loop factors 11/3 and 4/3 as definitional input: β < 0 iff n_f ≤ 16 (not a derivation of the loop factors; see PP-13.12)

Re-exposes `Coelestis.ParticlePhysics.su3_asymptotic_freedom` (`Coelestis.ParticlePhysics.SU3CasimirOneLoop`) with its hypotheses unchanged. -/
theorem su3_asymptotic_freedom (nf : ℕ) (g : ℝ) (hCoupling : 0 < g) :
    oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf g < 0 ↔ nf ≤ 16 := by
  intros; apply _root_.Coelestis.ParticlePhysics.su3_asymptotic_freedom (nf := nf) (g := g) (hCoupling := hCoupling) <;> assumption

end

section
open Matrix
open scoped Kronecker

/-- PP-13.8: Square of the Euclidean Dirac operator with Physlib gamma matrices

Re-exposes `Coelestis.ParticlePhysics.physlib_dirac_operator_sq` (`Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel`) with its hypotheses unchanged. -/
theorem physlib_dirac_operator_sq (d : Fin 4 → Module.End ℂ Fermion.Dirac)
    (hComm : ∀ μ ν, d μ * physlibEuclidGammaEnd ν = physlibEuclidGammaEnd ν * d μ) :
    (∑ μ, physlibEuclidGammaEnd μ * d μ) * (∑ ν, physlibEuclidGammaEnd ν * d ν) =
      ∑ μ, d μ * d μ + (1 / 2 : ℂ) • ∑ μ, ∑ ν,
        physlibEuclidGammaEnd μ * physlibEuclidGammaEnd ν * (d μ * d ν - d ν * d μ) := by
  intros; apply _root_.Coelestis.ParticlePhysics.physlib_dirac_operator_sq (d := d) (hComm := hComm) <;> assumption

end

section
open Matrix
open scoped Kronecker
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- PP-13.9: Seeley–DeWitt a₂ of the gluon fluctuation operator in a gauge background is (5/3) T F^aF^a

Re-exposes `Coelestis.ParticlePhysics.gluon_seeleyDeWittA2` (`Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel`) with its hypotheses unchanged. -/
theorem gluon_seeleyDeWittA2 (t : ι → Matrix n n ℂ) (F : ι → Fin 4 → Fin 4 → ℝ) (T : ℝ)
    (hNorm : ∀ a b, trace (t a * t b) = (T : ℂ) * if a = b then 1 else 0)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) :
    seeleyDeWittA2 (liftedCurvature t F) (gluonPotential t F) = 5 / 3 * T * fieldStrengthSq F := by
  intros; apply _root_.Coelestis.ParticlePhysics.gluon_seeleyDeWittA2 (t := t) (F := F) (T := T) (hNorm := hNorm) (hAnti := hAnti) <;> assumption

end

section
open Matrix
open scoped Kronecker
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- PP-13.10: The statistics-weighted a₂ of gluon, ghost and Dirac operators is (b₀/2)F^aF^a with b₀ = (11/3)C_A − (4/3)T_F n_f (statistics weights are model inputs of oneLoopWeightedA2)

Re-exposes `Coelestis.ParticlePhysics.oneLoopWeightedA2_eq` (`Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel`) with its hypotheses unchanged. -/
theorem oneLoopWeightedA2_eq {m : Type*} [Fintype m] [DecidableEq m]
    (tA : ι → Matrix m m ℂ) (tF : ι → Matrix n n ℂ) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : ι → Fin 4 → Fin 4 → ℝ) (nf : ℕ) (casimirAdj indexFund : ℝ)
    (hAdj : ∀ a b, trace (tA a * tA b) = (casimirAdj : ℂ) * if a = b then 1 else 0)
    (hFund : ∀ a b, trace (tF a * tF b) = (indexFund : ℂ) * if a = b then 1 else 0)
    (hCliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * if μ = ν then (1 : ℂ) else 0) • 1)
    (hAnti : ∀ a μ ν, F a ν μ = -F a μ ν) :
    oneLoopWeightedA2 tA tF γ F nf =
      ((oneLoopCoeff casimirAdj indexFund nf / 2 : ℝ) : ℂ) * fieldStrengthSq F := by
  intros; apply _root_.Coelestis.ParticlePhysics.oneLoopWeightedA2_eq (m := m) (tA := tA) (tF := tF) (γ := γ) (F := F) (nf := nf) (casimirAdj := casimirAdj) (indexFund := indexFund) (hAdj := hAdj) (hFund := hFund) (hCliff := hCliff) (hAnti := hAnti) <;> assumption

end

section
open Matrix
open scoped Kronecker

/-- PP-13.11: SU(3) adjoint generators satisfy tr_adj(t^a t^b) = C_A δ^{ab} with C_A = 3

Re-exposes `Coelestis.ParticlePhysics.trace_su3AdjGen_mul` (`Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel`) with its hypotheses unchanged. -/
theorem trace_su3AdjGen_mul (a b : Fin 8) :
    trace (su3AdjGen a * su3AdjGen b) = (su3AdjointCasimir : ℂ) * if a = b then 1 else 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.trace_su3AdjGen_mul (a := a) (b := b) <;> assumption

end

section
open Matrix
open scoped Kronecker

/-- PP-13.12: SU(3) asymptotic freedom from the heat kernel: with C read off from the weighted a₂, the proper-time running coupling has derivative β(g) = −(11 − 2n_f/3)g³/(16π²), and β < 0 iff n_f ≤ 16

Re-exposes `Coelestis.ParticlePhysics.su3_heatKernel_asymptotic_freedom_physlib` (`Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel`) with its hypotheses unchanged. -/
theorem su3_heatKernel_asymptotic_freedom_physlib (nf : ℕ) (C : ℝ)
    (hCoeff : ∃ F : Fin 8 → Fin 4 → Fin 4 → ℝ, (∀ a μ ν, F a ν μ = -F a μ ν) ∧
      fieldStrengthSq F ≠ 0 ∧
      oneLoopWeightedA2 su3AdjGen su3Gen physlibEuclidGamma F nf = (C : ℂ) * fieldStrengthSq F)
    (g₀ Λ t : ℝ) (hScale : 0 < Λ) (hPos : 0 < effectiveInvCouplingSq g₀ Λ C (Real.exp t)) :
    HasDerivAt (runningCoupling g₀ Λ C)
        (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf (runningCoupling g₀ Λ C t)) t ∧
      (oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf (runningCoupling g₀ Λ C t) < 0 ↔
        nf ≤ 16) := by
  intros; apply _root_.Coelestis.ParticlePhysics.su3_heatKernel_asymptotic_freedom_physlib (nf := nf) (C := C) (hCoeff := hCoeff) (g₀ := g₀) (Λ := Λ) (t := t) (hScale := hScale) (hPos := hPos) <;> assumption

end

section
open Filter Topology Matrix
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- PP-13.13: The quadratic part of the Yang–Mills action in background Feynman gauge is the operator −D²δ − 2 ad F

Re-exposes `Coelestis.ParticlePhysics.gluon_fluctuation_operator` (`Coelestis.ParticlePhysics.YangMillsConstantBackground`) with its hypotheses unchanged. -/
theorem gluon_fluctuation_operator (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ)
    (hSkew : ∀ μ x y, trace (D μ x * y) = -trace (x * D μ y))
    (hCurv : ∀ μ ν x, D μ (D ν x) - D ν (D μ x) = F μ ν * x - x * F μ ν)
    (hAnti : ∀ μ ν, F ν μ = -F μ ν) (a : Fin 4 → Matrix N N ℂ) :
    (ymDensity D F a + ymDensity D F (-a)) / 2 - ymDensity D F 0
        - ∑ μ, ∑ ν, trace ((a μ * a ν - a ν * a μ) * (a μ * a ν - a ν * a μ))
        + 2 * trace (backgroundGauge D a * backgroundGauge D a) =
      -2 * ∑ ν, trace (a ν * (∑ ρ, D ρ (D ρ (a ν)) +
        (2 : ℂ) • ∑ μ, (F ν μ * a μ - a μ * F ν μ))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.gluon_fluctuation_operator (D := D) (F := F) (hSkew := hSkew) (hCurv := hCurv) (hAnti := hAnti) (a := a) <;> assumption

end

section
open Filter Topology Matrix

/-- PP-13.14: For a constant abelian background the s⁰ heat-trace coefficient computed from the Landau spectrum equals the Seeley–DeWitt a₂

Re-exposes `Coelestis.ParticlePhysics.constantBackground_heatKernel_coefficient` (`Coelestis.ParticlePhysics.YangMillsConstantBackground`) with its hypotheses unchanged. -/
theorem constantBackground_heatKernel_coefficient {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s - k
        - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (seeleyDeWittA2 (planeCurvature b) (diagonal fun j => (e j : ℂ)))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.constantBackground_heatKernel_coefficient (k := k) (b := b) (e := e) <;> assumption

end

section
open Filter Topology Matrix

/-- PP-13.15: Frullani proper-time logarithm: ∫_ε^T (e^{−s} − e^{−λs})/s ds → log λ

Re-exposes `Coelestis.ParticlePhysics.properTime_log_eigenvalue` (`Coelestis.ParticlePhysics.YangMillsConstantBackground`) with its hypotheses unchanged. -/
theorem properTime_log_eigenvalue (lam : ℝ) (hLam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ => ∫ s in p.1..p.2, s⁻¹ * (Real.exp (-s) - Real.exp (-(lam * s))))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log lam)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.properTime_log_eigenvalue (lam := lam) (hLam := hLam) <;> assumption

end

section
open Filter Topology Matrix

/-- PP-13.16: Bosonic Gaussian weight: −log ∫ e^{−xᵀAx/2} = ½ log det A − (n/2) log 2π

Re-exposes `Coelestis.ParticlePhysics.boson_gaussian_weight` (`Coelestis.ParticlePhysics.YangMillsConstantBackground`) with its hypotheses unchanged. -/
theorem boson_gaussian_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) :
    -Real.log (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) =
      1 / 2 * Real.log A.det - Fintype.card ι / 2 * Real.log (2 * Real.pi) := by
  intros; apply _root_.Coelestis.ParticlePhysics.boson_gaussian_weight (ι := ι) (A := A) (hA := hA) <;> assumption

end

section
open Filter Topology Real

/-- PP-13.18: Continuum limit of the proper-time-regularised mode sum on a growing torus

Re-exposes `Coelestis.ParticlePhysics.modeAction_tendsto` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem modeAction_tendsto {k : ℕ} (b e : Fin k → ℝ) {Λ μ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun L => modeAction b e L Λ μ) atTop (𝓝 (continuumAction b e Λ μ)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeAction_tendsto (k := k) (b := b) (e := e) (Λ := Λ) (μ := μ) (hΛ := hΛ) (hμ := hμ) <;> assumption

end

section
open Filter Topology Real

/-- PP-13.19: The log Λ coefficient of the continuum one-loop action is −a₂/(16π²)

Re-exposes `Coelestis.ParticlePhysics.continuumAction_log_coefficient` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem continuumAction_log_coefficient {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun Λ : ℝ => 16 * π ^ 2 * (-constantBackgroundHeatTrace b e (1 / Λ ^ 2)) +
        k * Λ ^ 4 + Λ ^ 2 * ∑ j, e j) atTop (𝓝 (-∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.continuumAction_log_coefficient (k := k) (b := b) (e := e) <;> assumption

end

section
open Filter Topology Real
open Matrix Function

/-- PP-13.20: Cartan reduction: every covariantly constant background is unitarily reduced to commuting sectors with the same a₂

Re-exposes `Coelestis.ParticlePhysics.covariantlyConstant_cartan_reduction` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem covariantlyConstant_cartan_reduction {N : Type*} [Fintype N] [DecidableEq N]
    (Ω : Fin 4 → Fin 4 → Matrix N N ℂ) (E : Matrix N N ℂ)
    (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν) (hEHerm : E.IsHermitian)
    (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ)) (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ U : Matrix N N ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      ∃ f : Fin 4 → Fin 4 → N → ℂ, ∃ eps : N → ℂ,
        (∀ μ ν, star U * Ω μ ν * U = diagonal (f μ ν)) ∧ star U * E * U = diagonal eps ∧
        seeleyDeWittA2 Ω E = seeleyDeWittA2 (fun μ ν => diagonal (f μ ν)) (diagonal eps) := by
  intros; apply _root_.Coelestis.ParticlePhysics.covariantlyConstant_cartan_reduction (N := N) (Ω := Ω) (E := E) (hSkew := hSkew) (hEHerm := hEHerm) (hComm := hComm) (hCommE := hCommE) <;> assumption

end

section
open Filter Topology Real

/-- PP-13.21: Seeley–DeWitt a₂ of a two-plane constant background

Re-exposes `Coelestis.ParticlePhysics.seeleyDeWittA2_twoPlane` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem seeleyDeWittA2_twoPlane {k : ℕ} (b c e : Fin k → ℝ) :
    seeleyDeWittA2 (twoPlaneCurvature b c) (Matrix.diagonal fun j => (e j : ℂ)) =
      ((∑ j, (-b j ^ 2 / 6 - c j ^ 2 / 6 + e j ^ 2 / 2) : ℝ) : ℂ) := by
  intros; apply _root_.Coelestis.ParticlePhysics.seeleyDeWittA2_twoPlane (k := k) (b := b) (c := c) (e := e) <;> assumption

end

section
open Filter Topology Real

/-- PP-13.22: The matching definition of 1/g² is equivalent to μ dg/dμ = β(g)

Re-exposes `Coelestis.ParticlePhysics.matching_iff_beta` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem matching_iff_beta (g g' : ℝ → ℝ) (g₀ Λ b₀ : ℝ) (hg₀ : 0 < g₀) (hΛ : 0 < Λ)
    (hPos : ∀ μ, 0 < μ → 0 < g μ) (hDeriv : ∀ μ, 0 < μ → HasDerivAt g (g' μ) μ) :
    (∀ μ, 0 < μ → 1 / g μ ^ 2 = 1 / g₀ ^ 2 + b₀ / (8 * π ^ 2) * Real.log (μ / Λ)) ↔
      (g Λ = g₀ ∧ ∀ μ, 0 < μ → μ * g' μ = -b₀ * g μ ^ 3 / (16 * π ^ 2)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.matching_iff_beta (g := g) (g' := g') (g₀ := g₀) (Λ := Λ) (b₀ := b₀) (hg₀ := hg₀) (hΛ := hΛ) (hPos := hPos) (hDeriv := hDeriv) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.23: Orthogonal normal form of a real antisymmetric 4×4 matrix (two-plane form)

Re-exposes `Coelestis.ParticlePhysics.antisymm_normal_form` (`Coelestis.ParticlePhysics.YangMillsSectorNormalForm`) with its hypotheses unchanged. -/
theorem antisymm_normal_form (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ, Qᵀ * M * Q = twoPlaneBlock b c := by
  intros; apply _root_.Coelestis.ParticlePhysics.antisymm_normal_form (M := M) (hAnti := hAnti) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.24: Every abelian sector reduces to the two-plane spectrum with the same Seeley–DeWitt density

Re-exposes `Coelestis.ParticlePhysics.sector_heatKernel_normal_form` (`Coelestis.ParticlePhysics.YangMillsSectorNormalForm`) with its hypotheses unchanged. -/
theorem sector_heatKernel_normal_form (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ, Qᵀ * M * Q = twoPlaneBlock b c ∧
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 *
          twoPlaneHeatTrace (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e) s - 1
          - s * ∑ _j : Fin 1, e) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (seeleyDeWittA2 (fun μ ν => diagonal fun _ : Fin 1 => -Complex.I * (M μ ν : ℂ))
          (diagonal fun _ => (e : ℂ)))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.sector_heatKernel_normal_form (M := M) (hAnti := hAnti) (e := e) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.25: Heat-kernel coefficient of a general covariantly constant background equals a₂

Re-exposes `Coelestis.ParticlePhysics.covariantlyConstant_heatKernel_coefficient` (`Coelestis.ParticlePhysics.YangMillsSectorNormalForm`) with its hypotheses unchanged. -/
theorem covariantlyConstant_heatKernel_coefficient {k : ℕ}
    (Ω : Fin 4 → Fin 4 → Matrix (Fin k) (Fin k) ℂ) (E : Matrix (Fin k) (Fin k) ℂ)
    (hAntiΩ : ∀ μ ν, Ω ν μ = -Ω μ ν) (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν)
    (hEHerm : E.IsHermitian) (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ))
    (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ b c e : Fin k → ℝ,
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
          - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (seeleyDeWittA2 Ω E)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.covariantlyConstant_heatKernel_coefficient (k := k) (Ω := Ω) (E := E) (hAntiΩ := hAntiΩ) (hSkew := hSkew) (hEHerm := hEHerm) (hComm := hComm) (hCommE := hCommE) <;> assumption

end

section
open Filter Topology Real

/-- PP-13.26: Sum–integral exchange: the regularised action is the sum over torus modes of the per-mode weights

Re-exposes `Coelestis.ParticlePhysics.modeAction_eq_sum_modeWeights` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem modeAction_eq_sum_modeWeights {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    HasSum (fun x : ℕ × ℤ × ℤ =>
        ∑ j, b j / (2 * π * L ^ 2) *
          modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      (modeAction b e L Λ μ) := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeAction_eq_sum_modeWeights (k := k) (b := b) (e := e) (hb := hb) (L := L) (Λ := Λ) (μ := μ) (hL := hL) (hΛ := hΛ) (hμ := hμ) <;> assumption

end

section
open Filter Topology Real

/-- PP-13.27: Per-mode Frullani weight limit

Re-exposes `Coelestis.ParticlePhysics.modeWeight_sub_tendsto` (`Coelestis.ParticlePhysics.YangMillsRegularizedLimit`) with its hypotheses unchanged. -/
theorem modeWeight_sub_tendsto (lam : ℝ) (hLam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ => modeWeight lam p.1 p.2 - modeWeight 1 p.1 p.2)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (1 / 2 * Real.log lam)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeWeight_sub_tendsto (lam := lam) (hLam := hLam) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.28: Sector heat trace is invariant under orthogonal rotations of the field (holds by construction: the trace is built from rotation invariants)

Re-exposes `Coelestis.ParticlePhysics.sectorHeatTrace_rotation` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem sectorHeatTrace_rotation (M Q : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) (e s : ℝ) :
    sectorHeatTrace (Qᵀ * M * Q) e s = sectorHeatTrace M e s := by
  intros; apply _root_.Coelestis.ParticlePhysics.sectorHeatTrace_rotation (M := M) (Q := Q) (hQQ := hQQ) (e := e) (s := s) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.29: Sector heat trace of a two-plane block

Re-exposes `Coelestis.ParticlePhysics.sectorHeatTrace_block` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem sectorHeatTrace_block (b c e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock b c) e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  intros; apply _root_.Coelestis.ParticlePhysics.sectorHeatTrace_block (b := b) (c := c) (e := e) (s := s) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.30: Sector heat trace of an antisymmetric field equals that of its two-plane normal form

Re-exposes `Coelestis.ParticlePhysics.sectorHeatTrace_eq_normalForm` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem sectorHeatTrace_eq_normalForm (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    ∃ b c : ℝ, ∀ s, sectorHeatTrace M e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  intros; apply _root_.Coelestis.ParticlePhysics.sectorHeatTrace_eq_normalForm (M := M) (hAnti := hAnti) (e := e) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.31: Block heat trace equals the two-plane heat trace

Re-exposes `Coelestis.ParticlePhysics.sectorHeatTrace_eq_twoPlane` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem sectorHeatTrace_eq_twoPlane (b c e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock b c) e s =
      twoPlaneHeatTrace (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e) s := by
  intros; apply _root_.Coelestis.ParticlePhysics.sectorHeatTrace_eq_twoPlane (b := b) (c := c) (e := e) (s := s) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.32: −log of the normalised Gaussian integral is Σ ½ log λᵢ(A) for positive-definite A

Re-exposes `Coelestis.ParticlePhysics.gaussian_neg_log_eq_sum_eigenvalues` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem gaussian_neg_log_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) =
      ∑ i, 1 / 2 * Real.log (hA.1.eigenvalues i) := by
  intros; apply _root_.Coelestis.ParticlePhysics.gaussian_neg_log_eq_sum_eigenvalues (ι := ι) (A := A) (hA := hA) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.33: −log of a diagonal normalised Gaussian integral is Σ ½ log λᵢ

Re-exposes `Coelestis.ParticlePhysics.gaussian_diagonal_neg_log` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem gaussian_diagonal_neg_log {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hPos : ∀ i, 0 < lam i) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) = ∑ i, 1 / 2 * Real.log (lam i) := by
  intros; apply _root_.Coelestis.ParticlePhysics.gaussian_diagonal_neg_log (ι := ι) (lam := lam) (hPos := hPos) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.34: Truncated per-mode weights converge to −log of the normalised Gaussian integral as ε → 0⁺, T → ∞

Re-exposes `Coelestis.ParticlePhysics.truncated_modeWeights_gaussian` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem truncated_modeWeights_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hPos : ∀ i, 0 < lam i) :
    Tendsto (fun p : ℝ × ℝ => ∑ i, (modeWeight (lam i) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.truncated_modeWeights_gaussian (ι := ι) (lam := lam) (hPos := hPos) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.35: The same for any finite set of torus modes with positive eigenvalues

Re-exposes `Coelestis.ParticlePhysics.torus_truncation_gaussian` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem torus_truncation_gaussian (b e L : ℝ) (S : Finset (ℕ × ℤ × ℤ))
    (hPos : ∀ x ∈ S, 0 < torusEigenvalue b e L x) :
    Tendsto (fun p : ℝ × ℝ => ∑ x : S,
        (modeWeight (torusEigenvalue b e L x) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ y : S → ℝ, Real.exp (-(y ⬝ᵥ
          (diagonal (fun x : S => torusEigenvalue b e L x) *ᵥ y)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card S)))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_truncation_gaussian (b := b) (e := e) (L := L) (S := S) (hPos := hPos) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.36: Truncated weighted mode sums converge to the regularised mode action along finite sets

Re-exposes `Coelestis.ParticlePhysics.modeAction_truncation_limit` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem modeAction_truncation_limit {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun S : Finset (ℕ × ℤ × ℤ) => ∑ x ∈ S, ∑ j, b j / (2 * Real.pi * L ^ 2) *
        modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      atTop (𝓝 (modeAction b e L Λ μ)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeAction_truncation_limit (k := k) (b := b) (e := e) (hb := hb) (L := L) (Λ := Λ) (μ := μ) (hL := hL) (hΛ := hΛ) (hμ := hμ) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.37: The one-loop running coupling with g(Λ) = g₀ solves μ g′ = −b₀g³/(16π²) below the Landau pole

Re-exposes `Coelestis.ParticlePhysics.oneLoopRunning_solves` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem oneLoopRunning_solves (g₀ Λ b₀ : ℝ) (hg₀ : 0 < g₀) (hΛ : 0 < Λ) :
    oneLoopRunning g₀ Λ b₀ Λ = g₀ ∧
    ∀ μ, 0 < μ → 0 < 1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (μ / Λ) →
      HasDerivAt (oneLoopRunning g₀ Λ b₀)
        (-b₀ * oneLoopRunning g₀ Λ b₀ μ ^ 3 / (16 * Real.pi ^ 2) / μ) μ := by
  intros; apply _root_.Coelestis.ParticlePhysics.oneLoopRunning_solves (g₀ := g₀) (Λ := Λ) (b₀ := b₀) (hg₀ := hg₀) (hΛ := hΛ) <;> assumption

end

section
open Matrix Filter Topology

/-- PP-13.38: Uniqueness of positive solutions of μ g′ = −b₀g³/(16π²) agreeing at Λ

Re-exposes `Coelestis.ParticlePhysics.beta_solution_unique` (`Coelestis.ParticlePhysics.YangMillsModeGaussian`) with its hypotheses unchanged. -/
theorem beta_solution_unique (g₁ g₂ g₁' g₂' : ℝ → ℝ) (Λ b₀ a : ℝ) (ha : 0 ≤ a) (haΛ : a < Λ)
    (hPos₁ : ∀ μ, a < μ → 0 < g₁ μ) (hPos₂ : ∀ μ, a < μ → 0 < g₂ μ)
    (hD₁ : ∀ μ, a < μ → HasDerivAt g₁ (g₁' μ) μ) (hD₂ : ∀ μ, a < μ → HasDerivAt g₂ (g₂' μ) μ)
    (hB₁ : ∀ μ, a < μ → μ * g₁' μ = -b₀ * g₁ μ ^ 3 / (16 * Real.pi ^ 2))
    (hB₂ : ∀ μ, a < μ → μ * g₂' μ = -b₀ * g₂ μ ^ 3 / (16 * Real.pi ^ 2))
    (hInit : g₁ Λ = g₂ Λ) : ∀ μ, a < μ → g₁ μ = g₂ μ := by
  intros; apply _root_.Coelestis.ParticlePhysics.beta_solution_unique (g₁ := g₁) (g₂ := g₂) (g₁' := g₁') (g₂' := g₂') (Λ := Λ) (b₀ := b₀) (a := a) (ha := ha) (haΛ := haΛ) (hPos₁ := hPos₁) (hPos₂ := hPos₂) (hD₁ := hD₁) (hD₂ := hD₂) (hB₁ := hB₁) (hB₂ := hB₂) (hInit := hInit) <;> assumption

end

section
open Matrix MeasureTheory
variable {n : ℕ}

/-- PP-13.40: The Fock–Schwinger potential of an antisymmetric F has field strength F

Re-exposes `Coelestis.ParticlePhysics.fockSchwinger_fieldStrength` (`Coelestis.ParticlePhysics.YangMillsRotationCovariance`) with its hypotheses unchanged. -/
theorem fockSchwinger_fieldStrength (F : Matrix (Fin n) (Fin n) ℝ) (hAnti : Fᵀ = -F)
    (x : Fin n → ℝ) (μ ν : Fin n) :
    fderiv ℝ (fun y => fockSchwingerPotential F y ν) x (Pi.single μ 1) -
      fderiv ℝ (fun y => fockSchwingerPotential F y μ) x (Pi.single ν 1) = F μ ν := by
  intros; apply _root_.Coelestis.ParticlePhysics.fockSchwinger_fieldStrength (F := F) (hAnti := hAnti) (x := x) (μ := μ) (ν := ν) <;> assumption

end

section
open Matrix MeasureTheory
variable {n : ℕ}

/-- PP-13.41: Rotation covariance of the sector operator −D² − e on C² functions

Re-exposes `Coelestis.ParticlePhysics.covLaplacian_rotation` (`Coelestis.ParticlePhysics.YangMillsRotationCovariance`) with its hypotheses unchanged. -/
theorem covLaplacian_rotation (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (e : ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) :
    covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x)) = fun x => covLaplacian F e ψ (Q *ᵥ x) := by
  intros; apply _root_.Coelestis.ParticlePhysics.covLaplacian_rotation (F := F) (Q := Q) (hQ := hQ) (e := e) (ψ := ψ) (hψ := hψ) <;> assumption

end

section
open Matrix MeasureTheory
variable {n : ℕ}

/-- PP-13.42: Rotation unitary intertwines −D²−e on a C²∩L² core

Re-exposes `Coelestis.ParticlePhysics.covLaplacian_rotation_intertwines_L2` (`Coelestis.ParticlePhysics.YangMillsRotationCovariance`) with its hypotheses unchanged. -/
theorem covLaplacian_rotation_intertwines_L2 (F Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    (e : ℝ) (ψ : (Fin n → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) (hψL2 : MemLp ψ 2 volume)
    (hΔL2 : MemLp (covLaplacian F e ψ) 2 volume) :
    ∃ (hψL2' : MemLp (fun x => ψ (Q *ᵥ x)) 2 volume)
      (hΔL2' : MemLp (covLaplacian (Qᵀ * F * Q) e (fun x => ψ (Q *ᵥ x))) 2 volume),
      rotationL2 Q hQ (hψL2.toLp ψ) = hψL2'.toLp _ ∧
      rotationL2 Q hQ (hΔL2.toLp _) = hΔL2'.toLp _ := by
  intros; apply _root_.Coelestis.ParticlePhysics.covLaplacian_rotation_intertwines_L2 (F := F) (Q := Q) (hQ := hQ) (e := e) (ψ := ψ) (hψ := hψ) (hψL2 := hψL2) (hΔL2 := hΔL2) <;> assumption

end

section
open Matrix Filter Topology MeasureTheory

/-- PP-13.43: Explicit error bound between the finite-cutoff truncated mode weights and −log of the Gaussian integral

Re-exposes `Coelestis.ParticlePhysics.truncated_modeWeights_gaussian_bound` (`Coelestis.ParticlePhysics.YangMillsCutoffComparison`) with its hypotheses unchanged. -/
theorem truncated_modeWeights_gaussian_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hPos : ∀ i, 0 < lam i) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T) :
    |∑ i, (modeWeight (lam i) ε T - modeWeight 1 ε T) -
        -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
          Real.sqrt ((2 * Real.pi) ^ Fintype.card ι))| ≤
      ∑ i, modeCutoffError (lam i) ε T := by
  intros; apply _root_.Coelestis.ParticlePhysics.truncated_modeWeights_gaussian_bound (ι := ι) (lam := lam) (hPos := hPos) (ε := ε) (T := T) (hε := hε) (hT := hT) <;> assumption

end

section
open Matrix Filter Topology MeasureTheory

/-- PP-13.44: Proper-time action versus sharp eigenvalue cut-off: explicit error bound

Re-exposes `Coelestis.ParticlePhysics.sector_eigenvalueCutoff_comparison` (`Coelestis.ParticlePhysics.YangMillsCutoffComparison`) with its hypotheses unchanged. -/
theorem sector_eigenvalueCutoff_comparison {b e L Λ μ : ℝ} (hb : 0 < b) (heb : e < b)
    (hL : 0 < L) (hμ : 0 < μ) (hμΛ : μ ≤ Λ) :
    |sectorModeAction b e L Λ μ - b / (2 * Real.pi * L ^ 2) *
        (-Real.log ((∫ y : cutoffModes b e L Λ → ℝ, Real.exp (-(y ⬝ᵥ
            (diagonal (fun x : cutoffModes b e L Λ => torusEigenvalue b e L x) *ᵥ y)) / (2 * 1))) /
          Real.sqrt ((2 * Real.pi) ^ Fintype.card (cutoffModes b e L Λ))) +
        (cutoffModes b e L Λ).card * modeWeight 1 (1 / Λ ^ 2) (1 / μ ^ 2))| ≤
      b / (2 * Real.pi * L ^ 2) *
        (∑ x ∈ cutoffModes b e L Λ, modeCutoffError (torusEigenvalue b e L x) (1 / Λ ^ 2)
            (1 / μ ^ 2) +
          1 / 2 * Real.log ((1 / μ ^ 2) / (1 / Λ ^ 2)) * sectorHeatSum b e L (1 / Λ ^ 2)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.sector_eigenvalueCutoff_comparison (b := b) (e := e) (L := L) (Λ := Λ) (μ := μ) (hb := hb) (heb := heb) (hL := hL) (hμ := hμ) (hμΛ := hμΛ) <;> assumption

end

section
open Matrix Filter Topology MeasureTheory

/-- PP-13.45: The gluon sector has a negative (Nielsen–Olesen) mode λ = −b for every b > 0

Re-exposes `Coelestis.ParticlePhysics.gluon_nielsenOlesen_mode` (`Coelestis.ParticlePhysics.YangMillsCutoffComparison`) with its hypotheses unchanged. -/
theorem gluon_nielsenOlesen_mode {b L : ℝ} (hb : 0 < b) :
    torusEigenvalue b (2 * b) L (0, 0, 0) = -b ∧ torusEigenvalue b (2 * b) L (0, 0, 0) < 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.gluon_nielsenOlesen_mode (b := b) (L := L) (hb := hb) <;> assumption

end

section
open Matrix Filter Topology MeasureTheory

/-- PP-13.46: The proper-time weight of a non-positive mode diverges to −∞ in the infrared

Re-exposes `Coelestis.ParticlePhysics.modeWeight_tendsto_atBot_of_nonpos` (`Coelestis.ParticlePhysics.YangMillsCutoffComparison`) with its hypotheses unchanged. -/
theorem modeWeight_tendsto_atBot_of_nonpos {lam ε : ℝ} (hLam : lam ≤ 0) (hε : 0 < ε) :
    Tendsto (fun T => modeWeight lam ε T) atTop atBot := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeWeight_tendsto_atBot_of_nonpos (lam := lam) (ε := ε) (hLam := hLam) (hε := hε) <;> assumption

end

section
open Matrix Filter Topology MeasureTheory

/-- PP-13.47: With the +i0 prescription, a truncated sector acquires imaginary part (π/2)·#{negative modes}

Re-exposes `Coelestis.ParticlePhysics.truncated_imaginary_part` (`Coelestis.ParticlePhysics.YangMillsCutoffComparison`) with its hypotheses unchanged. -/
theorem truncated_imaginary_part {ι : Type*} (S : Finset ι) (lam : ι → ℝ)
    (hNe : ∀ x ∈ S, lam x ≠ 0) :
    Tendsto (fun η : ℝ => ∑ x ∈ S, 1 / 2 * Complex.log ((lam x : ℂ) + η * Complex.I))
      (𝓝[>] 0)
      (𝓝 (((∑ x ∈ S, 1 / 2 * Real.log |lam x| : ℝ) : ℂ) +
        Real.pi / 2 * ((S.filter fun x => lam x < 0).card : ℂ) * Complex.I)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.truncated_imaginary_part (ι := ι) (S := S) (lam := lam) (hNe := hNe) <;> assumption

end

end Coelestis.ParticlePhysics.AsymptoticFreedom
