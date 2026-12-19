import LandauDamping.Limit.GlobalData.EnerBudget
import LandauDamping.Limit.GlobalData.SolutionTop

/-!
# Retained-moment numerical bounds at the original parameters

The 2026-09-07 trace correction uses embedding order `d / 2 + 1`, so the field difference
needs only degree `d / 2 + 2`. The public moment budget contains that degree. The numerical
construction below now runs the existing energy budget at `P` itself: initial data, Gevrey
data, smallness, and analytic licences are no longer shifted by one moment. The original
shift transport helpers remain available but are not used by this construction.

`topEnerConst` and `topEpsStar` retain their names for compatibility; both now use `P`.
One constant bounds retained energy and the two Sobolev norms and is raised by the fixed
equilibrium norms. Uniformity follows because all arguments are chosen before the scale.
The two duplicate energy conclusions preserve the existing tuple interface.

Forcing measurability and signed-pairing integrability are derived by the global-data
constructor and no longer appear as antecedents here. Final class assembly remains separate.
Source implementation only; Lean verification is deferred for the combined packet.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The shift is a strengthening -/

/-- **The `𝓔ᴮ` surrogate norm does not move under the one-extra-moment shift.**

`gevreyNormB` reads only `σ`, `s` and `lam`, and `Limit.extraMomentParameters` moves `m` alone, so
this is `rfl`. -/
@[simp] theorem gevreyNormB_extraMomentParameters (P : LDParameters d) (t : ℝ)
    (a : CoeffIndex d d → ℂ) :
    gevreyNormB (extraMomentParameters P) t a = gevreyNormB P t a := rfl

/-- **A solution at the shifted parameters is a solution at `P`.**

`Limit.RegProfileSolution` reads `P` only through the truncation `multiIndexLeDeg d ⌊P.m⌋` in its
`hvel` and `heqn` fields, and `Limit.mem_multiIndexLeDeg_extraMomentParameters` puts the retained
range inside the shifted one.  The coefficient family, the equilibrium and every unrestricted field
are carried across unchanged, so `(S.ofExtraMoment).a = S.a` and `(S.ofExtraMoment).f0 = S.f0` are
`rfl`. -/
def RegProfileSolution.ofExtraMoment {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution (extraMomentParameters P) ε W) : RegProfileSolution P ε W where
  a := S.a
  f0 := S.f0
  hf0vel := S.hf0vel
  hf0hom := S.hf0hom
  hvel := fun t α hα k => S.hvel t α (mem_multiIndexLeDeg_extraMomentParameters P hα) k
  hmeas := S.hmeas
  heqn := fun t ht α hα => S.heqn t ht α (mem_multiIndexLeDeg_extraMomentParameters P hα)

@[simp] theorem RegProfileSolution.ofExtraMoment_a {P : LDParameters d} {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution (extraMomentParameters P) ε W) :
    (S.ofExtraMoment).a = S.a := rfl

@[simp] theorem RegProfileSolution.ofExtraMoment_f0 {P : LDParameters d} {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution (extraMomentParameters P) ε W) :
    (S.ofExtraMoment).f0 = S.f0 := rfl

/-- **The equilibrium class survives the shift, definitionally.**

Every field of `Limit.EquilibriumClass` reads `P` through `P.lam1` and `P.sstar` only, and
`Limit.extraMomentParameters` moves neither, so each proof term is transported by `rfl`.  Unlike
`Limit.InitialClass` and `Limit.GevData`, therefore, no extra data is asked at the shifted
parameters. -/
def EquilibriumClass.extraMoment {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    EquilibriumClass (extraMomentParameters P) W C_W f0 where
  f0hat := EC.f0hat
  gradf0hat := EC.gradf0hat
  G0 := EC.G0
  C_f0 := EC.C_f0
  lam0 := EC.lam0
  hf0hat := EC.hf0hat
  hf0vel := EC.hf0vel
  hf0hom := EC.hf0hom
  hgrad := EC.hgrad
  hG0bd := EC.hG0bd
  hf0meas := EC.hf0meas
  hC_f0 := EC.hC_f0
  hlam0 := EC.hlam0
  hf0dec := EC.hf0dec
  hstar := EC.hstar

@[simp] theorem EquilibriumClass.extraMoment_C_f0 {P : LDParameters d} {W : LatticeVec d → ℂ}
    {C_W : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    (EC.extraMoment).C_f0 = EC.C_f0 := rfl

@[simp] theorem EquilibriumClass.extraMoment_lam0 {P : LDParameters d} {W : LatticeVec d → ℂ}
    {C_W : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    (EC.extraMoment).lam0 = EC.lam0 := rfl

@[simp] theorem EquilibriumClass.extraMoment_G0 {P : LDParameters d} {W : LatticeVec d → ℂ}
    {C_W : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    (EC.extraMoment).G0 = EC.G0 := rfl

/-- The shift leaves `P.b` alone, hence leaves `eq:P09-Ibounds`' two trace constants alone. -/
@[simp] theorem extraMomentParameters_b (P : LDParameters d) :
    (extraMomentParameters P).b = P.b := rfl

@[simp] theorem Cb1Of_extraMomentParameters (P : LDParameters d) :
    Cb1Of (extraMomentParameters P) = Cb1Of P := rfl

@[simp] theorem Cb2Of_extraMomentParameters (P : LDParameters d) :
    Cb2Of (extraMomentParameters P) = Cb2Of P := rfl

/-! ## The two head-room inequalities the two `X`-norms spend -/

/-- `q₀ + 1 ≤ σ + 1` from `Limit.pmidAdmissible` — the head-room `Limit.RegClass.hbound`'s
`X_low` order `q₀ + 1` needs against the Gevrey weight.  The slack is `d ≥ 0`. -/
theorem pmidAdmissible.q0_add_one_le {P : LDParameters d} {q0 : ℝ}
    (h : pmidAdmissible P q0) : q0 + 1 ≤ P.sigma + 1 := by
  have h2 : pmidOf q0 d < P.sigma + 1 := h.2
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [pmidOf] at h2
  linarith

/-- `p_mid ≤ σ + 1` from `Limit.pmidAdmissible` — the head-room `Limit.RegClass.hboundMid`'s
`X_mid` order needs. -/
theorem pmidAdmissible.pmid_le {P : LDParameters d} {q0 : ℝ}
    (h : pmidAdmissible P q0) : pmidOf q0 d ≤ P.sigma + 1 := h.2.le

/-! ## The deliverable -/

/-- Retained energy and its two Sobolev consequences at the original parameters.
The energy-budget constructor now derives forcing measurability and signed-pairing
integrability internally; no extra velocity moment is asked of the initial data. -/
theorem exists_regProfileSolution_numericalFields_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hpm : pmidAdmissible P q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ε ≤ Density.eps1 P
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
        ∃ S : RegProfileSolution P ε W,
          S.f0 = f0
            ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
            ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                S.a t 0 (-k) (-η) = conj (S.a t 0 k η))
            ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                  (mixedCoeffUncurry (S.a t α)) ≠ ⊤)
            ∧ (∀ (t : ℝ) (k : LatticeVec d),
                ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
            ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
            ∧ (∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
                ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                  GevBound lwin P.s Gwin (S.a s α) ∧
                    GevBound lwin P.s Gwin (regProfileRhs ε W S.f0 s (S.a s) α))
            ∧ ∀ eps0 : ℝ, 0 < eps0 →
                eps0 ≤ epsStarAt d P
                    (Background.Cstar P.sigma C_W d (Nat.floor P.m)
                      (bgThetaZero P f0))
                    (CsharpQ P C_W gamma)
                    (CflatQ P C_W gamma)
                    (CTreg d (Nat.floor P.m) P)
                    (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL →
                SmallDataAt P lam'
                    (fun α => mixedCoeffUncurry (f_in α)) eps0 →
                ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Set.Icc (0 : ℝ) T,
                  (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                      gevreyNormB P t (mixedCoeffUncurry (S.a t α))
                    ≤ 2 * KEnerAt d P
                        (Background.Cstar P.sigma C_W d (Nat.floor P.m)
                          (bgThetaZero P f0))
                        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0)
                    ∧ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                        gevreyNormB P t (mixedCoeffUncurry (S.a t α))
                      ≤ 2 * KEnerAt d P
                          (Background.Cstar P.sigma C_W d (Nat.floor P.m)
                            (bgThetaZero P f0))
                          (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                          (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0)
                    ∧ (xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (S.a t α))
                      ≤ 2 * KEnerAt d P
                          (Background.Cstar P.sigma C_W d (Nat.floor P.m)
                            (bgThetaZero P f0))
                          (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                          (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0)
                    ∧ (xmidNorm P q0 (fun α => mixedCoeffUncurry (S.a t α))
                      ≤ 2 * KEnerAt d P
                          (Background.Cstar P.sigma C_W d (Nat.floor P.m)
                            (bgThetaZero P f0))
                          (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                          (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0) := by
  classical
  obtain ⟨C_HL, hC0, hbud⟩ :=
    exists_regProfileSolution_enerBudget_of_classes P hq has hathr hpm.1.1
      hCW hgam W hW hWconj EC IC D GD hf0conj hinconj hNin hf0meas
  refine ⟨C_HL, hC0, ?_⟩
  intro ε hε hε1 heps_le
  obtain ⟨S, hSf0, hinit, hconj, hfinS, hareg, hvel, hgevwin, hener⟩ :=
    hbud ε hε hε1 heps_le
  refine ⟨S, hSf0, hinit, hconj, hfinS, hareg, hvel, hgevwin, ?_⟩
  intro eps0 heps0 hthr hsmall T hT t ht
  have hb := hener eps0 heps0 hthr hsmall T hT t ht
  refine ⟨hb, hb, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun α hα => ?_) hb
    exact sobolevNormQ_le_gevreyNormB P t hpm.q0_add_one_le
      (hfinS t ht.1 α hα)
  · refine le_trans (Finset.sum_le_sum fun α hα => ?_) hb
    exact sobolevNormQ_le_gevreyNormB P t hpm.pmid_le
      (hfinS t ht.1 α hα)

/-! ## One ε-free constant for **every** numerical field

The four solution-side bounds above all sit at `2K_Eε₀`.  Two of `Limit.RegClassResidual`'s
`M`-carrying fields are not about the solution at all — `hf0bound` and `hf0boundOne` bound the
*equilibrium's* own `X_mid` and `X_low` norms — so a single `M` has to dominate those too.  Since
`f⁰` does not move with the scale, raising the constant to their maximum keeps it ε-free and makes
both fields free.  `Limit.regUniformConst` is that constant. -/

/-- **`2K_E` at the original parameters.**  Every argument is built from `(d, P, C_W, f⁰)`
and the equilibrium's two `ass:P10a-analytic` constants alone; **`ε` occurs in none of them**, which
is the whole content of obstruction (1) of `MATH-R8-epsilonlimitsetup-uniform-regclass`. -/
noncomputable def topEnerConst (d : ℕ) (P : LDParameters d) (C_W C_f0 lam0 : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  2 * KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m)
        (bgThetaZero P f0))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W C_f0 lam0)
      (Volterra.Resolvent.gammaRes C_W C_f0 lam0)

/-- `2 ≤ 2K_E`, from `LandauDamping.one_le_KEnerAt` at `0 ≤ C_*` and `0 ≤ C_{b,1}`. -/
theorem two_le_topEnerConst (d : ℕ) (P : LDParameters d) {C_W : ℝ} (C_f0 lam0 : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (hCW : 0 ≤ C_W) :
    2 ≤ topEnerConst d P C_W C_f0 lam0 f0 := by
  have h := one_le_KEnerAt d P
    (Cstar := Background.Cstar P.sigma C_W d (Nat.floor P.m)
      (bgThetaZero P f0))
    (Cb1 := Cb1Of P)
    (Volterra.Resolvent.kappa0 C_W C_f0 lam0) (Volterra.Resolvent.gammaRes C_W C_f0 lam0)
    (Background.Cstar_nonneg hCW (bgThetaZero_nonneg P f0))
    (Cb1Of_nonneg P)
  rw [topEnerConst]
  linarith

theorem topEnerConst_pos (d : ℕ) (P : LDParameters d) {C_W : ℝ} (C_f0 lam0 : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (hCW : 0 ≤ C_W) :
    0 < topEnerConst d P C_W C_f0 lam0 f0 :=
  lt_of_lt_of_le (by norm_num) (two_le_topEnerConst d P C_f0 lam0 f0 hCW)

/-- **`ε_*` at the original parameters**, at the reaction constant `C_HL` that
`LandauDamping.global_bound_uniform` binds before the scale.  ε-free for the same reason. -/
noncomputable def topEpsStar (d : ℕ) (P : LDParameters d) (C_W gamma C_f0 lam0 C_HL : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  epsStarAt d P
    (Background.Cstar P.sigma C_W d (Nat.floor P.m)
      (bgThetaZero P f0))
    (CsharpQ P C_W gamma) (CflatQ P C_W gamma)
    (CTreg d (Nat.floor P.m) P)
    (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W C_f0 lam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 lam0) C_W C_HL

/-- **The ε-free numerical constant of the epsilon-limit class.**

The retained-moment energy budget `2K_Eε₀`, raised so as to dominate the equilibrium's own `X_mid`
and `X_low(q₀+1)` norms as well.  All three arguments of the maximum are independent of the
regularization scale, so `Limit.regUniformConst` is: it is the `M` that
`Limit.EpsilonLimitSetup.C` demands at one and the same value for every positive scale. -/
noncomputable def regUniformConst (d : ℕ) (P : LDParameters d) (q0 C_W C_f0 lam0 eps0 : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  max (topEnerConst d P C_W C_f0 lam0 f0 * eps0)
    (max (xmidNorm P q0 (fun α => mixedCoeffUncurry (f0 α)))
      (xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (f0 α))))

theorem regUniformConst_nonneg (d : ℕ) (P : LDParameters d) (q0 C_W C_f0 lam0 eps0 : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) :
    0 ≤ regUniformConst d P q0 C_W C_f0 lam0 eps0 f0 :=
  le_trans (xlowNorm_nonneg P (q0 + 1) _)
    (le_trans (le_max_right _ _) (le_max_right _ _))

theorem topEner_mul_le_regUniformConst (d : ℕ) (P : LDParameters d)
    (q0 C_W C_f0 lam0 eps0 : ℝ) (f0 : (Fin d → ℕ) → MixedCoeffField d d) :
    topEnerConst d P C_W C_f0 lam0 f0 * eps0 ≤ regUniformConst d P q0 C_W C_f0 lam0 eps0 f0 :=
  le_max_left _ _

theorem xmid_f0_le_regUniformConst (d : ℕ) (P : LDParameters d)
    (q0 C_W C_f0 lam0 eps0 : ℝ) (f0 : (Fin d → ℕ) → MixedCoeffField d d) :
    xmidNorm P q0 (fun α => mixedCoeffUncurry (f0 α))
      ≤ regUniformConst d P q0 C_W C_f0 lam0 eps0 f0 :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem xlow_f0_le_regUniformConst (d : ℕ) (P : LDParameters d)
    (q0 C_W C_f0 lam0 eps0 : ℝ) (f0 : (Fin d → ℕ) → MixedCoeffField d d) :
    xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (f0 α))
      ≤ regUniformConst d P q0 C_W C_f0 lam0 eps0 f0 :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- **All six `M`-carrying fields of `Limit.RegClassResidual`, at one constant independent of the
regularization scale.**

`Limit.exists_regProfileSolution_numericalFields_of_classes` raised to
`Limit.regUniformConst`, which also dominates the equilibrium's two `X`-norms, so `hf0bound` and
`hf0boundOne` come for free.  The binder order is the point: `ε₀` — hence `M` — is chosen **before**
the scale `ε`, exactly as `AGENTS.md`'s constant convention and `Limit.EpsilonLimitSetup.C` demand.

⚠ This supplies the six numerical fields, `hbconj` and `hfinTop`.  It does **not** supply the
qualitative fields `hL2`, `hL2Top`, `hfin`, `hl1L2`, `hf0` and `hf0meas`, which remain
`MATH-P15D-regclass-globaldata`'s business, and it carries `DEC-P23-headline-licences`' three
analytic licences only through the already constructed global-data proof.

Interval and regime: as `Limit.exists_regProfileSolution_numericalFields_of_classes`.

Faithfulness: **weaker** — as `Limit.exists_regProfileSolution_numericalFields_of_classes`. -/
theorem exists_regProfileSolution_uniformNumerical_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hpm : pmidAdmissible P q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ topEpsStar d P C_W gamma EC.C_f0 EC.lam0 C_HL f0 →
        SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ε ≤ Density.eps1 P
              (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
          ∃ S : RegProfileSolution P ε W,
            S.f0 = f0
              ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
              ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                  S.a t 0 (-k) (-η) = conj (S.a t 0 k η))
              ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                  weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                    (mixedCoeffUncurry (S.a t α)) ≠ ⊤)
              ∧ (∀ (t : ℝ) (k : LatticeVec d),
                  ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
              ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
              ∧ (∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
                  ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                    GevBound lwin P.s Gwin (S.a s α) ∧
                      GevBound lwin P.s Gwin (regProfileRhs ε W S.f0 s (S.a s) α))
              ∧ xmidNorm P q0 (fun α => mixedCoeffUncurry (S.f0 α))
                  ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0
              ∧ xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (S.f0 α))
                  ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0
              ∧ ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Set.Icc (0 : ℝ) T,
                  (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                      gevreyNormB P t (mixedCoeffUncurry (S.a t α))
                    ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0)
                    ∧ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                        gevreyNormB P t (mixedCoeffUncurry (S.a t α))
                      ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0)
                    ∧ (xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (S.a t α))
                      ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0)
                    ∧ (xmidNorm P q0 (fun α => mixedCoeffUncurry (S.a t α))
                      ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0) := by
  obtain ⟨C_HL, hC0, hnum⟩ :=
    exists_regProfileSolution_numericalFields_of_classes P hq has hathr hpm hCW hgam W hW hWconj
      EC IC D GD hf0conj hinconj hNin hf0meas
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps0 hthr hsmall ε hε hε1 heps_le
  obtain ⟨S, hSf0, hinit, hconj, hfinTop, hareg, hvel, hgevwin, hbounds⟩ :=
    hnum ε hε hε1 heps_le
  refine ⟨S, hSf0, hinit, hconj, hfinTop, hareg, hvel, hgevwin, ?_, ?_, ?_⟩
  · rw [hSf0]
    exact xmid_f0_le_regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0
  · rw [hSf0]
    exact xlow_f0_le_regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0
  intro T hT t ht
  obtain ⟨h1, h2, h3, h4⟩ := hbounds eps0 heps0 hthr hsmall T hT t ht
  have hM : topEnerConst d P C_W EC.C_f0 EC.lam0 f0 * eps0
      ≤ regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0 :=
    topEner_mul_le_regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0
  exact ⟨le_trans h1 hM, le_trans h2 hM, le_trans h3 hM, le_trans h4 hM⟩

end

end Limit

end LandauDamping
