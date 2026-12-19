import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Multipliers
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.ShearInversion

/-!
# R8 Stage 4 — the everywhere physical Vlasov equation

The capstone of `_formalization/r8_classical_reconstruction.blueprint.md`: the classical
reconstruction

    F(t,x,v) = (2π)^{d/2}·( f⁰(v) + g(t, x − t·v, v) ),      g = profileReconstruction (â₀(t)) ,

satisfies `cleanLD.tex`'s displayed equation (`:99-102`)

    ∂_t F + v·∇_x F + E·∇_v F = 0

at **every** point of `(0,T) × 𝕋^d × ℝ^d`, with `E` the physical field
`E(t,x)_j = ∑_k Ê(t,k)_j e^{i k·x}` of `PhysicalPDE/Density.lean`.

## How the four ingredients meet

1. **The coefficient equation.**  `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` gives
   `∂_t â₀ = unregProfileRhs …`, and `JointRegularity/TimeDeriv.lean` transports it through the
   double inversion: `∂_t g` is the reconstruction of the right-hand side
   (`reconstructionProdFDeriv_apply_time`).
2. **The free-transport chain rule.**  `Φ(t,x,v) = (t, x − t·v, v)` has derivative
   `(τ,w,u) ↦ (τ, w − τ·v − t·u, u)`, so the *physical* transport direction `(1, v, 0)` pulls back
   to the *profile* direction `(1, 0, 0)` — the transport terms cancel exactly, which is the whole
   point of profile variables — and the physical velocity direction `(0,0,e_j)` pulls back to
   `(0, −t·e_j, e_j)`, whose symbol is `i(η − tk)_j`, i.e. `Limit.dtMul`
   (`Directional.dirMul_eq_dtMul`).
3. **The nonlinearity.**  `PhysicalPDE/ShearInversion.lean` turns the sheared convolution
   `shearDot t Ê u` into the pointwise product `∑_j (∑_l Ê(l)_j e^{i l·(z+tv)})·(inversion of u_j)`,
   and at `z = x − t·v` the bracket is exactly `E(t,x)_j`.
4. **The equilibrium.**  `gradVCoeff f⁰ 0 j` is the `w = 0` case of the directional symbol
   (`Directional.dirMul_eq_gradVCoeff`), so it is literally `∂_{v_j}` of the equilibrium's own
   inversion — and that inversion is independent of the position because `f⁰` is spatially
   homogeneous (`profileReconstruction_homogeneous`).

Everything then cancels termwise: the right-hand side of the profile equation is minus the sum of
the two field contractions, and the two contractions are exactly `E·∇_v F`.

## Conventions, as pinned

* **`2π`.**  The field in the statement is `Limit.physicalField`, the *unnormalized* series
  `∑_k Ê(t,k)_j e^{ik·x}`, which is `(2π)^{d/2}·Limit.bareField` (`physicalField_eq`).  That is
  forced by the shear inversion, which diagonalizes a plain lattice convolution and therefore
  produces the multiplicative character; see `PhysicalPDE/Modulation.lean`.  The **same** factor
  reappears on `classicalSolution`, and there it is not bookkeeping: the Vlasov equation is not
  invariant under `f ↦ λf`, so the rescaling that makes `physicalField` the solution's *own* field
  is unique, and it is `(2π)^{d/2}` — see that definition's docstring, and
  `Density.integral_normalized_pullbackReconstruction` for the identity `∫F dv = physicalDensity`
  that pins it.
* **Sign.**  `Ê = −i k Ŵ ρ̂` is P00's `eq:P00-field-fourier` and this repository's convention, i.e.
  `E = −∇(W ∗ ρ)`, the standard force `−∇φ`.  `cleanLD.tex` writes `E_f = ∇W ∗ (ρ − n₀)`, which is
  the same object at the kernel `−W`; `Density.texFieldCoeff_neg` records the identity, and the
  admissible class `‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ)}` is invariant under `W ↦ −W`, so the two readings of
  `thm:MV` are equivalent.
* **`ℂ`-valued.**  `MixedCoeffField` is complex and no Hermitian symmetry is landed for
  `limitCoeffRep`, so `F` is complex-valued and the equation is the complex one; the divergence is
  recorded as `MATH-R8-reconstruction-real-valued`.

## Interval and regime

The **open** horizon `(0,T)` — inherited from `hasDerivAt_limitCoeffRep`, since `limitCoeffRep` is
totalized by zero off `[0,T]` and a two-sided time derivative at the endpoints is not a statement
about the limit — and the whole fibre `𝕋^d × ℝ^d`.  No hypothesis beyond
`EpsilonLimitEquationSetup`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-! ## Linearity of the inversion, in the two forms the equation needs -/

/-- The inversion is odd.  Unconditional — `profileReconstruction_const_mul` at `c = −1`. -/
theorem profileReconstruction_neg (b : MixedCoeffField d d) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (fun k eta => -(b k eta)) z v = -profileReconstruction b z v := by
  have h := profileReconstruction_const_mul (-1 : ℂ) b z v
  have hfun : (fun (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) => (-1 : ℂ) * b k eta)
      = fun k eta => -(b k eta) := by
    funext k eta
    ring
  rw [hfun] at h
  rw [h]
  ring

/-- The inversion is additive, given termwise summability and integrability for both summands. -/
theorem profileReconstruction_add {b1 b2 : MixedCoeffField d d} (z : X d)
    (v : EuclideanSpace ℝ (Fin d))
    (hsum1 : ∀ eta : EuclideanSpace ℝ (Fin d),
      Summable (fun k : LatticeVec d => b1 k eta * fourierMode k z))
    (hsum2 : ∀ eta : EuclideanSpace ℝ (Fin d),
      Summable (fun k : LatticeVec d => b2 k eta * fourierMode k z))
    (hint1 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile b1 z eta * velocityMode eta v) volume)
    (hint2 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile b2 z eta * velocityMode eta v) volume) :
    profileReconstruction (fun k eta => b1 k eta + b2 k eta) z v
      = profileReconstruction b1 z v + profileReconstruction b2 z v := by
  have hlat : ∀ eta : EuclideanSpace ℝ (Fin d),
      latticeProfile (fun k xi => b1 k xi + b2 k xi) z eta
        = latticeProfile b1 z eta + latticeProfile b2 z eta := by
    intro eta
    rw [latticeProfile_def, latticeProfile_def, latticeProfile_def,
      ← (hsum1 eta).tsum_add (hsum2 eta)]
    exact tsum_congr fun k => by ring
  have hcongr : (∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile (fun k xi => b1 k xi + b2 k xi) z eta * velocityMode eta v)
      = ∫ eta : EuclideanSpace ℝ (Fin d),
          (latticeProfile b1 z eta * velocityMode eta v
            + latticeProfile b2 z eta * velocityMode eta v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
    dsimp only
    rw [hlat eta]
    ring
  rw [profileReconstruction_def, velocitySynthesis_def, hcongr, integral_add hint1 hint2,
    profileReconstruction_def, profileReconstruction_def, velocitySynthesis_def,
    velocitySynthesis_def]
  ring

/-! ## A spatially homogeneous field inverts to a position-free function -/

/-- The character at the zero mode is the bare normalization. -/
theorem fourierMode_zero (z : X d) :
    fourierMode (0 : LatticeVec d) z = (fourierModeNormalization d : ℂ) := by
  rw [fourierMode_def, mixedIntRealDot_def]
  simp

/-- The lattice series of a field supported at the zero mode collapses. -/
theorem latticeProfile_homogeneous {b : MixedCoeffField d d}
    (hb : ∀ k : LatticeVec d, k ≠ 0 → ∀ eta : EuclideanSpace ℝ (Fin d), b k eta = 0)
    (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile b z eta = (fourierModeNormalization d : ℂ) * b 0 eta := by
  rw [latticeProfile_def, tsum_eq_single 0 (fun k hk => by rw [hb k hk eta]; ring),
    fourierMode_zero]
  ring

/-- **A spatially homogeneous coefficient field inverts to a function of the velocity alone.**
This is what makes the equilibrium's contribution to the classical solution independent of `x`,
and hence what lets its `∇_v` be evaluated at any base position. -/
theorem profileReconstruction_homogeneous {b : MixedCoeffField d d}
    (hb : ∀ k : LatticeVec d, k ≠ 0 → ∀ eta : EuclideanSpace ℝ (Fin d), b k eta = 0)
    (z z' : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction b z v = profileReconstruction b z' v := by
  have hIntegral : (∫ eta : EuclideanSpace ℝ (Fin d),
      latticeProfile b z eta * velocityMode eta v) =
      ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile b z' eta * velocityMode eta v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
    dsimp only
    rw [latticeProfile_homogeneous hb z eta, latticeProfile_homogeneous hb z' eta]
  rw [profileReconstruction_def, profileReconstruction_def, velocitySynthesis_def,
    velocitySynthesis_def]
  exact congrArg (fun u : ℂ => (velocitySynthesisNormalization d : ℂ) * u) hIntegral

/-! ## The free-transport change of variables and its derivative -/

/-- The renorming `ℝ^d → 𝕋^d`-chart as a continuous linear map: the identity on `Fin d → ℝ`. -/
def euclideanToXL (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] X d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap

@[simp] theorem euclideanToXL_apply (v : EuclideanSpace ℝ (Fin d)) :
    euclideanToXL d v = euclideanToX v := rfl

/-- The position projection of the full variable. -/
def posProj (d : ℕ) : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d :=
  (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))).comp
    (ContinuousLinearMap.snd ℝ ℝ (X d × EuclideanSpace ℝ (Fin d)))

@[simp] theorem posProj_apply (q : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    posProj d q = q.2.1 := rfl

/-- **The free-transport change of variables** `(t, x, v) ↦ (t, x − t·v, v)`: the map that turns
the physical solution into its profile. -/
def freeTransportMap (d : ℕ) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) → (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
  fun q => (q.1, q.2.1 - q.1 • euclideanToX q.2.2, q.2.2)

/-- Its derivative, `(τ, w, u) ↦ (τ, w − τ·v − t·u, u)`. -/
def freeTransportFDeriv (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
  (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))).prod
    ((posProj d - (p.1 • ((euclideanToXL d).comp (velProj d))
        + (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))).smulRight
            (euclideanToXL d p.2.2))).prod (velProj d))

theorem hasFDerivAt_freeTransportMap (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (freeTransportMap d) (freeTransportFDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => q.1)
      (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))) p :=
    (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => q.2.1)
      (posProj d) p := (posProj d).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => euclideanToXL d q.2.2)
      ((euclideanToXL d).comp (velProj d)) p :=
    ((euclideanToXL d).comp (velProj d)).hasFDerivAt
  have h4 : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => q.2.2)
      (velProj d) p := (velProj d).hasFDerivAt
  have hsmul := h1.smul h3
  have hsub := h2.sub hsmul
  exact h1.prodMk (hsub.prodMk h4)

theorem freeTransportFDeriv_apply_transport (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    freeTransportFDeriv p ((1 : ℝ), euclideanToX p.2.2, (0 : EuclideanSpace ℝ (Fin d)))
      = ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d))) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show posProj d ((1 : ℝ), euclideanToX p.2.2, (0 : EuclideanSpace ℝ (Fin d)))
      - (p.1 • ((euclideanToXL d).comp (velProj d))
            ((1 : ℝ), euclideanToX p.2.2, (0 : EuclideanSpace ℝ (Fin d)))
          + (1 : ℝ) • euclideanToXL d p.2.2) = (0 : X d)
  simp
  right
  rfl

theorem freeTransportFDeriv_apply_velocity (p : ℝ × X d × EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    freeTransportFDeriv p ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
      = ((0 : ℝ), -p.1 • euclideanToX (EuclideanSpace.single j (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show posProj d ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
      - (p.1 • ((euclideanToXL d).comp (velProj d))
            ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
          + (0 : ℝ) • euclideanToXL d p.2.2)
    = -p.1 • euclideanToX (EuclideanSpace.single j (1 : ℝ))
  simp [neg_smul]

/-! ## The two shear summands of the profile equation, in a Gevrey class -/

/-- The equilibrium's amplitude is nonnegative — read off its own decay bound at `ξ = 0`. -/
theorem EpsilonLimitEquationSetup.C_f0_nonneg {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : 0 ≤ D.equil.C_f0 := by
  have h := D.norm_f0_zeroMode_exp_le (0 : EuclideanSpace ℝ (Fin d))
  rw [norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  exact le_trans (norm_nonneg _) h

theorem EpsilonLimitEquationSetup.jointConst_nonneg {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) : 0 ≤ D.jointConst := by
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  exact le_trans (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg)
    (le_max_left _ _)

theorem bgGevreyRate_pos {lam lam0 : ℝ} (hlam : 0 < lam) (hlam0 : 0 < lam0) :
    0 < bgGevreyRate lam lam0 := by
  rw [bgGevreyRate]
  have : (0 : ℝ) < min lam lam0 := lt_min hlam hlam0
  linarith

/-- **The background shear term is Gevrey.**  `RhsDecay.lean`'s bound plus `RhsClass.lean`'s fibre
continuity, at the setup's own data — the same discharge pattern as
`JointRegularity/RhsLimit.lean`'s. -/
theorem EpsilonLimitEquationSetup.hasMixedGevreyDecay_shearGradV {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasMixedGevreyDecay
      (shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitCoeffRep t) t) (gradVCoeff D.toEpsilonLimitSetup.f0 0))
      (bgGevreyConst d D.toEpsilonLimitSetup.C_W (gevreySupConst d P 0 D.toEpsilonLimitSetup.M)
        D.equil.C_f0 (lam P D.toEpsilonLimitSetup.T) D.equil.lam0 P.s D.toEpsilonLimitSetup.T)
      (bgGevreyRate (lam P D.toEpsilonLimitSetup.T) D.equil.lam0) P.s where
  lam_pos := bgGevreyRate_pos (lam_pos P D.toEpsilonLimitSetup.T) D.equil.hlam0
  s_pos := s_pos P
  fiber_cont := fun k =>
    continuous_shearDot_gradVCoeff_freq
      (fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
      D.continuous_f0_zeroMode t k
  norm_le := fun k eta => by
    have hC := D.toEpsilonLimitSetup.C 1 one_pos
    exact norm_shearDot_gradVCoeff_gevrey_le hC.hgam hC.hCW.le hC.hW
      (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg)
      (lam_pos P D.toEpsilonLimitSetup.T) (s_pos P) (s_le_one P)
      (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon ht m xi)
      (fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
      D.equil.hlam0 D.norm_f0_zeroMode_exp_le ht k eta

/-- **The quadratic shear term is Gevrey.** -/
theorem EpsilonLimitEquationSetup.hasMixedGevreyDecay_shearDtMul {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasMixedGevreyDecay
      (shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitCoeffRep t) t)
        (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)))
      (quadGevreyConst d D.toEpsilonLimitSetup.C_W (gevreySupConst d P 0 D.toEpsilonLimitSetup.M)
        (lam P D.toEpsilonLimitSetup.T) P.s D.toEpsilonLimitSetup.T)
      (lam P D.toEpsilonLimitSetup.T / 4) P.s where
  lam_pos := by have := lam_pos P D.toEpsilonLimitSetup.T; linarith
  s_pos := s_pos P
  fiber_cont := fun k => by
    have hC := D.toEpsilonLimitSetup.C 1 one_pos
    exact continuous_shearDot_dtMul_freq hC.hgam hC.hCW.le hC.hW
      (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg)
      (lam_pos P D.toEpsilonLimitSetup.T) (s_pos P) (s_le_one P)
      (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon ht m xi)
      (fun m => D.toEpsilonLimitSetup.continuous_limitCoeffRep_freq ht m) ht k
  norm_le := fun k eta => by
    have hC := D.toEpsilonLimitSetup.C 1 one_pos
    exact norm_shearDot_dtMul_gevrey_le hC.hgam hC.hCW.le hC.hW
      (gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg)
      (lam_pos P D.toEpsilonLimitSetup.T) (s_pos P) (s_le_one P)
      (fun m xi => D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon ht m xi)
      ht k eta

/-! ## The right-hand side, inverted -/

/-- **The profile equation's right-hand side, in physical space.**

Inverting `unregProfileRhs` at `α = 0` term by term: the sheared convolution against the field
becomes a pointwise product with the field's free-transport pullback
(`profileReconstruction_shearDot`), and the two multiplicands invert to the equilibrium's velocity
gradient and to `𝒟_t` of the profile. -/
theorem EpsilonLimitEquationSetup.profileReconstruction_rhsFamily {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (D.rhsFamily t) z v
      = -((∑ j : Fin d,
              physicalPullbackField D.toEpsilonLimitSetup.W
                (D.toEpsilonLimitSetup.limitCoeffRep t) t z v j
                * profileReconstruction (gradVCoeff D.toEpsilonLimitSetup.f0 0 j) z v)
          + ∑ j : Fin d,
              physicalPullbackField D.toEpsilonLimitSetup.W
                (D.toEpsilonLimitSetup.limitCoeffRep t) t z v j
                * profileReconstruction
                    (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t) j) z v) := by
  have hSX := D.hasMixedGevreyDecay_shearGradV ht
  have hSY := D.hasMixedGevreyDecay_shearDtMul ht
  have hE : ∀ j : Fin d, Summable (fun l : LatticeVec d =>
      ‖bareFieldCoeff D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t l j‖) :=
    fun j => D.toEpsilonLimitSetup.summable_norm_bareFieldCoeff_limit ht j
  have hgv : ∀ j : Fin d,
      HasMixedGevreyDecay (gradVCoeff D.toEpsilonLimitSetup.f0 0 j)
        (gradVGevreyConst D.equil.C_f0 D.equil.lam0 P.s) (D.equil.lam0 / 2) P.s :=
    fun j => hasMixedGevreyDecay_gradVCoeff D.equil.hlam0 (s_pos P) (s_le_one P)
      D.C_f0_nonneg (fun alpha m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
      D.continuous_f0_zeroMode D.norm_f0_zeroMode_exp_le j
  have hAt : HasMixedGevreyDecay (D.toEpsilonLimitSetup.limitCoeffRep t)
      D.jointConst D.jointRate P.s := D.hasMixedGevreyDecay_coeffFamily ht
  have hdt : ∀ j : Fin d,
      HasMixedGevreyDecay (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t) j)
        (dtMulConst D.jointConst D.jointRate P.s D.toEpsilonLimitSetup.T)
        (D.jointRate / 2) P.s := fun j => hAt.dtMul ht j
  have hrw : D.rhsFamily t = fun k eta =>
      -(shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
            (D.toEpsilonLimitSetup.limitCoeffRep t) t)
          (gradVCoeff D.toEpsilonLimitSetup.f0 0) k eta
        + shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W
            (D.toEpsilonLimitSetup.limitCoeffRep t) t)
          (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t)) k eta) := by
    funext k eta
    rw [EpsilonLimitEquationSetup.rhsFamily, unregProfileRhs_zero_eq]
    ring
  rw [hrw, profileReconstruction_neg,
    profileReconstruction_add z v
      (fun eta => hSX.summable_latticeTerm z eta) (fun eta => hSY.summable_latticeTerm z eta)
      (hSX.integrable_profileIntegrand (z, v)) (hSY.integrable_profileIntegrand (z, v)),
    profileReconstruction_shearDot hE hgv (by linarith [D.equil.hlam0]) (s_pos P)
      (gradVGevreyConst_nonneg D.C_f0_nonneg D.equil.hlam0 (s_pos P)),
    profileReconstruction_shearDot hE hdt (by have := D.jointRate_pos; linarith) (s_pos P)
      (dtMulConst_nonneg D.jointConst_nonneg D.jointRate_pos (s_pos P)
        D.toEpsilonLimitSetup.hT0)]
  rfl

/-! ## The classical solution and its joint derivative -/

/-- **The classical solution**

    F(t,x,v) = (2π)^{d/2}·( f⁰(v) + g(t, x − t·v, v) ) ,

the equilibrium's own double inversion plus the free-transport pullback of the reconstructed
profile, **rescaled by `(2π)^{d/2} = (fourierModeNormalization d)⁻¹`**.

⚠ **The factor is forced, and it is not cosmetic.**  The Vlasov equation is *not* invariant under
`f ↦ λf`: the field is linear in `f` and the nonlinear term is quadratic, so `λf` solves the
equation with field `λE[f]`, and matching that against `E[λf] = λE[f]` pins `λ`.  Here the field
that appears in the equation is `Limit.physicalField`, built from `bareTrace` directly, while the
density of the *unscaled* inversion is `∫ profileReconstruction … dv = (2π)^{-d/2}·physicalDensity`
(`PhysicalPDE/Inversion.lean`'s `integral_pullbackReconstruction` through
`Density.physicalDensity_eq`).  So `physicalField` is `(2π)^{d/2}` times the field of the unscaled
inversion, and the unique rescaling that makes `physicalField` the solution's **own** field — which
is what `cleanLD.tex`'s definition requires — is by `(2π)^{d/2}`.  The mismatch is exactly the
normalization `PeriodicSynthesis.fourierMode` carries and `Limit.bareFieldCoeff` does not.

The *equation* below is unconditional; what is conditional is the reading of `physicalField` as
`F`'s own field, since `∫F dv = physicalDensity` carries the velocity-integrability hypotheses of
`Density.integral_normalized_pullbackReconstruction` (`MATH-R8-velocity-integrability`).  The
scaling is fixed by that identity, so a reader who wants the interpretive claim owes those
hypotheses; a reader who wants only the displayed PDE at the displayed field owes nothing.

This is `cleanLD.tex`'s `F`, at its `ℂ`-valued codomain. -/
def EpsilonLimitEquationSetup.classicalSolution {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (t : ℝ) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (fourierModeNormalization d : ℂ)⁻¹ *
    (profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) v
      + profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep t)
          (x - t • euclideanToX v) v)

/-- Its joint `(t, x, v)`-derivative: the equilibrium's velocity derivative plus the profile's
joint derivative composed with the free-transport chain rule, at the same `(2π)^{d/2}`. -/
def EpsilonLimitEquationSetup.classicalSolutionFDeriv {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  (fourierModeNormalization d : ℂ)⁻¹ •
    ((profileReconstructionFDeriv (D.toEpsilonLimitSetup.f0 0) ((0 : X d), p.2.2)).comp
        ((0 : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod (velProj d))
      + (reconstructionProdFDeriv D.coeffFamily D.rhsFamily (freeTransportMap d p)).comp
          (freeTransportFDeriv p))

/-- The equilibrium's coefficient field is Gevrey, at the setup's own data. -/
theorem EpsilonLimitEquationSetup.hasMixedGevreyDecay_f0 {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) :
    HasMixedGevreyDecay (D.toEpsilonLimitSetup.f0 0)
      (D.equil.C_f0 * Real.exp D.equil.lam0) D.equil.lam0 P.s :=
  hasMixedGevreyDecay_f0Zero D.equil.hlam0 (s_pos P) (s_le_one P) D.C_f0_nonneg
    (fun alpha _m hm xi => D.toEpsilonLimitSetup.f0_eq_zero_of_ne alpha hm xi)
    D.continuous_f0_zeroMode D.norm_f0_zeroMode_exp_le

/-- **`F` is Fréchet differentiable in `(t, x, v)` jointly** at every interior horizon point. -/
theorem EpsilonLimitEquationSetup.hasFDerivAt_classicalSolution {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {p : ℝ × X d × EuclideanSpace ℝ (Fin d)}
    (hp : p.1 ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.classicalSolution q.1 q.2.1 q.2.2)
      (D.classicalSolutionFDeriv p) p := by
  have he : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      profileReconstruction (D.toEpsilonLimitSetup.f0 0) q.1 q.2)
      (profileReconstructionFDeriv (D.toEpsilonLimitSetup.f0 0) ((0 : X d), p.2.2))
      ((0 : X d), p.2.2) :=
    D.hasMixedGevreyDecay_f0.hasFDerivAt_profileReconstruction ((0 : X d), p.2.2)
  have hproj : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      ((0 : X d), q.2.2))
      ((0 : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod (velProj d)) p :=
    (hasFDerivAt_const (0 : X d) p).prodMk ((velProj d).hasFDerivAt)
  have h1 := he.comp p hproj
  have hG := D.hasFDerivAt_classicalReconstruction_prod (p := freeTransportMap d p) hp
  have h2 := hG.comp p (hasFDerivAt_freeTransportMap p)
  exact (h1.add h2).const_mul ((fourierModeNormalization d : ℂ)⁻¹)

/-! ## The everywhere physical PDE -/

/-- **Blueprint item 10, the capstone: the everywhere Vlasov equation.**

At every interior horizon time and every `(x, v)`,

    ∂_t F + v·∇_x F + E·∇_v F = 0 ,

written coordinate-free as `L(1, v, 0) + ∑_j E_j·L(0, 0, e_j) = 0` for the Fréchet derivative `L`
of `F` at `(t,x,v)` — `L(1, v, 0)` **is** `∂_t F + v·∇_x F` by linearity of the derivative, and
`L(0,0,e_j)` is `∂_{v_j}F`.

The hypothesis is `HasFDerivAt` at an arbitrary `L`, so the statement does not depend on how the
derivative is spelled; existence is `hasFDerivAt_classicalSolution`, and the derivative is unique.

`E` is `Limit.physicalField`, the unnormalized series `∑_k Ê(t,k)_j e^{ik·x}`, at this
repository's sign convention `Ê = −ikŴρ̂` — see the module docstring and
`Density.texFieldCoeff_neg`.  It is the field of `Limit.physicalDensity` *unconditionally* —
`bareFieldCoeff` is `−ikŴ` times `bareTrace` by definition — and `physicalDensity` is `∫F dv`
under the velocity-integrability hypotheses of
`Density.integral_normalized_pullbackReconstruction`.  The `(2π)^{d/2}` in `classicalSolution` is
what makes those two agree with **no further constant**, which is the scaling the equation forces;
see `MATH-R8-velocity-integrability` for what the second identification still owes. -/
theorem EpsilonLimitEquationSetup.vlasov_everywhere {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (x : X d)
    (v : EuclideanSpace ℝ (Fin d))
    {L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution q.1 q.2.1 q.2.2) L (t, x, v)) :
    L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
      + ∑ j : Fin d,
          physicalField D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t x j
            * L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0 := by
  classical
  have htIcc : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self ht
  set z : X d := x - t • euclideanToX v with hz
  have hAt : HasMixedGevreyDecay (D.coeffFamily t) D.jointConst D.jointRate P.s :=
    D.hasMixedGevreyDecay_coeffFamily htIcc
  have hRt : HasMixedGevreyDecay (D.rhsFamily t) D.jointConst D.jointRate P.s :=
    D.hasMixedGevreyDecay_rhsFamily htIcc
  have hLeq : L = D.classicalSolutionFDeriv (t, x, v) :=
    hL.unique (D.hasFDerivAt_classicalSolution (p := (t, x, v)) ht)
  -- the transport direction
  have htime : D.classicalSolutionFDeriv (t, x, v)
      ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
      = (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (D.rhsFamily t) z v := by
    rw [EpsilonLimitEquationSetup.classicalSolutionFDeriv, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    congr 1
    have hzero : ((0 : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod (velProj d))
        ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))) = 0 := rfl
    have hfd := freeTransportFDeriv_apply_transport (p := ((t, x, v) :
      ℝ × X d × EuclideanSpace ℝ (Fin d)))
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hzero, map_zero,
      zero_add, hfd]
    exact reconstructionProdFDeriv_apply_time hAt hRt
      (p := freeTransportMap d ((t, x, v) : ℝ × X d × EuclideanSpace ℝ (Fin d))) rfl
  -- the velocity directions
  have hvel : ∀ j : Fin d, D.classicalSolutionFDeriv (t, x, v)
      ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
      = (fourierModeNormalization d : ℂ)⁻¹ *
          (profileReconstruction (gradVCoeff D.toEpsilonLimitSetup.f0 0 j) (0 : X d) v
            + profileReconstruction (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t) j) z v) := by
    intro j
    rw [EpsilonLimitEquationSetup.classicalSolutionFDeriv, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    congr 1
    have hproj : ((0 : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod (velProj d))
        ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
        = ((0 : X d), EuclideanSpace.single j (1 : ℝ)) := rfl
    have hfd := freeTransportFDeriv_apply_velocity
      (p := ((t, x, v) : ℝ × X d × EuclideanSpace ℝ (Fin d))) j
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hproj, hfd]
    rw [profileReconstructionFDeriv_apply D.hasMixedGevreyDecay_f0 ((0 : X d), v)
        (0 : X d) (EuclideanSpace.single j (1 : ℝ)),
      dirMul_eq_gradVCoeff,
      reconstructionProdFDeriv_apply_space hAt hRt
        (p := freeTransportMap d ((t, x, v) : ℝ × X d × EuclideanSpace ℝ (Fin d))) rfl
        (-t • euclideanToX (EuclideanSpace.single j (1 : ℝ)))
        (EuclideanSpace.single j (1 : ℝ)),
      dirMul_eq_dtMul]
    rfl
  -- the field, evaluated on the characteristic
  have hfield : ∀ j : Fin d,
      physicalPullbackField D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t z v j
        = physicalField D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t x j := by
    intro j
    have hx : z + t • euclideanToX v = x := by rw [hz]; abel
    rw [physicalPullbackField, hx]
  -- the equilibrium term is position-free
  have hhom : ∀ j : Fin d,
      profileReconstruction (gradVCoeff D.toEpsilonLimitSetup.f0 0 j) (0 : X d) v
        = profileReconstruction (gradVCoeff D.toEpsilonLimitSetup.f0 0 j) z v := by
    intro j
    refine profileReconstruction_homogeneous (fun k hk eta => ?_) (0 : X d) z v
    rw [gradVCoeff_apply, D.toEpsilonLimitSetup.f0_eq_zero_of_ne 0 hk eta,
      D.toEpsilonLimitSetup.f0_eq_zero_of_ne (0 - Pi.single j 1) hk eta]
    ring
  rw [hLeq, htime, D.profileReconstruction_rhsFamily htIcc z v]
  have hsum : ∀ j : Fin d,
      physicalField D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep t) t x j
          * D.classicalSolutionFDeriv (t, x, v)
            ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
        = (fourierModeNormalization d : ℂ)⁻¹ *
            (physicalPullbackField D.toEpsilonLimitSetup.W
                (D.toEpsilonLimitSetup.limitCoeffRep t) t z v j
                * profileReconstruction (gradVCoeff D.toEpsilonLimitSetup.f0 0 j) z v
              + physicalPullbackField D.toEpsilonLimitSetup.W
                  (D.toEpsilonLimitSetup.limitCoeffRep t) t z v j
                  * profileReconstruction
                      (dtMul t (D.toEpsilonLimitSetup.limitCoeffRep t) j) z v) := by
    intro j
    rw [hvel j, hhom j, ← hfield j]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hsum j), ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end

end Limit

end LandauDamping
