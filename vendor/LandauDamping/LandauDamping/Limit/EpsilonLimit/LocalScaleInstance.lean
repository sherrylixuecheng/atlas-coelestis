import LandauDamping.Limit.EpsilonLimit.LocalScaleSetup

/-!
# R10 item 3 — the window interface, from the admissible classes

`Limit.exists_regClassFamily_uniform_of_classes` produces one scale family carrying the analytic
class on the window `(0, εmax]` at **every** horizon, together with the initial pinning, the
order-`0` conjugate symmetry and smoothness, and the horizon-uniform Gevrey envelope.  That is
exactly the field list of `Limit.LocalScaleEpsilonLimitSetup`, so the bundle is assembled here
with no further analysis.

The horizon is a *parameter of the returned function*, not of the existential: one and the same
scale family serves every horizon.  That is what makes the horizon family of
`Limit/EpsilonLimit/GlobalAssembly.lean` coherent — the limiting representatives of two horizons
are limits of the *same* net, hence equal, rather than two independently constructed objects that
must be compared by a uniqueness theorem.

Faithfulness: exact strengthening of the current public construction; no forcing-measurability,
signed-pairing, `RegClassQual`, extra-moment or provider antecedent is introduced.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **R10 item 3 — `Limit.LocalScaleEpsilonLimitSetup` from the admissible classes, at every
horizon at once.**

The binders are those of `Limit.exists_regClassFamily_uniform_of_classes` with the horizon
removed; the window `εmax` is chosen before the horizon, and the class constant is the
scale-free `Limit.regUniformConst`.  The last conjunct is the coherence that matters downstream:
the returned bundles differ only in their horizon field, sharing one scale family.

Interval and regime: every horizon `T ≥ 0`; the punctured scale window `(0, εmax]`; the retained
range `|α| ≤ ⌊m⌋`.

Faithfulness: **weaker** — inherits the disclosed departures of
`Limit.exists_regClassFamily_uniform_of_classes` verbatim, and nothing more. -/
theorem exists_localScaleEpsilonLimitSetup_of_classes (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (MD : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ topEpsStar d P C_W gamma EC.C_f0 EC.lam0 C_HL f0 →
        SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
        ∀ epsMax : ℝ, 0 < epsMax → epsMax ≤ 1 →
          epsMax ≤ Density.eps1 P
              (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
          ∃ D : ℝ → LocalScaleEpsilonLimitSetup P,
            (∀ T : ℝ, (D T).W = W)
              ∧ (∀ T : ℝ, (D T).q0 = q0)
              ∧ (∀ T : ℝ, (D T).C_W = C_W)
              ∧ (∀ T : ℝ, (D T).gamma = gamma)
              ∧ (∀ T : ℝ, (D T).N = N)
              ∧ (∀ T : ℝ, (D T).f0 = f0)
              ∧ (∀ T : ℝ, (D T).f_in = f_in)
              ∧ (∀ T : ℝ, (D T).epsMax = epsMax)
              ∧ (∀ T : ℝ, (D T).M = regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0)
              ∧ (∀ T : ℝ, 0 ≤ T → (D T).T = T)
              ∧ (∀ (T T' eps t : ℝ) (alpha : Fin d → ℕ),
                  ((D T).S eps).a t alpha = ((D T').S eps).a t alpha) := by
  classical
  obtain ⟨C_HL, hC0, hfam⟩ :=
    exists_regClassFamily_uniform_of_classes P htrace has hathr hq0 hN hCW hgam W hW hWconj
      EC IC MD GD hf0conj hinconj hNin hf0meas
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps0 hthr hsmall epsMax hMax0 hMax1 hMaxe
  obtain ⟨S, hSf0, hSinit, hSconj, hSareg, hSgev, hSC⟩ :=
    hfam eps0 heps0 hthr hsmall epsMax hMax0 hMax1 hMaxe
  refine ⟨fun T =>
    { q0 := q0
      T := max T 0
      M := regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0
      C_W := C_W
      gamma := gamma
      CRem := regRemConst d P q0
        (regUniformConst d P q0 C_W EC.C_f0 EC.lam0 eps0 f0) C_W gamma N
      epsMax := epsMax
      N := N
      W := W
      f0 := f0
      f_in := f_in
      hepsMax := hMax0
      S := S
      hf0 := hSf0
      hinit := hSinit
      hconj := hSconj
      hareg := hSareg
      hgev := hSgev
      C := hSC (max T 0) (le_max_right T 0)
      hT0 := le_max_right T 0
      hconst := le_rfl
      equil := EC },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro T hT; exact max_eq_left hT
  · intro _ _ _ _ _; rfl

end

end Limit

end LandauDamping
