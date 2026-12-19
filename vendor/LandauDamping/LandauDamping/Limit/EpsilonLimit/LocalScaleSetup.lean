import LandauDamping.Limit.EpsilonLimit.ZeroPad

/-!
# R10 items 1–2 — the compactness interface on a punctured scale window

`Limit.EpsilonLimitSetup` asks for the analytic class, the pair licence and the pair energy input
at **every** positive regularization scale.  The `ε → 0` compactness argument never reads any of
them outside an arbitrarily small neighbourhood of `0`, and the construction that supplies them
(`Limit.exists_regClassFamily_uniform_of_classes`) produces them only on a window `(0, εmax]`,
because the epsilon-uniform constant is bought against the smallness threshold `eq:P13-eps0`.

`Limit.LocalScaleEpsilonLimitSetup` is that interface, corrected: every licence is asked on the
window only.  `Limit.LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup` returns the landed
bundle, with the out-of-window slots filled by the vanishing profile at the family's own
equilibrium (`Limit/EpsilonLimit/ZeroPad.lean`).  Every conclusion and every representative of the
landed bundle is unchanged on the window, hence unchanged in the limit: the padded family agrees
with the given one on `(0, εmax]`, and all of `EpsilonLimitSetup`'s consumers are statements on
the filter `𝓝[>] 0`.

## Two fields the landed bundle has and this one does not

`L` (the pair difference licence) and `henergy` (the pair energy input) are **derived**, not
stored: `Limit.regDiffLicense_of_class` produces the first from two classes, and
`Limit.regEnergyInput_of_gevWindowRhs` produces the second from two classes plus the two Gevrey
windows.  So the window-restricted `C` together with the window-restricted Gevrey envelope `hgev`
— both of which the construction supplies — carry them.  This is why `hgev` appears here where
the blueprint listed `L` and `henergy`: it is the datum that makes both derivable, *including at
the mixed pairs* (one in-window member, one padded member) that the landed bundle demands.

## Interval and regime

One horizon `T ≥ 0`; the punctured scale window `(0, εmax]` with `εmax > 0`; the retained
velocity-moment range `|α| ≤ ⌊m⌋`.  Nothing here is an estimate.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The interface -/

/-- **The epsilon-limit data, with every analytic licence asked on a punctured scale window.**

Identical to `Limit.EpsilonLimitSetup` plus the equation extension, except that:

* the window `εmax > 0` is part of the data;
* the class `C`, the conjugate symmetry, the order-`0` smoothness, the Gevrey envelope and the
  initial pinning are asked **only** on `(0, εmax]`;
* the pair licence and pair energy input are not asked at all — see the module docstring.

Interval and regime: the horizon `[0,T]`; the window `(0, εmax]`; the retained range `|α| ≤ ⌊m⌋`.

Faithfulness: exact (interface correction; regularity at arbitrarily large regularization scales
is absent from the source and unnecessary). -/
structure LocalScaleEpsilonLimitSetup (P : LDParameters d) where
  /-- The low Sobolev order of the compactness carrier. -/
  q0 : ℝ
  /-- The horizon. -/
  T : ℝ
  /-- The epsilon-uniform class constant. -/
  M : ℝ
  /-- The potential constant. -/
  C_W : ℝ
  /-- The potential decay exponent. -/
  gamma : ℝ
  /-- The remainder constant of the Cauchy estimate. -/
  CRem : ℝ
  /-- The right endpoint of the punctured scale window. -/
  epsMax : ℝ
  /-- The integer Sobolev order of the commutator estimate. -/
  N : ℕ
  /-- The interaction multiplier. -/
  W : LatticeVec d → ℂ
  /-- The scale-independent equilibrium. -/
  f0 : (Fin d → ℕ) → MixedCoeffField d d
  /-- The common initial coefficient family on the window. -/
  f_in : (Fin d → ℕ) → MixedCoeffField d d
  /-- The scale window is nondegenerate. -/
  hepsMax : 0 < epsMax
  /-- The scale family, total in the scale. -/
  S : ∀ eps : ℝ, RegProfileSolution P eps W
  /-- Every member carries the same equilibrium. -/
  hf0 : ∀ eps : ℝ, (S eps).f0 = f0
  /-- On the window, every member takes the same datum at `t = 0`. -/
  hinit : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta
  /-- On the window, the zeroth moment is conjugate-symmetric. -/
  hconj : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ (t : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)),
      (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta)
  /-- On the window, the order-`0` fibres are smooth in the position chart. -/
  hareg : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ (t : ℝ) (k : LatticeVec d),
    ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta))
  /-- On the window, the profile and its right-hand side carry a horizon-uniform Gevrey
  envelope.  This is the construction output that makes both pair licences derivable. -/
  hgev : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
    ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound lwin P.s Gwin ((S eps).a s alpha) ∧
        GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 s ((S eps).a s) alpha)
  /-- The analytic class, on the window only, at one scale-free constant. -/
  C : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, RegClass P eps W q0 T M C_W gamma N (S eps)
  /-- The horizon is forward. -/
  hT0 : 0 ≤ T
  /-- The remainder constant dominates the structural one. -/
  hconst : regRemConst d P q0 M C_W gamma N ≤ CRem
  /-- The shared equilibrium is admissible. -/
  equil : EquilibriumClass P W C_W f0

namespace LocalScaleEpsilonLimitSetup

variable {P : LDParameters d}

/-- The right endpoint of the window is in the window. -/
theorem epsMax_mem (D : LocalScaleEpsilonLimitSetup P) :
    D.epsMax ∈ Set.Ioc (0 : ℝ) D.epsMax := ⟨D.hepsMax, le_rfl⟩

/-- The shared equilibrium names velocity moments. -/
theorem hf0vel (D : LocalScaleEpsilonLimitSetup P) : IsVelocityMomentFamily D.f0 := by
  have h := (D.S D.epsMax).hf0vel
  rwa [D.hf0 D.epsMax] at h

/-- The shared equilibrium is spatially homogeneous. -/
theorem hf0hom (D : LocalScaleEpsilonLimitSetup P) :
    ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ eta : EuclideanSpace ℝ (Fin d), D.f0 alpha k eta = 0 := by
  have h := (D.S D.epsMax).hf0hom
  rwa [D.hf0 D.epsMax] at h

/-! ## The padded scale family -/

/-- The vanishing profile at the shared equilibrium, at an arbitrary scale. -/
def padSolution (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) :
    RegProfileSolution P eps D.W :=
  Classical.choose (regProfileSolution_of_zeroMode P eps D.W
    (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) D.f0
    isVelocityMomentFamily_zero (fun _ => aestronglyMeasurable_const)
    (fun _ _ _ _ => rfl) D.hf0vel D.hf0hom)

theorem padSolution_a (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) :
    (D.padSolution eps).a =
      fun (_ : ℝ) (_ : Fin d → ℕ) =>
        (fun _ _ => (0 : ℂ) : MixedCoeffField d d) :=
  (Classical.choose_spec (regProfileSolution_of_zeroMode P eps D.W
    (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) D.f0
    isVelocityMomentFamily_zero (fun _ => aestronglyMeasurable_const)
    (fun _ _ _ _ => rfl) D.hf0vel D.hf0hom)).1

theorem padSolution_a_apply (D : LocalScaleEpsilonLimitSetup P) (eps t : ℝ)
    (alpha : Fin d → ℕ) :
    (D.padSolution eps).a t alpha =
      fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ) := by
  rw [D.padSolution_a eps]

theorem padSolution_f0 (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) :
    (D.padSolution eps).f0 = D.f0 :=
  (Classical.choose_spec (regProfileSolution_of_zeroMode P eps D.W
    (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) D.f0
    isVelocityMomentFamily_zero (fun _ => aestronglyMeasurable_const)
    (fun _ _ _ _ => rfl) D.hf0vel D.hf0hom)).2

open Classical in
/-- **The scale family, totalized outside the window.**  On `(0, εmax]` it is the given family;
elsewhere it is the vanishing profile at the same equilibrium. -/
def paddedFamily (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) :
    RegProfileSolution P eps D.W :=
  if _h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax then D.S eps else D.padSolution eps

theorem paddedFamily_of_mem (D : LocalScaleEpsilonLimitSetup P) {eps : ℝ}
    (h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax) : D.paddedFamily eps = D.S eps := by
  classical
  simp only [paddedFamily, dif_pos h]

theorem paddedFamily_of_not_mem (D : LocalScaleEpsilonLimitSetup P) {eps : ℝ}
    (h : eps ∉ Set.Ioc (0 : ℝ) D.epsMax) : D.paddedFamily eps = D.padSolution eps := by
  classical
  simp only [paddedFamily, dif_neg h]

theorem paddedFamily_f0 (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) :
    (D.paddedFamily eps).f0 = D.f0 := by
  by_cases h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax
  · rw [D.paddedFamily_of_mem h]; exact D.hf0 eps
  · rw [D.paddedFamily_of_not_mem h]; exact D.padSolution_f0 eps

theorem paddedFamily_a_of_mem (D : LocalScaleEpsilonLimitSetup P) {eps : ℝ}
    (h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax) :
    (D.paddedFamily eps).a = (D.S eps).a := by
  rw [D.paddedFamily_of_mem h]

theorem paddedFamily_a_of_not_mem (D : LocalScaleEpsilonLimitSetup P) {eps : ℝ}
    (h : eps ∉ Set.Ioc (0 : ℝ) D.epsMax) (t : ℝ) (alpha : Fin d → ℕ) :
    (D.paddedFamily eps).a t alpha =
      fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ) := by
  rw [D.paddedFamily_of_not_mem h, D.padSolution_a_apply]

/-- **The analytic class holds at every positive scale of the padded family.**

On the window it is the given class; outside it is `Limit.regClass_zeroProfile` at the same
constant, transported from the class at the window's right endpoint. -/
theorem paddedFamily_class (D : LocalScaleEpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) :
    RegClass P eps D.W D.q0 D.T D.M D.C_W D.gamma D.N (D.paddedFamily eps) := by
  by_cases h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax
  · rw [D.paddedFamily_of_mem h]
    exact D.C eps h
  · rw [D.paddedFamily_of_not_mem h]
    refine regClass_zeroProfile (D.C D.epsMax D.epsMax_mem) heps
      (fun t alpha => D.padSolution_a_apply eps t alpha) ?_
    rw [D.padSolution_f0 eps, D.hf0 D.epsMax]

/-- **The Gevrey envelope holds at every positive scale of the padded family.** -/
theorem paddedFamily_gev (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) (Twin : ℝ) :
    ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((D.paddedFamily eps).a s alpha) ∧
          GevBound lwin P.s Gwin
            (regProfileRhs eps D.W (D.paddedFamily eps).f0 s ((D.paddedFamily eps).a s) alpha) := by
  by_cases h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax
  · rw [D.paddedFamily_of_mem h]
    exact D.hgev eps h Twin
  · rw [D.paddedFamily_of_not_mem h]
    exact gevWindow_zero P D.W (D.padSolution eps)
      (fun t alpha => D.padSolution_a_apply eps t alpha) Twin

/-- **The pair energy input at every positive pair of the padded family.** -/
theorem paddedFamily_energy (D : LocalScaleEpsilonLimitSetup P) {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') :
    RegEnergyInput P D.W D.q0 D.T (D.paddedFamily eps) (D.paddedFamily eps') :=
  regEnergyInput_of_gevWindowRhs (D.paddedFamily_class heps) (D.paddedFamily_class heps')
    ((D.paddedFamily_f0 eps).trans (D.paddedFamily_f0 eps').symm)
    (D.paddedFamily_gev eps) (D.paddedFamily_gev eps')

/-- **Interval integrability of the right-hand side at every positive scale.** -/
theorem paddedFamily_rhs_intervalIntegrable (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable
      (fun s => regProfileRhs eps D.W (D.paddedFamily eps).f0 s
        ((D.paddedFamily eps).a s) alpha k eta) volume 0 t := by
  by_cases h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax
  · rw [D.paddedFamily_of_mem h]
    exact regProfileRhs_intervalIntegrable_of_solution (D.S eps) (D.hareg eps h)
      (D.hgev eps h) ht halpha k eta
  · rw [D.paddedFamily_of_not_mem h]
    exact intervalIntegrable_regProfileRhs_zero P D.W (D.padSolution eps)
      (fun s beta => D.padSolution_a_apply eps s beta) ht halpha k eta

/-! ## The landed bundle -/

/-- **R10 item 2 — the landed epsilon-limit bundle from window-only licences.**

The scale family is the padded one, so it agrees with the given family on `(0, εmax]` and is the
vanishing profile outside.  Every field is discharged: the class and the two pair licences by the
three lemmas above, the initial Cauchy condition by
`Limit.tendsto_xlowNorm_initial_diff_of_common_datum_on` (the filter is at the origin, so both
scales are eventually in the window), the equilibrium admissibility by transport along
`paddedFamily_f0`, and the right-hand side's interval integrability by
`paddedFamily_rhs_intervalIntegrable`.

Interval and regime: as `Limit.EpsilonLimitEquationSetup` — the horizon `[0,T]` and the retained
range `|α| ≤ ⌊m⌋`.

Faithfulness: exact (interface refactor; all conclusions and representatives are unchanged). -/
def toEpsilonLimitEquationSetup (D : LocalScaleEpsilonLimitSetup P) :
    EpsilonLimitEquationSetup P where
  toEpsilonLimitSetup :=
    { q0 := D.q0
      T := D.T
      M := D.M
      C_W := D.C_W
      gamma := D.gamma
      CRem := D.CRem
      N := D.N
      W := D.W
      S := D.paddedFamily
      C := fun _eps heps => D.paddedFamily_class heps
      L := fun _eps _eps' heps heps' =>
        regDiffLicense_of_class (D.paddedFamily_class heps) (D.paddedFamily_class heps')
      hf0 := fun eps eps' => (D.paddedFamily_f0 eps).trans (D.paddedFamily_f0 eps').symm
      henergy := fun _eps _eps' heps heps' => D.paddedFamily_energy heps heps'
      hT0 := D.hT0
      hconst := D.hconst
      hdata := tendsto_xlowNorm_initial_diff_of_common_datum_on P D.q0 D.hepsMax
        D.paddedFamily (fun eps heps alpha => by
          rw [D.paddedFamily_of_mem heps]
          exact D.hinit eps heps alpha) }
  equil := by
    change EquilibriumClass P D.W D.C_W ((D.paddedFamily 0).f0)
    rw [D.paddedFamily_f0 0]
    exact D.equil
  rhs_intervalIntegrable := fun eps heps t ht alpha halpha k eta =>
    D.paddedFamily_rhs_intervalIntegrable eps ht.1 halpha k eta

@[simp] theorem toEpsilonLimitEquationSetup_S (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.S = D.paddedFamily := rfl

@[simp] theorem toEpsilonLimitEquationSetup_W (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.W = D.W := rfl

@[simp] theorem toEpsilonLimitEquationSetup_T (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.T = D.T := rfl

@[simp] theorem toEpsilonLimitEquationSetup_q0 (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.q0 = D.q0 := rfl

@[simp] theorem toEpsilonLimitEquationSetup_M (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.M = D.M := rfl

@[simp] theorem toEpsilonLimitEquationSetup_C_W (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.C_W = D.C_W := rfl

@[simp] theorem toEpsilonLimitEquationSetup_gamma (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.gamma = D.gamma := rfl

@[simp] theorem toEpsilonLimitEquationSetup_N (D : LocalScaleEpsilonLimitSetup P) :
    D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.N = D.N := rfl

theorem toEpsilonLimitEquationSetup_f0 (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ) :
    (D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.S eps).f0 = D.f0 :=
  D.paddedFamily_f0 eps

/-- On the window the bundle's family is the given one, at every time and multi-index. -/
theorem toEpsilonLimitEquationSetup_a_of_mem (D : LocalScaleEpsilonLimitSetup P) {eps : ℝ}
    (h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax) :
    (D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.S eps).a = (D.S eps).a :=
  D.paddedFamily_a_of_mem h

/-- The bundle's zeroth moment is conjugate-symmetric at **every** scale: on the window by
hypothesis, outside it because the padded profile vanishes. -/
theorem toEpsilonLimitEquationSetup_conj (D : LocalScaleEpsilonLimitSetup P) (eps : ℝ)
    (t : ℝ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta)
      = conj ((D.toEpsilonLimitEquationSetup.toEpsilonLimitSetup.S eps).a t 0 k eta) := by
  by_cases h : eps ∈ Set.Ioc (0 : ℝ) D.epsMax
  · change (D.paddedFamily eps).a t 0 (-k) (-eta) = conj ((D.paddedFamily eps).a t 0 k eta)
    rw [D.paddedFamily_a_of_mem h]
    exact D.hconj eps h t k eta
  · change (D.paddedFamily eps).a t 0 (-k) (-eta) = conj ((D.paddedFamily eps).a t 0 k eta)
    rw [D.paddedFamily_a_of_not_mem h]
    simp

end LocalScaleEpsilonLimitSetup

end

end Limit

end LandauDamping
