import LandauDamping.Limit.EpsilonLimit.ZeroPad

/-! # Totalizing a varying-data construction on its scale window
The same zero profile works at every horizon. Only scales outside the construction window are
changed, so the initial approximation and every limit along positive scales are preserved.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff Topology
noncomputable section
variable {d : ℕ}

/-- The complete class supplies the older residual-taking constructor without extra inputs. -/
def RegClass.residual {P : LDParameters d} {eps q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} {S : RegProfileSolution P eps W}
    (C : RegClass P eps W q0 T M C_W gamma N S) :
    RegClassResidual P eps W q0 T M S where
  hbconj := C.hbconj
  hL2 := C.hL2
  hL2Top := C.hL2Top
  hfin := C.hfin
  hfinTop := C.hfinTop
  hboundMid := C.hboundMid
  hbound := C.hbound
  hl1L2 := C.hl1L2
  hf0 := C.hf0
  hf0meas := C.hf0meas
  hf0bound := C.hf0bound
  hf0boundOne := C.hf0boundOne
  hener := C.hener
  henerTop := C.henerTop

/-- Extend one window family to all positive scales at the same class constant and equilibrium.
No common initial datum is required. -/
theorem exists_padded_regClassFamily_of_window (P : LDParameters d)
    {q0 M C_W gamma epsMax : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hepsMax : 0 < epsMax) (EC : EquilibriumClass P W C_W f0)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hf0 : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, (S eps).f0 = f0)
    (hclass : ∀ T, 0 ≤ T → ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
      RegClass P eps W q0 T M C_W gamma N (S eps))
    (hvel : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ t, IsVelocityMomentFamily ((S eps).a t))
    (hreg : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ t k,
      ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
    (hconj : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ t k eta,
      (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
    (hgev : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ Twin, ∃ lwin Gwin, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
        GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha)) :
    ∃ Sp : ∀ eps : ℝ, RegProfileSolution P eps W,
      (∀ eps, (Sp eps).f0 = f0) ∧
      (∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, Sp eps = S eps) ∧
      (∀ eps, eps ∉ Set.Ioc (0 : ℝ) epsMax → ∀ t alpha,
        (Sp eps).a t alpha = 0) ∧
      (∀ T, 0 ≤ T → ∀ eps, 0 < eps → RegClass P eps W q0 T M C_W gamma N (Sp eps)) ∧
      (∀ eps t, IsVelocityMomentFamily ((Sp eps).a t)) ∧
      (∀ eps t k, ContDiff ℝ ∞ (fun zeta : X d => (Sp eps).a t 0 k (xToEuclidean zeta))) ∧
      (∀ eps t k eta, (Sp eps).a t 0 (-k) (-eta) = conj ((Sp eps).a t 0 k eta)) ∧
      (∀ eps Twin, ∃ lwin Gwin, lam P 0 < lwin ∧
        ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          GevBound lwin P.s Gwin ((Sp eps).a t alpha) ∧
          GevBound lwin P.s Gwin
            (regProfileRhs eps W (Sp eps).f0 t ((Sp eps).a t) alpha)) := by
  classical
  choose Z hZa hZf using fun eps => regProfileSolution_of_zeroMode P eps W
    (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) f0
    isVelocityMomentFamily_zero (fun _ => aestronglyMeasurable_const)
    (fun _ _ _ _ => rfl) EC.hf0vel EC.hf0hom
  let Sp : ∀ eps : ℝ, RegProfileSolution P eps W := fun eps =>
    if eps ∈ Set.Ioc (0 : ℝ) epsMax then S eps else Z eps
  have hon (eps : ℝ) (h : eps ∈ Set.Ioc (0 : ℝ) epsMax) : Sp eps = S eps := by
    simp only [Sp, if_pos h]
  have hoff (eps : ℝ) (h : eps ∉ Set.Ioc (0 : ℝ) epsMax) : Sp eps = Z eps := by
    simp only [Sp, if_neg h]
  have hz (eps t : ℝ) (alpha : Fin d → ℕ) : (Z eps).a t alpha = 0 := by
    rw [hZa eps]
    rfl
  refine ⟨Sp, ?_, hon, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hon eps h]; exact hf0 eps h
    · rw [hoff eps h]; exact hZf eps
  · intro eps h t alpha
    rw [hoff eps h, hz]
  · intro T hT eps heps
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hon eps h]; exact hclass T hT eps h
    · rw [hoff eps h]
      apply regClass_zeroProfile (hclass T hT epsMax ⟨hepsMax, le_rfl⟩) heps
        (fun t alpha => hz eps t alpha)
      rw [hZf eps, hf0 epsMax ⟨hepsMax, le_rfl⟩]
  · intro eps t
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hon eps h]; exact hvel eps h t
    · rw [hoff eps h, hZa eps]
      exact isVelocityMomentFamily_zero
  · intro eps t k
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hon eps h]; exact hreg eps h t k
    · rw [hoff eps h, hz]
      exact contDiff_const
  · intro eps t k eta
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hon eps h]; exact hconj eps h t k eta
    · rw [hoff eps h, hz]
      simp
  · intro eps Twin
    by_cases h : eps ∈ Set.Ioc (0 : ℝ) epsMax
    · rw [hon eps h]; exact hgev eps h Twin
    · rw [hoff eps h]
      exact gevWindow_zero P W (Z eps) (fun t alpha => hz eps t alpha) Twin

end
end LandauDamping.Limit
