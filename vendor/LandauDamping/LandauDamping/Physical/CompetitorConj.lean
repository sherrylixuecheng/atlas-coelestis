import LandauDamping.Physical.CompetitorProfileClass

/-!
# The competitor's coefficient field is Hermitian — `hbconj`

`Limit.UnregClassOn.hbconj` asks that the zeroth coefficient satisfy

    a(t, −k, −η) = conj (a(t, k, η)) ,

which is the Fourier-side form of "the distribution function is real".  That is blueprint item
19.18, and it is the **one** place the competitor's `hreal` field is spent.

## Why it is only bookkeeping

Both characters of the analysis map are conjugated by negating their frequency —
`e^{-i⟪−k,x⟫} = conj(e^{-i⟪k,x⟫})` and likewise in the velocity — so conjugating the whole
iterated integral and pulling the conjugation through (`MeasureTheory.integral_conj`, twice) turns
the coefficient at `(k, η)` into the coefficient at `(−k, −η)` of the conjugated profile.  If the
profile is real, that is the profile itself.  No integrability hypothesis is needed: at a
non-integrable integrand both Bochner integrals are the junk value `0`, whose conjugate is `0`.

## Faithfulness

**weaker on two counts, both about reality.**

* the competitor is additionally assumed real-valued —
  `Limit.PhysicalCompetitor.hreal`, a field of the bundle;
* **the equilibrium is additionally assumed real-valued** — `hf0real`, a hypothesis of the
  theorem itself and **not** a field of any bundle.  Blueprint item 19.18 does not list it; it is
  needed because `Limit.physProfile` subtracts `f⁰` pointwise, so a complex `f⁰` would spoil the
  reality of the profile even at a real competitor.  It is free at every intended call site
  (`cleanLD.tex`'s `f⁰` is a Maxwellian) and is the same pin as `hf0conj` in the coefficient
  layer.

`cleanLD.tex`'s `f` is a distribution function and is real by definition; the Lean carrier is
`ℂ`-valued and does not encode it.  Same class of pin as `hf0conj`/`hinconj`
(`MATH-P08-Wreal`); the constructed solution's own reality is separately open
(`MATH-R8-reconstruction-real-valued`).

## Regime

Every `d`, `K`, `L`, `T`, `t`, `k`, `η`; no class membership and no integrability.  No smallness,
no Gevrey, no `ε`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The two characters -/

/-- The velocity analysis map at a negated frequency is the conjugate of the map of the conjugate
profile.  Unconditional: both sides are Bochner integrals of pointwise-conjugate integrands. -/
theorem velocityAnalysis_conj (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis (fun v => (starRingEnd ℂ) (g v)) (-xi)
      = (starRingEnd ℂ) (velocityAnalysis g xi) := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin d),
      (starRingEnd ℂ) (g v) * Complex.exp (-(Complex.I * ((⟪-xi, v⟫ : ℝ) : ℂ)))
        = (starRingEnd ℂ) (g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))) := by
    intro v
    have hinner : ((⟪-xi, v⟫ : ℝ) : ℂ) = -((⟪xi, v⟫ : ℝ) : ℂ) := by
      rw [inner_neg_left]
      push_cast
      ring
    rw [map_mul, ← Complex.exp_conj, hinner, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring_nf
  rw [velocityAnalysis_def, velocityAnalysis_def]
  calc (∫ v : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (g v) * Complex.exp (-(Complex.I * ((⟪-xi, v⟫ : ℝ) : ℂ))))
      = ∫ v : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = (starRingEnd ℂ) (∫ v : EuclideanSpace ℝ (Fin d),
          g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))) := integral_conj

/-- The box coefficient at a negated mode is the conjugate of the coefficient of the conjugate
profile.  The normalizing constant is real, so it survives the conjugation unchanged. -/
theorem boxCoeff_conj (u : X d → ℂ) (k : LatticeVec d) :
    boxCoeff (fun x => (starRingEnd ℂ) (u x)) (-k) = (starRingEnd ℂ) (boxCoeff u k) := by
  have hconstr : (starRingEnd ℂ) (((fourierModeNormalization d : ℝ) : ℂ)⁻¹
        * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹)
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ := by
    rw [map_mul, map_inv₀, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
  have h1 : ∀ x : X d,
      (starRingEnd ℂ) (u x)
          * Complex.exp (-(Complex.I * ((∑ i, (((-k) i : ℤ) : ℝ) * x i : ℝ) : ℂ)))
        = (starRingEnd ℂ) (u x
            * Complex.exp (-(Complex.I * ((∑ i, ((k i : ℤ) : ℝ) * x i : ℝ) : ℂ)))) := by
    intro x
    have hsum : (∑ i, (((-k) i : ℤ) : ℝ) * x i) = -(∑ i, ((k i : ℤ) : ℝ) * x i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hneg : (((-k) i : ℤ) : ℝ) = -((k i : ℤ) : ℝ) := by
        simp
      rw [hneg]
      ring
    rw [map_mul, ← Complex.exp_conj, hsum]
    congr 2
    rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [boxCoeff_def, boxCoeff_def, map_mul, hconstr]
  congr 1
  calc (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        (starRingEnd ℂ) (u x)
          * Complex.exp (-(Complex.I * ((∑ i, (((-k) i : ℤ) : ℝ) * x i : ℝ) : ℂ))))
      = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          (starRingEnd ℂ) (u x
            * Complex.exp (-(Complex.I * ((∑ i, ((k i : ℤ) : ℝ) * x i : ℝ) : ℂ)))) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = (starRingEnd ℂ) (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          u x * Complex.exp (-(Complex.I * ((∑ i, ((k i : ℤ) : ℝ) * x i : ℝ) : ℂ)))) :=
        integral_conj

/-! ## The coefficient field -/

/-- **The analysis map of a real profile is Hermitian.** -/
theorem physCoeff_conj_of_real {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hreal : ∀ (z : X d) (v : EuclideanSpace ℝ (Fin d)), (starRingEnd ℂ) (u z v) = u z v)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff u (-k) (-eta) = (starRingEnd ℂ) (physCoeff u k eta) := by
  have hfib : ∀ x : X d, velocityAnalysis (u x) (-eta)
      = (starRingEnd ℂ) (velocityAnalysis (u x) eta) := by
    intro x
    have hc : (fun v : EuclideanSpace ℝ (Fin d) => (starRingEnd ℂ) (u x v)) = u x := by
      funext v
      exact hreal x v
    have h := velocityAnalysis_conj (u x) eta
    rwa [hc] at h
  have hfun : (fun x : X d => velocityAnalysis (u x) (-eta))
      = fun x : X d => (starRingEnd ℂ) (velocityAnalysis (u x) eta) := funext hfib
  rw [physCoeff_apply, physCoeff_apply, hfun, boxCoeff_conj]

/-- **Blueprint item 19.18 — the `hbconj` field.**

The competitor's zeroth coefficient is Hermitian, because the competitor is real-valued and the
equilibrium it subtracts is subtracted at every `(z, v)`.

**Faithfulness: weaker on two counts** — the competitor is additionally assumed real-valued
(`Limit.PhysicalCompetitor.hreal`) and so is the equilibrium (`hf0real`, a hypothesis of this
theorem that blueprint item 19.18 does not list).  See the module docstring.

Regime: every `d`, `K`, `L`, `T`, `t`, `k`, `η`; unconditional in every other respect. -/
theorem PhysicalCompetitor.physCompetitorFamily_conj {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hf0real : ∀ v : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (f0 v) = f0 v) (t : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily (physProfile f0 F t) 0 (-k) (-eta)
      = (starRingEnd ℂ) (physCompetitorFamily (physProfile f0 F t) 0 k eta) := by
  have hreal : ∀ (z : X d) (v : EuclideanSpace ℝ (Fin d)),
      (starRingEnd ℂ) (physProfile f0 F t z v) = physProfile f0 F t z v := by
    intro z v
    rw [physProfile_def, map_sub, H.hreal t (z + t • euclideanToX v) v, hf0real v]
  have hnu : (starRingEnd ℂ) ((fourierModeNormalization d : ℝ) : ℂ)
      = ((fourierModeNormalization d : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [physCompetitorFamily_zero]
  dsimp only
  rw [physCoeff_conj_of_real hreal k eta, map_mul, hnu]

end

end Limit

end LandauDamping
