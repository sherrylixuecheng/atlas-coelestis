import LandauDamping.Book.Independent.PhysicalClassBridge
import LandauDamping.Physical.Competitor
import LandauDamping.Physical.CompetitorField
import LandauDamping.Physical.Inversion

/-! # Bridge from the independent physical competitor to the project carrier -/

namespace LandauDamping

open CylinderFourier Geometry MeasureTheory PeriodicBox PeriodicSynthesis

namespace IndepMV

open Limit

variable {d : ℕ}

/-- Absolutely summable torus synthesis coefficients are the mass-one Fourier coefficients of
the synthesized function. -/
theorem massOneCoeff_eq_of_torusSynthesis
    {c : (Fin d → ℤ) → ℂ} {rho : (Fin d → ℝ) → ℂ}
    (hsyn : IsTorusSynthesis c rho) (hsum : Summable fun k ↦ ‖c k‖)
    (k : Fin d → ℤ) :
    massOneCoeff rho k = c k := by
  have hmassEq : (volume : Measure (X d))
      (CylinderFourier.Internal.TorusBox.sourceBox d) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    have h := CylinderFourier.Internal.TorusBox.boxMeasure_univ d
    rwa [CylinderFourier.Internal.TorusBox.boxMeasure, Measure.restrict_apply_univ] at h
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict
      (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hmassEq]
    exact ENNReal.ofReal_lt_top
  have hFint : ∀ l : LatticeVec d, IntegrableOn
      (fun x : X d => c l * posChar l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      (CylinderFourier.Internal.TorusBox.sourceBox d) := by
    intro l
    have hc : Continuous (fun x : X d => c l * posChar l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) := by
      unfold posChar
      fun_prop
    refine Integrable.mono' (integrable_const ‖c l‖) hc.aestronglyMeasurable ?_
    filter_upwards with x
    simp [posChar, Complex.norm_exp]
  have hsumInt : Summable fun l : LatticeVec d =>
      ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖c l * posChar l x *
          Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖ := by
    refine hsum.mul_left ((2 * Real.pi) ^ d) |>.congr fun l => ?_
    have hn : (fun x : X d => ‖c l * posChar l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖) =
        fun _ => ‖c l‖ := by
      funext x
      simp [posChar, Complex.norm_exp]
    rw [hn, integral_const, measureReal_restrict_apply_univ,
      measureReal_def, hmassEq,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [massOneCoeff_def]
  have hrho : rho = fun x => ∑' l, c l * posChar l x := funext hsyn
  rw [hrho]
  rw [show (fun x : X d => (∑' l, c l * posChar l x) *
      Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) =
      fun x => ∑' l, c l * posChar l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) by
      funext x; rw [tsum_mul_right]]
  rw [← integral_tsum_of_summable_integral_norm hFint hsumInt, ← tsum_mul_left]
  have hterm : ∀ l : LatticeVec d,
      ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
          ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            c l * posChar l x *
              Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) =
        c l * (if k = l then 1 else 0) := by
    intro l
    have hdef := massOneCoeff_def (fun x : X d => c l * posChar l x) k
    have hmode : (fun x : X d => c l * posChar l x) =
        fun x => (c l * ((fourierModeNormalization d : ℝ) : ℂ)⁻¹) * fourierMode l x := by
      funext x
      rw [fourierMode_eq_latticeChar]
      change c l * latticeChar l x =
        c l * ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ *
          (((fourierModeNormalization d : ℝ) : ℂ) * latticeChar l x)
      rw [mul_assoc]
      calc
        c l * latticeChar l x = c l * latticeChar l x * 1 := by rw [mul_one]
        _ = _ := by rw [← mul_inv_cancel₀ (fourierModeNormalization_ne_zero_complex d)]; ring
    have hcoeff : massOneCoeff (fun x : X d => c l * posChar l x) k =
        c l * (if k = l then 1 else 0) := by
      rw [massOneCoeff_eq_nu_mul_boxCoeff]
      rw [hmode, boxCoeff_const_mul, boxCoeff_fourierMode]
      calc
        ((fourierModeNormalization d : ℂ) *
            ((c l * (fourierModeNormalization d : ℂ)⁻¹) *
              (if k = l then 1 else 0))) =
            (c l * (if k = l then 1 else 0)) *
              ((fourierModeNormalization d : ℂ) *
                (fourierModeNormalization d : ℂ)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (fourierModeNormalization_ne_zero_complex d), mul_one]
    exact hdef.symm.trans hcoeff
  rw [tsum_congr hterm, tsum_eq_single k (fun l hl => by
    rw [if_neg (Ne.symm hl), mul_zero]), if_pos rfl, mul_one]

private theorem periodicX2pi_of_update
    {G : (Fin d → ℝ) → ℂ}
    (hG : ∀ i x, G (Function.update x i (x i + 2 * Real.pi)) = G x) :
    PeriodicX2pi G := by
  intro n x
  have hcoord (i : Fin d) (m : ℤ) (y : Fin d → ℝ) :
      G (Function.update y i (y i + 2 * Real.pi * (m : ℝ))) = G y := by
    have hp : Function.Periodic (fun r : ℝ => G (Function.update y i r)) (2 * Real.pi) := by
      intro r
      simpa using hG i (Function.update y i r)
    have heq : y i + (m : ℝ) * (2 * Real.pi) =
        y i + 2 * Real.pi * (m : ℝ) := by ring
    rw [← heq]
    simpa using hp.int_mul m (y i)
  let shift : Finset (Fin d) → X d := fun s i =>
    if i ∈ s then 2 * Real.pi * (n i : ℝ) else 0
  have hs : ∀ s : Finset (Fin d), G (x + shift s) = G x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        congr 1
        funext i
        simp [shift]
    | @insert i s hi ih =>
        have heq : x + shift (insert i s) =
            Function.update (x + shift s) i ((x + shift s) i + 2 * Real.pi * (n i : ℝ)) := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [shift, hi]
          · simp [shift, hji]
        rw [heq, hcoord i (n i), ih]
  have hShift : shift Finset.univ = twoPiShift n := by
    funext i
    simp [shift, twoPiShift]
  rw [← hShift]
  exact hs Finset.univ

/-- An independently stated source competitor is a project physical competitor for the negated
kernel, which reconciles the source's positive Fourier field sign with the project convention. -/
theorem IsPhysicalCompetitor.toLimit
    {W : (Fin d → ℤ) → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat : ℝ → (Fin d → ℤ) → ℂ}
    {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (H : IsPhysicalCompetitor W T K L n0 F rhoHat Ehat) :
    Limit.PhysicalCompetitor (-W) T K L n0 f0 F := by
  rcases H with ⟨hper, hC1, hreal, hclass, hrho, hint, hmass,
    hsyn, hrhosum, hEdef, hEsum, hpde⟩
  refine
    { hper := fun t v => periodicX2pi_of_update (fun i x => hper t v i x)
      hC1 := hC1
      hreal := hreal
      hclass := fun t ht =>
        (memPhysicalHkEll_iff K L (F t)).1 (hclass.1 t ht)
      hcont := by
        simpa only [← physicalHkEllNorm_eq_physHkEllNorm] using
          IsPhysicalCompetitor.norm_continuous
            ⟨hper, hC1, hreal, hclass, hrho, hint, hmass,
              hsyn, hrhosum, hEdef, hEsum, hpde⟩
      hrho := hrho
      hmass := hmass
      hpde := ?_ }
  intro t ht x v
  obtain ⟨Lf, hLf, heq⟩ := hpde t ht x v
  refine ⟨Lf, hLf, ?_⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hrhocont : Continuous (fun y : X d =>
      ∫ w : EuclideanSpace ℝ (Fin d), F t y w) := by
    let atTime : X d → ℝ × X d := fun y => (t, y)
    have hAtTime : Continuous atTime := continuous_const.prodMk continuous_id
    have hMaps : Set.MapsTo atTime Set.univ (Set.Icc 0 T ×ˢ Set.univ) :=
      fun y _ => ⟨htIcc, Set.mem_univ y⟩
    rw [← continuousOn_univ]
    change ContinuousOn ((fun p : ℝ × X d => ∫ w : EuclideanSpace ℝ (Fin d), F p.1 p.2 w) ∘
      atTime) Set.univ
    exact hrho.comp hAtTime.continuousOn hMaps
  have hrhoint : Integrable (fun y : X d =>
      ∫ w : EuclideanSpace ℝ (Fin d), F t y w)
      (CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    integrable_boxMeasure_of_continuous hrhocont
  have hcoeff (k : LatticeVec d) (hk : k ≠ 0) :
      massOneCoeff (fun y : X d =>
        (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0) k = rhoHat t k := by
    rw [massOneCoeff_eq_nu_mul_boxCoeff]
    have hadd := boxCoeff_add_const_of_ne hrhoint (-n0) hk
    simp only [sub_eq_add_neg] at hadd ⊢
    rw [hadd, ← massOneCoeff_eq_nu_mul_boxCoeff,
      massOneCoeff_eq_of_torusSynthesis (hsyn t) (hrhosum t htIcc) k]
  have hfield (j : Fin d) :
      physFieldOfDensity (-W) (fun y : X d =>
        (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0) x j =
        ∑' k : LatticeVec d, Ehat t k j * posChar k x := by
    rw [physFieldOfDensity_def]
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · subst k
      simp [hEdef]
    · rw [hcoeff k hk, hEdef]
      change -(Complex.I * ((k j : ℝ) : ℂ) * (-W k)) * rhoHat t k *
          latticeChar k x =
        (Complex.I * ((k j : ℝ) : ℂ) * W k * rhoHat t k) * latticeChar k x
      ring
  have hv : FieldTrace.euclideanToX v = (fun i => v.ofLp i) := rfl
  simpa only [hfield, hv] using heq

end IndepMV

end LandauDamping
