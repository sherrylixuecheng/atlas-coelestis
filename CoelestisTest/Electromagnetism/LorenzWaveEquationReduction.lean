import Coelestis.Electromagnetism.LorenzWaveEquationReduction
import Physlib.Electromagnetism.Vacuum.HarmonicWave

/-! EL-52 tests: the Lorenz-gauge reduction for a linear potential in 1+1 dimensions.

With metric signs `η = (-1, 1)` and potential `A₀ = x₁`, `A₁ = x₀`, the gauge condition
`∂₀A₀ + ∂₁A₁ = 0` holds, the field component `F₀₁ = η₁∂₁A₀ - η₀∂₀A₁ = 2` is nonzero, and
the wave operator of the potential vanishes. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset

example (x : Fin 2 → ℝ) :
    (∑ i : Fin 2, pd (fun y => (-1 : ℝ) * pd (fun _ => 3) i y -
      pd (fun _ => 3) 0 y) i x) = 0 := by
  simp [pd]

example (x : Fin 2 → ℝ) : (∑ i : Fin 2, pd (fun _ => 3) i x) = 0 := by
  simp [pd]

/-- Partial derivatives of a coordinate function. -/
private lemma pd_coord {n : ℕ} (k j : Fin n) (x : Fin n → ℝ) :
    pd (fun y : Fin n → ℝ => y k) j x = (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
  rw [pd, (hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv] <;> rfl

private lemma pd_coord_fun {n : ℕ} (k j : Fin n) :
    pd (fun y : Fin n → ℝ => y k) j = fun _ => (Pi.single j (1 : ℝ) : Fin n → ℝ) k :=
  funext (pd_coord k j)

/-- Minkowski signs in 1+1 dimensions. -/
private def signs : Fin 2 → ℝ := ![-1, 1]

/-- The potential `A₀ = x₁`, `A₁ = x₀`. -/
private def potential (i : Fin 2) : (Fin 2 → ℝ) → ℝ := fun y => y (![1, 0] i)

private lemma potential_eq (i : Fin 2) : potential i = fun y => y (![1, 0] i) := rfl

private lemma potential_contDiff (i : Fin 2) : ContDiff ℝ 2 (potential i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (![1, 0] i)).contDiff

private lemma potential_lorenz : (fun x => ∑ i, pd (potential i) i x) = 0 := by
  funext x
  simp [potential_eq, pd_coord, Fin.sum_univ_two, Pi.single_apply]

/-- Known answer: the field component `F₀₁ = η₁ ∂₁A₀ - η₀ ∂₀A₁ = 1 + 1 = 2`. -/
example (x : Fin 2 → ℝ) :
    signs 1 * pd (potential 0) 1 x - signs 0 * pd (potential 1) 0 x = 2 := by
  norm_num [signs, potential_eq, pd_coord]

/-- Known answer: the wave operator of a linear potential vanishes. -/
example (x : Fin 2 → ℝ) : ∑ i, signs i * pd (pd (potential 0) i) i x = 0 := by
  simp [potential_eq, pd_coord_fun, pd]

/-- Non-vacuity witness: every hypothesis of `lorenz_field_divergence_wave` holds for the
linear Lorenz-gauge potential. -/
example (x : Fin 2 → ℝ) :
    (∑ i, pd (fun y => signs i * pd (potential 0) i y - signs 0 * pd (potential i) 0 y) i x) =
      ∑ i, signs i * pd (pd (potential 0) i) i x :=
  lorenz_field_divergence_wave signs potential potential_contDiff potential_lorenz 0 x

end Coelestis.Electromagnetism

/-! ### Appended tests: retarded potentials in Lorenz gauge (EL-08 restore)

Witness: in `1 + 1` dimensions, for a smooth bump `φ`, the current `J = (∂₁φ, −∂₀φ)` is smooth,
compactly supported and conserved (`∂₀∂₁φ − ∂₁∂₀φ = 0`). Known answer: the retarded potential
of the zero current is zero. -/

section RetardedLorenzTests

open Electromagnetism Minkowski SpaceTime
open scoped ContDiff

namespace Coelestis.Electromagnetism

private noncomputable def bumpW : ContDiffBump (0 : SpaceTime 1) := ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def currentW : LorentzCurrentDensity 1 := fun x =>
  ∂_ (Sum.inr 0) (⇑bumpW) x • Lorentz.Vector.basis (Sum.inl 0) -
    ∂_ (Sum.inl 0) (⇑bumpW) x • Lorentz.Vector.basis (Sum.inr 0)

private lemma bumpW_contDiff : ContDiff ℝ ∞ (⇑bumpW) := bumpW.contDiff

private lemma currentW_contDiff : ContDiff ℝ ∞ currentW := by
  unfold currentW
  apply ContDiff.sub
  · exact (SpaceTime.contDiff_deriv (M := ℝ) (n := ∞) (Sum.inr 0) (⇑bumpW)
      (by simpa using bumpW_contDiff)).smul contDiff_const
  · exact (SpaceTime.contDiff_deriv (M := ℝ) (n := ∞) (Sum.inl 0) (⇑bumpW)
      (by simpa using bumpW_contDiff)).smul contDiff_const

private lemma currentW_compact : HasCompactSupport currentW := by
  have h := bumpW.hasCompactSupport
  unfold currentW
  apply HasCompactSupport.sub
  · exact (h.fderiv_apply (𝕜 := ℝ) _).smul_right
  · exact (h.fderiv_apply (𝕜 := ℝ) _).smul_right

private lemma currentW_apply (x : SpaceTime 1) (μ : Fin 1 ⊕ Fin 1) :
    currentW x μ = ∂_ (Sum.inr 0) (⇑bumpW) x * (if Sum.inl 0 = μ then 1 else 0) -
      ∂_ (Sum.inl 0) (⇑bumpW) x * (if Sum.inr 0 = μ then 1 else 0) := by
  simp [currentW, Lorentz.Vector.basis_apply]

private lemma currentW_conserved (x : SpaceTime 1) :
    ∑ μ, ∂_ μ (fun y => currentW y μ) x = 0 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [currentW_apply]
  simp only [reduceCtorEq, ite_true, ite_false, mul_one, mul_zero, sub_zero, zero_sub]
  have hc := SpaceTime.deriv_commute (Sum.inl 0) (Sum.inr 0) (⇑bumpW)
    (bumpW_contDiff.of_le (by simp))
  have hneg : ∂_ (Sum.inr 0) (fun y => -∂_ (Sum.inl 0) (⇑bumpW) y) x =
      -∂_ (Sum.inr 0) (∂_ (Sum.inl 0) (⇑bumpW)) x := by
    rw [SpaceTime.deriv_eq, fderiv_fun_neg]
    rfl
  rw [hneg, show (fun y => ∂_ (Sum.inr 0) (⇑bumpW) y) = ∂_ (Sum.inr 0) (⇑bumpW) from rfl,
    congrFun hc x]
  ring

/-- The hypotheses of the Lorenz theorem hold together for a nonconstant conserved current. -/
example (x : SpaceTime 1) :
    ∑ μ, ∂_ μ (fun y => retardedPotential currentW currentW_contDiff currentW_compact y μ) x = 0 :=
  retardedPotential_lorenz currentW currentW_contDiff currentW_compact currentW_conserved x

/-- The wave equation holds componentwise for the same witness. -/
example (μ : Fin 1 ⊕ Fin 1) :
    (∑ ν, (minkowskiMatrix ν ν : ℝ) •
      ∂_ ν (∂_ ν (fun x => retardedPotential currentW currentW_contDiff currentW_compact x μ))) =
      fun x => currentW x μ :=
  (retardedPotential_wave_equation currentW currentW_contDiff currentW_compact μ).2.1

/-- Known answer: the retarded potential of the zero current vanishes. -/
example (d : ℕ) (x : SpaceTime d) (μ : Fin 1 ⊕ Fin d) :
    retardedPotential (0 : LorentzCurrentDensity d) contDiff_const HasCompactSupport.zero x μ = 0 := by
  have h0 : currentComponent (0 : LorentzCurrentDensity d) contDiff_const HasCompactSupport.zero μ
      = 0 := by
    apply Subtype.ext; apply Subtype.ext; funext y
    simp [currentComponent]
  change ((KleinGordon.Spacetime.realRetardedGreenOperator (d := d) 0).toLinearMap
    (currentComponent 0 contDiff_const HasCompactSupport.zero μ) : SpaceTime d → ℝ) x = 0
  rw [h0, map_zero]
  rfl

/-- Known answer: the current components are the coordinates of the current. -/
example (x : SpaceTime 1) (μ : Fin 1 ⊕ Fin 1) :
    (currentComponent currentW currentW_contDiff currentW_compact μ : SpaceTime 1 → ℝ) x =
      currentW x μ := rfl

end Coelestis.Electromagnetism

end RetardedLorenzTests

/-! ### Appended tests: existence of the Lorenz gauge (EL-07 restore)

Witness: in `1 + 1` dimensions the potential `A = φ e₀` built from a smooth bump `φ` is smooth
and has compactly supported divergence `∂₀φ`, which is not identically zero in general, so the
theorem produces a nontrivial gauge function. -/

section LorenzGaugeExistenceTests

open Electromagnetism ElectromagneticPotential Minkowski SpaceTime
open scoped ContDiff

namespace Coelestis.Electromagnetism

private noncomputable def bumpG : ContDiffBump (0 : SpaceTime 1) := ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def potentialG : ElectromagneticPotential 1 :=
  ⟨fun x => bumpG x • Lorentz.Vector.basis (Sum.inl 0)⟩

private lemma potentialG_contDiff : ContDiff ℝ ∞ potentialG :=
  bumpG.contDiff.smul contDiff_const

private lemma potentialG_div_compact :
    HasCompactSupport (fun x => ∑ μ, ∂_ μ (fun y => potentialG y μ) x) := by
  have hφ := bumpG.hasCompactSupport
  have hcomp : ∀ μ : Fin 1 ⊕ Fin 1,
      HasCompactSupport (fun x => ∂_ μ (fun y => potentialG y μ) x) := by
    intro μ
    have hc : HasCompactSupport (fun y => potentialG y μ) := by
      have : (fun y => potentialG y μ) = fun y => bumpG y * Lorentz.Vector.basis (Sum.inl 0) μ := by
        funext y; simp [potentialG]
      rw [this]
      exact hφ.mul_right
    exact hc.fderiv_apply (𝕜 := ℝ) _
  rw [show (fun x => ∑ μ, ∂_ μ (fun y => potentialG y μ) x) =
      ∑ μ, fun x => ∂_ μ (fun y => potentialG y μ) x by funext x; simp]
  exact Finset.sum_induction _ HasCompactSupport (fun _ _ h1 h2 => h1.add h2)
    HasCompactSupport.zero fun μ _ => hcomp μ

/-- The hypotheses hold together: a Lorenz-gauge representative of `φ e₀` exists. -/
example : ∃ χ : SpaceTime 1 → ℝ, ContDiff ℝ ∞ χ ∧
    tsupport χ ⊆ (causalRelation 1).causalFuture
      (tsupport (fun x => ∑ μ, ∂_ μ (fun y => potentialG y μ) x)) ∧
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ potentialG y μ) x = 0) ∧
    ∀ x, (gaugeTransform χ potentialG).toFieldStrength x = potentialG.toFieldStrength x :=
  lorenz_gauge_exists potentialG potentialG_contDiff potentialG_div_compact

/-- The past-compact version applies to the same witness: a compact support is past-compact. -/
example : ∃ χ : SpaceTime 1 → ℝ, ContDiff ℝ ∞ χ ∧
    tsupport χ ⊆ (causalRelation 1).causalFuture
      (tsupport (fun x => ∑ μ, ∂_ μ (fun y => potentialG y μ) x)) ∧
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ potentialG y μ) x = 0) ∧
    ∀ x, (gaugeTransform χ potentialG).toFieldStrength x = potentialG.toFieldStrength x :=
  lorenz_gauge_exists_of_pastCompact potentialG potentialG_contDiff
    ((causalRelation 1).isPastCompact_of_futureSupported (hasCompactCausalDiamonds 1)
      (isClosed_tsupport _) potentialG_div_compact (CausalRelation.subset_causalFuture _))

/-- Known answer: the divergence of `φ e₀` is `∂₀ φ`. -/
example (x : SpaceTime 1) :
    ∑ μ, ∂_ μ (fun y => potentialG y μ) x = ∂_ (Sum.inl 0) (⇑bumpG) x := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  have h0 : (fun y => potentialG y (Sum.inl 0)) = ⇑bumpG := by
    funext y; simp [potentialG, Lorentz.Vector.basis_apply]
  have h1 : (fun y => potentialG y (Sum.inr 0)) = fun _ => 0 := by
    funext y; simp [potentialG, Lorentz.Vector.basis_apply]
  rw [h0, h1]
  simp [SpaceTime.deriv_eq]

end Coelestis.Electromagnetism

end LorenzGaugeExistenceTests

/-! ### Appended tests: Lorenz gauge for every smooth potential (EL-52.6)

Witness: the linear potential `A = x⁰ e₀` in `1 + 1` dimensions is smooth, and its divergence is
the constant `1`, so its divergence is not compactly supported and EL-52.4 and EL-52.5 do not
apply; EL-52.6 still gives a Lorenz-gauge representative. -/

section LorenzGaugeSmoothTests

open Electromagnetism ElectromagneticPotential Minkowski SpaceTime
open scoped ContDiff

namespace Coelestis.Electromagnetism

private noncomputable def potentialL : ElectromagneticPotential 1 :=
  ⟨fun x => x (Sum.inl 0) • Lorentz.Vector.basis (Sum.inl 0)⟩

private lemma potentialL_contDiff : ContDiff ℝ ∞ potentialL :=
  (Lorentz.Vector.coordCLM (d := 1) (Sum.inl 0)).contDiff.smul contDiff_const

/-- Known answer: the divergence of `x⁰ e₀` is the constant `1`. -/
example (x : SpaceTime 1) : ∑ μ, ∂_ μ (fun y => potentialL y μ) x = 1 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  have h0 : (fun y => potentialL y (Sum.inl 0)) =
      ⇑(Lorentz.Vector.coordCLM (d := 1) (Sum.inl 0)) := by
    funext y; simp [potentialL, Lorentz.Vector.basis_apply, Lorentz.Vector.coordCLM_apply]
  have h1 : (fun y => potentialL y (Sum.inr 0)) = fun _ => 0 := by
    funext y; simp [potentialL, Lorentz.Vector.basis_apply]
  rw [h0, h1]
  simp [SpaceTime.deriv_eq, ContinuousLinearMap.fderiv, Lorentz.Vector.coordCLM_apply,
    Lorentz.Vector.basis_apply]

/-- The hypotheses hold together for a potential with non-compact divergence. -/
example : ∃ χ : SpaceTime 1 → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ potentialL y μ) x = 0) ∧
    ∀ x, (gaugeTransform χ potentialL).toFieldStrength x = potentialL.toFieldStrength x :=
  lorenz_gauge_exists_smooth potentialL potentialL_contDiff

end Coelestis.Electromagnetism

end LorenzGaugeSmoothTests

/-! ### Appended tests: the continuity bridge (EL-52.7 and EL-52.8)

Witnesses: a uniform static charge `J = e₀` satisfies the (t, x) continuity equation, and the
harmonic vacuum wave `harmonicWaveX` with zero current is a smooth three-dimensional Maxwell
solution, so both theorems apply. -/

section ContinuityBridgeTests

open Electromagnetism ElectromagneticPotential Minkowski SpaceTime
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- A uniform static charge satisfies the (t, x) continuity equation, hence `∂_μ J^μ = 0`. -/
example (c : SpeedOfLight) (x : SpaceTime 2) :
    ∑ μ, ∂_ μ (fun y => (fun _ => Lorentz.Vector.basis (Sum.inl 0) : LorentzCurrentDensity 2) y μ)
      x = 0 :=
  covariant_continuity_of_timeSpace c _ (differentiable_const _)
    (fun t y => by
      simp [LorentzCurrentDensity.chargeDensity, LorentzCurrentDensity.currentDensity,
        Lorentz.Vector.basis_apply, Time.deriv, Space.div, Space.deriv]) x

/-- The Maxwell hypothesis can hold: a harmonic vacuum wave with zero current. -/
example (𝓕 : FreeSpace) (x : SpaceTime 3) :
    ∑ μ, ∂_ μ (fun y => retardedPotential (0 : LorentzCurrentDensity 3) contDiff_const
      HasCompactSupport.zero y μ) x = 0 :=
  retardedPotential_lorenz_of_isExtrema (𝓕 := 𝓕)
    (harmonicWaveX 𝓕 1 (fun _ : Fin 2 => 1) (fun _ => 0)) 0
    (harmonicWaveX_contDiff _ 𝓕 1 _ _) contDiff_const HasCompactSupport.zero
    (harmonicWaveX_isExtrema 𝓕 1 one_ne_zero _ _) x

end Coelestis.Electromagnetism

end ContinuityBridgeTests
