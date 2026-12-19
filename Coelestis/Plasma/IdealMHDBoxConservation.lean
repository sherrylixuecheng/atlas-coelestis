import Coelestis.Plasma.IdealMHDLocalConservation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# PL-06 · Momentum and energy balances on fixed Cartesian boxes

For compressible ideal MHD with permeability one, the local energy
identities give the derivatives of momentum and total energy in a fixed
box as minus their outward surface fluxes. The conservative densities and fluxes are built
from the primitive variables. Their actual component derivatives are tied
to the first jets in the mass, internal-energy, momentum and induction
equations.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- Signed outward flux through the six faces. -/
noncomputable def mhdBoxFlux (a b : R3) (F : R3 → Fin 3 → ℝ) : ℝ :=
  ∑ j, ((∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F (j.insertNth (b j) y) j) -
    (∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), F (j.insertNth (a j) y) j))

/-- Transfer a local conservation law of a scalar density to the integrated
balance, differentiating the density under the volume integral. -/
theorem mhd_box_balance (a b : R3) (hab : a ≤ b) (t : ℝ)
    (q : ℝ → R3 → ℝ) (F : R3 → Fin 3 → ℝ)
    (hq : ContDiff ℝ 1 (Function.uncurry q)) (hF : Differentiable ℝ F)
    (hlocal : ∀ x ∈ Icc a b,
      (fderiv ℝ (fun s => q s x) t) 1 +
        ∑ j, fderiv ℝ F x (Pi.single j 1) j = 0) :
    HasDerivAt (fun s => ∫ x in Icc a b, q s x) (-mhdBoxFlux a b F) t := by
  let Q := fun x => fderiv ℝ (fun s => q s x) t
  have hdiff : HasFDerivAt (fun s => ∫ x in Icc a b, q s x) (∫ x in Icc a b, Q x) t :=
    hasFDerivAt_integral_of_contDiffOn (u := univ) (by simp) isCompact_Icc
      isCompact_Icc.measure_lt_top.ne Subset.rfl hq.contDiffOn
  have hqOn : ContDiffOn ℝ (0 + 1) (Function.uncurry q) (univ ×ˢ Icc a b) := hq.contDiffOn
  have hQ : ContinuousOn Q (Icc a b) :=
    ContinuousOn.uncurry_left (f := fun s x => fderiv ℝ (fun y => q y x) s)
      t (mem_univ t) (hqOn.fderiv_left isOpen_univ).continuousOn
  have hint : IntegrableOn Q (Icc a b) := hQ.integrableOn_compact isCompact_Icc
  have hIntDiv : IntegrableOn (fun x => ∑ j, fderiv ℝ F x (Pi.single j 1) j) (Icc a b) := by
    apply ((ContinuousLinearMap.apply ℝ ℝ 1).integrable_comp hint).neg.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change -(Q x 1) = _
    linarith [hlocal x hx]
  have hGauss := integral_divergence_of_hasFDerivAt_off_countable a b hab F (fderiv ℝ F)
    ∅ countable_empty hF.continuous.continuousOn (fun x _ => (hF x).hasFDerivAt) hIntDiv
  apply hdiff.hasDerivAt.congr_deriv
  rw [ContinuousLinearMap.integral_apply hint]
  change (∫ x in Icc a b, Q x 1) = -mhdBoxFlux a b F
  unfold mhdBoxFlux
  rw [← hGauss, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change Q x 1 = -(∑ j, fderiv ℝ F x (Pi.single j 1) j)
  linarith [hlocal x hx]

/-- Momentum flux in direction `j` for component `i`, including magnetic stress. -/
noncomputable def idealMHDMomentumFlux (ρ p : ℝ) (u B : R3) (i j : Fin 3) : ℝ :=
  ρ * u i * u j - B i * B j + if i = j then p + (B ⬝ᵥ B) / 2 else 0

/-- Conservative momentum and total energy on a fixed box. The hypotheses
on the primitive jets are pointwise and the time slice is arbitrary. -/
theorem ideal_mhd_momentum_energy_box_balance
    (a b : R3) (hab : a ≤ b) (t : ℝ)
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 1 (Function.uncurry B))
    (ρt et : R3 → ℝ) (ut Bt : R3 → R3)
    (gρ gp ge : R3 → R3) (A C : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ x ∈ Icc a b,
      HasDerivAt (fun s => ρ s x) (ρt x) t ∧
      HasDerivAt (fun s => e s x) (et x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt x j) t))
    (hSpace : ∀ x ∈ Icc a b, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C x i j) 0))
    (hPDE : ∀ x ∈ Icc a b,
      ρt x + u t x ⬝ᵥ gρ x + ρ t x * (A x).trace = 0 ∧
      et x + u t x ⬝ᵥ ge x + (e t x + p t x) * (A x).trace = 0 ∧
      (C x).trace = 0 ∧
      (∀ i, ρ t x * (ut x i + (A x *ᵥ u t x) i) + gp x i =
        (cartesianCurl (C x) ⨯₃ B t x) i) ∧
      Bt x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A x) (C x))) :
    (∀ i : Fin 3, HasDerivAt (fun s => ∫ x in Icc a b, ρ s x * u s x i)
      (-mhdBoxFlux a b (fun x j => idealMHDMomentumFlux (ρ t x) (p t x) (u t x) (B t x) i j)) t) ∧
    HasDerivAt (fun s => ∫ x in Icc a b, idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x))
      (-mhdBoxFlux a b (fun x j => idealMHDEnergyFlux (ρ t x) (p t x) (e t x) (u t x) (B t x) j)) t := by
  have hChart (x : R3) (j : Fin 3) :
      HasDerivAt (fun s : ℝ => x + s • Pi.single j 1) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hFluxLine (F : R3 → R3) (hF : Differentiable ℝ F) (x : R3) (j : Fin 3) :
      HasDerivAt (fun s : ℝ => F (x + s • Pi.single j 1) j)
        (fderiv ℝ F x (Pi.single j 1) j) 0 := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
    have hd := (L.hasFDerivAt.comp x (hF x).hasFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) (hChart x j) (by simp)
    simpa [L, Function.comp_def] using hd
  have hρx := hρ.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x : R3 => (t, x)))
  have hpx := hp.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x : R3 => (t, x)))
  have hex := he.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x : R3 => (t, x)))
  have hux := hu.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x : R3 => (t, x)))
  have hBx := hB.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x : R3 => (t, x)))
  simp only [Function.comp_def, Function.uncurry] at hρx hpx hex hux hBx
  have hρd : Differentiable ℝ (fun x => ρ t x) := hρx.differentiable one_ne_zero
  have hpd : Differentiable ℝ (fun x => p t x) := hpx.differentiable one_ne_zero
  have hed : Differentiable ℝ (fun x => e t x) := hex.differentiable one_ne_zero
  have hud (x : R3) (i : Fin 3) : DifferentiableAt ℝ (fun y => u t y i) x :=
    differentiableAt_pi.mp (hux.differentiable one_ne_zero x) i
  have hBd (x : R3) (i : Fin 3) : DifferentiableAt ℝ (fun y => B t y i) x :=
    differentiableAt_pi.mp (hBx.differentiable one_ne_zero x) i
  constructor
  · intro i
    let q := fun s x => ρ s x * u s x i
    let F := fun x j => idealMHDMomentumFlux (ρ t x) (p t x) (u t x) (B t x) i j
    have hq : ContDiff ℝ 1 (Function.uncurry q) := by
      simp only [q, Function.uncurry] at hρ hu ⊢
      fun_prop
    have hF : Differentiable ℝ F := by
      intro x
      rw [differentiableAt_pi]
      intro j
      by_cases hij : i = j
      · simp only [F, idealMHDMomentumFlux, if_pos hij, dotProduct, Fin.sum_univ_three]
        fun_prop
      · simp only [F, idealMHDMomentumFlux, if_neg hij]
        fun_prop
    apply mhd_box_balance a b hab t q F hq hF
    intro x hx
    obtain ⟨hρt, _, hut, _⟩ := hTime x hx
    obtain ⟨hm, hi, hs, hmom, hind⟩ := hPDE x hx
    have hqTime : HasDerivAt (fun s => ρ s x * u s x i)
        (ρt x * u t x i + ρ t x * ut x i) t := hρt.mul (hut i)
    change (fderiv ℝ (fun s => ρ s x * u s x i) t) 1 + _ = 0
    rw [hqTime.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply_one]
    have hFlux (j : Fin 3) :
        fderiv ℝ F x (Pi.single j 1) j =
          gρ x j * u t x i * u t x j + ρ t x * A x i j * u t x j +
            ρ t x * u t x i * A x j j -
            (C x i j * B t x j + B t x i * C x j j) +
            (if i = j then gp x j + ∑ k, B t x k * C x k j else 0) := by
      obtain ⟨hρj, hpj, _, huj, hBj⟩ := hSpace x hx j
      have hline := hFluxLine F hF x j
      have hprod := ((hρj.mul (huj i)).mul (huj j)).sub ((hBj i).mul (hBj j))
      by_cases hij : i = j
      · have hB₂ := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hBj k).mul (hBj k)
        have hsum := hprod.add (hpj.add (hB₂.div_const 2))
        rw [if_pos hij]
        have hh := hline.deriv.symm.trans
          (hsum.congr_of_eventuallyEq (f₁ := fun s : ℝ => F (x + s • Pi.single j 1) j)
            (Filter.Eventually.of_forall fun s => by
              simp [F, idealMHDMomentumFlux, hij, dotProduct])).deriv
        simp [F, idealMHDMomentumFlux, hij, dotProduct, Fin.sum_univ_three] at hh ⊢ <;>
          linear_combination hh
      · rw [if_neg hij, add_zero]
        have hh := hline.deriv.symm.trans
          (hprod.congr_of_eventuallyEq (f₁ := fun s : ℝ => F (x + s • Pi.single j 1) j)
            (Filter.Eventually.of_forall fun s => by simp [F, idealMHDMomentumFlux, hij])).deriv
        simp [F, idealMHDMomentumFlux, hij] at hh ⊢ <;> linear_combination hh
    simp_rw [hFlux]
    have hdiag : (∑ j : Fin 3, if i = j then gp x j + ∑ k, B t x k * C x k j else 0) =
        gp x i + ∑ k, B t x k * C x k i := by simp
    rw [Finset.sum_add_distrib, hdiag]
    have hloc := (ideal_mhd_local_momentum_energy (ρ t x) (p t x) (e t x) (ρt x) (et x)
      (u t x) (B t x) (ut x) (Bt x) (gρ x) (gp x) (ge x) (A x) (C x) hm hi hs hmom hind).1 i
    linarith
  · let q := fun s x => idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x)
    let F := fun x j => idealMHDEnergyFlux (ρ t x) (p t x) (e t x) (u t x) (B t x) j
    have hq : ContDiff ℝ 1 (Function.uncurry q) := by
      simp only [q, Function.uncurry, idealMHDEnergy, dotProduct, Fin.sum_univ_three]
      fun_prop
    have hF : Differentiable ℝ F := by
      intro x
      rw [differentiableAt_pi]
      intro j
      simp only [F, idealMHDEnergyFlux, idealMHDEnergy, dotProduct, Fin.sum_univ_three]
      fun_prop
    apply mhd_box_balance a b hab t q F hq hF
    intro x hx
    obtain ⟨hρt, het, hut, hBt⟩ := hTime x hx
    obtain ⟨hm, hi, hs, hmom, hind⟩ := hPDE x hx
    have hqTime := ideal_mhd_energy_derivative (fun s => ρ s x) (fun s => e s x)
      (fun s => u s x) (fun s => B s x) t (ρt x) (et x) (ut x) (Bt x) hρt het hut hBt
    change (fderiv ℝ (fun s => idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x)) t) 1 + _ = 0
    rw [hqTime.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply_one]
    have hFlux (j : Fin 3) :
      fderiv ℝ F x (Pi.single j 1) j =
        (idealMHDEnergyVariation (ρ t x) (gρ x j) (ge x j) (u t x) (B t x)
           (fun i => A x i j) (fun i => C x i j) + gp x j + B t x ⬝ᵥ (fun i => C x i j)) * u t x j +
        (idealMHDEnergy (ρ t x) (e t x) (u t x) (B t x) + p t x +
          (B t x ⬝ᵥ B t x) / 2) * A x j j -
        ((((fun i => A x i j) ⬝ᵥ B t x) + (u t x ⬝ᵥ (fun i => C x i j))) * B t x j +
          (u t x ⬝ᵥ B t x) * C x j j) := by
      obtain ⟨hρj, hpj, hej, huj, hBj⟩ := hSpace x hx j
      have hline := hFluxLine F hF x j
      have hf := ideal_mhd_energy_flux_derivative (fun s => ρ t (x + s • Pi.single j 1))
        (fun s => p t (x + s • Pi.single j 1)) (fun s => e t (x + s • Pi.single j 1))
        (fun s => u t (x + s • Pi.single j 1)) (fun s => B t (x + s • Pi.single j 1))
        0 (gρ x j) (gp x j) (ge x j) (fun i => A x i j) (fun i => C x i j) j hρj hpj hej huj hBj
      simpa [F] using hline.deriv.symm.trans hf.deriv
    simp_rw [hFlux]
    exact (ideal_mhd_local_momentum_energy (ρ t x) (p t x) (e t x) (ρt x) (et x)
      (u t x) (B t x) (ut x) (Bt x) (gρ x) (gp x) (ge x) (A x) (C x) hm hi hs hmom hind).2

end Coelestis.Plasma
