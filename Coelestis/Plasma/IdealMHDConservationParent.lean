import Coelestis.Plasma.IdealMHDWholeSpaceConservation
import Coelestis.Plasma.IdealMHDInitialFluxAssembly
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# PL-06 · Decaying whole-space ideal MHD and material magnetic flux

For smooth compressible ideal MHD in units of magnetic permeability one,
normal components of the physical fluxes bounded by K/R³ on the faces of
cubes of radius R give a net outward flux bounded by 24K/R. The box
balances and exhaustion then identify the whole-space mass, momentum
and total energy at two times, assuming integrable endpoint densities.
The same Eulerian velocity and magnetic field give frozen magnetic flux
on transported patches from the initial divergence constraint.

The smooth fields and flow map are given. The result concerns the
listed spatial decay regime and material parametrizations.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Filter Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- The signed flux across a cube of radius R is bounded by 24K/R when
each normal flux component on the six faces is bounded by K/R³. -/
theorem mhd_cube_flux_bound (F : R3 → R3) (R K : ℝ) (hR : 0 < R)
    (hF : ∀ x j, |x j| = R → |F x j| ≤ K / R ^ 3) :
    |mhdBoxFlux (fun _ => -R) (fun _ => R) F| ≤ 24 * K / R := by
  let D : Set (Fin 2 → ℝ) := Icc (fun _ => -R) (fun _ => R)
  have hD : volume.real D = (2 * R) ^ 2 := by
    change (volume (Icc (fun _ : Fin 2 => -R) (fun _ => R))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => by linarith : (fun _ : Fin 2 => -R) ≤ fun _ => R)]
    simp
    ring
  have hFace (j : Fin 3) (r : ℝ) (hr : |r| = R) :
      |∫ y in D, F (j.insertNth r y) j| ≤ (K / R ^ 3) * (2 * R) ^ 2 := by
    rw [← Real.norm_eq_abs, ← hD]
    apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    intro y _
    rw [Real.norm_eq_abs]
    apply hF
    rwa [Fin.insertNth_apply_same]
  let T (j : Fin 3) :=
    (∫ y in D, F (j.insertNth R y) j) - ∫ y in D, F (j.insertNth (-R) y) j
  change |∑ j, T j| ≤ 24 * K / R
  calc
    |∑ j, T j| ≤ ∑ j, |T j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, 2 * ((K / R ^ 3) * (2 * R) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hPlus := hFace j R (abs_of_pos hR)
      have hMinus := hFace j (-R) (by rw [abs_neg, abs_of_pos hR])
      have hSub := norm_sub_le (∫ y in D, F (j.insertNth R y) j)
        (∫ y in D, F (j.insertNth (-R) y) j)
      simp only [Real.norm_eq_abs] at hSub
      dsimp only [T]
      linarith
    _ = 24 * K / R := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hR.ne']
      ring

private theorem integral_eq_of_cube_balances
    (q : ℝ → R3 → ℝ) (F : ℝ → R3 → R3) (s t K : ℝ)
    (hs : Integrable (q s)) (ht : Integrable (q t))
    (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| → |F τ x j| ≤ K / |x j| ^ 3)
    (hBox : ∀ R : ℝ, 0 < R → ∀ τ,
      HasDerivAt (fun v => ∫ x in Icc (fun _ => -R) (fun _ => R), q v x)
        (-mhdBoxFlux (fun _ => -R) (fun _ => R) (F τ)) τ) :
    (∫ x, q t x) = ∫ x, q s x := by
  let R (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  let D (n : ℕ) : Set R3 := Icc (fun _ => -R n) (fun _ => R n)
  have hR (n : ℕ) : 1 ≤ R n := by
    dsimp only [R]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hSet : Monotone D := by
    intro n m hnm
    have hnm' : R n ≤ R m := by
      dsimp only [R]
      exact_mod_cast Nat.succ_le_succ hnm
    exact Icc_subset_Icc (fun _ => neg_le_neg hnm') (fun _ => hnm')
  have hCover : (⋃ n, D n) = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    have hNR : (n : ℝ) ≤ R n := by
      dsimp only [R]
      exact_mod_cast Nat.le_succ n
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change (∀ j, -R n ≤ x j) ∧ (∀ j, x j ≤ R n)
    have hc (j : Fin 3) : |x j| ≤ R n :=
      (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans (hn.trans hNR)
    exact ⟨fun j => (abs_le.mp (hc j)).1, fun j => (abs_le.mp (hc j)).2⟩
  have hInt (τ : ℝ) (hτ : Integrable (q τ)) :
      Tendsto (fun n => ∫ x in D n, q τ x) atTop (𝓝 (∫ x, q τ x)) := by
    have h := tendsto_setIntegral_of_monotone (μ := (volume : Measure R3))
      (s := D) (fun _ => measurableSet_Icc) hSet hτ.integrableOn
    simpa [hCover] using h
  have hGap (n : ℕ) : ‖(∫ x in D n, q t x) - (∫ x in D n, q s x)‖ ≤
      (24 * K * ‖t - s‖) / R n := by
    have hRn : 0 < R n := lt_of_lt_of_le zero_lt_one (hR n)
    have hb (τ : ℝ) (hτ : τ ∈ uIcc s t) :
        ‖-mhdBoxFlux (fun _ => -R n) (fun _ => R n) (F τ)‖ ≤ 24 * K / R n := by
      rw [norm_neg, Real.norm_eq_abs]
      exact mhd_cube_flux_bound (F τ) (R n) K hRn fun x j hx => by
        have h := hDecay τ hτ x j (by simpa only [hx] using hR n)
        simpa only [hx] using h
    have hM := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ => (hBox (R n) hRn τ).hasDerivWithinAt) hb (left_mem_uIcc) (right_mem_uIcc)
    convert hM using 1
    ring
  have hZero : Tendsto (fun n => ‖(∫ x in D n, q t x) - (∫ x in D n, q s x)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) hGap
    exact (tendsto_const_div_atTop_nhds_zero_nat (24 * K * ‖t - s‖)).comp
      (tendsto_add_atTop_nat 1)
  have hNorm := tendsto_nhds_unique (((hInt t ht).sub (hInt s hs)).norm) hZero
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

/-- Decaying classical compressible ideal MHD conserves whole-space mass,
momentum, and energy and the flux through the transported material patch. -/
theorem ideal_mhd_decaying_conservation_and_frozen_flux
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 2 (Function.uncurry B))
    (ρt et : ℝ → R3 → ℝ) (ut Bt : ℝ → R3 → R3)
    (gρ gp ge : ℝ → R3 → R3) (A C : ℝ → R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ t x,
      HasDerivAt (fun s => ρ s x) (ρt t x) t ∧
      HasDerivAt (fun s => e s x) (et t x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut t x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt t x j) t))
    (hSpace : ∀ t x, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ t x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp t x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge t x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A t x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C t x i j) 0))
    (hPDE : ∀ t x,
      ρt t x + u t x ⬝ᵥ gρ t x + ρ t x * (A t x).trace = 0 ∧
      et t x + u t x ⬝ᵥ ge t x + (e t x + p t x) * (A t x).trace = 0 ∧
      (∀ i, ρ t x * (ut t x i + (A t x *ᵥ u t x) i) + gp t x i =
        (cartesianCurl (C t x) ⨯₃ B t x) i) ∧
      Bt t x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A t x) (C t x)))
    (hInductionFlux : ∀ t, ContDiff ℝ 2 (fun y => u t y ⨯₃ B t y))
    (t₀ : ℝ) (hInitial : ∀ x, (C t₀ x).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hFlow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ)
    (hIntegrable : ∀ τ ∈ ({s, t} : Set ℝ), Integrable (ρ τ) ∧
      (∀ i, Integrable (fun x => ρ τ x * u τ x i)) ∧
      Integrable (fun x => idealMHDEnergy (ρ τ x) (e τ x) (u τ x) (B τ x)))
    (K : ℝ)
    (hDecay : ∀ τ ∈ uIcc s t, ∀ x j, 1 ≤ |x j| →
      |ρ τ x * u τ x j| ≤ K / |x j| ^ 3 ∧
      (∀ i, |idealMHDMomentumFlux (ρ τ x) (p τ x) (u τ x) (B τ x) i j| ≤ K / |x j| ^ 3) ∧
      |idealMHDEnergyFlux (ρ τ x) (p τ x) (e τ x) (u τ x) (B τ x) j| ≤ K / |x j| ^ 3) :
    (∫ x, ρ t x) = (∫ x, ρ s x) ∧
    (∀ i : Fin 3, (∫ x, ρ t x * u t x i) = ∫ x, ρ s x * u s x i) ∧
    (∫ x, idealMHDEnergy (ρ t x) (e t x) (u t x) (B t x)) =
      (∫ x, idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x)) ∧
    (∫ z, (materialFluxFrame (B t (X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B s (X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  have hU (τ : ℝ) : Differentiable ℝ (u τ) := fun x =>
    ((hu.differentiable (by decide)) (τ, x)).comp x
      (hasFDerivAt_prodMk_right τ x).differentiableAt
  have hBSlice (τ : ℝ) : Differentiable ℝ (B τ) := fun x =>
    ((hB.differentiable (by decide)) (τ, x)).comp x
      (hasFDerivAt_prodMk_right τ x).differentiableAt
  have hMatrix (V : R3 → R3) (x : R3) (hV : DifferentiableAt ℝ V x)
      (D : Matrix (Fin 3) (Fin 3) ℝ)
      (hD : ∀ j i : Fin 3,
        HasDerivAt (fun r : ℝ => V (x + r • Pi.single j 1) i) (D i j) 0) :
      patchDeformationMatrix (fderiv ℝ V x) = D := by
    ext i j
    let E : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let v : R3 := Pi.single j 1
    have hPath : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      rw [hasDerivAt_pi]
      intro k
      change HasDerivAt (fun r : ℝ => x k + r * v k) (v k) 0
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
    have hEl := E.hasFDerivAt.comp x hV.hasFDerivAt
    have hLine := HasFDerivAt.comp_hasDerivAt_of_eq 0 hEl hPath (by simp)
    exact (hLine.unique (hD j i))
  have hA (τ : ℝ) (x : R3) :
      patchDeformationMatrix (fderiv ℝ (u τ) x) = A τ x :=
    hMatrix (u τ) x (hU τ x) (A τ x) fun j => (hSpace τ x j).2.2.2.1
  have hC (τ : ℝ) (x : R3) :
      patchDeformationMatrix (fderiv ℝ (B τ) x) = C τ x :=
    hMatrix (B τ) x (hBSlice τ x) (C τ x) fun j => (hSpace τ x j).2.2.2.2
  have hBT (τ : ℝ) (x : R3) : fderiv ℝ (Function.uncurry B) (τ, x) (1, 0) = Bt τ x := by
    have hJ : HasFDerivAt (Function.uncurry B)
        (fderiv ℝ (Function.uncurry B) (τ, x)) (τ, x) :=
      ((hB.differentiable (by decide)) (τ, x)).hasFDerivAt
    have hD := hJ.comp τ (hasFDerivAt_prodMk_left (𝕜 := ℝ) τ x)
    funext i
    let E : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (E.hasFDerivAt.comp τ hD).hasDerivAt.unique ((hTime τ x).2.2.2 i)
  have hInd (τ : ℝ) (x : R3) : fderiv ℝ (Function.uncurry B) (τ, x) (1, 0) =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u τ y ⨯₃ B τ y) x)) := by
    rw [hBT, induction_cross_fderiv_matrix _ _ _ (hU τ x) (hBSlice τ x), hA, hC]
    exact (hPDE τ x).2.2.2
  have hPartial (V : R3 → R3) (x : R3) (hV : DifferentiableAt ℝ V x) (i j : Fin 3) :
      torusPartial j (fun y => V y i) x = patchDeformationMatrix (fderiv ℝ V x) i j := by
    rw [torusPartial, fderiv_apply hV i]
    rfl
  have hTrace (τ : ℝ) (x : R3) : torusDiv (B τ) x = (C τ x).trace := by
    rw [← hC]
    simp only [torusDiv, Matrix.trace, Matrix.diag, hPartial _ _ (hBSlice τ x)]
  have hCurl (τ : ℝ) (x : R3) :
      torusCurl (fun y => u τ y ⨯₃ B τ y) x =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u τ y ⨯₃ B τ y) x)) := by
    simp only [torusCurl, cartesianCurl,
      hPartial _ _ ((hInductionFlux τ).differentiable (by decide) x)]
  have hDiv (τ : ℝ) (x : R3) : (C τ x).trace = 0 := by
    calc
      (C τ x).trace = torusDiv (B τ) x := (hTrace τ x).symm
      _ = torusDiv (B t₀) x := ideal_mhd_divergence_preserved (Function.uncurry B)
        (fun v y => u v y ⨯₃ B v y) hB hInductionFlux
        (fun v y => (hInd v y).trans (hCurl v y).symm) t₀ τ x
      _ = 0 := (hTrace t₀ x).trans (hInitial x)
  have hPDE' (τ : ℝ) (x : R3) :=
    And.intro (hPDE τ x).1 (And.intro (hPDE τ x).2.1 (And.intro (hDiv τ x) (hPDE τ x).2.2))
  have hME (R : ℝ) (hR : 0 < R) (τ : ℝ) :=
    ideal_mhd_box_momentum_energy (fun _ => -R) (fun _ => R) (fun _ => by linarith) τ
      ρ p e u B hρ hp he hu (hB.of_le (by norm_num))
      (ρt τ) (et τ) (ut τ) (Bt τ) (gρ τ) (gp τ) (ge τ) (A τ) (C τ)
      (fun x _ => hTime τ x) (fun x _ => hSpace τ x) (fun x _ => hPDE' τ x)
  have hs := hIntegrable s (by simp)
  have ht := hIntegrable t (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine integral_eq_of_cube_balances ρ (fun τ x j => ρ τ x * u τ x j) s t K
      hs.1 ht.1 (fun τ hτ x j hj => (hDecay τ hτ x j hj).1) ?_
    intro R hR τ
    exact ideal_mhd_box_mass_of_jets (fun _ => -R) (fun _ => R) (fun _ => by linarith)
      τ ρ u hρ hu (ρt τ) (gρ τ) (A τ) (fun x _ => (hTime τ x).1)
      (fun x _ j => ⟨(hSpace τ x j).1, (hSpace τ x j).2.2.2.1⟩)
      (fun x _ => (hPDE τ x).1)
  · intro i
    exact integral_eq_of_cube_balances (fun τ x => ρ τ x * u τ x i)
      (fun τ x j => idealMHDMomentumFlux (ρ τ x) (p τ x) (u τ x) (B τ x) i j)
      s t K (hs.2.1 i) (ht.2.1 i) (fun τ hτ x j hj => (hDecay τ hτ x j hj).2.1 i)
      (fun R hR τ => (hME R hR τ).1 i)
  · exact integral_eq_of_cube_balances (fun τ x => idealMHDEnergy (ρ τ x) (e τ x) (u τ x) (B τ x))
      (fun τ x j => idealMHDEnergyFlux (ρ τ x) (p τ x) (e τ x) (u τ x) (B τ x) j)
      s t K hs.2.2 ht.2.2 (fun τ hτ x j hj => (hDecay τ hτ x j hj).2.2)
      (fun R hR τ => (hME R hR τ).2)
  · exact ideal_mhd_flux_of_initial_solenoidality X u (Function.uncurry B) hX hU hB
      hInductionFlux hFlow t₀ (fun x => (congrArg Matrix.trace (hC t₀ x)).trans (hInitial x))
      hInd S hS m s t

end Coelestis.Plasma
