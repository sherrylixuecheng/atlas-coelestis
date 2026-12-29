import CoelestisShared.SimpleEigenpairBranch

/-!
# QM-07 · A local eigenbranch at a simple first-order split

In a finite-dimensional real block eigenproblem, the unperturbed operator
acts by the scalar E₀ on the first block and has no E₀ eigenvector on the
complementary block. A simple eigenvalue of the perturbation compressed to
the first block gives a local eigenbranch of the full perturbed operator.
The complement can mix with the separated level.

This is a C¹ existence theorem at a specified simple first-order split.
It does not require a supplied eigenbranch. Repeated first-order shifts
and general complex analytic diagonalization remain outside this version.
-/

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace ContDiff

namespace Coelestis.QuantumFoundations

variable {G Q : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem simpleSplit_scalar_fixedPoint (f : ℝ × ℝ → ℝ) (ν : ℝ)
    (hF : ContDiffAt ℝ 1 f (0, ν))
    (hAxis : ∀ᶠ m in 𝓝 ν, f (0, m) = ν) :
    ∃ m : ℝ → ℝ, m 0 = ν ∧ ContDiffAt ℝ 1 m 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (t, m t) = m t := by
  let F (p : ℝ × ℝ) := f p - p.2
  have hFc : ContDiffAt ℝ 1 F (0, ν) := hF.sub contDiffAt_snd
  have h0 : F (0, ν) = 0 := sub_eq_zero.mpr hAxis.self_of_nhds
  have hDerivF : HasDerivAt (fun m : ℝ => f (0, m)) 0 ν :=
    (hasDerivAt_const ν ν).congr_of_eventuallyEq hAxis
  have hDeriv : HasDerivAt (fun m : ℝ => F (0, m)) (-1) ν := by
    simpa [F] using hDerivF.fun_sub (hasDerivAt_id ν)
  let T := fderiv ℝ F (0, ν) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hT : HasFDerivAt (fun m : ℝ => F (0, m)) T ν :=
    (hFc.differentiableAt (by norm_num)).hasFDerivAt.comp ν
      (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  have hT1 : T 1 = -1 := hT.hasDerivAt.unique hDeriv
  have hTapply (a : ℝ) : T a = -a := by
    calc
      T a = a * T 1 := by simpa only [smul_eq_mul, mul_one] using T.map_smul a (1 : ℝ)
      _ = -a := by rw [hT1]; ring
  have hInv : T.IsInvertible :=
    Coelestis.Shared.isInvertible_of_injective_finiteDimensional _
      (fun a b he => neg_injective (by simpa only [hTapply] using he))
  have hOne : (1 : ℕ∞ω) ≠ 0 := by norm_num
  refine ⟨hFc.implicitFunction hOne hInv, hFc.implicitFunction_apply_self hOne hInv,
    hFc.contDiffAt_implicitFunction hOne hInv, ?_⟩
  filter_upwards [hFc.eventually_apply_implicitFunction hOne hInv] with t ht
  exact sub_eq_zero.mp (ht.trans h0)


/-- A simple eigenvalue ν of the first-order block A, with a separated
complement D₀, occurs as the energy derivative of an actual local branch.
The derivative of its complementary component is the complementary resolvent
applied to the off-diagonal perturbation of the starting vector. -/
theorem exists_degenerate_simple_split_branch
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ Q]
    (A : G →L[ℝ] G) (B : Q →L[ℝ] G) (C : G →L[ℝ] Q)
    (D₀ D₁ : Q →L[ℝ] Q) (E₀ ν : ℝ) (u₀ : G)
    (hSeparated : (E₀ • ContinuousLinearMap.id ℝ Q - D₀).IsInvertible)
    (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hNonzero : u₀ ≠ 0) (hEig : A u₀ = ν • u₀)
    (hSimple : ∀ w, A w = ν • w → ∃ a : ℝ, w = a • u₀) :
    ∃ u : ℝ → G, ∃ z : ℝ → Q, ∃ e : ℝ → ℝ,
      u 0 = u₀ ∧ z 0 = 0 ∧ e 0 = E₀ ∧
      ContDiffAt ℝ 1 u 0 ∧ ContDiffAt ℝ 1 z 0 ∧ ContDiffAt ℝ 1 e 0 ∧
      HasDerivAt e ν 0 ∧
      HasDerivAt z ((E₀ • ContinuousLinearMap.id ℝ Q - D₀).inverse (C u₀)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        E₀ • u t + t • (A (u t) + B (z t)) = e t • u t ∧
        D₀ (z t) + t • (C (u t) + D₁ (z t)) = e t • z t ∧
        ⟪u₀, u t⟫_ℝ = ⟪u₀, u₀⟫_ℝ := by
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let J := ContinuousLinearMap.id ℝ Q
  let W (p : ℝ × ℝ) := (E₀ + p.1 * p.2) • J - (D₀ + p.1 • D₁)
  let R (p : ℝ × ℝ) := (W p).inverse
  let K (p : ℝ × ℝ) := A + p.1 • B.comp ((R p).comp C)
  have hW0 : W (0, ν) = E₀ • J - D₀ := by simp [W]
  have hW : ContDiff ℝ 1 W :=
    ((contDiff_const.add (contDiff_fst.mul contDiff_snd)).smul contDiff_const).sub
      (contDiff_const.add (contDiff_fst.smul contDiff_const))
  have hInv : (W (0, ν)).IsInvertible := by
    rw [hW0]
    exact hSeparated
  have hR : ContDiffAt ℝ 1 R (0, ν) :=
    (hInv.contDiffAt_map_inverse (n := 1)).comp (0, ν) hW.contDiffAt
  have hK : ContDiffAt ℝ 1 K (0, ν) :=
    contDiffAt_const.add (contDiffAt_fst.smul (contDiffAt_const.clm_comp
      (hR.clm_comp contDiffAt_const)))
  have hK0 (m : ℝ) : K (0, m) = A := by simp [K]
  let ℓ := innerSL ℝ u₀
  have hℓ : ℓ u₀ ≠ 0 := inner_self_ne_zero.mpr hNonzero
  obtain ⟨φ, f, hφ0, hf0, hφ, hf, hEigen⟩ :=
    Coelestis.Shared.exists_simple_eigenpair_branch (p₀ := (0, ν)) (by norm_num) hK hNonzero
      (by simpa only [hK0] using hSym) (by simpa only [hK0] using hEig)
      (by simpa only [hK0] using hSimple) ℓ hℓ
  -- The effective operator is constant on the vertical parameter line.
  have hAxisMap : ContinuousAt (fun m : ℝ => ((0 : ℝ), m)) ν :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hAxis : ∀ᶠ m in 𝓝 ν, f (0, m) = ν := by
    filter_upwards [hAxisMap.eventually hEigen] with m hm
    have he : A (φ (0, m)) = f (0, m) • φ (0, m) := by simpa only [hK0] using hm.1
    have hp := congrArg (fun w => ⟪u₀, w⟫_ℝ) he
    rw [← hSym, hEig, real_inner_smul_left, real_inner_smul_right] at hp
    have hg : ⟪u₀, φ (0, m)⟫_ℝ = ⟪u₀, u₀⟫_ℝ := hm.2
    rw [hg] at hp
    exact mul_right_cancel₀ hℓ hp.symm
  obtain ⟨m, hm0, hm, hFixed⟩ := simpleSplit_scalar_fixedPoint f ν hf hAxis
  let p (t : ℝ) := (t, m t)
  have hp0 : p 0 = (0, ν) := by simp [p, hm0]
  have hp : ContDiffAt ℝ 1 p 0 := contDiffAt_id.prodMk hm
  have hTendsto : Tendsto p (𝓝 0) (𝓝 (0, ν)) := by
    simpa only [hp0] using hp.continuousAt.tendsto
  let u (t : ℝ) := φ (p t)
  let w (t : ℝ) := R (p t) (C (u t))
  let z (t : ℝ) := t • w t
  let e (t : ℝ) := E₀ + t * m t
  have hu0 : u 0 = u₀ := by
    change φ (p 0) = u₀
    rwa [hp0]
  have hw0 : w 0 = (E₀ • J - D₀).inverse (C u₀) := by
    change (W (p 0)).inverse (C (u 0)) = _
    rw [hp0, hW0, hu0]
  have hu : ContDiffAt ℝ 1 u 0 := (by simpa only [hp0] using hφ : ContDiffAt ℝ 1 φ (p 0)).comp 0 hp
  have hw : ContDiffAt ℝ 1 w 0 :=
    ((by simpa only [hp0] using hR : ContDiffAt ℝ 1 R (p 0)).comp 0 hp).clm_apply
      (C.contDiff.contDiffAt.comp 0 hu)
  have hz : ContDiffAt ℝ 1 z 0 := contDiffAt_id.smul hw
  have he : ContDiffAt ℝ 1 e 0 := contDiffAt_const.add (contDiffAt_id.mul hm)
  have he' : HasDerivAt e ν 0 := by
    have hmd := (hm.differentiableAt (by norm_num)).hasDerivAt
    simpa only [e, hm0, id_eq, zero_mul, one_mul, add_zero] using
      (((hasDerivAt_id (0 : ℝ)).fun_mul hmd).const_add E₀)
  have hz' : HasDerivAt z ((E₀ • J - D₀).inverse (C u₀)) 0 := by
    have hwd := (hw.differentiableAt (by norm_num)).hasDerivAt
    simpa only [z, hw0, id_eq, zero_smul, one_smul, zero_add] using
      ((hasDerivAt_id (0 : ℝ)).fun_smul hwd)
  refine ⟨u, z, e, hu0, by simp [z], by simp [e], hu, hz, he, he', hz', ?_⟩
  have hWNear := (hW.continuous.continuousAt (x := (0, ν))).eventually hInv.eventually_nhds
  filter_upwards [hTendsto.eventually hEigen, hFixed, hTendsto.eventually hWNear] with t hEt hmt hWt
  have hUpper : A (u t) + t • B (w t) = m t • u t := by
    have hEff : K (p t) (φ (p t)) = f (t, m t) • φ (p t) := hEt.1
    simpa only [K, p, hmt, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, u, w] using hEff
  have hLower : D₀ (w t) + (C (u t) + t • D₁ (w t)) = e t • w t := by
    have hRes : W (p t) (w t) = C (u t) := hWt.self_apply_inverse _
    have hRes' : e t • w t - (D₀ (w t) + t • D₁ (w t)) = C (u t) := hRes
    have hEq := (sub_eq_iff_eq_add.mp hRes').symm
    simpa only [add_assoc, add_comm, add_left_comm] using hEq
  refine ⟨?_, ?_, hEt.2⟩
  · calc
      E₀ • u t + t • (A (u t) + B (z t)) = E₀ • u t + t • (A (u t) + t • B (w t)) := by
        simp only [z, map_smul]
      _ = E₀ • u t + t • (m t • u t) := by rw [hUpper]
      _ = e t • u t := by simp only [e, add_smul, mul_smul]
  · calc
      D₀ (z t) + t • (C (u t) + D₁ (z t)) = t • (D₀ (w t) + (C (u t) + t • D₁ (w t))) := by
        simp only [z, map_smul, smul_add]
      _ = t • (e t • w t) := by rw [hLower]
      _ = e t • z t := smul_comm t (e t) (w t)

end Coelestis.QuantumFoundations
