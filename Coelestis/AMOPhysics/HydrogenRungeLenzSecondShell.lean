import Physlib.QuantumMechanics.Hydrogen.LaplaceRungeLenzVector
import PhyslibAlpha.QuantumMechanics.Hydrogen.Eigenfunctions
import Mathlib.Tactic

/-!
# Runge–Lenz action on the actual hydrogen second shell (AM-03)

The position-dependent calculation uses the three-dimensional Coulomb
differential expression on the punctured space. The native regularized
operator is identified in its pointwise limit on Schwartz inputs. The
physical second-shell orbitals are treated as off-origin germs, and the
finite-dimensional conclusion concerns their explicit complex span.
-/

set_option autoImplicit false

open Filter QuantumMechanics Constants
open scoped Space Topology

namespace Coelestis.AMOPhysics

/-- Inverse Bohr radius for an attractive Coulomb atom. -/
noncomputable def hydrogenShellAlpha (H : HydrogenAtom 3) : ℝ :=
  H.m * H.k / (ℏ : ℝ) ^ 2

/-- Cartesian second-shell 2s and 2p orbitals in a common relative normalization. -/
noncomputable def hydrogenSecondS (H : HydrogenAtom 3) (x : Space 3) : ℝ :=
  (2 - hydrogenShellAlpha H * ‖x‖) * Real.exp (-hydrogenShellAlpha H * ‖x‖ / 2)

noncomputable def hydrogenSecondP (H : HydrogenAtom 3) (j : Fin 3) (x : Space 3) : ℝ :=
  hydrogenShellAlpha H * x j * Real.exp (-hydrogenShellAlpha H * ‖x‖ / 2)

/-- The pointwise differential expression obtained from the symmetrized native
Runge–Lenz component by setting the regulator to zero off the origin. -/
noncomputable def hydrogenRungeLenzDifferential (H : HydrogenAtom 3) (i : Fin 3)
    (ψ : Space 3 → ℂ) (x : Space 3) : ℂ :=
  (ℏ : ℝ) ^ 2 • ((-x i) • (∑ j : Fin 3, ∂[j] (∂[j] ψ) x) +
    (∑ j : Fin 3, x j • ∂[j] (∂[i] ψ) x) + ∂[i] ψ x) -
    (H.m * H.k * (x i / ‖x‖)) • ψ x

/-- A complex linear combination of the four physical orbitals. -/
noncomputable def hydrogenSecondShellFunction (H : HydrogenAtom 3)
    (c : ℂ × (Fin 3 → ℂ)) (x : Space 3) : ℂ :=
  (hydrogenSecondS H x) • c.1 + ∑ j : Fin 3, (hydrogenSecondP H j x) • c.2 j

/-- On the coefficient space, the normalized component exchanges the s orbital
with the selected Cartesian p orbital. -/
def hydrogenSecondShellSwap (i : Fin 3) (c : ℂ × (Fin 3 → ℂ)) :
    ℂ × (Fin 3 → ℂ) :=
  (c.2 i, fun j => if j = i then c.1 else 0)

/-- A combination restricted to the punctured space. -/
noncomputable def hydrogenSecondShellMap (H : HydrogenAtom 3)
    (c : ℂ × (Fin 3 → ℂ)) (x : {x : Space 3 // x ≠ 0}) : ℂ :=
  hydrogenSecondShellFunction H c x.val

/-- The four spanning orbitals, with 2s first and the Cartesian 2p components after it. -/
noncomputable def hydrogenSecondShellOrbitals (H : HydrogenAtom 3) :
    Fin 4 → ({x : Space 3 // x ≠ 0} → ℂ) :=
  Fin.cases (fun x => hydrogenSecondS H x.val) (fun i x => hydrogenSecondP H i x.val)

/-- The actual span of off-origin wavefunctions. -/
noncomputable def hydrogenSecondShell (H : HydrogenAtom 3) :
    Submodule ℂ ({x : Space 3 // x ≠ 0} → ℂ) :=
  Submodule.span ℂ (Set.range (hydrogenSecondShellOrbitals H))
/-- On a Schwartz input the native regularized Runge–Lenz component converges
to the differential expression at every off-origin point. -/
theorem hydrogen_runge_lenz_schwartz_limit (H : HydrogenAtom 3) (i : Fin 3)
    (ψ : SchwartzMap (Space 3) ℂ) {x : Space 3} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝˣ => H.lrlOperator ε i ψ x)
      nhdsZeroUnits (𝓝 (hydrogenRungeLenzDifferential H i ψ x)) := by

  let kinetic := (ℏ : ℝ) ^ 2 • ((-x i) • (∑ j : Fin 3, ∂[j] (∂[j] (ψ : Space 3 → ℂ)) x) +
    (∑ j : Fin 3, x j • ∂[j] (∂[i] (ψ : Space 3 → ℂ)) x) + ∂[i] (ψ : Space 3 → ℂ) x)
  have hPP (j k : Fin 3) :
      𝐩 j (𝐩 k ψ) x = (-(ℏ : ℝ) ^ 2) • ∂[j] (∂[k] (ψ : Space 3 → ℂ)) x := by
    rw [momentumCLM_apply, momentumCLM_apply_fun,
      Space.deriv_const_smul (-Complex.I * ℏ) (Space.deriv_differentiable (ψ.smooth 2) k)]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
    have hI := Complex.I_sq
    linear_combination ((ℏ : ℂ) ^ 2 * ∂[j] (∂[k] (ψ : Space 3 → ℂ)) x) * hI
  have hExact (ε : ℝˣ) :
      H.lrlOperator ε i ψ x = kinetic - (H.m * H.k) • 𝐫₀ ε (-1) (𝐱 i ψ) x := by
    rw [H.lrlOperator_eq]
    simp only [dotProduct, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, SchwartzMap.sum_apply, SchwartzMap.sub_apply,
      SchwartzMap.add_apply, SchwartzMap.smul_apply, positionCLM_apply]
    rw [sub_left_inj]
    simp only [hPP, momentumCLM_apply, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_zero, smul_eq_mul]
    dsimp only [kinetic]
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, ← Finset.mul_sum,
      Complex.ofReal_ofNat]
    have hI := Complex.I_sq
    linear_combination (norm := ring_nf) (-((ℏ : ℂ) ^ 2) * ∂[i] (ψ : Space 3 → ℂ) x) * hI
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_zero]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hRad := radiusRegPow_tendsto_radiusPow (-1) (𝐱 i ψ) hx
  have hT := (tendsto_const_nhds (x := kinetic)).sub (hRad.const_smul (H.m * H.k))
  have hLimit : kinetic - (H.m * H.k) • 𝐫 (-1) (𝐱 i ψ) x =
      hydrogenRungeLenzDifferential H i ψ x := by
    unfold hydrogenRungeLenzDifferential
    rw [radiusPowLM_apply, positionCLM_apply, Real.rpow_neg_one]
    change kinetic - _ = kinetic - _
    congr 1
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
    ring
  rw [hLimit] at hT
  exact hT.congr' (Filter.Eventually.of_forall fun ε => (hExact ε).symm)

open PhyslibAlpha.Hydrogen

private theorem shell_deriv_add_at {f g : Space 3 → ℂ} {x : Space 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    ∂[i] (fun y => f y + g y) x = ∂[i] f x + ∂[i] g x := by
  change (fderiv ℝ (f + g) x) (Space.basis i) =
    (fderiv ℝ f x) (Space.basis i) + (fderiv ℝ g x) (Space.basis i)
  rw [fderiv_add hf hg, ContinuousLinearMap.add_apply]

private theorem shell_coord_constant (a : ℝ) (v : Fin 3 → ℂ) :
    ∀ (i : Fin 3) (x : Space 3),
      ∂[i] (fun y => ∑ j : Fin 3, (a * y j) • v j) x = a • v i := by
  let l (j : Fin 3) : Space 3 →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (Space.coordCLM j) (a • v j))
  let L : Space 3 →L[ℝ] ℂ := ∑ j, l j
  have hL : (fun y : Space 3 => ∑ j : Fin 3, (a * y j) • v j) = L := by
    funext y
    simp only [L, l, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      Space.coordCLM_apply, Space.coord_apply, smul_smul, mul_comm]
  intro i x
  rw [hL, Space.deriv_eq, L.fderiv]
  simp only [L, l, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    Space.coordCLM_apply, Space.coord_apply, Space.basis_apply]
  simp [ite_smul, Finset.sum_ite_eq]

private theorem shell_coord_differentiable (a : ℝ) (v : Fin 3 → ℂ) :
    Differentiable ℝ (fun y : Space 3 => ∑ j : Fin 3, (a * y j) • v j) := by
  apply Differentiable.fun_sum
  intro j hj
  exact ((Space.eval_differentiable j).const_mul a).smul_const (v j)

private theorem shell_radial_product_jet
    (G D K : ℝ → ℝ) (P : Space 3 → ℂ) (V : Fin 3 → ℂ)
    (hG : ∀ s, 0 < s → HasDerivAt G (D s) s)
    (hD : ∀ s, 0 < s → HasDerivAt D (K s) s)
    (hP : Differentiable ℝ P)
    (hV : ∀ i y, ∂[i] P y = V i)
    (i j : Fin 3) {x : Space 3} (hx : x ≠ 0) :
    let f := fun y : Space 3 => G (‖y‖ ^ 2) • P y
    let s := ‖x‖ ^ 2
    ∂[i] f x = G s • V i + (2 * x i * D s) • P x ∧
    ∂[j] (∂[i] f) x = (2 * x j * D s) • V i + (2 * x i * D s) • V j +
      ((if j = i then 2 * D s else 0) + 4 * x i * x j * K s) • P x := by
  let f := fun y : Space 3 => G (‖y‖ ^ 2) • P y
  let F := fun y : Space 3 => G (‖y‖ ^ 2)
  let D' := fun y : Space 3 => D (‖y‖ ^ 2)
  let g := fun y : Space 3 => 2 * y i * D' y
  let s := ‖x‖ ^ 2
  have hs : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hFirst (y : Space 3) (hy : 0 < ‖y‖ ^ 2) :
      ∂[i] f y = F y • V i + g y • P y := by
    change ∂[i] (F • P) y = _
    rw [Space.deriv_smul (differentiableAt_comp_normSq (hG _ hy)) (hP y), hV i y]
    have h := deriv_comp_normSq (x := y) (i := i) (hG _ hy)
    change ∂[i] F y = _ at h
    rw [h]
    have hg : D (‖y‖ ^ 2) * (2 * y i) = g y := by dsimp [g, D']; ring
    rw [hg]
  refine ⟨hFirst x hs, ?_⟩
  have hNear : (∂[i] f) =ᶠ[𝓝 x] (fun y => F y • V i + g y • P y) :=
    Filter.eventually_of_mem (isOpen_normSq_pos.mem_nhds hs) hFirst
  have hF : DifferentiableAt ℝ F x := differentiableAt_comp_normSq (hG _ hs)
  have hD' : DifferentiableAt ℝ D' x := differentiableAt_comp_normSq (hD _ hs)
  have hXi : DifferentiableAt ℝ (fun y : Space 3 => 2 * y i) x :=
    (Space.eval_differentiable i x).const_mul 2
  have hg : DifferentiableAt ℝ g x := hXi.mul hD'
  have hGradF : ∂[j] F x = 2 * x j * D s := by
    change ∂[j] (fun y : Space 3 => G (‖y‖ ^ 2)) x = _
    rw [deriv_comp_normSq (i := j) (hG _ hs)]
    ring
  have hGradD : ∂[j] D' x = 2 * x j * K s := by
    change ∂[j] (fun y : Space 3 => D (‖y‖ ^ 2)) x = _
    rw [deriv_comp_normSq (i := j) (hD _ hs)]
    ring
  have hGradXi : ∂[j] (fun y : Space 3 => 2 * y i) x = if j = i then 2 else 0 := by
    rw [Space.deriv_eq, fderiv_const_mul (Space.eval_differentiable i x),
      ContinuousLinearMap.smul_apply, ← Space.deriv_eq, Space.deriv_component]
    split_ifs <;> norm_num
  have hGradg : ∂[j] g x = (if j = i then 2 * D s else 0) + 4 * x i * x j * K s := by
    change ∂[j] (fun y : Space 3 => (2 * y i) * D' y) x = _
    rw [deriv_mul_apply hXi hD', hGradXi, hGradD]
    change 2 * x i * (2 * x j * K s) + D s * (if j = i then 2 else 0) = _
    split_ifs <;> ring
  have heq : ∂[j] (∂[i] f) x = ∂[j] (fun y => F y • V i + g y • P y) x := by
    simpa only [Space.deriv_eq] using
      congrArg (fun l : Space 3 →L[ℝ] ℂ => l (Space.basis j)) hNear.fderiv_eq
  have hAdd := shell_deriv_add_at
    (f := fun y => F y • V i) (g := fun y => g y • P y) (hF.smul_const _) (hg.smul (hP x)) j
  rw [heq, hAdd]
  change ∂[j] (F • (fun _ => V i)) x + ∂[j] (g • P) x = _
  rw [Space.deriv_smul hF (differentiableAt_const (V i)), Space.deriv_smul hg (hP x), hV j x,
    Space.deriv_const, smul_zero, zero_add, hGradF, hGradg]
  rw [add_assoc]

private noncomputable def shell_scaled_expression (a : ℝ) (i : Fin 3)
    (ψ : Space 3 → ℂ) (x : Space 3) : ℂ :=
  (-x i) • (∑ j : Fin 3, ∂[j] (∂[j] ψ) x) +
    (∑ j : Fin 3, x j • ∂[j] (∂[i] ψ) x) + ∂[i] ψ x -
    (a * x i / ‖x‖) • ψ x

private theorem shell_scaled_rel (H : HydrogenAtom 3) (i : Fin 3)
    (f : Space 3 → ℂ) (x : Space 3) :
    hydrogenRungeLenzDifferential H i f x =
      (ℏ : ℝ) ^ 2 • shell_scaled_expression (hydrogenShellAlpha H) i f x := by
  unfold hydrogenRungeLenzDifferential shell_scaled_expression
  rw [smul_sub, smul_smul]
  congr 1
  unfold hydrogenShellAlpha
  have hh : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
  congr 1
  field_simp [hh] <;> ring

private theorem shell_radial_scaled_action
    (a : ℝ) (G D K : ℝ → ℝ) (P : Space 3 → ℂ) (V : Fin 3 → ℂ)
    (hG : ∀ s, 0 < s → HasDerivAt G (D s) s)
    (hD : ∀ s, 0 < s → HasDerivAt D (K s) s)
    (hP : Differentiable ℝ P) (hV : ∀ i y, ∂[i] P y = V i)
    (i : Fin 3) {x : Space 3} (hx : x ≠ 0) :
    let s := ‖x‖ ^ 2
    shell_scaled_expression a i (fun y => G (‖y‖ ^ 2) • P y) x =
      (G s + 2 * s * D s) • V i -
        (2 * x i * D s) • (P x + ∑ j : Fin 3, x j • V j) -
        (a * x i / ‖x‖ * G s) • P x := by
  let s := ‖x‖ ^ 2
  let f := fun y : Space 3 => G (‖y‖ ^ 2) • P y
  let U := ∑ j : Fin 3, x j • V j
  have hsq : (∑ j : Fin 3, x j ^ 2) = s := (Space.norm_sq_eq x).symm
  have hjet (i j : Fin 3) :
      ∂[j] (∂[i] f) x = (2 * x j * D s) • V i + (2 * x i * D s) • V j +
        ((if j = i then 2 * D s else 0) + 4 * x i * x j * K s) • P x :=
    (shell_radial_product_jet G D K P V hG hD hP hV i j hx).2
  have hsumV (b : ℝ) : (∑ j : Fin 3, (b * x j) • V j) = b • U := by
    rw [show U = ∑ j : Fin 3, x j • V j from rfl, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (smul_smul b (x j) (V j)).symm
  have hsumQ (b : ℝ) : (∑ j : Fin 3, b * x j ^ 2) = b * s := by
    rw [← Finset.mul_sum, hsq]
  have hLap : (∑ j : Fin 3, ∂[j] (∂[j] f) x) =
      (4 * D s) • U + (6 * D s + 4 * s * K s) • P x := by
    simp_rw [hjet, ite_true, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hVeq : (∑ j : Fin 3, (2 * x j * D s) • V j) = (2 * D s) • U := by
      convert hsumV (2 * D s) using 1
      exact Finset.sum_congr rfl fun j _ => by congr 1; ring
    have hQeq : (∑ j : Fin 3, 4 * x j * x j * K s) = 4 * s * K s := by
      calc
        _ = ∑ j : Fin 3, (4 * K s) * x j ^ 2 := Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hsumQ]; ring
    rw [hVeq, Finset.sum_add_distrib, hQeq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    module
  have hEuler : (∑ j : Fin 3, x j • ∂[j] (∂[i] f) x) =
      (2 * s * D s) • V i + (2 * x i * D s) • U +
        (2 * x i * D s + 4 * x i * s * K s) • P x := by
    have hTerms (j : Fin 3) :
        x j • ∂[j] (∂[i] f) x =
        ((2 * D s) * x j ^ 2) • V i + ((2 * x i * D s) * x j) • V j +
          ((if j = i then 2 * x i * D s else 0) + (4 * x i * K s) * x j ^ 2) • P x := by
      rw [hjet]
      by_cases hj : j = i
      · subst j
        simp only [ite_true]
        module
      · simp only [if_neg hj, zero_add]
        module
    simp_rw [hTerms, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hsumQ, hsumV, Finset.sum_add_distrib, hsumQ, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    module
  have hFirst := (shell_radial_product_jet G D K P V hG hD hP hV i i hx).1
  change (-x i) • (∑ j : Fin 3, ∂[j] (∂[j] f) x) +
    (∑ j : Fin 3, x j • ∂[j] (∂[i] f) x) + ∂[i] f x -
    (a * x i / ‖x‖) • (G s • P x) = _
  rw [hLap, hEuler, hFirst]
  module

private theorem shell_local_deriv_differentiable {f : Space 3 → ℂ} {x : Space 3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (∂[i] f) x := by
  rw [Space.deriv_eq_fderiv_fun]
  exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)

private theorem shell_scaled_add (a : ℝ) (i : Fin 3) {f g : Space 3 → ℂ} {x : Space 3}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y) :
    shell_scaled_expression a i (fun y => f y + g y) x =
      shell_scaled_expression a i f x + shell_scaled_expression a i g x := by
  have hfirst (j : Fin 3) :
      (∂[j] (fun y => f y + g y)) =ᶠ[𝓝 x] (fun y => ∂[j] f y + ∂[j] g y) := by
    filter_upwards [hf, hg] with y hfy hgy
    exact shell_deriv_add_at (hfy.differentiableAt (by norm_num))
      (hgy.differentiableAt (by norm_num)) j
  have hsecond (j k : Fin 3) :
      ∂[j] (∂[k] (fun y => f y + g y)) x = ∂[j] (∂[k] f) x + ∂[j] (∂[k] g) x := by
    have h := congrArg (fun l : Space 3 →L[ℝ] ℂ => l (Space.basis j)) (hfirst k).fderiv_eq
    change ∂[j] (∂[k] (fun y => f y + g y)) x = ∂[j] (fun y => ∂[k] f y + ∂[k] g y) x at h
    rw [h, shell_deriv_add_at (shell_local_deriv_differentiable hf.self_of_nhds k)
      (shell_local_deriv_differentiable hg.self_of_nhds k)]
  unfold shell_scaled_expression
  simp_rw [hsecond, smul_add, Finset.sum_add_distrib, (hfirst i).self_of_nhds]
  module

private noncomputable def shell_exp (a r : ℝ) : ℝ := Real.exp (-a * r / 2)

private noncomputable def shell_s_radial (a r : ℝ) : ℝ := (2 - a * r) * shell_exp a r

private noncomputable def shell_exp_first (a r : ℝ) : ℝ := (-a / 2) * shell_exp a r

private noncomputable def shell_s_first (a r : ℝ) : ℝ := a * (a * r / 2 - 2) * shell_exp a r

private theorem shell_exp_hasDeriv (a r : ℝ) : HasDerivAt (shell_exp a) (shell_exp_first a r) r := by
  have h : HasDerivAt (fun z : ℝ => -a * z / 2) (-a / 2) r := by
    simpa only [mul_one, id_eq] using (((hasDerivAt_id r).const_mul (-a)).div_const 2)
  exact h.exp.congr_deriv (by simp only [shell_exp_first, shell_exp, mul_comm])

private theorem shell_exp_first_hasDeriv (a r : ℝ) :
    HasDerivAt (shell_exp_first a) ((a ^ 2 / 4) * shell_exp a r) r := by
  have h := (shell_exp_hasDeriv a r).const_mul (-a / 2)
  refine h.congr_deriv ?_
  dsimp [shell_exp_first]
  ring

private theorem shell_s_hasDeriv (a r : ℝ) : HasDerivAt (shell_s_radial a) (shell_s_first a r) r := by
  have h : HasDerivAt (fun z : ℝ => 2 - a * z) (-a) r := by
    change HasDerivAt ((fun _ : ℝ => (2 : ℝ)) - (fun z => a * z)) (-a) r
    simpa only [zero_sub, mul_one, id_eq] using
      ((hasDerivAt_const r (2 : ℝ)).sub ((hasDerivAt_id r).const_mul a))
  refine (h.mul (shell_exp_hasDeriv a r)).congr_deriv ?_
  dsimp [shell_s_first, shell_exp_first]
  ring

private theorem shell_s_first_hasDeriv (a r : ℝ) :
    HasDerivAt (shell_s_first a) (a ^ 2 * (3 / 2 - a * r / 4) * shell_exp a r) r := by
  have h : HasDerivAt (fun z : ℝ => a * (a * z / 2 - 2)) (a ^ 2 / 2) r := by
    refine ((((hasDerivAt_id r).const_mul a).div_const 2).sub_const 2 |>.const_mul a).congr_deriv ?_
    ring
  refine (h.mul (shell_exp_hasDeriv a r)).congr_deriv ?_
  dsimp [shell_exp_first]
  ring

private theorem shell_radial_smooth_at (a : ℝ) {x : Space 3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space 3 => shell_exp a ‖y‖) x ∧
    ContDiffAt ℝ 2 (fun y : Space 3 => shell_s_radial a ‖y‖) x := by
  have hx' : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsq : ContDiffAt ℝ 2 (fun y : Space 3 => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := Space 3)).contDiffAt
  have hnorm : ContDiffAt ℝ 2 (fun y : Space 3 => ‖y‖) x := by
    have hsqrt := ((Real.contDiffAt_sqrt hx'.ne').comp x hsq)
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt
  have hExp : ContDiffAt ℝ 2 (fun y : Space 3 => shell_exp a ‖y‖) x := by
    unfold shell_exp
    exact ((contDiffAt_const.mul hnorm).div contDiffAt_const (by norm_num)).exp
  have hS : ContDiffAt ℝ 2 (fun y : Space 3 => shell_s_radial a ‖y‖) x := by
    unfold shell_s_radial
    exact (contDiffAt_const.sub (contDiffAt_const.mul hnorm)).mul hExp
  exact ⟨hExp, hS⟩

private theorem shell_s_action (a : ℝ) (c : ℂ) (i : Fin 3) {x : Space 3} (hx : x ≠ 0) :
    shell_scaled_expression a i (fun y => shell_s_radial a ‖y‖ • c) x =
      (a / 2) • ((a * x i * shell_exp a ‖x‖) • c) := by
  let G (s : ℝ) := shell_s_radial a (Real.sqrt s)
  let D (s : ℝ) := shell_s_first a (Real.sqrt s) / (2 * Real.sqrt s)
  let K (s : ℝ) := (a ^ 2 * (3 / 2 - a * Real.sqrt s / 4) * shell_exp a (Real.sqrt s) -
    shell_s_first a (Real.sqrt s) / Real.sqrt s) / (4 * s)
  have hG : ∀ s, 0 < s → HasDerivAt G (D s) s :=
    fun s hs => hasDerivAt_comp_sqrt (fun r _ => shell_s_hasDeriv a r) hs
  have hD : ∀ s, 0 < s → HasDerivAt D (K s) s :=
    fun s hs => hasDerivAt_comp_sqrt' (fun r _ => shell_s_first_hasDeriv a r) hs
  have h := shell_radial_scaled_action a G D K (fun _ => c) (fun _ => 0) hG hD
    (differentiable_const _) (fun j y => Space.deriv_const c j) i hx
  have hF : (fun y : Space 3 => G (‖y‖ ^ 2) • c) =
      fun y => shell_s_radial a ‖y‖ • c := by
    funext y
    simp only [G, Real.sqrt_sq (norm_nonneg y)]
  rw [hF] at h
  rw [h]
  simp only [smul_zero, Finset.sum_const_zero, add_zero, zero_sub, G, D,
    Real.sqrt_sq (norm_nonneg x), shell_s_radial, shell_s_first, smul_smul]
  rw [← neg_smul, ← sub_smul]
  have hr := (norm_pos_iff.mpr hx).ne'
  congr 1
  field_simp [hr] <;> ring

private theorem shell_p_action (a : ℝ) (c : Fin 3 → ℂ) (i : Fin 3)
    {x : Space 3} (hx : x ≠ 0) :
    shell_scaled_expression a i
      (fun y => shell_exp a ‖y‖ • (∑ j : Fin 3, (a * y j) • c j)) x =
      (a / 2) • (shell_s_radial a ‖x‖ • c i) := by
  let P (y : Space 3) := ∑ j : Fin 3, (a * y j) • c j
  let G (s : ℝ) := shell_exp a (Real.sqrt s)
  let D (s : ℝ) := shell_exp_first a (Real.sqrt s) / (2 * Real.sqrt s)
  let K (s : ℝ) := ((a ^ 2 / 4) * shell_exp a (Real.sqrt s) -
    shell_exp_first a (Real.sqrt s) / Real.sqrt s) / (4 * s)
  have hG : ∀ s, 0 < s → HasDerivAt G (D s) s :=
    fun s hs => hasDerivAt_comp_sqrt (fun r _ => shell_exp_hasDeriv a r) hs
  have hD : ∀ s, 0 < s → HasDerivAt D (K s) s :=
    fun s hs => hasDerivAt_comp_sqrt' (fun r _ => shell_exp_first_hasDeriv a r) hs
  have h := shell_radial_scaled_action a G D K P (fun j => a • c j) hG hD
    (shell_coord_differentiable a c) (shell_coord_constant a c) i hx
  have hF : (fun y : Space 3 => G (‖y‖ ^ 2) • P y) =
      fun y => shell_exp a ‖y‖ • P y := by
    funext y
    simp only [G, Real.sqrt_sq (norm_nonneg y)]
  rw [hF] at h
  have hU : (∑ j : Fin 3, x j • a • c j) = P x := by
    simp only [P, smul_smul, mul_comm]
  change shell_scaled_expression a i (fun y => shell_exp a ‖y‖ • P y) x = _
  rw [h, hU, ← two_smul ℝ (P x), smul_smul, smul_smul, sub_sub, ← add_smul]
  simp only [G, D, Real.sqrt_sq (norm_nonneg x), shell_s_radial, shell_exp_first, smul_smul]
  have hr := (norm_pos_iff.mpr hx).ne'
  have hCancel : (2 * x i * ((-a / 2) * shell_exp a ‖x‖ / (2 * ‖x‖))) * 2 +
      a * x i / ‖x‖ * shell_exp a ‖x‖ = 0 := by
    field_simp [hr] <;> ring
  rw [hCancel, zero_smul, sub_zero]
  congr 1
  field_simp [hr] <;> ring

/-- These are the native n = 2 bound-state profiles, with the p functions
rescaled by the inverse Bohr radius. -/
theorem hydrogen_second_shell_native_orbitals (H : HydrogenAtom 3) (hk : 0 < H.k) :
    hydrogenSecondS H = PhyslibAlpha.Hydrogen.boundState H 1 0 (fun _ => 1) ∧
      ∀ j : Fin 3, hydrogenSecondP H j = fun x =>
        hydrogenShellAlpha H * PhyslibAlpha.Hydrogen.boundState H 0 1 (fun y => y j) x := by
  have hκ : boundKappa H 1 = hydrogenShellAlpha H / 2 := by
    norm_num [boundKappa, HydrogenAtom.levelIndex, bohrRadius, hydrogenShellAlpha]
    field_simp [ℏ_ne_zero, H.m_ne_zero, hk.ne'] <;> ring
  have hLag1 (z : ℝ) : (PhyslibAlpha.laguerre 1 1).eval z = 2 - z := by
    norm_num [PhyslibAlpha.eval_laguerre, PhyslibAlpha.laguerreCoeff, Finset.sum_range_succ]
    <;> ring
  have hLag0 (z : ℝ) : (PhyslibAlpha.laguerre 0 3).eval z = 1 := by
    norm_num [PhyslibAlpha.eval_laguerre, PhyslibAlpha.laguerreCoeff, Finset.sum_range_succ]
  refine ⟨?_, ?_⟩
  · funext x
    norm_num [hydrogenSecondS, boundState, radialFactor, laguerreScaled, hκ,
      Polynomial.eval_comp, hLag1]
    congr 1 <;> ring
  · intro j
    funext x
    norm_num [hydrogenSecondP, boundState, radialFactor, laguerreScaled, hκ,
      Polynomial.eval_comp, hLag0]
    rw [show -(hydrogenShellAlpha H / 2 * ‖x‖) = -hydrogenShellAlpha H * ‖x‖ / 2 by ring]
    ring

/-- On the actual orbitals the physical differential expression induces the
normalized exchange 2 Aᵢ/(mk) between 2s and the selected 2p orbital. -/
theorem hydrogen_runge_lenz_second_shell_action (H : HydrogenAtom 3) (i : Fin 3)
    (c : ℂ × (Fin 3 → ℂ)) {x : Space 3} (hx : x ≠ 0) :
    hydrogenRungeLenzDifferential H i (hydrogenSecondShellFunction H c) x =
      (H.m * H.k / 2) • hydrogenSecondShellFunction H (hydrogenSecondShellSwap i c) x := by

  let a := hydrogenShellAlpha H
  let f (y : Space 3) := shell_s_radial a ‖y‖ • c.1
  let P (y : Space 3) := ∑ j : Fin 3, (a * y j) • c.2 j
  let g (y : Space 3) := shell_exp a ‖y‖ • P y
  have hFunc : hydrogenSecondShellFunction H c = fun y => f y + g y := by
    funext y
    change shell_s_radial a ‖y‖ • c.1 + ∑ j : Fin 3, (a * y j * shell_exp a ‖y‖) • c.2 j =
      shell_s_radial a ‖y‖ • c.1 + shell_exp a ‖y‖ • (∑ j : Fin 3, (a * y j) • c.2 j)
    rw [Finset.smul_sum]
    simp only [smul_smul, mul_comm]
  have hP : ContDiff ℝ 2 P := by
    apply ContDiff.sum
    intro j _hj
    exact ((contDiff_const.mul (Space.eval_contDiff j)).smul contDiff_const)
  have hNear : ∀ᶠ y : Space 3 in 𝓝 x, y ≠ 0 :=
    isOpen_compl_singleton.eventually_mem (by simpa using hx)
  have hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y :=
    hNear.mono fun _ hy => (shell_radial_smooth_at a hy).2.smul contDiffAt_const
  have hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y :=
    hNear.mono fun _ hy => (shell_radial_smooth_at a hy).1.smul hP.contDiffAt
  have hS : shell_scaled_expression a i f x =
      (a / 2) • ((hydrogenSecondP H i x) • c.1) := shell_s_action a c.1 i hx
  have hP' : shell_scaled_expression a i g x =
      (a / 2) • ((hydrogenSecondS H x) • c.2 i) := shell_p_action a c.2 i hx
  have hmk : (ℏ : ℝ) ^ 2 * (a / 2) = H.m * H.k / 2 := by
    dsimp [a, hydrogenShellAlpha]
    field_simp [ℏ_ne_zero] <;> ring
  rw [shell_scaled_rel, hFunc, shell_scaled_add a i hf hg, hS, hP',
    ← smul_add, smul_smul, hmk]
  unfold hydrogenSecondShellFunction hydrogenSecondShellSwap
  dsimp only
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm]

private noncomputable def hydrogenShellLinear (H : HydrogenAtom 3) :
    (ℂ × (Fin 3 → ℂ)) →ₗ[ℂ] ({x : Space 3 // x ≠ 0} → ℂ) where
  toFun := hydrogenSecondShellMap H
  map_add' c d := by
    funext x
    change hydrogenSecondShellFunction H (c + d) x.val =
      hydrogenSecondShellFunction H c x.val + hydrogenSecondShellFunction H d x.val
    simp only [hydrogenSecondShellFunction, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' a c := by
    funext x
    change hydrogenSecondShellFunction H (a • c) x.val = a • hydrogenSecondShellFunction H c x.val
    simp only [hydrogenSecondShellFunction, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add,
      Finset.smul_sum]
    rw [smul_comm ((hydrogenSecondS H x.val) : ℝ) a]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm (hydrogenSecondP H j x.val) a (c.2 j)

private def hydrogenPCoeff (i : Fin 3) : Fin 3 → ℂ := fun j => if j = i then 1 else 0

private theorem shell_basis_s (H : HydrogenAtom 3) :
    hydrogenShellLinear H (1, 0) = hydrogenSecondShellOrbitals H 0 := by
  funext x
  simp [hydrogenShellLinear, hydrogenSecondShellMap, hydrogenSecondShellFunction,
    hydrogenSecondShellOrbitals, Complex.real_smul]

private theorem shell_basis_p (H : HydrogenAtom 3) (i : Fin 3) :
    hydrogenShellLinear H (0, hydrogenPCoeff i) = hydrogenSecondShellOrbitals H i.succ := by
  funext x
  simp [hydrogenShellLinear, hydrogenSecondShellMap, hydrogenSecondShellFunction,
    hydrogenSecondShellOrbitals, hydrogenPCoeff, smul_ite, Finset.sum_ite_eq', Complex.real_smul]

private theorem shell_coeff_expansion (c : ℂ × (Fin 3 → ℂ)) :
    c.1 • ((1, 0) : ℂ × (Fin 3 → ℂ)) +
      ∑ j : Fin 3, c.2 j • ((0, hydrogenPCoeff j) : ℂ × (Fin 3 → ℂ)) = c := by
  ext j
  · simp [Prod.fst_sum, Prod.smul_fst]
  · simp [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, hydrogenPCoeff, mul_ite,
      Finset.sum_ite_eq]

private theorem hydrogen_shell_range (H : HydrogenAtom 3) :
    LinearMap.range (hydrogenShellLinear H) = hydrogenSecondShell H := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [← shell_coeff_expansion c, map_add, map_sum, map_smul, shell_basis_s]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul, shell_basis_p]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨(1, 0), shell_basis_s H⟩
    · exact ⟨(0, hydrogenPCoeff j), shell_basis_p H j⟩

/-- The physical combinations are linearly independent and their complex span
has dimension four. -/
theorem hydrogen_second_shell_dimension (H : HydrogenAtom 3) (hk : 0 < H.k) :
    Function.Injective (hydrogenSecondShellMap H) ∧
      Module.finrank ℂ (hydrogenSecondShell H) = 4 := by

  let a := hydrogenShellAlpha H
  let u := a⁻¹
  let b := Real.exp (-(1 / 2 : ℝ))
  have ha : 0 < a := by
    dsimp [a, hydrogenShellAlpha]
    exact div_pos (mul_pos H.m_pos hk) (sq_pos_of_ne_zero ℏ_ne_zero)
  have hu : 0 < u := inv_pos.mpr ha
  have hau : a * u = 1 := mul_inv_cancel₀ ha.ne'
  have hb : b ≠ 0 := (Real.exp_pos _).ne'
  have hEval (c : ℂ × (Fin 3 → ℂ)) (i : Fin 3) (ζ : ℝ) (hζ : |ζ| = 1) :
      ∃ x : {x : Space 3 // x ≠ 0}, hydrogenSecondShellMap H c x = b • (c.1 + ζ • c.2 i) := by
    let y : Space 3 := (ζ * u) • Space.basis i
    have hNorm : ‖y‖ = u := by
      rw [show y = (ζ * u) • Space.basis i from rfl, norm_smul, Real.norm_eq_abs,
        Space.basis.orthonormal.norm_eq_one, abs_mul, hζ, abs_of_pos hu, one_mul, mul_one]
    have hy : y ≠ 0 := norm_pos_iff.mp (hNorm.symm ▸ hu)
    have hExp : Real.exp (-a * ‖y‖ / 2) = b := by
      rw [hNorm]
      change Real.exp (-a * u / 2) = Real.exp (-(1 / 2 : ℝ))
      rw [neg_mul, hau, neg_div]
    have hs : hydrogenSecondS H y = b := by
      change (2 - a * ‖y‖) * Real.exp (-a * ‖y‖ / 2) = b
      rw [hExp, hNorm, hau]
      ring
    have hp (j : Fin 3) : hydrogenSecondP H j y = if j = i then ζ * b else 0 := by
      change a * ((ζ * u) * (Space.basis i j)) * Real.exp (-a * ‖y‖ / 2) = _
      rw [hExp, Space.basis_apply]
      by_cases h : j = i
      · subst j
        simp only [ite_true, mul_one]
        rw [show a * (ζ * u) = ζ from by rw [mul_left_comm, hau, mul_one]]
      · simp [h, Ne.symm h]
    refine ⟨⟨y, hy⟩, ?_⟩
    change hydrogenSecondShellFunction H c y = _
    unfold hydrogenSecondShellFunction
    simp_rw [hs, hp, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i), smul_add, smul_smul, mul_comm b ζ]
  have hInj : Function.Injective (hydrogenShellLinear H) := by
    apply (LinearMap.ker_eq_bot).mp
    exact (Submodule.eq_bot_iff _).mpr fun c hc => by
      have hc' : hydrogenShellLinear H c = 0 := hc
      have hEval₀ (i : Fin 3) (ζ : ℝ) (hζ : |ζ| = 1) : c.1 + ζ • c.2 i = 0 := by
        obtain ⟨x, hx⟩ := hEval c i ζ hζ
        have h := congrFun hc' x
        change hydrogenSecondShellMap H c x = 0 at h
        rw [hx] at h
        exact (smul_eq_zero.mp h).resolve_left hb
      have hp (i : Fin 3) : c.1 + c.2 i = 0 := by simpa only [one_smul] using hEval₀ i 1 abs_one
      have hm (i : Fin 3) : c.1 - c.2 i = 0 := by
        simpa only [neg_one_smul, sub_eq_add_neg] using hEval₀ i (-1) (by norm_num)
      have hs : c.1 = 0 := by
        have h : c.1 + c.1 = 0 := by linear_combination hp 0 + hm 0
        exact add_self_eq_zero.mp h
      have hP (i : Fin 3) : c.2 i = 0 := by simpa only [hs, zero_add] using hp i
      ext i
      · exact hs
      · exact hP i
  refine ⟨hInj, ?_⟩
  rw [← hydrogen_shell_range H, LinearMap.finrank_range_of_inj hInj, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- A nonzero subspace of the actual shell stable under all induced
Runge–Lenz components is the whole shell. Stability is expressed using the
off-origin differential action proved above. -/
theorem hydrogen_second_shell_irreducible (H : HydrogenAtom 3) (hk : 0 < H.k)
    (W : Submodule ℂ ({x : Space 3 // x ≠ 0} → ℂ)) (hW : W ≤ hydrogenSecondShell H)
    (h₀ : W ≠ ⊥)
    (hInvariant : ∀ (i : Fin 3) (c : ℂ × (Fin 3 → ℂ)), hydrogenSecondShellMap H c ∈ W →
      (fun x : {x : Space 3 // x ≠ 0} =>
        hydrogenRungeLenzDifferential H i (hydrogenSecondShellFunction H c) x.val) ∈ W) :
    W = hydrogenSecondShell H := by
  let L := hydrogenShellLinear H
  let Wc := W.comap L
  let K := hydrogenSecondShellSwap
  have hInv (j : Fin 3) (c : ℂ × (Fin 3 → ℂ)) (hc : c ∈ Wc) : K j c ∈ Wc := by
    have h := hInvariant j c hc
    have hA :
        (fun x : {x : Space 3 // x ≠ 0} =>
          hydrogenRungeLenzDifferential H j (hydrogenSecondShellFunction H c) x.val) =
        (H.m * H.k / 2) • L (K j c) := by
      funext x
      exact hydrogen_runge_lenz_second_shell_action H j c x.property
    rw [hA] at h
    let a : ℝ := H.m * H.k / 2
    have ha : a ≠ 0 := (div_pos (mul_pos H.m_pos hk) (by norm_num)).ne'
    have h' := W.smul_mem ((a⁻¹ : ℝ) : ℂ) h
    change ((a⁻¹ : ℝ) : ℂ) • (a • L (K j c)) ∈ W at h'
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul] at h'
    change (((a⁻¹ : ℝ) : ℂ) * (a : ℂ)) • L (K j c) ∈ W at h'
    have hScale : ((a⁻¹ : ℝ) : ℂ) * (a : ℂ) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ ha)
    change L (K j c) ∈ W
    simpa only [hScale, one_smul] using h'
  have hSquare (c : ℂ × (Fin 3 → ℂ)) :
      (∑ j : Fin 3, K j (K j c)) = ((3 : ℂ) * c.1, c.2) := by
    ext i
    · simp [K, hydrogenSecondShellSwap, Prod.fst_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · simp [K, hydrogenSecondShellSwap, Prod.snd_sum, Finset.sum_apply, Finset.sum_ite_eq']
  have hProject (c : ℂ × (Fin 3 → ℂ)) (hc : c ∈ Wc) : (c.1, 0) ∈ Wc := by
    have hSum : (∑ j : Fin 3, K j (K j c)) ∈ Wc :=
      Submodule.sum_mem Wc fun j _ => hInv j (K j c) (hInv j c hc)
    have hp := Wc.smul_mem (1 / 2 : ℂ) (Wc.sub_mem hSum hc)
    rw [hSquare] at hp
    have heq : (1 / 2 : ℂ) • (((3 : ℂ) * c.1, c.2) - c) = (c.1, 0) := by
      ext i
      · change (1 / 2 : ℂ) * (3 * c.1 - c.1) = c.1
        ring
      · simp
    rwa [heq] at hp
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
  have hws := hW hw
  rw [← hydrogen_shell_range H] at hws
  obtain ⟨c, hc⟩ := hws
  have hcMem : c ∈ Wc := by
    change L c ∈ W
    rwa [hc]
  have hc₀ : c ≠ 0 := fun h => hw₀ (by rw [← hc, h, map_zero])
  have hNonzeroS : ∃ b : ℂ, b ≠ 0 ∧ (b, 0) ∈ Wc := by
    by_cases hs : c.1 = 0
    · have hP : ∃ j : Fin 3, c.2 j ≠ 0 := by
        by_contra! h
        apply hc₀
        ext j
        · exact hs
        · exact h j
      obtain ⟨j, hj⟩ := hP
      exact ⟨c.2 j, hj, hProject (K j c) (hInv j c hcMem)⟩
    · exact ⟨c.1, hs, hProject c hcMem⟩
  obtain ⟨b, hb, hbMem⟩ := hNonzeroS
  have hS : ((1, 0) : ℂ × (Fin 3 → ℂ)) ∈ Wc := by
    have h := Wc.smul_mem b⁻¹ hbMem
    simpa [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ hb] using h
  have hP (j : Fin 3) : ((0, hydrogenPCoeff j) : ℂ × (Fin 3 → ℂ)) ∈ Wc := hInv j (1, 0) hS
  apply le_antisymm hW
  intro w hw
  rw [← hydrogen_shell_range H] at hw
  obtain ⟨c, rfl⟩ := hw
  change c ∈ Wc
  rw [← shell_coeff_expansion c]
  exact Wc.add_mem (Wc.smul_mem _ hS)
    (Submodule.sum_mem Wc fun j _ => Wc.smul_mem _ (hP j))

end Coelestis.AMOPhysics
