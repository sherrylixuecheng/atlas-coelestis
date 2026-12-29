import Coelestis.Elasticity.EshelbyExteriorNavier
import Coelestis.Elasticity.EshelbySphericalTransmission
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# EA-14 · Strong equilibrium and transmission for spherical shear eigenstrain

The inverse-power exterior profiles are composed with a positive smooth
function of squared radius that equals the identity above one half. The
extension permits the use of the Cartesian reduction everywhere while
leaving the physical exterior and its boundary derivatives intact.
Explicit radial differentiation proves exterior Navier equilibrium.
The affine interior has constant gradient and zero Navier operator.
Together with displacement and traction matching this constructs the
strong transmission solution for a trace-free eigenstrain in the unit
sphere. Weak integration by parts and nonspherical inclusions remain open.

Appended (EA-14 sphere case): an arbitrary symmetric eigenstrain splits into
its trace-free part and a dilatation `e I`. The dilatational exterior field
`B e x / |x|³` solves the Navier equations, the Navier operator is additive,
and the superposed fields satisfy strong equilibrium, displacement continuity
and traction transmission with the interior stress `C : (∇uᵢₙ - E)`.
-/

set_option autoImplicit false
open Filter Set
open scoped BigOperators Topology

namespace Coelestis.Elasticity

noncomputable def EshelbySphericalShear.shearRadialExtension (s : ℝ) : ℝ :=
  1 / 4 + (s - 1 / 4) * Real.smoothTransition (4 * s - 1)

private theorem shearRadialExtension_pos (s : ℝ) : 0 < EshelbySphericalShear.shearRadialExtension s := by
  unfold EshelbySphericalShear.shearRadialExtension
  by_cases hs : s ≤ 1 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s - 1 ≤ 0)]
    norm_num
  · have hm := mul_nonneg (show 0 ≤ s - 1 / 4 by linarith)
      (Real.smoothTransition.nonneg (4 * s - 1))
    linarith

private theorem shearRadialExtension_eq (s : ℝ) (hs : 1 / 2 ≤ s) :
    EshelbySphericalShear.shearRadialExtension s = s := by
  unfold EshelbySphericalShear.shearRadialExtension
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * s - 1)]
  ring

private theorem shearRadialExtension_differentiable : Differentiable ℝ EshelbySphericalShear.shearRadialExtension := by
  unfold EshelbySphericalShear.shearRadialExtension
  have h := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hArg : Differentiable ℝ (fun s : ℝ => 4 * s - 1) := by fun_prop
  have hShift : Differentiable ℝ (fun s : ℝ => s - 1 / 4) := by fun_prop
  exact (differentiable_const (1 / 4 : ℝ)).fun_add (hShift.fun_mul (h.fun_comp hArg))

/-- Inverse radial multipoles with a smooth continuation below the interface. -/
noncomputable def eshelbyExteriorShearProfile (a b p q s : ℝ) : ℝ :=
  eshelbyShearSquaredProfile a b p q (EshelbySphericalShear.shearRadialExtension s)

theorem eshelby_exterior_shear_profile_eq (a b p q s : ℝ) (hs : 1 / 2 ≤ s) :
    eshelbyExteriorShearProfile a b p q s = eshelbyShearSquaredProfile a b p q s := by
  simp [eshelbyExteriorShearProfile, shearRadialExtension_eq s hs]

private theorem exteriorShearProfile_differentiable (a b p q : ℝ) :
    Differentiable ℝ (eshelbyExteriorShearProfile a b p q) := by
  intro s
  unfold eshelbyExteriorShearProfile eshelbyShearSquaredProfile
  have h (r : ℝ) : DifferentiableAt ℝ (fun t => EshelbySphericalShear.shearRadialExtension t ^ r) s :=
    (Real.differentiableAt_rpow_const_of_ne r (shearRadialExtension_pos s).ne').comp s
      (shearRadialExtension_differentiable s)
  exact ((h _).const_mul a).add ((h _).const_mul b)

private theorem exteriorPower_deriv (p s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ p) (p * s ^ p / s) s := by
  convert Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne') using 1
  rw [Real.rpow_sub hs, Real.rpow_one, mul_div_assoc]

private theorem exteriorProfile_deriv (a b p q s : ℝ) (hs : 1 / 2 < s) :
    HasDerivAt (eshelbyExteriorShearProfile a b p q)
      ((a * (-p / 2) * s ^ (-p / 2) + b * (-q / 2) * s ^ (-q / 2)) / s) s := by
  have hs₀ : 0 < s := by linarith
  have heq : eshelbyExteriorShearProfile a b p q =ᶠ[𝓝 s]
      eshelbyShearSquaredProfile a b p q :=
    (show ∀ᶠ t in 𝓝 s, t ∈ Ioi (1 / 2 : ℝ) from Ioi_mem_nhds hs).mono fun t ht =>
      eshelby_exterior_shear_profile_eq a b p q t (le_of_lt ht)
  have h := ((exteriorPower_deriv (-p / 2) s hs₀).const_mul a).fun_add
      ((exteriorPower_deriv (-q / 2) s hs₀).const_mul b)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [div_eq_mul_inv]
  ring

private theorem exteriorProfile_second (a b p q s : ℝ) (hs : 1 / 2 < s) :
    HasDerivAt (deriv (eshelbyExteriorShearProfile a b p q))
      ((a * (-p / 2) * (-p / 2 - 1) * s ^ (-p / 2) +
        b * (-q / 2) * (-q / 2 - 1) * s ^ (-q / 2)) / s ^ 2) s := by
  have hs₀ : 0 < s := by linarith
  have hp := (exteriorPower_deriv (-p / 2) s hs₀).const_mul (a * (-p / 2))
  have hq := (exteriorPower_deriv (-q / 2) s hs₀).const_mul (b * (-q / 2))
  have h := (hp.fun_add hq).fun_div (hasDerivAt_id' s) hs₀.ne'
  have heq : deriv (eshelbyExteriorShearProfile a b p q) =ᶠ[𝓝 s]
      fun t => (a * (-p / 2) * t ^ (-p / 2) + b * (-q / 2) * t ^ (-q / 2)) / t :=
    (show ∀ᶠ t in 𝓝 s, t ∈ Ioi (1 / 2 : ℝ) from Ioi_mem_nhds hs).mono fun t ht => (exteriorProfile_deriv a b p q t ht).deriv
  refine (h.congr_deriv ?_).congr_of_eventuallyEq heq
  field_simp [hs₀.ne'] <;> ring

/-- The Cartesian isotropic Navier operator, expressed through coordinate paths. -/
noncomputable def eshelbyCartesianNavier (lam μ : ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  μ * (∑ j, deriv (fun t => deriv (fun z => u
    (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0) +
  (lam + μ) * deriv (fun t => ∑ j, deriv (fun z => u
    (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0) 0

/-- The explicit exterior displacement satisfies the Cartesian Navier equation
at every point outside the sphere, with a smooth extension across its boundary. -/
theorem eshelby_spherical_shear_exterior_equilibrium
    (lam μ : ℝ) (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0)
    (x : Fin 3 → ℝ) (hx : 1 / 2 < eshelbyShearRadiusSq x) (i : Fin 3) :
    let a := 2 * μ / (3 * (lam + 2 * μ))
    let b := (lam + μ) / (lam + 2 * μ)
    let F := eshelbyExteriorShearProfile a (2 * b / 5) 3 5
    let G := eshelbyExteriorShearProfile b (-b) 5 7
    eshelbyCartesianNavier lam μ (eshelbyShearDisplacement E F G) x i = 0 := by
  let a := 2 * μ / (3 * (lam + 2 * μ))
  let b := (lam + μ) / (lam + 2 * μ)
  let c := 2 * b / 5
  let d := -b
  let F := eshelbyExteriorShearProfile a c 3 5
  let G := eshelbyExteriorShearProfile b d 5 7
  let s := eshelbyShearRadiusSq x
  have hs : 0 < s := by change 0 < eshelbyShearRadiusSq x; linarith
  let H' := 2 * deriv (deriv F) s + 7 * deriv G s + 2 * s * deriv (deriv G) s
  have hF := exteriorProfile_deriv a c 3 5 s hx
  have hG := exteriorProfile_deriv b d 5 7 s hx
  have hFF := exteriorProfile_second a c 3 5 s hx
  have hGG := exteriorProfile_second b d 5 7 s hx
  have hDiv : HasDerivAt (eshelbyShearDivergenceFactor F G) H' s := by
    unfold eshelbyShearDivergenceFactor
    have h := ((hFF.differentiableAt.hasDerivAt.const_mul 2).add
      (((hasDerivAt_id s).const_mul 2).mul hGG.differentiableAt.hasDerivAt)).add
        (hG.differentiableAt.hasDerivAt.const_mul 5)
    apply h.congr_deriv
    simp only [id_eq, H']
    ring
  have hp₁ : s ^ (-(5 : ℝ) / 2) = s ^ (-(3 : ℝ) / 2) / s := by
    rw [show -(5 : ℝ) / 2 = -3 / 2 - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
  have hp₂ : s ^ (-(7 : ℝ) / 2) = s ^ (-(5 : ℝ) / 2) / s := by
    rw [show -(7 : ℝ) / 2 = -5 / 2 - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
  have hDen : lam + 2 * μ ≠ 0 := by
    intro h
    linarith
  have hLinear :
      μ * (4 * s * deriv (deriv F) s + 10 * deriv F s + 4 * G s) +
        2 * (lam + μ) * eshelbyShearDivergenceFactor F G s = 0 := by
    have hGValue : G s = eshelbyShearSquaredProfile b d 5 7 s :=
      eshelby_exterior_shear_profile_eq b d 5 7 s hx.le
    rw [eshelbyShearDivergenceFactor, hF.deriv, hFF.deriv, hG.deriv,
      hGValue, eshelbyShearSquaredProfile, hp₂, hp₁]
    dsimp [a, b, c, d]
    field_simp [hs.ne', hDen] <;> ring
  have hQuad : μ * (4 * s * deriv (deriv G) s + 18 * deriv G s) + 2 * (lam + μ) * H' = 0 := by
    dsimp only [H']
    rw [hFF.deriv, hG.deriv, hGG.deriv, hp₂, hp₁]
    dsimp [a, b, c, d]
    field_simp [hs.ne', hDen] <;> ring
  exact eshelby_exterior_shear_navier E F G x i lam μ H' hSym hTrace
    (exteriorShearProfile_differentiable a c 3 5)
    (exteriorShearProfile_differentiable b d 5 7)
    hFF.differentiableAt hGG.differentiableAt hDiv hLinear hQuad

private theorem extendedProfile_boundary_eventuallyEq (a b p q : ℝ)
    (x : Fin 3 → ℝ) (hx : eshelbyShearRadiusSq x = 1) (j : Fin 3) :
    (fun t => eshelbyExteriorShearProfile a b p q
      (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t))) =ᶠ[𝓝 0]
    (fun t => eshelbyShearSquaredProfile a b p q
      (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t))) := by
  let r := fun t => eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t)
  have hc : Continuous r := by
    change Continuous (fun t : ℝ => ∑ k, eshelbyShearCoordinateLine x j t k ^ 2)
    apply continuous_finsetSum Finset.univ
    intro k _
    by_cases hk : k = j
    · simp only [eshelbyShearCoordinateLine, hk, ite_true]
      fun_prop
    · simp only [eshelbyShearCoordinateLine, hk, ite_false, add_zero]
      exact continuous_const
  have hLine : eshelbyShearCoordinateLine x j 0 = x := by
    funext k
    by_cases hk : k = j <;> simp [eshelbyShearCoordinateLine, hk]
  have h0 : r 0 = 1 := by simpa only [r, hLine] using hx
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ Ioi (1 / 2 : ℝ) :=
    hc.continuousAt.eventually_mem (Ioi_mem_nhds (by rw [h0]; norm_num))
  exact hn.mono fun t ht => eshelby_exterior_shear_profile_eq a b p q _ (le_of_lt ht)

/-- The affine spherical shear field has its prescribed constant Cartesian gradient. -/
theorem eshelby_spherical_shear_interior_gradient (A : ℝ) (E : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    deriv (fun t => A * eshelbyShearLinear E (eshelbyShearCoordinateLine x j t) i) 0 =
      A * E i j := by
  have h (k : Fin 3) : HasDerivAt (fun t => eshelbyShearCoordinateLine x j t k)
      (if k = j then 1 else 0) 0 := by
    by_cases hk : k = j
    · simpa [eshelbyShearCoordinateLine, hk] using (hasDerivAt_id' (0 : ℝ)).const_add (x k)
    · simpa [eshelbyShearCoordinateLine, hk] using hasDerivAt_const (0 : ℝ) (x k)
  have hd := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (h k).const_mul (E i k))).const_mul A
  simpa [eshelbyShearLinear, mul_ite, Finset.sum_ite_eq'] using hd.deriv

/-- For a symmetric trace-free eigenstrain in a unit sphere, the affine
interior and explicit exterior satisfy strong equilibrium on their domains
and match their displacement and traction on the boundary. -/
theorem eshelby_spherical_shear_strong_transmission
    (lam μ : ℝ) (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0) :
    let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
    let a := 2 * μ / (3 * (lam + 2 * μ))
    let b := (lam + μ) / (lam + 2 * μ)
    let F := eshelbyExteriorShearProfile a (2 * b / 5) 3 5
    let G := eshelbyExteriorShearProfile b (-b) 5 7
    let uIn := fun x i => A * eshelbyShearLinear E x i
    let uOut := eshelbyShearDisplacement E F G
    (∀ x i, eshelbyCartesianNavier lam μ uIn x i = 0) ∧
    (∀ x, 1 < eshelbyShearRadiusSq x → ∀ i, eshelbyCartesianNavier lam μ uOut x i = 0) ∧
    (∀ x, eshelbyShearRadiusSq x = 1 → ∀ i,
      let D := fun j k => deriv (fun t => uOut (eshelbyShearCoordinateLine x k t) j) 0
      uOut x i = uIn x i ∧
      μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i =
        2 * μ * (A - 1) * eshelbyShearLinear E x i) := by
  let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
  let a := 2 * μ / (3 * (lam + 2 * μ))
  let b := (lam + μ) / (lam + 2 * μ)
  let c := 2 * b / 5
  let d := -b
  let F := eshelbyExteriorShearProfile a c 3 5
  let G := eshelbyExteriorShearProfile b d 5 7
  let F₀ := eshelbyShearSquaredProfile a c 3 5
  let G₀ := eshelbyShearSquaredProfile b d 5 7
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x i
    simp only [eshelbyCartesianNavier]
    simp_rw [eshelby_spherical_shear_interior_gradient _ E]
    simp
  · intro x hx i
    exact eshelby_spherical_shear_exterior_equilibrium lam μ hμ hbulk E hSym hTrace x
      (by linarith) i
  · intro x hx i
    have hm := eshelby_spherical_shear_cartesian_transmission lam μ hμ hbulk E hSym hTrace x hx i
    have he (j k : Fin 3) :
        deriv (fun t => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x k t) j) 0 =
          deriv (fun t => eshelbyShearDisplacement E F₀ G₀ (eshelbyShearCoordinateLine x k t) j) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [extendedProfile_boundary_eventuallyEq a c 3 5 x hx k,
        extendedProfile_boundary_eventuallyEq b d 5 7 x hx k] with t htF htG
      exact congrArg₂ (· + ·)
        (congrArg (· * eshelbyShearLinear E (eshelbyShearCoordinateLine x k t) j) htF)
        (congrArg (· * (eshelbyShearQuadratic E (eshelbyShearCoordinateLine x k t) *
          eshelbyShearCoordinateLine x k t j)) htG)
    have hu : eshelbyShearDisplacement E F G x i = eshelbyShearDisplacement E F₀ G₀ x i := by
      unfold eshelbyShearDisplacement
      dsimp only [F, G, F₀, G₀]
      have hr : 1 / 2 ≤ eshelbyShearRadiusSq x := by rw [hx]; norm_num
      rw [eshelby_exterior_shear_profile_eq a c 3 5 _ hr,
        eshelby_exterior_shear_profile_eq b d 5 7 _ hr]
    change eshelbyShearDisplacement E F G x i = A * eshelbyShearLinear E x i ∧ _
    refine ⟨hu.trans hm.1, ?_⟩
    change μ * (∑ j,
      (deriv (fun t => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i) 0 +
       deriv (fun t => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x i t) j) 0) * x j) +
      lam * (∑ j, deriv (fun t => eshelbyShearDisplacement E F G
        (eshelbyShearCoordinateLine x j t) j) 0) * x i = _
    simp_rw [he]
    exact hm.2

-- ===== Appended 2026-12-25 by Claude Opus 5.5 medium (EA-14 sphere: general symmetric eigenstrain) =====

section GeneralEigenstrain

/-- First coordinate derivative of the shear ansatz at an arbitrary point. -/
private noncomputable def shearLineDeriv (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ)
    (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  2 * y j * deriv F (eshelbyShearRadiusSq y) * eshelbyShearLinear E y i +
    F (eshelbyShearRadiusSq y) * E i j +
    2 * y j * deriv G (eshelbyShearRadiusSq y) * eshelbyShearQuadratic E y * y i +
    G (eshelbyShearRadiusSq y) *
      (2 * eshelbyShearLinear E y j * y i +
        eshelbyShearQuadratic E y * (if i = j then 1 else 0))

private theorem shear_line_hasDerivAt (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i k, E i k = E k i)
    (F G : ℝ → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3)
    (hF : DifferentiableAt ℝ F (eshelbyShearRadiusSq y))
    (hG : DifferentiableAt ℝ G (eshelbyShearRadiusSq y)) :
    HasDerivAt (fun z => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine y j z) i)
      (shearLineDeriv E F G y i j) 0 := by
  have hs := hasDerivAt_eshelbyRadiusSq y j
  have hz := (congrArg eshelbyShearRadiusSq (eshelbyCoordinateLine_zero y j)).symm
  have hF' := HasDerivAt.comp_of_eq 0 hF.hasDerivAt hs hz
  have hG' := HasDerivAt.comp_of_eq 0 hG.hasDerivAt hs hz
  apply ((hF'.mul (hasDerivAt_eshelbyLinear E y i j)).add
    (hG'.mul ((hasDerivAt_eshelbyQuadratic E hSym y j).mul
      (hasDerivAt_eshelbyCoordinateLine y j i)))).congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply, eshelbyCoordinateLine_zero, shearLineDeriv]
  ring

private theorem shear_line_deriv_differentiableAt (E : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i k, E i k = E k i) (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (j m k : Fin 3)
    (hF : DifferentiableAt ℝ F (eshelbyShearRadiusSq x))
    (hG : DifferentiableAt ℝ G (eshelbyShearRadiusSq x))
    (hFF : DifferentiableAt ℝ (deriv F) (eshelbyShearRadiusSq x))
    (hGG : DifferentiableAt ℝ (deriv G) (eshelbyShearRadiusSq x)) :
    DifferentiableAt ℝ
      (fun t => shearLineDeriv E F G (eshelbyShearCoordinateLine x j t) m k) 0 := by
  have hs := hasDerivAt_eshelbyRadiusSq x j
  have hz := (congrArg eshelbyShearRadiusSq (eshelbyCoordinateLine_zero x j)).symm
  have dF := (HasDerivAt.comp_of_eq 0 hF.hasDerivAt hs hz).differentiableAt
  have dG := (HasDerivAt.comp_of_eq 0 hG.hasDerivAt hs hz).differentiableAt
  have dFF := (HasDerivAt.comp_of_eq 0 hFF.hasDerivAt hs hz).differentiableAt
  have dGG := (HasDerivAt.comp_of_eq 0 hGG.hasDerivAt hs hz).differentiableAt
  have dc (n : Fin 3) := (hasDerivAt_eshelbyCoordinateLine x j n).differentiableAt
  have dl (n : Fin 3) := (hasDerivAt_eshelbyLinear E x n j).differentiableAt
  have dq := (hasDerivAt_eshelbyQuadratic E hSym x j).differentiableAt
  unfold shearLineDeriv
  exact (((((dc k).const_mul 2).mul dFF).mul (dl m)).add (dF.mul_const (E m k))).add
      (((((dc k).const_mul 2).mul dGG).mul dq).mul (dc m)) |>.add
    (dG.mul ((((dl k).const_mul 2).mul (dc m)).add (dq.mul_const _)))

/-- First coordinate derivative of a radial dilatation field `H(|y|²) y`. -/
private theorem dilatation_line_hasDerivAt (H : ℝ → ℝ) (y : Fin 3 → ℝ) (j i : Fin 3)
    (hH : DifferentiableAt ℝ H (eshelbyShearRadiusSq y)) :
    HasDerivAt (fun z => H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine y j z)) *
        eshelbyShearCoordinateLine y j z i)
      (2 * y j * deriv H (eshelbyShearRadiusSq y) * y i +
        H (eshelbyShearRadiusSq y) * (if i = j then 1 else 0)) 0 := by
  have hs := hasDerivAt_eshelbyRadiusSq y j
  have hz := (congrArg eshelbyShearRadiusSq (eshelbyCoordinateLine_zero y j)).symm
  have hH' := HasDerivAt.comp_of_eq 0 hH.hasDerivAt hs hz
  apply (hH'.mul (hasDerivAt_eshelbyCoordinateLine y j i)).congr_deriv
  simp only [Function.comp_apply, eshelbyCoordinateLine_zero]
  ring

/-- Second coordinate derivatives of a radial dilatation field. -/
private theorem dilatation_second_hasDerivAt (H : ℝ → ℝ) (hH : Differentiable ℝ H)
    (x : Fin 3 → ℝ) (hHH : DifferentiableAt ℝ (deriv H) (eshelbyShearRadiusSq x))
    (j k m : Fin 3) :
    HasDerivAt (fun t => deriv (fun z =>
        H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z)) *
          eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z m) 0)
      (2 * (if k = j then 1 else 0) * deriv H (eshelbyShearRadiusSq x) * x m +
        4 * x k * x j * deriv (deriv H) (eshelbyShearRadiusSq x) * x m +
        2 * x k * deriv H (eshelbyShearRadiusSq x) * (if m = j then 1 else 0) +
        2 * x j * deriv H (eshelbyShearRadiusSq x) * (if m = k then 1 else 0)) 0 := by
  have hfun : (fun t => deriv (fun z =>
        H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z)) *
          eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z m) 0) =
      fun t => 2 * eshelbyShearCoordinateLine x j t k *
          deriv H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t)) *
          eshelbyShearCoordinateLine x j t m +
        H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t)) *
          (if m = k then 1 else 0) := by
    funext t
    exact (dilatation_line_hasDerivAt H _ k m (hH _)).deriv
  rw [hfun]
  have hs := hasDerivAt_eshelbyRadiusSq x j
  have hz := (congrArg eshelbyShearRadiusSq (eshelbyCoordinateLine_zero x j)).symm
  have hH' := HasDerivAt.comp_of_eq 0 (hH _).hasDerivAt hs hz
  have hHH' := HasDerivAt.comp_of_eq 0 hHH.hasDerivAt hs hz
  apply (((((hasDerivAt_eshelbyCoordinateLine x j k).const_mul 2).mul hHH').mul
    (hasDerivAt_eshelbyCoordinateLine x j m)).add
      (hH'.mul_const (if m = k then (1 : ℝ) else 0))).congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply, eshelbyCoordinateLine_zero]
  ring

/-- The Cartesian Navier operator of a radial dilatation field. -/
private theorem dilatation_navier (lam μ : ℝ) (H : ℝ → ℝ) (hH : Differentiable ℝ H)
    (x : Fin 3 → ℝ) (hHH : DifferentiableAt ℝ (deriv H) (eshelbyShearRadiusSq x)) (i : Fin 3) :
    eshelbyCartesianNavier lam μ (fun y m => H (eshelbyShearRadiusSq y) * y m) x i =
      (lam + 2 * μ) * (10 * deriv H (eshelbyShearRadiusSq x) +
        4 * eshelbyShearRadiusSq x * deriv (deriv H) (eshelbyShearRadiusSq x)) * x i := by
  have h2 (j k m : Fin 3) := (dilatation_second_hasDerivAt H hH x hHH j k m).deriv
  have hgd : deriv (fun t => ∑ j, deriv (fun z =>
        H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z)) *
          eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z j) 0) 0 =
      ∑ k, (2 * (if k = i then 1 else 0) * deriv H (eshelbyShearRadiusSq x) * x k +
        4 * x k * x i * deriv (deriv H) (eshelbyShearRadiusSq x) * x k +
        2 * x k * deriv H (eshelbyShearRadiusSq x) * (if k = i then 1 else 0) +
        2 * x i * deriv H (eshelbyShearRadiusSq x) * (if k = k then 1 else 0)) :=
    (HasDerivAt.fun_sum (u := Finset.univ)
      fun k _ => dilatation_second_hasDerivAt H hH x hHH i k k).deriv
  simp only [eshelbyCartesianNavier]
  rw [hgd]
  simp only [h2]
  simp only [Fin.sum_univ_three, eshelbyShearRadiusSq]
  fin_cases i <;> simp <;> ring

/-- Additivity of the Cartesian Navier operator for line-differentiable fields. -/
private theorem cartesianNavier_add (lam μ : ℝ) (u v : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3)
    (hu : ∀ y k m, DifferentiableAt ℝ (fun z => u (eshelbyShearCoordinateLine y k z) m) 0)
    (hv : ∀ y k m, DifferentiableAt ℝ (fun z => v (eshelbyShearCoordinateLine y k z) m) 0)
    (hu2 : ∀ j k m, DifferentiableAt ℝ (fun t => deriv (fun z =>
      u (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z) m) 0) 0)
    (hv2 : ∀ j k m, DifferentiableAt ℝ (fun t => deriv (fun z =>
      v (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z) m) 0) 0) :
    eshelbyCartesianNavier lam μ (fun y m => u y m + v y m) x i =
      eshelbyCartesianNavier lam μ u x i + eshelbyCartesianNavier lam μ v x i := by
  have hin : ∀ y k m, deriv (fun z => u (eshelbyShearCoordinateLine y k z) m +
      v (eshelbyShearCoordinateLine y k z) m) 0 =
      deriv (fun z => u (eshelbyShearCoordinateLine y k z) m) 0 +
        deriv (fun z => v (eshelbyShearCoordinateLine y k z) m) 0 :=
    fun y k m => deriv_add (hu y k m) (hv y k m)
  have hlap : ∀ j, deriv (fun t =>
      deriv (fun z => u (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0 +
      deriv (fun z => v (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0 =
      deriv (fun t => deriv (fun z =>
        u (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0 +
      deriv (fun t => deriv (fun z =>
        v (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0 :=
    fun j => deriv_add (hu2 j j i) (hv2 j j i)
  have hgd : deriv (fun t => ∑ j,
      (deriv (fun z => u (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0 +
      deriv (fun z => v (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0)) 0 =
      deriv (fun t => ∑ j, deriv (fun z =>
        u (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0) 0 +
      deriv (fun t => ∑ j, deriv (fun z =>
        v (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0) 0 := by
    simp only [Finset.sum_add_distrib]
    exact deriv_add (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hu2 i j j)
      (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hv2 i j j)
  simp only [eshelbyCartesianNavier, hin]
  rw [hgd]
  simp only [hlap, Finset.sum_add_distrib]
  ring

/-- **Eshelby's spherical inclusion (EA-14, sphere case)** for an arbitrary symmetric uniform
eigenstrain `E` in the isotropic same-modulus unit-sphere model. Split `E = E₀ + e I` with
`e = tr E / 3` and `E₀` trace-free. The interior field `A E₀ x + B e x` has the uniform strain
`A E₀ + B e I`; the exterior field is the trace-free shear multipole field for `E₀` plus the
dilatational field `B e x / |x|³` (smoothly continued inside `|x|² = 1/2`). Both satisfy the
Navier equations on their domains, and on the unit sphere the displacements agree and the
exterior traction equals the traction of the interior stress `C : (∇uᵢₙ - E)`. -/
theorem eshelby_spherical_inclusion_strong_transmission
    (lam μ : ℝ) (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i) :
    let e := (∑ j, E j j) / 3
    let E₀ := fun i j => E i j - e * (if i = j then 1 else 0)
    let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
    let B := (3 * lam + 2 * μ) / (3 * (lam + 2 * μ))
    let a := 2 * μ / (3 * (lam + 2 * μ))
    let b := (lam + μ) / (lam + 2 * μ)
    let F := eshelbyExteriorShearProfile a (2 * b / 5) 3 5
    let G := eshelbyExteriorShearProfile b (-b) 5 7
    let H := eshelbyExteriorShearProfile (B * e) 0 3 3
    let uIn := fun (x : Fin 3 → ℝ) (i : Fin 3) =>
      A * eshelbyShearLinear E₀ x i + B * e * x i
    let uOut := fun (x : Fin 3 → ℝ) (i : Fin 3) =>
      eshelbyShearDisplacement E₀ F G x i + H (eshelbyShearRadiusSq x) * x i
    let grad := fun (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) (j k : Fin 3) =>
      deriv (fun t => u (eshelbyShearCoordinateLine x k t) j) 0
    (∀ x j k, grad uIn x j k = A * E₀ j k + B * e * (if j = k then 1 else 0)) ∧
    (∀ x i, eshelbyCartesianNavier lam μ uIn x i = 0) ∧
    (∀ x, 1 < eshelbyShearRadiusSq x → ∀ i, eshelbyCartesianNavier lam μ uOut x i = 0) ∧
    (∀ x, eshelbyShearRadiusSq x = 1 → ∀ i,
      uOut x i = uIn x i ∧
      μ * (∑ j, (grad uOut x i j + grad uOut x j i) * x j) +
          lam * (∑ j, grad uOut x j j) * x i =
        μ * (∑ j, ((grad uIn x i j - E i j) + (grad uIn x j i - E j i)) * x j) +
          lam * (∑ j, (grad uIn x j j - E j j)) * x i) := by
  intro e E₀ A B a b F G H uIn uOut grad
  have hSym₀ : ∀ i j, E₀ i j = E₀ j i := by
    intro i j
    show E i j - e * (if i = j then 1 else 0) = E j i - e * (if j = i then 1 else 0)
    rw [hSym i j]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun h' => absurd h' (Ne.symm h))]
  have hTr₀ : ∑ j, E₀ j j = 0 := by
    show ∑ j, (E j j - e * (if j = j then 1 else 0)) = 0
    simp only [ite_true, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, e]
    push_cast
    ring
  have hDen : 0 < lam + 2 * μ := by linarith
  -- interior
  have hIn : ∀ y k m, HasDerivAt (fun z => uIn (eshelbyShearCoordinateLine y k z) m)
      (A * E₀ m k + B * e * (if m = k then 1 else 0)) 0 := fun y k m =>
    ((hasDerivAt_eshelbyLinear E₀ y m k).const_mul A).add
      ((hasDerivAt_eshelbyCoordinateLine y k m).const_mul (B * e))
  have hgi : ∀ x m k, grad uIn x m k = A * E₀ m k + B * e * (if m = k then 1 else 0) :=
    fun x m k => (hIn x k m).deriv
  -- profile facts
  have hFd : Differentiable ℝ F := exteriorShearProfile_differentiable _ _ _ _
  have hGd : Differentiable ℝ G := exteriorShearProfile_differentiable _ _ _ _
  have hHd : Differentiable ℝ H := exteriorShearProfile_differentiable _ _ _ _
  -- exterior line differentiability
  have hu : ∀ y k m, DifferentiableAt ℝ
      (fun z => eshelbyShearDisplacement E₀ F G (eshelbyShearCoordinateLine y k z) m) 0 :=
    fun y k m => (shear_line_hasDerivAt E₀ hSym₀ F G y m k (hFd _) (hGd _)).differentiableAt
  have hv : ∀ y k m, DifferentiableAt ℝ (fun z =>
      H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine y k z)) *
        eshelbyShearCoordinateLine y k z m) 0 :=
    fun y k m => (dilatation_line_hasDerivAt H y k m (hHd _)).differentiableAt
  refine ⟨fun x j k => hgi x j k, ?_, ?_, ?_⟩
  · intro x i
    have hc : ∀ y k m, deriv (fun z => uIn (eshelbyShearCoordinateLine y k z) m) 0 =
        A * E₀ m k + B * e * (if m = k then 1 else 0) := fun y k m => (hIn y k m).deriv
    simp only [eshelbyCartesianNavier, hc]
    simp
  · intro x hx i
    have hx' : 1 / 2 < eshelbyShearRadiusSq x := by linarith
    have hFF := (exteriorProfile_second a (2 * b / 5) 3 5 _ hx').differentiableAt
    have hGG := (exteriorProfile_second b (-b) 5 7 _ hx').differentiableAt
    have hHH := (exteriorProfile_second (B * e) 0 3 3 _ hx').differentiableAt
    have hu2 : ∀ j k m, DifferentiableAt ℝ (fun t => deriv (fun z =>
        eshelbyShearDisplacement E₀ F G
          (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z) m) 0) 0 := by
      intro j k m
      have hfun : (fun t => deriv (fun z => eshelbyShearDisplacement E₀ F G
          (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z) m) 0) =
          fun t => shearLineDeriv E₀ F G (eshelbyShearCoordinateLine x j t) m k := by
        funext t
        exact (shear_line_hasDerivAt E₀ hSym₀ F G _ m k (hFd _) (hGd _)).deriv
      rw [hfun]
      exact shear_line_deriv_differentiableAt E₀ hSym₀ F G x j m k (hFd _) (hGd _) hFF hGG
    have hv2 : ∀ j k m, DifferentiableAt ℝ (fun t => deriv (fun z =>
        H (eshelbyShearRadiusSq
            (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z)) *
          eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) k z m) 0) 0 :=
      fun j k m => (dilatation_second_hasDerivAt H hHd x hHH j k m).differentiableAt
    have hsplit := cartesianNavier_add lam μ (eshelbyShearDisplacement E₀ F G)
      (fun y m => H (eshelbyShearRadiusSq y) * y m) x i hu hv hu2 hv2
    have hshear : eshelbyCartesianNavier lam μ (eshelbyShearDisplacement E₀ F G) x i = 0 :=
      eshelby_spherical_shear_exterior_equilibrium lam μ hμ hbulk E₀ hSym₀ hTr₀ x hx' i
    have hdil := dilatation_navier lam μ H hHd x hHH i
    have hH1 := exteriorProfile_deriv (B * e) 0 3 3 _ hx'
    have hH2 := exteriorProfile_second (B * e) 0 3 3 _ hx'
    have hs : 0 < eshelbyShearRadiusSq x := by linarith
    change eshelbyCartesianNavier lam μ
      (fun y m => eshelbyShearDisplacement E₀ F G y m + H (eshelbyShearRadiusSq y) * y m) x i = 0
    rw [hsplit, hshear, hdil, hH1.deriv, hH2.deriv]
    field_simp
    ring
  · intro x hx i
    have hsh : eshelbyShearDisplacement E₀ F G x i = A * eshelbyShearLinear E₀ x i ∧
        μ * (∑ j, (deriv (fun t => eshelbyShearDisplacement E₀ F G
            (eshelbyShearCoordinateLine x j t) i) 0 +
          deriv (fun t => eshelbyShearDisplacement E₀ F G
            (eshelbyShearCoordinateLine x i t) j) 0) * x j) +
          lam * (∑ j, deriv (fun t => eshelbyShearDisplacement E₀ F G
            (eshelbyShearCoordinateLine x j t) j) 0) * x i =
        2 * μ * (A - 1) * eshelbyShearLinear E₀ x i :=
      (eshelby_spherical_shear_strong_transmission lam μ hμ hbulk E₀ hSym₀ hTr₀).2.2 x hx i
    have hHval : H 1 = B * e := by
      show eshelbyExteriorShearProfile (B * e) 0 3 3 1 = B * e
      rw [eshelby_exterior_shear_profile_eq _ _ _ _ 1 (by norm_num)]
      simp [eshelbyShearSquaredProfile]
    have hHder : deriv H 1 = -(3 / 2) * (B * e) := by
      rw [(exteriorProfile_deriv (B * e) 0 3 3 1 (by norm_num)).deriv]
      simp only [Real.one_rpow]
      ring
    have hgo : ∀ m k, grad uOut x m k =
        deriv (fun t => eshelbyShearDisplacement E₀ F G (eshelbyShearCoordinateLine x k t) m) 0 +
          (2 * x k * (-(3 / 2) * (B * e)) * x m + B * e * (if m = k then 1 else 0)) := by
      intro m k
      show deriv (fun t => eshelbyShearDisplacement E₀ F G (eshelbyShearCoordinateLine x k t) m +
        H (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x k t)) *
          eshelbyShearCoordinateLine x k t m) 0 = _
      have hd := ((hu x k m).hasDerivAt.fun_add
        (dilatation_line_hasDerivAt H x k m (hHd _))).deriv
      rw [hx, hHval, hHder] at hd
      exact hd
    refine ⟨?_, ?_⟩
    · show eshelbyShearDisplacement E₀ F G x i + H (eshelbyShearRadiusSq x) * x i =
        A * eshelbyShearLinear E₀ x i + B * e * x i
      rw [hsh.1, hx, hHval]
    · have ht := hsh.2
      have hz1 : (6 * μ + 3 * lam) * B * e * x i * (eshelbyShearRadiusSq x - 1) = 0 := by
        rw [hx]; ring
      have hz2 : e * x i * (B * (6 * μ + 3 * lam) - (2 * μ + 3 * lam)) = 0 := by
        have : B * (6 * μ + 3 * lam) - (2 * μ + 3 * lam) = 0 := by
          simp only [B]
          field_simp
          ring
        rw [this, mul_zero]
      have hz3 : lam * (A - 1) * x i * (∑ j, E₀ j j) = 0 := by rw [hTr₀, mul_zero]
      have hz4 : μ * (A - 1) * (∑ j, (E₀ j i - E₀ i j) * x j) = 0 := by
        rw [Finset.sum_eq_zero fun j _ => by rw [hSym₀ j i, sub_self, zero_mul], mul_zero]
      have hE : ∀ m k, E m k = E₀ m k + e * (if m = k then 1 else 0) := by
        intro m k; simp only [E₀]; ring
      simp only [hgo, hgi, hE]
      clear_value e E₀ A B a b F G H uIn uOut grad
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;>
        simp only [Fin.sum_univ_three, eshelbyShearRadiusSq, eshelbyShearLinear] at ht hz1 hz3 hz4 ⊢ <;>
        simp only [Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero,
          add_zero] at ⊢ <;>
        linear_combination ht - hz1 - hz2 - hz3 - hz4

end GeneralEigenstrain

end Coelestis.Elasticity
