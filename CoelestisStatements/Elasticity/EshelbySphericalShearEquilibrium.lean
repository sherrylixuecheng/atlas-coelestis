import CoelestisStatements.Elasticity.EshelbyExteriorNavier
import CoelestisStatements.Elasticity.EshelbySphericalTransmission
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

end Coelestis.Elasticity
