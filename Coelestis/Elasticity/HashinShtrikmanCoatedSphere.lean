import Coelestis.Elasticity.HashinShtrikman
import Coelestis.Elasticity.EshelbySphericalDilatation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# EA-16 · The hydrostatic response of a coated sphere

A core of radius `a` is surrounded by a concentric isotropic coat out to radius `b`.
The interface has continuous radial displacement and traction. A prescribed uniform
outer dilation gives a radial traction whose coefficient is the native Hashin–Shtrikman
bulk formula with the coat as the reference phase. The radial displacement is regular
at the centre. Uniqueness is within radial fields. This is the response of a single
coated sphere under prescribed dilation.
-/

namespace Coelestis.Elasticity

open Set Filter
open scoped Topology ContDiff

/-- Source-free three-dimensional radial stress divergence, using the native
zero-eigenstrain radial and tangential constitutive stresses. -/
noncomputable def coatedSphereRadialResidual (K G : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (eshelbyRadialStress K G 0 u) r +
    2 / r * (eshelbyRadialStress K G 0 u r - eshelbyTangentialStress K G 0 u r)

/-- The core volume fraction. -/
noncomputable def coatedSphereCoreFraction (a b : ℝ) : ℝ := a ^ 3 / b ^ 3

/-- The positive denominator in the transmission solution for positive moduli
and a core strictly inside the outer sphere. -/
noncomputable def coatedSphereDenominator (a b Kc Ks Gs : ℝ) : ℝ :=
  3 * Kc + 4 * Gs - 3 * coatedSphereCoreFraction a b * (Kc - Ks)

/-- The regular radial core displacement. -/
noncomputable def coatedSphereCore (a b Kc Ks Gs e : ℝ) (r : ℝ) : ℝ :=
  (e * (3 * Ks + 4 * Gs) / coatedSphereDenominator a b Kc Ks Gs) * r

/-- The radial displacement in the concentric coat. -/
noncomputable def coatedSphereCoat (a b Kc Ks Gs e : ℝ) (r : ℝ) : ℝ :=
  (e * (3 * Kc + 4 * Gs) / coatedSphereDenominator a b Kc Ks Gs) * r +
    (-3 * e * (Kc - Ks) * a ^ 3 / coatedSphereDenominator a b Kc Ks Gs) / r ^ 2

/-- A regular radial solution with source-free equilibrium on each open phase,
perfect bonding at the interface, and prescribed displacement at the outer radius. -/
def IsCoatedSphereRadialSolution (a b Kc Gc Ks Gs e : ℝ) (uc us : ℝ → ℝ) : Prop :=
  ContinuousAt uc 0 ∧ ContDiffOn ℝ 2 uc (Ioi 0) ∧ ContDiffOn ℝ 2 us (Ioi 0) ∧
    (∀ r ∈ Ioo 0 a, coatedSphereRadialResidual Kc Gc uc r = 0) ∧
    (∀ r ∈ Ioo a b, coatedSphereRadialResidual Ks Gs us r = 0) ∧
    uc a = us a ∧ eshelbyRadialStress Kc Gc 0 uc a = eshelbyRadialStress Ks Gs 0 us a ∧
    us b = e * b

private lemma coated_fraction_bounds (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < coatedSphereCoreFraction a b ∧ coatedSphereCoreFraction a b < 1 := by
  have hb := ha.trans hab
  unfold coatedSphereCoreFraction
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hab ha.le (n := 3) (by norm_num))⟩

private lemma coated_denominator_pos (a b Kc Ks Gs : ℝ)
    (ha : 0 < a) (hab : a < b) (hKc : 0 < Kc) (hKs : 0 < Ks) (hGs : 0 < Gs) :
    0 < coatedSphereDenominator a b Kc Ks Gs := by
  obtain ⟨hf, hf1⟩ := coated_fraction_bounds a b ha hab
  have hComplement := sub_pos.mpr hf1
  have heq : coatedSphereDenominator a b Kc Ks Gs =
      4 * Gs + 3 * ((1 - coatedSphereCoreFraction a b) * Kc + coatedSphereCoreFraction a b * Ks) := by
    unfold coatedSphereDenominator
    ring
  rw [heq]
  positivity

private lemma coated_div_deriv (B r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => B / s ^ 2) (-(2 * B) / r ^ 3) r := by
  have h := (hasDerivAt_const r B).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

private lemma coated_basis_stress (K G A B r : ℝ) (hr : r ≠ 0) :
    eshelbyRadialStress K G 0 (fun s => A * s + B / s ^ 2) r = 3 * K * A - 4 * G * B / r ^ 3 ∧
    eshelbyTangentialStress K G 0 (fun s => A * s + B / s ^ 2) r = 3 * K * A + 2 * G * B / r ^ 3 := by
  have hd : deriv (fun s => A * s + B / s ^ 2) r = A + -(2 * B) / r ^ 3 := by
    simpa only [mul_one] using
      (((hasDerivAt_id' r).const_mul A).fun_add (coated_div_deriv B r hr)).deriv
  constructor <;> simp only [eshelbyRadialStress, eshelbyTangentialStress, hd] <;>
    field_simp <;> ring

private lemma coated_basis_smooth (A B : ℝ) :
    ContDiffOn ℝ 2 (fun r => A * r + B / r ^ 2) (Ioi 0) := by
  have hDen (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ 2 ≠ 0 :=
    pow_ne_zero 2 (show 0 < r from hr).ne'
  exact (contDiffOn_const.mul contDiffOn_id).add
    (contDiffOn_const.div (contDiffOn_id.pow 2) hDen)

private lemma coated_basis_equilibrium (K G A B r : ℝ) (hr : 0 < r) :
    coatedSphereRadialResidual K G (fun s => A * s + B / s ^ 2) r = 0 := by
  have hNear : eshelbyRadialStress K G 0 (fun s => A * s + B / s ^ 2) =ᶠ[𝓝 r]
      fun s => 3 * K * A - 4 * G * B / s ^ 3 :=
    (eventually_ne_nhds hr.ne').mono fun s hs => (coated_basis_stress K G A B s hs).1
  have hd : deriv (fun s => 3 * K * A - 4 * G * B / s ^ 3) r = 12 * G * B / r ^ 4 := by
    have h := (hasDerivAt_const r (3 * K * A)).sub
      ((hasDerivAt_const r (4 * G * B)).div ((hasDerivAt_id r).pow 3) (pow_ne_zero _ hr.ne'))
    refine h.deriv.trans ?_
    simp only [Pi.pow_apply, id_eq]
    field_simp
    ring
  obtain ⟨hR, hT⟩ := coated_basis_stress K G A B r hr.ne'
  rw [coatedSphereRadialResidual, Filter.EventuallyEq.deriv_eq hNear, hR, hT, hd]
  field_simp
  ring

private lemma coated_linear_stress (K G C r : ℝ) (hr : r ≠ 0) :
    eshelbyRadialStress K G 0 (fun s => C * s) r = 3 * K * C := by
  have h := (coated_basis_stress K G C 0 r hr).1
  simpa only [zero_div, add_zero, mul_zero, sub_zero] using h

private lemma coated_linear_equilibrium (K G C r : ℝ) (hr : 0 < r) :
    coatedSphereRadialResidual K G (fun s => C * s) r = 0 := by
  simpa only [zero_div, add_zero] using coated_basis_equilibrium K G C 0 r hr

/-- The coated sphere satisfies actual radial equilibrium and transmission and
its outer stress is the bulk formula with the shell as reference phase. -/
theorem coated_sphere_hydrostatic_response (a b Kc Gc Ks Gs e : ℝ)
    (ha : 0 < a) (hab : a < b) (hKc : 0 < Kc) (hGc : 0 < Gc) (hKs : 0 < Ks) (hGs : 0 < Gs) :
    let f := coatedSphereCoreFraction a b
    let uc := coatedSphereCore a b Kc Ks Gs e
    let us := coatedSphereCoat a b Kc Ks Gs e
    IsCoatedSphereRadialSolution a b Kc Gc Ks Gs e uc us ∧
      eshelbyRadialStress Ks Gs 0 us b = 3 * e * hsBulkLower (1 - f) f Ks Kc Gs := by
  let f := coatedSphereCoreFraction a b
  let D := coatedSphereDenominator a b Kc Ks Gs
  let C := e * (3 * Ks + 4 * Gs) / D
  let A := e * (3 * Kc + 4 * Gs) / D
  let B := -3 * e * (Kc - Ks) * a ^ 3 / D
  let uc : ℝ → ℝ := fun r => C * r
  let us : ℝ → ℝ := fun r => A * r + B / r ^ 2
  have hb := ha.trans hab
  have hD : 0 < D := coated_denominator_pos a b Kc Ks Gs ha hab hKc hKs hGs
  have hID : D = 3 * Kc + 4 * Gs - 3 * f * (Kc - Ks) := rfl
  have hBcore : B / a ^ 3 = -3 * e * (Kc - Ks) / D := by
    dsimp only [B]
    field_simp [hD.ne', ha.ne']
  have hBcoat : B / b ^ 3 = -3 * e * (Kc - Ks) * f / D := by
    dsimp only [B, f, coatedSphereCoreFraction]
    ring
  have hCoreTraction (r : ℝ) (hr : 0 < r) :
      eshelbyRadialStress Kc Gc 0 uc r = 3 * Kc * C := coated_linear_stress Kc Gc C r hr.ne'
  have hCoatTraction (r : ℝ) (hr : 0 < r) :
      eshelbyRadialStress Ks Gs 0 us r = 3 * Ks * A - 4 * Gs * B / r ^ 3 :=
    (coated_basis_stress Ks Gs A B r hr.ne').1
  have hCs : ContDiff ℝ 2 uc := by dsimp only [uc]; fun_prop
  change IsCoatedSphereRadialSolution a b Kc Gc Ks Gs e uc us ∧
    eshelbyRadialStress Ks Gs 0 us b = 3 * e * hsBulkLower (1 - f) f Ks Kc Gs
  refine ⟨⟨hCs.continuous.continuousAt, hCs.contDiffOn, coated_basis_smooth A B,
    fun r hr => coated_linear_equilibrium Kc Gc C r hr.1,
    fun r hr => coated_basis_equilibrium Ks Gs A B r (ha.trans hr.1), ?_, ?_, ?_⟩, ?_⟩
  · change C * a = A * a + B / a ^ 2
    have hscaled : B / a ^ 2 = (B / a ^ 3) * a := by field_simp [ha.ne']
    rw [hscaled, hBcore]
    dsimp only [C, A]
    ring
  · rw [hCoreTraction a ha, hCoatTraction a ha, mul_div_assoc, hBcore]
    dsimp only [C, A]
    ring
  · change A * b + B / b ^ 2 = e * b
    have hscaled : B / b ^ 2 = (B / b ^ 3) * b := by field_simp [hb.ne']
    rw [hscaled, hBcoat]
    dsimp only [A]
    field_simp [hD.ne']
    rw [hID]
    ring
  · rw [hCoatTraction b hb, mul_div_assoc, hBcoat]
    have hDen : 3 * Ks + 4 * Gs + 3 * (1 - f) * (Kc - Ks) = D := by rw [hID]; ring
    rw [hsBulkLower, hDen]
    dsimp only [A]
    field_simp [hD.ne']
    rw [hID]
    ring

private lemma coated_positive_derivatives (u : ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r := by
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 r := Ioi_mem_nhds hr
  have hu' := hu.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)
  exact ⟨(hu.differentiableOn (by norm_num) r hr).differentiableAt hmem,
    (hu'.differentiableOn_one r hr).differentiableAt hmem⟩

private lemma coated_euler_from_native (K G : ℝ) (hK : 0 < K) (hG : 0 < G)
    (u : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Ioi 0)) (r : ℝ) (hr : 0 < r)
    (hEquilibrium : coatedSphereRadialResidual K G u r = 0) :
    deriv (deriv u) r + 2 * deriv u r / r - 2 * u r / r ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := coated_positive_derivatives u hu r hr
  let d := (deriv u r * r - u r) / r ^ 2
  have hQuot : HasDerivAt (fun x => u x / x) d r := by
    simpa only [d, mul_one] using h1.hasDerivAt.fun_div (hasDerivAt_id' r) hr.ne'
  have hStress : deriv (eshelbyRadialStress K G 0 u) r =
      K * (deriv (deriv u) r + 2 * d) + 4 * G / 3 * (deriv (deriv u) r - d) := by
    have h := ((h2.hasDerivAt.fun_add (hQuot.const_mul 2)).const_mul K).fun_add
      ((h2.hasDerivAt.fun_sub hQuot).const_mul (4 * G / 3))
    have hStressFunction : eshelbyRadialStress K G 0 u =
        fun x => K * (deriv u x + 2 * (u x / x)) + 4 * G / 3 * (deriv u x - u x / x) := by
      funext x
      simp only [eshelbyRadialStress, mul_zero, sub_zero]
    rw [hStressFunction]
    exact h.deriv
  have hId : coatedSphereRadialResidual K G u r =
      (K + 4 * G / 3) * (deriv (deriv u) r + 2 * deriv u r / r - 2 * u r / r ^ 2) := by
    rw [coatedSphereRadialResidual, hStress]
    dsimp only [d, eshelbyRadialStress, eshelbyTangentialStress]
    field_simp [hr.ne']
    ring
  rw [hEquilibrium] at hId
  exact (mul_eq_zero.mp hId.symm).resolve_left (by positivity)

private lemma coated_euler_representation (a b : ℝ) (ha : 0 ≤ a)
    (u : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Ioi 0))
    (hEq : ∀ r ∈ Ioo a b, deriv (deriv u) r + 2 * deriv u r / r - 2 * u r / r ^ 2 = 0) :
    ∃ A B : ℝ, EqOn u (fun r => A * r + B / r ^ 2) (Ioo a b) := by
  let F : ℝ → ℝ := fun r => (deriv u r + 2 * (u r / r)) / 3
  let H : ℝ → ℝ := fun r => (r ^ 2 * u r - r ^ 3 * deriv u r) / 3
  have hF (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F 0 r := by
    have hpos := ha.trans_lt hr.1
    obtain ⟨h1, h2⟩ := coated_positive_derivatives u hu r hpos
    have hQuot := h1.hasDerivAt.div (hasDerivAt_id' r) hpos.ne'
    have h := (h2.hasDerivAt.add (hQuot.const_mul 2)).div_const 3
    refine h.congr_deriv ?_
    have hId : (deriv (deriv u) r + 2 * ((deriv u r * r - u r * 1) / r ^ 2)) / 3 =
        (deriv (deriv u) r + 2 * deriv u r / r - 2 * u r / r ^ 2) / 3 := by
      field_simp [hpos.ne']
      ring
    simpa only [id_eq, mul_one, hEq r hr, zero_div] using hId
  have hH (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt H 0 r := by
    have hpos := ha.trans_lt hr.1
    obtain ⟨h1, h2⟩ := coated_positive_derivatives u hu r hpos
    have ha2 : HasDerivAt (fun x => x ^ 2) (2 * r) r := by
      simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using hasDerivAt_pow 2 r
    have ha3 : HasDerivAt (fun x => x ^ 3) (3 * r ^ 2) r := by
      simpa only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl] using hasDerivAt_pow 3 r
    have h := ((ha2.mul h1.hasDerivAt).sub (ha3.mul h2.hasDerivAt)).div_const 3
    refine h.congr_deriv ?_
    have hId : ((2 * r * u r + r ^ 2 * deriv u r) -
        (3 * r ^ 2 * deriv u r + r ^ 3 * deriv (deriv u) r)) / 3 =
        (-r ^ 3 / 3) * (deriv (deriv u) r + 2 * deriv u r / r - 2 * u r / r ^ 2) := by
      field_simp [hpos.ne']
      ring
    simpa only [hEq r hr, mul_zero] using hId
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected (fun r hr => (hF r hr).differentiableAt.differentiableWithinAt)
    (show EqOn (deriv F) 0 (Ioo a b) from fun r hr => (hF r hr).deriv)
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected (fun r hr => (hH r hr).differentiableAt.differentiableWithinAt)
    (show EqOn (deriv H) 0 (Ioo a b) from fun r hr => (hH r hr).deriv)
  refine ⟨A, B, fun r hr => ?_⟩
  have hpos := ha.trans_lt hr.1
  rw [← hA r hr, ← hB r hr]
  dsimp only [F, H]
  field_simp [hpos.ne']
  ring

private lemma coated_extend_eq (a b : ℝ) (hab : a < b) (u v : ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hSub : Ioo a b ⊆ Ioi (0 : ℝ))
    (hEq : EqOn u v (Ioo a b)) :
    EqOn u v (Icc a b ∩ Ioi 0) ∧ EqOn (deriv u) (deriv v) (Icc a b ∩ Ioi 0) := by
  have hSmall : Ioo a b ⊆ Icc a b ∩ Ioi 0 := subset_inter Ioo_subset_Icc_self hSub
  have hBig : Icc a b ∩ Ioi 0 ⊆ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact inter_subset_left
  have hEq' : EqOn (deriv u) (deriv v) (Ioo a b) := by
    intro x hx
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
    have hE : u =ᶠ[𝓝 x] v := hNear.mono fun _ hy => hEq hy
    exact Filter.EventuallyEq.deriv_eq hE
  exact ⟨hEq.of_subset_closure (hu.continuousOn.mono inter_subset_right)
      (hv.continuousOn.mono inter_subset_right) hSmall hBig,
    hEq'.of_subset_closure
      ((hu.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono inter_subset_right)
      ((hv.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono inter_subset_right)
      hSmall hBig⟩

private lemma coated_regular_core (a : ℝ) (ha : 0 < a) (u : ℝ → ℝ)
    (h0 : ContinuousAt u 0) (hu : ContDiffOn ℝ 2 u (Ioi 0))
    (hEq : ∀ r ∈ Ioo 0 a, deriv (deriv u) r + 2 * deriv u r / r - 2 * u r / r ^ 2 = 0) :
    ∃ C : ℝ, EqOn u (fun r => C * r) (Icc 0 a) ∧
      EqOn (deriv u) (deriv (fun r => C * r)) (Ioc 0 a) := by
  obtain ⟨A, B, hAB⟩ := coated_euler_representation 0 a le_rfl u hu hEq
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 a := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ha).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with r h0r har
    exact ⟨h0r, har⟩
  have hT1 : Tendsto (fun r : ℝ => r ^ 2 * u r) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mul h0.tendsto
    simpa only [Pi.pow_apply, id_eq, zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
      h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hT2 : Tendsto (fun r : ℝ => A * r ^ 3 + B) (𝓝[>] 0) (𝓝 B) := by
    have hc : ContinuousAt (fun r : ℝ => A * r ^ 3 + B) 0 := by fun_prop
    simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_add] using
      hc.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hEventually : (fun r : ℝ => r ^ 2 * u r) =ᶠ[𝓝[>] 0] fun r => A * r ^ 3 + B :=
    hNear.mono fun r hr => by
      change r ^ 2 * u r = A * r ^ 3 + B
      rw [hAB hr]
      field_simp [(show 0 < r from hr.1).ne']
  have hB : B = 0 := (tendsto_nhds_unique_of_eventuallyEq hT1 hT2 hEventually).symm
  have hLin : EqOn u (fun r => A * r) (Ioo 0 a) := by
    simpa only [hB, zero_div, add_zero] using hAB
  have hLinSmooth : ContDiff ℝ 2 (fun r : ℝ => A * r) := by fun_prop
  obtain ⟨hExt, hExt'⟩ := coated_extend_eq 0 a ha u (fun r => A * r)
    hu hLinSmooth.contDiffOn Ioo_subset_Ioi_self hLin
  have hOrigin : u 0 = A * 0 := by
    have hz : ContinuousAt (fun r : ℝ => A * r) 0 := by fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq (h0.tendsto.mono_left nhdsWithin_le_nhds)
      (hz.tendsto.mono_left nhdsWithin_le_nhds) (hNear.mono fun _ hr => hLin hr)
  refine ⟨A, ?_, ?_⟩
  · intro r hr
    rcases hr.1.eq_or_lt with heq | hlt
    · rw [← heq]
      exact hOrigin
    · exact hExt ⟨hr, hlt⟩
  · intro r hr
    exact hExt' ⟨⟨hr.1.le, hr.2⟩, hr.1⟩

/-- Every regular radial solution agrees with the explicit core and coat on
their physical intervals. -/
theorem coated_sphere_radial_uniqueness (a b Kc Gc Ks Gs e : ℝ)
    (ha : 0 < a) (hab : a < b) (hKc : 0 < Kc) (hGc : 0 < Gc) (hKs : 0 < Ks) (hGs : 0 < Gs)
    (uc us : ℝ → ℝ) (hSolution : IsCoatedSphereRadialSolution a b Kc Gc Ks Gs e uc us) :
    EqOn uc (coatedSphereCore a b Kc Ks Gs e) (Icc 0 a) ∧
      EqOn us (coatedSphereCoat a b Kc Ks Gs e) (Icc a b) := by
  obtain ⟨hu0, hu, hs, hCoreEq, hShellEq, hJump, hTraction, hOuter⟩ := hSolution
  obtain ⟨C, hCore, hCore'⟩ := coated_regular_core a ha uc hu0 hu
    (fun r hr => coated_euler_from_native Kc Gc hKc hGc uc hu r hr.1 (hCoreEq r hr))
  obtain ⟨A, B, hShellI⟩ := coated_euler_representation a b ha.le us hs
    (fun r hr => coated_euler_from_native Ks Gs hKs hGs us hs r (ha.trans hr.1) (hShellEq r hr))
  obtain ⟨hShell, hShell'⟩ := coated_extend_eq a b hab us (fun r => A * r + B / r ^ 2) hs
    (coated_basis_smooth A B) (fun _ hr => ha.trans hr.1) hShellI
  let f := coatedSphereCoreFraction a b
  let D := coatedSphereDenominator a b Kc Ks Gs
  let L := 3 * Kc + 4 * Gs
  let q := B / a ^ 3
  have hb : 0 < b := ha.trans hab
  have hD : 0 < D := coated_denominator_pos a b Kc Ks Gs ha hab hKc hKs hGs
  have hL : 0 < L := by dsimp only [L]; positivity
  have hID : D = L - 3 * f * (Kc - Ks) := rfl
  have hACore : a ∈ Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
  have hACore' : a ∈ Ioc (0 : ℝ) a := ⟨ha, le_rfl⟩
  have hAShell : a ∈ Icc a b ∩ Ioi (0 : ℝ) := ⟨⟨le_rfl, hab.le⟩, ha⟩
  have hBShell : b ∈ Icc a b ∩ Ioi (0 : ℝ) := ⟨⟨hab.le, le_rfl⟩, hb⟩
  have hDisp : C = A + q := by
    apply mul_right_cancel₀ ha.ne'
    calc
      C * a = A * a + B / a ^ 2 := (hCore hACore).symm.trans (hJump.trans (hShell hAShell))
      _ = (A + q) * a := by dsimp only [q]; field_simp [ha.ne']
  have hCoreTraction : eshelbyRadialStress Kc Gc 0 uc a = 3 * Kc * C := by
    calc
      _ = eshelbyRadialStress Kc Gc 0 (fun r => C * r) a := by
        simp only [eshelbyRadialStress, hCore hACore, hCore' hACore']
      _ = _ := coated_linear_stress Kc Gc C a ha.ne'
  have hShellTraction : eshelbyRadialStress Ks Gs 0 us a = 3 * Ks * A - 4 * Gs * q := by
    calc
      _ = eshelbyRadialStress Ks Gs 0 (fun r => A * r + B / r ^ 2) a := by
        simp only [eshelbyRadialStress, hShell hAShell, hShell' hAShell]
      _ = _ := by rw [(coated_basis_stress Ks Gs A B a ha.ne').1]; dsimp only [q]; ring
  have hTr : 3 * Kc * C = 3 * Ks * A - 4 * Gs * q :=
    hCoreTraction.symm.trans (hTraction.trans hShellTraction)
  have hB : A + f * q = e := by
    apply mul_right_cancel₀ hb.ne'
    calc
      _ = A * b + B / b ^ 2 := by
        dsimp only [q, f, coatedSphereCoreFraction]
        field_simp [ha.ne', hb.ne']
      _ = e * b := (hShell hBShell).symm.trans hOuter
  have hQ : L * q = -3 * (Kc - Ks) * A := by
    dsimp only [L]
    linear_combination hTr - 3 * Kc * hDisp
  have hAs : A = e * L / D := by
    apply (eq_div_iff hD.ne').mpr
    rw [hID]
    linear_combination L * hB - f * hQ
  have hQs : q = -3 * e * (Kc - Ks) / D := by
    calc
      _ = (-3 * (Kc - Ks) * A) / L :=
        (eq_div_iff hL.ne').mpr (by simpa only [mul_comm q L] using hQ)
      _ = _ := by
        rw [hAs]
        field_simp [hL.ne', hD.ne']
  have hBs : B = -3 * e * (Kc - Ks) * a ^ 3 / D := by
    calc
      B = q * a ^ 3 := by dsimp only [q]; field_simp [ha.ne']
      _ = _ := by rw [hQs]; ring
  have hCs : C = e * (3 * Ks + 4 * Gs) / D := by
    rw [hDisp, hAs, hQs]
    dsimp only [L]
    ring
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have heq := hCore hr
    rw [hCs] at heq
    exact heq
  · have heq := hShell ⟨hr, ha.trans_le hr.1⟩
    rw [hAs, hBs] at heq
    exact heq

/-- For well-ordered isotropic phases, putting phase 1 in the coat realizes
the lower bulk formula; putting phase 2 in the coat realizes the upper one. -/
theorem coated_sphere_hashin_shtrikman_branches (a b K₁ G₁ K₂ G₂ e : ℝ)
    (ha : 0 < a) (hab : a < b) (hK₁ : 0 < K₁) (hG₁ : 0 < G₁)
    (hK₂ : 0 < K₂) (hG₂ : 0 < G₂) (hK : K₁ ≤ K₂) (hG : G₁ ≤ G₂) :
    let f := coatedSphereCoreFraction a b
    eshelbyRadialStress K₁ G₁ 0 (coatedSphereCoat a b K₂ K₁ G₁ e) b =
      3 * e * hsBulkLower (1 - f) f K₁ K₂ G₁ ∧
    eshelbyRadialStress K₂ G₂ 0 (coatedSphereCoat a b K₁ K₂ G₂ e) b =
      3 * e * hsBulkUpper f (1 - f) K₁ K₂ G₂ := by
  exact ⟨(coated_sphere_hydrostatic_response a b K₂ G₂ K₁ G₁ e ha hab hK₂ hG₂ hK₁ hG₁).2,
    (coated_sphere_hydrostatic_response a b K₁ G₁ K₂ G₂ e ha hab hK₁ hG₁ hK₂ hG₂).2⟩

end Coelestis.Elasticity
