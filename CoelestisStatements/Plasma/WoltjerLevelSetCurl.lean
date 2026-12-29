import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import CoelestisStatements.Plasma.WoltjerBoundedDomainInductionAssembly

/-!
# PL-12 · The zero-extension curl law on a defining-function domain

The open domain is the positive set of a smooth defining function and has
compact closure. The boundary has a quantitative collar: near the zero
level, an interior point is at distance at most a constant times the
defining function from a zero in the closure. Zero tangential potential
on the zero level then makes the differentiated cutoff uniformly bounded.
Interior approximation proves both admissibility and the zero-extension
curl law. A nonvanishing gradient on the zero level supplies the metric
collar by a uniform downhill-segment estimate. A boundary-normal
potential gives the usual potential-curl formula for helicity, and an
explicit family realizes every signed helicity on a nonempty domain.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Metric Set Space
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

/-- Translating a smooth scalar kernel into the domain interior gives a
valid weak-curl test in each coordinate. The integral of the kernel gradient
cross the field therefore vanishes. -/
theorem woltjer_weak_curl_free_kernel_pairing (Ω : Set Point) (F : WoltjerDomainL2 Ω)
    (hF : WoltjerWeakCurlFree Ω F)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (x : Point)
    (hInside : tsupport (fun y => η (x - y)) ⊆ Ω) (i : Fin 3) :
    (∫ y in Ω, (Space.grad η (x - y) ⨯ₑ₃ F y) i) = 0 := by
  sorry

/-- Convolution of the zero extension of an interior weakly curl-free field
with a smooth compactly supported kernel is smooth. Its classical curl is
zero wherever the translated kernel is supported inside the domain. -/
theorem woltjer_weak_curl_free_mollification (Ω : Set Point)
    (hΩ : MeasurableSet Ω) (hK : IsCompact (closure Ω))
    (F : WoltjerDomainL2 Ω) (hF : WoltjerWeakCurlFree Ω F)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hηS : HasCompactSupport η) :
    let Q : Field := fun x => ∫ y in Ω, η (x - y) • F y
    ContDiff ℝ ∞ Q ∧ ∀ x, tsupport (fun y => η (x - y)) ⊆ Ω → Space.curl Q x = 0 := by
  sorry

/-- The Cartesian derivative of a curl-free field is symmetric at a
point, viewed through the Euclidean inner product. -/
theorem woltjer_curl_free_fderiv_symmetric_at_local {F : Field}
    {a : Point} (hF : DifferentiableAt ℝ F a) (hCurl : Space.curl F a = 0) (x y : Point) :
    ⟪Space.basis.repr.symm (fderiv ℝ F a x), y⟫ =
      ⟪Space.basis.repr.symm (fderiv ℝ F a y), x⟫ := by
  sorry


/-- The Cartesian derivative of a curl-free field is symmetric at a
point, viewed through the Euclidean inner product. -/
theorem woltjer_curl_free_fderiv_symmetric_at {F : Field} (hF : Differentiable ℝ F)
    {a : Point} (hCurl : Space.curl F a = 0) (x y : Point) :
    ⟪Space.basis.repr.symm (fderiv ℝ F a x), y⟫ =
      ⟪Space.basis.repr.symm (fderiv ℝ F a y), x⟫ := by
  sorry


/-- The smooth Poincaré lemma on an open convex subset of three-space.
The potential is continuously differentiable throughout that subset. -/
theorem woltjer_convex_curl_free_gradient_on (U : Set Point) (hU : IsOpen U)
    (hConvex : Convex ℝ U) (F : Field) (hF : ContDiffOn ℝ 1 F U)
    (hCurl : ∀ x ∈ U, Space.curl F x = 0) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 1 u U ∧ ∀ x ∈ U, Space.grad u x = F x := by
  sorry


/-- The smooth Poincaré lemma on an open convex subset of three-space.
The potential is continuously differentiable throughout that subset. -/
theorem woltjer_convex_curl_free_gradient (U : Set Point) (hU : IsOpen U)
    (hConvex : Convex ℝ U) (F : Field) (hF : ContDiff ℝ 1 F)
    (hCurl : ∀ x ∈ U, Space.curl F x = 0) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 1 u U ∧ ∀ x ∈ U, Space.grad u x = F x := by
  sorry

/-- Smooth mollification gives a scalar potential on every convex interior
region whose translated kernel supports remain in the original domain. -/
theorem woltjer_weak_curl_free_mollification_gradient (Ω U : Set Point)
    (hΩ : MeasurableSet Ω) (hK : IsCompact (closure Ω))
    (hU : IsOpen U) (hConvex : Convex ℝ U)
    (F : WoltjerDomainL2 Ω) (hF : WoltjerWeakCurlFree Ω F)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hηS : HasCompactSupport η)
    (hInside : ∀ x ∈ U, tsupport (fun y => η (x - y)) ⊆ Ω) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 1 u U ∧
      ∀ x ∈ U, Space.grad u x = ∫ y in Ω, η (x - y) • F y := by
  sorry

/-- A scalar potential defined and continuously differentiable on a larger
ball has a globally continuously differentiable representative with the
same gradient on the smaller ball. -/
theorem woltjer_gradient_extend_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (u : Point → ℝ) (hu : ContDiffOn ℝ 1 u (ball (0 : Point) R)) :
    ∃ v : Point → ℝ, ContDiff ℝ 1 v ∧
      ∀ x ∈ ball (0 : Point) r, Space.grad v x = Space.grad u x := by
  sorry

/-- Normalized bump mollification converges in pairing against an integrable
bounded field. An eventual bound on the ratio of the outer and inner
radii gives almost-everywhere convergence on the bounded factor. -/
theorem woltjer_tendsto_mollified_pairing (F G : Field)
    (hF : Integrable F volume) (hG : Integrable G volume)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, ‖G x‖ ≤ M)
    (bump : ℕ → ContDiffBump (0 : Point)) (ratio : ℝ)
    (hBump : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0))
    (hRatio : ∀ᶠ n in atTop, (bump n).rOut ≤ ratio * (bump n).rIn) :
    Tendsto (fun n => ∫ x, ⟪G x, ∫ y, (bump n).normed volume (x - y) • F y⟫)
      atTop (𝓝 (∫ x, ⟪G x, F x⟫)) := by
  sorry

/-- Radial integration gives a globally smooth potential whose gradient
recovers the field on any star-shaped region where its curl vanishes. -/
theorem woltjer_star_shaped_curl_free_gradient (U : Set Point) (p : Point)
    (hStar : StarConvex ℝ p U) (F : Field) (hF : ContDiff ℝ 1 F)
    (hCurl : ∀ x ∈ U, Space.curl F x = 0) :
    ∃ u : Point → ℝ, ContDiff ℝ 1 u ∧ ∀ x ∈ U, Space.grad u x = F x := by
  sorry

/-- A regular zero level on the compact closure of the positive set supplies
a metric collar. Move in the normalized downhill direction and use uniform
continuity of the gradient to reach the zero level within linear distance. -/
theorem woltjer_regular_level_metric_collar {d : ℕ} (ρ : Space d → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x, 0 < ρ x → ρ x < δ →
      ∃ y ∈ closure {x | 0 < ρ x}, ρ y = 0 ∧ dist x y ≤ C * ρ x := by
  sorry

/-- Interior cutoffs approximate a classical tangent field and its
divergence. The approximate divergences have a uniform bound and their
supports stay in the open domain. The field convergence and bound hold
up to and across the zero level using zero extension. -/
theorem woltjer_regular_level_tangent_cutoff {d : ℕ} (ρ : Space d → ℝ) (F : Space d → EuclideanSpace ℝ (Fin d))
    (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, F x⟫ = 0) :
    ∃ (Q : ℕ → Space d → EuclideanSpace ℝ (Fin d)) (A : ℝ),
      (∀ n, ContDiff ℝ 1 (Q n)) ∧
      (∀ n, tsupport (Q n) ⊆ {x | 0 < ρ x}) ∧
      (∀ n x, ‖Q n x‖ ≤ ‖F x‖) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop
        (𝓝 ({x | 0 < ρ x}.indicator F x))) ∧
      (∀ n x, x ∈ {x | 0 < ρ x} → ‖Space.div (Q n) x‖ ≤ A) ∧
      ∀ x, x ∈ {x | 0 < ρ x} →
        Tendsto (fun n => Space.div (Q n) x) atTop (𝓝 (Space.div F x)) := by
  sorry

/-- A tangent field on a bounded regular level domain has zero integrated
divergence. The dimension is arbitrary and the proof uses interior cutoffs. -/
theorem woltjer_regular_level_tangent_divergence_integral_zero {d : ℕ} (ρ : Space d → ℝ) (F : Space d → EuclideanSpace ℝ (Fin d))
    (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, F x⟫ = 0) :
    (∫ x in {x | 0 < ρ x}, Space.div F x) = 0 := by
  sorry

/-- Classical solenoidality and boundary tangency on a regular level domain
give weak divergence zero after extension by zero. -/
theorem woltjer_regular_level_solenoidal_gradient_pairing (ρ : Point → ℝ) (B : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ 1 B)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (φ : Point → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x in {x | 0 < ρ x}, ⟪Space.grad φ x, B x⟫) = 0 := by
  sorry

/-- The gradient pairing also vanishes for a bounded scalar potential
smooth only inside the domain, whenever that pairing is integrable. -/
theorem woltjer_regular_level_bounded_potential_pairing (ρ : Point → ℝ) (B : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ 1 B)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (φ : Point → ℝ) (hφ : ContDiffOn ℝ 1 φ {x | 0 < ρ x})
    (P : ℝ) (hP : 0 ≤ P) (hφb : ∀ x, 0 < ρ x → ‖φ x‖ ≤ P)
    (hInt : IntegrableOn (fun x => ⟪Space.grad φ x, B x⟫) {x | 0 < ρ x}) :
    (∫ x in {x | 0 < ρ x}, ⟪Space.grad φ x, B x⟫) = 0 := by
  sorry

/-- A smooth potential normal to the boundary of a positive level set with
a metric collar has admissible curl and satisfies the zero-extension curl law. -/
theorem woltjer_level_set_boundary_curl (ρ : Point → ℝ) (G : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hG : ContDiff ℝ ∞ G)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ⨯ₑ₃ G x = 0)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCollar : ∀ x, 0 < ρ x → ρ x < δ →
      ∃ y ∈ closure {x | 0 < ρ x}, ρ y = 0 ∧ dist x y ≤ C * ρ x)
    (V D : WoltjerDomainL2 {x | 0 < ρ x})
    (hV : (V : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] G)
    (hD : (D : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] Space.curl G) :
    D ∈ woltjerDomainCurlSpace {x | 0 < ρ x} ∧ WoltjerZeroExtensionCurl {x | 0 < ρ x} V D := by
  sorry

/-- A smooth boundary-normal potential gives a square-integrable initial
field in the admissible curl space. The Biot–Savart helicity of that field
is the ordinary potential-curl pairing. -/
theorem woltjer_regular_level_helicity_of_potential (ρ : Point → ℝ) (A : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hA : ContDiff ℝ ∞ A)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ⨯ₑ₃ A x = 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    ∃ B : woltjerDomainCurlSpace Ω,
      ((B : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] Space.curl A ∧
        woltjerBoundedHelicity Ω B = ∫ x in Ω, ⟪A x, Space.curl A x⟫ := by
  sorry

/-- A smooth potential with an exact tangential trace can be gauge corrected
by subtracting a gradient. The initial field and its Biot–Savart helicity
can then be computed using the corrected potential. -/
theorem woltjer_regular_level_helicity_of_exact_trace (ρ : Point → ℝ)
    (A : Field) (χ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hA : ContDiff ℝ ∞ A) (hχ : ContDiff ℝ ∞ χ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTrace : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      Space.grad ρ x ⨯ₑ₃ A x = Space.grad ρ x ⨯ₑ₃ Space.grad χ x) :
    let Ω : Set Point := {x | 0 < ρ x}
    ∃ B : woltjerDomainCurlSpace Ω,
      ((B : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] Space.curl A ∧
        woltjerBoundedHelicity Ω B = ∫ x in Ω, ⟪A x - Space.grad χ x, Space.curl A x⟫ := by
  sorry

/-- Every nonempty regular positive level set with compact closure has
admissible magnetic fields at every signed Biot–Savart helicity. -/
theorem woltjer_regular_level_signed_helicity (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hNonempty : {x | 0 < ρ x}.Nonempty) (h : ℝ) :
    ∃ B : woltjerDomainCurlSpace {x | 0 < ρ x},
      woltjerBoundedHelicity {x | 0 < ρ x} B = h := by
  sorry

end Coelestis.Plasma
