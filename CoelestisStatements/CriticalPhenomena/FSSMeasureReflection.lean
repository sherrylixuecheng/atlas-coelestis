import Mathlib

/-!
# CP-18 · Reflection positivity of the O(N) Gibbs integral on a periodic box

**Theory.** This file covers the reflection-positivity step of the Fröhlich–Simon–Spencer
infrared bound. The Gibbs weight of a nearest-neighbour N-vector model on a periodic box
with an inhomogeneous field splits across a reflection plane. The split form is a positive
semidefinite pairing between the two half-boxes, so it obeys the Cauchy–Schwarz inequality.

**Abstract reflection positivity.** Let `ρ` be a finite measure on `X`, let `κ` be a finite
index type, and let `A`, `B k` be bounded measurable real functions. Then
`⟨F, G⟩ = ∫∫ F x G y exp(A x + A y + Σ_k B k x B k y) dρ(x) dρ(y)`
is positive semidefinite and satisfies `⟨F,G⟩² ≤ ⟨F,F⟩⟨G,G⟩` for integrable `F`, `G`.
The theorems are `fssRPForm_self_nonneg`, `fssRPForm_sq_le` and `fssRPForm_comm`.
`fssRPForm_eq_iterated` identifies the product-measure integral with the iterated one.
The mixed version `fssRPPairing_sq_le` allows different kernels `B` and `C` on the two
sides. It bounds `⟨F,G⟩_{B,C}²` by `⟨F,F⟩_{B,B} ⟨G,G⟩_{C,C}`.

**Gibbs integral.** The single-spin space `S` carries a finite a priori measure `μ₀` and a
bounded measurable spin map `σ : S → ℝ^N`. Spheres `S^{N-1}` are one example. The vertex
set `V` is finite and the coupling `J` is nonnegative. The integral is
`Z(h) = ∫ exp(-(1/4) Σ_{x,y} J x y |(σ(ω x) - h x) - (σ(ω y) - h y)|²) Π_x dμ₀(ω x)`.
For a symmetric `J` each unordered bond contributes `(J/2)|…|²`. With `J = β` on
nearest-neighbour pairs this is `exp(-(β/2) Σ_⟨xy⟩ |s_x - s_y - (h_x - h_y)|²)`.

**Reflection.** Let `θ` be an involution of `V` that exchanges a half `P` with its
complement. Assume `J` is `θ`-invariant and a bond between the halves joins only some
`x ∈ P` with its mirror `θ x`. Then `Z(h)² ≤ Z(h_left) Z(h_right)`. Here `h_left`
copies `h` on `P` to the other half through `θ`, and `h_right` copies the other half
onto `P`. The theorem is `fssGibbsIntegral_reflection_sq_le_of_involution`. The
torus case is `fssTorusGibbs_reflection_sq_le`. It covers the box `(ZMod L)^d` with
`L` even and the reflection `x_j ↦ -1 - x_j`. That map reflects through the two planes
between the coordinate values `-1, 0` and `L/2 - 1, L/2`. The half is `2 x_j < L`.

**Proof sketch.** Absorb `A` into `F` and `G`. Expand `exp(Σ_k B_k(x) C_k(y))` as a power
series. The `n`-th term is a sum over words `w : Fin n → κ` of
`(Π_i B_{w i}(x)) (Π_i C_{w i}(y)) / n!`. Every partial sum of the pairing is therefore a
finite sum `Σ α_w β_w / n!`, and finite Cauchy–Schwarz bounds it. Dominated convergence
passes to the limit, using boundedness of `B` and `C`. For the Gibbs integral, expand the
squares on the crossing bonds. The cross term is `Σ_{a,k} J(a, θ a) u_{a,k} u'_{a,k}`.
It is the mixed kernel with `B = √J u` and `C = √J u'`. The remaining terms factor into
one half-box weight per side. `Measure.pi` over `H ⊕ H` splits as a product, and the
general vertex set is reindexed along `V ≃ P ⊕ P`.

**Not covered.** Gaussian domination `Z(h) ≤ Z(0)` is not proved here. Neither are the
iteration of reflections over all planes, translations of the plane, the passage to the
sub-Gaussian MGF hypothesis of CP-39, and the infrared bound and long-range order.
Unbounded spins, e.g. ℝ^N with a Gaussian a priori measure, are excluded by the
boundedness of `σ`. The coupling must be nonnegative (ferromagnetic).

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped BigOperators Nat Topology

namespace Coelestis.CriticalPhenomena

/-- Mixed reflection pairing `∫∫ F(x) G(y) exp(Σ_k B_k(x) C_k(y)) dρ dρ`, written as an
integral against the product measure `ρ.prod ρ`. -/
noncomputable def fssRPPairing {X : Type*} [MeasurableSpace X] (ρ : Measure X) {κ : Type*} [Fintype κ]
    (B C : κ → X → ℝ) (F G : X → ℝ) : ℝ :=
  ∫ p : X × X, F p.1 * G p.2 * Real.exp (∑ k, B k p.1 * C k p.2) ∂(ρ.prod ρ)

/-- Reflection form `∫∫ F(x) G(y) exp(A x + A y + Σ_k B_k(x) B_k(y)) dρ dρ`, written as an
integral against `ρ.prod ρ`. -/
noncomputable def fssRPForm {X : Type*} [MeasurableSpace X] (ρ : Measure X) {κ : Type*} [Fintype κ]
    (A : X → ℝ) (B : κ → X → ℝ) (F G : X → ℝ) : ℝ :=
  ∫ p : X × X, F p.1 * G p.2 *
    Real.exp (A p.1 + A p.2 + ∑ k, B k p.1 * B k p.2) ∂(ρ.prod ρ)

/-- Inhomogeneous Gibbs integral
`Z(h) = ∫ exp(-(1/4) Σ_{x,y} J x y |(σ(ω x) - h x) - (σ(ω y) - h y)|²) Π_x dμ₀(ω x)`. -/
noncomputable def fssGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

/-- On `H ⊕ H`, with `inl a` and `inr a` mirror images, copy the left half of `h` to
both halves. -/
def fssReflectLeft {H : Type*} {N : ℕ} (h : H ⊕ H → Fin N → ℝ) : H ⊕ H → Fin N → ℝ :=
  Sum.elim (fun a => h (.inl a)) (fun a => h (.inl a))

/-- On `H ⊕ H`, copy the right half of `h` to both halves. -/
def fssReflectRight {H : Type*} {N : ℕ} (h : H ⊕ H → Fin N → ℝ) : H ⊕ H → Fin N → ℝ :=
  Sum.elim (fun a => h (.inr a)) (fun a => h (.inr a))

/-- Copy `h` on the half `P` to its mirror image under `θ`. -/
def fssReflectFieldLeft {V : Type*} {N : ℕ} (θ : V → V) (P : V → Prop) [DecidablePred P]
    (h : V → Fin N → ℝ) : V → Fin N → ℝ :=
  fun x => if P x then h x else h (θ x)

/-- Copy `h` on the complement of `P` to its mirror image in `P` under `θ`. -/
def fssReflectFieldRight {V : Type*} {N : ℕ} (θ : V → V) (P : V → Prop) [DecidablePred P]
    (h : V → Fin N → ℝ) : V → Fin N → ℝ :=
  fun x => if P x then h (θ x) else h x

/-- Reflection `x_j ↦ -1 - x_j` of the periodic box `(ZMod L)^d` in coordinate `j`. -/
def fssTorusReflect {d L : ℕ} (j : Fin d) (x : Fin d → ZMod L) : Fin d → ZMod L :=
  Function.update x j (-1 - x j)

open Classical in
/-- Nearest-neighbour coupling on the periodic box: `β` if `y - x = ±e_i` for some `i`,
and `0` otherwise. -/
noncomputable def fssTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

section ReflectionForm

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

/-- Mixed reflection Cauchy–Schwarz: `⟨F,G⟩_{B,C}² ≤ ⟨F,F⟩_{B,B} ⟨G,G⟩_{C,C}` for bounded
measurable `B`, `C` and integrable `F`, `G` under a finite measure. -/
theorem fssRPPairing_sq_le [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {B C : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hCm : ∀ k, Measurable (C k))
    (hBBounded : ∃ c, ∀ k x, |B k x| ≤ c) (hCBounded : ∃ c, ∀ k x, |C k x| ≤ c)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    fssRPPairing ρ B C F G ^ 2 ≤ fssRPPairing ρ B B F F * fssRPPairing ρ C C G G := by
  sorry

/-- The symmetric pairing `⟨F,F⟩_{B,B}` is nonnegative. -/
theorem fssRPPairing_self_nonneg [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {B : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hBBounded : ∃ c, ∀ k x, |B k x| ≤ c)
    {F : X → ℝ} (hF : Integrable F ρ) :
    0 ≤ fssRPPairing ρ B B F F := by
  sorry

/-- Reflection positivity: `⟨F,F⟩ ≥ 0` for bounded measurable `A`, `B` and integrable `F`. -/
theorem fssRPForm_self_nonneg [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {A : X → ℝ}
    {B : κ → X → ℝ} (hAm : Measurable A) (hAb : ∃ c, ∀ x, |A x| ≤ c)
    (hBm : ∀ k, Measurable (B k)) (hBb : ∃ c, ∀ k x, |B k x| ≤ c)
    {F : X → ℝ} (hF : Integrable F ρ) :
    0 ≤ fssRPForm ρ A B F F := by
  sorry

/-- The reflection form is symmetric. -/
theorem fssRPForm_comm [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] (A : X → ℝ)
    (B : κ → X → ℝ) (F G : X → ℝ) :
    fssRPForm ρ A B F G = fssRPForm ρ A B G F := by
  sorry

/-- Cauchy–Schwarz for the reflection form: `⟨F,G⟩² ≤ ⟨F,F⟩⟨G,G⟩`. -/
theorem fssRPForm_sq_le [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {A : X → ℝ}
    {B : κ → X → ℝ} (hAm : Measurable A) (hAb : ∃ c, ∀ x, |A x| ≤ c)
    (hBm : ∀ k, Measurable (B k)) (hBb : ∃ c, ∀ k x, |B k x| ≤ c)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    fssRPForm ρ A B F G ^ 2 ≤ fssRPForm ρ A B F F * fssRPForm ρ A B G G := by
  sorry

/-- The product-measure integral is the iterated double integral. -/
theorem fssRPForm_eq_iterated [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {A : X → ℝ}
    {B : κ → X → ℝ} (hAm : Measurable A) (hAb : ∃ c, ∀ x, |A x| ≤ c)
    (hBm : ∀ k, Measurable (B k)) (hBb : ∃ c, ∀ k x, |B k x| ≤ c)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    fssRPForm ρ A B F G = ∫ x, ∫ y, F x * G y *
      Real.exp (A x + A y + ∑ k, B k x * B k y) ∂ρ ∂ρ := by
  sorry

end ReflectionForm

section Gibbs

variable {H S : Type*} [Fintype H] [MeasurableSpace S] {N : ℕ}

/-- Reflection Cauchy–Schwarz for the Gibbs integral on `H ⊕ H`, where `Sum.swap` is the
reflection and only mirror pairs `inl a`, `inr a` are coupled across the halves. -/
theorem fssGibbsIntegral_reflection_sq_le (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    (J : H ⊕ H → H ⊕ H → ℝ) (hJnonneg : ∀ x y, 0 ≤ J x y)
    (hJreflect : ∀ x y, J x.swap y.swap = J x y)
    (hJcross : ∀ a b, a ≠ b → J (.inl a) (.inr b) = 0) (h : H ⊕ H → Fin N → ℝ) :
    fssGibbsIntegral μ₀ σ J h ^ 2 ≤
      fssGibbsIntegral μ₀ σ J (fssReflectLeft h) *
        fssGibbsIntegral μ₀ σ J (fssReflectRight h) := by
  sorry

/-- Reflection Cauchy–Schwarz on a finite vertex set. `θ` is an involution exchanging the
half `P` with its complement. The coupling is `θ`-invariant and joins the halves only
through mirror pairs `x`, `θ x`. -/
theorem fssGibbsIntegral_reflection_sq_le_of_involution {V : Type*} [Fintype V]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    (θ : V → V) (hθ : ∀ x, θ (θ x) = x) (P : V → Prop) [DecidablePred P]
    (hP : ∀ x, P (θ x) ↔ ¬ P x)
    (J : V → V → ℝ) (hJnonneg : ∀ x y, 0 ≤ J x y)
    (hJreflect : ∀ x y, J (θ x) (θ y) = J x y)
    (hJcross : ∀ x y, P x → P y → x ≠ y → J x (θ y) = 0) (h : V → Fin N → ℝ) :
    fssGibbsIntegral μ₀ σ J h ^ 2 ≤
      fssGibbsIntegral μ₀ σ J (fssReflectFieldLeft θ P h) *
        fssGibbsIntegral μ₀ σ J (fssReflectFieldRight θ P h) := by
  sorry

end Gibbs

section Torus

variable {d L : ℕ}

/-- Reflection Cauchy–Schwarz for the nearest-neighbour O(N) Gibbs integral on the
periodic box `(ZMod L)^d`, `L` even, reflected in coordinate `j`. -/
theorem fssTorusGibbs_reflection_sq_le [NeZero L] (hEven : Even L) (j : Fin d)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] {N : ℕ}
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 ≤ β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGibbsIntegral μ₀ σ (fssTorusCoupling β) h ^ 2 ≤
      fssGibbsIntegral μ₀ σ (fssTorusCoupling β)
          (fssReflectFieldLeft (fssTorusReflect j) (fun x => 2 * (x j).val < L) h) *
        fssGibbsIntegral μ₀ σ (fssTorusCoupling β)
          (fssReflectFieldRight (fssTorusReflect j) (fun x => 2 * (x j).val < L) h) := by
  sorry

end Torus

end Coelestis.CriticalPhenomena
