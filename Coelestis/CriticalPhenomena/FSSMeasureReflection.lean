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

private noncomputable def wordProd {κ : Type*} {n : ℕ} (B : κ → X → ℝ) (w : Fin n → κ)
    (x : X) : ℝ :=
  ∏ i, B (w i) x

private theorem wordProd_measurable {κ : Type*} {n : ℕ} {B : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (w : Fin n → κ) : Measurable (wordProd B w) := by
  unfold wordProd
  exact Finset.measurable_prod _ fun i _ => hBm (w i)

omit [MeasurableSpace X] in
private theorem wordProd_abs_le {κ : Type*} {n : ℕ} {B : κ → X → ℝ} {c : ℝ}
    (hBb : ∀ k x, |B k x| ≤ c) (w : Fin n → κ) (x : X) :
    |wordProd B w x| ≤ c ^ n := by
  unfold wordProd
  rw [Finset.abs_prod]
  calc ∏ i, |B (w i) x| ≤ ∏ _i : Fin n, c := by
        gcongr with i _
        exact hBb _ _
    _ = c ^ n := by simp

private theorem integrable_mul_wordProd {κ : Type*} {n : ℕ} {B : κ → X → ℝ} {c : ℝ}
    (hBm : ∀ k, Measurable (B k)) (hBb : ∀ k x, |B k x| ≤ c) {F : X → ℝ}
    (hF : Integrable F ρ) (w : Fin n → κ) :
    Integrable (fun x => F x * wordProd B w x) ρ :=
  hF.mul_bdd (wordProd_measurable hBm w).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact wordProd_abs_le hBb w x)

private theorem partial_integral_eq [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {B C : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hCm : ∀ k, Measurable (C k)) {cB cC : ℝ}
    (hBb : ∀ k x, |B k x| ≤ cB) (hCb : ∀ k x, |C k x| ≤ cC)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) (N : ℕ) :
    ∫ p : X × X, F p.1 * G p.2 *
        ∑ n ∈ Finset.range N, (∑ k, B k p.1 * C k p.2) ^ n / (n ! : ℝ) ∂(ρ.prod ρ) =
      ∑ n ∈ Finset.range N, ∑ w : Fin n → κ,
        (∫ x, F x * wordProd B w x ∂ρ) * (∫ y, G y * wordProd C w y ∂ρ) / (n ! : ℝ) := by
  have hpt : ∀ p : X × X, F p.1 * G p.2 *
      ∑ n ∈ Finset.range N, (∑ k, B k p.1 * C k p.2) ^ n / (n ! : ℝ) =
      ∑ n ∈ Finset.range N, ∑ w : Fin n → κ,
        (F p.1 * wordProd B w p.1) * (G p.2 * wordProd C w p.2) / (n ! : ℝ) := by
    intro p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_pow', Fintype.piFinset_univ, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [wordProd, Finset.prod_mul_distrib]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_div]
      congr 1
      exact integral_prod_mul (fun x => F x * wordProd B w x) (fun y => G y * wordProd C w y)
    · intro w _
      exact ((integrable_mul_wordProd hBm hBb hF w).mul_prod
        (integrable_mul_wordProd hCm hCb hG w)).div_const _
  · intro n _
    exact integrable_finsetSum _ fun w _ =>
      ((integrable_mul_wordProd hBm hBb hF w).mul_prod
        (integrable_mul_wordProd hCm hCb hG w)).div_const _

private theorem abs_partial_exp_le (c : ℝ) (N : ℕ) :
    |∑ n ∈ Finset.range N, c ^ n / (n ! : ℝ)| ≤ Real.exp |c| := by
  calc |∑ n ∈ Finset.range N, c ^ n / (n ! : ℝ)|
      ≤ ∑ n ∈ Finset.range N, |c ^ n / (n ! : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.range N, |c| ^ n / (n ! : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [abs_div, abs_pow, Nat.abs_cast]
    _ ≤ Real.exp |c| := Real.sum_le_exp_of_nonneg (abs_nonneg c) N

private theorem tendsto_partial_integral [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {B C : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hCm : ∀ k, Measurable (C k)) {cB cC : ℝ}
    (hBb : ∀ k x, |B k x| ≤ cB) (hCb : ∀ k x, |C k x| ≤ cC)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    Tendsto (fun N : ℕ => ∫ p : X × X, F p.1 * G p.2 *
        ∑ n ∈ Finset.range N, (∑ k, B k p.1 * C k p.2) ^ n / (n ! : ℝ) ∂(ρ.prod ρ))
      atTop (𝓝 (fssRPPairing ρ B C F G)) := by
  have hFG : Integrable (fun p : X × X => F p.1 * G p.2) (ρ.prod ρ) := hF.mul_prod hG
  have hcm : Measurable (fun p : X × X => ∑ k, B k p.1 * C k p.2) :=
    Finset.measurable_sum _ fun k _ =>
      ((hBm k).comp measurable_fst).mul ((hCm k).comp measurable_snd)
  have hcb : ∀ p : X × X, |∑ k, B k p.1 * C k p.2| ≤ (Fintype.card κ : ℝ) * (cB * cC) := by
    intro p
    calc |∑ k, B k p.1 * C k p.2| ≤ ∑ k, |B k p.1 * C k p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : κ, cB * cC := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hBb k p.1) (hCb k p.2) (abs_nonneg _)
            ((abs_nonneg _).trans (hBb k p.1))
      _ = (Fintype.card κ : ℝ) * (cB * cC) := by simp
  refine tendsto_integral_of_dominated_convergence
    (fun p => |F p.1| * |G p.2| * Real.exp ((Fintype.card κ : ℝ) * (cB * cC))) ?_ ?_ ?_ ?_
  · intro N
    exact hFG.aestronglyMeasurable.mul
      ((Finset.measurable_sum _ fun n _ =>
        (hcm.pow_const n).div_const _).aestronglyMeasurable)
  · exact (hF.abs.mul_prod hG.abs).mul_const _
  · intro N
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact (abs_partial_exp_le _ N).trans (Real.exp_le_exp.mpr (hcb p))
  · refine ae_of_all _ fun p => ?_
    have hs := (NormedSpace.expSeries_div_hasSum_exp (∑ k, B k p.1 * C k p.2)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at hs
    exact hs.const_mul (F p.1 * G p.2)

private theorem weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (c a b : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, a i * b i * c i) ^ 2 ≤
      (∑ i ∈ s, a i * a i * c i) * (∑ i ∈ s, b i * b i * c i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i) * a i)
    (fun i => Real.sqrt (c i) * b i)
  have hs : ∀ i ∈ s, Real.sqrt (c i) * Real.sqrt (c i) = c i :=
    fun i hi => Real.mul_self_sqrt (hc i hi)
  have e1 : ∑ i ∈ s, Real.sqrt (c i) * a i * (Real.sqrt (c i) * b i) =
      ∑ i ∈ s, a i * b i * c i :=
    Finset.sum_congr rfl fun i hi => by linear_combination (a i * b i) * hs i hi
  have e2 : ∑ i ∈ s, (Real.sqrt (c i) * a i) ^ 2 = ∑ i ∈ s, a i * a i * c i :=
    Finset.sum_congr rfl fun i hi => by linear_combination (a i * a i) * hs i hi
  have e3 : ∑ i ∈ s, (Real.sqrt (c i) * b i) ^ 2 = ∑ i ∈ s, b i * b i * c i :=
    Finset.sum_congr rfl fun i hi => by linear_combination (b i * b i) * hs i hi
  rw [e1, e2, e3] at h
  exact h

private theorem partial_cauchy_schwarz {κ : Type*} [Fintype κ] (α β : (n : ℕ) → (Fin n → κ) → ℝ)
    (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ w : Fin n → κ, α n w * β n w / (n ! : ℝ)) ^ 2 ≤
      (∑ n ∈ Finset.range N, ∑ w : Fin n → κ, α n w * α n w / (n ! : ℝ)) *
        (∑ n ∈ Finset.range N, ∑ w : Fin n → κ, β n w * β n w / (n ! : ℝ)) := by
  have h := weighted_cauchy_schwarz ((Finset.range N).sigma fun n => (Finset.univ : Finset (Fin n → κ)))
    (fun i => 1 / (i.1 ! : ℝ)) (fun i => α i.1 i.2) (fun i => β i.1 i.2)
    (fun i _ => by positivity)
  simp only [Finset.sum_sigma, mul_one_div] at h
  exact h

/-- Mixed reflection Cauchy–Schwarz: `⟨F,G⟩_{B,C}² ≤ ⟨F,F⟩_{B,B} ⟨G,G⟩_{C,C}` for bounded
measurable `B`, `C` and integrable `F`, `G` under a finite measure. -/
theorem fssRPPairing_sq_le [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {B C : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hCm : ∀ k, Measurable (C k))
    (hBBounded : ∃ c, ∀ k x, |B k x| ≤ c) (hCBounded : ∃ c, ∀ k x, |C k x| ≤ c)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    fssRPPairing ρ B C F G ^ 2 ≤ fssRPPairing ρ B B F F * fssRPPairing ρ C C G G := by
  obtain ⟨cB, hBb⟩ := hBBounded
  obtain ⟨cC, hCb⟩ := hCBounded
  have hFG := tendsto_partial_integral hBm hCm hBb hCb hF hG
  have hFF := tendsto_partial_integral hBm hBm hBb hBb hF hF
  have hGG := tendsto_partial_integral hCm hCm hCb hCb hG hG
  simp only [partial_integral_eq hBm hCm hBb hCb hF hG,
    partial_integral_eq hBm hBm hBb hBb hF hF,
    partial_integral_eq hCm hCm hCb hCb hG hG] at hFG hFF hGG
  exact le_of_tendsto_of_tendsto' (hFG.pow 2) (hFF.mul hGG)
    (partial_cauchy_schwarz _ _)

/-- The symmetric pairing `⟨F,F⟩_{B,B}` is nonnegative. -/
theorem fssRPPairing_self_nonneg [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {B : κ → X → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hBBounded : ∃ c, ∀ k x, |B k x| ≤ c)
    {F : X → ℝ} (hF : Integrable F ρ) :
    0 ≤ fssRPPairing ρ B B F F := by
  obtain ⟨cB, hBb⟩ := hBBounded
  have hFF := tendsto_partial_integral hBm hBm hBb hBb hF hF
  simp only [partial_integral_eq hBm hBm hBb hBb hF hF] at hFF
  exact ge_of_tendsto' hFF fun N => Finset.sum_nonneg fun n _ =>
    Finset.sum_nonneg fun w _ => div_nonneg (mul_self_nonneg _) (by positivity)

private theorem rpForm_eq_pairing {κ : Type*} [Fintype κ] (A : X → ℝ) (B : κ → X → ℝ)
    (F G : X → ℝ) :
    fssRPForm ρ A B F G = fssRPPairing ρ B B (fun x => F x * Real.exp (A x))
      (fun y => G y * Real.exp (A y)) := by
  unfold fssRPForm fssRPPairing
  congr 1
  ext p
  rw [Real.exp_add, Real.exp_add]
  ring

private theorem integrable_mul_exp [IsFiniteMeasure ρ] {A : X → ℝ} (hAm : Measurable A)
    (hAb : ∃ c, ∀ x, |A x| ≤ c) {F : X → ℝ} (hF : Integrable F ρ) :
    Integrable (fun x => F x * Real.exp (A x)) ρ := by
  obtain ⟨c, hc⟩ := hAb
  exact hF.mul_bdd (Real.measurable_exp.comp hAm).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hc x)))

/-- Reflection positivity: `⟨F,F⟩ ≥ 0` for bounded measurable `A`, `B` and integrable `F`. -/
theorem fssRPForm_self_nonneg [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {A : X → ℝ}
    {B : κ → X → ℝ} (hAm : Measurable A) (hAb : ∃ c, ∀ x, |A x| ≤ c)
    (hBm : ∀ k, Measurable (B k)) (hBb : ∃ c, ∀ k x, |B k x| ≤ c)
    {F : X → ℝ} (hF : Integrable F ρ) :
    0 ≤ fssRPForm ρ A B F F := by
  rw [rpForm_eq_pairing]
  exact fssRPPairing_self_nonneg hBm hBb (integrable_mul_exp hAm hAb hF)

/-- The reflection form is symmetric. -/
theorem fssRPForm_comm [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] (A : X → ℝ)
    (B : κ → X → ℝ) (F G : X → ℝ) :
    fssRPForm ρ A B F G = fssRPForm ρ A B G F := by
  unfold fssRPForm
  rw [← integral_prod_swap]
  congr 1
  ext p
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (A p.2)]
  simp_rw [mul_comm (B _ p.2) (B _ p.1)]
  ring

/-- Cauchy–Schwarz for the reflection form: `⟨F,G⟩² ≤ ⟨F,F⟩⟨G,G⟩`. -/
theorem fssRPForm_sq_le [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {A : X → ℝ}
    {B : κ → X → ℝ} (hAm : Measurable A) (hAb : ∃ c, ∀ x, |A x| ≤ c)
    (hBm : ∀ k, Measurable (B k)) (hBb : ∃ c, ∀ k x, |B k x| ≤ c)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    fssRPForm ρ A B F G ^ 2 ≤ fssRPForm ρ A B F F * fssRPForm ρ A B G G := by
  simp only [rpForm_eq_pairing]
  exact fssRPPairing_sq_le hBm hBm hBb hBb (integrable_mul_exp hAm hAb hF)
    (integrable_mul_exp hAm hAb hG)

/-- The product-measure integral is the iterated double integral. -/
theorem fssRPForm_eq_iterated [IsFiniteMeasure ρ] {κ : Type*} [Fintype κ] {A : X → ℝ}
    {B : κ → X → ℝ} (hAm : Measurable A) (hAb : ∃ c, ∀ x, |A x| ≤ c)
    (hBm : ∀ k, Measurable (B k)) (hBb : ∃ c, ∀ k x, |B k x| ≤ c)
    {F G : X → ℝ} (hF : Integrable F ρ) (hG : Integrable G ρ) :
    fssRPForm ρ A B F G = ∫ x, ∫ y, F x * G y *
      Real.exp (A x + A y + ∑ k, B k x * B k y) ∂ρ ∂ρ := by
  obtain ⟨c, hc⟩ := hBb
  unfold fssRPForm
  refine integral_prod _ ?_
  have hEq : (fun p : X × X => F p.1 * G p.2 *
      Real.exp (A p.1 + A p.2 + ∑ k, B k p.1 * B k p.2)) =
      fun p => (F p.1 * Real.exp (A p.1)) * (G p.2 * Real.exp (A p.2)) *
        Real.exp (∑ k, B k p.1 * B k p.2) := by
    ext p
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [hEq]
  refine ((integrable_mul_exp hAm hAb hF).mul_prod (integrable_mul_exp hAm hAb hG)).mul_bdd
    (Real.measurable_exp.comp (Finset.measurable_sum _ fun k _ =>
      ((hBm k).comp measurable_fst).mul ((hBm k).comp measurable_snd))).aestronglyMeasurable
    (c := Real.exp ((Fintype.card κ : ℝ) * (c * c))) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  calc ∑ k, B k p.1 * B k p.2 ≤ ∑ k, |B k p.1 * B k p.2| :=
        Finset.sum_le_sum fun k _ => le_abs_self _
    _ ≤ ∑ _k : κ, c * c := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hc k p.1) (hc k p.2) (abs_nonneg _) ((abs_nonneg _).trans (hc k p.1))
    _ = (Fintype.card κ : ℝ) * (c * c) := by simp

end ReflectionForm

section Gibbs

variable {H S : Type*} [Fintype H] [MeasurableSpace S] {N : ℕ}

private noncomputable def halfAct (σ : S → Fin N → ℝ) (J' : H → H → ℝ) (K : H → ℝ)
    (g : H → Fin N → ℝ) (ω : H → S) : ℝ :=
  -(1 / 4 : ℝ) * ∑ a, ∑ b, J' a b *
      ∑ k, ((σ (ω a) k - g a k) - (σ (ω b) k - g b k)) ^ 2 -
    (1 / 2 : ℝ) * ∑ a, K a * ∑ k, (σ (ω a) k - g a k) ^ 2

private noncomputable def bdry (σ : S → Fin N → ℝ) (K : H → ℝ) (g : H → Fin N → ℝ)
    (q : H × Fin N) (ω : H → S) : ℝ :=
  Real.sqrt (K q.1) * (σ (ω q.1) q.2 - g q.1 q.2)

omit [Fintype H] [MeasurableSpace S] in
private theorem cross_identity (K : ℝ) (hK : 0 ≤ K) (l r : Fin N → ℝ) :
    K * ∑ k, (l k - r k) ^ 2 =
      K * ∑ k, l k ^ 2 + K * ∑ k, r k ^ 2 -
        2 * ∑ k, Real.sqrt K * l k * (Real.sqrt K * r k) := by
  have hs : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (2 * l k * r k) * hs

private theorem gibbs_eq_pairing (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ)
    (J : H ⊕ H → H ⊕ H → ℝ) (hJnonneg : ∀ x y, 0 ≤ J x y)
    (hJreflect : ∀ x y, J x.swap y.swap = J x y)
    (hJcross : ∀ a b, a ≠ b → J (.inl a) (.inr b) = 0) (h : H ⊕ H → Fin N → ℝ) :
    fssGibbsIntegral μ₀ σ J h =
      fssRPPairing (Measure.pi fun _ : H => μ₀)
        (bdry σ (fun a => J (.inl a) (.inr a)) (fun a => h (.inl a)))
        (bdry σ (fun a => J (.inl a) (.inr a)) (fun a => h (.inr a)))
        (fun ω => Real.exp (halfAct σ (fun a b => J (.inl a) (.inl b))
          (fun a => J (.inl a) (.inr a)) (fun a => h (.inl a)) ω))
        (fun ω => Real.exp (halfAct σ (fun a b => J (.inr a) (.inr b))
          (fun a => J (.inl a) (.inr a)) (fun a => h (.inr a)) ω)) := by
  classical
  unfold fssGibbsIntegral fssRPPairing
  rw [← (measurePreserving_sumPiEquivProdPi_symm (fun _ : H ⊕ H => μ₀)).integral_comp']
  congr 1
  ext ⟨x, y⟩
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  set K : H → ℝ := fun a => J (.inl a) (.inr a) with hKdef
  set uL : H → Fin N → ℝ := fun a k => σ (x a) k - h (.inl a) k with huL
  set uR : H → Fin N → ℝ := fun a k => σ (y a) k - h (.inr a) k with huR
  have hRL : ∀ a b, J (.inr a) (.inl b) = J (.inl a) (.inr b) := by
    intro a b
    have hab := hJreflect (.inr a) (.inl b)
    simp only [Sum.swap_inr, Sum.swap_inl] at hab
    exact hab.symm
  have hc1 : ∀ a, ∑ b, J (.inl a) (.inr b) *
      ∑ k, (uL a k - uR b k) ^ 2 = K a * ∑ k, (uL a k - uR a k) ^ 2 := by
    intro a
    rw [Finset.sum_eq_single a]
    · intro b _ hb
      rw [hJcross a b (Ne.symm hb), zero_mul]
    · simp
  have hc2 : ∀ a, ∑ b, J (.inr a) (.inl b) *
      ∑ k, (uR a k - uL b k) ^ 2 = K a * ∑ k, (uL a k - uR a k) ^ 2 := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [hRL]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    · intro b _ hb
      rw [hRL, hJcross a b (Ne.symm hb), zero_mul]
    · simp
  have hLHS : ∑ v : H ⊕ H, ∑ w : H ⊕ H, J v w *
      ∑ k, ((σ ((MeasurableEquiv.sumPiEquivProdPi fun _ : H ⊕ H => S).symm (x, y) v) k -
          h v k) - (σ ((MeasurableEquiv.sumPiEquivProdPi fun _ : H ⊕ H => S).symm
            (x, y) w) k - h w k)) ^ 2 =
      (∑ a, ∑ b, J (.inl a) (.inl b) * ∑ k, (uL a k - uL b k) ^ 2) +
        (∑ a, ∑ b, J (.inr a) (.inr b) * ∑ k, (uR a k - uR b k) ^ 2) +
        2 * ∑ a, K a * ∑ k, (uL a k - uR a k) ^ 2 := by
    simp only [Fintype.sum_sum_type, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply]
    simp only [Finset.sum_add_distrib]
    have e1 := Finset.sum_congr (s₁ := (Finset.univ : Finset H)) rfl fun a _ => hc1 a
    have e2 := Finset.sum_congr (s₁ := (Finset.univ : Finset H)) rfl fun a _ => hc2 a
    simp only [huL, huR] at e1 e2 ⊢
    rw [e1, e2]
    ring
  have hM : ∑ q : H × Fin N, bdry σ K (fun a => h (.inl a)) q x *
      bdry σ K (fun a => h (.inr a)) q y =
      ∑ a, ∑ k, Real.sqrt (K a) * uL a k * (Real.sqrt (K a) * uR a k) := by
    rw [Fintype.sum_prod_type]
    rfl
  have hX : ∑ a, K a * ∑ k, (uL a k - uR a k) ^ 2 =
      ∑ a, K a * ∑ k, uL a k ^ 2 + ∑ a, K a * ∑ k, uR a k ^ 2 -
        2 * ∑ a, ∑ k, Real.sqrt (K a) * uL a k * (Real.sqrt (K a) * uR a k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cross_identity (K a) (hJnonneg _ _) (uL a) (uR a), Finset.mul_sum]
  rw [hLHS, hM]
  unfold halfAct
  rw [hX]
  ring

omit [Fintype H] in
private theorem bdry_measurable {σ : S → Fin N → ℝ} (hσm : Measurable σ) (K : H → ℝ)
    (g : H → Fin N → ℝ) (q : H × Fin N) : Measurable (bdry σ K g q) := by
  unfold bdry
  have h1 : Measurable fun ω : H → S => σ (ω q.1) q.2 :=
    (measurable_pi_apply q.2).comp (hσm.comp (measurable_pi_apply q.1))
  exact measurable_const.mul (h1.sub measurable_const)

omit [MeasurableSpace S] in
private theorem bdry_bounded {σ : S → Fin N → ℝ} (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    (K : H → ℝ) (g : H → Fin N → ℝ) : ∃ c, ∀ q ω, |bdry σ K g q ω| ≤ c := by
  obtain ⟨c, hc⟩ := hσb
  refine ⟨∑ q : H × Fin N, Real.sqrt (K q.1) * (|c| + |g q.1 q.2|), fun q ω => ?_⟩
  have hterm : |bdry σ K g q ω| ≤ Real.sqrt (K q.1) * (|c| + |g q.1 q.2|) := by
    unfold bdry
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc |σ (ω q.1) q.2 - g q.1 q.2| ≤ |σ (ω q.1) q.2| + |g q.1 q.2| := abs_sub _ _
      _ ≤ |c| + |g q.1 q.2| := by linarith [(hc (ω q.1) q.2).trans (le_abs_self c)]
  exact hterm.trans (Finset.single_le_sum (f := fun q : H × Fin N =>
    Real.sqrt (K q.1) * (|c| + |g q.1 q.2|))
    (fun q _ => mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (Finset.mem_univ q))

private theorem halfAct_measurable {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (J' : H → H → ℝ) (K : H → ℝ) (g : H → Fin N → ℝ) :
    Measurable (halfAct σ J' K g) := by
  have hc : ∀ a k, Measurable fun ω : H → S => σ (ω a) k := fun a k =>
    (measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply a))
  unfold halfAct
  fun_prop

omit [MeasurableSpace S] in
private theorem halfAct_nonpos (σ : S → Fin N → ℝ) {J' : H → H → ℝ} {K : H → ℝ}
    (hJ' : ∀ a b, 0 ≤ J' a b) (hK : ∀ a, 0 ≤ K a) (g : H → Fin N → ℝ) (ω : H → S) :
    halfAct σ J' K g ω ≤ 0 := by
  unfold halfAct
  have h1 : 0 ≤ ∑ a, ∑ b, J' a b *
      ∑ k, ((σ (ω a) k - g a k) - (σ (ω b) k - g b k)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hJ' a b) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ a, K a * ∑ k, (σ (ω a) k - g a k) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hK a) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  linarith

private theorem exp_halfAct_integrable (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) {J' : H → H → ℝ} {K : H → ℝ}
    (hJ' : ∀ a b, 0 ≤ J' a b) (hK : ∀ a, 0 ≤ K a) (g : H → Fin N → ℝ) :
    Integrable (fun ω => Real.exp (halfAct σ J' K g ω)) (Measure.pi fun _ : H => μ₀) :=
  Integrable.of_bound (Real.measurable_exp.comp
    (halfAct_measurable hσm J' K g)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_one_iff.mpr (halfAct_nonpos σ hJ' hK g ω))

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
  have hRR : ∀ a b, J (.inr a) (.inr b) = J (.inl a) (.inl b) := by
    intro a b
    have hab := hJreflect (.inr a) (.inr b)
    simp only [Sum.swap_inr] at hab
    exact hab.symm
  have hZ := gibbs_eq_pairing μ₀ σ J hJnonneg hJreflect hJcross h
  have hZL := gibbs_eq_pairing μ₀ σ J hJnonneg hJreflect hJcross (fssReflectLeft h)
  have hZR := gibbs_eq_pairing μ₀ σ J hJnonneg hJreflect hJcross (fssReflectRight h)
  rw [hZ, hZL, hZR]
  simp only [fssReflectLeft, fssReflectRight, Sum.elim_inl, Sum.elim_inr, hRR]
  have hK : ∀ a, 0 ≤ J (.inl a) (.inr a) := fun a => hJnonneg _ _
  have hLL : ∀ a b, 0 ≤ J (.inl a) (.inl b) := fun a b => hJnonneg _ _
  exact fssRPPairing_sq_le (bdry_measurable hσm _ _) (bdry_measurable hσm _ _)
    (bdry_bounded hσb _ _) (bdry_bounded hσb _ _)
    (exp_halfAct_integrable μ₀ hσm hLL hK _) (exp_halfAct_integrable μ₀ hσm hLL hK _)

omit [Fintype H] in
private theorem gibbs_reindex {V W : Type*} [Fintype V] [Fintype W] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ)
    (e : W ≃ V) :
    fssGibbsIntegral μ₀ σ J h =
      fssGibbsIntegral μ₀ σ (fun a b => J (e a) (e b)) (fun a => h (e a)) := by
  unfold fssGibbsIntegral
  rw [← (measurePreserving_piCongrLeft (fun _ : V => μ₀) e).integral_comp']
  congr 1
  ext ω
  congr 2
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]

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
  let W := {x : V // P x}
  let e : W ⊕ W ≃ V :=
    { toFun := Sum.elim (fun a => a.1) (fun a => θ a.1)
      invFun := fun x => if hx : P x then .inl ⟨x, hx⟩ else .inr ⟨θ x, (hP x).mpr hx⟩
      left_inv := by
        intro v
        rcases v with a | a
        · simp [a.2]
        · have hn : ¬ P (θ a.1) := fun hθa => (hP a.1).mp hθa a.2
          simp [hn, hθ]
      right_inv := by
        intro x
        by_cases hx : P x
        · simp [hx]
        · simp [hx, hθ] }
  have he_swap : ∀ v, e v.swap = θ (e v) := by
    intro v
    rcases v with a | a
    · rfl
    · exact (hθ a.1).symm
  have hmain := fssGibbsIntegral_reflection_sq_le μ₀ hσm hσb
    (fun a b => J (e a) (e b)) (fun _ _ => hJnonneg _ _)
    (fun v w => by simp only [he_swap, hJreflect])
    (fun a b hab => hJcross a.1 b.1 a.2 b.2 (fun hv => hab (Subtype.ext hv)))
    (fun a => h (e a))
  have hL : fssReflectLeft (fun a => h (e a)) = fun a => fssReflectFieldLeft θ P h (e a) := by
    funext v
    rcases v with a | a
    · simp [fssReflectLeft, fssReflectFieldLeft, e, a.2]
    · have hn : ¬ P (θ a.1) := fun hθa => (hP a.1).mp hθa a.2
      simp [fssReflectLeft, fssReflectFieldLeft, e, hn, hθ]
  have hR : fssReflectRight (fun a => h (e a)) =
      fun a => fssReflectFieldRight θ P h (e a) := by
    funext v
    rcases v with a | a
    · simp [fssReflectRight, fssReflectFieldRight, e, a.2]
    · have hn : ¬ P (θ a.1) := fun hθa => (hP a.1).mp hθa a.2
      simp [fssReflectRight, fssReflectFieldRight, e, hn]
  rw [hL, hR] at hmain
  rw [gibbs_reindex μ₀ σ J h e, gibbs_reindex μ₀ σ J (fssReflectFieldLeft θ P h) e,
    gibbs_reindex μ₀ σ J (fssReflectFieldRight θ P h) e]
  exact hmain

end Gibbs

section Torus

variable {d L : ℕ}

private theorem torusReflect_invol (j : Fin d) (x : Fin d → ZMod L) :
    fssTorusReflect j (fssTorusReflect j x) = x := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [fssTorusReflect]
  · simp [fssTorusReflect, hk]

/-- The natural representative of the reflected coordinate on the cyclic lattice. -/
lemma fss_val_neg_one_sub [NeZero L] (a : ZMod L) : (-1 - a).val = L - 1 - a.val := by
  have ha := ZMod.val_lt a
  have hcast : (-1 - a : ZMod L) = ((L - 1 - a.val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [hcast, ZMod.val_cast_of_lt (by omega)]

private theorem torusHalf_reflect [NeZero L] (hEven : Even L) (j : Fin d)
    (x : Fin d → ZMod L) :
    2 * (fssTorusReflect j x j).val < L ↔ ¬ 2 * (x j).val < L := by
  obtain ⟨M, hM⟩ := hEven
  have ha := ZMod.val_lt (x j)
  simp only [fssTorusReflect, Function.update_self]
  rw [fss_val_neg_one_sub]
  omega

private theorem torusReflect_sub (j : Fin d) (x y : Fin d → ZMod L) :
    fssTorusReflect j y - fssTorusReflect j x =
      Function.update (y - x) j (-(y j - x j)) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [fssTorusReflect]
  · simp [fssTorusReflect, hk]

private theorem torus_adj_reflect_aux (j : Fin d) (x y : Fin d → ZMod L) (i : Fin d)
    (hxy : y - x = Pi.single i 1) :
    ∃ i', fssTorusReflect j y - fssTorusReflect j x = Pi.single i' 1 ∨
      fssTorusReflect j x - fssTorusReflect j y = Pi.single i' 1 := by
  have hj : y j - x j = (Pi.single i 1 : Fin d → ZMod L) j := by
    rw [← Pi.sub_apply, hxy]
  refine ⟨i, ?_⟩
  by_cases hij : i = j
  · subst hij
    right
    rw [← neg_sub, torusReflect_sub, hxy, hj]
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · left
    rw [torusReflect_sub, hxy, hj]
    funext k
    by_cases hk : k = j
    · subst hk; simp [Ne.symm hij]
    · simp [hk]

private theorem torus_adj_reflect (j : Fin d) (x y : Fin d → ZMod L)
    (hadj : ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1) :
    ∃ i, fssTorusReflect j y - fssTorusReflect j x = Pi.single i 1 ∨
      fssTorusReflect j x - fssTorusReflect j y = Pi.single i 1 := by
  obtain ⟨i, hi | hi⟩ := hadj
  · exact torus_adj_reflect_aux j x y i hi
  · obtain ⟨i', hi'⟩ := torus_adj_reflect_aux j y x i hi
    exact ⟨i', hi'.symm⟩

private theorem torusCoupling_reflect (β : ℝ) (j : Fin d) (x y : Fin d → ZMod L) :
    fssTorusCoupling β (fssTorusReflect j x) (fssTorusReflect j y) =
      fssTorusCoupling β x y := by
  unfold fssTorusCoupling
  congr 1
  apply propext
  constructor
  · intro h
    have h' := torus_adj_reflect j _ _ h
    simpa only [torusReflect_invol] using h'
  · exact torus_adj_reflect j x y

private theorem dvd_small {n : ℕ} (hn : L ∣ n) : n = 0 ∨ L ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.le_of_dvd h hn)

private theorem torus_cross [NeZero L] (hEven : Even L) (j : Fin d) (a b : Fin d → ZMod L)
    (ha : 2 * (a j).val < L) (hb : 2 * (b j).val < L) (i : Fin d)
    (hab : fssTorusReflect j b - a = Pi.single i 1 ∨ a - fssTorusReflect j b = Pi.single i 1) :
    a = b := by
  obtain ⟨M, hM⟩ := hEven
  have hθj : fssTorusReflect j b j = -1 - b j := by simp [fssTorusReflect]
  have hθk : ∀ k, k ≠ j → fssTorusReflect j b k = b k := fun k hk => by
    simp [fssTorusReflect, hk]
  have hav := ZMod.natCast_zmod_val (a j)
  have hbv := ZMod.natCast_zmod_val (b j)
  -- evaluate at j
  have hj : (-1 - b j) - a j = (Pi.single i 1 : Fin d → ZMod L) j ∨
      a j - (-1 - b j) = (Pi.single i 1 : Fin d → ZMod L) j := by
    rcases hab with h | h
    · left; rw [← hθj, ← Pi.sub_apply, h]
    · right; rw [← hθj, ← Pi.sub_apply, h]
  by_cases hij : i = j
  · subst hij
    have hoff : ∀ k, k ≠ i → a k = b k := by
      intro k hk
      have hk' : fssTorusReflect i b k - a k = 0 ∨ a k - fssTorusReflect i b k = 0 := by
        rcases hab with h | h
        · left; rw [← Pi.sub_apply, h]; simp [hk]
        · right; rw [← Pi.sub_apply, h]; simp [hk]
      rw [hθk k hk] at hk'
      rcases hk' with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact sub_eq_zero.mp h
    have hval : (a i).val = (b i).val := by
      simp only [Pi.single_eq_same] at hj
      rcases hj with h | h
      · have hz : (((a i).val + (b i).val + 2 : ℕ) : ZMod L) = 0 := by
          push_cast; rw [hav, hbv]; linear_combination -h
        rw [ZMod.natCast_eq_zero_iff] at hz
        rcases dvd_small hz with h0 | h0 <;> omega
      · have hz : (((a i).val + (b i).val : ℕ) : ZMod L) = 0 := by
          push_cast; rw [hav, hbv]; linear_combination h
        rw [ZMod.natCast_eq_zero_iff] at hz
        rcases dvd_small hz with h0 | h0 <;> omega
    funext k
    by_cases hk : k = i
    · subst hk; exact ZMod.val_injective L hval
    · exact hoff k hk
  · exfalso
    rw [Pi.single_eq_of_ne (Ne.symm hij)] at hj
    have hz : (((a j).val + (b j).val + 1 : ℕ) : ZMod L) = 0 := by
      push_cast; rw [hav, hbv]
      rcases hj with h | h
      · linear_combination -h
      · linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at hz
    rcases dvd_small hz with h0 | h0 <;> omega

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
  refine fssGibbsIntegral_reflection_sq_le_of_involution μ₀ hσm hσb (fssTorusReflect j)
    (torusReflect_invol j) (fun x => 2 * (x j).val < L) (torusHalf_reflect hEven j)
    (fssTorusCoupling β) ?_ (torusCoupling_reflect β j) ?_ h
  · intro x y
    unfold fssTorusCoupling
    split_ifs <;> linarith
  · intro a b ha hb hne
    unfold fssTorusCoupling
    rw [ite_eq_right_iff]
    rintro ⟨i, hi⟩
    exact (hne (torus_cross hEven j a b ha hb i hi)).elim

end Torus

end Coelestis.CriticalPhenomena
