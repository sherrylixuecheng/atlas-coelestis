import Mathlib
import LandauDamping.Gevrey.Nonlinear.Trilinear

/-!
# P08 slice 8, shared layer — the `ℝ≥0∞` majorants of `§sec:P08-tri` and their two norms

`eq:P08-normnotation` of `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` fixes the two
norms the four trilinear estimates are stated in,

`‖Bĥ‖ := ‖B(t,·)ĥ‖_{ℓ²_k L²_η}`,   `‖⟨·⟩^{s/2}Bĥ‖ := ‖⟨·⟩^{s/2}B(t,·)ĥ‖_{ℓ²_k L²_η}`,

and each estimate's proof feeds the trilinear core a *nonnegative majorant* of the true integrand
built from the same weight family. This module is the one place that family is named.

## One family, four uses

`ennGevreyMajorant a λ s h k η = ⟨k,η⟩^a·e^{λ⟨k,η⟩ˢ}·|ĥ_k(η)|` in `ℝ≥0∞`. The four instances the
packet needs are all values of `a`:

| `a` | is | used as |
|---|---|---|
| `σ+1` | `B(t,X)·|ĥ(X)|` | the `F`-slot of every estimate; the `G`-slot in Region II |
| `σ+1+s/2` | `⟨X⟩^{s/2}B(t,X)·|ĥ(X)|` | the `F'`/`G'`-slots of `lem:P08-T4`'s second summand |
| `0` | `e^{λ⟨Y⟩ˢ}·|ĥ(Y)|` | the `G`-slot of `lem:P08-T0`'s Region I |
| `1` | `⟨Y⟩e^{λ⟨Y⟩ˢ}·|ĥ(Y)|` | the `G`-slot of `lem:P08-T2` |

`ennGevreyMajorant_symbolB` and `ennGevreyMajorant_bracket_half` are the certificates that the first
two really are `eq:P08-normnotation`'s two objects, so the statements of the four estimates can be
read off without unfolding anything.

## The one absorption lemma

Every Region-I estimate applies the `l1G` variant of `lem:P08-P05`, whose fourth factor is
`‖⟨k⟩^q G‖_{ℓ²_kL²_η}`, and then absorbs that weight into `‖Bĥ₂‖`. Both absorptions in the packet —
`⟨k⟩^q e^{λ⟨Y⟩ˢ} ≤ B(Y)` (`lem:P08-T0`, needs `q ≤ σ+1`) and `⟨k⟩^q⟨Y⟩e^{λ⟨Y⟩ˢ} ≤ B(Y)`
(`lem:P08-T2`, needs `q ≤ σ`) — are the single lemma
`ennWeightedMixedL2_ennGevreyMajorant_le` at `a = 0` and `a = 1`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-normnotation` (tex 1309–1323),
and the `F`/`G` majorant choices inside the proofs of `lem:P08-T0`–`lem:P08-T4`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier LandauDamping LandauDamping.Background MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## `ENNReal.ofReal` against `‖·‖ₑ`

`ofReal_mul_enorm` is the workhorse of every pointwise majorant step below: it turns a product of an
`ofReal` scalar and an `‖·‖ₑ` into a single `ofReal`, which is what lets a chain of scalar
inequalities be discharged by one `ENNReal.ofReal_le_ofReal`. -/

/-- `ENNReal.ofReal a · ‖x‖ₑ = ENNReal.ofReal (a·‖x‖)` for `0 ≤ a`. -/
theorem ofReal_mul_enorm {E : Type*} [NormedAddCommGroup E] {a : ℝ} (ha : 0 ≤ a) (x : E) :
    ENNReal.ofReal a * ‖x‖ₑ = ENNReal.ofReal (a * ‖x‖) := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul ha]

/-! ## The Gevrey majorant family -/

/-- **The `ℝ≥0∞` Gevrey majorant** `⟨k,η⟩^a·e^{λ⟨k,η⟩ˢ}·|ĥ_k(η)|`.

Total: no `MemLp`, no summability, `⊤` a legitimate value of every norm built from it (gate G6-A).
The exponent `a` is a real Sobolev exponent, hence `Real.rpow`. -/
noncomputable def ennGevreyMajorant (a lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (mixedBracket k η ^ a * Real.exp (lam * mixedBracket k η ^ s)) * ‖h k η‖ₑ

/-- The majorant collapsed into a single `ENNReal.ofReal`. -/
theorem ennGevreyMajorant_eq_ofReal (a lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ennGevreyMajorant a lam s h k η
      = ENNReal.ofReal (mixedBracket k η ^ a * Real.exp (lam * mixedBracket k η ^ s)
          * ‖h k η‖) :=
  ofReal_mul_enorm
    (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) _) (Real.exp_pos _).le) _

/-- **`eq:P08-normnotation`, first object.** At `a = σ+1` the majorant is `B(t,X)·|ĥ(X)|`, so
`ennMixedL2 (ennGevreyMajorant (σ+1) λ s h)` **is** `‖Bĥ‖`. -/
theorem ennGevreyMajorant_symbolB (σ lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ennGevreyMajorant (σ + 1) lam s h k η
      = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h k η‖ₑ := by
  rw [ennGevreyMajorant, sobolevGevreyWeight]

/-- **`eq:P08-normnotation`, second object.** At `a = σ+1+s/2` the majorant is
`⟨X⟩^{s/2}·B(t,X)·|ĥ(X)|`, so `ennMixedL2 (ennGevreyMajorant (σ+1+s/2) λ s h)` **is**
`‖⟨·⟩^{s/2}Bĥ‖`. This is the norm `eq:P08-T4lem`'s second bracket term is stated in, and
`rem:P08-why-split` is the reason it appears at all. -/
theorem ennGevreyMajorant_bracket_half (σ lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ennGevreyMajorant (σ + 1 + s / 2) lam s h k η
      = ENNReal.ofReal (mixedBracket k η ^ (s / 2))
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h k η‖ₑ) := by
  have hb : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hreal : mixedBracket k η ^ (σ + 1 + s / 2) * Real.exp (lam * mixedBracket k η ^ s)
      = mixedBracket k η ^ (s / 2)
        * (mixedBracket k η ^ (σ + 1) * Real.exp (lam * mixedBracket k η ^ s)) := by
    rw [show σ + 1 + s / 2 = s / 2 + (σ + 1) by ring, Real.rpow_add hb]
    ring
  rw [ennGevreyMajorant, sobolevGevreyWeight, hreal,
    ENNReal.ofReal_mul (Real.rpow_nonneg hb.le (s / 2)), mul_assoc]

/-- Measurability of a majorant fibre — the hypothesis the trilinear core needs on `F` and `G`.
Spends exactly the source's own "let `h₁,h₂` be measurable". -/
theorem measurable_ennGevreyMajorant (a lam s : ℝ)
    {h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ} {k : Fin d → ℤ}
    (hh : Measurable (h k)) : Measurable (ennGevreyMajorant a lam s h k) := by
  refine Measurable.mul (Measurable.ennreal_ofReal ?_) hh.enorm
  exact (measurable_mixedBracket_rpow a k).mul
    (Measurable.exp ((measurable_mixedBracket_rpow s k).const_mul lam))

/-! ## The `⟨k⟩^q` absorption -/

/-- `⟨k⟩^{a} ≤ ⟨k,η⟩^{b}` whenever `0 ≤ a ≤ b`: the lattice bracket is dominated by the mixed
bracket and the mixed bracket is `≥ 1`, so raising the exponent only helps. -/
theorem latticeBracket_rpow_le_mixedBracket_rpow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ a ≤ mixedBracket k η ^ b :=
  le_trans (Real.rpow_le_rpow (mixedBracket_nonneg k _) (latticeBracket_le_mixedBracket k η) ha)
    (Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k η) hab)

/-- **The Region-I weight absorption.** For `0 ≤ q`, `0 ≤ a` and `q + a ≤ σ + 1`,

`‖⟨k⟩^q·⟨X⟩^a e^{λ⟨X⟩ˢ}ĥ‖_{ℓ²_kL²_η} ≤ ‖Bĥ‖`.

The `l1G` variant of `lem:P08-P05` produces the left side and every Region-I estimate needs the
right. Used at `a = 0` (`lem:P08-T0`, `q ≤ σ+1`) and `a = 1` (`lem:P08-T2`, `q ≤ σ`) — these are the
tex's `⟨k−ℓ⟩^q G ≤ ⟨Y⟩^{q−σ−1}B(Y)|ĥ₂| ≤ B(Y)|ĥ₂|` and `⟨k−ℓ⟩^q G ≤ ⟨Y⟩^{q−σ}B(Y)|ĥ₂| ≤
B(Y)|ĥ₂|`. -/
theorem ennWeightedMixedL2_ennGevreyMajorant_le {σ s lam : ℝ} {q a : ℝ} (hq0 : 0 ≤ q)
    (hqa : q + a ≤ σ + 1)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    ennWeightedMixedL2 q (ennGevreyMajorant a lam s h)
      ≤ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h) := by
  refine ennMixedL2_mono fun k η => ?_
  have hb : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  -- the scalar step `⟨k⟩^q·⟨X⟩^a ≤ ⟨X⟩^{σ+1}`
  have hscalar : latticeBracket k ^ q * mixedBracket k η ^ a
      ≤ mixedBracket k η ^ (σ + 1) := by
    have h1 : latticeBracket k ^ q * mixedBracket k η ^ a
        ≤ mixedBracket k η ^ q * mixedBracket k η ^ a :=
      mul_le_mul_of_nonneg_right
        (latticeBracket_rpow_le_mixedBracket_rpow hq0 le_rfl k η)
        (Real.rpow_nonneg hb.le _)
    have h2 : mixedBracket k η ^ q * mixedBracket k η ^ a = mixedBracket k η ^ (q + a) :=
      (Real.rpow_add hb q a).symm
    rw [h2] at h1
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k η) hqa)
  -- lift it through `ofReal`
  have hexp0 : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  have hlift : ENNReal.ofReal (latticeBracket k ^ q)
      * ENNReal.ofReal (mixedBracket k η ^ a * Real.exp (lam * mixedBracket k η ^ s))
        ≤ ENNReal.ofReal (mixedBracket k η ^ (σ + 1)
            * Real.exp (lam * mixedBracket k η ^ s)) := by
    have hlb0 : (0 : ℝ) ≤ latticeBracket k ^ q :=
      Real.rpow_nonneg (mixedBracket_nonneg k _) _
    rw [← ENNReal.ofReal_mul hlb0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc latticeBracket k ^ q
          * (mixedBracket k η ^ a * Real.exp (lam * mixedBracket k η ^ s))
        = latticeBracket k ^ q * mixedBracket k η ^ a
            * Real.exp (lam * mixedBracket k η ^ s) := by ring
      _ ≤ mixedBracket k η ^ (σ + 1) * Real.exp (lam * mixedBracket k η ^ s) :=
          mul_le_mul_of_nonneg_right hscalar hexp0
  calc ENNReal.ofReal (latticeBracket k ^ q) * ennGevreyMajorant a lam s h k η
      = ENNReal.ofReal (latticeBracket k ^ q)
          * ENNReal.ofReal (mixedBracket k η ^ a * Real.exp (lam * mixedBracket k η ^ s))
          * ‖h k η‖ₑ := by rw [ennGevreyMajorant]; ring
    _ ≤ ENNReal.ofReal (mixedBracket k η ^ (σ + 1)
            * Real.exp (lam * mixedBracket k η ^ s)) * ‖h k η‖ₑ :=
        mul_le_mul_left hlift _
    _ = ennGevreyMajorant (σ + 1) lam s h k η := by rw [ennGevreyMajorant]

/-! ## The summability order `q = ⌊d/2⌋+1`, as a real exponent -/

/-- `1 ≤ q`: `q = ⌊d/2⌋ + 1`. Needed by `eq:P08-field3`, whose regime is `1 ≤ p ≤ σ+1`. -/
theorem one_le_qOrder (d : ℕ) : (1 : ℝ) ≤ (qOrder d : ℝ) := by
  have h : 1 ≤ qOrder d := by rw [qOrder]; omega
  exact_mod_cast h

/-- `0 ≤ q`. -/
theorem qOrder_nonneg (d : ℕ) : (0 : ℝ) ≤ (qOrder d : ℝ) := Nat.cast_nonneg _

/-! ## The two core applications

Correction **C6** / `ormal` item 5 lives here and in the four estimates that call these: the two
variants of `lem:P08-P05` are reached through **two differently-shaped lemmas**, so the region
determines the variant by unification.

* `tsum_lintegral_l1G_le` — the **Region I** shape. Its `H`-hypothesis is a bound on the *plain*
  `ℓ²` mass `ennL2 H`, and it absorbs the `⟨k⟩^q` weight into `‖Bĥ₂‖`. It is the only one that can
  be applied when `H` carries no bracket weight, which is exactly Region I's situation.
* `tsum_lintegral_l1H_le` — the **Region II / derivative** shape. Its `H`-hypothesis is a bound on
  the *bracket-weighted* mass `ennWeightedL2 q H`, and both fibre slots are free.

Feeding a Region-I `H` to the `l1H` lemma is impossible without a bound on `‖⟨ℓ⟩^q·B(Z)Ê‖`, which
is `‖⟨ℓ,tℓ⟩^{q+1}Aρ_ε‖` and which nothing in the packet supplies — that is the content of
correction C6, and this is where the type system enforces it. -/

/-- **Region-I core application** (`eq:P08-T2`, the weight on `G`). For `q + a ≤ σ + 1`,

`∑'_k∑'_ℓ ∫⁻ B(X)|ĥ₁(X)|·H(ℓ)·⟨Y⟩^a e^{λ⟨Y⟩ˢ}|ĥ₂(Y)| ≤ S_q·‖Bĥ₁‖·K·‖Bĥ₂‖`

whenever `ennL2 H ≤ K`. The `⟨k⟩^q` weight the variant puts on `G` is absorbed by
`ennWeightedMixedL2_ennGevreyMajorant_le`; the shift is P08's own
`c ℓ = t·ℓ` (`eq:P08-XYZ`), the first instantiation of `lem:P08-P05`'s free per-mode shift. -/
theorem tsum_lintegral_l1G_le {σ lam s : ℝ} {a : ℝ}
    (hqa : (qOrder d : ℝ) + a ≤ σ + 1) (t : ℝ)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k))
    (H : (Fin d → ℤ) → ℝ≥0∞) (K : ℝ≥0∞) (hH : ennL2 H ≤ K) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η * H l
          * ennGevreyMajorant a lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁) * K
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
  have hq : (d : ℝ) / 2 < (qOrder d : ℝ) := qOrder_gt_half d
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          ennGevreyMajorant (σ + 1) lam s h₁ k η * H l
            * ennGevreyMajorant a lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (latticeBracketConst d (qOrder d : ℝ))
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁) * ennL2 H
          * ennWeightedMixedL2 (qOrder d : ℝ) (ennGevreyMajorant a lam s h₂) :=
        trilinear_core_l1G_enn hq _ _ H (fun l => t • latticeToEuclidean l)
          (fun k => measurable_ennGevreyMajorant _ _ _ (hh₁ k))
          (fun k => measurable_ennGevreyMajorant _ _ _ (hh₂ k))
    _ ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁) * K
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
        rw [Sq]
        exact mul_le_mul' (mul_le_mul' le_rfl hH)
          (ennWeightedMixedL2_ennGevreyMajorant_le (qOrder_nonneg d) hqa h₂)

/-- **Region-II / derivative core application** (`eq:P08-T1`, the weight on `H`).

`∑'_k∑'_ℓ ∫⁻ ⟨X⟩^{a₁}e^{λ⟨X⟩ˢ}|ĥ₁(X)|·H(ℓ)·⟨Y⟩^{a₂}e^{λ⟨Y⟩ˢ}|ĥ₂(Y)|
    ≤ S_q·‖⟨·⟩^{a₁}…ĥ₁‖·‖⟨·⟩^{a₂}…ĥ₂‖·K`

whenever `ennWeightedL2 q H ≤ K`. Both fibre exponents are free, which is what lets
`lem:P08-T4`'s two summands use the same lemma at `a₁ = a₂ = σ+1` and at `a₁ = a₂ = σ+1+s/2`. -/
theorem tsum_lintegral_l1H_le {lam s : ℝ} {a₁ a₂ : ℝ} (t : ℝ)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k))
    (H : (Fin d → ℤ) → ℝ≥0∞) (K : ℝ≥0∞) (hH : ennWeightedL2 (qOrder d : ℝ) H ≤ K) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant a₁ lam s h₁ k η * H l
          * ennGevreyMajorant a₂ lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant a₁ lam s h₁)
          * ennMixedL2 (ennGevreyMajorant a₂ lam s h₂) * K := by
  have hq : (d : ℝ) / 2 < (qOrder d : ℝ) := qOrder_gt_half d
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          ennGevreyMajorant a₁ lam s h₁ k η * H l
            * ennGevreyMajorant a₂ lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (latticeBracketConst d (qOrder d : ℝ))
          * ennMixedL2 (ennGevreyMajorant a₁ lam s h₁)
          * ennMixedL2 (ennGevreyMajorant a₂ lam s h₂)
          * ennWeightedL2 (qOrder d : ℝ) H :=
        trilinear_core_l1H_enn hq _ _ H (fun l => t • latticeToEuclidean l)
          (fun k => measurable_ennGevreyMajorant _ _ _ (hh₁ k))
          (fun k => measurable_ennGevreyMajorant _ _ _ (hh₂ k))
    _ ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant a₁ lam s h₁)
          * ennMixedL2 (ennGevreyMajorant a₂ lam s h₂) * K := by
        rw [Sq]
        exact mul_le_mul' le_rfl hH

end LandauDamping.Nonlinear
