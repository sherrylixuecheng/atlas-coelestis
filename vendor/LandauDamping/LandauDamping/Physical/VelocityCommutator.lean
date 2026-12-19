import LandauDamping.Physical.ClassL1Core
import LandauDamping.Physical.ClassVelocityStep

/-!
# The velocity-moment commutator at every order

`Limit.MemPhysHkEll K L u` controls **derivatives of moments**, `∂^m(v^β u)`, in `L²`.  Every
`L¹` statement downstream — the integrability that a Fourier multiplier's integration by parts
asks for — instead needs a **moment of a derivative**, `⟨v⟩^s ∂^m(v^β u)`, because the passage
`L² → L¹` on `Q_d × ℝ^d` is Cauchy–Schwarz against `⟨v⟩^{-s}`.  In the *position* direction the
two coincide, because a position derivative commutes with a velocity weight
(`Limit.iteratedPositionDeriv_const_mul`).  In the **velocity** direction they do not, and the
gap is exactly the commutator `[v_i, ∂_v]`.

`Physical/ClassVelocityStep.lean` closed the case `m = 1`, where the gap is the two-term product
rule.  This module closes **every** `m`, and it is what
`MATH-R10-velocity-moment-commutator` asks for.

## The one inequality everything rests on

For a **linear** scalar `φ` — and `v ↦ v_i` is linear, which is the whole reason this is cheap —

    |φ(p)| · ‖D^m w(p)‖  ≤  ‖D^m(φ·w)(p)‖ + m · ‖φ‖ · ‖D^{m-1} w(p)‖ .

`Limit.norm_mul_iteratedFDeriv_le_of_linear`.  Two features make the proof short:

* **no Leibniz identity is needed.**  Mathlib has `norm_iteratedFDeriv_mul_le` (a *bound* on the
  derivative of a product) but no identity for `iteratedFDeriv` of a product, and the bound points
  the wrong way — it dominates the big moment by the small one.  The induction below instead peels
  a single `fderiv`, where `HasFDerivAt.smul` *is* an identity;
* **no curry isomorphism appears.**  The step is run entirely at
  `‖iteratedFDeriv ℝ m (fderiv ℝ w) p‖`, which `norm_iteratedFDeriv_fderiv` equates to
  `‖iteratedFDeriv ℝ (m+1) w p‖` — so the scalar never has to be commuted past
  `continuousMultilinearCurryLeftEquiv`, which is stated `ℝ`-linearly and would have needed its
  own lemma.

The induction generalizes over the codomain `F` (it moves from `ℂ` to `P →L[ℝ] ℂ` to … at each
step), and the scalar is **real**-valued: `p ↦ p.2 i` is `ℝ`-valued, and `(r : ℝ) • (z : ℂ)` is
the multiplication the moment needs.  That keeps `ContinuousLinearMap.smulRightL` available, which
is stated only for the scalar field.

## What the module delivers

* `Limit.norm_mul_iteratedFDeriv_le_of_linear` — the inequality above, for any real normed `F`.
* `Limit.coordAbs_mul_norm_iteratedFDeriv_physMoment_le` — it, at `φ = (p ↦ p.2 i)` and
  `w = v^β u`, where `φ · w` **is** the neighbouring moment `v^{β + e_i} u`.
* `Limit.exists_bound_coordPow_mul_norm_iteratedFDeriv` — the `L²` bound on
  `|v_i|^s ‖∂^m(v^β u)‖`, by **induction on the weight power `s`**: each step spends the
  commutator once, and both remainders are the statement at `s - 1` (one at the neighbouring
  moment, one at one derivative less).  The constant is bound **before** `u`
  (`AGENTS.md`: constants uniform-by-type) and is additive along the induction.
* `Limit.exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv` — the `⟨v⟩^s` form,
  through the landed `d + 1`-piece domination `Limit.velocityBracket_pow_mul_norm_le`.
* `Limit.exists_bound_integral_norm_iteratedFDeriv_physMoment` — **the deliverable**: the `L¹`
  bound `∫‖∂^m(v^β u)‖ ≤ C ‖u‖_{H^K_L}`, at every order `m ≤ K`, with `C` before `u`.

Because the conclusion is stated at `iteratedFDeriv`, it dominates **every** composition of `m`
directional derivatives — pure, mixed, position or velocity — which is what the iterated Fourier
multipliers need and what the `m = 1` file could not supply.

## Regime

Every dimension `d`, every pair of orders `K, L`, every `m ≤ K`, every weight power `s` and
multi-index `β` with `|β| + s ≤ L`, and the slack `d < 2(L - |β| - s)` where the `L¹` passage is
made.  Nothing here mentions the Vlasov equation, a field, or Landau damping.

## Fidelity

Helpers throughout; no source label, hence no `alignment:` row.  Register entry:
`MATH-R10-velocity-moment-commutator` (closed by this module).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

/-! ## The commutator for a linear scalar, at every order -/

section Linear

universe u

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The `smulRight` pairing `y ↦ (h ↦ φ(h)·y)` as a single continuous linear map of norm at
most `‖φ‖`.  Extracted as its own lemma because `ContinuousLinearMap.smulRightL` is stated on
`StrongDual`, whose instances do not resolve reliably inside the induction below.

The codomain `F` is taken in the **same universe** as `P`: the induction of
`Limit.norm_mul_iteratedFDeriv_le_of_linear` replaces `F` by `P →L[ℝ] F` at each step, which
lives in `Type (max u_P u_F)`, so a two-universe statement cannot be inducted on. -/
private theorem exists_smulRight_clm {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (phi : P →L[ℝ] ℝ) :
    ∃ L : F →L[ℝ] (P →L[ℝ] F), ‖L‖ ≤ ‖phi‖ ∧ ∀ y : F, L y = phi.smulRight y := by
  refine ⟨ContinuousLinearMap.smulRightL ℝ ℝ ℝ P F phi, ?_, fun y => rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg phi) fun y => ?_
  have hy : (ContinuousLinearMap.smulRightL ℝ ℝ ℝ P F phi) y = phi.smulRight y := rfl
  rw [hy, ContinuousLinearMap.norm_smulRight_apply]

/-- **The commutator inequality for a linear scalar factor.**

    |φ(p)| · ‖D^m w(p)‖ ≤ ‖D^m(φ·w)(p)‖ + m·‖φ‖·‖D^{m-1}w(p)‖ ,

for `φ` a continuous **linear** functional and `w` any `C^m` map into a real normed space.

The point of assuming `φ` linear rather than merely smooth is that `fderiv φ = φ` is *constant*,
so the extra term produced by `HasFDerivAt.smul` is the composition of `w` with a fixed
continuous linear map, and `ContinuousLinearMap.iteratedFDeriv_comp_left` moves `D^m` straight
through it.  A general smooth `φ` would need the full Leibniz identity, which Mathlib does not
have for `iteratedFDeriv`.

Regime: every real normed `P`, `F`; every `m`; `w` of class `C^m`; every `p`.  The truncated
`m - 1` is never inspected at `m = 0`, where the coefficient `m` kills the term. -/
theorem norm_mul_iteratedFDeriv_le_of_linear (phi : P →L[ℝ] ℝ) :
    ∀ (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (w W : P → F),
      (∀ q : P, W q = phi q • w q) →
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) w → ∀ p : P,
        |phi p| * ‖iteratedFDeriv ℝ m w p‖
          ≤ ‖iteratedFDeriv ℝ m W p‖
            + (m : ℝ) * ‖phi‖ * ‖iteratedFDeriv ℝ (m - 1) w p‖ := by
  intro m
  induction m with
  | zero =>
    intro F _ _ w W hW _ p
    have hWeq : W = fun q => phi q • w q := funext hW
    subst hWeq
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
    have hsm : ‖phi p • w p‖ = |phi p| * ‖w p‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [hsm]
    simp
  | succ m ih =>
    intro F _ _ w W hW hw p
    have hWeq : W = fun q => phi q • w q := funext hW
    subst hWeq
    -- the derivative of the product, as an identity
    have hone : (((m + 1 : ℕ)) : WithTop ℕ∞) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero m
    have hwd : ∀ q : P, HasFDerivAt w (fderiv ℝ w q) q := by
      intro q
      exact (hw.differentiable hone q).hasFDerivAt
    have hsmul : ∀ q : P, fderiv ℝ (fun r => phi r • w r) q
        = phi q • fderiv ℝ w q + phi.smulRight (w q) := by
      intro q
      exact (((phi.hasFDerivAt).smul (hwd q))).fderiv
    -- the extra term is `w` composed with a fixed continuous linear map
    obtain ⟨L, hLnorm, hLapply⟩ := exists_smulRight_clm (P := P) (F := F) phi
    have hfdsplit : fderiv ℝ (fun r => phi r • w r)
        = (fun q => phi q • fderiv ℝ w q) + (fun q => L (w q)) := by
      funext q
      rw [Pi.add_apply, hsmul q, hLapply]
    -- regularity of the pieces
    have hwfd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fderiv ℝ w) := by
      have := (contDiff_succ_iff_fderiv (n := (m : ℕ)) (f := w)).mp (by exact_mod_cast hw)
      exact this.2.2
    have hphiw : ContDiff ℝ (((m + 1 : ℕ)) : WithTop ℕ∞) (fun q => phi q • w q) := by
      exact (phi.contDiff.of_le le_top).smul hw
    have hphiwfd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fderiv ℝ fun q => phi q • w q) := by
      have := (contDiff_succ_iff_fderiv (n := (m : ℕ))
        (f := fun q => phi q • w q)).mp (by exact_mod_cast hphiw)
      exact this.2.2
    have hT : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun q => L (w q)) :=
      L.contDiff.comp (hw.of_le (by exact_mod_cast Nat.le_succ m))
    have hsmulfd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun q => phi q • fderiv ℝ w q) :=
      (phi.contDiff.of_le le_top).smul hwfd
    -- `D^m` of the extra term
    have hTiter : iteratedFDeriv ℝ m (fun q => L (w q)) p
        = L.compContinuousMultilinearMap (iteratedFDeriv ℝ m w p) := by
      have hcomp : (fun q => L (w q)) = (⇑L) ∘ w := rfl
      rw [hcomp]
      exact L.iteratedFDeriv_comp_left (hw.of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt
        (le_refl ((m : ℕ) : WithTop ℕ∞))
    have hTnorm : ‖iteratedFDeriv ℝ m (fun q => L (w q)) p‖
        ≤ ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ := by
      rw [hTiter]
      calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ m w p)‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ m w p‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ :=
            mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)
    -- the split, at `D^m`
    have hsub : (fun q => phi q • fderiv ℝ w q)
        = (fderiv ℝ fun q => phi q • w q) - (fun q => L (w q)) := by
      rw [hfdsplit]
      abel
    have hiterSub : iteratedFDeriv ℝ m (fun q => phi q • fderiv ℝ w q) p
        = iteratedFDeriv ℝ m (fderiv ℝ fun q => phi q • w q) p
          - iteratedFDeriv ℝ m (fun q => L (w q)) p := by
      rw [hsub]
      exact iteratedFDeriv_sub_apply hphiwfd.contDiffAt hT.contDiffAt
    have hsplitNorm : ‖iteratedFDeriv ℝ m (fun q => phi q • fderiv ℝ w q) p‖
        ≤ ‖iteratedFDeriv ℝ (m + 1) (fun q => phi q • w q) p‖
          + ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ := by
      rw [hiterSub]
      calc ‖iteratedFDeriv ℝ m (fderiv ℝ fun q => phi q • w q) p
              - iteratedFDeriv ℝ m (fun q => L (w q)) p‖
          ≤ ‖iteratedFDeriv ℝ m (fderiv ℝ fun q => phi q • w q) p‖
              + ‖iteratedFDeriv ℝ m (fun q => L (w q)) p‖ := norm_sub_le _ _
        _ ≤ ‖iteratedFDeriv ℝ (m + 1) (fun q => phi q • w q) p‖
              + ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ := by
            rw [norm_iteratedFDeriv_fderiv]
            exact add_le_add le_rfl hTnorm
    -- the inductive hypothesis, at the derivative
    have hIH := ih (F := P →L[ℝ] F) (fderiv ℝ w)
      (fun q => phi q • fderiv ℝ w q) (fun _ => rfl) hwfd p
    rw [norm_iteratedFDeriv_fderiv] at hIH
    have hlow : (m : ℝ) * ‖phi‖ * ‖iteratedFDeriv ℝ (m - 1) (fderiv ℝ w) p‖
        ≤ (m : ℝ) * ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        simp
      · have hmm : m - 1 + 1 = m := by omega
        rw [norm_iteratedFDeriv_fderiv, hmm]
    have hphi0 : (0 : ℝ) ≤ ‖phi‖ := norm_nonneg _
    have hm0' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc |phi p| * ‖iteratedFDeriv ℝ (m + 1) w p‖
        ≤ ‖iteratedFDeriv ℝ m (fun q => phi q • fderiv ℝ w q) p‖
            + (m : ℝ) * ‖phi‖ * ‖iteratedFDeriv ℝ (m - 1) (fderiv ℝ w) p‖ := hIH
      _ ≤ (‖iteratedFDeriv ℝ (m + 1) (fun q => phi q • w q) p‖
              + ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖)
            + (m : ℝ) * ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ := by
          linarith [hsplitNorm, hlow]
      _ = ‖iteratedFDeriv ℝ (m + 1) (fun q => phi q • w q) p‖
            + (((m + 1 : ℕ) : ℝ)) * ‖phi‖ * ‖iteratedFDeriv ℝ m w p‖ := by
          push_cast
          ring

end Linear

variable {d : ℕ}

/-! ## The velocity coordinate as a real linear functional -/

/-- The `i`-th **velocity** coordinate of a point of `Q_d × ℝ^d`, as a real continuous linear
functional of norm at most `1`.  Real-valued on purpose: the moment `v^{β + e_i} u` is
`(v_i : ℝ) • (v^β u)`, and keeping the scalar in `ℝ` is what makes
`ContinuousLinearMap.smulRightL` — stated only over the scalar field — applicable. -/
def coordProjSndR (i : Fin d) : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)))

@[simp] theorem coordProjSndR_apply (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    coordProjSndR i p = p.2 i := rfl

theorem norm_coordProjSndR_le (i : Fin d) : ‖coordProjSndR (d := d) i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul, coordProjSndR_apply, Real.norm_eq_abs]
  calc |p.2 i| ≤ ‖p.2‖ := by
        have hsingle := PiLp.norm_apply_le (p := 2) p.2 i
        simpa [Real.norm_eq_abs] using hsingle
    _ ≤ ‖p‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _

/-- Multiplying a moment by the real velocity coordinate is the neighbouring moment. -/
theorem smul_physMoment_eq (i : Fin d) (β : Fin d → ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    (fun q : X d × EuclideanSpace ℝ (Fin d) => coordProjSndR i q • physMoment β u q)
      = physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u := by
  funext q
  rw [coordProjSndR_apply, physMoment_apply, physMoment_apply, velMonomial_add_single,
    Complex.real_smul]
  push_cast
  ring

/-! ## The commutator at a moment -/

/-- **The velocity-moment commutator at order `m`.**

    |v_i| · ‖∂^m(v^β u)(p)‖ ≤ ‖∂^m(v^{β + e_i} u)(p)‖ + m · ‖∂^{m-1}(v^β u)(p)‖ .

`Limit.norm_mul_iteratedFDeriv_le_of_linear` at `φ = Limit.coordProjSndR i`, whose norm is at
most `1`, and whose product with the moment is the neighbouring moment
(`Limit.smul_physMoment_eq`).

Regime: every `d`, `K`, `m ≤ K`, `β`, `i`, `p`; `u` of class `C^K` jointly. -/
theorem coordAbs_mul_norm_iteratedFDeriv_physMoment_le {K m : ℕ} (hm : m ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (β : Fin d → ℕ) (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    |p.2 i| * ‖iteratedFDeriv ℝ m (physMoment β u) p‖
      ≤ ‖iteratedFDeriv ℝ m (physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u) p‖
        + (m : ℝ) * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖ := by
  have hmom : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (physMoment β u) :=
    (contDiff_physMoment β hu).of_le (by exact_mod_cast hm)
  have hprod : ∀ q : X d × EuclideanSpace ℝ (Fin d),
      physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u q
        = coordProjSndR i q • physMoment β u q := by
    intro q
    rw [coordProjSndR_apply, physMoment_apply, physMoment_apply, velMonomial_add_single,
      Complex.real_smul]
    push_cast
    ring
  have hbase := norm_mul_iteratedFDeriv_le_of_linear (coordProjSndR (d := d) i) m
    (physMoment β u) (physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u) hprod hmom p
  rw [coordProjSndR_apply] at hbase
  refine hbase.trans ?_
  have hnorm : (m : ℝ) * ‖coordProjSndR (d := d) i‖
      * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖
      ≤ (m : ℝ) * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖ := by
    have h1 : (m : ℝ) * ‖coordProjSndR (d := d) i‖ ≤ (m : ℝ) := by
      calc (m : ℝ) * ‖coordProjSndR (d := d) i‖ ≤ (m : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (norm_coordProjSndR_le i) (Nat.cast_nonneg m)
        _ = (m : ℝ) := mul_one _
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  linarith

/-! ## The `L²` bound, by induction on the weight power -/

/-- A two-piece `L²` combination: the shape every step of the induction below produces. -/
theorem memLp_and_toReal_le_of_two_pieces {G A B : X d × EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (hA : MemLp A 2 (physProdMeasure d)) (hB : MemLp B 2 (physProdMeasure d))
    (hG : AEStronglyMeasurable G (physProdMeasure d))
    (hle : ∀ p, ‖G p‖ ≤ A p + c * B p) :
    MemLp G 2 (physProdMeasure d)
      ∧ (eLpNorm G 2 (physProdMeasure d)).toReal
          ≤ (eLpNorm A 2 (physProdMeasure d)).toReal
            + c * (eLpNorm B 2 (physProdMeasure d)).toReal := by
  have hsum : MemLp (fun p => A p + c * B p) 2 (physProdMeasure d) := hA.add (hB.const_mul c)
  have hmem : MemLp G 2 (physProdMeasure d) :=
    MemLp.of_le hsum hG (Filter.Eventually.of_forall fun p => by
      have h := hle p
      have hR : |A p + c * B p| = ‖A p + c * B p‖ := (Real.norm_eq_abs _).symm
      calc ‖G p‖ ≤ A p + c * B p := h
        _ ≤ |A p + c * B p| := le_abs_self _
        _ = ‖A p + c * B p‖ := hR)
  refine ⟨hmem, ?_⟩
  have hmono : eLpNorm G 2 (physProdMeasure d)
      ≤ eLpNorm (fun p => A p + c * B p) 2 (physProdMeasure d) :=
    eLpNorm_mono_real hG hle
  have hadd : eLpNorm (fun p => A p + c * B p) 2 (physProdMeasure d)
      ≤ eLpNorm A 2 (physProdMeasure d)
        + eLpNorm (fun p => c * B p) 2 (physProdMeasure d) :=
    eLpNorm_add_le (by norm_num)
  have hconst : eLpNorm (fun p => c * B p) 2 (physProdMeasure d)
      = ENNReal.ofReal c * eLpNorm B 2 (physProdMeasure d) := by
    have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) => c * B p) = c • B := by
      funext p
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul]
    congr 1
    rw [Real.enorm_of_nonneg hc]
  have hAfin : eLpNorm A 2 (physProdMeasure d) ≠ ⊤ := hA.eLpNorm_ne_top
  have hBfin : eLpNorm B 2 (physProdMeasure d) ≠ ⊤ := hB.eLpNorm_ne_top
  have htop : eLpNorm A 2 (physProdMeasure d)
      + ENNReal.ofReal c * eLpNorm B 2 (physProdMeasure d) ≠ ⊤ := by
    finiteness
  have hfinal : (eLpNorm G 2 (physProdMeasure d)).toReal
      ≤ (eLpNorm A 2 (physProdMeasure d)
          + ENNReal.ofReal c * eLpNorm B 2 (physProdMeasure d)).toReal := by
    refine ENNReal.toReal_mono htop ?_
    rw [← hconst]
    exact hmono.trans hadd
  refine hfinal.trans (le_of_eq ?_)
  rw [ENNReal.toReal_add hAfin (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc]

/-- **The `L²` bound on a coordinate-power-weighted derivative of a moment**, at every order.

    ‖ |v_i|^s ‖∂^m(v^β u)‖ ‖_{L²(Q_d × ℝ^d)} ≤ C(d,K,L,i,s,m,β) · ‖u‖_{H^K_L} ,

with the constant bound **before** `u` (`AGENTS.md`: constants uniform-by-type).

Proved by induction on the weight power `s`, spending
`Limit.coordAbs_mul_norm_iteratedFDeriv_physMoment_le` once per step.  Both remainders are the
statement at `s - 1`: one at the neighbouring moment `β + e_i` (which is why the budget reads
`|β| + s ≤ L`), one at one derivative less.

Regime: every `d`, `K`, `L`, `i`, `s`, `m ≤ K`, `β` with `|β| + s ≤ L`. -/
theorem exists_bound_coordPow_mul_norm_iteratedFDeriv (K L : ℕ) (i : Fin d) (s : ℕ) :
    ∀ (m : ℕ) (β : Fin d → ℕ), m ≤ K → (∑ x, β x) + s ≤ L →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
        MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2 (physProdMeasure d)
          ∧ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
              (physProdMeasure d)).toReal ≤ C * physHkEllNorm K L u := by
  classical
  induction s with
  | zero =>
    intro m β hm hβ
    refine ⟨1, zero_le_one, fun u hu => ?_⟩
    have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          |p.2 i| ^ (0 : ℕ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
        = fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖iteratedFDeriv ℝ m (physMoment β u) p‖ := by
      funext p
      rw [pow_zero, one_mul]
    have hβL : (∑ x, β x) ≤ L := by omega
    have hmem := hu.memLp (mem_multiIndexLeDeg.mpr hβL) hm
    rw [hfun]
    refine ⟨hmem.norm, ?_⟩
    rw [eLpNorm_norm _ hmem.aestronglyMeasurable, one_mul]
    exact eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hβL) hm
  | succ s ih =>
    intro m β hm hβ
    have hβ1 : (∑ x, (β + (Pi.single i 1 : Fin d → ℕ)) x) + s ≤ L := by
      rw [sum_add_pi_single]
      omega
    have hβ2 : (∑ x, β x) + s ≤ L := by omega
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih m (β + (Pi.single i 1 : Fin d → ℕ)) hm hβ1
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih (m - 1) β (le_trans (Nat.sub_le m 1) hm) hβ2
    refine ⟨C₁ + (m : ℝ) * C₂, by positivity, fun u hu => ?_⟩
    obtain ⟨hA, hAb⟩ := hC₁ u hu
    obtain ⟨hB, hBb⟩ := hC₂ u hu
    -- measurability of the left-hand side
    have hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        |p.2 i| ^ (s + 1) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) := by
      have h1 : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => |p.2 i| ^ (s + 1) :=
        ((coordProjSndR (d := d) i).continuous.abs).pow _
      have h2 : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖iteratedFDeriv ℝ m (physMoment β u) p‖ :=
        ((contDiff_physMoment β hu.contDiff).continuous_iteratedFDeriv
          (by exact_mod_cast hm)).norm
      exact h1.mul h2
    -- the pointwise commutator bound
    have hle : ∀ p : X d × EuclideanSpace ℝ (Fin d),
        ‖|p.2 i| ^ (s + 1) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖‖
          ≤ (|p.2 i| ^ s
                * ‖iteratedFDeriv ℝ m (physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u) p‖)
            + (m : ℝ) * (|p.2 i| ^ s * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖) := by
      intro p
      have hcomm := coordAbs_mul_norm_iteratedFDeriv_physMoment_le hm hu.contDiff β i p
      have hnn : (0 : ℝ) ≤ |p.2 i| ^ s := pow_nonneg (abs_nonneg _) s
      have hstep : |p.2 i| ^ (s + 1) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖
          = |p.2 i| ^ s * (|p.2 i| * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) := by
        rw [pow_succ]
        ring
      have hmul := mul_le_mul_of_nonneg_left hcomm hnn
      have hlhs0 : (0 : ℝ) ≤ |p.2 i| ^ (s + 1) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖ := by
        positivity
      rw [Real.norm_of_nonneg hlhs0, hstep]
      calc |p.2 i| ^ s * (|p.2 i| * ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
          ≤ |p.2 i| ^ s
              * (‖iteratedFDeriv ℝ m (physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u) p‖
                + (m : ℝ) * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖) := hmul
        _ = (|p.2 i| ^ s
                * ‖iteratedFDeriv ℝ m (physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u) p‖)
              + (m : ℝ) * (|p.2 i| ^ s
                  * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖) := by ring
    obtain ⟨hmem, hbound⟩ := memLp_and_toReal_le_of_two_pieces (c := (m : ℝ))
      (Nat.cast_nonneg m) hA hB hcont.aestronglyMeasurable hle
    refine ⟨hmem, ?_⟩
    have hN0 : (0 : ℝ) ≤ physHkEllNorm K L u := physHkEllNorm_nonneg K L u
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            |p.2 i| ^ (s + 1) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
            (physProdMeasure d)).toReal
        ≤ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              |p.2 i| ^ s
                * ‖iteratedFDeriv ℝ m (physMoment (β + (Pi.single i 1 : Fin d → ℕ)) u) p‖) 2
              (physProdMeasure d)).toReal
            + (m : ℝ) * (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
                |p.2 i| ^ s * ‖iteratedFDeriv ℝ (m - 1) (physMoment β u) p‖) 2
                (physProdMeasure d)).toReal := hbound
      _ ≤ C₁ * physHkEllNorm K L u + (m : ℝ) * (C₂ * physHkEllNorm K L u) := by
          have := mul_le_mul_of_nonneg_left hBb hm0
          linarith
      _ = (C₁ + (m : ℝ) * C₂) * physHkEllNorm K L u := by ring

end

end Limit

end LandauDamping
