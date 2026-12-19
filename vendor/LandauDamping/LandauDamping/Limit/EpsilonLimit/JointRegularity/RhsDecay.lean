import LandauDamping.Limit.EpsilonLimit.JointRegularity.ProfileDeriv
import LandauDamping.Limit.EpsilonLimit.PointwiseEquation

/-!
# R8 Stage 2e — a pointwise Gevrey bound on the profile equation's right-hand side

The register entry `MATH-R8-time-derivative-decay` names exactly one missing estimate: a pointwise
bound

    ‖unregProfileRhs W f⁰ t â₀ 0 (k, η)‖ ≤ C′·e^{−λ′⟨k,η⟩^s}

on the horizon, at *some* positive rate `λ′`.  Without it `∂_t â₀` has **no** size bound at all
(only the equation `hasDerivAt_limitCoeffRep` naming it), so neither the lattice sum nor the
velocity integral of the classical reconstruction can be differentiated in the time.  This module
proves that bound, and packages it as a `HasMixedGevreyDecay` instance — so every consumer of the
Stage-1 decay class applies verbatim to the right-hand side as well.

## The two terms and the one mechanism

At `α = 0` the right-hand side is a background term and a quadratic term,

    −∑_j Ê[â₀](t,k)_j·(∇_vf̂⁰)_j(0, η − t·k)   −   ∑_ℓ ∑_j Ê[â₀](t,ℓ)_j·i(η−tk)_j·â₀(k−ℓ, η−t·ℓ) ,

the first collapsing to a finite `j`-sum because the equilibrium is spatially homogeneous
(`shearDot_gradVCoeff_of_homogeneous`) and the second a genuine lattice convolution.  Both are
controlled by **one** algebraic fact, the subadditivity of the joint Gevrey weight along the shear
decomposition

    (k, η) = (ℓ, t·ℓ) + (k − ℓ, η − t·ℓ) ,

which is `mixedBracket_rpow_add_le` (`⟨X+Y⟩^s ≤ ⟨X⟩^s + ⟨Y⟩^s`, valid exactly because `s ≤ 1`)
applied at that split.  Written `A_ℓ = ⟨ℓ, tℓ⟩` and `B_ℓ = ⟨k−ℓ, η−tℓ⟩`, it gives

    e^{−λA_ℓ^s}·e^{−λB_ℓ^s} ≤ e^{−(λ/2)⟨k,η⟩^s}·e^{−(λ/2)⟨ℓ⟩^s} ,

i.e. **half the total exponent survives as the answer's decay and half is spent on the internal
mode sum** — the internal sum being `summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`
(landed in `ProfileDeriv.lean` for the position derivative, reused here unchanged), whose `|ℓ|`
weight pays for the `ℓ_j` factor of the field symbol.

The background term uses the same split at `ℓ = k`, where the second leg is the *zero* mode and
`mixedBracket_zero_left` turns `B_k` into `⟨η − t·k⟩`; its velocity decay comes from the
equilibrium's own analytic localization `EquilibriumClass.hf0dec` rather than from `â₀`, converted
from `e^{−λ₀‖ζ‖}` to `e^{−λ₀⟨ζ⟩^s}` by `jbr_rpow_le_one_add_norm` at a cost of `e^{λ₀}`.

The remaining polynomial factors — `|ℓ_j|` on the field symbol, `‖η − t·k‖` from the streaming
symbol, `|k_j|·|ζ_j|` in the background — are absorbed by a *quarter* of the exponent through the
sharp maximum `Analysis.rpow_mul_exp_neg_rpow_le` in its named form `gevreyTailConst`, which is
why the rate degrades from `λ` to `λ/4` and no further.

## What is assumed, and what is not

Nothing new.  The Gevrey decay of the coefficient field is the horizon-uniform instance of
`JointRegularity/Uniform.lean`; the kernel decay is `RegClass.hW`; the equilibrium's analytic
localization is `EquilibriumClass.hf0dec`, i.e. `ass:P10a-analytic`, which the headline theorem
already quantifies over and which `EpsilonLimitEquationSetup` already carries.  In particular the
`ε`-limit statement at the end has **no** hypothesis beyond the setup.

The estimates are stated first at abstract data (a coefficient field with a joint Gevrey bound, a
kernel with the source's decay, an equilibrium with analytic localization), because the shear
splitting is about the weight and not about the construction.

Interval and regime: the horizon `[0, T]` for every `t`-quantified statement (the shift bound
`‖η − t·k‖ ≤ (1+T)⟨k,η⟩` is where `t ≤ T` is spent), every lattice mode, every velocity frequency.
The Gevrey order is any `s ∈ (0, 1]`; at the `ε`-limit it is `P.s ∈ (1/3, 1)`, never the analytic
endpoint.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Scalar absorption: a polynomial factor costs half the remaining exponent -/

/-- **`x^q·e^{−2c·x^s} ≤ K(c,s,q)·e^{−c·x^s}`.**  The sharp maximum
`Analysis.rpow_mul_exp_neg_rpow_le` spent on *half* the exponent, leaving the other half as decay.

This is the form every polynomial factor below is absorbed with: the answer keeps a genuine Gevrey
factor at half the rate, rather than degenerating to a bare constant. -/
theorem rpow_mul_exp_neg_two_mul_rpow_le {c s q : ℝ} (hc : 0 < c) (hs : 0 < s) (hq : 0 ≤ q)
    {x : ℝ} (hx : 0 ≤ x) :
    x ^ q * Real.exp (-(2 * c * x ^ s)) ≤ gevreyTailConst c s q * Real.exp (-(c * x ^ s)) := by
  have hsharp : x ^ q * Real.exp (-(c * x ^ s)) ≤ gevreyTailConst c s q :=
    Analysis.rpow_mul_exp_neg_rpow_le hq hc hs hx
  have hsplit : Real.exp (-(2 * c * x ^ s))
      = Real.exp (-(c * x ^ s)) * Real.exp (-(c * x ^ s)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsharp (Real.exp_pos _).le

/-- **`⟨x⟩^s ≤ 1 + ‖x‖` for `s ≤ 1`.**  Monotonicity of `r ↦ r^s` in the exponent at a base `≥ 1`,
then `√(1+‖x‖²) ≤ 1 + ‖x‖`.

It is what converts the equilibrium's *analytic* localization `e^{−λ₀‖η‖}` into a Gevrey-order one
`e^{−λ₀⟨η⟩^s}`, at the finite cost `e^{λ₀}`. -/
theorem jbr_rpow_le_one_add_norm {E : Type*} [SeminormedAddGroup E] {s : ℝ} (hs1 : s ≤ 1) (x : E) :
    jbr x ^ s ≤ 1 + ‖x‖ := by
  have h1 : (1 : ℝ) ≤ jbr x := one_le_jbr x
  have h2 : jbr x ^ s ≤ jbr x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hs1
  rw [Real.rpow_one] at h2
  refine h2.trans ?_
  have hn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hsq : (1 : ℝ) + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith
  calc jbr x = Real.sqrt (1 + ‖x‖ ^ 2) := rfl
    _ ≤ Real.sqrt ((1 + ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 + ‖x‖ := Real.sqrt_sq (by linarith)

/-- **The analytic-to-Gevrey conversion.**  `e^{−λ₀‖x‖} ≤ e^{λ₀}·e^{−λ₀⟨x⟩^s}` for `0 ≤ s ≤ 1`.

`ass:P10a-analytic` localizes the equilibrium at the *analytic* rate in `‖η‖`; every weight in this
development is a Gevrey bracket weight, and this is the (lossless up to a constant) bridge. -/
theorem exp_neg_mul_norm_le_exp_neg_mul_jbr_rpow {E : Type*} [SeminormedAddGroup E]
    {lam0 s : ℝ} (hlam0 : 0 ≤ lam0) (hs1 : s ≤ 1) (x : E) :
    Real.exp (-(lam0 * ‖x‖)) ≤ Real.exp lam0 * Real.exp (-(lam0 * jbr x ^ s)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := jbr_rpow_le_one_add_norm (E := E) hs1 x
  nlinarith

/-! ## Two comparisons of the joint bracket -/

/-- `|k| ≤ ⟨k,η⟩`. -/
theorem latticeNorm_le_mixedBracket (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeNorm k ≤ mixedBracket k eta :=
  (latticeNorm_le_latticeBracket k).trans (Background.latticeBracket_le_mixedBracket k eta)

/-- `‖η‖ ≤ ⟨k,η⟩`. -/
theorem norm_le_mixedBracket (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖eta‖ ≤ mixedBracket k eta :=
  (norm_le_jbr eta).trans (jbr_le_mixedBracket k eta)

/-- **The sheared point is controlled by the joint bracket, uniformly on the horizon**:
`‖η − t·k‖ ≤ (1+T)·⟨k,η⟩` for `t ∈ [0,T]`.

This is the only place the finiteness of the horizon enters the estimate, and it is what makes the
streaming symbol `i(η − tk)` a *polynomial* factor in the joint weight rather than an unbounded
one. -/
theorem norm_shift_le_mul_mixedBracket {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
      ≤ (1 + T) * mixedBracket k eta := by
  have h := norm_shift_le_of_mem_Icc ht k eta
  have h1 : ‖eta‖ ≤ mixedBracket k eta := norm_le_mixedBracket k eta
  have h2 : ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ = latticeNorm k := by
    have hs := norm_smul_latticeToEuclidean (d := d) 1 k
    simpa using hs
  have h3 : latticeNorm k ≤ mixedBracket k eta := latticeNorm_le_mixedBracket k eta
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  rw [h2] at h
  nlinarith [mixedBracket_pos k eta]

/-! ## The shear splitting of the Gevrey weight -/

/-- **The joint weight is subadditive along the shear.**

    ⟨k, η⟩^s ≤ ⟨ℓ, t·ℓ⟩^s + ⟨k−ℓ, η−t·ℓ⟩^s ,      `0 ≤ s ≤ 1`.

`mixedBracket_rpow_add_le` at the exact decomposition `(k,η) = (ℓ, tℓ) + (k−ℓ, η−tℓ)`.  It is the
single algebraic fact behind the whole module: the field factor is evaluated at the first leg and
the profile factor at the second, so their Gevrey weights multiply to at least the answer's. -/
theorem mixedBracket_rpow_le_shear_split {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ)
    (k l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ s
      ≤ mixedBracket l (t • latticeToEuclidean l) ^ s
        + mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s := by
  have h := mixedBracket_rpow_add_le (d := d) (n := d) hs0 hs1 l (k - l)
    (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
    (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
  have hk : l + (k - l) = k := by
    funext i
    simp
  have heta : (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
      + (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) = eta := by
    abel
  rwa [hk, heta] at h

/-- **The shear split at the background's single surviving mode `ℓ = k`.**

    ⟨k, η⟩^s ≤ ⟨k, t·k⟩^s + ⟨η − t·k⟩^s ,

the second leg being the *zero* lattice mode, where `mixedBracket_zero_left` identifies the mixed
bracket with the velocity bracket.  This is what lets the equilibrium's velocity-only localization
supply the whole `η`-decay of the background term. -/
theorem mixedBracket_rpow_le_line_split {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ s
      ≤ mixedBracket k (t • latticeToEuclidean k) ^ s
        + jbr (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ s := by
  have h := mixedBracket_rpow_le_shear_split hs0 hs1 t k k eta
  rwa [sub_self, mixedBracket_zero_left] at h

/-! ## The field factor, at Gevrey rate -/

/-- **`‖Ê[b](t,ℓ)_j‖ ≤ C_W·C_a·|ℓ|·e^{−λ⟨ℓ,tℓ⟩^s}`.**

The bare field coefficient is `−i ℓ_j Ŵ(ℓ) b(ℓ, t·ℓ)`: the symbol contributes `|ℓ_j| ≤ |ℓ|`, the
kernel contributes `C_W` (its decay exponent is nonpositive and `|ℓ| ≥ 1` off the origin), and the
datum contributes its Gevrey bound **at the on-line point** `(ℓ, t·ℓ)` — which is precisely the
first leg of the shear split.

At `ℓ = 0` the symbol vanishes, so no lower bound on `|ℓ|` is needed and the statement holds on the
full lattice. -/
theorem norm_bareFieldCoeff_le_of_gevrey {W : LatticeVec d → ℂ} {C_W gamma : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} {Ca lam s : ℝ} (hCa : 0 ≤ Ca)
    (hb : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖b k eta‖ ≤ Ca * Real.exp (-(lam * mixedBracket k eta ^ s)))
    (t : ℝ) (l : LatticeVec d) (j : Fin d) :
    ‖bareFieldCoeff W b t l j‖
      ≤ C_W * Ca * (latticeNorm l
          * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))) := by
  by_cases hl : l = 0
  · subst hl
    have hzero : bareFieldCoeff W b t (0 : LatticeVec d) = fun _ => (0 : ℂ) :=
      bareFieldCoeff_zero W b t
    rw [hzero]
    simp only [norm_zero]
    exact mul_nonneg (mul_nonneg hCW0 hCa)
      (mul_nonneg (latticeNorm_nonneg _) (Real.exp_pos _).le)
  · have hl1 : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
    have hl0 : (0 : ℝ) < latticeNorm l := lt_of_lt_of_le zero_lt_one hl1
    have hexp : latticeNorm l ^ (-(1 + gamma)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
    have hWl : ‖W l‖ ≤ C_W := by
      have h1 := hW l hl
      nlinarith
    have hcoord : |(l j : ℝ)| ≤ latticeNorm l := abs_coord_le_latticeNorm l j
    have hbl : ‖bareTrace b t l‖
        ≤ Ca * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)) :=
      hb l (t • latticeToEuclidean l)
    have hE : (0 : ℝ) ≤ Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)) :=
      (Real.exp_pos _).le
    rw [norm_bareFieldCoeff]
    calc |(l j : ℝ)| * ‖W l‖ * ‖bareTrace b t l‖
        ≤ latticeNorm l * C_W
            * (Ca * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))) := by
          refine mul_le_mul (mul_le_mul hcoord hWl (norm_nonneg _) (by linarith)) hbl
            (norm_nonneg _) ?_
          exact mul_nonneg (by linarith) hCW0
      _ = C_W * Ca * (latticeNorm l
            * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))) := by ring

/-! ## The two exponential bookkeeping steps -/

/-- **Half the exponent becomes the answer's decay, half pays for the internal-mode sum.**

    e^{−λ⟨ℓ,tℓ⟩^s}·e^{−λ⟨k−ℓ,η−tℓ⟩^s} ≤ e^{−(λ/2)⟨k,η⟩^s}·e^{−(λ/2)⟨ℓ⟩^s} .

The first factor of the right-hand side comes from the shear subadditivity
`mixedBracket_rpow_le_shear_split`, the second from discarding the outer leg and comparing the
on-line bracket with the lattice bracket (`latticeBracket_le_mixedBracket_onLine`).  Both halves of
the exponent are used exactly once, which is why the rate is halved and not quartered here. -/
theorem exp_mul_exp_le_shear_split {lam s : ℝ} (hlam : 0 ≤ lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (t : ℝ) (k l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
        * Real.exp (-(lam * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s))
      ≤ Real.exp (-(lam / 2 * mixedBracket k eta ^ s))
          * Real.exp (-(lam / 2 * latticeBracket l ^ s)) := by
  have hsplit := mixedBracket_rpow_le_shear_split (d := d) hs0.le hs1 t k l eta
  have hline : latticeBracket l ^ s ≤ mixedBracket l (t • latticeToEuclidean l) ^ s :=
    Real.rpow_le_rpow (latticeBracket_nonneg l) (latticeBracket_le_mixedBracket_onLine t l) hs0.le
  have hBnn : (0 : ℝ) ≤ mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s :=
    (Real.rpow_pos_of_pos (mixedBracket_pos _ _) s).le
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : lam / 2 * mixedBracket k eta ^ s
      ≤ lam / 2 * (mixedBracket l (t • latticeToEuclidean l) ^ s
          + mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s) :=
    mul_le_mul_of_nonneg_left hsplit (by linarith)
  have h2 : lam / 2 * latticeBracket l ^ s
      ≤ lam / 2 * mixedBracket l (t • latticeToEuclidean l) ^ s :=
    mul_le_mul_of_nonneg_left hline (by linarith)
  have h3 : (0 : ℝ) ≤ lam / 2 * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s := by
    have : (0 : ℝ) ≤ lam / 2 := by linarith
    exact mul_nonneg this hBnn
  linarith

/-- **The streaming symbol's polynomial factor, absorbed.**

    ‖η − t·k‖·e^{−(λ/2)⟨k,η⟩^s} ≤ (1+T)·K(λ/4, s, 1)·e^{−(λ/4)⟨k,η⟩^s}      for `t ∈ [0,T]`.

The shift bound `norm_shift_le_mul_mixedBracket` turns the factor into a first power of the joint
bracket, and `rpow_mul_exp_neg_two_mul_rpow_le` spends half of the remaining exponent on it.  This
is the step that takes the final rate from `λ/2` to `λ/4`. -/
theorem shift_mul_exp_le {lam s T t : ℝ} (hlam : 0 < lam) (hs0 : 0 < s)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
        * Real.exp (-(lam / 2 * mixedBracket k eta ^ s))
      ≤ (1 + T) * gevreyTailConst (lam / 4) s 1
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hMB : (0 : ℝ) < mixedBracket k eta := mixedBracket_pos k eta
  have hshift := norm_shift_le_mul_mixedBracket ht k eta
  have habs : mixedBracket k eta ^ (1 : ℝ)
        * Real.exp (-(2 * (lam / 4) * mixedBracket k eta ^ s))
      ≤ gevreyTailConst (lam / 4) s 1 * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) :=
    rpow_mul_exp_neg_two_mul_rpow_le (by linarith) hs0 zero_le_one hMB.le
  rw [Real.rpow_one] at habs
  have hrw : (2 : ℝ) * (lam / 4) = lam / 2 := by ring
  rw [hrw] at habs
  calc ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
          * Real.exp (-(lam / 2 * mixedBracket k eta ^ s))
      ≤ ((1 + T) * mixedBracket k eta) * Real.exp (-(lam / 2 * mixedBracket k eta ^ s)) :=
        mul_le_mul_of_nonneg_right hshift (Real.exp_pos _).le
    _ = (1 + T) * (mixedBracket k eta * Real.exp (-(lam / 2 * mixedBracket k eta ^ s))) := by ring
    _ ≤ (1 + T) * (gevreyTailConst (lam / 4) s 1
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s))) :=
        mul_le_mul_of_nonneg_left habs (by linarith)
    _ = (1 + T) * gevreyTailConst (lam / 4) s 1
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) := by ring

/-! ## The quadratic term -/

/-- **The internal-mode mass** `∑_ℓ |ℓ|·e^{−(λ/2)⟨ℓ⟩^s}`, the price of summing the shear.

The `|ℓ|` weight is the field symbol's `ℓ_j` factor; the summability of exactly this series is
`summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`, landed in `ProfileDeriv.lean` for the
*position* derivative of the reconstruction and reused here unchanged. -/
def shearGevreyMass (d : ℕ) (lam s : ℝ) : ℝ :=
  ∑' l : LatticeVec d, latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))

theorem shearGevreyMass_nonneg (d : ℕ) (lam s : ℝ) : 0 ≤ shearGevreyMass d lam s :=
  tsum_nonneg fun l => mul_nonneg (latticeNorm_nonneg l) (Real.exp_pos _).le

/-- The amplitude of the quadratic term's Gevrey bound. -/
def quadGevreyConst (d : ℕ) (C_W Ca lam s T : ℝ) : ℝ :=
  (d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1) * shearGevreyMass d lam s

/-- **The quadratic term, termwise.**  Each summand of the `α = 0` shear sum splits into an
`(k,η)`-factor carrying a genuine Gevrey decay at rate `λ/4` and an `ℓ`-factor which is exactly the
summand of `shearGevreyMass`.

The three inputs are `norm_bareFieldCoeff_le_of_gevrey` (field), `norm_dtSymbol_le_shift` with
`Nonlinear.dtSymbol_shift` (streaming symbol — shear-invariant, hence *constant* in `ℓ`), and the
datum's own Gevrey bound at the shifted point; `exp_mul_exp_le_shear_split` and `shift_mul_exp_le`
then do all the bookkeeping. -/
theorem norm_shearTerm_dtMul_gevrey_le {W : LatticeVec d → ℂ} {C_W gamma Ca lam s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖
      ≤ ((d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
            * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
          * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hK : (0 : ℝ) < gevreyTailConst (lam / 4) s 1 :=
    gevreyTailConst_pos (by linarith) hs0 zero_le_one
  have hsplit := exp_mul_exp_le_shear_split (d := d) hlam.le hs0 hs1 t k l eta
  have hshift := shift_mul_exp_le (d := d) hlam hs0 ht k eta
  -- the two factor bounds, per component
  have hfield := norm_bareFieldCoeff_le_of_gevrey (d := d) hgam hCW0 hW hCa hb t l
  have hterm : ∀ j : Fin d,
      ‖bareFieldCoeff W b t l j
          * dtMul t b j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ (C_W * Ca * Ca) * (((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) := by
    intro j
    have hdt : ‖dtMul t b j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
            * (Ca * Real.exp (-(lam
                * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s))) := by
      rw [dtMul_apply, Nonlinear.dtSymbol_shift, norm_mul]
      exact mul_le_mul (norm_dtSymbol_le_shift t k eta j)
        (hb (k - l) (eta - t • latticeToEuclidean l)) (norm_nonneg _) (norm_nonneg _)
    have hP1 : (0 : ℝ) ≤ C_W * Ca * (latticeNorm l
        * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))) :=
      le_trans (norm_nonneg _) (hfield j)
    have hmul : ‖bareFieldCoeff W b t l j
          * dtMul t b j (k - l) (eta - t • latticeToEuclidean l)‖
        ≤ (C_W * Ca * (latticeNorm l
              * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))))
            * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * (Ca * Real.exp (-(lam
                  * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))) := by
      rw [norm_mul]
      exact mul_le_mul (hfield j) hdt (norm_nonneg _) hP1
    refine hmul.trans ?_
    -- pure scalar rearrangement, then the two absorption steps
    have hstep : (latticeNorm l
            * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
          * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
            * Real.exp (-(lam
                * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))
        ≤ ((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
      calc (latticeNorm l
              * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * Real.exp (-(lam
                  * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))
          = latticeNorm l * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * (Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * Real.exp (-(lam
                    * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))) := by ring
        _ ≤ latticeNorm l * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * (Real.exp (-(lam / 2 * mixedBracket k eta ^ s))
                * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) := by
            gcongr
            exact latticeNorm_nonneg l
        _ = (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))
              * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
                * Real.exp (-(lam / 2 * mixedBracket k eta ^ s))) := by ring
        _ ≤ (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))
              * ((1 + T) * gevreyTailConst (lam / 4) s 1
                * Real.exp (-(lam / 4 * mixedBracket k eta ^ s))) := by
            refine mul_le_mul_of_nonneg_left hshift ?_
            exact mul_nonneg (latticeNorm_nonneg l) (Real.exp_pos _).le
        _ = ((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by ring
    have hCC : (0 : ℝ) ≤ C_W * Ca * Ca := by positivity
    calc (C_W * Ca * (latticeNorm l
            * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s))))
          * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
            * (Ca * Real.exp (-(lam
                * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s))))
        = (C_W * Ca * Ca) * ((latticeNorm l
              * Real.exp (-(lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              * Real.exp (-(lam
                  * mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ s)))) := by ring
      _ ≤ (C_W * Ca * Ca) * (((1 + T) * gevreyTailConst (lam / 4) s 1
              * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
            * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) :=
          mul_le_mul_of_nonneg_left hstep hCC
  calc ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖
      ≤ ∑ j : Fin d, ‖bareFieldCoeff W b t l j
          * dtMul t b j (k - l) (eta - t • latticeToEuclidean l)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (C_W * Ca * Ca) * (((1 + T) * gevreyTailConst (lam / 4) s 1
            * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
          * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
            * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)))
          * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring

/-- **The quadratic term of `eq:unreg-profile` at `α = 0`, in the joint Gevrey class.**

    ‖(𝓕[b]·𝒟ₜb)(k,η)‖ ≤ quadGevreyConst·e^{−(λ/4)⟨k,η⟩^s}       on `t ∈ [0,T]`.

The `tsum` over internal modes is dominated termwise by `norm_shearTerm_dtMul_gevrey_le`, whose
`ℓ`-factor sums to `shearGevreyMass`; the `(k,η)`-factor is a constant of the summation and comes
out by `tsum_mul_left`. -/
theorem norm_shearDot_dtMul_gevrey_le {W : LatticeVec d → ℂ} {C_W gamma Ca lam s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta‖
      ≤ quadGevreyConst d C_W Ca lam s T * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hK : (0 : ℝ) < gevreyTailConst (lam / 4) s 1 :=
    gevreyTailConst_pos (by linarith) hs0 zero_le_one
  set A : ℝ := (d : ℝ) * (C_W * Ca ^ 2) * ((1 + T) * gevreyTailConst (lam / 4) s 1)
      * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) with hA
  have hmaj : ∀ l : LatticeVec d,
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖
        ≤ A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := fun l =>
    norm_shearTerm_dtMul_gevrey_le hgam hCW0 hW hCa hlam hs0 hs1 hb ht k eta l
  have hbase : Summable (fun l : LatticeVec d =>
      latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) := by
    have := summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d)
      (c := lam / 2) (s := s) (by linarith) hs0
    exact this
  have hsumM : Summable (fun l : LatticeVec d =>
      A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s)))) := hbase.mul_left A
  have hsumN : Summable (fun l : LatticeVec d =>
      ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖) :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hmaj hsumM
  calc ‖shearDot t (bareFieldCoeff W b t) (dtMul t b) k eta‖
      = ‖∑' l : LatticeVec d, shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖ := rfl
    _ ≤ ∑' l : LatticeVec d, ‖shearTerm t (bareFieldCoeff W b t) (dtMul t b) k eta l‖ :=
        norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' l : LatticeVec d,
          A * (latticeNorm l * Real.exp (-(lam / 2 * latticeBracket l ^ s))) :=
        hsumN.tsum_le_tsum hmaj hsumM
    _ = A * shearGevreyMass d lam s := by rw [tsum_mul_left, shearGevreyMass]
    _ = quadGevreyConst d C_W Ca lam s T
          * Real.exp (-(lam / 4 * mixedBracket k eta ^ s)) := by
        rw [hA, quadGevreyConst]
        ring

/-! ## The background term -/

/-- **The two rates combine at their minimum.**

    e^{−λ⟨k,tk⟩^s}·e^{−λ₀⟨η−tk⟩^s} ≤ e^{−min(λ,λ₀)·⟨k,η⟩^s} .

The profile's Gevrey rate `λ` sits on the on-line leg and the equilibrium's rate `λ₀` on the zero
mode leg; `mixedBracket_rpow_le_line_split` recombines them.  The minimum is genuinely needed: the
two constants are independent data (`lam P T` and `EquilibriumClass.lam0`). -/
theorem exp_mul_exp_le_line_split {lam lam0 s : ℝ} (hlam : 0 ≤ lam) (hlam0 : 0 ≤ lam0)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (t : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))
        * Real.exp (-(lam0
            * jbr (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ s))
      ≤ Real.exp (-(min lam lam0 * mixedBracket k eta ^ s)) := by
  have hnu : (0 : ℝ) ≤ min lam lam0 := le_min hlam hlam0
  have hsplit := mixedBracket_rpow_le_line_split (d := d) hs0.le hs1 t k eta
  have hA : (0 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) ^ s :=
    (Real.rpow_pos_of_pos (mixedBracket_pos _ _) s).le
  have hC : (0 : ℝ) ≤ jbr (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ s :=
    (Real.rpow_pos_of_pos (jbr_pos _) s).le
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : min lam lam0 * mixedBracket k (t • latticeToEuclidean k) ^ s
      ≤ lam * mixedBracket k (t • latticeToEuclidean k) ^ s :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hA
  have h2 : min lam lam0
        * jbr (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ s
      ≤ lam0 * jbr (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ s :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hC
  have h3 : min lam lam0 * mixedBracket k eta ^ s
      ≤ min lam lam0 * (mixedBracket k (t • latticeToEuclidean k) ^ s
          + jbr (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ s) :=
    mul_le_mul_of_nonneg_left hsplit hnu
  nlinarith

/-- **The background's quadratic polynomial factor, absorbed.**

    |k|·‖η−t·k‖·e^{−ν⟨k,η⟩^s} ≤ (1+T)·K(ν/2, s, 2)·e^{−(ν/2)⟨k,η⟩^s} .

Two powers of the joint bracket — one from the field symbol's `k_j`, one from the equilibrium
gradient's `η_j` at the shifted point — against half the exponent. -/
theorem latticeNorm_mul_shift_mul_exp_le {nu s T t : ℝ} (hnu : 0 < nu) (hs0 : 0 < s)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeNorm k * ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
        * Real.exp (-(nu * mixedBracket k eta ^ s))
      ≤ (1 + T) * gevreyTailConst (nu / 2) s 2
          * Real.exp (-(nu / 2 * mixedBracket k eta ^ s)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hMB : (0 : ℝ) < mixedBracket k eta := mixedBracket_pos k eta
  have h1 : latticeNorm k ≤ mixedBracket k eta := latticeNorm_le_mixedBracket k eta
  have h2 : ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
      ≤ (1 + T) * mixedBracket k eta := norm_shift_le_mul_mixedBracket ht k eta
  have hprod : latticeNorm k * ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
      ≤ (1 + T) * (mixedBracket k eta * mixedBracket k eta) := by
    have := mul_le_mul h1 h2 (norm_nonneg _) hMB.le
    nlinarith
  have hpow : mixedBracket k eta ^ (2 : ℝ) = mixedBracket k eta * mixedBracket k eta := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have habs : mixedBracket k eta ^ (2 : ℝ)
        * Real.exp (-(2 * (nu / 2) * mixedBracket k eta ^ s))
      ≤ gevreyTailConst (nu / 2) s 2 * Real.exp (-(nu / 2 * mixedBracket k eta ^ s)) :=
    rpow_mul_exp_neg_two_mul_rpow_le (by linarith) hs0 (by norm_num) hMB.le
  rw [hpow, show (2 : ℝ) * (nu / 2) = nu by ring] at habs
  calc latticeNorm k * ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
          * Real.exp (-(nu * mixedBracket k eta ^ s))
      ≤ ((1 + T) * (mixedBracket k eta * mixedBracket k eta))
          * Real.exp (-(nu * mixedBracket k eta ^ s)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = (1 + T) * ((mixedBracket k eta * mixedBracket k eta)
          * Real.exp (-(nu * mixedBracket k eta ^ s))) := by ring
    _ ≤ (1 + T) * (gevreyTailConst (nu / 2) s 2
          * Real.exp (-(nu / 2 * mixedBracket k eta ^ s))) :=
        mul_le_mul_of_nonneg_left habs (by linarith)
    _ = (1 + T) * gevreyTailConst (nu / 2) s 2
          * Real.exp (-(nu / 2 * mixedBracket k eta ^ s)) := by ring

/-- **The equilibrium's velocity gradient, at the analytic rate.**  `(∇_vf̂⁰)₀` at the zero mode is
`i·ζ_j·f̂⁰(ζ)` (`gradVCoeff_zero_apply`: the `α_j` remainder dies at `α = 0`), so it inherits
`ass:P10a-analytic` with one polynomial factor. -/
theorem norm_gradVCoeff_zero_le_of_decay {f0 : (Fin d → ℕ) → MixedCoeffField d d} {C_f0 lam0 : ℝ}
    (hdec : ∀ xi : EuclideanSpace ℝ (Fin d), ‖f0 0 0 xi‖ ≤ C_f0 * Real.exp (-(lam0 * ‖xi‖)))
    (j : Fin d) (zeta : EuclideanSpace ℝ (Fin d)) :
    ‖gradVCoeff f0 0 j 0 zeta‖ ≤ ‖zeta‖ * (C_f0 * Real.exp (-(lam0 * ‖zeta‖))) := by
  rw [gradVCoeff_zero_apply, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_coord_le_norm zeta j) (hdec zeta) (norm_nonneg _) (norm_nonneg _)

/-- The rate of the background term's Gevrey bound: half the smaller of the profile's and the
equilibrium's rates. -/
def bgGevreyRate (lam lam0 : ℝ) : ℝ := min lam lam0 / 2

/-- The amplitude of the background term's Gevrey bound. -/
def bgGevreyConst (d : ℕ) (C_W Ca C_f0 lam lam0 s T : ℝ) : ℝ :=
  (d : ℝ) * (C_W * Ca * C_f0) * Real.exp lam0
    * ((1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2)

/-- **The background term of `eq:unreg-profile` at `α = 0`, in the joint Gevrey class.**

    ‖(𝓕[b]·(∇_vf̂⁰)₀)(k,η)‖ ≤ bgGevreyConst·e^{−(min(λ,λ₀)/2)⟨k,η⟩^s}      on `t ∈ [0,T]`.

There is **no** `tsum` here: the equilibrium is spatially homogeneous, so
`shearDot_gradVCoeff_of_homogeneous` collapses the internal sum onto its single term `ℓ = k`.  The
whole `η`-decay therefore comes from the equilibrium's own analytic localization, evaluated at the
*moving* point `η − t·k`; that is what `mixedBracket_rpow_le_line_split` converts into decay in the
joint weight. -/
theorem norm_shearDot_gradVCoeff_gevrey_le {W : LatticeVec d → ℂ}
    {C_W gamma Ca C_f0 lam lam0 s T t : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      ‖b m xi‖ ≤ Ca * Real.exp (-(lam * mixedBracket m xi ^ s)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d), f0 alpha m xi = 0)
    (hlam0 : 0 < lam0)
    (hf0dec : ∀ xi : EuclideanSpace ℝ (Fin d), ‖f0 0 0 xi‖ ≤ C_f0 * Real.exp (-(lam0 * ‖xi‖)))
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 0) k eta‖
      ≤ bgGevreyConst d C_W Ca C_f0 lam lam0 s T
          * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have hCf0 : (0 : ℝ) ≤ C_f0 := by
    have h := hf0dec 0
    have hpos : (0 : ℝ) < Real.exp (-(lam0 * ‖(0 : EuclideanSpace ℝ (Fin d))‖)) := Real.exp_pos _
    nlinarith [norm_nonneg (f0 0 0 (0 : EuclideanSpace ℝ (Fin d)))]
  have hnu : (0 : ℝ) < min lam lam0 := lt_min hlam hlam0
  set zeta : EuclideanSpace ℝ (Fin d) :=
    eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)) with hzeta
  have hfield := norm_bareFieldCoeff_le_of_gevrey (d := d) hgam hCW0 hW hCa hb t k
  have hterm : ∀ j : Fin d,
      ‖bareFieldCoeff W b t k j * gradVCoeff f0 0 j 0 zeta‖
        ≤ (C_W * Ca * C_f0) * (Real.exp lam0
            * ((1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2
              * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s)))) := by
    intro j
    have hg := norm_gradVCoeff_zero_le_of_decay (d := d) hf0dec j zeta
    have hP1 : (0 : ℝ) ≤ C_W * Ca * (latticeNorm k
        * Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))) :=
      le_trans (norm_nonneg _) (hfield j)
    have hmul : ‖bareFieldCoeff W b t k j * gradVCoeff f0 0 j 0 zeta‖
        ≤ (C_W * Ca * (latticeNorm k
              * Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))))
            * (‖zeta‖ * (C_f0 * Real.exp (-(lam0 * ‖zeta‖)))) := by
      rw [norm_mul]
      exact mul_le_mul (hfield j) hg (norm_nonneg _) hP1
    refine hmul.trans ?_
    -- convert the analytic decay to a Gevrey one, then combine the two rates
    have hconv : Real.exp (-(lam0 * ‖zeta‖))
        ≤ Real.exp lam0 * Real.exp (-(lam0 * jbr zeta ^ s)) :=
      exp_neg_mul_norm_le_exp_neg_mul_jbr_rpow hlam0.le hs1 zeta
    have hcomb : Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))
          * Real.exp (-(lam0 * jbr zeta ^ s))
        ≤ Real.exp (-(min lam lam0 * mixedBracket k eta ^ s)) := by
      rw [hzeta]
      exact exp_mul_exp_le_line_split hlam.le hlam0.le hs0 hs1 t k eta
    have habs : latticeNorm k * ‖zeta‖ * Real.exp (-(min lam lam0 * mixedBracket k eta ^ s))
        ≤ (1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2
            * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
      rw [hzeta, bgGevreyRate]
      exact latticeNorm_mul_shift_mul_exp_le hnu hs0 ht k eta
    have hstep : (latticeNorm k
            * Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s)))
          * (‖zeta‖ * Real.exp (-(lam0 * ‖zeta‖)))
        ≤ Real.exp lam0 * ((1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2
            * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s))) := by
      calc (latticeNorm k
              * Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s)))
            * (‖zeta‖ * Real.exp (-(lam0 * ‖zeta‖)))
          = (latticeNorm k * ‖zeta‖)
              * (Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))
                * Real.exp (-(lam0 * ‖zeta‖))) := by ring
        _ ≤ (latticeNorm k * ‖zeta‖)
              * (Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))
                * (Real.exp lam0 * Real.exp (-(lam0 * jbr zeta ^ s)))) := by
            gcongr
            exact mul_nonneg (latticeNorm_nonneg k) (norm_nonneg _)
        _ = Real.exp lam0 * ((latticeNorm k * ‖zeta‖)
              * (Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))
                * Real.exp (-(lam0 * jbr zeta ^ s)))) := by ring
        _ ≤ Real.exp lam0 * ((latticeNorm k * ‖zeta‖)
              * Real.exp (-(min lam lam0 * mixedBracket k eta ^ s))) := by
            gcongr
            exact mul_nonneg (latticeNorm_nonneg k) (norm_nonneg _)
        _ ≤ Real.exp lam0 * ((1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2
              * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s))) := by
            exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    have hCC : (0 : ℝ) ≤ C_W * Ca * C_f0 := by positivity
    have hEq : (C_W * Ca * (latticeNorm k
            * Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s))))
          * (‖zeta‖ * (C_f0 * Real.exp (-(lam0 * ‖zeta‖))))
        = (C_W * Ca * C_f0) * ((latticeNorm k
              * Real.exp (-(lam * mixedBracket k (t • latticeToEuclidean k) ^ s)))
            * (‖zeta‖ * Real.exp (-(lam0 * ‖zeta‖)))) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hstep hCC
  rw [shearDot_gradVCoeff_of_homogeneous hf0hom t (bareFieldCoeff W b t) 0 k eta]
  calc ‖∑ j : Fin d, bareFieldCoeff W b t k j * gradVCoeff f0 0 j 0 zeta‖
      ≤ ∑ j : Fin d, ‖bareFieldCoeff W b t k j * gradVCoeff f0 0 j 0 zeta‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (C_W * Ca * C_f0) * (Real.exp lam0
          * ((1 + T) * gevreyTailConst (bgGevreyRate lam lam0) s 2
            * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s)))) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = bgGevreyConst d C_W Ca C_f0 lam lam0 s T
          * Real.exp (-(bgGevreyRate lam lam0 * mixedBracket k eta ^ s)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, bgGevreyConst]
        ring

end

end Limit

end LandauDamping
