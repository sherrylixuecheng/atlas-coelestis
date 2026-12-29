import Coelestis.Elasticity.EshelbyKelvinExteriorVolume
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# EA-14 · Exterior Navier equilibrium of the Kelvin volume displacement

The exact eigenstress-contracted Kelvin dipole volume field of an ellipsoidal
inclusion satisfies the homogeneous isotropic Navier equation outside the
closed ellipsoid. The Kelvin point-force equation is differentiated away
from the pole and then integrated on the compact source. See Kelvin
(DOI 10.1017/CBO9780511996009.038) and Eshelby (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private abbrev S : Set X := {0}ᶜ
private noncomputable abbrev D := kelvinPartial
private noncomputable abbrev V := eshelbyScalarVolumeIntegral

private theorem open_punctured : IsOpen S := isClosed_singleton.isOpen_compl

private theorem line_hasDerivAt (x : X) (i : Fin 3) :
    HasDerivAt (kelvinTranslate x i) (Pi.single i (1 : ℝ)) 0 := by
  have hEq : kelvinTranslate x i = fun t : ℝ => x + t • Pi.single i (1 : ℝ) := by
    funext t j
    simp [kelvinTranslate, Pi.single_apply, smul_eq_mul]
  rw [hEq]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : X)).const_add x

private theorem line_partial {f : X → ℝ} {x : X} (h : DifferentiableAt ℝ f x)
    (i : Fin 3) :
    HasDerivAt (fun t => f (kelvinTranslate x i t)) (D f i x) 0 := by
  have h0 : kelvinTranslate x i 0 = x := by funext l; simp [kelvinTranslate]
  have hD := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt x i) h0.symm
  have hd : deriv (fun t => f (kelvinTranslate x i t)) 0 =
      fderiv ℝ f x (Pi.single i 1) := hD.deriv
  rw [show D f i x = fderiv ℝ f x (Pi.single i 1) from hd]
  exact hD

private theorem partial_eq_fderiv {f : X → ℝ} {x : X} (h : DifferentiableAt ℝ f x)
    (i : Fin 3) : D f i x = fderiv ℝ f x (Pi.single i 1) := by
  have h0 : kelvinTranslate x i 0 = x := by funext l; simp [kelvinTranslate]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt x i) h0.symm).deriv

private theorem diff_at {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {x : X} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private theorem partial_comm {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (i j : Fin 3) : EqOn (D (D f i) j) (D (D f j) i) U := by
  let b (k : Fin 3) : X := Pi.single k 1
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2
  have hEval (k : Fin 3) : EqOn (D f k) (fun y => fderiv ℝ f y (b k)) U :=
    fun _ hy => partial_eq_fderiv (diff_at hU hf hy) k
  intro x hx
  have hF' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hIter (l k : Fin 3) : D (D f l) k x = fderiv ℝ (fderiv ℝ f) x (b k) (b l) := by
    calc
      D (D f l) k x = D (fun y => fderiv ℝ f y (b l)) k x :=
        eshelby_partial_eqOn hU (hEval l) k hx
      _ = fderiv ℝ (fun y => fderiv ℝ f y (b l)) x (b k) :=
        partial_eq_fderiv (hF'.clm_apply (differentiableAt_const (b l))) k
      _ = fderiv ℝ (fderiv ℝ f) x (b k) (b l) := by
        rw [fderiv_clm_apply hF' (differentiableAt_const (b l))]
        simp
  rw [hIter, hIter]
  exact (hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) (b j) (b i)

private theorem partial_rotate {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (i j k : Fin 3) : EqOn (D (D (D f k) j) i) (D (D (D f j) i) k) U := by
  have hMid := eshelby_partial_eqOn hU (partial_comm hU hf k j) i
  exact hMid.trans (partial_comm hU (eshelby_kelvin_partial_contDiffOn hU hf j) k i)

private theorem partial_sum {U : Set X} (hU : IsOpen U) {J : Type*} [Fintype J]
    (f : J → X → ℝ) (hf : ∀ l, ContDiffOn ℝ ∞ (f l) U) (k : Fin 3)
    {x : X} (hx : x ∈ U) : D (fun y => ∑ l, f l y) k x = ∑ l, D (f l) k x :=
  (HasDerivAt.fun_sum fun l _ => line_partial (diff_at hU (hf l) hx) k).deriv

private theorem partial_add_mul {U : Set X} (hU : IsOpen U)
    {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (c : ℝ) (k : Fin 3) {x : X} (hx : x ∈ U) :
    D (fun y => c * f y + g y) k x = c * D f k x + D g k x :=
  (((line_partial (diff_at hU hf hx) k).const_mul c).add
    (line_partial (diff_at hU hg hx) k)).deriv

private noncomputable def navier (ν : ℝ) (u : Fin 3 → X → ℝ) (i : Fin 3) (x : X) : ℝ :=
  (1 - 2 * ν) * (∑ j, D (D (u i) j) j x) + ∑ j, D (D (u j) j) i x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem navier_partial {U : Set X} (hU : IsOpen U)
    (ν : ℝ) (u : Fin 3 → X → ℝ) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) U) (i k : Fin 3)
    (x : X) (hx : x ∈ U) :
    navier ν (fun j => D (u j) k) i x = D (navier ν u i) k x := by
  let A (j : Fin 3) := D (D (u i) j) j
  let B (j : Fin 3) := D (D (u j) j) i
  let SA (y : X) := ∑ j, A j y
  let SB (y : X) := ∑ j, B j y
  have hA (j : Fin 3) : ContDiffOn ℝ ∞ (A j) U :=
    eshelby_kelvin_partial_contDiffOn hU (eshelby_kelvin_partial_contDiffOn hU (hu i) j) j
  have hB (j : Fin 3) : ContDiffOn ℝ ∞ (B j) U :=
    eshelby_kelvin_partial_contDiffOn hU (eshelby_kelvin_partial_contDiffOn hU (hu j) j) i
  have hSA : ContDiffOn ℝ ∞ SA U := ContDiffOn.sum fun j _ => hA j
  have hSB : ContDiffOn ℝ ∞ SB U := ContDiffOn.sum fun j _ => hB j
  have hL : (∑ j, D (D (D (u i) k) j) j x) = D SA k x := by
    calc
      _ = ∑ j, D (A j) k x :=
        Finset.sum_congr rfl fun j _ => partial_rotate hU (hu i) j j k hx
      _ = _ := (partial_sum hU A hA k hx).symm
  have hR : (∑ j, D (D (D (u j) k) j) i x) = D SB k x := by
    calc
      _ = ∑ j, D (B j) k x :=
        Finset.sum_congr rfl fun j _ => partial_rotate hU (hu j) i j k hx
      _ = _ := (partial_sum hU B hB k hx).symm
  calc
    navier ν (fun j => D (u j) k) i x = (1 - 2 * ν) * D SA k x + D SB k x :=
      congrArg₂ (fun l r : ℝ => (1 - 2 * ν) * l + r) hL hR
    _ = D (navier ν u i) k x :=
      (partial_add_mul hU hSA hSB (1 - 2 * ν) k hx).symm

private theorem navier_point_force (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    EqOn (navier ν (fun r z => kelvinDisplacement μ ν F z r) i) 0 S := by
  intro x hx
  have hx' : x ≠ 0 := hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hn
    exact hx' (funext hn)
  have hp : 0 < ∑ j, x j ^ 2 := (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (fun l _ => sq_nonneg (x l)) (Finset.mem_univ j))
  exact kelvin_off_pole_navier μ ν F x hp i

private theorem shift_ne_zero {K : Set Position} {x : X} (hx : (toLp 2 x : Position) ∉ K)
    {y : Position} (hy : y ∈ K) : x - ofLp y ≠ 0 := by
  intro h
  exact hx (by rwa [sub_eq_zero.mp h, toLp_ofLp])

private theorem volume_second (K : Set Position) (hK : IsCompact K)
    (f : X → ℝ) (hf : ContDiffOn ℝ ∞ f S) (i j : Fin 3)
    {x : X} (hx : (toLp 2 x : Position) ∉ K) :
    D (D (V K f) j) i x = V K (D (D f j) i) x := by
  let U : Set X := {z | (toLp 2 z : Position) ∉ K}
  have hU : IsOpen U := hK.isClosed.isOpen_compl.preimage (PiLp.continuous_toLp 2 _)
  have hEq : EqOn (D (V K f) j) (V K (D f j)) U :=
    fun z hz => eshelby_compact_volume_partial_off_source K hK f hf z hz j
  exact (eshelby_partial_eqOn hU hEq i hx).trans
    (eshelby_compact_volume_partial_off_source K hK _ (eshelby_kelvin_partial_contDiffOn open_punctured hf j) x hx i)

private theorem volume_integrable (K : Set Position) (hK : IsCompact K)
    {x : X} (hx : (toLp 2 x : Position) ∉ K) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f S) :
    IntegrableOn (fun y : Position => f (x - ofLp y)) K := by
  let e : Position ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hMap : MapsTo (fun y : Position => x - e y) K S :=
    fun y hy => shift_ne_zero hx hy
  exact (hf.continuousOn.comp (continuous_const.sub e.continuous).continuousOn hMap).integrableOn_compact hK

private theorem volume_navier (K : Set Position) (hK : IsCompact K)
    (ν : ℝ) (f : Fin 3 → X → ℝ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) S)
    (i : Fin 3) {x : X} (hx : (toLp 2 x : Position) ∉ K) :
    navier ν (fun j => V K (f j)) i x = V K (navier ν f i) x := by
  let A (j : Fin 3) := D (D (f i) j) j
  let B (j : Fin 3) := D (D (f j) j) i
  have hA (j : Fin 3) : IntegrableOn (fun y : Position => A j (x - ofLp y)) K :=
    volume_integrable K hK hx
      (eshelby_kelvin_partial_contDiffOn open_punctured (eshelby_kelvin_partial_contDiffOn open_punctured (hf i) j) j)
  have hB (j : Fin 3) : IntegrableOn (fun y : Position => B j (x - ofLp y)) K :=
    volume_integrable K hK hx
      (eshelby_kelvin_partial_contDiffOn open_punctured (eshelby_kelvin_partial_contDiffOn open_punctured (hf j) j) i)
  have hSumA : IntegrableOn (fun y : Position => ∑ j, A j (x - ofLp y)) K :=
    integrable_finsetSum Finset.univ (fun j _ => hA j)
  have hSumB : IntegrableOn (fun y : Position => ∑ j, B j (x - ofLp y)) K :=
    integrable_finsetSum Finset.univ (fun j _ => hB j)
  unfold navier
  simp_rw [volume_second K hK _ (hf _) _ _ hx]
  change (1 - 2 * ν) * (∑ j, V K (A j) x) + (∑ j, V K (B j) x) =
    ∫ y in K, (1 - 2 * ν) * (∑ j, A j (x - ofLp y)) + (∑ j, B j (x - ofLp y))
  rw [integral_add (hSumA.const_mul _) hSumB, integral_const_mul,
    integral_finsetSum _ (fun j _ => hA j), integral_finsetSum _ (fun j _ => hB j)]
  rfl

private theorem navier_dipole (μ ν : ℝ) (F : Fin 3 → ℝ) (i k : Fin 3) :
    EqOn (navier ν (fun r => D (fun z => kelvinDisplacement μ ν F z r) k) i) 0 S := by
  intro x hx
  exact (navier_partial open_punctured ν _ (fun r => eshelby_kelvin_kernel_smooth μ ν F r) i k x hx).trans
    ((eshelby_partial_eqOn open_punctured (navier_point_force μ ν F i) k hx).trans
      (deriv_const (0 : ℝ) (0 : ℝ)))

private theorem partial_weighted_sum {U : Set X} (hU : IsOpen U) {J : Type*} [Fintype J]
    (f : J → X → ℝ) (hf : ∀ l, ContDiffOn ℝ ∞ (f l) U) (c : J → ℝ) (k : Fin 3) :
    EqOn (D (fun y => ∑ l, c l * f l y) k) (fun y => ∑ l, c l * D (f l) k y) U := by
  intro x hx
  exact (HasDerivAt.fun_sum fun l _ => (line_partial (diff_at hU (hf l) hx) k).const_mul (c l)).deriv

private theorem navier_weighted_sum {U : Set X} (hU : IsOpen U) {J : Type*} [Fintype J]
    (ν : ℝ) (f : J → Fin 3 → X → ℝ) (hf : ∀ l r, ContDiffOn ℝ ∞ (f l r) U)
    (c : J → ℝ) (i : Fin 3) (x : X) (hx : x ∈ U) :
    navier ν (fun r y => ∑ l, c l * f l r y) i x = ∑ l, c l * navier ν (f l) i x := by
  have hD (r j k : Fin 3) :
      D (D (fun y => ∑ l, c l * f l r y) j) k x = ∑ l, c l * D (D (f l r) j) k x :=
    (eshelby_partial_eqOn hU (partial_weighted_sum hU (fun l => f l r) (fun l => hf l r) c j) k hx).trans
      (partial_weighted_sum hU (fun l => D (f l r) j)
        (fun l => eshelby_kelvin_partial_contDiffOn hU (hf l r) j) c k hx)
  unfold navier
  simp_rw [hD]
  rw [Finset.sum_comm (f := fun j l => c l * D (D (f l i) j) j x),
    Finset.sum_comm (f := fun j l => c l * D (D (f l j) j) i x)]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- In the open exterior, the actual Kelvin volume displacement satisfies the Lamé Navier equation. -/
theorem eshelby_ellipsoid_kelvin_volume_navier_exterior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : 1 < eshelbyConfocalLevel a x 0)
    (i : Fin 3) :
    μ * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j) j x) +
    (lam + μ) * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) j) j) i x) = 0 := by
  let K := eshelbyEllipsoidRegion a
  let G (p : Fin 3 × Fin 3) (r : Fin 3) := D (fun z => kelvinDisplacement μ ν (Pi.single p.1 1) z r) p.2
  let c (p : Fin 3 × Fin 3) := -eshelbyIsotropicEigenstress lam μ E p.1 p.2
  let f (r : Fin 3) (z : X) := ∑ p, c p * G p r z
  let u (r : Fin 3) (z : X) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 z) r
  have hu : u = fun r => V K (f r) := by
    funext r z
    simp only [u, V, eshelbyScalarVolumeIntegral, eshelbyEllipsoidKelvinVolumeDisplacement,
      f, G, c, Fintype.sum_prod_type, neg_mul, Finset.sum_neg_distrib, integral_neg,
      ofLp_sub, K]
  have hG (p : Fin 3 × Fin 3) (r : Fin 3) : ContDiffOn ℝ ∞ (G p r) S :=
    eshelby_kelvin_partial_contDiffOn open_punctured (eshelby_kelvin_kernel_smooth μ ν _ r) p.2
  have hf (r : Fin 3) : ContDiffOn ℝ ∞ (f r) S :=
    ContDiffOn.sum fun p _ => contDiffOn_const.mul (hG p r)
  have hx' : (toLp 2 x : Position) ∉ K := by
    intro h
    change eshelbyConfocalLevel a x 0 ≤ 1 at h
    exact hx.not_ge h
  have hN : navier ν u i x = 0 := by
    rw [hu, volume_navier K (isCompact_eshelby_ellipsoid_region a ha) ν f hf i hx']
    unfold V eshelbyScalarVolumeIntegral
    calc
      (∫ y in K, navier ν f i (x - ofLp y)) = ∫ _ in K, (0 : ℝ) :=
        setIntegral_congr_fun (isCompact_eshelby_ellipsoid_region a ha).measurableSet fun y hy => by
          have hz : x - ofLp y ∈ S := shift_ne_zero hx' hy
          rw [show f = (fun r z => ∑ p, c p * G p r z) from rfl,
            navier_weighted_sum open_punctured ν G hG c i _ hz]
          exact Finset.sum_eq_zero fun p _ => by rw [navier_dipole μ ν (Pi.single p.1 1) i p.2 hz, Pi.zero_apply, mul_zero]
      _ = 0 := by simp
  have hc : μ = (lam + μ) * (1 - 2 * ν) := by linear_combination -hLam
  change μ * (∑ j, D (D (u i) j) j x) + (lam + μ) * (∑ j, D (D (u j) j) i x) = 0
  calc
    _ = ((lam + μ) * (1 - 2 * ν)) * (∑ j, D (D (u i) j) j x) +
        (lam + μ) * (∑ j, D (D (u j) j) i x) := congrArg
          (fun c => c * (∑ j, D (D (u i) j) j x) + (lam + μ) * (∑ j, D (D (u j) j) i x)) hc
    _ = (lam + μ) * navier ν u i x := by unfold navier; ring
    _ = 0 := by rw [hN, mul_zero]

end Coelestis.Elasticity
