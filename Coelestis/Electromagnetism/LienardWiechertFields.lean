import Coelestis.Electromagnetism.Larmor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Off-worldline Liénard–Wiechert electric and magnetic fields (EL-14)

In SI units, differentiate the existing retarded scalar and vector potentials to obtain
`E = −∇Φ − ∂ₜA` and `B = curl A` in Cartesian coordinates. The trajectory is uniformly
subluminal and differentiable, with acceleration at the retarded time of the observation
event. The observation lies off the worldline. The light-cone derivative yields the
inverse-square velocity field and inverse-distance acceleration field, and the curl gives
`B = n × E / c`. The formulas are pointwise and off the source.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000

open scoped NNReal InnerProductSpace Matrix

namespace Coelestis.Electromagnetism

/-- Cartesian cross product on three-dimensional Euclidean space. -/
def lwCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Magnetic field obtained from the Cartesian curl of the vector potential. -/
noncomputable def lwMagneticField (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let partA (i j : Fin 3) :=
    deriv (fun r : ℝ =>
      lwVectorField z (x + r • EuclideanSpace.single i (1 : ℝ)) c ε₀ q t j) 0
  WithLp.toLp 2 ![partA 1 2 - partA 2 1, partA 2 0 - partA 0 2,
    partA 0 1 - partA 1 0]

-- The retarded chain rule follows the directional calculation in LienardWiechertGauge.
private theorem lw_potential_directional_derivatives
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ t : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t))
    {Y : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ → ℝ} {r₀ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hY : HasDerivAt Y h r₀) (hT : HasDerivAt T θ r₀)
    (hY₀ : Y r₀ = x) (hT₀ : T r₀ = t) :
    let s := lwRetardedTime z x c t
    let w := x - z s
    let R := ‖w‖
    let n := R⁻¹ • w
    let v := deriv z s
    let a := deriv (deriv z) s
    let κ := 1 - ⟪n, v⟫_ℝ / c
    let D := R * κ
    let b := ⟪n, v⟫_ℝ - ‖v‖ ^ 2 / c + R * ⟪n, a⟫_ℝ / c
    let σ := (θ - ⟪n, h⟫_ℝ / c) / κ
    let δ := ⟪n - c⁻¹ • v, h⟫_ℝ - b * σ
    let C := q / (4 * Real.pi * ε₀)
    HasDerivAt (fun r => lwScalarField z (Y r) c ε₀ q (T r)) (-(C / D ^ 2) * δ) r₀ ∧
      ∀ i : Fin 3, HasDerivAt (fun r => lwVectorField z (Y r) c ε₀ q (T r) i)
        ((-(C / D ^ 2) * δ) / c ^ 2 * v i + (C / D) / c ^ 2 * (σ * a i)) r₀ := by
  let s := lwRetardedTime z x c t
  let w := x - z s
  let R := ‖w‖
  let n := R⁻¹ • w
  let v := deriv z s
  let a := deriv (deriv z) s
  let κ := 1 - ⟪n, v⟫_ℝ / c
  let D := R * κ
  let b := ⟪n, v⟫_ℝ - ‖v‖ ^ 2 / c + R * ⟪n, a⟫_ℝ / c
  let σ := (θ - ⟪n, h⟫_ℝ / c) / κ
  let δ := ⟪n - c⁻¹ • v, h⟫_ℝ - b * σ
  let C₀ := 4 * Real.pi * ε₀
  let C := q / C₀
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hn (u : EuclideanSpace ℝ (Fin 3)) : ⟪n, u⟫_ℝ = ⟪w, u⟫_ℝ / R := by
    change ⟪R⁻¹ • w, u⟫_ℝ = _
    rw [real_inner_smul_left, inv_mul_eq_div]
  have hw (u : EuclideanSpace ℝ (Fin 3)) : ⟪w, u⟫_ℝ = R * ⟪n, u⟫_ℝ := by
    rw [hn]
    field_simp [hR.ne']
  have hκraw : 1 - ⟪w, v⟫_ℝ / (c * R) = κ := by
    dsimp only [κ]
    rw [hn]
    field_simp [hR.ne', hc.ne']
  have hκ : 0 < κ := hκraw ▸ (lw_arrival_time_derivative z x hc hk hz (hd _) hx).2
  have hD := mul_pos hR hκ
  have hDval : ‖w‖ - ⟪w, v⟫_ℝ / c = D := by
    change R - ⟪w, v⟫_ℝ / c = R * (1 - ⟪n, v⟫_ℝ / c)
    rw [hw v]
    ring
  have hS := hasFDerivAt_lwRetardedTime z x hc hk hz (hd _) hx
  have hS₀ : lwRetardedTime z (Y r₀) c (T r₀) = s := by rw [hY₀, hT₀]
  have hSpath : HasDerivAt (fun r => lwRetardedTime z (Y r) c (T r)) σ r₀ := by
    have h1 := hS.comp_hasDerivAt_of_eq r₀ (HasDerivAt.prodMk hY hT) (by rw [hY₀, hT₀])
    refine h1.congr_deriv ?_
    change (1 - ⟪w, v⟫_ℝ / (c * R))⁻¹ * (θ - (c * R)⁻¹ * ⟪w, h⟫_ℝ) = σ
    rw [hκraw, inv_mul_eq_div, inv_mul_eq_div]
    change (θ - ⟪w, h⟫_ℝ / (c * R)) / κ = (θ - ⟪n, h⟫_ℝ / c) / κ
    rw [hn]
    field_simp [hR.ne', hc.ne', hκ.ne']
  have hz₁ : HasDerivAt z v (lwRetardedTime z (Y r₀) c (T r₀)) := by
    rw [hS₀]
    exact (hd s).hasDerivAt
  have hv₁ : HasDerivAt (deriv z) a (lwRetardedTime z (Y r₀) c (T r₀)) := by
    rw [hS₀]
    exact hd2.hasDerivAt
  let W (r : ℝ) := Y r - z (lwRetardedTime z (Y r) c (T r))
  let V (r : ℝ) := deriv z (lwRetardedTime z (Y r) c (T r))
  have hW₀ : W r₀ = w := by dsimp [W]; rw [hS₀, hY₀]
  have hV₀ : V r₀ = v := by dsimp [V]; rw [hS₀]
  have hW : HasDerivAt W (h - σ • v) r₀ := hY.sub (hz₁.scomp r₀ hSpath)
  have hV : HasDerivAt V (σ • a) r₀ := by
    have hVpath := hv₁.scomp r₀ hSpath
    exact hVpath
  have hNorm : HasDerivAt (fun r => ‖W r‖) (⟪w, h - σ • v⟫_ℝ / R) r₀ := by
    have hne : ‖W r₀‖ ^ 2 ≠ 0 := by rw [hW₀]; exact pow_ne_zero 2 hR.ne'
    have hsq := hW.norm_sq.sqrt hne
    have heq : (fun r => √(‖W r‖ ^ 2)) = fun r => ‖W r‖ :=
      funext fun r => Real.sqrt_sq (norm_nonneg _)
    rw [heq, hW₀, Real.sqrt_sq (norm_nonneg _)] at hsq
    convert hsq using 1
    field_simp [show ‖w‖ ≠ 0 from hR.ne']
    ring
  let denom (r : ℝ) := ‖W r‖ - ⟪W r, V r⟫_ℝ / c
  have hDenom₀ : denom r₀ = D := by dsimp [denom]; rw [hW₀, hV₀]; exact hDval
  have hDenom : HasDerivAt denom δ r₀ := by
    have hInner := hW.inner ℝ hV
    convert hNorm.sub (hInner.div_const c) using 1
    rw [hW₀, hV₀]
    dsimp only [δ, b]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm h v]
    rw [hw h, hw v, hw a]
    field_simp [hR.ne', hc.ne']
    ring
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hDenomNe : C₀ * denom r₀ ≠ 0 := by rw [hDenom₀]; exact (mul_pos hC₀ hD).ne'
  have hΦ₀ : lwScalarField z (Y r₀) c ε₀ q (T r₀) = C / D := by
    change q / (C₀ * denom r₀) = C / D
    rw [hDenom₀]
    dsimp [C]
    field_simp [hC₀.ne', hD.ne']
  have hΦ : HasDerivAt (fun r => lwScalarField z (Y r) c ε₀ q (T r))
      (-(C / D ^ 2) * δ) r₀ := by
    have hφ := HasDerivAt.fun_div (hasDerivAt_const r₀ q) (hDenom.const_mul C₀) hDenomNe
    convert hφ using 1
    · rfl
    · rw [hDenom₀]
      dsimp [C]
      field_simp [hC₀.ne', hD.ne']
      ring
  refine ⟨hΦ, fun i => ?_⟩
  have hVi : HasDerivAt (fun r => V r i) (σ * a i) r₀ := by
    have hProjection := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt r₀ hV
    simpa [Function.comp_def] using hProjection
  have hProduct := (hΦ.div_const (c ^ 2)).mul hVi
  have hRep : (fun r => lwVectorField z (Y r) c ε₀ q (T r) i) =
      fun r => lwScalarField z (Y r) c ε₀ q (T r) / c ^ 2 * V r i := by
    funext r
    simp [lwVectorField, V, smul_eq_mul]
  rw [hRep]
  convert hProduct using 1
  rw [hΦ₀, hV₀]

private theorem lw_inner_eq_dot (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem lw_triple_cross (n d a : EuclideanSpace ℝ (Fin 3)) :
    lwCross n (lwCross d a) = ⟪n, a⟫_ℝ • d - ⟪n, d⟫_ℝ • a := by
  rw [lw_inner_eq_dot, lw_inner_eq_dot, dotProduct_comm n.ofLp d.ofLp]
  change WithLp.toLp 2 (n.ofLp ⨯₃ (d.ofLp ⨯₃ a.ofLp)) = _
  rw [cross_cross_eq_smul_sub_smul']
  rfl

private theorem lw_cross_sub_smul (n u v : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    lwCross n (α • u - β • v) = α • lwCross n u - β • lwCross n v := by
  change WithLp.toLp 2 (crossProduct n.ofLp (α • u.ofLp - β • v.ofLp)) = _
  rw [map_sub, map_smul, map_smul]
  rfl

/-- Off the worldline the differentiated potentials give the separated velocity and
acceleration fields, with the magnetic field obtained by crossing with the retarded
direction and dividing by the speed of light. -/
theorem lw_electric_magnetic_fields
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ t : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    let s := lwRetardedTime z x c t
    let w := x - z s
    let R := ‖w‖
    let n := R⁻¹ • w
    let v := deriv z s
    let a := deriv (deriv z) s
    let κ := 1 - ⟪n, v⟫_ℝ / c
    let d := n - c⁻¹ • v
    let C := q / (4 * Real.pi * ε₀)
    lwElectricField z x c ε₀ q t =
      (C * (1 - ‖v‖ ^ 2 / c ^ 2) / (κ ^ 3 * R ^ 2)) • d +
        (C / (c ^ 2 * κ ^ 3 * R)) • lwCross n (lwCross d a) ∧
      lwMagneticField z x c ε₀ q t = c⁻¹ • lwCross n (lwElectricField z x c ε₀ q t) := by
  let s := lwRetardedTime z x c t
  let w := x - z s
  let R := ‖w‖
  let n := R⁻¹ • w
  let v := deriv z s
  let a := deriv (deriv z) s
  let κ := 1 - ⟪n, v⟫_ℝ / c
  let d := n - c⁻¹ • v
  let C := q / (4 * Real.pi * ε₀)
  let D := R * κ
  let b := ⟪n, v⟫_ℝ - ‖v‖ ^ 2 / c + R * ⟪n, a⟫_ℝ / c
  let Q := C / D ^ 2
  let G := b / (c * κ)
  let L := 1 + G
  let J := C / (c ^ 2 * κ * D)
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hκraw : 1 - ⟪w, v⟫_ℝ / (c * R) = κ := by
    dsimp only [κ, n]
    rw [real_inner_smul_left]
    field_simp [hR.ne', hc.ne']
  have hκ : 0 < κ := hκraw ▸ (lw_arrival_time_derivative z x hc hk hz (hd _) hx).2
  have hD : 0 < D := mul_pos hR hκ
  let X (i : Fin 3) (r : ℝ) := x + r • EuclideanSpace.single i (1 : ℝ)
  let P (i : Fin 3) := deriv (fun r => lwScalarField z (X i r) c ε₀ q t) 0
  let A (i j : Fin 3) := deriv (fun r => lwVectorField z (X i r) c ε₀ q t j) 0
  let At (i : Fin 3) := deriv (fun τ => lwVectorField z x c ε₀ q τ i) t
  have hSpatial (i : Fin 3) :
      P i = -Q * (d i + G * n i) ∧
      ∀ j : Fin 3, A i j = -(Q / c ^ 2) * (d i + G * n i) * v j -
        (J / c) * n i * a j := by
    let e := EuclideanSpace.single i (1 : ℝ)
    have hX : HasDerivAt (X i) e 0 := by
      simpa [X, e] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
    have hX₀ : X i 0 = x := by simp [X]
    have h := lw_potential_directional_derivatives z x q hc hε₀ hk hz hd hd2 hx
      hX (hasDerivAt_const 0 t) hX₀ rfl
    have hσ : (0 - ⟪n, e⟫_ℝ / c) / κ = -n i / (c * κ) := by
      simp only [e, EuclideanSpace.inner_single_right, conj_trivial, one_mul, zero_sub]
      field_simp [hc.ne', hκ.ne'] <;> ring
    have hδ : ⟪d, e⟫_ℝ - b * ((0 - ⟪n, e⟫_ℝ / c) / κ) = d i + G * n i := by
      rw [hσ]
      simp only [e, EuclideanSpace.inner_single_right, conj_trivial, one_mul, G]
      field_simp [hc.ne', hκ.ne'] <;> ring
    change HasDerivAt (fun r => lwScalarField z (X i r) c ε₀ q t)
      (-Q * (⟪d, e⟫_ℝ - b * ((0 - ⟪n, e⟫_ℝ / c) / κ))) 0 ∧
      ∀ j : Fin 3, HasDerivAt (fun r => lwVectorField z (X i r) c ε₀ q t j)
        ((-Q * (⟪d, e⟫_ℝ - b * ((0 - ⟪n, e⟫_ℝ / c) / κ))) / c ^ 2 * v j +
          (C / D) / c ^ 2 * (((0 - ⟪n, e⟫_ℝ / c) / κ) * a j)) 0 at h
    simp only [hδ] at h
    simp only [hσ] at h
    refine ⟨h.1.deriv, fun j => (h.2 j).deriv.trans ?_⟩
    dsimp [J]
    field_simp [hc.ne', hκ.ne', hD.ne'] <;> ring
  have hTemporal (i : Fin 3) : At i = (Q * b / (c ^ 2 * κ)) * v i + J * a i := by
    have h := lw_potential_directional_derivatives z x q hc hε₀ hk hz hd hd2 hx
      (hasDerivAt_const t x) (hasDerivAt_id' t) rfl rfl
    have hσ : (1 - ⟪n, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ / c) / κ = 1 / κ := by simp
    have hδ : ⟪d, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ -
        b * ((1 - ⟪n, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ / c) / κ) = -b / κ := by
      rw [hσ, inner_zero_right]
      ring
    have hi := h.2 i
    change HasDerivAt (fun τ => lwVectorField z x c ε₀ q τ i)
      ((-Q * (⟪d, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ -
        b * ((1 - ⟪n, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ / c) / κ))) / c ^ 2 * v i +
        (C / D) / c ^ 2 * (((1 - ⟪n, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ / c) / κ) * a i)) t at hi
    rw [hδ, hσ] at hi
    refine hi.deriv.trans ?_
    dsimp [J]
    field_simp [hc.ne', hκ.ne', hD.ne'] <;> ring
  have hdCoord (i : Fin 3) : d i = n i - c⁻¹ * v i := rfl
  have hERaw : lwElectricField z x c ε₀ q t = (Q * L) • d - J • a := by
    ext i
    change -P i - At i = (Q * L) * d i - J * a i
    rw [(hSpatial i).1, hTemporal i, hdCoord]
    dsimp only [L, G]
    field_simp [hc.ne', hκ.ne'] <;> ring
  have hBRaw : lwMagneticField z x c ε₀ q t =
      (-(Q / c ^ 2) * L) • lwCross n v - (J / c) • lwCross n a := by
    ext i
    fin_cases i
    · change A 1 2 - A 2 1 = (-(Q / c ^ 2) * L) * (n 1 * v 2 - n 2 * v 1) -
          (J / c) * (n 1 * a 2 - n 2 * a 1)
      rw [(hSpatial 1).2 2, (hSpatial 2).2 1, hdCoord, hdCoord]
      dsimp only [L]
      ring
    · change A 2 0 - A 0 2 = (-(Q / c ^ 2) * L) * (n 2 * v 0 - n 0 * v 2) -
          (J / c) * (n 2 * a 0 - n 0 * a 2)
      rw [(hSpatial 2).2 0, (hSpatial 0).2 2, hdCoord, hdCoord]
      dsimp only [L]
      ring
    · change A 0 1 - A 1 0 = (-(Q / c ^ 2) * L) * (n 0 * v 1 - n 1 * v 0) -
          (J / c) * (n 0 * a 1 - n 1 * a 0)
      rw [(hSpatial 0).2 1, (hSpatial 1).2 0, hdCoord, hdCoord]
      dsimp only [L]
      ring
  have hNN : ⟪n, n⟫_ℝ = 1 := by
    change ⟪R⁻¹ • w, R⁻¹ • w⟫_ℝ = 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change R⁻¹ * (R⁻¹ * R ^ 2) = 1
    field_simp [hR.ne']
  have hDot : ⟪n, d⟫_ℝ = κ := by
    change ⟪n, n - c⁻¹ • v⟫_ℝ = 1 - ⟪n, v⟫_ℝ / c
    rw [inner_sub_right, hNN, real_inner_smul_right, inv_mul_eq_div]
  let vel := C * (1 - ‖v‖ ^ 2 / c ^ 2) / (κ ^ 3 * R ^ 2)
  let rad := C / (c ^ 2 * κ ^ 3 * R)
  have hNV : ⟪n, v⟫_ℝ = c * (1 - κ) := by
    dsimp only [κ]
    field_simp [hc.ne'] <;> ring
  have hScale : Q * L = vel + rad * ⟪n, a⟫_ℝ := by
    dsimp only [Q, L, G, b, D, vel, rad]
    rw [hNV]
    field_simp [hc.ne', hκ.ne', hR.ne'] <;> ring
  have hJ : J = rad * κ := by
    dsimp only [J, rad, D]
    field_simp [hc.ne', hκ.ne', hR.ne'] <;> ring
  change lwElectricField z x c ε₀ q t = vel • d + rad • lwCross n (lwCross d a) ∧
    lwMagneticField z x c ε₀ q t = c⁻¹ • lwCross n (lwElectricField z x c ε₀ q t)
  constructor
  · rw [hERaw, lw_triple_cross, hDot, hScale, hJ]
    simp only [add_smul, smul_sub, smul_smul, add_sub_assoc]
  · have hSelf : lwCross n n = 0 := by
      change WithLp.toLp 2 (n.ofLp ⨯₃ n.ofLp) = 0
      rw [cross_self]
      rfl
    have hCrossD : lwCross n d = -(c⁻¹ • lwCross n v) := by
      simpa only [d, one_smul, hSelf, zero_sub] using lw_cross_sub_smul n n v 1 c⁻¹
    rw [hBRaw, hERaw, lw_cross_sub_smul, hCrossD]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hc.ne'] <;> ring

end Coelestis.Electromagnetism
