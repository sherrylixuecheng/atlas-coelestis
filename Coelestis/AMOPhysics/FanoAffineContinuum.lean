import Coelestis.AMOPhysics.FanoFlatContinuum

/-!
# AM-51 · Boundary self-energy for an affine continuum density (part of AM-28)

The coupling density is affine on a finite band. Dividing its numerator
by the channel denominator reduces the upper-half-plane self-energy to
one flat-band term and a constant correction. Its exact interior boundary
value has the local density times the flat-band logarithmic shift, a
finite correction proportional to the band length, and the on-shell
half-width π times the local density. General spectral densities and the
observed continuum optical intensity remain open.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Continuum self-energy for the band density u ↦ m u + k. -/
noncomputable def fanoAffineSelfEnergy (a b m k : ℝ) (z : ℂ) : ℂ :=
  ∫ u in a..b, ((m * u + k : ℝ) : ℂ) / (z - (u : ℂ))

/-- Exact self-energy for an affine coupling density in the upper half plane. -/
theorem fano_affine_self_energy_eval (a b m k : ℝ) (z : ℂ) (hz : 0 < z.im) :
    fanoAffineSelfEnergy a b m k z =
      ((m : ℂ) * z + k) * fanoFlatSelfEnergy a b 1 z - ((m * (b - a) : ℝ) : ℂ) := by
  have hn (u : ℝ) : z - (u : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  let f := fun u : ℝ => (1 : ℂ) / (z - (u : ℂ))
  have hf : Continuous f := continuous_const.div (by fun_prop) hn
  have he (u : ℝ) : ((m * u + k : ℝ) : ℂ) / (z - (u : ℂ)) =
      ((m : ℂ) * z + k) * f u - (m : ℂ) := by
    dsimp [f]
    push_cast
    field_simp [hn u] <;> ring
  unfold fanoAffineSelfEnergy
  simp_rw [he]
  have hmul : IntervalIntegrable (fun u => ((m : ℂ) * z + k) * f u) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hmul intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  change ((m : ℂ) * z + k) * fanoFlatSelfEnergy a b 1 z - (b - a) • (m : ℂ) = _
  rw [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Exact principal shift and half-width of the affine band density. -/
theorem fano_affine_self_energy_boundary (a b m k x : ℝ) (ha : a < x) (hb : x < b) :
    Tendsto (fun ε : ℝ => fanoAffineSelfEnergy a b m k ((x : ℂ) + (ε : ℂ) * I)) (𝓝[>] 0)
      (𝓝 ((fanoFlatShift a b (m * x + k) x : ℂ) -
        ((m * (b - a) : ℝ) : ℂ) - ((Real.pi * (m * x + k) : ℝ) : ℂ) * I)) := by
  let z := fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hzc : Continuous z := by unfold z; fun_prop
    simpa [z] using (hzc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun ε => (m : ℂ) * z ε + k) (𝓝[>] 0)
      (𝓝 ((m : ℂ) * (x : ℂ) + k)) :=
    (tendsto_const_nhds.mul hz).add tendsto_const_nhds
  have h := (hc.mul (fano_flat_self_energy_boundary a b 1 x ha hb)).sub
    (tendsto_const_nhds (x := ((m * (b - a) : ℝ) : ℂ)))
  have he : ((m : ℂ) * (x : ℂ) + k) *
      ((fanoFlatShift a b 1 x : ℂ) - ((Real.pi * 1 : ℝ) : ℂ) * I) -
      ((m * (b - a) : ℝ) : ℂ) =
      (fanoFlatShift a b (m * x + k) x : ℂ) -
        ((m * (b - a) : ℝ) : ℂ) - ((Real.pi * (m * x + k) : ℝ) : ℂ) * I := by
    unfold fanoFlatShift
    push_cast
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (fano_affine_self_energy_eval a b m k (z ε) (by simpa [z] using hε)).symm

end Coelestis.AMOPhysics
