import QFT.OS.Vacuum.DampedFieldBounds

/-!
# QF-06 · PCT and weak locality under the ordinary spectrum condition

Setting: tempered Wightman families, a holomorphic representation of the complexified spin group,
one global statistics factor `η`, as in the vendored `wightman_pct_of_spectrumCondition`.

* `weakLocality_of_wightmanPCT_of_spectrumCondition`: the converse direction assuming only
  `SpectrumCondition`, not the zero-momentum condition used by `QFT.weakLocality_of_wightman_pct`.
* `wightmanPCT_iff_weakLocality_of_spectrumCondition`: the equivalence.
* `wightman_constant_of_zeroMomentum`: under `ZeroMomentumSpectrumCondition` every Wightman
  distribution is a constant times integration, so `QFT.wightman_pct_iff_weakLocality`
  covers constant distributions only.

Proof idea: take the forward-tube extension provided by the spectrum condition and covariance, pass
from distributional PCT to PCT on the tube, then return to real Jost points through the extended
tube. All four steps are vendored lemmas.

Catalogue id QF-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open QFT MeasureTheory

/-- **QF-06 · Weak locality from PCT under the ordinary spectrum condition.** -/
theorem weakLocality_of_wightmanPCT_of_spectrumCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hSpectrum : SpectrumCondition W)
    (hCov : PoincareCovariant R W) (hPCT : WightmanPCT η R W) : WeakLocality η W := by
  obtain ⟨E, hTubeCov, -⟩ := exists_tube_extension_of_spectrumCondition R W hSpectrum hCov
  exact weakLocality_of_tubePCT R W E hTubeCov (tubePCT_of_wightmanPCT R W E hTubeCov hPCT)

/-- **QF-06 · Jost's equivalence under the ordinary spectrum condition.** -/
theorem wightmanPCT_iff_weakLocality_of_spectrumCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hSpectrum : SpectrumCondition W)
    (hCov : PoincareCovariant R W) : WightmanPCT η R W ↔ WeakLocality η W :=
  ⟨weakLocality_of_wightmanPCT_of_spectrumCondition R W hSpectrum hCov,
    wightman_pct_of_spectrumCondition R W hSpectrum hCov⟩

/-- **QF-06 · What the zero-momentum condition allows.** Each distribution is a constant multiple
of integration. -/
theorem wightman_constant_of_zeroMomentum {ι : Type*} (W : WightmanFamily ι)
    (hZero : ZeroMomentumSpectrumCondition W) (n : ℕ) (α : Fin n → ι) :
    ∃ c : ℂ, ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, W n α f = c * ∫ x, f x :=
  ⟨vladimirov_H W n α 0, fun f => W_n_eq_vladimirov_H_zero_mul_integral hZero n α f⟩

end Coelestis.QuantumFieldTheory
