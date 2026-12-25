import CoelestisStatements.ParticlePhysics.YangMillsRegularizedLimit

set_option autoImplicit false

/-!
# PP-13: orthogonal normal form of a constant abelian field and general covariantly constant backgrounds

Fifth step of the PP-13 derivation chain.

* **Normal form.** A real antisymmetric `4 × 4` matrix acts skew-adjointly on `ℝ⁴`
  (`toEuclideanLin_skew`). An eigenvector `u` of the symmetric operator `-F²` with `Fu ≠ 0`
  spans with `Fu` an invariant plane; its orthogonal complement is invariant and two-dimensional,
  where any orthonormal pair is adapted (`exists_adapted_frame`). Hence an orthogonal `Q` brings
  `F` to the two-plane block form `twoPlaneBlock b c` (`antisymm_normal_form`).
* **Invariance.** `Σ_μν F_μν² = -tr F²` (`sumSq_eq_neg_trace`) is invariant under orthogonal
  rotation (`sumSq_orthogonal_invariant`), and equals `2b² + 2c²` for the block form
  (`sumSq_twoPlaneBlock`). So the Seeley–DeWitt density of one abelian sector
  (`sector_seeleyDeWittA2`) equals the spectral two-plane coefficient of its normal form
  (`sector_heatKernel_normal_form`).
* **General covariantly constant backgrounds.** Combining the unitary Cartan reduction of
  `YangMillsRegularizedLimit` with the sector normal form: for every background whose curvature
  is antisymmetric in `μν`, skew-Hermitian, has commuting components and commutes with a
  Hermitian `E`, there are real two-plane data whose spectral heat-trace coefficient equals
  `seeleyDeWittA2 Ω E` (`covariantlyConstant_heatKernel_coefficient`).

Setting: flat Euclidean `ℝ⁴`, constant fields, natural units. The rotation acts on the
frame; the spectral heat trace of a sector is computed in its adapted frame. Not covered: Euclidean
covariance of the continuum Laplacian under the rotation (the spectrum of `-D²` in the rotated
frame is taken as that of the rotated field, which is the definition of the adapted frame).
-/

namespace Coelestis.ParticlePhysics

open Matrix Filter Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- A real antisymmetric matrix acts skew-adjointly on Euclidean space. -/
theorem toEuclideanLin_skew (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (x y : E4) :
    inner ℝ (toEuclideanLin M x) y = -inner ℝ x (toEuclideanLin M y) := by
  sorry

/-- Orthonormal frame adapted to a real antisymmetric `4 × 4` matrix: `M e₀ = b e₁`,
  `M e₁ = -b e₀`, `M f₀ = c f₁`, `M f₁ = -c f₀`. -/
theorem exists_adapted_frame (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∃ g : Fin 4 → E4, Orthonormal ℝ g ∧ ∃ b c : ℝ,
      toEuclideanLin M (g 0) = b • g 1 ∧ toEuclideanLin M (g 1) = (-b) • g 0 ∧
      toEuclideanLin M (g 2) = c • g 3 ∧ toEuclideanLin M (g 3) = (-c) • g 2 := by
  sorry

/-- The two-plane block form with field `b` in the `0–1` plane and `c` in the `2–3` plane. -/
def twoPlaneBlock (b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -b, 0, 0; b, 0, 0, 0; 0, 0, 0, -c; 0, 0, c, 0]

/-- **Normal form of a real antisymmetric `4 × 4` matrix**: an orthogonal `Q` brings `F` to the
  two-plane block form, `Qᵀ F Q = twoPlaneBlock b c`. -/
theorem antisymm_normal_form (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ, Qᵀ * M * Q = twoPlaneBlock b c := by
  sorry

/-- For an antisymmetric matrix, `Σ_μν F_μν² = -tr(F F)`. -/
theorem sumSq_eq_neg_trace (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∑ μ, ∑ ν, M μ ν ^ 2 = -trace (M * M) := by
  sorry

/-- `Σ_μν F_μν²` is invariant under orthogonal rotations. -/
theorem sumSq_orthogonal_invariant (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) :
    ∑ μ, ∑ ν, (Qᵀ * M * Q) μ ν ^ 2 = ∑ μ, ∑ ν, M μ ν ^ 2 := by
  sorry

/-- The block form has `Σ F² = 2b² + 2c²`. -/
theorem sumSq_twoPlaneBlock (b c : ℝ) :
    ∑ μ, ∑ ν, twoPlaneBlock b c μ ν ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 := by
  sorry

/-- Seeley–DeWitt density of one abelian sector with real field strength `F` (`Ω = -iF`) and
  spin coupling `e`: `-(1/12) Σ F² + ½ e²`. -/
theorem sector_seeleyDeWittA2 (M : Matrix (Fin 4) (Fin 4) ℝ) (e : ℝ) :
    seeleyDeWittA2 (fun μ ν => diagonal fun _ : Fin 1 => -Complex.I * (M μ ν : ℂ))
        (diagonal fun _ => (e : ℂ)) =
      ((-(1 / 12) * ∑ μ, ∑ ν, M μ ν ^ 2 + e ^ 2 / 2 : ℝ) : ℂ) := by
  sorry

/-- **Every abelian sector reduces to the two-plane spectrum.** For any real antisymmetric `F`
  there is an orthogonal frame in which `F` has the two-plane form, and the spectral two-plane
  heat-trace coefficient in that frame equals the Seeley–DeWitt density of the original sector. -/
theorem sector_heatKernel_normal_form (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ, Qᵀ * M * Q = twoPlaneBlock b c ∧
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 *
          twoPlaneHeatTrace (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e) s - 1
          - s * ∑ _j : Fin 1, e) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (seeleyDeWittA2 (fun μ ν => diagonal fun _ : Fin 1 => -Complex.I * (M μ ν : ℂ))
          (diagonal fun _ => (e : ℂ)))) := by
  sorry

/-- **Heat-kernel coefficient for every covariantly constant background.** If the curvature is
  antisymmetric in its indices, skew-Hermitian, has commuting components, and `E` is Hermitian and
  commutes with it, then there are real two-plane data `b, c, e` (one per Cartan sector, from the
  unitary reduction and the orthogonal normal form of each sector) whose spectral two-plane
  heat-trace coefficient equals `seeleyDeWittA2 Ω E`. -/
theorem covariantlyConstant_heatKernel_coefficient {k : ℕ}
    (Ω : Fin 4 → Fin 4 → Matrix (Fin k) (Fin k) ℂ) (E : Matrix (Fin k) (Fin k) ℂ)
    (hAntiΩ : ∀ μ ν, Ω ν μ = -Ω μ ν) (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν)
    (hEHerm : E.IsHermitian) (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ))
    (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ b c e : Fin k → ℝ,
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
          - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (seeleyDeWittA2 Ω E)) := by
  sorry

end Coelestis.ParticlePhysics
