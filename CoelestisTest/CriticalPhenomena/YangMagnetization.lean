import Coelestis.CriticalPhenomena.YangMagnetization

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

-- With k = 1/4, the first weighted Fourier product is -1/64.
example : isingDiagonalSzegoTerm (1 / 4) 0 = -(1 / 64) := by
  norm_num [isingDiagonalSzegoTerm]

-- A synthetic constant sequence witnesses the compatibility of the two limit
-- assumptions at sinh (2 β J) = 2. This does not identify an Ising correlation.
example : Real.sqrt (Real.exp (Real.log (15 / 16) / 4)) = (15 / 16 : ℝ) ^ (1 / 8 : ℝ) := by
  let β := Real.arsinh 2 / 2
  let c := Real.exp (Real.log (15 / 16) / 4)
  have hSinh : Real.sinh (2 * β * 1) = 2 := by
    convert Real.sinh_arsinh 2 using 2
    dsimp [β]
    ring
  have hSum : (∑' j, isingDiagonalSzegoTerm ((2 : ℝ)⁻¹ ^ 2) j) =
      Real.log (15 / 16) / 4 := by
    have h := (ising_diagonal_szego_hasSum (k := (2 : ℝ)⁻¹ ^ 2) (by norm_num)).tsum_eq
    convert h using 2
    norm_num
  have hLimit : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hSzego : Tendsto (fun _ : ℕ => c) atTop
      (𝓝 (Real.exp (∑' j, isingDiagonalSzegoTerm ((Real.sinh (2 * β * 1))⁻¹ ^ 2) j))) := by
    rwa [hSinh, hSum]
  have hCluster : Tendsto (fun _ : ℕ => c) atTop (𝓝 (Real.sqrt c ^ 2)) := by
    rwa [Real.sq_sqrt (Real.exp_pos _).le]
  have hOrdered : 1 < Real.sinh (2 * β * 1) := by rw [hSinh]; norm_num
  have h := yang_magnetization_of_diagonal_szego_limit β 1 (Real.sqrt c) _
    hOrdered (Real.sqrt_nonneg _) hSzego hCluster
  rw [hSinh] at h
  convert h using 2
  norm_num

end Coelestis.CriticalPhenomena
