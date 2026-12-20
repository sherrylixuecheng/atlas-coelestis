# Partial 条目逐项分流与首批升级候选

生成日期：2026-12-20。此表基于当前 `catalog/`，不把局部证明自动解释为父理论完整。分类是工作分流，升级仍需 scope freeze、覆盖矩阵、构建、比较器和人工科学审核。

## 当前基线

| 状态与 coverage | 数量 | 含义 |
|---|---:|---|
| `proved-partial` | 87 | 本地已有证明，但父条目仍有范围缺口 |
| `imported-improved` + `partial` | 151 | 上游形式化加 Atlas 局部扩展 |
| `imported-statement-extended` + `partial` | 3 | 导入声明有局部扩展，尚未形成完整证明链 |
| **合计** | **241** | 明确标为 partial 的父条目 |

## 分流统计

| 分流 | 数量 | 处理原则 |
|---|---:|---|
| A · 首批升级候选 | 10 | 先做 scope freeze 和 coverage matrix，能闭合有限版本才新增 full 子条目 |
| B · 组装/依赖缺口 | 155 | 先补主组装或依赖，不能仅凭支撑引理升级 |
| C · 范围受限版本 | 34 | 冻结有限/局部/条件版本，父条目继续 partial |
| D · 核心范围仍缺 | 39 | 保留 partial，优先来源核对和缺口描述 |
| E · 需人工逐项判定 | 3 | 不自动推进，需逐条阅读命题与来源 |

## 最有希望升级的 10 个

| 优先级 | ID | 建议闭合版本 | 当前判据 |
|---:|---|---|---|
| 1 | **FL-06** | 显式经典 Stokes 球场 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 2 | **PS-15** | 无缺陷、非手性矩形区域 Frank 弹性能 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 3 | **PL-11** | 局部横截 Grad–Shafranov 平衡 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 4 | **BS-20** | 有限维非简并基态 stress identity | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 5 | **GR-27** | 给定 horizon transport laws 的面积单调性 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 6 | **AC-16** | 等温或固定 gamma 的给定 transonic profile | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 7 | **MR-15** | 有限 Planck cutoff 的 SQ 优化 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 8 | **CD-11** | 显式 CAR 一洞有限模型 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 9 | **PS-11** | 规定 renewal 模型的 reptation 标度 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |
| 10 | **PS-21** | 三维硬球 compressibility-route 代数解 | `proved-partial`, 已有局部命题或草稿，缺口可拆成有限版本 |

## 全量条目

下面列出全部 241 条，分类不改变目录状态。

### A · 首批升级候选

- `AC-16` · `proved-partial` · Bondi accretion: steady spherical polytropic inflow onto a point mass passes a sonic point and gives Mdot = 4 pi lambda(gamma) G^2 M^2 rho_inf / c_inf^3 (isothermal lambda = e^(3/2)/4)
- `BS-20` · `proved-partial` · Nielsen-Martin quantum stress theorem: the macroscopic stress is the strain derivative of the ground-state energy per volume, given by the expectation of the strain-scaled Hamiltonian
- `CD-11` · `proved-partial` · Nagaoka theorem: ferromagnetic ground state with one hole at U = infinity
- `FL-06` · `proved-partial` · Stokes drag F = 6 pi mu a U on a sphere in creeping flow
- `GR-27` · `proved-partial` · Hawking area theorem: the area of a black-hole event horizon never decreases
- `MR-15` · `proved-partial` · Shockley-Queisser detailed-balance efficiency limit of a single-junction solar cell
- `PL-11` · `proved-partial` · Grad-Shafranov equation for axisymmetric MHD equilibria
- `PS-11` · `proved-partial` · Reptation of a chain in a fixed tube: disengagement time tau_d ~ N^3 and self-diffusion D ~ N^(-2)
- `PS-15` · `proved-partial` · Frank elastic free energy: splay, twist and bend constants K1, K2, K3 give the general rotation-invariant quadratic gradient energy of a nonpolar, nonchiral nematic up to surface terms
- `PS-21` · `proved-partial` · Percus-Yevick closure for hard spheres: the Wertheim-Thiele analytic solution of the Ornstein-Zernike equation and the compressibility equation of state (1 + eta + eta^2) / (1 - eta)^3

### B · 组装/依赖缺口

- `AC-07` · `imported-improved` · Cosmological redshift 1+z = a0/a and the Hubble-Lemaitre law to first order
- `AC-09` · `imported-improved` · Robertson-Walker theorem: homogeneity and isotropy force the FLRW metric
- `AC-11` · `imported-improved` · Buchdahl bound 2GM/(Rc^2) <= 8/9 for static fluid spheres
- `AM-02` · `imported-improved` · Hydrogen spectrum E_n = -Z^2 Ry/n^2 with n^2-fold degeneracy
- `AM-03` · `imported-improved` · Pauli algebraic solution of hydrogen via the Runge-Lenz vector and so(4)
- `AM-16` · `imported-improved` · Planck's law from quantized mode energies and its comparison with the Rayleigh-Jeans law
- `BC-04` · `imported-improved` · Hill equation and cooperativity
- `BS-17` · `imported-improved` · Bouckaert-Smoluchowski-Wigner little-group degeneracy: lower bound on Bloch eigenspace dimensions from the little group and equal bands along a star
- `CD-02` · `imported-improved` · Sommerfeld free-electron gas: Sommerfeld expansion and linear heat capacity
- `CD-03` · `imported-improved` · Kronig-Penney model: band condition and band gaps
- `CD-06` · `imported-improved` · BCS gap equation: nontrivial solution below T_c and 2 Delta(0) = 3.53 k_B T_c at weak coupling
- `CD-10` · `imported-improved` · Hubbard model: symmetries and exact two-site (dimer) spectrum
- `CD-12` · `imported-improved` · TKNN formula: Hall conductance of a filled band is a Chern number
- `CD-15` · `imported-improved` · Zak phase and two-band Berry phase: half the solid angle swept by d(k)
- `CE-03` · `imported-improved` · Distillation and absorption (McCabe-Thiele, Fenske, Kremser)
- `CG-02` · `imported-improved` · Hueckel MO theory: spectra of chains and rings
- `CG-08` · `imported-improved` · Clar sextets and the Clar (ZZ) polynomial
- `CM-15` · `imported-improved` · Linear canonical transformations form the symplectic group
- `CM-16` · `imported-improved` · Action-angle variables for the harmonic oscillator
- `CM-17` · `imported-improved` · Simple pendulum: small-angle period, uniqueness of motions and the large-amplitude period formula
- `CM-18` · `imported-improved` · Damped harmonic oscillator: energy dissipation, damping regimes and unique solutions
- `CM-21` · `imported-improved` · Souriau moment map and the Bargmann mass cocycle of the Galilean group
- `CM-24` · `imported-improved` · Routh reduction for cyclic coordinates
- `CM-32` · `imported-improved` · All-time equilateral Newtonian three-body orbit and Kepler period law
- `CP-05` · `proved-partial` · Onsager solution of the 2D Ising model free energy
- `CR-07` · `imported-improved` · Linked-cluster theorem
- `CR-08` · `imported-improved` · Coupled-cluster exponential ansatz
- `CR-10` · `imported-improved` · Size consistency of exact coupled cluster for non-interacting fragments
- `DF-04` · `imported-improved` · Levy-Lieb constrained search
- `DF-06` · `imported-improved` · Lattice density-functional theory and v-representability
- `DF-07` · `imported-improved` · Lieb-Oxford bound
- `DF-08` · `imported-improved` · Uniform coordinate-scaling relations (exchange and correlation)
- `DF-12` · `imported-improved` · Gilbert theorem (RDM-functional theory)
- `DF-13` · `imported-statement-extended` · Mueller 1-RDM functional; conditional failure of its lower bound for a Neon-like atom (q=2)
- `DF-14` · `imported-improved` · Finite-temperature (Mermin) DFT
- `DF-15` · `imported-improved` · Runge-Gross theorem / lattice TDDFT
- `DF-18` · `imported-improved` · Harriman construction: every admissible density is N-representable
- `DF-25` · `imported-improved` · Radial spectral ordering for the planar magnetic operator in total-current Hohenberg–Kohn examples
- `EA-01` · `imported-improved` · Elastic-constant symmetries from a rotation-invariant cell energy
- `EA-17` · `imported-improved` · Korn's first inequality for compactly supported displacement fields
- `EA-18` · `imported-improved` · Navier-Lamé equations as the stationarity condition of the isotropic linear elastic energy
- `EA-19` · `imported-improved` · Saint-Venant torsion of prismatic bars: harmonic warping function, Prandtl stress function, circular and elliptical torques
- `EA-22` · `imported-improved` · Hertz contact of two elastic spheres: contact radius a = (3 F R / (4 E*))^(1/3) and elliptical pressure p_0 sqrt(1 - r^2 / a^2)
- `EA-28` · `imported-improved` · Specified five-dimensional non-normal filament stability matrix: Jordan block and transient gain threshold
- `EC-08` · `imported-improved` · Poisson-Boltzmann theory
- `EC-09` · `imported-improved` · Marcus-Hush-Chidsey electrode kinetics
- `EC-11` · `imported-improved` · Levich rotating-disk limiting current
- `EC-13` · `imported-improved` · Bjerrum ion-pair association constant
- `EC-14` · `imported-improved` · Temperature dependence of cell voltage and concentration cell with transference
- `EC-15` · `imported-improved` · de Levie porous-electrode impedance limits
- `EG-05` · `imported-improved` · Streeter-Phelps oxygen sag
- `EL-02` · `imported-improved` · Coulomb's law and Gauss's flux theorem for electrostatics
- `EL-05` · `imported-improved` · Maxwell's equations and charge conservation (continuity equation)
- `EL-06` · `imported-improved` · Vacuum wave equation and transverse plane waves with c = 1/sqrt(eps0 mu0)
- `EL-07` · `imported-improved` · Gauge invariance of E and B and existence of the Lorenz gauge
- `EL-08` · `imported-improved` · Retarded potentials solve the inhomogeneous wave equations in the Lorenz gauge
- `EL-16` · `imported-improved` · Kirchhoff formula and the strong Huygens principle for the three-dimensional wave equation
- `EL-43` · `imported-improved` · D4h harmonic RF potential and explicit nondegenerate critical sites
- `EM-08` · `imported-improved` · Frozen-density embedding
- `EM-10` · `imported-improved` · ONIOM energy additivity
- `ES-03` · `imported-improved` · Linear-response TDDFT excitation energies (Casida equations)
- `ES-07` · `imported-improved` · Berry phase
- `FD-03` · `imported-improved` · Conservation of mass and the law of definite proportions
- `FL-01` · `imported-improved` · Bernoulli theorem along streamlines for steady inviscid flow
- `GR-03` · `imported-improved` · Perihelion precession and light deflection from Schwarzschild geodesics
- `GR-10` · `imported-improved` · Birkhoff's theorem: spherically symmetric vacuum solutions are Schwarzschild
- `GR-16` · `proved-partial` · Positive mass theorem
- `GR-18` · `imported-improved` · Hawking's cosmological focusing bound (analytic core of the Hawking singularity theorem)
- `GR-32` · `imported-improved` · Reduced spherical magnetic Yang–Mills stress identities
- `IM-03` · `imported-improved` · London dispersion: C6/R^6 law and its pairwise summation
- `KN-14` · `imported-improved` · Matrix-Tree (Kirchhoff) formula for the tree constants of complex-balanced equilibria
- `KN-16` · `imported-improved` · Enzyme occupancy cap stability alternative
- `KN-17` · `imported-improved` · Branching network convergence under a small load condition
- `MB-02` · `imported-improved` · Canonical anticommutation relations, Jordan-Wigner representation
- `MB-04` · `imported-improved` · Wick theorem
- `MB-10` · `imported-improved` · Generalized Pauli constraints
- `MB-18` · `imported-improved` · Off-diagonal long-range order of the η-pairing state (Yang)
- `MD-08` · `imported-improved` · Clausius virial theorem and pressure
- `MD-10` · `imported-statement-extended` · Lennard-Jones cluster global optimality (LJ8, planar 5-7)
- `MF-02` · `imported-improved` · Hartree-Fock equations as stationarity on the determinant manifold
- `MF-09` · `imported-improved` · No unfilled shells in unrestricted Hartree-Fock
- `MR-13` · `imported-improved` · Charge neutrality fixes a unique Fermi level; n = (N + sqrt(N^2 + 4 n_i^2))/2 for net doping N
- `MR-17` · `imported-improved` · Stoner-Wohlfarth model: astroid switching field and its easy- and hard-axis limits
- `MR-40` · `imported-improved` · Matthiessen's rule for combining scattering mechanisms
- `NE-05` · `imported-improved` · Wiener process: Gaussian independent increments, Brownian scaling and time inversion
- `NE-06` · `imported-improved` · Johnson-Nyquist noise S_V = 4 k_B T R
- `NE-11` · `imported-improved` · Green-Kubo formula for diffusivity and its equivalence with the Einstein mean-square-displacement form
- `NE-22` · `imported-improved` · Conditional cutoff Boltzmann obstruction to an almost-everywhere upper envelope
- `NP-02` · `imported-improved` · Gamow theory of alpha decay: barrier tunnelling and the Geiger-Nuttall law
- `NP-11` · `imported-improved` · Multipole selection rules and Weisskopf single-particle estimates for gamma transitions
- `NP-15` · `imported-improved` · Point reactor kinetics: inhour equation, linear power feedback, xenon poisoning and k-effective bounds
- `NR-04` · `imported-improved` · Semi-empirical mass formula
- `OR-07` · `imported-improved` · CIP sequence rules and R/S descriptors (well-defined only in restricted cases)
- `PL-02` · `imported-improved` · Debye screening: linearized Poisson-Boltzmann gives a Yukawa potential with Debye length lambda_D
- `PP-01` · `imported-improved` · Yang-Mills gauge covariance of the non-abelian field strength
- `PP-06` · `imported-improved` · Quark mixing matrix: unitarity, rephasing and a single CP phase for three generations
- `PP-09` · `imported-improved` · Electroweak symmetry breaking: SU(2) x U(1) -> U(1)em, massless photon, m_W = m_Z cos(theta_W)
- `PP-12` · `imported-improved` · Gauge anomaly cancellation in each Standard Model generation
- `PP-17` · `imported-improved` · Two-Higgs-doublet model: gauge orbits from the Gram matrix and stability of the tree-level potential
- `QA-06` · `imported-improved` · Spin-statistics theorem
- `QA-09` · `imported-improved` · Projective measurement: Born probabilities and the Lueders post-measurement state
- `QA-24` · `imported-improved` · Trace preservation, composition and relaxation for a qubit amplitude-damping formula
- `QA-32` · `imported-improved` · GKLS instantaneous leakage across a complementary support
- `QD-03` · `imported-improved` · Mandelstam-Tamm quantum speed limit
- `QD-08` · `imported-improved` · Lie-Trotter product formula and split-operator error bounds
- `QF-03` · `proved-partial` · One-loop anomalous magnetic moment of the electron a = alpha/(2 pi)
- `QF-04` · `imported-improved` · Dyson expansion of the S-matrix and Feynman rules
- `QF-06` · `imported-improved` · CPT theorem
- `QF-10` · `imported-improved` · Reeh-Schlieder theorem (the vacuum is cyclic and separating for local algebras)
- `QF-12` · `imported-improved` · Haag-Kastler nets: isotony and Einstein causality of local observables
- `QF-15` · `imported-improved` · Bisognano-Wichmann theorem (wedge modular group is the Lorentz boost)
- `QF-18` · `imported-improved` · QED Lagrangian: gauge and Lorentz invariance; gauge invariants of the photon are generated by the field strength
- `QF-50` · `imported-improved` · Coefficient inequalities for a finite positive gravitational spectral sum
- `QI-01` · `imported-improved` · von Neumann entropy: 0 <= S(rho) <= log d, concavity and unitary invariance
- `QI-06` · `imported-improved` · Lieb-Robinson bound on the group velocity of local quantum spin systems
- `QI-13` · `imported-improved` · Optimality of Grover search: Theta(sqrt N) queries for unstructured search
- `QI-14` · `imported-improved` · Peres-Horodecki PPT criterion (necessary; sufficient for 2x2 and 2x3)
- `QI-16` · `imported-improved` · Nielsen majorization theorem for LOCC transformations of pure states
- `QI-18` · `imported-improved` · Hansen-Pedersen Jensen operator inequality: f(X*AX + Y*BY) <= X*f(A)X + Y*f(B)Y for operator convex f with f(0) <= 0 and X*X + Y*Y <= 1
- `QI-19` · `imported-improved` · Joint convexity of the quantum relative entropy D(rho||sigma) = Tr rho(log rho - log sigma)
- `QI-42` · `imported-improved` · Odd-qubit obstruction for the squared Pauli-spectrum encoding
- `QI-54` · `imported-improved` · Schur-defect criteria for coset-invariant CSS phase polynomials
- `QI-55` · `imported-improved` · Semantic equations for controlled finite circuits
- `QI-56` · `imported-improved` · Exact qutrit Weyl equiangularity and stabilizer of a cyclotomic witness
- `QI-58` · `imported-improved` · Quantitative gap above the Pauli fourth-moment Welch bound for pure qubit states
- `QI-63` · `imported-improved` · Puncturing and Type II shortening for finite-field stabilizer codes
- `QI-80` · `imported-improved` · Quantum Singleton bound for additive stabilizer codes of prime-power local dimension
- `QM-01` · `imported-improved` · Finite-dimensional postulates: Hermitian observables, Born rule, expectation values
- `QM-06` · `imported-improved` · Rayleigh-Schroedinger perturbation theory
- `QM-14` · `imported-improved` · HVZ theorem (essential spectrum of N-body Hamiltonians)
- `QM-15` · `imported-improved` · Kato self-adjointness of atomic and molecular Hamiltonians
- `RQ-03` · `imported-improved` · Dirac hydrogen atom energy levels (fine structure)
- `RT-05` · `imported-improved` · Transition-state theory and the Eyring equation
- `RT-10` · `imported-improved` · Linear free-energy relations (Hammett, Bell-Evans-Polanyi)
- `SF-07` · `imported-improved` · Sabatier principle and volcano plots
- `SM-21` · `imported-improved` · Random-batch particle-to-mean-field error probabilities for mollified Coulomb and screened Coulomb forces
- `SM-28` · `imported-improved` · First simple poles in rational Ising overlap coefficients under sector-sum hypotheses
- `SM-29` · `imported-improved` · Rotor bond covariance coefficients from rational polynomials and Taylor recurrences
- `SP-07` · `imported-improved` · Foerster resonance energy transfer
- `SR-03` · `imported-improved` · Time dilation, proper time and the twin paradox (reverse triangle inequality)
- `SR-14` · `imported-improved` · SL(2,C) is the double cover of the restricted Lorentz group
- `SS-08` · `imported-improved` · Gauss-Lagrange reduction of planar lattice bases
- `SY-02` · `imported-improved` · Great orthogonality theorem and character orthogonality
- `SY-12` · `imported-improved` · Crystal-field splitting
- `SY-13` · `imported-improved` · Woodward-Hoffmann conservation of orbital symmetry
- `TH-11` · `imported-improved` · van der Waals equation and Maxwell construction
- `TH-12` · `imported-improved` · Regular-solution theory
- `TH-14` · `imported-improved` · Debye-Hueckel limiting law
- `TH-16` · `imported-improved` · Onsager reciprocal relations
- `TH-19` · `imported-improved` · Kirchhoff's law of thermochemistry
- `TH-20` · `imported-improved` · Colligative properties: freezing-point depression, boiling-point elevation and osmotic pressure
- `VR-01` · `imported-improved` · Normal-mode analysis (Wilson GF method)
- `VR-03` · `imported-improved` · Quantum harmonic oscillator and ladder operators
- `VR-04` · `imported-improved` · Morse oscillator levels
- `VR-10` · `imported-improved` · Poeschl-Teller potential: reflectionless scattering

### C · 范围受限版本

- `BS-10` · `proved-partial` · Exponential localization of Wannier functions of an isolated band in one dimension
- `BS-16` · `proved-partial` · Localization dichotomy in two or three dimensions: exponentially localized composite Wannier functions and vanishing Chern numbers
- `CD-04` · `proved-partial` · Bethe ansatz for the spin-1/2 Heisenberg chain
- `CD-07` · `proved-partial` · Anderson localization in one dimension
- `CD-22` · `proved-partial` · Lieb-Mattis theorem: the ground state of a bipartite Heisenberg antiferromagnet on a finite lattice has total spin |S_A - S_B|
- `CM-25` · `proved-partial` · Darboux theorem: local canonical coordinates for a symplectic form
- `CP-03` · `proved-partial` · Peierls argument: spontaneous magnetization of the 2D Ising model at low temperature
- `CP-06` · `proved-partial` · Yang spontaneous magnetization M = (1 - sinh^-4(2 beta J))^(1/8)
- `CP-11` · `proved-partial` · Mermin-Wagner theorem: no continuous symmetry breaking in 1D and 2D Heisenberg models
- `CP-18` · `proved-partial` · Infrared bound from reflection positivity and long-range order of the classical O(N) model on Z^d for d >= 3 at low temperature
- `CP-19` · `proved-partial` · Berlin-Kac spherical model: exact free energy on Z^d, with a phase transition iff d > 2
- `CP-22` · `proved-partial` · Berezinskii-Kosterlitz-Thouless transition: power-law decay of correlations at low temperature in the 2-D plane rotator (XY) model
- `EL-46` · `proved-partial` · Lorentz reciprocity theorem for radiating fields under the Silver-Mueller radiation condition
- `FL-07` · `proved-partial` · Helmholtz vortex theorems
- `MK-12` · `proved-partial` · Mullins-Sekerka instability: a growing sphere becomes unstable to shape perturbations beyond a critical radius
- `MK-15` · `proved-partial` · Kohn-Otto upper bound on Cahn-Hilliard coarsening: root-mean-square energy density is bounded below at order T^(-1/3)
- `PL-05` · `proved-partial` · Vlasov-Poisson system: conservation of mass, energy and Casimirs
- `PL-12` · `proved-partial` · Woltjer-Taylor theorem: helicity invariance and linear force-free minimum-energy states
- `PS-04` · `imported-statement-extended` · Conjectured self-avoiding walk scaling on the square lattice
- `PS-14` · `proved-partial` · Maier-Saupe mean-field theory: self-consistent order parameter S = <P_2(cos theta)> with a first-order nematic-isotropic transition
- `PS-20` · `proved-partial` · Helfrich bending energy of a fluid membrane: (kappa / 2) (2 H - c_0)^2 + kappa_bar K per unit area, with the kappa_bar term topological for closed surfaces by Gauss-Bonnet
- `QA-15` · `proved-partial` · Asymptotic completeness of wave operators for short-range potentials
- `QA-19` · `proved-partial` · Landau levels: spectrum hbar omega_c (n + 1/2) of a charged particle in a uniform magnetic field, with degeneracy eB/h per unit area
- `QF-09` · `proved-partial` · Wightman reconstruction theorem
- `QF-11` · `proved-partial` · Goldstone theorem (massless modes from spontaneously broken continuous symmetry)
- `QF-20` · `proved-partial` · Källén-Lehmann spectral representation of the two-point function
- `QF-24` · `proved-partial` · Unruh effect: the Minkowski vacuum restricted to a Rindler wedge is thermal at temperature hbar a / (2 pi c k_B)
- `QF-27` · `proved-partial` · Faddeev-Popov gauge fixing and BRST symmetry: gauge-independent path integral and nilpotent BRST differential
- `QF-29` · `proved-partial` · Elitzur's theorem: local gauge symmetry cannot be spontaneously broken
- `QF-31` · `proved-partial` · Gell-Mann-Low theorem: adiabatic switching maps the free ground state to an eigenstate of the interacting Hamiltonian
- `QI-125` · `proved-partial` · Gottesman–Knill theorem with stabilizer-tableau (generator) input
- `SF-09` · `proved-partial` · Young equation for the contact angle and Wulff construction of the equilibrium crystal shape
- `SS-11` · `proved-partial` · Fourteen Bravais lattices in three dimensions grouped into seven lattice systems
- `TH-35` · `proved-partial` · Masanes–Oppenheim quantitative third law: cooling-time / resource bound on unattainability

### D · 核心范围仍缺

- `AM-24` · `proved-partial` · Sisyphus (polarization-gradient) cooling below the Doppler limit
- `AM-29` · `proved-partial` · Fano resonance line shape (q + epsilon)^2 / (1 + epsilon^2)
- `BS-09` · `proved-partial` · Effective-mass theorem: envelope functions obey a Schroedinger equation with E(-i grad) for slowly varying perturbations
- `CD-09` · `proved-partial` · Lieb-Schultz-Mattis theorem: half-odd-integer spin chains are gapless or degenerate
- `CD-14` · `proved-partial` · Haldane model: Chern number +-1 without a net magnetic field
- `CD-20` · `proved-partial` · Ginzburg-Landau theory: the planar normal-superconducting surface energy changes sign at kappa = 1/sqrt 2
- `CE-10` · `proved-partial` · Graetz problem and the Leveque solution for heat or mass transfer in laminar tube flow
- `CM-14` · `proved-partial` · Kolmogorov-Arnold-Moser theorem (persistence of Diophantine invariant tori)
- `EA-14` · `proved-partial` · Eshelby inclusion: uniform eigenstrain in an ellipsoid gives uniform interior strain
- `EL-10` · `proved-partial` · Kirchhoff diffraction integral and Fraunhofer diffraction as a Fourier transform of the aperture
- `EL-45` · `proved-partial` · Frank–Tamm formula: Cherenkov energy spectrum per unit path length
- `FL-20` · `proved-partial` · Rayleigh-Benard onset: Ra_c = 27 pi^4/4 at k_c = pi/sqrt 2 for free-free boundaries
- `GR-14` · `proved-partial` · Hawking-Penrose singularity theorem
- `GR-15` · `proved-partial` · Lovelock's theorem: uniqueness of the Einstein tensor in four dimensions
- `MK-14` · `proved-partial` · Sharp-interface limit: Allen-Cahn interfaces converge to motion by mean curvature
- `NE-16` · `proved-partial` · Thermodynamic uncertainty relation Var(J)/<J>^2 >= 2/Sigma
- `PL-06` · `proved-partial` · Ideal MHD conservation laws and the Alfven frozen-in flux theorem
- `PL-08` · `proved-partial` · Linearized Vlasov dispersion relation and Landau damping
- `PL-13` · `proved-partial` · Penrose criterion for linear stability of homogeneous Vlasov equilibria
- `PL-15` · `proved-partial` · Global classical solutions of 3D Vlasov-Poisson by propagation of moments
- `PP-10` · `proved-partial` · Adler-Bell-Jackiw axial anomaly
- `PP-14` · `proved-partial` · Witten SU(2) global anomaly: the number of Weyl doublets must be even
- `PP-23` · `proved-partial` · Froissart bound sigma_tot <= (pi/m_pi^2) ln^2(s/s0) and the Pomeranchuk theorem
- `PP-24` · `proved-partial` · Bjorken scaling and the Callan-Gross relation F2 = 2x F1 for spin-1/2 partons
- `PS-13` · `proved-partial` · Onsager theory of thin hard rods: second-virial free energy with excluded volume 2 L^2 D |sin gamma| gives a first-order isotropic-nematic transition
- `QA-07` · `proved-partial` · Levinson's theorem relating zero-energy phase shifts to bound states
- `QA-11` · `proved-partial` · Aharonov-Bohm effect: spectra and scattering depend on the enclosed flux modulo the flux quantum
- `QD-11` · `proved-partial` · Magnus expansion for a matrix linear ODE and its convergence for ∫‖A‖ < π
- `QF-01` · `proved-partial` · Free scalar field: canonical commutators and microcausality
- `QF-02` · `proved-partial` · Wigner classification of unitary irreducible representations of the Poincare group
- `QF-07` · `proved-partial` · LSZ reduction formula
- `QF-08` · `proved-partial` · Haag's theorem (no interaction picture for interacting relativistic fields)
- `QF-21` · `proved-partial` · Coleman-Mandula theorem: the symmetry Lie algebra of a nontrivial S-matrix is the Poincare algebra plus internal symmetries
- `QF-22` · `proved-partial` · Weinberg-Witten theorem: helicity bounds for massless carriers of conserved currents and stress tensors
- `QF-25` · `proved-partial` · Schwinger pair production: vacuum decay rate in a constant electric field
- `QF-32` · `proved-partial` · Cutkosky cutting rules: discontinuities of Feynman amplitudes from on-shell cut propagators
- `QF-33` · `proved-partial` · Ward-Takahashi identity: q_mu Gamma^mu(p + q, p) = S^-1(p + q) - S^-1(p) in QED
- `SP-13` · `proved-partial` · Line shape as the Fourier transform of the dipole autocorrelation function (Wiener-Khinchin, Kubo stochastic line shape)
- `SS-03` · `proved-partial` · Classification of the 230 space groups

### E · 需人工逐项判定

- `AM-05` · `imported-improved` · Electric-dipole selection rules for one-electron atoms (Delta l = +-1, Delta m = 0, +-1)
- `AM-28` · `proved-partial` · Gross-Pitaevskii equation: existence, uniqueness and positivity of the ground state of a condensate in a harmonic trap
- `PL-10` · `proved-partial` · Ideal MHD energy principle: stability iff delta W >= 0

