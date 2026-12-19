// Editorial notes on individual hypotheses. Keep separate from catalogue and proof edges.
// Each row names targets, relation, evidence, Chinese scope and English scope.
window.KG.premises = [
  {
    "targets":["MR-32.6"], "kind":"restricted", "evidence":["MR-32.4"],
    "zh":"零场两支分别取 +Pₛ 和 −Pₛ。正支的右导数与负支的左导数均为 1/[2a(T₀−T)]，两支不能拼成连续的全局平衡选择。",
    "en":"At zero field the branches end at +Pₛ and −Pₛ. The right derivative of the positive branch and the left derivative of the negative branch both equal 1/[2a(T₀−T)]. The branches cannot form a continuous global selection."
  },
  {
    "targets":["CB-06.1","CB-17.4","CB-17.5"], "kind":"restricted", "evidence":["CB-05.4"],
    "zh":"这些结果依赖光滑性；整数处的分段线性能量在 I ≠ A 时有不同的单侧斜率，不能直接用双侧导数。",
    "en":"These results require smoothness; at an integer, piecewise-linear energy has distinct one-sided slopes when I ≠ A, so a two-sided derivative cannot be assumed."
  },
  {
    "targets":["AC-09.1"], "kind":"requires_bridge", "evidence":[],
    "zh":"拉回公式允许退化。在四维空间中，时间与三个平移方向线性无关、流时间非零且截面为 C¹ 时，可由中心导数公式得到局部坐标。度规签名仍需另验。",
    "en":"The pullback can be degenerate. In four dimensions the central derivative identities yield a local chart for a C¹ section with nonzero flow time and independent time and translation directions. The metric signature needs a separate check."
  },
  {
    "targets":["GR-52.1"], "kind":"physical_assumption", "evidence":[],
    "zh":"膨胀率须在每个仍停留于边界的时间段满足 Riccati 不等式。退出结论适用于 T > m/a，等号处可能仍在边界。",
    "en":"The expansion must satisfy the Riccati inequality while the curve stays on the boundary. Exit is guaranteed for T > m/a. At equality the curve may still be on the boundary."
  },
  {
    "targets":["RQ-05.4"], "kind":"requires_bridge", "evidence":[],
    "zh":"消去小分量需要给定的块方程与左逆。零态也能满足块方程，物理应用还需验证态非零。",
    "en":"Eliminating the small component requires the block equations and a left inverse. The zero state also solves the equations, so a physical application must check that the state is nonzero."
  },
  {
    "targets":["QI-77.1"], "kind":"physical_assumption", "evidence":[],
    "zh":"变分最小值取决于归一化和所允许的可达态，不能自动等同于无约束基态能量。",
    "en":"The variational minimum depends on normalization and the allowed reachable states; it need not equal the unconstrained ground-state energy."
  },
  {
    "targets":["DF-13.1","DF-13.2","DF-13.3"], "kind":"witness", "evidence":["DF-13.4"],
    "zh":"DF-13.4 给出 Unit/Bool 标量模型，能在同一电荷下应用两个界。真实十电子体系的球平均、低能估计和试探态仍需构造。",
    "en":"DF-13.4 supplies a Unit/Bool scalar model for both bounds at the same charge. A physical ten-electron realization still requires spherical averaging, low-energy estimates and a trial state."
  },
  {
    "targets":["SM-28.1","SM-28.2"], "kind":"requires_bridge", "evidence":[],
    "zh":"构造的合成数据验证接口可用；将结论用于具体 Ising 模型仍须建立其满足相应扇区和级数假设。",
    "en":"Constructed synthetic data demonstrate the interface; applying the results to a concrete Ising model still requires its sector and series assumptions."
  },
  {
    "targets":["SM-36.2"], "kind":"requires_bridge", "evidence":[],
    "zh":"给定满足系统与密度条件的序列，测试已用乘积概率空间保持各命中事件的概率。这样的系统序列仍需独立构造。",
    "en":"Given a sequence satisfying the system and density conditions, the product-space construction preserves each hitting probability. Existence of such a sequence remains a separate assumption."
  },
  {
    "targets":["QM-07.3","QM-07.4"], "kind":"physical_assumption", "evidence":[],
    "zh":"分支需在零点可导。求能量斜率时须先验证态非零，再除以范数平方。物理上的正交结论需要两支均非零。",
    "en":"The branches must be differentiable at zero. Recovering the energy slope requires a nonzero state and division by its squared norm. Orthogonality between physical states requires two nonzero branches."
  },
  {
    "targets":["GR-38.3"], "kind":"requires_bridge", "evidence":[],
    "zh":"有限维结论依赖所给 cut 振幅的下界；其物理适用性须另行验证。",
    "en":"The finite-dimensional conclusion depends on the stated lower bound for cut amplitudes; its physical applicability requires separate verification."
  },
  {
    "targets":["CP-47.5"], "kind":"discharged_by", "evidence":["CP-51.3"],
    "zh":"每个尺度都有平面分离，因而在任意大的尺度上成立。",
    "en":"Planar separation at every scale implies separation at arbitrarily large scales."
  },
  {
    "targets":["DF-05.4"], "kind":"discharged_by", "evidence":["DF-05.3"],
    "zh":"t > 0、U ≥ 0、0 < |x| < 1 时，可取唯一的物理根 z ∈ (|x|,1]。预先指定的 z 仍须验证。",
    "en":"For t > 0, U ≥ 0 and 0 < |x| < 1, choose the unique physical root z ∈ (|x|,1]. A prescribed z still needs checking."
  },
  {
    "targets":["PS-128.1","PS-128.2","PS-130.3"], "kind":"discharged_by", "evidence":["PS-127.1"],
    "zh":"方格自回避行走计数的 n 次根有极限。可取该极限为 μ，尚不能据此推出标度指数。",
    "en":"The nth roots of square-lattice walk counts converge. Choose that limit as μ. This alone does not establish the scaling exponent."
  },
  {
    "targets":["PS-128.2"], "kind":"open_obligation", "evidence":[],
    "zh":"仍需独立建立中心化对数比余项的可和幂界。",
    "en":"The summable power bound on the centred log-ratio remainder still needs independent justification."
  },
  {
    "targets":["EC-20.4"], "kind":"discharged_by", "evidence":["EC-20.3"],
    "zh":"采用 Onsager 展开并控制余项为 o(√c) 时，可取该展开给出的有限斜率。",
    "en":"With the Onsager expansion and an o(√c) remainder, take the finite slope supplied by the expansion."
  },
  {
    "targets":["AM-56.1"], "kind":"discharged_by", "evidence":["AM-52.2"],
    "zh":"若谱带上 c(u)² = mu+k，仿射自能的边界极限给出对应的能移和展宽。驱动方程仍须成立。",
    "en":"For c(u)² = mu+k on the band, the affine self-energy limit supplies the corresponding shift and width. The driven equations are still required."
  },
  {
    "targets":["AM-56.1","AM-53.2"], "kind":"witness", "evidence":["AM-46.2"],
    "zh":"在连续耦合、局部割线有界等条件下可构造一族驱动解，未验证任意指定的解族。",
    "en":"Continuous coupling with a local secant bound and the stated nonzero conditions gives one driven solution family, not every prescribed family."
  },
  {
    "targets":["QF-192.2"], "kind":"discharged_by", "evidence":["QF-195.1"],
    "zh":"对具有共同因子的 Mellin 边界系数，取 x = 2πω 可得到所需模比。",
    "en":"For Mellin boundary coefficients with a common factor, x = 2πω gives the required amplitude ratio."
  },
  {
    "targets":["QF-192.2"], "kind":"physical_assumption", "evidence":["QF-146.3"],
    "zh":"Abel 系数的应用仍要求模平方之差为 1。模比本身不提供归一化。",
    "en":"The Abel application still assumes a difference of squared norms equal to one. The ratio alone does not supply normalization."
  },
  {
    "targets":["MK-40.1","MK-43.1"], "kind":"witness", "evidence":["MK-22.1"],
    "zh":"存在性证明中构造了具体 Fourier 核，B > 0 时得到解。此处引用构造过程，不用最终结论反推前提。",
    "en":"The existence proof constructs a Fourier kernel for B > 0. Only its construction is relevant here, not a reverse inference from the final result."
  },
  {
    "targets":["RS-10.5","RS-10.6","RS-10.7","RS-10.8","RS-10.9"], "kind":"requires_bridge", "evidence":[],
    "zh":"两能级测试给出特例。一般系统仍需构造满足所选归一化的三阶连续可微本征分支。",
    "en":"A two-level test gives a special case. General systems still require a C³ eigenbranch in the chosen normalization."
  }
];
