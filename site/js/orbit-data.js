// Shared editorial orbit data; companions are not catalogue propositions.
window.OrbitData=(()=>{
  // Editorial companions are not catalogue propositions or inferred dependencies.
  // Source anchors below are relative to the parent's pinned upstream file.
  const companions={
    'AN-02.1':[
      [179,'c = 0',['边界值','Boundary'],['1∶1 盐没有外加同离子时，正溶度积给出 s = √Kₛₚ。','For a 1:1 salt with no added common ion and positive Kₛₚ, s = √Kₛₚ.']]
    ],
    'AN-02.2':[
      [152,'a = b = 1',['特例','Special case'],['Kₛₚ > 0 时，1∶1 盐的溶解度随非负同离子浓度严格递减。证明调用一般定理，并核对正根与离子积。','For positive Kₛₚ, solubility of a 1:1 salt strictly decreases with nonnegative common-ion concentration. The proof applies the general theorem after checking positivity and the ion product.'],
        [[127,'正根','Positive root'],[135,'离子积','Ion product']]],
      [182,'s(c) / s(0)',['推论','Corollary'],['对 1∶1 盐，Kₛₚ > 0 且 c > 0 时，剩余比例小于 1。分母为正，分子由严格递减性控制。','For a 1:1 salt with Kₛₚ > 0 and c > 0, the residual fraction is below one by positivity at zero and strict decrease.'],
        [[127,'正根','Positive root'],[152,'严格递减','Strict decrease']]]
    ],
    'DF-05.4':[
      [218,'x = ¼',['数值基准','Benchmark'],['Hubbard 二聚体取 t = 1、U = 4，占据数为 (5/4, 3/4)。Lieb 泛函严格介于 −0.415961 与 −0.415960 之间。','At t = 1, U = 4 and occupations (5/4, 3/4), the Hubbard dimer Lieb functional lies strictly between −0.415961 and −0.415960.'],
        [[56,'根的唯一性','Root uniqueness']]]
    ]
  };
  const titles={
    'AN-02.1':'溶度积方程的正解唯一性',
    'AN-02.2':'同离子效应 · 溶解度随同离子浓度严格递减',
    'DF-05.4':'Hubbard 二聚体 · 从驻点方程的物理解求 Lieb 泛函与势'
  };
  return {companions,titles};
})();
