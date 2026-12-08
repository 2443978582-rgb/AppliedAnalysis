/-
# AppliedAnalysis

应用分析的形式化库（Tau Ceti 式 AI 协作工作流的最小闭环）。
当前唯一 roadmap：Laplace 方法与渐近展开。

本文件是库根文件。随 roadmap 模块被实现，在此添加对应 `import`。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import AppliedAnalysis.LaplaceMethod.Defs
import AppliedAnalysis.LaplaceMethod.Basic
import AppliedAnalysis.LaplaceMethod.Elementary
import AppliedAnalysis.LaplaceMethod.Bound
import AppliedAnalysis.LaplaceMethod.Watson
import AppliedAnalysis.LaplaceMethod.Method
import AppliedAnalysis.LaplaceMethod.Applications
import AppliedAnalysis.LaplaceMethod.Transform
import AppliedAnalysis.LaplaceMethod.Remainder
import AppliedAnalysis.LaplaceMethod.SecondOrder