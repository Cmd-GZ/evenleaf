module

import all FieldModel
import all FieldModel.Attraction
import all FieldModel.Bistability
import all FieldModel.Block
import all FieldModel.Branches
import all FieldModel.Diagonal
import all FieldModel.Dominance
import all FieldModel.Evolution
import all FieldModel.Fold
import all FieldModel.Passage
import all FieldModel.PassageBounds
import all FieldModel.Peak
import all FieldModel.Ratchet
import all FieldModel.RationalBounds
import all FieldModel.ScalarFlow
import all FieldModel.Scaling
import all FieldModel.Spectrum
import all FieldModel.Sylvester
import all FieldModel.TwoModes
import all FieldModel.Uncoupled
import all FieldModel.Window
import Checks.Fold
import Checks.Transition
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

/-! 运行 `lake test` 复核 A.3 的过渡情形、第二、四、八章的算例和本项目各声明依赖的公理。 -/

open FieldModel
noncomputable section

/-- 第四章图例的三个有限小数在这里都作为精确实数使用。 -/
def book : TwoModes where
  a := 0.04
  b := 0.0286
  c := 0.008
  hc := by norm_num
  hca := by norm_num
  hb := by norm_num
  bound := by
    rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact Real.le_sqrt_of_sq_le (by norm_num)

example : book.peak = Real.log 5 / 0.032 := by
  norm_num [TwoModes.peak, book]

example : book.y book.peak = book.x book.peak * (143 / 40) := by
  rw [book.y_eq, book.ratio_peak]
  norm_num [book]

/-- 临界耦合的例子。总模长平方在一处导数为零，整体仍严格下降。 -/
def critical : TwoModes where
  a := 4
  b := 4
  c := 1
  hc := by norm_num
  hca := by norm_num
  hb := by norm_num
  bound := by
    rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact Real.le_sqrt_of_sq_le (by norm_num)

example : StrictAnti critical.total ∧
    ∃ s > 0, HasDerivAt (fun t => critical.x t ^ 2 + critical.y t ^ 2) 0 s := by
  let s := Real.log (5 / 2) / 3
  refine ⟨critical.total_strictAnti, s,
    div_pos (Real.log_pos (by norm_num)) (by norm_num), ?_⟩
  have hr : critical.ratio s = 2 := by
    unfold TwoModes.ratio s
    change (4 : ℝ) / (4 - 1) * (Real.exp ((4 - 1) * (Real.log (5 / 2) / 3)) - 1) = 2
    rw [show (4 : ℝ) - 1 = 3 by norm_num, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0),
      Real.exp_log (by norm_num)]
    norm_num
  apply (critical.energy_deriv (critical.x_deriv s) (critical.y_deriv s)).congr_deriv
  rw [critical.y_eq, hr]
  change -2 * (4 * critical.x s ^ 2 - 4 * critical.x s * (critical.x s * 2) +
    1 * (critical.x s * 2) ^ 2) = 0
  ring

end

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames do
    unless (`FieldModel).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "未能定位模块 {mod}"
    for name in env.header.moduleData[idx]!.constNames do
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} 依赖额外公理 {ax}"
        used := used.insert ax
      count := count + 1
  if count == 0 then throwError "未找到 FieldModel 声明"
  logInfo m!"已检查 {count} 个声明，依赖的公理为 {used.toList}"
