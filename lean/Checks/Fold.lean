module

import FieldModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! 第二章、附录 A.5 和第八章。有限小数按有理数精确比较。 -/

open FieldModel
noncomputable section
namespace Checks.Fold

open FieldModel.ChapterEight

/-- 第八章用 κ = β/25。三个区间分别验证按两位小数取整的结果。 -/
example :
    (book (0.15 / 25) (by norm_num)).threshold ∈ Set.Ioo (13.755 : ℝ) 13.765 ∧
    (book (0.20 / 25) (by norm_num)).threshold ∈ Set.Ioo (10.315 : ℝ) 10.325 ∧
    (book (0.25 / 25) (by norm_num)).threshold ∈ Set.Ioo (8.245 : ℝ) 8.255 := by
  have eq (κ : ℝ) (hk : 0 < κ) : (book κ hk).threshold = 0.2 / κ * p.critical := rfl
  simp only [eq, Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [damping_bounds.1, damping_bounds.2]

/-- R = 1 的两根分别舍入为 0.0707 和 0.943。 -/
example : ∃ l h, p.Branches 0.04 l h ∧ 0.07065 < l ∧ l < 0.07075 ∧
    0.9425 < h ∧ h < 0.9435 := by
  obtain ⟨l, h, b⟩ := branches
  obtain ⟨ha, hb, hc, hd⟩ := root_bounds b
  rw [baseline] at b
  exact ⟨l, h, b, by linarith, by linarith, by linarith, by linarith⟩

/-- R = 1 处在双稳态区，第八章的两种峰期场强均越过折点。 -/
example : p.Bistable 0.04 ∧ p.critical < 0.008 * 15 / 0.2 ∧ p.critical < 0.008 * 25 / 0.2 := by
  rw [p.proposition_A5 (by norm_num : (0 : ℝ) ≤ 0.04)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [p, base, book, UniformModel.model]
  all_goals linarith [damping_bounds.1, damping_bounds.2]

/-- 在可行性等号处，零阻尼仍有端点平衡，但不具备双稳态。 -/
example : ∃ q : FieldModel.Fold, q.θ * (1 + q.d) = 1 ∧ q.f 0 1 = 0 ∧ ¬ q.Bistable 0 := by
  let q : FieldModel.Fold := ⟨0.5, 1, by norm_num, by norm_num, by norm_num⟩
  refine ⟨q, ?_, (q.no_damping zero_lt_one).mpr (Or.inr rfl), ?_⟩
  · norm_num [q]
  · rw [q.proposition_A5 le_rfl]
    norm_num [q]

/-- 两种高场下，书稿给出的时间和削减率均正确舍入至小数点后一位。 -/
example : ∃ l h y T, Scenario 25 l h y ∧ Crosses y l T ∧
    |T - 37.2| < 0.05 ∧ |reduction y - 96.0| < 0.05 := by
  obtain ⟨l, h, y, s⟩ := scenario_exists (by norm_num : (0 : ℝ) ≤ 25)
  obtain ⟨⟨T, ht, he⟩, hr⟩ := peak25 s
  refine ⟨l, h, y, T, s, he, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith only [ht.1, ht.2, hr.1, hr.2]

example : ∃ l h y T, Scenario 15 l h y ∧ Crosses y l T ∧
    |T - 92.6| < 0.05 ∧ |reduction y - 79.7| < 0.05 := by
  obtain ⟨l, h, y, s⟩ := scenario_exists (by norm_num : (0 : ℝ) ≤ 15)
  obtain ⟨⟨T, ht, he⟩, hr⟩ := peak15 s
  refine ⟨l, h, y, T, s, he, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith only [ht.1, ht.2, hr.1, hr.2]

end Checks.Fold
