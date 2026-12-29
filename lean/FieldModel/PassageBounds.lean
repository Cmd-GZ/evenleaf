module

public import FieldModel.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 第八章 · 两组高场下的耗时界

把对数和缩放反正切的增量拆成短段，逐段应用同一个相对误差界。
所有分点和比较均使用精确有理数。中间分点只是原函数的计算参数。
-/

@[expose] public section
open Real
noncomputable section
namespace FieldModel.ChapterEight
open RationalBounds

private def Bounds (x z : ℝ) : Prop := z ≤ x ∧ 0.999995*x ≤ z

private theorem join {u v s t : ℝ} (m : ℝ) (h : Bounds (m-u) s)
    (k : Bounds (v-m) t) : Bounds (v-u) (s+t) := by
  unfold Bounds at *
  constructor <;> linarith

private theorem estimate {b x y s t : ℝ} (hb : 0 ≤ 100-20*b)
    (hl : Bounds (log (U b x) - log (U b y)) s)
    (ha : Bounds (angle (15*x+b) - angle (15*y+b)) t) :
    Bounds (years b x y) (10*s + (100-20*b)*t) := by
  unfold Bounds years clock
  constructor
  · linarith only [hl.1, mul_le_mul_of_nonneg_left ha.1 hb]
  · linarith only [hl.2, mul_le_mul_of_nonneg_left ha.2 hb]

private theorem lower {x z a : ℝ} (h : Bounds x z) (ha : a < z) : a < x :=
  ha.trans_le h.1

private theorem upper {x z a : ℝ} (h : Bounds x z) (ha : z < 0.999995*a) : x < a := by
  linarith only [ha, h.2]

theorem time25_lo : 37.165 < years 2 0.94260753 0.07072580 := by
  refine lower (estimate (by norm_num)
    (join (log 0.013) (log_step ?_ ?_ ?_) (log_step ?_ ?_ ?_))
    (join (angle 6.5) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem time25_hi : years 2 0.94260754 0.07072579 < 37.166 := by
  refine upper (estimate (by norm_num)
    (join (log 0.013) (log_step ?_ ?_ ?_) (log_step ?_ ?_ ?_))
    (join (angle 6.5) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem time15_lo : 92.593 < years (-2) 0.94260753 0.07072580 := by
  refine lower (estimate (by norm_num)
    (join (log 0.023) (log_step ?_ ?_ ?_) (log_step ?_ ?_ ?_))
    (join (angle 6)
      (join (angle 3)
        (join (angle 0.8) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))
        (angle_step ?_ ?_ ?_))
      (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem time15_hi : years (-2) 0.94260754 0.07072579 < 92.594 := by
  refine upper (estimate (by norm_num)
    (join (log 0.023) (log_step ?_ ?_ ?_) (log_step ?_ ?_ ?_))
    (join (angle 6)
      (join (angle 3)
        (join (angle 0.8) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))
        (angle_step ?_ ?_ ?_))
      (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem stock25_lo : 50 < years 2 0.94260753 0.037420 := by
  refine lower (estimate (by norm_num)
    (join (log 0.014)
      (join (log 0.004) (log_step ?_ ?_ ?_) (log_step ?_ ?_ ?_))
      (log_step ?_ ?_ ?_))
    (join (angle 6) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem stock25_hi : years 2 0.94260754 0.037422 < 50 := by
  refine upper (estimate (by norm_num)
    (join (log 0.014)
      (join (log 0.004) (log_step ?_ ?_ ?_) (log_step ?_ ?_ ?_))
      (log_step ?_ ?_ ?_))
    (join (angle 6) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem stock15_lo : 50 < years (-2) 0.94260753 0.191740 := by
  refine lower (estimate (by norm_num)
    (log_step ?_ ?_ ?_)
    (join (angle 6)
      (join (angle 3) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))
      (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

theorem stock15_hi : years (-2) 0.94260754 0.191750 < 50 := by
  refine upper (estimate (by norm_num)
    (log_step ?_ ?_ ?_)
    (join (angle 6)
      (join (angle 3) (angle_step ?_ ?_ ?_) (angle_step ?_ ?_ ?_))
      (angle_step ?_ ?_ ?_))) ?_
  all_goals norm_num [U, D, approx, P, Q]

end FieldModel.ChapterEight
