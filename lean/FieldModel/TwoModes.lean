module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 第四章与附录命题 A.4 · 二维场蚀

s 表示累计暴露量。先验证书中的闭式解，再用叙事与实证之比确定峰值。
公式在整个实轴上光滑，物理解取 s ≥ 0 的部分。
-/

@[expose] public section

open Real Set Filter
open scoped Topology
noncomputable section
namespace FieldModel

/-- a、c 分别控制实证和叙事的衰减，b 是从实证到叙事的单向耦合。 -/
structure TwoModes where
  a : ℝ
  b : ℝ
  c : ℝ
  hc : 0 < c
  hca : c < a
  hb : 0 < b
  bound : b ≤ 2 * √(a * c)

namespace TwoModes
variable (p : TwoModes)

theorem ha : 0 < p.a := p.hc.trans p.hca

theorem gap : 0 < p.a - p.c := sub_pos.mpr p.hca

def x (s : ℝ) : ℝ := exp (-(p.a * s))

def y (s : ℝ) : ℝ := p.b / (p.a - p.c) * (exp (-(p.c * s)) - p.x s)

def peak : ℝ := log (p.a / p.c) / (p.a - p.c)

def total (s : ℝ) : ℝ := √(p.x s ^ 2 + p.y s ^ 2)

theorem initial : p.x 0 = 1 ∧ p.y 0 = 0 := by simp [x, y]

theorem x_pos (s : ℝ) : 0 < p.x s := exp_pos _

theorem x_deriv (s : ℝ) : HasDerivAt p.x (-p.a * p.x s) s := by
  have h := ((hasDerivAt_id' s).const_mul p.a).neg.exp
  exact h.congr_deriv (by simp only [x, Pi.neg_apply]; ring)

theorem y_deriv (s : ℝ) :
    HasDerivAt p.y (p.b * p.x s - p.c * p.y s) s := by
  have h := ((((hasDerivAt_id' s).const_mul p.c).neg.exp).sub
    (p.x_deriv s)).const_mul (p.b / (p.a - p.c))
  apply h.congr_deriv
  simp only [y, Pi.neg_apply]
  have := p.gap.ne'
  field_simp
  ring

theorem peak_pos : 0 < p.peak :=
  div_pos (log_pos ((one_lt_div p.hc).mpr p.hca)) p.gap

/-- x 始终为正，故可用这一显式比值比较 y 和 x。 -/
def ratio (s : ℝ) : ℝ := p.b / (p.a - p.c) * (exp ((p.a - p.c) * s) - 1)

theorem y_eq (s : ℝ) : p.y s = p.x s * p.ratio s := by
  have h : exp (-(p.c * s)) = p.x s * exp ((p.a - p.c) * s) := by
    rw [x, ← exp_add]
    congr 1
    ring
  rw [y, ratio, h]
  ring

theorem ratio_strictMono : StrictMono p.ratio := by
  intro u v huv
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv p.gap)) _)
    (div_pos p.hb p.gap)

theorem ratio_peak : p.ratio p.peak = p.b / p.c := by
  have hc := p.hc.ne'
  have hg := p.gap.ne'
  rw [ratio, peak, mul_div_cancel₀ _ hg, exp_log (div_pos p.ha p.hc)]
  field_simp

/-- y' 的符号只由当前比值和峰值处的比值决定。 -/
theorem slope (s : ℝ) :
    deriv p.y s = (p.x s * p.c) * (p.ratio p.peak - p.ratio s) := by
  rw [(p.y_deriv s).deriv, p.y_eq, p.ratio_peak]
  have := p.hc.ne'
  field_simp

theorem rising : StrictMonoOn p.y (Iic p.peak) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact fun s _ => (p.y_deriv s).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Iic, mem_Iio] at hs
    rw [p.slope]
    exact mul_pos (mul_pos (p.x_pos s) p.hc) (sub_pos.mpr (p.ratio_strictMono hs))

theorem falling : StrictAntiOn p.y (Ici p.peak) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun s _ => (p.y_deriv s).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici, mem_Ioi] at hs
    rw [p.slope]
    exact mul_neg_of_pos_of_neg (mul_pos (p.x_pos s) p.hc)
      (sub_neg.mpr (p.ratio_strictMono hs))

theorem unique_peak {s : ℝ} (hs : s ≠ p.peak) : p.y s < p.y p.peak := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact p.rising h.le le_rfl h
  · exact p.falling le_rfl h.le h

theorem peak_height :
    p.y p.peak = p.b / p.a * (p.c / p.a) ^ (p.c / (p.a - p.c)) := by
  have ha := p.ha.ne'
  have hc := p.hc.ne'
  have hg := p.gap.ne'
  have hx : p.x p.peak = exp (-(p.c * p.peak)) * (p.c / p.a) := by
    have h : -(p.a * p.peak) = -(p.c * p.peak) - log (p.a / p.c) := by
      rw [peak]
      field_simp
      ring
    rw [x, h, exp_sub, exp_log (div_pos p.ha p.hc), div_eq_mul_inv, inv_div]
  rw [p.y_eq, p.ratio_peak, hx, rpow_def_of_pos (div_pos p.hc p.ha)]
  have h : log (p.c / p.a) * (p.c / (p.a - p.c)) = -(p.c * p.peak) := by
    rw [peak, log_div hc ha, log_div ha hc]
    ring
  rw [h]
  field_simp

theorem transient : Tendsto p.y atTop (𝓝 0) := by
  have h (d : ℝ) (hd : 0 < d) : Tendsto (fun s => exp (-(d * s))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
  simpa only [sub_zero, mul_zero] using!
    ((h p.c p.hc).sub (h p.a p.ha)).const_mul (p.b / (p.a - p.c))

/-- 总模长平方的负半导数。 -/
def loss (u v : ℝ) : ℝ := p.a * u ^ 2 - p.b * u * v + p.c * v ^ 2

/-- 配方时保留平方项，以便处理上限 b = 2√(ac) 取等的情况。 -/
theorem loss_bound (u v : ℝ) :
    (p.b * u - 2 * p.c * v) ^ 2 ≤ 4 * p.c * p.loss u v := by
  have h : 0 ≤ 4 * p.a * p.c - p.b ^ 2 := by
    have hb := pow_le_pow_left₀ p.hb.le p.bound 2
    rw [mul_pow, sq_sqrt (mul_pos p.ha p.hc).le] at hb
    linarith only [hb]
  unfold loss
  linarith only [mul_nonneg h (sq_nonneg u)]

theorem loss_nonneg (u v : ℝ) : 0 ≤ p.loss u v :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (p.loss_bound u v))
    (mul_pos (by norm_num) p.hc)

/-- 对任何二维解都成立，因而也适用于两个解之差。 -/
theorem energy_deriv {f g : ℝ → ℝ} {s : ℝ}
    (hf : HasDerivAt f (-p.a * f s) s)
    (hg : HasDerivAt g (p.b * f s - p.c * g s) s) :
    HasDerivAt (fun t => f t ^ 2 + g t ^ 2) (-2 * p.loss (f s) (g s)) s := by
  apply ((hf.fun_pow 2).add (hg.fun_pow 2)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, loss]
  ring

/-- 给定初值 (1,0)，任意解在区间内都与闭式解一致。 -/
theorem solution_unique {f g : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : ContinuousOn f (Icc 0 v)) (hg : ContinuousOn g (Icc 0 v))
    (h₀ : f 0 = 1 ∧ g 0 = 0)
    (h : ∀ s ∈ Ioo 0 v, HasDerivAt f (-p.a * f s) s ∧
      HasDerivAt g (p.b * f s - p.c * g s) s) :
    f v = p.x v ∧ g v = p.y v := by
  have hx : Continuous p.x := continuous_iff_continuousAt.mpr fun s =>
    (p.x_deriv s).continuousAt
  have hy : Continuous p.y := continuous_iff_continuousAt.mpr fun s =>
    (p.y_deriv s).continuousAt
  have hd (s : ℝ) (hs : s ∈ interior (Icc 0 v)) :
      HasDerivAt (fun t => (f t - p.x t) ^ 2 + (g t - p.y t) ^ 2)
        (-2 * p.loss (f s - p.x s) (g s - p.y s)) s := by
    rw [interior_Icc] at hs
    apply p.energy_deriv (f := f - p.x) (g := g - p.y)
    · apply ((h s hs).1.sub (p.x_deriv s)).congr_deriv
      simp only [Pi.sub_apply]; ring
    · apply ((h s hs).2.sub (p.y_deriv s)).congr_deriv
      simp only [Pi.sub_apply]; ring
  have hanti : AntitoneOn (fun t => (f t - p.x t) ^ 2 + (g t - p.y t) ^ 2)
      (Icc 0 v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((hf.sub hx.continuousOn).pow 2).add ((hg.sub hy.continuousOn).pow 2))
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hd s hs).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (p.loss_nonneg _ _)
  have hle := hanti (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  simp only [h₀.1, h₀.2, p.initial.1, p.initial.2, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero] at hle
  constructor
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hle) (sq_nonneg _)))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hle) (sq_nonneg _)))

/-- 只有 y/x = b/(2c) 时损失才可能为零，严格递增的比值至多经过它一次。 -/
theorem ratio_of_zero_loss {s : ℝ} (h : p.loss (p.x s) (p.y s) = 0) :
    p.ratio s = p.b / (2 * p.c) := by
  have hle := p.loss_bound (p.x s) (p.y s)
  rw [h, mul_zero] at hle
  have he := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  rw [p.y_eq] at he
  apply (eq_div_iff (mul_pos (by norm_num : (0 : ℝ) < 2) p.hc).ne').mpr
  apply mul_left_cancel₀ (p.x_pos s).ne'
  linarith only [he]

/-- 即使在临界耦合下，总模长也严格下降。若出现一段平台，
其内部每一点的损失都会为零，与比值的严格单调性矛盾。 -/
theorem total_strictAnti : StrictAnti p.total := by
  let F := fun t => p.x t ^ 2 + p.y t ^ 2
  have hd (s : ℝ) : HasDerivAt F (-2 * p.loss (p.x s) (p.y s)) s :=
    p.energy_deriv (p.x_deriv s) (p.y_deriv s)
  have hanti : Antitone F := antitone_of_hasDerivAt_nonpos hd fun s =>
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (p.loss_nonneg _ _)
  intro u v huv
  apply sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine lt_of_le_of_ne (hanti huv.le) ?_
  intro he
  have flat (s : ℝ) (hs : s ∈ Ioo u v) : p.ratio s = p.b / (2 * p.c) := by
    have hc : HasDerivAt F 0 s := by
      apply (hasDerivAt_const s (F u)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact le_antisymm (hanti ht.1.le) (he.symm.le.trans (hanti ht.2.le))
    apply p.ratio_of_zero_loss
    linarith only [(hd s).unique hc]
  obtain ⟨s, hus, hsv⟩ := exists_between huv
  obtain ⟨t, hst, htv⟩ := exists_between hsv
  exact (p.ratio_strictMono hst).ne
    ((flat s ⟨hus, hsv⟩).trans (flat t ⟨hus.trans hst, htv⟩).symm)

/-- 附录命题 A.4。峰值唯一、非零，总模长在物理区间上严格下降。 -/
theorem proposition_A4 :
    StrictAntiOn p.total (Ici 0) ∧ 0 < p.peak ∧ 0 < p.y p.peak ∧
    (∀ s ∈ Ici (0 : ℝ), s ≠ p.peak → p.y s < p.y p.peak) ∧
    p.y p.peak = p.b / p.a * (p.c / p.a) ^ (p.c / (p.a - p.c)) := by
  have h := p.unique_peak p.peak_pos.ne
  rw [p.initial.2] at h
  exact ⟨p.total_strictAnti.strictAntiOn _, p.peak_pos, h, fun _ _ hs => p.unique_peak hs,
    p.peak_height⟩

end TwoModes
end FieldModel
