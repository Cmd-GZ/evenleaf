module

public import FieldModel.Diagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 附录推论 A.3 第一条 · 长期故事化

实证占比是实证投影的范数除以总模长。先估计相似变换后的慢分量，
避免直接对原坐标中两个彼此抵消的向量作除法。
-/

@[expose] public section
open Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace FieldModel.Block

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def share (p : Block E F) (w : State E F) (s : ℝ) : ℝ := ‖(p.flow w s).fst‖ / ‖p.flow w s‖

variable {p : Block E F} {X : E →L[ℝ] F} {w : State E F} {β s : ℝ}
  [CompleteSpace E] [CompleteSpace F]

/-- 非零初态在任何有限时刻都保持非零，实证占比的分母有意义。 -/
theorem flow_ne_zero (p : Block E F) (hw : w ≠ 0) (s : ℝ) : p.flow w s ≠ 0 := by
  intro he
  apply hw
  have hc : evolve p.op s (p.flow w s) = w := evolve_cancel p.op s w
  rwa [he, map_zero, eq_comm] at hc

/-- 从慢分量的当前值反推初值，用总模长给出上界。 -/
theorem Separated.slow_bound (h : p.Separated β) (hX : p.sylvester X = p.B)
    (w : State E F) (hs : 0 ≤ s) :
    ‖w.snd + X w.fst‖ ≤ exp (β * s) * ((1 + ‖X‖) * ‖p.flow w s‖) := by
  let z := p.flow w s
  have hz : evolve p.A₂₂ s (z.snd + X z.fst) = w.snd + X w.fst := by
    dsimp only [z]
    rw [slow_flow hX w hs, evolve_cancel]
  calc
    _ = ‖evolve p.A₂₂ s (z.snd + X z.fst)‖ := congrArg norm hz.symm
    _ ≤ exp (β * s) * ‖z.snd + X z.fst‖ := (evolve _ _).le_of_opNorm_le (h.backward_bound hs) _
    _ ≤ exp (β * s) * ((1 + ‖X‖) * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (WithLp.norm_snd_le E z)
        (X.le_opNorm_of_le (WithLp.norm_fst_le E z)))

theorem Separated.share_bound (h : p.Separated β) (hX : p.sylvester X = p.B)
    (hw : w ≠ 0) (hv : w.snd + X w.fst ≠ 0) (hs : 0 ≤ s) :
    p.share w s ≤ (‖w.fst‖ * (1 + ‖X‖) / ‖w.snd + X w.fst‖) * exp ((β - p.a) * s) := by
  have hf : ‖(p.flow w s).fst‖ ≤ exp (-p.a * s) * ‖w.fst‖ := by
    rw [p.fst_flow w hs]
    exact (evolve _ _).le_of_opNorm_le (p.fast_bound hs) _
  rw [share, div_le_iff₀ (norm_pos_iff.mpr (p.flow_ne_zero hw s)), div_mul_eq_mul_div,
    div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hv)]
  refine (mul_le_mul hf (h.slow_bound hX w hs) (norm_nonneg _)
    (mul_nonneg (exp_pos _).le (norm_nonneg _))).trans ?_
  rw [sub_mul, sub_eq_add_neg, exp_add, neg_mul]
  exact le_of_eq (by ring)

/-- 慢分量非零时，实证占比至多按谱间隙给出的指数速率衰减。 -/
theorem Separated.share_bigO (h : p.Separated β) (hX : p.sylvester X = p.B)
    (hw : w ≠ 0) (hv : w.snd + X w.fst ≠ 0) :
    p.share w =O[atTop] (fun t => exp ((β - p.a) * t)) := by
  refine IsBigO.of_bound (‖w.fst‖ * (1 + ‖X‖) / ‖w.snd + X w.fst‖) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hn : 0 ≤ p.share w t := div_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (exp_pos _).le]
  exact h.share_bound hX hw hv ht

/-- 慢分量恰好抵消时，保留书中给出的定量下界。 -/
theorem share_lower (hX : p.sylvester X = p.B) (hw : w ≠ 0)
    (hv : w.snd + X w.fst = 0) (hs : 0 ≤ s) :
    (√(1 + ‖X‖ ^ 2))⁻¹ ≤ p.share w s := by
  let z := p.flow w s
  have hz : z.snd = -(X z.fst) := by
    have he := slow_flow hX w hs
    rw [hv, map_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  have h₀ : 0 < 1 + ‖X‖ ^ 2 := by positivity
  have hle : ‖z‖ ≤ √(1 + ‖X‖ ^ 2) * ‖z.fst‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, hz, norm_neg, mul_pow, sq_sqrt h₀.le,
      add_mul, one_mul, ← mul_pow]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2)
  rw [share, le_div_iff₀ (norm_pos_iff.mpr (p.flow_ne_zero hw s)), ← div_eq_inv_mul,
    div_le_iff₀ (sqrt_pos.mpr h₀), mul_comm]
  exact hle

theorem Separated.share_limit_iff (h : p.Separated β) (hX : p.sylvester X = p.B)
    (hw : w ≠ 0) :
    Tendsto (p.share w) atTop (𝓝 0) ↔ w.snd + X w.fst ≠ 0 := by
  constructor
  · intro ht hv
    have hle : (√(1 + ‖X‖ ^ 2))⁻¹ ≤ (0 : ℝ) :=
      ge_of_tendsto ht ((eventually_ge_atTop 0).mono fun _ hs => share_lower hX hw hv hs)
    exact (not_le.mpr (by positivity)) hle
  · intro hv
    exact (h.share_bigO hX hw hv).trans_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h.gap)))

end FieldModel.Block
