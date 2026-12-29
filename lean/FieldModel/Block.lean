module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 附录定理 A.1 · 整体增生性与长期渐近归零

从书中证明第一步的两个二次型下界出发。使用 L² 直和范数。
另取加权能量 4‖x‖² + ‖y‖² 证明衰减，避免临界耦合下把非负误读为严格正定。
-/

@[expose] public section

open Filter Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace FieldModel

/-- 实证空间 E 和叙事空间 F 的正交直和。 -/
abbrev State (E F : Type*) := WithLp 2 (E × F)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 两个对角块的下界用它们在证明中实际需要的二次型不等式表示。 -/
structure Block (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  A₁₁ : E →L[ℝ] E
  A₂₂ : F →L[ℝ] F
  B : E →L[ℝ] F
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  fact : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪A₁₁ x, x⟫
  myth : ∀ y, c * ‖y‖ ^ 2 ≤ ⟪A₂₂ y, y⟫
  bound : ‖B‖ ≤ 2 * √(a * c)

namespace Block
variable (p : Block E F)

/-- 有界算符 A(x,y) = (A₁₁x, A₂₂y − Bx)。 -/
def op : State E F →L[ℝ] State E F :=
  let L := WithLp.fstL 2 ℝ E F
  let R := WithLp.sndL 2 ℝ E F
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    ((p.A₁₁.comp L).prod (p.A₂₂.comp R - p.B.comp L))

theorem quadratic (w : State E F) :
    ⟪p.op w, w⟫ = ⟪p.A₁₁ w.fst, w.fst⟫ + ⟪p.A₂₂ w.snd, w.snd⟫ - ⟪p.B w.fst, w.snd⟫ := by
  change ⟪p.A₁₁ w.fst, w.fst⟫ + ⟪p.A₂₂ w.snd - p.B w.fst, w.snd⟫ = _
  rw [inner_sub_left, ← add_sub_assoc]

theorem cross (x : E) (y : F) :
    ⟪p.B x, y⟫ ≤ 2 * (√p.a * ‖x‖) * (√p.c * ‖y‖) := by
  calc
    _ ≤ ‖p.B x‖ * ‖y‖ := real_inner_le_norm _ _
    _ ≤ ‖p.B‖ * ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right (p.B.le_opNorm x) (norm_nonneg _)
    _ ≤ 2 * √(p.a * p.c) * ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right p.bound (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [sqrt_mul p.ha.le]; ring

/-- 增生性，包括耦合恰好达到上限的情形。 -/
theorem accretive (w : State E F) : 0 ≤ ⟪p.op w, w⟫ := by
  rw [p.quadratic]
  have h := sq_nonneg (√p.a * ‖w.fst‖ - √p.c * ‖w.snd‖)
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt p.ha.le, sq_sqrt p.hc.le] at h
  linarith only [h, p.fact w.fst, p.myth w.snd, p.cross w.fst w.snd]

def energy (w : State E F) : ℝ := ‖w‖ ^ 2 + 3 * ‖w.fst‖ ^ 2

/-- 加权后，即使在增生边界上，耗散也可以从下方控制整个能量。 -/
theorem weighted_bound (w : State E F) :
    min p.a p.c * energy w ≤ 2 * (⟪p.op w, w⟫ + 3 * ⟪p.A₁₁ w.fst, w.fst⟫) := by
  rw [energy, WithLp.prod_norm_sq_eq_of_L2, p.quadratic]
  have h := sq_nonneg (2 * (√p.a * ‖w.fst‖) - √p.c * ‖w.snd‖)
  simp only [sub_sq, mul_pow, sq_sqrt p.ha.le, sq_sqrt p.hc.le] at h
  have hx := mul_le_mul_of_nonneg_right (min_le_left p.a p.c) (sq_nonneg ‖w.fst‖)
  have hy := mul_le_mul_of_nonneg_right (min_le_right p.a p.c) (sq_nonneg ‖w.snd‖)
  linarith only [h, hx, hy, p.fact w.fst, p.myth w.snd, p.cross w.fst w.snd]

-- 在 L² 直和的算符空间上显式使用算符范数诱导的环拓扑。
local instance : IsTopologicalRing (State E F →L[ℝ] State E F) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (State E F →L[ℝ] State E F) _

/-- 累计暴露 s 对应的无外源解。 -/
def flow (w : State E F) (s : ℝ) : State E F := NormedSpace.exp (s • (-p.op)) w

@[simp] theorem flow_zero (w : State E F) : p.flow w 0 = w := by
  simp [flow, NormedSpace.exp_zero]

variable [CompleteSpace E] [CompleteSpace F]

theorem flow_deriv (w : State E F) (s : ℝ) :
    HasDerivAt (p.flow w) (-(p.op (p.flow w s))) s := by
  have h := (hasDerivAt_exp_smul_const' (-p.op) s).clm_apply (hasDerivAt_const s w)
  rw [map_zero, add_zero] at h
  exact h

theorem norm_sq_deriv (w : State E F) (s : ℝ) :
    HasDerivAt (fun t => ‖p.flow w t‖ ^ 2) (-2 * ⟪p.op (p.flow w s), p.flow w s⟫) s := by
  apply (p.flow_deriv w s).norm_sq.congr_deriv
  rw [inner_neg_right, real_inner_comm]
  ring

theorem antitone_norm (w : State E F) : Antitone (fun s => ‖p.flow w s‖) := by
  have h : Antitone (fun s => ‖p.flow w s‖ ^ 2) :=
    antitone_of_hasDerivAt_nonpos (p.norm_sq_deriv w) fun s =>
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (p.accretive _)
  intro u v huv
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h huv)

theorem energy_deriv (w : State E F) (s : ℝ) :
    HasDerivAt (fun t => energy (p.flow w t))
      (-2 * (⟪p.op (p.flow w s), p.flow w s⟫ +
        3 * ⟪p.A₁₁ (p.flow w s).fst, (p.flow w s).fst⟫)) s := by
  have hx : HasDerivAt (fun t => (p.flow w t).fst) (-(p.A₁₁ (p.flow w s).fst)) s := by
    have h := (WithLp.fstL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (p.flow_deriv w s)
    rw [map_neg] at h
    exact h
  apply ((p.norm_sq_deriv w s).add (hx.norm_sq.const_mul 3)).congr_deriv
  rw [inner_neg_right, real_inner_comm (p.A₁₁ _)]
  ring

/-- 乘以积分因子后，加权能量单调不增。 -/
theorem antitone_weighted (w : State E F) :
    Antitone (fun s => exp (min p.a p.c * s) * energy (p.flow w s)) := by
  let m := min p.a p.c
  have hd (s : ℝ) := (((hasDerivAt_id' s).const_mul m).exp).mul (p.energy_deriv w s)
  refine antitone_of_hasDerivAt_nonpos hd ?_
  intro s
  have h := mul_le_mul_of_nonneg_left (p.weighted_bound (p.flow w s)) (exp_pos (m * s)).le
  dsimp only [m, Pi.zero_apply] at h ⊢
  linarith only [h]

/-- 独立于 Duhamel 展开的指数上界，足以推出长期归零。 -/
theorem decay_bound (w : State E F) {s : ℝ} (hs : 0 ≤ s) :
    ‖p.flow w s‖ ^ 2 ≤ exp (-(min p.a p.c * s)) * energy w := by
  have h := p.antitone_weighted w hs
  simp only [mul_zero, exp_zero, one_mul, flow_zero] at h
  refine le_trans (show ‖p.flow w s‖ ^ 2 ≤ energy (p.flow w s) from
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))) ?_
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _), mul_comm]
  exact h

theorem tendsto_norm_zero (w : State E F) :
    Tendsto (fun s => ‖p.flow w s‖) atTop (𝓝 0) := by
  have hm := lt_min p.ha p.hc
  have he : Tendsto (fun s => exp (-(min p.a p.c * s)) * energy w) atTop (𝓝 0) := by
    simpa only [zero_mul] using!
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)).mul_const (energy w)
  have hsq : Tendsto (fun s => ‖p.flow w s‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      ((eventually_ge_atTop 0).mono fun _ hs => p.decay_bound w hs) he
  simpa only [sqrt_sq (norm_nonneg _), sqrt_zero] using hsq.sqrt

/-- 附录定理 A.1 的三个结论。 -/
theorem theorem_A1 :
    (∀ w, 0 ≤ ⟪p.op w, w⟫) ∧
    ∀ w, AntitoneOn (fun s => ‖p.flow w s‖) (Set.Ici 0) ∧
      Tendsto (fun s => ‖p.flow w s‖) atTop (𝓝 0) :=
  ⟨p.accretive, fun w => ⟨(p.antitone_norm w).antitoneOn _, p.tendsto_norm_zero w⟩⟩

end Block
end FieldModel
