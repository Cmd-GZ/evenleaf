module

import FieldModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A.3 的过渡情形

取 A₁₁ = diag(3,4)，A₂₂ = 2，B = (1,2)，初态 x₀ = (1,−1)，y₀ = 0。
积分解 X = (1,1) 满足 Xx₀ = 0，但 Bx₀ = −1。叙事在某时刻非零，
总模长最终归零，实证占比始终有正下界。
-/

open FieldModel Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Checks.Transition

abbrev Pair := State ℝ ℝ

def A : Pair →L[ℝ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (((3 : ℝ) • WithLp.fstL 2 ℝ ℝ ℝ).prod ((4 : ℝ) • WithLp.sndL 2 ℝ ℝ ℝ))

def C : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

def B : Pair →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ + (2 : ℝ) • WithLp.sndL 2 ℝ ℝ ℝ

def X : Pair →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ + WithLp.sndL 2 ℝ ℝ ℝ

def model : Block Pair ℝ where
  A₁₁ := A
  A₂₂ := C
  B := B
  a := 3
  c := 2
  ha := by norm_num
  hc := by norm_num
  fact x := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
    change _ ≤ 3 * x.fst * x.fst + 4 * x.snd * x.snd
    linarith only [sq_nonneg x.snd]
  myth y := by
    rw [Real.norm_eq_abs, sq_abs, Real.inner_apply]
    change _ ≤ 2 * y * y
    exact le_of_eq (by ring)
  bound := by
    have hb : ‖B‖ ≤ 3 := by
      apply B.opNorm_le_bound (by norm_num)
      intro x
      change ‖x.fst + 2 * x.snd‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [WithLp.norm_fst_le ℝ x, WithLp.norm_snd_le ℝ x]
    refine hb.trans ?_
    rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact Real.le_sqrt_of_sq_le (by norm_num)

theorem sep : model.Separated 2 := by
  refine ⟨by change (2 : ℝ) < 3; norm_num, fun y => ?_⟩
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
  change 2 * y * y ≤ _
  exact le_of_eq (by ring)

theorem sol : model.sylvester X = model.B := by
  apply ContinuousLinearMap.ext
  intro x
  change 3 * x.fst + 4 * x.snd - 2 * (x.fst + x.snd) = x.fst + 2 * x.snd
  ring

def w : State Pair ℝ := WithLp.toLp 2 (WithLp.toLp 2 (1, -1), 0)

example : model.resolve model.B = X :=
  (sep.unique_solution _).unique (sep.sylvester_resolve _) sol

example :
    (∃ s > 0, (model.flow w s).snd ≠ 0) ∧
    (∀ s ≥ 0, (√(1 + ‖X‖ ^ 2))⁻¹ ≤ model.share w s) ∧
    ¬ Tendsto (model.share w) atTop (𝓝 0) ∧
    Tendsto (fun s => ‖model.flow w s‖) atTop (𝓝 0) := by
  have hw : w ≠ 0 := fun he => one_ne_zero (α := ℝ)
    (congrArg (fun z : State Pair ℝ => z.fst.fst) he)
  have hy : w.snd = 0 := rfl
  have hx : X w.fst = 0 := add_neg_cancel (1 : ℝ)
  have hn : w.fst ∉ model.uncoupled := by
    intro h
    have he : (1 : ℝ) + 2 * (-1) = 0 := model.uncoupled_le_ker h
    norm_num at he
  obtain ⟨h₁, h₂⟩ := Block.transient_myth sol hw hy hx hn
  exact ⟨h₁, h₂, fun h => (sep.share_limit_iff sol hw).mp h (by rw [hy, hx, add_zero]),
    model.tendsto_norm_zero _⟩

end Checks.Transition
