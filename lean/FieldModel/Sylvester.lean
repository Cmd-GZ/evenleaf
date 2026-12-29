module

public import FieldModel.Evolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

/-!
# 附录定理 A.2 · Sylvester 方程

在有界算符空间上作 Bochner 积分。分别从两侧对指数求导，
证明同一个积分给出 Sylvester 算符的右逆和左逆。
-/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace FieldModel.Block

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- X ↦ X A₁₁ − A₂₂ X，是算符空间上的有界线性映射。 -/
def sylvester (p : Block E F) : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E E F).flip p.A₁₁ - ContinuousLinearMap.compL ℝ E F F p.A₂₂

theorem sylvester_apply (p : Block E F) (X : E →L[ℝ] F) (v : E) :
    p.sylvester X v = X (p.A₁₁ v) - p.A₂₂ (X v) := rfl

def kernel (p : Block E F) (Y : E →L[ℝ] F) (u : ℝ) : E →L[ℝ] F :=
  (evolve p.A₂₂ u).comp (Y.comp (evolve (-p.A₁₁) u))

@[simp] theorem kernel_zero (p : Block E F) (Y : E →L[ℝ] F) : p.kernel Y 0 = Y := by
  rw [kernel, evolve_zero, evolve_zero]
  rfl

/-- 在算符范数下积分。去掉端点 0 不影响积分值。 -/
def resolve (p : Block E F) (Y : E →L[ℝ] F) : E →L[ℝ] F :=
  ∫ u in Ioi (0 : ℝ), p.kernel Y u

variable [CompleteSpace E] [CompleteSpace F]

theorem kernel_deriv (p : Block E F) (Y : E →L[ℝ] F) (u : ℝ) :
    HasDerivAt (p.kernel Y) (-(p.sylvester (p.kernel Y u))) u := by
  have hd := (evolve_left p.A₂₂ u).clm_comp
    ((hasDerivAt_const u Y).clm_comp (evolve_right (-p.A₁₁) u))
  apply hd.congr_deriv
  ext v
  change p.A₂₂ (p.kernel Y u v) + evolve p.A₂₂ u
    (0 + Y (evolve (-p.A₁₁) u (-(p.A₁₁ v)))) =
    -(p.kernel Y u (p.A₁₁ v) - p.A₂₂ (p.kernel Y u v))
  rw [zero_add, map_neg, map_neg, map_neg, neg_sub, sub_eq_add_neg]
  rfl

theorem kernel_deriv' (p : Block E F) (Y : E →L[ℝ] F) (u : ℝ) :
    HasDerivAt (p.kernel Y) (-(p.kernel (p.sylvester Y) u)) u := by
  have hd := (evolve_right p.A₂₂ u).clm_comp
    ((hasDerivAt_const u Y).clm_comp (evolve_left (-p.A₁₁) u))
  apply hd.congr_deriv
  ext v
  let x := evolve (-p.A₁₁) u v
  change evolve p.A₂₂ u (p.A₂₂ (Y x)) + evolve p.A₂₂ u (0 + Y (-(p.A₁₁ x))) =
    -(evolve p.A₂₂ u (Y (p.A₁₁ x) - p.A₂₂ (Y x)))
  rw [zero_add, map_neg, map_neg, map_sub, neg_sub, sub_eq_add_neg]

namespace Separated
variable {p : Block E F} {β : ℝ} (h : p.Separated β)
include h

theorem kernel_bound (Y : E →L[ℝ] F) {u : ℝ} (hu : 0 ≤ u) :
    ‖p.kernel Y u‖ ≤ ‖Y‖ * exp ((β - p.a) * u) := by
  calc
    _ ≤ ‖evolve p.A₂₂ u‖ * ‖Y.comp (evolve (-p.A₁₁) u)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ exp (β * u) * (‖Y‖ * exp (-p.a * u)) :=
      mul_le_mul (h.backward_bound hu)
        ((Y.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (p.fast_bound hu) (norm_nonneg _)))
        (norm_nonneg _) (exp_pos _).le
    _ = _ := by rw [sub_mul, sub_eq_add_neg, exp_add, neg_mul]; ring

theorem kernel_integrable (Y : E →L[ℝ] F) :
    IntegrableOn (p.kernel Y) (Ioi (0 : ℝ)) := by
  have hc : Continuous (p.kernel Y) := continuous_iff_continuousAt.mpr fun u =>
    (p.kernel_deriv Y u).continuousAt
  apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr h.gap) 0).const_mul ‖Y‖).mono'
    hc.aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hu => h.kernel_bound Y (le_of_lt hu)

/-- 有限上限的积分在算符范数下趋于所定义的解。 -/
theorem integral_tendsto (Y : E →L[ℝ] F) :
    Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, p.kernel Y u) atTop (𝓝 (p.resolve Y)) :=
  intervalIntegral_tendsto_integral_Ioi _ (h.kernel_integrable Y) tendsto_id

theorem kernel_tendsto (Y : E →L[ℝ] F) : Tendsto (p.kernel Y) atTop (𝓝 0) := by
  have he : Tendsto (fun u => ‖Y‖ * exp ((β - p.a) * u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (sub_neg.mpr h.gap))).const_mul ‖Y‖
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun _ hu => h.kernel_bound Y hu) he)

theorem resolve_bound (Y : E →L[ℝ] F) : ‖p.resolve Y‖ ≤ ‖Y‖ / (p.a - β) := by
  have hi := (integrableOn_exp_mul_Ioi (sub_neg.mpr h.gap) 0).const_mul ‖Y‖
  refine (norm_integral_le_of_norm_le hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => h.kernel_bound Y (le_of_lt hu))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr h.gap), mul_zero, exp_zero,
    show β - p.a = -(p.a - β) by ring, neg_div_neg_eq, ← mul_div_assoc, mul_one]

theorem sylvester_resolve (Y : E →L[ℝ] F) : p.sylvester (p.resolve Y) = Y := by
  have hi := h.kernel_integrable Y
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun u => -(p.sylvester (p.kernel Y u))) (a := 0)
    (fun u _ => p.kernel_deriv Y u) (p.sylvester.integrable_comp hi).neg
    (h.kernel_tendsto Y)
  rw [integral_neg, p.sylvester.integral_comp_comm hi, kernel_zero, zero_sub] at he
  exact neg_injective he

theorem resolve_sylvester (Y : E →L[ℝ] F) : p.resolve (p.sylvester Y) = Y := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun u => -(p.kernel (p.sylvester Y) u)) (a := 0)
    (fun u _ => p.kernel_deriv' Y u) (h.kernel_integrable (p.sylvester Y)).neg
    (h.kernel_tendsto Y)
  rw [integral_neg, kernel_zero, zero_sub] at he
  exact neg_injective he

theorem unique_solution (Y : E →L[ℝ] F) : ∃! X, p.sylvester X = Y := by
  refine ⟨p.resolve Y, h.sylvester_resolve Y, fun X hx => ?_⟩
  exact (h.resolve_sylvester X).symm.trans (congrArg p.resolve hx)

end Separated
end FieldModel.Block
