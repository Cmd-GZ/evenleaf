module

public import FieldModel.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 附录 A.2、A.3 共用的算符指数估计

对任意有界算符 T，evolve T t 表示 exp(tT)。正负号放在 T 上，
使实证块的正向衰减和叙事块的反向增长可以共用同一条估计。
-/

@[expose] public section
open Filter Set Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace FieldModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def evolve (T : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • T)

@[simp] theorem evolve_zero (T : E →L[ℝ] E) : evolve T 0 = 1 := by
  simp [evolve, NormedSpace.exp_zero]

variable [CompleteSpace E]

theorem evolve_left (T : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (evolve T) (T * evolve T t) t :=
  hasDerivAt_exp_smul_const' T t

theorem evolve_right (T : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (evolve T) (evolve T t * T) t :=
  hasDerivAt_exp_smul_const T t

theorem evolve_deriv (T : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun u => evolve T u v) (T (evolve T t v)) t := by
  have hd := (evolve_left T t).clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero] at hd
  exact hd

theorem evolve_cancel (T : E →L[ℝ] E) (t : ℝ) (v : E) :
    evolve T t (evolve (-T) t v) = v := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  change (NormedSpace.exp (t • T) * NormedSpace.exp (t • (-T))) v = v
  rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]
  rfl

/-- 向前演化的解可用反向指数还原，时间只需取非负值。 -/
theorem evolve_solution (T : E →L[ℝ] E) {f : ℝ → E}
    (h : ∀ t ≥ 0, HasDerivAt f (T (f t)) t) {s : ℝ} (hs : 0 ≤ s) :
    f s = evolve T s (f 0) := by
  let g := fun t => evolve (-T) t (f t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g 0 t := by
    apply ((evolve_right (-T) t).clm_apply (h t ht)).congr_deriv
    change evolve (-T) t (-(T (f t))) + evolve (-T) t (T (f t)) = 0
    rw [map_neg, neg_add_cancel]
  have he : g s = g 0 := constant_of_has_deriv_right_zero (a := 0) (b := s)
    (f := g) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
  dsimp only [g] at he
  rw [evolve_zero] at he
  exact (evolve_cancel T s (f s)).symm.trans (congrArg (evolve T s) he)

/-- 二次型上界控制算符指数的范数。 -/
theorem norm_evolve_le (T : E →L[ℝ] E) {b : ℝ}
    (hb : ∀ x, ⟪T x, x⟫ ≤ b * ‖x‖ ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    ‖evolve T s‖ ≤ exp (b * s) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro v
  have hd (t : ℝ) := (((hasDerivAt_id' t).const_mul (-2 * b)).exp).mul
    (evolve_deriv T v t).norm_sq
  have hanti : Antitone (fun t => exp (-2 * b * t) * ‖evolve T t v‖ ^ 2) := by
    refine antitone_of_hasDerivAt_nonpos hd ?_
    intro t
    simp only [Pi.zero_apply, real_inner_comm (T _)]
    linarith only [mul_le_mul_of_nonneg_left (hb (evolve T t v)) (exp_pos (-2 * b * t)).le]
  have h := hanti hs
  simp only [mul_zero, exp_zero, one_mul, evolve_zero] at h
  change exp (-2 * b * s) * ‖evolve T s v‖ ^ 2 ≤ ‖v‖ ^ 2 at h
  rw [show -2 * b * s = -(b * s + b * s) by ring, exp_neg, exp_add,
    ← div_eq_inv_mul, div_le_iff₀ (mul_pos (exp_pos _) (exp_pos _))] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow, sq (exp _), mul_comm]
  exact h

/-- 将叙事块的谱上界转化为二次型上界。 -/
theorem upper_of_spectrum (C : E →L[ℝ] E) (hC : IsSelfAdjoint C)
    {b : ℝ} (hb : ∀ r ∈ spectrum ℝ C, r ≤ b) (x : E) : ⟪C x, x⟫ ≤ b * ‖x‖ ^ 2 := by
  have h (r : ℝ) (hr : r ∈ spectrum ℝ (-C)) : -b ≤ r := by
    rw [← spectrum.neg_eq, Set.mem_neg] at hr
    exact neg_le.mp (hb _ hr)
  have hq := quadratic_of_spectrum (-C) hC.neg h x
  change -b * ‖x‖ ^ 2 ≤ ⟪-(C x), x⟫ at hq
  rwa [inner_neg_left, neg_mul, neg_le_neg_iff] at hq

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace Block

/-- β 是叙事块的一个上界。取谱上确界便得到书中的间隙。 -/
structure Separated (p : Block E F) (β : ℝ) : Prop where
  gap : β < p.a
  upper : ∀ y, ⟪p.A₂₂ y, y⟫ ≤ β * ‖y‖ ^ 2

variable {p : Block E F} {β : ℝ}

theorem fast_bound (p : Block E F) {s : ℝ} (hs : 0 ≤ s) :
    ‖evolve (-p.A₁₁) s‖ ≤ exp (-p.a * s) := by
  apply norm_evolve_le _ _ hs
  intro x
  change ⟪-(p.A₁₁ x), x⟫ ≤ _
  rw [inner_neg_left, neg_mul, neg_le_neg_iff]
  exact p.fact x

omit [CompleteSpace E] in
theorem Separated.backward_bound [CompleteSpace F] (h : p.Separated β) {s : ℝ} (hs : 0 ≤ s) :
    ‖evolve p.A₂₂ s‖ ≤ exp (β * s) :=
  norm_evolve_le _ h.upper hs

end Block
end FieldModel
