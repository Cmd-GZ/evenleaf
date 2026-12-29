module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 第三章 · 驻留场的单向棘轮

E 已经沿个体轨迹取值，k 是书中的耦合速率 λ。每段只在内部要求可导，
这样环境场发生跳变时，相邻两段在端点处只需对齐驻留场的值。
-/

@[expose] public section

open Set Filter Real
open scoped Topology
noncomputable section
namespace FieldModel.Ratchet

/-- 对应 eq:ch3-ratchet。初值另外指定，以便把一段的终值接到下一段。 -/
structure SolvesOn (E k R : ℝ → ℝ) (I : Set ℝ) : Prop where
  continuous : ContinuousOn R I
  rate : ∀ t ∈ interior I, 0 ≤ k t
  ode : ∀ t ∈ interior I, HasDerivAt R (k t * max (E t - R t) 0) t

variable {E k R S : ℝ → ℝ} {I : Set ℝ}

/-- 任意非负耦合速率下，即使环境场退潮，驻留场也不会下降。 -/
theorem SolvesOn.monotone (h : SolvesOn E k R I) (hI : Convex ℝ I) :
    MonotoneOn R I := by
  apply monotoneOn_of_deriv_nonneg hI h.continuous
  · exact fun t ht => (h.ode t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(h.ode t ht).deriv]
    exact mul_nonneg (h.rate t ht) (le_max_right _ _)

/-- 同一环境、同一耦合速率下，两条轨迹之间的距离不会增大。 -/
theorem SolvesOn.distance_sq (h : SolvesOn E k R I) (g : SolvesOn E k S I)
    (hI : Convex ℝ I) : AntitoneOn (fun t => (R t - S t) ^ 2) I := by
  have hd := fun t (ht : t ∈ interior I) => ((h.ode t ht).sub (g.ode t ht)).pow 2
  apply antitoneOn_of_deriv_nonpos hI ((h.continuous.sub g.continuous).pow 2)
  · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t ht).deriv]
    simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rcases le_total (R t) (S t) with hrs | hsr
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hrs))
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left hrs _) le_rfl) (h.rate t ht)))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hsr))
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left hsr _) le_rfl) (h.rate t ht)))

/-- 在一个区间内指定初值，就唯一确定了初始时刻之后的解。 -/
theorem SolvesOn.unique (h : SolvesOn E k R I) (g : SolvesOn E k S I)
    (hI : Convex ℝ I) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v)
    (h₀ : R u = S u) : R v = S v := by
  have hle := h.distance_sq g hI hu hv huv
  simp only [h₀, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- 外界不超过既有水位时，常值轨迹满足方程。 -/
theorem constant_of_low {r : ℝ} (hk : ∀ t ∈ interior I, 0 ≤ k t)
    (hE : ∀ t ∈ interior I, E t ≤ r) : SolvesOn E k (fun _ => r) I := by
  refine ⟨continuousOn_const, hk, fun t ht => ?_⟩
  rw [max_eq_right (sub_nonpos.mpr (hE t ht)), mul_zero]
  exact hasDerivAt_const t r

/-- 外界一直不超过初值时，驻留场保持初值。外界本身可以随时间变化。 -/
theorem SolvesOn.hold (h : SolvesOn E k R I) (hI : Convex ℝ I)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v)
    (hE : ∀ t ∈ interior I, E t ≤ R u) : R v = R u :=
  h.unique (constant_of_low h.rate hE) hI hu hv huv rfl

/-- 耦合暂停时，外界的高场尖峰也不能改变驻留场。 -/
theorem SolvesOn.freeze (h : SolvesOn E k R I) (hI : Convex ℝ I)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v)
    (hk : ∀ t ∈ interior I, k t = 0) : R v = R u := by
  have hc : SolvesOn E k (fun _ => R u) I := by
    refine ⟨continuousOn_const, h.rate, fun t ht => ?_⟩
    rw [hk t ht, zero_mul]
    exact hasDerivAt_const t (R u)
  exact h.unique hc hI hu hv huv rfl

/-- 对应 eq:ch3-exact。e 和 l 是这一段的环境场强和耦合速率。 -/
def segment (e l r t₀ : ℝ) : ℝ → ℝ :=
  if r < e then fun t => e - (e - r) * exp (-(l * (t - t₀))) else fun _ => r

@[simp] theorem segment_initial (e l r t₀ : ℝ) : segment e l r t₀ t₀ = r := by
  unfold segment
  split <;> simp

/-- 高场支永远从下方接近 e，所以微分方程中的截断项等于剩余差值。 -/
theorem segment_solves (e l r t₀ : ℝ) (hl : 0 ≤ l) (I : Set ℝ) :
    SolvesOn (fun _ => e) (fun _ => l) (segment e l r t₀) I := by
  by_cases hr : r < e
  · have hd (t : ℝ) : HasDerivAt (segment e l r t₀)
        (l * max (e - segment e l r t₀ t) 0) t := by
      simp only [segment, ite_eq_left hr, sub_sub_cancel]
      rw [max_eq_left (mul_nonneg (sub_nonneg.mpr hr.le) (exp_pos _).le)]
      have h := ((((hasDerivAt_id' t).sub_const t₀).const_mul l).neg.exp.const_mul
        (e - r)).const_sub e
      convert h using 1
      simp only [Pi.neg_apply]
      ring
    exact ⟨fun t _ => (hd t).continuousAt.continuousWithinAt, fun _ _ => hl, fun t _ => hd t⟩
  · simp only [segment, ite_eq_right hr]
    exact constant_of_low (fun _ _ => hl) (fun _ _ => le_of_not_gt hr)

/-- 任何满足该段初值问题的解都取书中的解析值。 -/
theorem SolvesOn.exact_value {e l u v : ℝ}
    (h : SolvesOn (fun _ => e) (fun _ => l) R I) (hl : 0 ≤ l)
    (hI : Convex ℝ I) (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
    R v = segment e l (R u) u v :=
  h.unique (segment_solves e l (R u) u hl I) hI hu hv huv (segment_initial ..).symm

/-- 第三章的最大值近似在单段上的精确误差。 -/
theorem envelope_error (e l r t₀ t : ℝ) :
    max r e - segment e l r t₀ t = max (e - r) 0 * exp (-(l * (t - t₀))) := by
  by_cases hr : r < e
  · rw [segment, ite_eq_left hr, max_eq_right hr.le, max_eq_left (sub_nonneg.mpr hr.le),
      sub_sub_cancel]
  · have h := le_of_not_gt hr
    rw [segment, ite_eq_right hr, max_eq_left h, max_eq_right (sub_nonpos.mpr h), zero_mul, sub_self]

/-- 快速耦合或长时间暴露的共同条件是 λΔt 趋向正无穷。 -/
theorem tendsto_envelope {α : Type*} {F : Filter α} {l t : α → ℝ} (e r t₀ : ℝ)
    (h : Tendsto (fun i => l i * (t i - t₀)) F atTop) :
    Tendsto (fun i => segment e (l i) r t₀ (t i)) F (𝓝 (max r e)) := by
  have hlim := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (max (e - r) 0)
  have hf (i : α) : segment e (l i) r t₀ (t i) =
      max r e - max (e - r) 0 * exp (-(l i * (t i - t₀))) := by
    rw [← envelope_error, sub_sub_cancel]
  simp_rw [hf]
  simpa only [mul_zero, sub_zero, Function.comp_def] using hlim.const_sub (max r e)

/-- 对任意矩形尖峰，一阶估计也是实际抬升量的上界。 -/
theorem pulse_bound (e l r t₀ t : ℝ) :
    segment e l r t₀ t - r ≤ l * max (e - r) 0 * (t - t₀) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(l * (t - t₀))))
    (le_max_right (e - r) 0)
  have he : max r e = r + max (e - r) 0 := by
    rcases le_total r e with hr | hr
    · rw [max_eq_right hr, max_eq_left (sub_nonneg.mpr hr)]
      ring
    · rw [max_eq_left hr, max_eq_right (sub_nonpos.mpr hr), add_zero]
  linarith only [he, envelope_error e l r t₀ t, h]

end FieldModel.Ratchet
