module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 附录 A.5 · 均匀模型的折叠曲线

θ 是维持再生产的门槛，d 是书中的 u₀。把 f 写成 q 乘以一个二次式 H，
从而可在 u = 0 直接求导，只在分析正平衡点时除以 u。
-/

@[expose] public section
open Set Filter Real
open scoped Topology
noncomputable section
namespace FieldModel

structure Fold where
  θ : ℝ
  d : ℝ
  ht : 0 < θ
  ht1 : θ < 1
  hd : 0 < d

namespace Fold
variable (p : Fold) {u μ : ℝ}

def q (u : ℝ) := u / (u + p.d)
def uMin := p.θ * p.d / (1 - p.θ)
def sn := √p.uMin
def critical := (1 - p.θ) * (1 - p.sn) ^ 2
def H (μ u : ℝ) := (p.critical - μ) * u - (1 - p.θ) * (u - p.sn) ^ 2
def f (μ u : ℝ) := p.q u * p.H μ u
def curve (u : ℝ) := p.H 0 u / u

theorem gap : 0 < 1 - p.θ := sub_pos.mpr p.ht1
theorem min_pos : 0 < p.uMin := div_pos (mul_pos p.ht p.hd) p.gap
theorem sn_pos : 0 < p.sn := sqrt_pos.2 p.min_pos
theorem sn_sq : p.sn ^ 2 = p.uMin := sq_sqrt p.min_pos.le
theorem min_eq : (1 - p.θ) * p.uMin = p.θ * p.d := mul_div_cancel₀ _ p.gap.ne'
theorem sn_eq : (1 - p.θ) * p.sn ^ 2 = p.θ * p.d := by rw [p.sn_sq, p.min_eq]
theorem min_lt_one : p.uMin < 1 ↔ p.θ * (1 + p.d) < 1 := by
  rw [uMin, div_lt_iff₀ p.gap]
  constructor <;> intro h <;> linarith

theorem sn_range (h : p.θ * (1 + p.d) < 1) : p.uMin < p.sn ∧ p.sn < 1 := by
  have hr : p.sn < 1 := (sq_lt_sq₀ p.sn_pos.le zero_le_one).mp
    (by rw [p.sn_sq, one_pow]; exact p.min_lt_one.mpr h)
  exact ⟨by rw [← p.sn_sq, sq]; exact mul_lt_of_lt_one_right p.sn_pos hr, hr⟩

theorem critical_pos (h : p.θ * (1 + p.d) < 1) : 0 < p.critical :=
  mul_pos p.gap (sq_pos_of_pos (sub_pos.mpr (p.sn_range h).2))

theorem q_pos (hu : 0 < u) : 0 < p.q u := div_pos hu (add_pos hu p.hd)

theorem H_eq (μ u : ℝ) :
    p.H μ u = (1 - u) * ((1 - p.θ) * u - p.θ * p.d) - μ * u := by
  unfold H critical
  rw [← p.sn_eq]
  ring

/-- eq:app-nondim。 -/
theorem rhs (μ : ℝ) (hu : 0 ≤ u) :
    p.f μ u = u * ((1 - u) * (p.q u - p.θ) - μ * p.q u) := by
  rw [f, p.H_eq, q]
  have hd := (add_pos_of_nonneg_of_pos hu p.hd).ne'
  field_simp
  ring

@[simp] theorem zero (μ : ℝ) : p.f μ 0 = 0 := by simp [f, q]

theorem one (hμ : 0 ≤ μ) : p.f μ 1 ≤ 0 := by
  rw [p.rhs μ zero_le_one]
  simpa using mul_nonneg hμ (p.q_pos zero_lt_one).le

theorem curve_eq (hu : 0 < u) :
    p.curve u = (1 - u) * (1 - p.θ - p.θ * p.d / u) ∧
    p.curve u = (1 - u) * (1 - p.θ / p.q u) := by
  rw [curve, p.H_eq, q]
  have hd := (add_pos hu p.hd).ne'
  constructor <;> field_simp <;> ring

theorem factored (μ : ℝ) (hu : 0 < u) :
    p.f μ u = u * p.q u * (p.curve u - μ) := by
  rw [f, curve, H, H]
  field_simp
  ring

theorem equilibrium (hu : 0 < u) : p.f μ u = 0 ↔ p.curve u = μ := by
  rw [p.factored μ hu, mul_eq_zero, or_iff_right (mul_pos hu (p.q_pos hu)).ne', sub_eq_zero]

theorem no_damping (hu : 0 < u) : p.f 0 u = 0 ↔ u = p.uMin ∨ u = 1 := by
  rw [f, p.H_eq, zero_mul, sub_zero, mul_eq_zero, or_iff_right (p.q_pos hu).ne',
    mul_eq_zero, sub_eq_zero, sub_eq_zero, ← p.min_eq, mul_right_inj' p.gap.ne',
    eq_comm (a := 1), or_comm]

theorem H_deriv (μ u : ℝ) :
    HasDerivAt (p.H μ) (p.critical - μ - 2 * (1 - p.θ) * (u - p.sn)) u := by
  have hi := hasDerivAt_id' u
  apply ((hi.const_mul (p.critical - μ)).sub
    (((hi.sub_const p.sn).fun_pow 2).const_mul (1 - p.θ))).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- eq:app-sn-eq。 -/
theorem curve_deriv (hu : 0 < u) :
    HasDerivAt p.curve (-(1 - p.θ) + p.θ * p.d / u ^ 2) u := by
  apply ((p.H_deriv 0 u).div (hasDerivAt_id' u) hu.ne').congr_deriv
  rw [H, ← p.sn_eq]
  field_simp
  ring

theorem stationary (hu : 0 < u) : deriv p.curve u = 0 ↔ u = p.sn := by
  rw [(p.curve_deriv hu).deriv, neg_add_eq_zero, eq_div_iff (pow_ne_zero 2 hu.ne'),
    ← p.sn_eq, mul_right_inj' p.gap.ne', sq_eq_sq₀ hu.le p.sn_pos.le]

theorem curve_sn : p.curve p.sn = p.critical := by
  simp [curve, H, p.sn_pos.ne']

theorem q_deriv (hu : 0 ≤ u) :
    HasDerivAt p.q (p.d / (u + p.d) ^ 2) u := by
  have hi := hasDerivAt_id' u
  apply (hi.div (hi.add_const p.d) (add_pos_of_nonneg_of_pos hu p.hd).ne').congr_deriv
  ring

theorem f_deriv (μ : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (p.f μ) (p.d / (u + p.d) ^ 2 * p.H μ u +
      p.q u * (p.critical - μ - 2 * (1 - p.θ) * (u - p.sn))) u :=
  (p.q_deriv hu).mul (p.H_deriv μ u)

theorem eigen_zero (μ : ℝ) : deriv (p.f μ) 0 = -p.θ ∧ deriv (p.f μ) 0 < 0 := by
  have h : deriv (p.f μ) 0 = -p.θ := by
    rw [(p.f_deriv μ le_rfl).deriv, p.H_eq, q]
    have hd := p.hd.ne'
    simp
    field_simp
  exact ⟨h, h ▸ neg_neg_of_pos p.ht⟩

theorem eigen (hu : 0 < u) (he : p.f μ u = 0) :
    deriv (p.f μ) u = u * p.q u * deriv p.curve u := by
  have h := ((hasDerivAt_id' u).mul (p.q_deriv hu.le)).mul ((p.curve_deriv hu).sub_const μ)
  have h' := h.congr_of_eventuallyEq (f₁ := p.f μ)
    ((lt_mem_nhds hu).mono fun _ hx => p.factored μ hx)
  rw [h'.deriv, (p.equilibrium hu).mp he, (p.curve_deriv hu).deriv]
  simp

/-- 在非零平衡点，斜率的符号仅取决于该点位于折点的哪一侧。 -/
theorem eigen_sign (hu : 0 < u) (he : p.f μ u = 0) :
    (0 < deriv (p.f μ) u ↔ u < p.sn) ∧ (deriv (p.f μ) u < 0 ↔ p.sn < u) := by
  have hp := mul_pos hu (p.q_pos hu)
  have hn (x : ℝ) : u * p.q u * x < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hp (b := x) (c := 0))
  rw [p.eigen hu he, (p.curve_deriv hu).deriv, mul_pos_iff_of_pos_left hp,
    hn, neg_add_eq_sub, sub_pos, sub_neg, lt_div_iff₀ (sq_pos_of_pos hu),
    div_lt_iff₀ (sq_pos_of_pos hu), ← p.sn_eq, mul_lt_mul_iff_right₀ p.gap,
    mul_lt_mul_iff_right₀ p.gap, sq_lt_sq₀ hu.le p.sn_pos.le, sq_lt_sq₀ p.sn_pos.le hu.le]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem second_sn :
    deriv (deriv (p.f p.critical)) p.sn = -2 * p.θ * p.d * p.q p.sn / p.sn ^ 2 := by
  have hx := p.sn_pos
  have hq := (hasDerivAt_const p.sn p.d).div
    (((hasDerivAt_id' p.sn).add_const p.d).fun_pow 2) (pow_ne_zero 2 (add_pos hx p.hd).ne')
  have hg := (((hasDerivAt_id' p.sn).sub_const p.sn).const_mul
    (2 * (1 - p.θ))).const_sub (p.critical - p.critical)
  have hh := (hq.mul (p.H_deriv p.critical p.sn)).add ((p.q_deriv hx.le).mul hg)
  have hd := hh.congr_of_eventuallyEq (f₁ := deriv (p.f p.critical))
    ((lt_mem_nhds hx).mono fun _ hu => (p.f_deriv _ hu.le).deriv)
  rw [hd.deriv]
  simp [H]
  field_simp
  linarith only [congrArg (fun x => x * p.q p.sn) p.sn_eq]

/-- 临界点的一阶导数为零，参数导数与二阶导数都严格为负。 -/
theorem nondegenerate :
    p.f p.critical p.sn = 0 ∧ deriv (p.f p.critical) p.sn = 0 ∧
    deriv (fun μ => p.f μ p.sn) p.critical = -p.sn * p.q p.sn ∧
    deriv (fun μ => p.f μ p.sn) p.critical < 0 ∧
    deriv (deriv (p.f p.critical)) p.sn < 0 := by
  have he := (p.equilibrium p.sn_pos).mpr p.curve_sn
  have hd : deriv (fun μ => p.f μ p.sn) p.critical = -p.sn * p.q p.sn := by
    have h := (((hasDerivAt_id' p.critical).const_sub p.critical).mul_const p.sn).sub_const
      ((1 - p.θ) * (p.sn - p.sn) ^ 2)
    change deriv (fun μ => p.q p.sn * p.H μ p.sn) _ = _
    unfold H
    rw [(h.const_mul (p.q p.sn)).deriv]
    ring
  have hq := p.q_pos p.sn_pos
  refine ⟨he, ?_, hd, hd.symm ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr p.sn_pos) hq, ?_⟩
  · rw [p.eigen p.sn_pos he, (p.stationary p.sn_pos).mpr rfl, mul_zero]
  · rw [p.second_sn]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) p.ht) p.hd) hq) (sq_pos_of_pos p.sn_pos)

end Fold
end FieldModel
