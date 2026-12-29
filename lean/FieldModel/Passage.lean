module

public import FieldModel.RationalBounds
public import FieldModel.Scaling
public import FieldModel.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 第八章 · 高场下两个正存量之间的穿越时间

令 b = 0.4 R − 8。R = 15、25 时 b = −2、2，二次式 15u² + 2bu + 1
均可写成 ((15u+b)²+11)/15。分离变量所得原函数以年计，
沿无量纲时间 τ = γt 的轨迹以速率 −5 下降。
-/

@[expose] public section
open Set Real
noncomputable section
namespace FieldModel.ChapterEight
open RationalBounds

/-- 取 K = α = 1、Eₛ = 0.2 实现 u₀ = 0.2。 -/
def book (κ : ℝ) (hk : 0 < κ) : UniformModel where
  K := 1
  E := 0.2
  α := 1
  γ := 0.2
  κ := κ
  θ := 0.25
  hK := by norm_num
  hE := by norm_num
  hα := by norm_num
  hγ := by norm_num
  hκ := hk
  ht := by norm_num
  ht1 := by norm_num

abbrev base := book 0.008 (by norm_num)
abbrev p := base.model

def shift (R : ℝ) := 0.4*R - 8
def D (b x : ℝ) := ((15*x+b)^2 + 11)/15
def U (b x : ℝ) := x^2 / D b x
def clock (b x : ℝ) := 10 * log (U b x) + (100-20*b) * angle (15*x+b)
def years (b x y : ℝ) := clock b x - clock b y

variable {b x R t : ℝ} {y : ℝ → ℝ}

theorem D_pos (b x : ℝ) : 0 < D b x := by unfold D; positivity

theorem velocity (hb : (shift R)^2 = 4) (x : ℝ) :
    p.f (base.damping R) x = -(x * D (shift R) x) / (20*x + 4) := by
  have h : p.H (base.damping R) x = -D (shift R) x / 20 := by
    rw [p.H_eq]
    norm_num [p, base, book, UniformModel.model, UniformModel.damping, D, shift] at hb ⊢
    linarith only [hb]
  rw [Fold.f, h, Fold.q, show p.d = 0.2 by norm_num [p, base, book, UniformModel.model]]
  rw [show 20*x + 4 = 20*(x+0.2) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem clock_deriv (hb : b^2 = 4) (hx : 0 < x) :
    HasDerivAt (clock b) (5*(20*x+4)/(x * D b x)) x := by
  have hd := D_pos b x
  have hi := hasDerivAt_id' x
  have hz := (hi.const_mul 15).add_const b
  have hD : HasDerivAt (D b) (2*(15*x+b)) x := by
    apply (((hz.fun_pow 2).add_const 11).div_const 15).congr_deriv
    norm_num
  have hu := (hi.fun_pow 2).div hD hd.ne'
  have hl := hu.log (by exact (div_pos (sq_pos_of_pos hx) hd).ne')
  have ha := (angle_deriv _).comp x hz
  apply ((hl.const_mul 10).add (ha.const_mul (100-20*b))).congr_deriv
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    show 11+(15*x+b)^2 = 15 * D b x by unfold D; ring]
  field_simp
  unfold D
  linarith only [hb]

theorem clock_mono (hb : b^2 = 4) : StrictMonoOn (clock b) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hx => (clock_deriv hb hx).continuousAt.continuousWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(clock_deriv hb hp).deriv]
    exact div_pos (by positivity) (mul_pos hp (D_pos b x))

/-- 在到达任意正存量之前沿轨迹积分，起点仅要求右连续。 -/
theorem elapsed (hb : (shift R)^2 = 4) (hc : p.critical < base.damping R)
    (hy : Orbit (p.f (base.damping R)) y) (ht : 0 < t) (hx : 0 < y t) :
    years (shift R) (y 0) (y t) = 5*t := by
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < y s :=
    hx.trans_le ((Fold.decreasing hc hy).1 hs.1 ht.le hs.2)
  have hcont : ContinuousOn (clock (shift R) ∘ y) (Icc 0 t) := by
    intro s hs
    exact (clock_deriv hb (hp s hs)).continuousAt.comp_continuousWithinAt
      (hy.continuous.mono Icc_subset_Ici_self s hs)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (clock (shift R) ∘ y) (-5) s := by
    have h := hp s (Ioo_subset_Icc_self hs)
    apply ((clock_deriv hb h).comp s (hy.deriv hs.1)).congr_deriv
    rw [velocity hb]
    have := D_pos (shift R) (y s)
    field_simp
  obtain ⟨s, _, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => -5) ht hcont hd
  simp only [Function.comp_apply, sub_zero, eq_div_iff ht.ne'] at he
  unfold years
  linarith

/-- 以年为单位的时刻 T，比较当时存量和任意给定的正目标。 -/
theorem compare_stock (hb : (shift R)^2 = 4) (hc : p.critical < base.damping R)
    (hy : Orbit (p.f (base.damping R)) y) (hx : 0 < x) (hi : x < y 0)
    {T : ℝ} (ht : 0 ≤ T) :
    (T < years (shift R) (y 0) x → x < y (base.γ * T)) ∧
    (years (shift R) (y 0) x < T → y (base.γ * T) < x) := by
  obtain ⟨τ, hτ, he, hs⟩ := Fold.crossing hc hy hx hi
  have h := elapsed hb hc hy hτ (he.symm ▸ hx)
  rw [he] at h
  obtain ⟨ha, hb'⟩ := hs (base.γ*T) (mul_nonneg base.hγ.le ht)
  have hg : base.γ = 0.2 := rfl
  rw [hg] at ha hb' ⊢
  constructor
  · intro ht'; exact ha (by linarith)
  · intro ht'; exact hb' (by linarith)

end FieldModel.ChapterEight
