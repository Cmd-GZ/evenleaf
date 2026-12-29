module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 第八章 · 对数和反正切增量的有理数界

令 s = k z²，以 z P(s)/Q(s) 近似从 0 到 z 的 1/(1+kx²) 积分。
取八阶连分式的有理近似，直接检查导数的相对误差恒等式。
在 |s| ≤ 2/5 上误差至多 1/200000，无须假定浮点运算精度。
-/

@[expose] public section
open Set Real
noncomputable section
namespace FieldModel.RationalBounds

def P (s : ℝ) := 2027025 + 3108105*s + 1327095*s^2 + 136431*s^3
def Q (s : ℝ) := 2027025 + 3783780*s + 2182950*s^2 + 396900*s^3 + 11025*s^4
def approx (k z : ℝ) := z * P (k*z^2) / Q (k*z^2)

private def P' (s : ℝ) := 3108105 + 2654190*s + 409293*s^2
private def Q' (s : ℝ) := 3783780 + 4365900*s + 1190700*s^2 + 44100*s^3
private def err (s : ℝ) := 1625702400 * s^8 / Q s ^ 2

private theorem deriv_P (s : ℝ) : HasDerivAt P (P' s) s := by
  have h := hasDerivAt_id' s
  apply ((((h.const_mul 3108105).const_add 2027025).add
    ((h.fun_pow 2).const_mul 1327095)).add ((h.fun_pow 3).const_mul 136431)).congr_deriv
  norm_num [P']
  ring

private theorem deriv_Q (s : ℝ) : HasDerivAt Q (Q' s) s := by
  have h := hasDerivAt_id' s
  apply (((((h.const_mul 3783780).const_add 2027025).add
    ((h.fun_pow 2).const_mul 2182950)).add ((h.fun_pow 3).const_mul 396900)).add
    ((h.fun_pow 4).const_mul 11025)).congr_deriv
  norm_num [Q']
  ring

private theorem denominator {s : ℝ} (hs : -0.4 ≤ s) : 500000 ≤ Q s := by
  unfold Q
  linarith only [hs, mul_nonneg (sq_nonneg s) (show 0 ≤ 2182950 + 396900*s by linarith),
    sq_nonneg (s^2)]

private theorem error_bound {s : ℝ} (hs : |s| ≤ 0.4) :
    0 ≤ err s ∧ err s ≤ 0.000005 := by
  have hd := denominator (abs_le.mp hs).1
  have hd' := (sq_le_sq₀ (by norm_num) (by linarith : 0 ≤ Q s)).mpr hd
  have hn : s^8 ≤ (0.4 : ℝ)^8 := by
    simpa only [Even.pow_abs (by decide : Even 8)] using pow_le_pow_left₀ (abs_nonneg s) hs 8
  unfold err
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Q s))).mpr ?_⟩
  linarith only [hd', hn]

private theorem identity (s : ℝ) :
    (1+s) * ((P s + 2*s*P' s) * Q s - 2*s*P s*Q' s) = Q s^2 - 1625702400*s^8 := by
  unfold P P' Q Q'
  ring

private theorem approx_deriv {k x : ℝ} (hs : |k*x^2| ≤ 0.4) :
    HasDerivAt (approx k) ((1 - err (k*x^2)) / (1 + k*x^2)) x := by
  have hq : Q (k*x^2) ≠ 0 := by linarith [denominator (abs_le.mp hs).1]
  have hd : 1 + k*x^2 ≠ 0 := by linarith [(abs_le.mp hs).1]
  have hx := hasDerivAt_id' x
  have ht := (hx.fun_pow 2).const_mul k
  have hp := (deriv_P _).comp x ht
  have hq' := (deriv_Q _).comp x ht
  apply ((hx.mul hp).div hq' hq).congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, err]
  field_simp
  linarith only [identity (k*x^2)]

private theorem increasing {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (h : ∀ x ∈ Icc a b, ∃ d ≥ 0, HasDerivAt f d x) : f a ≤ f b := by
  have hc : ContinuousOn f (Icc a b) := by
    intro x hx
    obtain ⟨d, _, hd⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro x hx
      obtain ⟨d, _, hd⟩ := h x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd, he⟩ := h x (interior_subset hx)
      exact he.deriv.symm ▸ hd
  exact hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le

private theorem enclose {a b k : ℝ} {G Z : ℝ → ℝ} (hab : a < b) (ha : Z a = 0)
    (bounds : ∀ x ∈ Icc a b, |k * Z x^2| ≤ 0.4)
    (rate : ∀ x ∈ Icc a b, ∃ d ≥ 0, HasDerivAt G d x ∧
      HasDerivAt Z (d * (1 + k * Z x^2)) x) :
    approx k (Z b) ≤ G b - G a ∧ 0.999995 * (G b - G a) ≤ approx k (Z b) := by
  let A := approx k ∘ Z
  have h0 : A a = 0 := by simp [A, ha, approx]
  have h (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ d e, HasDerivAt G d x ∧ HasDerivAt A e x ∧ e ≤ d ∧ 0.999995*d ≤ e := by
    obtain ⟨d, hd, hg, hz⟩ := rate x hx
    obtain ⟨hlo, hhi⟩ := error_bound (bounds x hx)
    refine ⟨d, (1 - err (k * Z x^2))*d, hg, ?_, ?_, ?_⟩
    · apply ((approx_deriv (bounds x hx)).comp x hz).congr_deriv
      have hne : 1 + k * Z x^2 ≠ 0 := by linarith [(abs_le.mp (bounds x hx)).1]
      field_simp
    · linarith only [mul_nonneg hlo hd]
    · linarith only [mul_le_mul_of_nonneg_right hhi hd]
  have h₁ : G a - A a ≤ G b - A b := by
    apply increasing (f := fun x => G x - A x) hab
    intro x hx
    obtain ⟨d, e, hg, he, he', _⟩ := h x hx
    exact ⟨_, sub_nonneg.mpr he', hg.sub he⟩
  have h₂ : A a - 0.999995*G a ≤ A b - 0.999995*G b := by
    apply increasing (f := fun x => A x - 0.999995*G x) hab
    intro x hx
    obtain ⟨d, e, hg, he, _, he'⟩ := h x hx
    exact ⟨_, sub_nonneg.mpr he', he.sub (hg.const_mul _)⟩
  change A b ≤ _ ∧ _ ≤ A b
  constructor <;> linarith

variable {a b : ℝ}

/-- 对数在正区间上的增量。限制端点之比，保证换元后的 |z| ≤ 3/5。 -/
theorem log_step (ha : 0 < a) (hab : a < b) (hb : b ≤ 4*a) :
    2 * approx (-1) ((b-a)/(b+a)) ≤ log b - log a ∧
    0.999995 * (log b - log a) ≤ 2 * approx (-1) ((b-a)/(b+a)) := by
  let Z := fun x : ℝ => (x-a)/(x+a)
  suffices approx (-1) (Z b) ≤ log b / 2 - log a / 2 ∧
      0.999995 * (log b / 2 - log a / 2) ≤ approx (-1) (Z b) by
    unfold Z at this
    constructor <;> linarith
  apply enclose (G := fun x => log x / 2) hab (by simp [Z])
  · intro x hx
    have hp := ha.trans_le hx.1
    have hz : 0 ≤ Z x := div_nonneg (sub_nonneg.mpr hx.1) (add_pos hp ha).le
    have hu : Z x ≤ 0.6 := (div_le_iff₀ (add_pos hp ha)).mpr (by linarith [hx.2])
    rw [neg_one_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    linarith only [(sq_le_sq₀ hz (by norm_num)).mpr hu]
  · intro x hx
    have hp := ha.trans_le hx.1
    refine ⟨x⁻¹ / 2, by positivity, (hasDerivAt_log hp.ne').div_const 2, ?_⟩
    have hi := hasDerivAt_id' x
    apply ((hi.sub_const a).div (hi.add_const a) (add_pos hp ha).ne').congr_deriv
    unfold Z
    field_simp
    ring

/-- 缩放反正切的导数是有理函数。 -/
def angle (x : ℝ) := arctan (x / √11) / √11

theorem angle_deriv (x : ℝ) : HasDerivAt angle (1/(11+x^2)) x := by
  have h := (hasDerivAt_id' x).div_const (√11)
  apply (((hasDerivAt_arctan _).comp x h).div_const (√11)).congr_deriv
  have hs : (√11 : ℝ)^2 = 11 := sq_sqrt (by norm_num)
  rw [div_pow, hs]
  field_simp
  nlinarith [congrArg (fun y : ℝ => y * x^2) hs]

/-- 直接比较反正切的导数，避免在反正切加法公式里选取分支。 -/
theorem angle_step (hab : a < b) (hd : 0 < 11 + a*b)
    (hb : b-a ≤ 0.19*(11+a*b)) :
    approx 11 ((b-a)/(11+a*b)) ≤ angle b - angle a ∧
    0.999995 * (angle b - angle a) ≤ approx 11 ((b-a)/(11+a*b)) := by
  let Z := fun x : ℝ => (x-a)/(11+a*x)
  have pos (x : ℝ) (hx : x ∈ Icc a b) : 0 < 11 + a*x := by
    rcases le_total 0 a with h | h
    · linarith [mul_nonneg h (h.trans hx.1)]
    · linarith [mul_le_mul_of_nonpos_left hx.2 h]
  apply enclose (Z := Z) hab (by simp [Z])
  · intro x hx
    have hz : 0 ≤ Z x := div_nonneg (sub_nonneg.mpr hx.1) (pos x hx).le
    have hu : Z x ≤ 0.19 := by
      apply le_trans (b := (b-a)/(11+a*b)) _ ((div_le_iff₀ hd).mpr hb)
      apply (div_le_div_iff₀ (pos x hx) hd).mpr
      linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 11+a^2 by positivity)]
    rw [abs_of_nonneg (by positivity : 0 ≤ 11 * Z x^2)]
    linarith only [(sq_le_sq₀ hz (by norm_num)).mpr hu]
  · intro x hx
    refine ⟨_, by positivity, angle_deriv x, ?_⟩
    have hi := hasDerivAt_id' x
    apply ((hi.sub_const a).div ((hi.const_mul a).const_add 11) (pos x hx).ne').congr_deriv
    have hp := pos x hx
    unfold Z
    field_simp
    ring

end FieldModel.RationalBounds
