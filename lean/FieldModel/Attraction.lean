module

public import FieldModel.ScalarFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 一维相线的收敛判据与相对于物理区间的稳定性 -/

@[expose] public section
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace FieldModel

/-- 到目标的距离不超过初始值，并且趋于零。 -/
def Settles (y : ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ t ≥ 0, |y t - c| ≤ |y 0 - c|) ∧ Tendsto y atTop (𝓝 c)

abbrev Orbit (F y : ℝ → ℝ) := Trajectory F (Icc 0 1) y

def Stable (F : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y, Orbit F y → |y 0 - c| < δ → ∀ t ≥ 0, |y t - c| < ε

def AsymptoticallyStable (F : ℝ → ℝ) (c : ℝ) : Prop :=
  F c = 0 ∧ Stable F c ∧ ∃ r > 0, ∀ y, Orbit F y → |y 0 - c| < r → Tendsto y atTop (𝓝 c)

variable {F y : ℝ → ℝ} {K : ℝ≥0} {c r a b : ℝ}

theorem stable_of_settles (he : F c = 0) (hr : 0 < r)
    (h : ∀ y, Orbit F y → |y 0 - c| < r → Settles y c) : AsymptoticallyStable F c := by
  refine ⟨he, fun ε hε => ⟨min ε r, lt_min hε hr, ?_⟩, r, hr,
    fun y hy hi => (h y hy hi).2⟩
  intro y hy hi t ht
  exact ((h y hy (lt_min_iff.mp hi).2).1 t ht).trans_lt (lt_min_iff.mp hi).1

/-- 在紧区间上，若除目标以外向量场处处指向目标，解必然趋向目标。
若距离一直不小于 ε，距离平方的导数就有严格负的统一上界。 -/
theorem Trajectory.settles (hy : Orbit F y) (hl : LipschitzOnWith K F (Icc 0 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) (hi : y 0 ∈ Icc a b)
    (hfa : 0 ≤ F a) (hfb : F b ≤ 0)
    (hs : ∀ u ∈ Icc a b, u ≠ c → (u - c) * F u < 0) : Settles y c := by
  have hab := hi.1.trans hi.2
  have mem (t : ℝ) (ht : 0 ≤ t) : y t ∈ Icc a b :=
    ⟨hy.ge hl ⟨ha, hab.trans hb⟩ hfa hi.1 ht, hy.le hl ⟨ha.trans hab, hb⟩ hfb hi.2 ht⟩
  let W (t : ℝ) := (y t - c) ^ 2
  let D (u : ℝ) := 2 * ((u - c) * F u)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt W (D (y t)) t := by
    apply (((hy.deriv ht).sub_const c).fun_pow 2).congr_deriv
    simp [D, mul_assoc]
  have wc : ContinuousOn W (Ici 0) := (hy.continuous.sub continuousOn_const).pow 2
  have mono : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) wc
    · rw [interior_Ici]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hd t ht).deriv]
      by_cases he : y t = c
      · simp [D, he]
      · exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hs _ (mem t (le_of_lt ht)) he).le
  refine ⟨fun t ht => sq_le_sq.mp (mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht), Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hit : ∃ t ≥ 0, |y t - c| < ε := by
    by_contra! hn
    let s := Icc a b ∩ {u | ε ≤ |u - c|}
    have hc : IsCompact s := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    have sub : s ⊆ Icc (0 : ℝ) 1 := inter_subset_left.trans (Icc_subset_Icc ha hb)
    have dc : ContinuousOn D s := continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).mul (hl.continuousOn.mono sub))
    obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨y 0, hi, hn 0 le_rfl⟩ dc
    have ne : x ≠ c := by
      have hh : ε ≤ |x - c| := hx.2
      exact fun e => hε.not_ge (by simpa [e] using hh)
    have neg : D x < 0 := mul_neg_of_pos_of_neg zero_lt_two (hs _ hx.1 ne)
    obtain ⟨T, ht⟩ := exists_gt (max 0 (W 0 / (-D x)))
    obtain ⟨ht0, ht'⟩ := max_lt_iff.mp ht
    obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope W (fun t => D (y t)) ht0
      (wc.mono Icc_subset_Ici_self) (fun t ht => hd t ht.1)
    have hu0 := hu.1.le
    have bound : D (y u) ≤ D x := hmax ⟨mem u hu0, hn u hu0⟩
    rw [hu', sub_zero, div_le_iff₀ ht0] at bound
    have late := (div_lt_iff₀ (neg_pos.mpr neg)).mp ht'
    have hnT : 0 ≤ W T := sq_nonneg _
    linarith
  obtain ⟨t, ht, hit⟩ := hit
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [Real.dist_eq]
  exact (sq_le_sq.mp (mono ht (ht.trans hu) hu)).trans_lt hit

end FieldModel
