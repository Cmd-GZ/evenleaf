module

public import FieldModel.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 附录 A.5 · 物理区间内的平衡点与相线 -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace FieldModel.Fold

variable (p : Fold) {μ u l h : ℝ}

/-- 两个正平衡点，包含零阻尼时的右端点 1。 -/
structure Branches (μ l h : ℝ) : Prop where
  lower : l ∈ Ico p.uMin p.sn
  upper : h ∈ Ioc p.sn 1
  left : p.f μ l = 0
  right : p.f μ h = 0

theorem branches (hv : p.θ * (1 + p.d) < 1) (hμ : 0 ≤ μ) (hc : μ < p.critical) :
    ∃ l h, p.Branches μ l h := by
  obtain ⟨ha, hb⟩ := p.sn_range hv
  have hc' : Continuous (p.H μ) := continuous_iff_continuousAt.mpr fun u =>
    (p.H_deriv μ u).continuousAt
  have hm : p.H μ p.uMin ≤ 0 := by
    rw [p.H_eq, p.min_eq, sub_self, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hμ p.min_pos.le)
  have h1 : p.H μ 1 ≤ 0 := by simpa [p.H_eq] using hμ
  have hr : 0 < p.H μ p.sn := by
    simpa [H] using mul_pos (sub_pos.mpr hc) p.sn_pos
  obtain ⟨l, hl, el⟩ := intermediate_value_Icc ha.le hc'.continuousOn (show 0 ∈ _ from ⟨hm, hr.le⟩)
  obtain ⟨h, hh, eh⟩ := intermediate_value_Icc' hb.le hc'.continuousOn (show 0 ∈ _ from ⟨h1, hr.le⟩)
  refine ⟨l, h, ⟨hl.1, hl.2.lt_of_ne ?_⟩, ⟨hh.1.lt_of_ne ?_, hh.2⟩, ?_, ?_⟩
  · exact fun he => hr.ne' (he ▸ el)
  · exact fun he => hr.ne' (he.symm ▸ eh)
  · simp [f, el]
  · simp [f, eh]

/-- 当阻尼趋近临界值时，物理区间内任一正平衡支都趋近同一个折点。
允许沿任意序列在两支之间切换。 -/
theorem coalescence {ι : Type*} {L : Filter ι} {m x : ι → ℝ}
    (hm : Tendsto m L (𝓝 p.critical))
    (he : ∀ᶠ i in L, x i ∈ Ioc (0 : ℝ) 1 ∧ p.f (m i) (x i) = 0) :
    Tendsto x L (𝓝 p.sn) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ := sub_lt_self p.critical (mul_pos p.gap (sq_pos_of_pos hε))
  filter_upwards [hm.eventually (lt_mem_nhds hδ), he] with i hi h
  have hx := h.1.1
  have hh : p.H (m i) (x i) = 0 := (mul_eq_zero.mp h.2).resolve_left (p.q_pos hx).ne'
  have eq := sub_eq_zero.mp hh
  have hn : 0 ≤ p.critical - m i :=
    nonneg_of_mul_nonneg_left (eq.symm ▸ mul_nonneg p.gap.le (sq_nonneg _)) hx
  have hlt : (x i - p.sn) ^ 2 < ε ^ 2 := by
    apply (mul_lt_mul_iff_right₀ p.gap).mp
    rw [← eq]
    exact (mul_le_of_le_one_right hn h.1.2).trans_lt (by linarith only [hi])
  rw [Real.dist_eq, ← abs_of_pos hε]
  exact sq_lt_sq.mp hlt

theorem above (hc : p.critical < μ) (hu : 0 < u) : p.f μ u < 0 :=
  mul_neg_of_pos_of_neg (p.q_pos hu) (sub_neg.mpr
    ((mul_neg_of_neg_of_pos (sub_neg.mpr hc) hu).trans_le (mul_nonneg p.gap.le (sq_nonneg _))))

theorem at_fold (hu : 0 < u) (hne : u ≠ p.sn) : p.f p.critical u < 0 := by
  apply mul_neg_of_pos_of_neg (p.q_pos hu)
  simpa [H] using mul_pos p.gap (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- 参数条件不满足时，开区间内处处下降。μ = 0 时仍须保留端点 1。 -/
theorem below_viability (hv : 1 ≤ p.θ * (1 + p.d)) (hμ : 0 ≤ μ) (hu : 0 < u)
    (hu' : u < 1) : p.f μ u < 0 := by
  have hm := le_of_not_gt (mt p.min_lt_one.mp hv.not_gt)
  rw [f, p.H_eq, ← p.min_eq]
  exact mul_neg_of_pos_of_neg (p.q_pos hu) (sub_neg.mpr
    ((mul_neg_of_pos_of_neg (sub_pos.mpr hu')
      (sub_neg.mpr (mul_lt_mul_of_pos_left (hu'.trans_le hm) p.gap))).trans_le
        (mul_nonneg hμ hu.le)))

theorem two_roots_iff (hμ : 0 ≤ μ) :
    (∃ l h, 0 < l ∧ l < h ∧ h ≤ 1 ∧ p.f μ l = 0 ∧ p.f μ h = 0) ↔
      p.θ * (1 + p.d) < 1 ∧ μ < p.critical := by
  constructor
  · rintro ⟨l, h, hl, hlh, hh, el, eh⟩
    refine ⟨lt_of_not_ge fun hv => (p.below_viability hv hμ hl (hlh.trans_le hh)).ne el, ?_⟩
    rcases lt_trichotomy μ p.critical with hlt | rfl | hgt
    · exact hlt
    · by_cases he : l = p.sn
      · exact False.elim ((p.at_fold (hl.trans hlh) (he ▸ hlh.ne')).ne eh)
      · exact False.elim ((p.at_fold hl he).ne el)
    · exact False.elim ((p.above hgt hl).ne el)
  · rintro ⟨hv, hc⟩
    obtain ⟨l, h, b⟩ := p.branches hv hμ hc
    exact ⟨l, h, p.min_pos.trans_le b.lower.1, b.lower.2.trans b.upper.1, b.upper.2, b.left, b.right⟩

namespace Branches
variable {p} (b : p.Branches μ l h)
include b

theorem pos : 0 < l := p.min_pos.trans_le b.lower.1
theorem lt : l < h := b.lower.2.trans b.upper.1
theorem slopes : 0 < deriv (p.f μ) l ∧ deriv (p.f μ) h < 0 :=
  ⟨(p.eigen_sign b.pos b.left).1.mpr b.lower.2,
   (p.eigen_sign (b.pos.trans b.lt) b.right).2.mpr b.upper.1⟩

theorem factor (u : ℝ) : p.f μ u = p.q u * ((1 - p.θ) * (u - l) * (h - u)) := by
  have el : p.H μ l = 0 := (mul_eq_zero.mp b.left).resolve_left (p.q_pos b.pos).ne'
  have eh : p.H μ h = 0 := (mul_eq_zero.mp b.right).resolve_left (p.q_pos (b.pos.trans b.lt)).ne'
  have hs : (h - l) * (p.critical - μ - (1 - p.θ) * (h + l - 2 * p.sn)) = 0 := by
    unfold H at el eh
    linarith only [el, eh]
  have he := (mul_eq_zero.mp hs).resolve_left (sub_pos.mpr b.lt).ne'
  rw [f]
  congr 1
  unfold H at el ⊢
  linarith only [el, congrArg (fun x => (u - l) * x) he]

theorem equilibria (hu : 0 ≤ u) : p.f μ u = 0 ↔ u = 0 ∨ u = l ∨ u = h := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rw [b.factor, mul_eq_zero, or_iff_right (p.q_pos hu).ne', mul_eq_zero, mul_eq_zero,
    or_iff_right p.gap.ne', sub_eq_zero, sub_eq_zero, or_iff_right hu.ne', eq_comm (a := h)]

theorem low (hu : 0 < u) (hl : u < l) : p.f μ u < 0 := by
  rw [b.factor]
  exact mul_neg_of_pos_of_neg (p.q_pos hu) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg p.gap (sub_neg.mpr hl)) (sub_pos.mpr (hl.trans b.lt)))

theorem middle (hl : l < u) (hh : u < h) : 0 < p.f μ u := by
  rw [b.factor]
  exact mul_pos (p.q_pos (b.pos.trans hl))
    (mul_pos (mul_pos p.gap (sub_pos.mpr hl)) (sub_pos.mpr hh))

theorem high (hh : h < u) : p.f μ u < 0 := by
  rw [b.factor]
  exact mul_neg_of_pos_of_neg (p.q_pos ((b.pos.trans b.lt).trans hh))
    (mul_neg_of_pos_of_neg (mul_pos p.gap (sub_pos.mpr (b.lt.trans hh))) (sub_neg.mpr hh))

end Branches
end FieldModel.Fold
