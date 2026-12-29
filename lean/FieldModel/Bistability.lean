module

public import FieldModel.Branches
public import FieldModel.Attraction
import Mathlib.Tactic.Linarith

/-! # 附录命题 A.5 · 非线性稳定性、吸引域与鞍结分岔 -/

@[expose] public section
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace FieldModel.Fold

variable (p : Fold) {μ l h u : ℝ} {y z : ℝ → ℝ}

theorem lipschitz (μ : ℝ) : ∃ K, LipschitzOnWith K (p.f μ) (Icc 0 1) := by
  have hd : ContDiffOn ℝ 1 (p.f μ) (Icc 0 1) := by
    unfold f q H
    fun_prop (disch := intro x hx; exact (add_pos_of_nonneg_of_pos hx.1 p.hd).ne')
  exact hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

/-- 对每个物理初值，解存在于整个非负时间轴。 -/
theorem exists_orbit (hμ : 0 ≤ μ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ y, y 0 = u ∧ Orbit (p.f μ) y :=
  Trajectory.exists_unit (p.lipschitz μ).choose_spec (p.zero μ).ge (p.one hμ) hu

theorem orbit_unique (hy : Orbit (p.f μ) y) (hz : Orbit (p.f μ) z) (hi : y 0 = z 0) :
    EqOn y z (Ici 0) :=
  fun _ ht => hy.unique hz (p.lipschitz μ).choose_spec le_rfl hi ht

theorem fixed (hy : Orbit (p.f μ) y) (he : p.f μ (y 0) = 0) :
    ∀ t ≥ 0, y t = y 0 :=
  fun _ ht => p.orbit_unique hy (Trajectory.constant (hy.mem 0 le_rfl) he) rfl ht

private theorem goes_low (hy : Orbit (p.f μ) y)
    (hn : ∀ x, 0 < x → x ≤ y 0 → p.f μ x < 0) : Settles y 0 := by
  have hi := hy.mem 0 le_rfl
  have hf : p.f μ (y 0) ≤ 0 := by
    rcases hi.1.eq_or_lt with e | h
    · rw [← e, p.zero]
    · exact (hn _ h le_rfl).le
  apply hy.settles (p.lipschitz μ).choose_spec le_rfl hi.2 ⟨hi.1, le_rfl⟩ (p.zero μ).ge hf
  intro x hx ne
  have pos := hx.1.lt_of_ne ne.symm
  exact mul_neg_of_pos_of_neg (sub_pos.mpr pos) (hn x pos hx.2)

/-- 吸收态在任意非负阻尼下都局部渐近稳定。 -/
theorem stable_zero (hμ : 0 ≤ μ) : AsymptoticallyStable (p.f μ) 0 := by
  apply stable_of_settles (p.zero μ) (lt_min p.min_pos zero_lt_one)
  intro y hy hi
  have hb := lt_min_iff.mp (lt_of_le_of_lt (le_abs_self _) hi)
  rw [sub_zero] at hb
  apply p.goes_low hy
  intro x hx h
  rw [f, p.H_eq, ← p.min_eq]
  exact mul_neg_of_pos_of_neg (p.q_pos hx) (sub_neg.mpr
    ((mul_neg_of_pos_of_neg (sub_pos.mpr (h.trans_lt hb.2))
      (sub_neg.mpr (mul_lt_mul_of_pos_left (h.trans_lt hb.1) p.gap))).trans_le
      (mul_nonneg hμ hx.le)))

/-- 只要任意靠近门槛的左侧初值都趋零，门槛就不满足 Lyapunov 稳定性。 -/
private theorem unstable (hμ : 0 ≤ μ) (hl : 0 < l) (hl' : l ≤ 1)
    (low : ∀ y, Orbit (p.f μ) y → y 0 < l → Settles y 0) : ¬ Stable (p.f μ) l := by
  intro stable
  have hp := half_pos hl
  obtain ⟨δ, hδ, hs⟩ := stable (l / 2) hp
  obtain ⟨x, hx, hx'⟩ := exists_between (max_lt hl (sub_lt_self l hδ))
  obtain ⟨h0, hclose⟩ := max_lt_iff.mp hx
  obtain ⟨y, he, hy⟩ := p.exists_orbit hμ ⟨h0.le, hx'.le.trans hl'⟩
  have hi : y 0 < l := he ▸ hx'
  have hd : |y 0 - l| < δ := by rw [he, abs_lt]; constructor <;> linarith
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((low y hy hi).2.eventually (gt_mem_nhds hp))).exists
  linarith [(abs_lt.mp (hs y hy hd t ht)).1]

namespace Branches
variable {p} (b : p.Branches μ l h)
include b

theorem to_zero (hy : Orbit (p.f μ) y) (hi : y 0 < l) : Settles y 0 :=
  p.goes_low hy (fun _ hx hxy => b.low hx (hxy.trans_lt hi))

theorem at_threshold (hy : Orbit (p.f μ) y) (hi : y 0 = l) : ∀ t ≥ 0, y t = l := by
  intro t ht
  exact (p.fixed hy (by rw [hi]; exact b.left) t ht).trans hi

theorem to_high (hμ : 0 ≤ μ) (hy : Orbit (p.f μ) y) (hi : l < y 0) : Settles y h := by
  let a := min (y 0) h
  have ha : l < a := lt_min hi b.lt
  have hf : 0 ≤ p.f μ a := by
    rcases (min_le_right (y 0) h).eq_or_lt with he | he
    · exact (he.symm ▸ b.right : p.f μ (min (y 0) h) = 0).ge
    · exact (b.middle ha he).le
  apply hy.settles (p.lipschitz μ).choose_spec (b.pos.trans ha).le le_rfl
    ⟨min_le_left _ _, (hy.mem 0 le_rfl).2⟩ hf (p.one hμ)
  intro x hx ne
  rcases ne.lt_or_gt with hn | hn
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hn) (b.middle (ha.trans_le hx.1) hn)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hn) (b.high hn)

theorem stable_high (hμ : 0 ≤ μ) : AsymptoticallyStable (p.f μ) h := by
  apply stable_of_settles b.right (sub_pos.mpr b.lt)
  intro y hy hd
  exact b.to_high hμ hy (by linarith [(abs_lt.mp hd).1])

theorem unstable_threshold (hμ : 0 ≤ μ) : ¬ Stable (p.f μ) l :=
  p.unstable hμ b.pos (b.lt.le.trans b.upper.2) (fun _ => b.to_zero)

end Branches

/-- 物理区间恰有三个平衡点，从低到高依次稳定、不稳定、稳定。 -/
def Bistable (μ : ℝ) : Prop :=
  ∃ l h, 0 < l ∧ l < h ∧ h ≤ 1 ∧
    (∀ u ∈ Icc (0 : ℝ) 1, p.f μ u = 0 ↔ u = 0 ∨ u = l ∨ u = h) ∧
    AsymptoticallyStable (p.f μ) 0 ∧ ¬ Stable (p.f μ) l ∧ AsymptoticallyStable (p.f μ) h

/-- 附录命题 A.5 的双稳态充要条件。 -/
theorem proposition_A5 (hμ : 0 ≤ μ) :
    p.Bistable μ ↔ p.θ * (1 + p.d) < 1 ∧ μ < p.critical := by
  constructor
  · rintro ⟨l, h, hl, hlh, hh, roots, _, _, high⟩
    exact (p.two_roots_iff hμ).mp ⟨l, h, hl, hlh, hh,
      (roots l ⟨hl.le, hlh.le.trans hh⟩).mpr (Or.inr (Or.inl rfl)), high.1⟩
  · rintro ⟨hv, hc⟩
    obtain ⟨l, h, b⟩ := p.branches hv hμ hc
    exact ⟨l, h, b.pos, b.lt, b.upper.2, fun _ hu => b.equilibria hu.1,
      p.stable_zero hμ, b.unstable_threshold hμ, b.stable_high hμ⟩

/-- 折点处只剩一个正平衡点，从上侧吸引，从下侧排斥。 -/
theorem critical_basins (hv : p.θ * (1 + p.d) < 1) :
    ¬ Stable (p.f p.critical) p.sn ∧
    ∀ y, Orbit (p.f p.critical) y →
      (y 0 < p.sn → Settles y 0) ∧ (p.sn ≤ y 0 → Settles y p.sn) := by
  have hr := (p.sn_range hv).2.le
  have hc := (p.critical_pos hv).le
  have low : ∀ y, Orbit (p.f p.critical) y → y 0 < p.sn → Settles y 0 :=
    fun _ hy hi => p.goes_low hy (fun _ hx h => p.at_fold hx (h.trans_lt hi).ne)
  refine ⟨p.unstable hc p.sn_pos hr low, fun y hy => ⟨low y hy, fun hi => ?_⟩⟩
  apply hy.settles (p.lipschitz _).choose_spec p.sn_pos.le le_rfl
    ⟨hi, (hy.mem 0 le_rfl).2⟩ p.nondegenerate.1.ge (p.one hc)
  intro x hx ne
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (hx.1.lt_of_ne ne.symm))
    (p.at_fold (p.sn_pos.trans_le hx.1) ne)

/-- 超过临界阻尼后，任何物理初值都趋向零。 -/
theorem collapse (hc : p.critical < μ) (hy : Orbit (p.f μ) y) : Settles y 0 :=
  p.goes_low hy (fun _ hx _ => p.above hc hx)

end FieldModel.Fold
