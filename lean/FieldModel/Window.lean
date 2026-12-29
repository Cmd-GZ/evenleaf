module

public import FieldModel.Bistability

/-!
# 第二章 · 高场窗口与退潮后的恢复

把驻留场跃升、退潮看作外部指定的两个常参数阶段。切换时技术存量连续。
-/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace FieldModel.Fold

variable {p : Fold} {μ ν l h : ℝ} {y : ℝ → ℝ}

/-- 高场一直持续时存量不增，在仍为正的任何一段严格下降。 -/
theorem decreasing (hc : p.critical < ν) (hy : Orbit (p.f ν) y) :
    AntitoneOn y (Ici 0) ∧ ∀ t ≥ 0, 0 < y t → StrictAntiOn y (Icc 0 t) := by
  have mono : AntitoneOn y (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hy.continuous
    · rw [interior_Ici]
      exact fun t ht => (hy.deriv ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hy.deriv ht).deriv]
      rcases (hy.mem t (le_of_lt ht)).1.eq_or_lt with he | hp
      · rw [← he, p.zero]
      · exact (p.above hc hp).le
  refine ⟨mono, fun t ht hp => ?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hy.continuous.mono Icc_subset_Ici_self)
  rw [interior_Icc]
  intro a ha
  rw [(hy.deriv ha.1).deriv]
  exact p.above hc (hp.trans_le (mono ha.1.le ht ha.2.le))

/-- 任一正门槛若低于初值，就在有限的唯一时刻被穿过。 -/
theorem crossing (hc : p.critical < ν) (hy : Orbit (p.f ν) y) (hl : 0 < l) (hi : l < y 0) :
    ∃ τ > 0, y τ = l ∧ ∀ t ≥ 0, (t < τ → l < y t) ∧ (τ < t → y t < l) := by
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((p.collapse hc hy).2.eventually (gt_mem_nhds hl))).exists
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc' ht (hy.continuous.mono Icc_subset_Ici_self)
    (show l ∈ _ from ⟨ht'.le, hi.le⟩)
  have hτ' := hτ.1.lt_of_ne (fun e => hi.ne (e ▸ he.symm))
  have strict := (decreasing hc hy).2
  refine ⟨τ, hτ', he, fun s hs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← he]
    exact strict τ hτ.1 (he.symm ▸ hl) ⟨hs, h.le⟩ ⟨hτ.1, le_rfl⟩ h
  · by_contra! hn
    exact hn.not_gt ((strict s hs (hl.trans_le hn) ⟨hτ.1, h.le⟩ ⟨hs, le_rfl⟩ h).trans_eq he)

/-- 从同一高场轨迹的不同时间点恢复低场，分别回升、停在门槛、趋零。
退潮段以切换时刻为时间零点。 -/
theorem Branches.window (b : p.Branches μ l h) (hμ : 0 ≤ μ)
    (hc : p.critical < ν) (hy : Orbit (p.f ν) y) (hi : l < y 0) :
    ∃ τ > 0, y τ = l ∧ ∀ t ≥ 0, ∀ z, Orbit (p.f μ) z → z 0 = y t →
      (t < τ → Settles z h) ∧ (t = τ → ∀ s ≥ 0, z s = l) ∧ (τ < t → Settles z 0) := by
  obtain ⟨τ, hτ, he, hs⟩ := crossing hc hy b.pos hi
  refine ⟨τ, hτ, he, fun t ht z hz ez => ?_⟩
  exact ⟨fun h => b.to_high hμ hz (((hs t ht).1 h).trans_eq ez.symm),
    fun h => b.at_threshold hz (ez.trans (h.symm ▸ he)),
    fun h => b.to_zero hz (ez.trans_lt ((hs t ht).2 h))⟩

end FieldModel.Fold
