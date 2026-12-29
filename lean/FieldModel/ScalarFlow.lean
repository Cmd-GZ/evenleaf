module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# 一维自治方程的正向解

先在有界闭区间上控制向量场，再常值延拓到两端。用 Picard–Lindelöf
在任意有限时间窗内解延拓方程，由唯一性拼接，最后用边界处的方向去掉延拓。
-/

@[expose] public section
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace FieldModel

/-- 从 t = 0 起始，允许在起点只取右导数。 -/
structure Trajectory (F : ℝ → ℝ) (s : Set ℝ) (y : ℝ → ℝ) : Prop where
  mem : ∀ t ≥ 0, y t ∈ s
  ode : ∀ t ≥ 0, HasDerivWithinAt y (F (y t)) (Ici 0) t

namespace Trajectory
variable {F y z : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0} {a t c : ℝ}

theorem continuous (hy : Trajectory F s y) : ContinuousOn y (Ici 0) :=
  fun t ht => (hy.ode t ht).continuousWithinAt

theorem deriv (hy : Trajectory F s y) (ht : 0 < t) : HasDerivAt y (F (y t)) t :=
  (hy.ode t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem right (hy : Trajectory F s y) (ht : 0 ≤ t) :
    HasDerivWithinAt y (F (y t)) (Ici t) t :=
  (hy.ode t ht).mono (Ici_subset_Ici.mpr ht)

theorem unique (hy : Trajectory F s y) (hz : Trajectory F s z) (hl : LipschitzOnWith K F s)
    (ha : 0 ≤ a) (he : y a = z a) (ht : a ≤ t) : y t = z t := by
  have sub : Icc a t ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => s)
    (fun _ _ => hl) (hy.continuous.mono sub) (fun _ hx => hy.right (ha.trans hx.1))
    (fun _ hx => hy.mem _ (ha.trans hx.1)) (hz.continuous.mono sub)
    (fun _ hx => hz.right (ha.trans hx.1)) (fun _ hx => hz.mem _ (ha.trans hx.1)) he ⟨ht, le_rfl⟩

theorem constant (hc : c ∈ s) (he : F c = 0) : Trajectory F s (fun _ => c) where
  mem _ _ := hc
  ode t _ := he.symm ▸ (hasDerivAt_const t c).hasDerivWithinAt

/-- 解不能穿过平衡点，也不能越过向量场指向区间内部的上界。 -/
theorem le (hy : Trajectory F s y) (hl : LipschitzOnWith K F s)
    (hc : c ∈ s) (hf : F c ≤ 0) (hi : y 0 ≤ c) (ht : 0 ≤ t) : y t ≤ c := by
  have hcont := hy.continuous.mono (show Icc 0 t ⊆ Ici (0 : ℝ) from Icc_subset_Ici_self)
  rcases hf.eq_or_lt with h | h
  · by_contra! he
    obtain ⟨a, ha, ea⟩ := intermediate_value_Icc ht hcont (show c ∈ _ from ⟨hi, he.le⟩)
    exact he.ne' (hy.unique (constant hc h) hl ha.1 ea ha.2)
  · exact image_le_of_deriv_right_lt_deriv_boundary (f' := fun x => F (y x))
      (B := fun _ => c) (B' := fun _ => 0) hcont (fun _ hx => hy.right hx.1) hi
      (fun x => hasDerivAt_const x c) (fun _ _ e => e.symm ▸ h) ⟨ht, le_rfl⟩

theorem ge (hy : Trajectory F s y) (hl : LipschitzOnWith K F s)
    (hc : c ∈ s) (hf : 0 ≤ F c) (hi : c ≤ y 0) (ht : 0 ≤ t) : c ≤ y t := by
  have hcont := hy.continuous.mono (show Icc 0 t ⊆ Ici (0 : ℝ) from Icc_subset_Ici_self)
  rcases hf.eq_or_lt with h | h
  · by_contra! he
    obtain ⟨a, ha, ea⟩ := intermediate_value_Icc' ht hcont (show c ∈ _ from ⟨he.le, hi⟩)
    exact he.ne (hy.unique (constant hc h.symm) hl ha.1 ea ha.2)
  · apply neg_le_neg_iff.mp
    exact image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -y x)
      (f' := fun x => -F (y x)) (B := fun _ => -c) (B' := fun _ => 0) hcont.neg
      (fun _ hx => (hy.right hx.1).neg) (neg_le_neg hi) (fun x => hasDerivAt_const x (-c))
      (fun _ _ e => neg_lt_zero.mpr ((neg_injective e).symm ▸ h)) ⟨ht, le_rfl⟩

private theorem bounded_global (hl : LipschitzWith K F) (L : ℝ≥0) (hb : ∀ x, ‖F x‖ ≤ L)
    (x : ℝ) : ∃ y, y 0 = x ∧ Trajectory F univ y := by
  let r (t : ℝ) := |t| + 1
  have pos (t : ℝ) : 0 < r t := by unfold r; linarith [abs_nonneg t]
  have win (t : ℝ) : ∃ y, y 0 = x ∧ ∀ a ∈ Ioo (-(r t)) (r t), HasDerivAt y (F (y a)) a := by
    let t₀ : Icc (-(r t)) (r t) := ⟨0, neg_nonpos.mpr (pos t).le, (pos t).le⟩
    have hp : IsPicardLindelof (fun _ => F) t₀ x (L * (r t).toNNReal) 0 L K := by
      refine ⟨fun _ _ => hl.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ a _ => hb a, ?_⟩
      simp [t₀, Real.coe_toNNReal _ (pos t).le]
    obtain ⟨y, hy, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y, hy, fun a ha => (hd a (Ioo_subset_Icc_self ha)).hasDerivAt
      (Icc_mem_nhds ha.1 ha.2)⟩
  choose Y he hd using win
  have inside (t : ℝ) : t ∈ Ioo (-(r t)) (r t) := by
    unfold r
    constructor <;> linarith [le_abs_self t, neg_le_abs t]
  refine ⟨fun t => Y t t, he 0, fun _ _ => mem_univ _, fun t _ => ?_⟩
  apply HasDerivAt.hasDerivWithinAt
  apply (hd t t (inside t)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (inside t).1 (inside t).2] with a ha
  let m := min (r a) (r t)
  have hm : 0 < m := lt_min (pos a) (pos t)
  have sub₁ : Ioo (-m) m ⊆ Ioo (-(r a)) (r a) :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have sub₂ : Ioo (-m) m ⊆ Ioo (-(r t)) (r t) :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
    (f := Y a) (g := Y t) (a := -m) (b := m) (t₀ := 0)
    (fun _ _ => hl.lipschitzOnWith) ⟨neg_lt_zero.mpr hm, hm⟩
    (fun u hu => ⟨hd a u (sub₁ hu), mem_univ _⟩) (fun u hu => ⟨hd t u (sub₂ hu), mem_univ _⟩)
    ((he a).trans (he t).symm)
    ⟨neg_lt.mpr (lt_min (neg_lt.mp (inside a).1) (neg_lt.mp ha.1)), lt_min (inside a).2 ha.2⟩

/-- 两端向内，允许端点本身就是平衡点。 -/
theorem exists_unit (hl : LipschitzOnWith K F (Icc 0 1)) (h0 : 0 ≤ F 0) (h1 : F 1 ≤ 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ y, y 0 = x ∧ Trajectory F (Icc 0 1) y := by
  let clip (u : ℝ) := min (max u 0) 1
  have hclip (u : ℝ) : clip u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have fix {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clip u = u := by
    simp [clip, max_eq_left hu.1, min_eq_left hu.2]
  have hc : LipschitzWith 1 clip := (LipschitzWith.id.max_const 0).min_const 1
  have hg := lipschitzOnWith_univ.mp (hl.comp (hc.lipschitzOnWith (s := univ))
    (fun u _ => hclip u))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn
  obtain ⟨y, he, hy⟩ := bounded_global hg C.toNNReal
    (fun u => (hC _ (hclip u)).trans (Real.le_coe_toNNReal C)) x
  have hmem (t : ℝ) (ht : 0 ≤ t) : y t ∈ Icc (0 : ℝ) 1 := by
    rw [← he] at hx
    exact ⟨hy.ge hg.lipschitzOnWith (mem_univ 0)
      (by rwa [Function.comp_apply, fix ⟨le_rfl, zero_le_one⟩]) hx.1 ht,
      hy.le hg.lipschitzOnWith (mem_univ 1)
      (by rwa [Function.comp_apply, fix ⟨zero_le_one, le_rfl⟩]) hx.2 ht⟩
  refine ⟨y, he, hmem, fun t ht => ?_⟩
  simpa only [Function.comp_apply, fix (hmem t ht)] using hy.ode t ht

end Trajectory
end FieldModel
