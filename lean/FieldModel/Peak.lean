module

public import FieldModel.PassageBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 第八章 · 两组高场算例

从低场的精确上稳态出发，比较高场下的穿越时间和第 50 年存量。
时间用年表示，削减率用百分数表示。
-/

@[expose] public section
open Set
noncomputable section
namespace FieldModel.ChapterEight

theorem min_value : p.uMin = 1 / 15 := by
  norm_num [p, base, book, UniformModel.model, FieldModel.Fold.uMin]

theorem sn_bounds : 0.258198 < p.sn ∧ p.sn < 0.258199 := by
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.258198) p.sn_pos.le,
    ← sq_lt_sq₀ p.sn_pos.le (by norm_num : (0 : ℝ) ≤ 0.258199), p.sn_sq, min_value]
  norm_num

theorem damping_bounds : 0.41270 < p.critical ∧ p.critical < 0.41271 := by
  rw [FieldModel.Fold.critical, show 1 - p.θ = 0.75 by norm_num [p, base, book, UniformModel.model]]
  have hs : p.sn ^ 2 = 1 / 15 := p.sn_sq.trans min_value
  constructor <;> linarith [sn_bounds.1, sn_bounds.2]

theorem baseline : base.damping 1 = 0.04 := by
  norm_num [base, book, UniformModel.damping]

theorem branches : ∃ l h, p.Branches (base.damping 1) l h := by
  rw [baseline]
  exact p.branches (by norm_num [p, base, book, UniformModel.model]) (by norm_num)
    (by linarith [damping_bounds.1])

variable {l h R : ℝ} {y : ℝ → ℝ}

/-- 初值和恢复门槛取 R = 1 的两个精确正根。 -/
theorem root_bounds (b : p.Branches (base.damping 1) l h) :
    0.07072579 < l ∧ l < 0.07072580 ∧ 0.94260753 < h ∧ h < 0.94260754 := by
  rw [baseline] at b
  have e (u : ℝ) : p.f 0.04 u = u / (u + p.d) *
      ((1 - u) * ((1 - p.θ) * u - p.θ * p.d) - 0.04 * u) := by
    rw [FieldModel.Fold.f, FieldModel.Fold.q, p.H_eq]
  have hl : l < 0.258199 := b.lower.2.trans sn_bounds.2
  have hh : 0.258198 < h := sn_bounds.1.trans b.upper.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hn
    have hf : 0 ≤ p.f 0.04 0.07072579 :=
      hn.eq_or_lt.elim (fun he => he ▸ b.left.ge) (fun he => (b.middle he (by linarith)).le)
    rw [e] at hf
    norm_num [p, base, book, UniformModel.model] at hf
  · by_contra! hn
    have hf : p.f 0.04 0.07072580 ≤ 0 :=
      hn.eq_or_lt.elim (fun he => he.symm ▸ b.left.le) (fun he => (b.low (by norm_num) he).le)
    rw [e] at hf
    norm_num [p, base, book, UniformModel.model] at hf
  · by_contra! hn
    have hf : p.f 0.04 0.94260753 ≤ 0 :=
      hn.eq_or_lt.elim (fun he => he ▸ b.right.le) (fun he => (b.high he).le)
    rw [e] at hf
    norm_num [p, base, book, UniformModel.model] at hf
  · by_contra! hn
    have hf : 0 ≤ p.f 0.04 0.94260754 :=
      hn.eq_or_lt.elim (fun he => he.symm ▸ b.right.ge) (fun he => (b.middle (by linarith) he).le)
    rw [e] at hf
    norm_num [p, base, book, UniformModel.model] at hf

structure Scenario (R l h : ℝ) (y : ℝ → ℝ) : Prop where
  roots : p.Branches (base.damping 1) l h
  solution : Orbit (p.f (base.damping R)) y
  initial : y 0 = h

/-- 具体算例均有相应的全局解。 -/
theorem scenario_exists (hr : 0 ≤ R) : ∃ l h y, Scenario R l h y := by
  obtain ⟨l, h, b⟩ := branches
  have hd : 0 ≤ base.damping R := div_nonneg (mul_nonneg base.hκ.le hr) base.hγ.le
  obtain ⟨y, he, hy⟩ := p.exists_orbit hd ⟨(b.pos.trans b.lt).le, b.upper.2⟩
  exact ⟨l, h, y, b, hy, he⟩

def stock (y : ℝ → ℝ) (t : ℝ) := y (base.γ * t)
def reduction (y : ℝ → ℝ) := 100 * (1 - stock y 50 / y 0)

/-- T 为唯一的门槛穿越时刻。 -/
def Crosses (y : ℝ → ℝ) (l T : ℝ) : Prop :=
  0 < T ∧ stock y T = l ∧ ∀ s ≥ 0, (s < T → l < stock y s) ∧ (T < s → stock y s < l)

theorem Scenario.crosses (s : Scenario R l h y) (hb : (shift R)^2 = 4)
    (hc : p.critical < base.damping R) : Crosses y l (years (shift R) h l) := by
  obtain ⟨τ, hτ, he, hs⟩ := Fold.crossing hc s.solution s.roots.pos
    (s.roots.lt.trans_eq s.initial.symm)
  have ht := elapsed hb hc s.solution hτ (he.symm ▸ s.roots.pos)
  rw [he, s.initial] at ht
  have hg : base.γ = 0.2 := rfl
  rw [ht]
  refine ⟨by positivity, ?_, fun t h => ?_⟩
  · rw [stock, hg, show (0.2 : ℝ)*(5*τ) = τ by ring, he]
  · obtain ⟨ha, hb'⟩ := hs (base.γ*t) (mul_nonneg base.hγ.le h)
    unfold stock
    rw [hg] at ha hb' ⊢
    exact ⟨fun h' => ha (by linarith), fun h' => hb' (by linarith)⟩

private theorem years_mono {b x₁ x₂ y₁ y₂ : ℝ} (hb : b^2 = 4)
    (hx : 0 < x₁) (hx' : x₁ ≤ x₂) (hy : 0 < y₂) (hy' : y₂ ≤ y₁) :
    years b x₁ y₁ ≤ years b x₂ y₂ := by
  have hm := (clock_mono hb).monotoneOn
  exact sub_le_sub (hm hx (hx.trans_le hx') hx') (hm hy (hy.trans_le hy') hy')

private theorem passage_interval {b t₁ t₂ : ℝ} (hb : b^2 = 4)
    (br : p.Branches (base.damping 1) l h)
    (h₁ : t₁ < years b 0.94260753 0.07072580)
    (h₂ : years b 0.94260754 0.07072579 < t₂) :
    years b h l ∈ Ioo t₁ t₂ := by
  obtain ⟨hl, hl', hh, hh'⟩ := root_bounds br
  exact ⟨h₁.trans_le (years_mono hb (by norm_num) hh.le br.pos hl'.le),
    (years_mono hb (br.pos.trans br.lt) hh'.le (by norm_num) hl.le).trans_lt h₂⟩

private theorem reduction_interval {b x₁ x₂ r₁ r₂ : ℝ} (s : Scenario R l h y)
    (hb : b^2 = 4) (he : shift R = b) (hc : p.critical < base.damping R)
    (h₁ : 50 < years b 0.94260753 x₁) (h₂ : years b 0.94260754 x₂ < 50)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 0.94260753)
    (hr₁ : x₂ ≤ (1 - r₁/100) * 0.94260753) (hr₂ : (1 - r₂/100) * 0.94260754 ≤ x₁)
    (hr : r₂ < 100) : reduction y ∈ Ioo r₁ r₂ := by
  obtain ⟨_, _, hh, hh'⟩ := root_bounds s.roots
  rw [← s.initial] at hh hh'
  have hp := hx₁.trans (hx.trans (hx₂.trans hh))
  have comp := fun {x : ℝ} (ha : 0 < x) (hi : x < y 0) =>
    compare_stock (he.symm ▸ hb) hc s.solution ha hi (by norm_num : (0 : ℝ) ≤ 50)
  have lo : x₁ < stock y 50 := by
    apply (comp hx₁ (hx.trans (hx₂.trans hh))).1
    rw [he]
    exact h₁.trans_le (years_mono hb (by norm_num) hh.le hx₁ le_rfl)
  have hi : stock y 50 < x₂ := by
    apply (comp (hx₁.trans hx) (hx₂.trans hh)).2
    rw [he]
    exact (years_mono hb hp hh'.le (hx₁.trans hx) le_rfl).trans_lt h₂
  have pos : 0 < 1 - r₁/100 :=
    pos_of_mul_pos_left ((hx₁.trans hx).trans_le hr₁) (by norm_num)
  have ha := (div_lt_iff₀ hp).mpr ((hi.trans_le hr₁).trans_le
    (mul_le_mul_of_nonneg_left hh.le pos.le))
  have ha' := (lt_div_iff₀ hp).mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hh'.le (by linarith : 0 ≤ 1 - r₂/100)) (hr₂.trans_lt lo))
  unfold reduction
  constructor <;> linarith only [ha, ha']

/-- R = 25。对应书中的 37.2 年和 96.0%。 -/
theorem peak25 (s : Scenario 25 l h y) :
    (∃ T ∈ Ioo (37.165 : ℝ) 37.166, Crosses y l T) ∧
    reduction y ∈ Ioo (96.029 : ℝ) 96.031 := by
  have he : shift 25 = 2 := by norm_num [shift]
  have hb : (2 : ℝ)^2 = 4 := by norm_num
  have hc : p.critical < base.damping 25 := by
    exact damping_bounds.2.trans (by norm_num [base, book, UniformModel.damping])
  refine ⟨⟨years (shift 25) h l, ?_, s.crosses (by rw [he]; exact hb) hc⟩, ?_⟩
  · rw [he]
    exact passage_interval hb s.roots time25_lo time25_hi
  · apply reduction_interval s hb he hc stock25_lo stock25_hi <;> norm_num

/-- R = 15。对应书中的 92.6 年和 79.7%。 -/
theorem peak15 (s : Scenario 15 l h y) :
    (∃ T ∈ Ioo (92.593 : ℝ) 92.594, Crosses y l T) ∧
    reduction y ∈ Ioo (79.657 : ℝ) 79.659 := by
  have he : shift 15 = -2 := by norm_num [shift]
  have hb : (-2 : ℝ)^2 = 4 := by norm_num
  have hc : p.critical < base.damping 15 := by
    exact damping_bounds.2.trans (by norm_num [base, book, UniformModel.damping])
  refine ⟨⟨years (shift 15) h l, ?_, s.crosses (by rw [he]; exact hb) hc⟩, ?_⟩
  · rw [he]
    exact passage_interval hb s.roots time15_lo time15_hi
  · apply reduction_interval s hb he hc stock15_lo stock15_hi <;> norm_num

end FieldModel.ChapterEight
