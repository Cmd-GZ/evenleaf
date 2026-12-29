module

public import FieldModel.Bistability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 从第二章的空间均匀方程到附录 A.5 的无量纲方程 -/

@[expose] public section
open Set
noncomputable section
namespace FieldModel

/-- E₀ = Eₛ，承载上限与各系数固定，R 另作为控制参数。 -/
structure UniformModel where
  K : ℝ
  E : ℝ
  α : ℝ
  γ : ℝ
  κ : ℝ
  θ : ℝ
  hK : 0 < K
  hE : 0 < E
  hα : 0 < α
  hγ : 0 < γ
  hκ : 0 < κ
  ht : 0 < θ
  ht1 : θ < 1

namespace UniformModel
variable (p : UniformModel) {x R t : ℝ}

def model : Fold := ⟨p.θ, p.E / (p.α * p.K), p.ht, p.ht1, div_pos p.hE (mul_pos p.hα p.hK)⟩
def damping (R : ℝ) := p.κ * R / p.γ
def threshold := p.γ / p.κ * p.model.critical
def surplus (T : ℝ) := 1 - p.E / (p.E + p.α * T)
def reaction (R T : ℝ) :=
  T * (p.γ * (1 - T / p.K) * (p.surplus T - p.θ) - p.κ * R * p.surplus T)

/-- 在每个坐标方向上取偏导。 -/
def partialAt {n : ℕ} (i : Fin n) (U : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  deriv (fun s => U (Function.update z i s)) (z i)

/-- eq:ch2-compact 的扩散项。 -/
def diffusion {n : ℕ} (D₀ : ℝ) (U : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :=
  ∑ i, partialAt i (fun w => D₀ * p.surplus (U w) * partialAt i U w) z

theorem diffusion_zero {n : ℕ} (D₀ : ℝ) (U : (Fin n → ℝ) → ℝ)
    (hg : ∀ i w, partialAt i U w = 0) (z : Fin n → ℝ) : p.diffusion D₀ U z = 0 := by
  simp only [diffusion, hg, mul_zero]
  simp [partialAt]

theorem surplus_eq (hx : 0 ≤ x) : p.surplus x = p.model.q (x / p.K) := by
  have ha := p.hα
  have hk := p.hK
  have he := p.hE
  have h1 := add_pos_of_pos_of_nonneg he (mul_nonneg ha.le hx)
  have h2 := add_pos_of_nonneg_of_pos (div_nonneg hx hk.le) (div_pos he (mul_pos ha hk))
  change 1 - p.E / (p.E + p.α * x) = x / p.K / (x / p.K + p.E / (p.α * p.K))
  field_simp
  ring

theorem reaction_eq (R : ℝ) (hx : 0 ≤ x) :
    p.reaction R x / p.γ / p.K = p.model.f (p.damping R) (x / p.K) := by
  rw [p.model.rhs _ (div_nonneg hx p.hK.le), reaction, p.surplus_eq hx, damping]
  have hg := p.hγ
  have hk := p.hK
  change _ = x / p.K * ((1 - x / p.K) * (p.model.q (x / p.K) - p.θ) -
    p.κ * R / p.γ * p.model.q (x / p.K))
  field_simp

/-- 对固定空间点的切片取 τ = γt、u = T/K，显式传递时间导数。 -/
theorem rescale {n : ℕ} {T : ℝ → (Fin n → ℝ) → ℝ} {D₀ : ℝ} {z : Fin n → ℝ}
    (hg : ∀ i w, partialAt i (T t) w = 0) (hx : T t z ∈ Icc 0 p.K)
    (he : HasDerivAt (fun s => T s z)
      (p.diffusion D₀ (T t) z + p.reaction R (T t z)) t) :
    T t z / p.K ∈ Icc (0 : ℝ) 1 ∧
    HasDerivAt (fun τ => T (τ / p.γ) z / p.K)
      (p.model.f (p.damping R) (T t z / p.K)) (p.γ * t) := by
  refine ⟨⟨div_nonneg hx.1 p.hK.le, (div_le_one p.hK).mpr hx.2⟩, ?_⟩
  rw [p.diffusion_zero D₀ _ hg, zero_add] at he
  have hd := (hasDerivAt_id' (p.γ * t)).div_const p.γ
  have ht : HasDerivAt (fun s => T s z) (p.reaction R (T t z)) (p.γ * t / p.γ) := by
    rwa [mul_div_cancel_left₀ _ p.hγ.ne']
  apply ((ht.comp (h := fun x => x / p.γ) (p.γ * t) hd).div_const p.K).congr_deriv
  rw [← p.reaction_eq R hx.1, ← mul_div_assoc, mul_one]

theorem below_threshold : p.damping R < p.model.critical ↔ R < p.threshold := by
  rw [damping, div_lt_iff₀ p.hγ, ← lt_div_iff₀' p.hκ, threshold]
  rw [div_mul_eq_mul_div, mul_comm p.γ]

theorem at_threshold : p.damping p.threshold = p.model.critical := by
  have hg := p.hγ
  have hk := p.hκ
  unfold damping threshold
  field_simp

theorem above_threshold : p.model.critical < p.damping R ↔ p.threshold < R := by
  rw [damping, lt_div_iff₀ p.hγ, ← div_lt_iff₀' p.hκ, threshold]
  rw [div_mul_eq_mul_div, mul_comm p.γ]

theorem bistable_iff (hr : 0 ≤ R) :
    p.model.Bistable (p.damping R) ↔
    p.θ * (1 + p.E / (p.α * p.K)) < 1 ∧ R < p.threshold := by
  have hm : 0 ≤ p.damping R := div_nonneg (mul_nonneg p.hκ.le hr) p.hγ.le
  rw [p.model.proposition_A5 hm, p.below_threshold]
  rfl

end UniformModel
end FieldModel
