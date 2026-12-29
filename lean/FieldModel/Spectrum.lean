module

public import FieldModel.Block
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith

/-!
# 附录定理 A.1 · 从自伴算符的谱下界推出二次型下界

在实希尔伯特空间上平移算符，将下界问题转成算符范数的上界问题。
这里使用实谱，不要求谱端点是特征值。
-/

@[expose] public section
open Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace FieldModel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 若算符范数的正负两个值都在预解集中，瑞利商绝对值的上确界就会严格小于范数。 -/
private theorem extremal_mem [Nontrivial E] (T : E →L[ℝ] E)
    (hT : T.toLinearMap.IsSymmetric) :
    ‖T‖ ∈ spectrum ℝ T ∨ -‖T‖ ∈ spectrum ℝ T := by
  by_contra! hn
  have hp : algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
    simpa [spectrum] using hn.1
  have hm : -algebraMap ℝ ℝ ‖T‖ ∈ resolventSet ℝ T := by
    simpa [spectrum] using hn.2
  obtain ⟨ε, hε, h⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet hp hm
  have hle : ‖T‖ ≤ ‖T‖ - ε := (T.norm_eq_iSup_rayleighQuotient hT).le.trans (ciSup_le h)
  linarith

variable [CompleteSpace E]

/-- 证明中从谱下界过渡到二次型不等式的一步。 -/
theorem quadratic_of_spectrum (T : E →L[ℝ] E) (hT : IsSelfAdjoint T)
    {a : ℝ} (ha : ∀ r ∈ spectrum ℝ T, a ≤ r) (x : E) :
    a * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  rcases subsingleton_or_nontrivial E with ht | ht
  · rw [Subsingleton.elim x 0]
    simp
  let S := algebraMap ℝ (E →L[ℝ] E) ‖T‖ - T
  have hS (y : E) : S y = ‖T‖ • y - T y := by
    change (algebraMap ℝ (E →L[ℝ] E) ‖T‖) y - T y = _
    rw [ContinuousLinearMap.algebraMap_apply]
  have hs : S.toLinearMap.IsSymmetric := by
    intro u v
    change ⟪S u, v⟫ = ⟪u, S v⟫
    rw [hS, hS, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    exact congrArg (_ - ·) (hT.isSymmetric u v)
  have shift {r : ℝ} (hr : r ∈ spectrum ℝ S) : ‖T‖ - r ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff] at hr ⊢
    intro h
    apply hr
    rw [map_sub] at h
    have he : algebraMap ℝ (E →L[ℝ] E) r - S =
        -(algebraMap ℝ (E →L[ℝ] E) ‖T‖ - algebraMap ℝ (E →L[ℝ] E) r - T) := by
      unfold S
      abel
    rw [he]
    exact h.neg
  have htop : ‖S‖ ∈ spectrum ℝ S := by
    rcases extremal_mem S hs with h | h
    · exact h
    · have hle := spectrum.norm_le_norm_of_mem (shift h)
      rw [Real.norm_eq_abs] at hle
      have hz : ‖S‖ = 0 := by linarith [le_abs_self (‖T‖ - -‖S‖), norm_nonneg S]
      simpa only [hz, neg_zero] using h
  have hb := ha _ (shift htop)
  have hi : ⟪S x, x⟫ ≤ ‖S‖ * ‖x‖ * ‖x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _))
  rw [hS, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
  linarith only [hi, mul_le_mul_of_nonneg_right hb (sq_nonneg ‖x‖)]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- 以定理原文的自伴性、谱下界与耦合上界构造 A.1 的块算符。 -/
def Block.ofSpectrum (A : E →L[ℝ] E) (C : F →L[ℝ] F) (B : E →L[ℝ] F)
    (hA : IsSelfAdjoint A) (hC : IsSelfAdjoint C)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h₁ : ∀ r ∈ spectrum ℝ A, a ≤ r) (h₂ : ∀ r ∈ spectrum ℝ C, c ≤ r)
    (hb : ‖B‖ ≤ 2 * √(a * c)) : Block E F where
  A₁₁ := A
  A₂₂ := C
  B := B
  a := a
  c := c
  ha := ha
  hc := hc
  fact := quadratic_of_spectrum A hA h₁
  myth := quadratic_of_spectrum C hC h₂
  bound := hb

/-- 以谱下界表述的 A.1。可分性和两个对角块间的谱间隙在此都用不到。 -/
theorem theorem_A1 (A : E →L[ℝ] E) (C : F →L[ℝ] F) (B : E →L[ℝ] F)
    (hA : IsSelfAdjoint A) (hC : IsSelfAdjoint C)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h₁ : ∀ r ∈ spectrum ℝ A, a ≤ r) (h₂ : ∀ r ∈ spectrum ℝ C, c ≤ r)
    (hb : ‖B‖ ≤ 2 * √(a * c)) :
    let p := Block.ofSpectrum A C B hA hC ha hc h₁ h₂ hb
    (∀ w, 0 ≤ ⟪p.op w, w⟫) ∧
    ∀ w, AntitoneOn (fun s => ‖p.flow w s‖) (Set.Ici 0) ∧
      Tendsto (fun s => ‖p.flow w s‖) atTop (𝓝 0) :=
  (Block.ofSpectrum A C B hA hC ha hc h₁ h₂ hb).theorem_A1

end FieldModel
