module

public import FieldModel.Sylvester

/-!
# 附录定理 A.2 · 相似变换与闭式解

在 (x, y + Xx) 坐标下两块分别演化。对 A.1 定义的原始算符指数解
求导，验证变换后满足各自的方程，避免预设闭式解。
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace FieldModel.Block

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 书中的 P。把 X 换为 −X 就得到 P 的逆。 -/
def shear (X : E →L[ℝ] F) : State E F →L[ℝ] State E F :=
  let L := WithLp.fstL 2 ℝ E F
  let R := WithLp.sndL 2 ℝ E F
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (L.prod (R + X.comp L))

theorem shear_cancel (X : E →L[ℝ] F) :
    (shear (-X)).comp (shear X) = ContinuousLinearMap.id ℝ (State E F) := by
  apply ContinuousLinearMap.ext
  intro w
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  change w.snd + X w.fst + -(X w.fst) = w.snd
  rw [add_neg_cancel_right]

theorem shear_cancel' (X : E →L[ℝ] F) :
    (shear X).comp (shear (-X)) = ContinuousLinearMap.id ℝ (State E F) := by
  simpa only [neg_neg] using shear_cancel (-X)

def diagonal (p : Block E F) : State E F →L[ℝ] State E F :=
  let L := WithLp.fstL 2 ℝ E F
  let R := WithLp.sndL 2 ℝ E F
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    ((p.A₁₁.comp L).prod (p.A₂₂.comp R))

variable {p : Block E F} {X : E →L[ℝ] F}

theorem diagonalize (hX : p.sylvester X = p.B) :
    p.op = (shear (-X)).comp (p.diagonal.comp (shear X)) := by
  apply ContinuousLinearMap.ext
  intro w
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  change p.A₂₂ w.snd - p.B w.fst =
    p.A₂₂ (w.snd + X w.fst) + -(X (p.A₁₁ w.fst))
  have h := DFunLike.congr_fun hX w.fst
  rw [sylvester_apply] at h
  rw [← h, map_add]
  abel

/-- 用 A.1 的谱假设再加上叙事谱上界，即可调用以下全部结论。 -/
theorem separated_of_spectrum [CompleteSpace F] {β : ℝ}
    (hC : IsSelfAdjoint p.A₂₂) (hb : ∀ r ∈ spectrum ℝ p.A₂₂, r ≤ β)
    (hg : β < p.a) : p.Separated β :=
  ⟨hg, upper_of_spectrum p.A₂₂ hC hb⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem fst_deriv (p : Block E F) (w : State E F) (s : ℝ) :
    HasDerivAt (fun t => (p.flow w t).fst) (-(p.A₁₁ (p.flow w s).fst)) s := by
  have h := (WithLp.fstL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (p.flow_deriv w s)
  rw [map_neg] at h
  exact h

theorem snd_deriv (p : Block E F) (w : State E F) (s : ℝ) :
    HasDerivAt (fun t => (p.flow w t).snd)
      (p.B (p.flow w s).fst - p.A₂₂ (p.flow w s).snd) s := by
  have h := (WithLp.sndL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt s (p.flow_deriv w s)
  rw [map_neg] at h
  exact h.congr_deriv (neg_sub _ _)

theorem fst_flow (p : Block E F) (w : State E F) {s : ℝ} (hs : 0 ≤ s) :
    (p.flow w s).fst = evolve (-p.A₁₁) s w.fst := by
  simpa only [flow_zero] using evolve_solution (-p.A₁₁) (f := fun t => (p.flow w t).fst)
    (fun t _ => p.fst_deriv w t) hs

/-- 慢分量在变换后的坐标中独立演化。 -/
theorem slow_flow (hX : p.sylvester X = p.B) (w : State E F) {s : ℝ} (hs : 0 ≤ s) :
    (p.flow w s).snd + X (p.flow w s).fst = evolve (-p.A₂₂) s (w.snd + X w.fst) := by
  let z (t : ℝ) := (p.flow w t).snd + X (p.flow w t).fst
  have hd (t : ℝ) (_ : 0 ≤ t) : HasDerivAt z ((-p.A₂₂) (z t)) t := by
    apply ((p.snd_deriv w t).add
      (X.hasFDerivAt.comp_hasDerivAt t (p.fst_deriv w t))).congr_deriv
    have h := DFunLike.congr_fun hX (p.flow w t).fst
    rw [sylvester_apply] at h
    change _ = -(p.A₂₂ ((p.flow w t).snd + X (p.flow w t).fst))
    rw [← h, map_neg, map_add]
    abel
  simpa only [z, flow_zero] using evolve_solution (-p.A₂₂) hd hs

theorem closed_form (hX : p.sylvester X = p.B) (w : State E F) {s : ℝ} (hs : 0 ≤ s) :
    (p.flow w s).fst = evolve (-p.A₁₁) s w.fst ∧
    (p.flow w s).snd =
      evolve (-p.A₂₂) s (w.snd + X w.fst) - X (evolve (-p.A₁₁) s w.fst) := by
  refine ⟨p.fst_flow w hs, ?_⟩
  rw [← p.fst_flow w hs, eq_sub_iff_add_eq]
  exact slow_flow hX w hs

/-- A.2。X 由算符空间中的绝对收敛积分给出。 -/
theorem theorem_A2 {β : ℝ} (h : p.Separated β) :
    let X := p.resolve p.B
    IntegrableOn (p.kernel p.B) (Ioi (0 : ℝ)) ∧
    ‖X‖ ≤ ‖p.B‖ / (p.a - β) ∧
    p.sylvester X = p.B ∧ (∀ Y, p.sylvester Y = p.B → Y = X) ∧
    (shear (-X)).comp (shear X) = ContinuousLinearMap.id ℝ (State E F) ∧
    (shear X).comp (shear (-X)) = ContinuousLinearMap.id ℝ (State E F) ∧
    p.op = (shear (-X)).comp (p.diagonal.comp (shear X)) ∧
    ∀ w s, 0 ≤ s →
      (p.flow w s).fst = evolve (-p.A₁₁) s w.fst ∧
      (p.flow w s).snd = evolve (-p.A₂₂) s (w.snd + X w.fst) -
        X (evolve (-p.A₁₁) s w.fst) := by
  have hX := h.sylvester_resolve p.B
  exact ⟨h.kernel_integrable _, h.resolve_bound _, hX,
    fun _ hy => (h.unique_solution _).unique hy hX, shear_cancel _, shear_cancel' _,
    diagonalize hX, fun w _ hs => closed_form hX w hs⟩

end FieldModel.Block
