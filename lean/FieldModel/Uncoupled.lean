module

public import FieldModel.Dominance

/-!
# 附录推论 A.3 第二条 · 从未激活叙事的初态

从右侧求导可以涵盖初始时刻。最大性证明把连续映射 B 作用于
算符指数级数之后逐项取零，因此无须假设参与比较的子空间闭合。
-/

@[expose] public section
open Set Filter MeasureTheory Real Asymptotics
open scoped Topology
noncomputable section
namespace FieldModel.Block

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def uncoupled (p : Block E F) : Submodule ℝ E :=
  ⨅ t : Ici (0 : ℝ), LinearMap.ker (p.B.comp (evolve (-p.A₁₁) t.val)).toLinearMap

variable {p : Block E F} {x : E}

theorem mem_uncoupled : x ∈ p.uncoupled ↔ ∀ t ≥ 0, p.B (evolve (-p.A₁₁) t x) = 0 := by
  rw [uncoupled, Submodule.mem_iInf]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.val t.property⟩

theorem uncoupled_le_ker (p : Block E F) : p.uncoupled ≤ LinearMap.ker p.B.toLinearMap := by
  intro x hx
  have h := mem_uncoupled.mp hx 0 le_rfl
  rw [evolve_zero] at h
  exact h

private theorem derivative_zero {f : ℝ → F} {v : F} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ t ≥ 0, f t = 0) (hd : HasDerivAt f v s) : v = 0 := by
  have hc : HasDerivWithinAt f 0 (Ici s) s :=
    (hasDerivAt_const s (0 : F)).hasDerivWithinAt.congr
      (fun t ht => hf t (hs.trans ht)) (hf s hs)
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici s))

variable [CompleteSpace E]

theorem uncoupled_invariant (hx : x ∈ p.uncoupled) : p.A₁₁ x ∈ p.uncoupled := by
  apply mem_uncoupled.mpr
  intro t ht
  have hd := (evolve_right (-p.A₁₁) t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at hd
  have he := derivative_zero ht (mem_uncoupled.mp hx)
    (p.B.hasFDerivAt.comp_hasDerivAt t hd)
  change p.B (evolve (-p.A₁₁) t (-(p.A₁₁ x))) = 0 at he
  rwa [map_neg, map_neg, neg_eq_zero] at he

/-- 包含于 ker B 的任意 A₁₁ 不变子空间都包含于 N。 -/
theorem le_uncoupled {S : Submodule ℝ E} (hk : S ≤ LinearMap.ker p.B.toLinearMap)
    (hi : ∀ y ∈ S, p.A₁₁ y ∈ S) : S ≤ p.uncoupled := by
  intro x hx
  apply mem_uncoupled.mpr
  intro t _
  let T := t • (-p.A₁₁)
  have hp (n : ℕ) : (T ^ n) x ∈ S := by
    induction n with
    | zero => rw [pow_zero]; exact hx
    | succ n ih =>
      rw [pow_succ']
      exact S.smul_mem t (S.neg_mem (hi _ ih))
  let L := p.B.comp ((ContinuousLinearMap.apply ℝ E) x)
  have hsum := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T)
  have hz : HasSum (fun _ : ℕ => (0 : F)) (L (NormedSpace.exp T)) := by
    apply hsum.congr_fun
    intro n
    have hterm : L (T ^ n) = 0 := hk (hp n)
    rw [map_smul, hterm, smul_zero]
  exact hz.unique hasSum_zero

theorem uncoupled_greatest (p : Block E F) :
    IsGreatest {S : Submodule ℝ E | S ≤ LinearMap.ker p.B.toLinearMap ∧
      ∀ y ∈ S, p.A₁₁ y ∈ S} p.uncoupled :=
  ⟨⟨p.uncoupled_le_ker, fun _ hx => uncoupled_invariant hx⟩,
   fun _ h => le_uncoupled h.1 h.2⟩

variable [CompleteSpace F] {w : State E F} {β : ℝ}

/-- 这一条只用原始分块方程，不依赖严格谱间隙。 -/
theorem no_myth_iff (p : Block E F) (h₀ : w.snd = 0) :
    (∀ s ≥ 0, (p.flow w s).snd = 0) ↔ w.fst ∈ p.uncoupled := by
  rw [mem_uncoupled]
  constructor
  · intro hy s hs
    have h := derivative_zero (f := fun t => (p.flow w t).snd) hs hy (p.snd_deriv w s)
    rwa [hy s hs, map_zero, sub_zero, p.fst_flow w hs] at h
  · intro hx s hs
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun u => (p.flow w u).snd)
        ((-p.A₂₂) (p.flow w t).snd) t := by
      apply (p.snd_deriv w t).congr_deriv
      rw [p.fst_flow w ht, hx t ht, zero_sub]
      rfl
    have he := evolve_solution (-p.A₂₂) hd hs
    rwa [flow_zero, h₀, map_zero] at he

theorem Separated.resolve_zero (h : p.Separated β) (hx : x ∈ p.uncoupled) :
    p.resolve p.B x = 0 := by
  let L := (ContinuousLinearMap.apply ℝ F) x
  change L (∫ t in Ioi (0 : ℝ), p.kernel p.B t) = 0
  rw [← L.integral_comp_comm (h.kernel_integrable p.B)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  change evolve p.A₂₂ t (p.B (evolve (-p.A₁₁) t x)) = 0
  rw [mem_uncoupled.mp hx t (le_of_lt ht), map_zero]

/-- 过渡情形。若初态落入 ker X 却不在 N 中，叙事会一度出现，
同时实证占比始终有一个正下界。 -/
theorem transient_myth {X : E →L[ℝ] F} (hX : p.sylvester X = p.B)
    (hw : w ≠ 0) (h₀ : w.snd = 0) (hx : X w.fst = 0) (hn : w.fst ∉ p.uncoupled) :
    (∃ s > 0, (p.flow w s).snd ≠ 0) ∧
    ∀ s ≥ 0, (√(1 + ‖X‖ ^ 2))⁻¹ ≤ p.share w s := by
  refine ⟨?_, fun _ hs => share_lower hX hw (by rw [h₀, hx, add_zero]) hs⟩
  by_contra! h
  apply hn
  apply (p.no_myth_iff h₀).mp
  intro t ht
  rcases ht.eq_or_lt with he | he
  · rwa [← he, flow_zero]
  · exact h t he

/-- A.3。X 取 A.2 的积分解，初态只假设非零。 -/
theorem corollary_A3 (h : p.Separated β) (hw : w ≠ 0) :
    let X := p.resolve p.B
    (Tendsto (p.share w) atTop (𝓝 0) ↔ w.snd + X w.fst ≠ 0) ∧
    (w.snd + X w.fst ≠ 0 → p.share w =O[atTop] (fun t => exp ((β - p.a) * t))) ∧
    (w.snd + X w.fst = 0 → ∀ s ≥ 0, (√(1 + ‖X‖ ^ 2))⁻¹ ≤ p.share w s) ∧
    (w.snd = 0 → ((∀ s ≥ 0, (p.flow w s).snd = 0) ↔ w.fst ∈ p.uncoupled)) ∧
    IsGreatest {S : Submodule ℝ E | S ≤ LinearMap.ker p.B.toLinearMap ∧
      ∀ y ∈ S, p.A₁₁ y ∈ S} p.uncoupled := by
  have hX := h.sylvester_resolve p.B
  exact ⟨h.share_limit_iff hX hw, h.share_bigO hX hw,
    fun hv _ hs => share_lower hX hw hv hs, p.no_myth_iff, p.uncoupled_greatest⟩

end FieldModel.Block
