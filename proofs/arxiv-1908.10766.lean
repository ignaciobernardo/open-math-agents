import OMAStatements.S_arxiv_1908_10766
import Mathlib

open MeasureTheory
open OMA.S_arxiv_1908_10766

namespace OMA.P_arxiv_1908_10766

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def hh (ε t : ℝ) : ℝ := Real.sqrt (t - ε) / Real.sqrt t
noncomputable def hh' (ε t : ℝ) : ℝ :=
  ((1 / (2 * Real.sqrt (t - ε))) * Real.sqrt t - Real.sqrt (t - ε) * (1 / (2 * Real.sqrt t))) /
    (Real.sqrt t) ^ 2

theorem hasDerivAt_hh (ε t : ℝ) (hε : 0 < ε) (ht : ε < t) : HasDerivAt (hh ε) (hh' ε t) t := by
  have h1 : HasDerivAt (fun t => Real.sqrt (t - ε)) (1 / (2 * Real.sqrt (t - ε))) t := by
    have := ((hasDerivAt_id t).sub_const ε).sqrt (by simp; linarith)
    simpa using this
  have h2 : HasDerivAt (fun t => Real.sqrt t) (1 / (2 * Real.sqrt t)) t := by
    have := (hasDerivAt_id t).sqrt (by simp; linarith)
    simpa using this
  have h3 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  exact h1.div h2 h3

theorem Φ_eq (ε : ℝ) : Φ ε = fun x => hh ε (‖x‖ ^ 2) • x := by
  funext x; simp [Φ, hh, Real.sqrt_sq (norm_nonneg x)]

noncomputable def D (ε : ℝ) (x : E2) : E2 →L[ℝ] E2 :=
  hh ε (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ E2 +
    ((hh' ε (‖x‖ ^ 2)) • (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ E2))).smulRight x

theorem hasFDerivAt_Φ (ε : ℝ) (hε : 0 < ε) (x : E2) (hx : ε < ‖x‖ ^ 2) :
    HasFDerivAt (Φ ε) (D ε x) x := by
  rw [Φ_eq]
  have hc := (hasDerivAt_hh ε _ hε hx).comp_hasFDerivAt x ((hasFDerivAt_id x).norm_sq)
  have := hc.smul (hasFDerivAt_id x)
  exact this

theorem det_D (ε : ℝ) (hε : 0 < ε) (x : E2) (hx : ε < ‖x‖ ^ 2) : (D ε x).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [D, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  have hs : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
  have key : hh ε (‖x‖ ^ 2) ^ 2 + 2 * ‖x‖ ^ 2 * hh ε (‖x‖ ^ 2) * hh' ε (‖x‖ ^ 2) = 1 := by
    generalize ‖x‖ ^ 2 = s at hx ⊢
    have ha : 0 < Real.sqrt (s - ε) := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
    have ha2 : Real.sqrt (s - ε) ^ 2 = s - ε := Real.sq_sqrt (by linarith)
    have hb2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
    unfold hh hh'
    rw [hb2]
    have hs0 : s ≠ 0 := by linarith
    field_simp
    ring
  linear_combination key - (2 * hh ε (‖x‖ ^ 2) * hh' ε (‖x‖ ^ 2)) * hs

theorem norm_Φ (ε : ℝ) (hε : 0 < ε) (x : E2) (hx : ε < ‖x‖ ^ 2) :
    ‖Φ ε x‖ = Real.sqrt (‖x‖ ^ 2 - ε) := by
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h] at hx; nlinarith
  rw [Φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

end OMA.P_arxiv_1908_10766

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10766.main := by
  intro ε U hε hU hd
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hcl : Disjoint U (Metric.closedBall 0 (Real.sqrt ε)) := by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hsq.ne']
    exact hd.closure_right hU
  have hpos : ∀ x ∈ U, ε < ‖x‖ ^ 2 := by
    intro x hxU
    have h1 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt ε) := Set.disjoint_left.mp hcl hxU
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h1
    have h2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith
  have hinj : Set.InjOn (Φ ε) U := by
    intro x hx y hy hxy
    have nx := OMA.P_arxiv_1908_10766.norm_Φ ε hε x (hpos x hx)
    have ny := OMA.P_arxiv_1908_10766.norm_Φ ε hε y (hpos y hy)
    have hn : ‖x‖ = ‖y‖ := by
      have e1 : Real.sqrt (‖x‖ ^ 2 - ε) = Real.sqrt (‖y‖ ^ 2 - ε) := by rw [← nx, ← ny, hxy]
      have e2 := congrArg (fun t => t ^ 2) e1
      rw [Real.sq_sqrt (by linarith [hpos x hx]), Real.sq_sqrt (by linarith [hpos y hy])] at e2
      have hx0 := norm_nonneg x
      have hy0 := norm_nonneg y
      apply le_antisymm <;> nlinarith
    have hy2 := hpos y hy
    have hy0 : 0 < ‖y‖ := by
      rcases (norm_nonneg y).lt_or_eq with h | h
      · exact h
      · rw [← h] at hy2; nlinarith
    have hc : Real.sqrt (‖y‖ ^ 2 - ε) / ‖y‖ ≠ 0 :=
      (div_pos (Real.sqrt_pos.mpr (by linarith)) hy0).ne'
    unfold Φ at hxy
    rw [hn] at hxy
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hc hxy
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet
    (fun x hx => (OMA.P_arxiv_1908_10766.hasFDerivAt_Φ ε hε x (hpos x hx)).hasFDerivWithinAt) hinj]
  rw [setLIntegral_congr_fun hU.measurableSet (g := fun _ => 1)
    (fun x hx => by simp [OMA.P_arxiv_1908_10766.det_D ε hε x (hpos x hx)])]
  simp
