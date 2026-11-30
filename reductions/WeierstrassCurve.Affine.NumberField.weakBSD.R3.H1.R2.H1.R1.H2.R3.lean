import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1

/-! Test for poles using Taylor coefficients on the line of real part two.
The first input supplies the Taylor germs from a single absolute convergence
estimate. The second bounds their coefficients on every smaller radius.
The constants need not be uniform in the height or the radius. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3

open scoped Topology NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) (7 / 4)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (c : ℂ), c.re = 2 →
    ∀ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt E.LSeries p c →
    ∀ r : ℝ≥0, (r : ℝ) < 3 / 2 → ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ * (r : ℝ) ^ n ≤ C

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro hconv hcoeff K _ _ _ E _ G hG hagree z hzlo hzhi
  let c : ℂ := z + ((2 - z.re : ℝ) : ℂ)
  have hc : c.re = 2 := by simp [c]
  have hd : dist z c < 3 / 2 := by
    simp only [c, dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨s, hds, hs⟩ := exists_between hd
  let r : ℝ≥0 := ⟨s, le_trans dist_nonneg hds.le⟩
  have hcenter : AnalyticAt ℂ E.LSeries c := by
    apply LSeries_analyticOnNhd (fun n => (E.LFunction n : ℂ))
    apply lt_of_le_of_lt (hconv K E).abscissaOfAbsConv_le
    rw [hc]
    norm_num
  obtain ⟨p, hp⟩ := hcenter
  obtain ⟨C, hC⟩ := hcoeff K E c hc p hp r hs
  have hr := p.le_radius_of_bound C hC
  let U := Metric.ball c s
  let F := fun w : ℂ => p.sum (w - c)
  have hF : AnalyticOnNhd ℂ F U := by
    intro w hw
    have hdist : dist w c < (r : ℝ) := hw
    have hmem : w - c ∈ Metric.eball 0 p.radius := by
      apply lt_of_lt_of_le _ hr
      rw [edist_dist, dist_zero_right, ← dist_eq_norm]
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hds)).mpr hdist
    have hsub : AnalyticAt ℂ (fun v : ℂ => v - c) w := analyticAt_id.sub analyticAt_const
    exact (p.analyticOnNhd _ hmem).comp (f := fun v : ℂ => v - c) hsub
  have hGU : MeromorphicOn G U := by
    intro w hw
    apply hG w
    have hdist : ‖c - w‖ < s := by simpa [dist_eq_norm, norm_sub_rev] using (show dist w c < s from hw)
    have := Complex.re_le_norm (c - w)
    rw [Complex.sub_re, hc] at this
    change 1 / 2 < w.re
    linarith
  have hstart : meromorphicOrderAt (G - F) c = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hp.eventually_hasSum_sub,
      (Complex.isOpen_re_gt (3 / 2)).mem_nhds (show 3 / 2 < c.re by rw [hc]; norm_num)]
      with w hw hwr
    exact sub_eq_zero.mpr ((hagree w hwr).trans hw.tsum_eq.symm)
  have hzU : z ∈ U := hds
  have hcU : c ∈ U := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hds)
  have hend : meromorphicOrderAt (G - F) z = ⊤ := by
    by_contra h
    exact ((hGU.sub hF.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_ball c s).isPreconnected hzU hcU h) hstart
  have heq : G =ᶠ[𝓝[≠] z] F := (meromorphicOrderAt_eq_top_iff.mp hend).mono
    fun w hw => sub_eq_zero.mp hw
  rw [meromorphicOrderAt_congr heq]
  exact (hF z hzU).meromorphicOrderAt_nonneg

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3
