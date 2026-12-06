import Mathlib
import Theorems.SchwarzAhlforsPick.A
import Theorems.SchwarzAhlforsPick.B
import Theorems.SchwarzAhlforsPick.Equiv

/-!
# Proof of Ahlfors' lemma on the unit disk

Strategy (Kraus–Roth §3, Ahlfors 1938). Fix `R < 1` and put `s z = R² − |z|²`. The continuous
function `lam z * s z` vanishes on the circle `|z| = R`, so on the closed disk it has a maximum
at some `z₀`. If the maximum is positive, `z₀` is interior and `lam z₀ > 0`, and
`log lam + log s` has a local maximum at `z₀`, so its Laplacian there is `≤ 0`. The curvature
hypothesis gives `Δ log lam ≥ lam²` and a direct computation gives `Δ log s = −4R²/s²`, hence
`(lam z₀ * s z₀)² ≤ 4R²`. So `lam z * s z ≤ 2R` on the disk; let `R → 1`.
-/

namespace TuriMath.SchwarzAhlforsPick

open Laplacian Filter Topology

/-- Second-derivative test (non-positivity at a local maximum). -/
lemma deriv2_nonpos {g : ℝ → ℝ} {t0 : ℝ} (hd : DifferentiableAt ℝ g t0)
    (hm : IsLocalMax g t0) : deriv (deriv g) t0 ≤ 0 := by
  by_contra h
  push Not at h
  have h0 := hm.deriv_eq_zero
  have hmin := isLocalMin_of_deriv_deriv_pos h h0 hd.continuousAt
  have heq : ∀ᶠ t in 𝓝 t0, g t = g t0 := by
    filter_upwards [hm, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have hd0 : deriv g =ᶠ[𝓝 t0] fun _ => (0 : ℝ) := by
    filter_upwards [heq.eventually_nhds] with t ht
    have : g =ᶠ[𝓝 t] fun _ => g t0 := ht
    rw [this.deriv_eq]; simp
  rw [hd0.deriv_eq] at h
  simp at h

/-- At a local maximum of a `C²` function the Laplacian is `≤ 0`. -/
lemma laplacian_nonpos_of_isLocalMax (u : ℂ → ℝ) (z : ℂ) (hu : ContDiffAt ℝ 2 u z)
    (hm : IsLocalMax u z) : Δ u z ≤ 0 := by
  have line : ∀ v : ℂ, fderiv ℝ (fderiv ℝ u) z v v ≤ 0 := by
    intro v
    rw [← deriv_deriv_line u z z v 0 (by simp) hu]
    have hl : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    have hl0 : Filter.Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
      simpa using hl.tendsto 0
    have hmax : IsLocalMax (fun s : ℝ => u (z + s • v)) 0 := by
      have : ∀ᶠ t in 𝓝 (0:ℝ), u (z + t • v) ≤ u (z + (0:ℝ) • v) := by
        have := hl0.eventually hm
        simpa using this
      exact this
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => u (z + s • v)) 0 := by
      have hd : DifferentiableAt ℝ u (z + (0:ℝ) • v) := by
        simpa using hu.differentiableAt (by simp)
      exact hd.comp (0:ℝ) (by fun_prop)
    exact deriv2_nonpos hdiff hmax
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  have h1 := line 1
  have h2 := line Complex.I
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith


/-- One-variable second derivative of `log (c - t²)`. -/
lemma deriv2_log_sub_sq (c t0 : ℝ) (h : 0 < c - t0 ^ 2) :
    deriv (deriv (fun t : ℝ => Real.log (c - t ^ 2))) t0
      = (-2 * c - 2 * t0 ^ 2) / (c - t0 ^ 2) ^ 2 := by
  have hD : ∀ t : ℝ, 0 < c - t ^ 2 →
      HasDerivAt (fun t : ℝ => Real.log (c - t ^ 2)) (-2 * t / (c - t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c - t ^ 2) (-(2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub c)
    have := h1.log ht.ne'
    convert this using 1
    ring
  have hopen : ∀ᶠ t in 𝓝 t0, 0 < c - t ^ 2 := by
    have : ContinuousAt (fun t : ℝ => c - t ^ 2) t0 := by fun_prop
    exact this.eventually (lt_mem_nhds h)
  have hev : deriv (fun t : ℝ => Real.log (c - t ^ 2)) =ᶠ[𝓝 t0] fun t => -2 * t / (c - t ^ 2) := by
    filter_upwards [hopen] with t ht
    exact (hD t ht).deriv
  rw [hev.deriv_eq]
  have hq : HasDerivAt (fun t : ℝ => -2 * t / (c - t ^ 2))
      (((-2) * (c - t0 ^ 2) - (-2 * t0) * (-(2 * t0))) / (c - t0 ^ 2) ^ 2) t0 := by
    have h1 : HasDerivAt (fun t : ℝ => c - t ^ 2) (-(2 * t0)) t0 := by
      simpa using ((hasDerivAt_pow 2 t0).const_sub c)
    have h2 : HasDerivAt (fun t : ℝ => -2 * t) (-2) t0 := by
      simpa using (hasDerivAt_id t0).const_mul (-2 : ℝ)
    exact h2.div h1 h.ne'
  rw [hq.deriv]
  ring

/-- `Δ log (R² - |z|²) = -4R² / (R² - |z|²)²` where `|z| < R`. -/
lemma laplacian_log_sub_normSq (R : ℝ) (z : ℂ) (h : 0 < R ^ 2 - ‖z‖ ^ 2) :
    Δ (fun w : ℂ => Real.log (R ^ 2 - ‖w‖ ^ 2)) z = -4 * R ^ 2 / (R ^ 2 - ‖z‖ ^ 2) ^ 2 := by
  have hsm : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (R ^ 2 - ‖w‖ ^ 2)) z :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt).log h.ne'
  rw [← lap_eq_laplacian _ _ hsm]
  unfold B.lap
  have hn : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    have := hn z.re z.im; simpa using this
  have f1 : (fun x : ℝ => deriv (fun x' : ℝ => Real.log (R ^ 2 - ‖(⟨x', z.im⟩ : ℂ)‖ ^ 2)) x)
      = deriv (fun t : ℝ => Real.log ((R ^ 2 - z.im ^ 2) - t ^ 2)) := by
    funext x
    congr 1; funext t; rw [hn]; congr 1; ring
  have f2 : (fun y : ℝ => deriv (fun y' : ℝ => Real.log (R ^ 2 - ‖(⟨z.re, y'⟩ : ℂ)‖ ^ 2)) y)
      = deriv (fun t : ℝ => Real.log ((R ^ 2 - z.re ^ 2) - t ^ 2)) := by
    funext y
    congr 1; funext t; rw [hn]; congr 1; ring
  simp only [f1, f2]
  rw [hz] at h ⊢
  rw [deriv2_log_sub_sq _ _ (by linarith), deriv2_log_sub_sq _ _ (by linarith)]
  have hs : R ^ 2 - (z.re ^ 2 + z.im ^ 2) ≠ 0 := h.ne'
  have e1 : R ^ 2 - z.im ^ 2 - z.re ^ 2 = R ^ 2 - (z.re ^ 2 + z.im ^ 2) := by ring
  have e2 : R ^ 2 - z.re ^ 2 - z.im ^ 2 = R ^ 2 - (z.re ^ 2 + z.im ^ 2) := by ring
  rw [e1, e2]
  field_simp
  ring


/-- The maximum-principle step: on every disk of radius `R < 1`, `lam * (R² - |z|²) ≤ 2R`. -/
lemma bound_on_disk (lam : ℂ → ℝ)
    (hc : ContinuousOn lam (Metric.ball (0 : ℂ) 1))
    (h0 : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ lam z)
    (hd : ContDiffOn ℝ 2 lam {z : ℂ | ‖z‖ < 1 ∧ 0 < lam z})
    (hcurv : ∀ z : ℂ, ‖z‖ < 1 → 0 < lam z →
      -(Δ (fun w => Real.log (lam w)) z) / lam z ^ 2 ≤ -1)
    (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) :
    ∀ z : ℂ, ‖z‖ ≤ R → lam z * (R ^ 2 - ‖z‖ ^ 2) ≤ 2 * R := by
  set F : ℂ → ℝ := fun z => lam z * (R ^ 2 - ‖z‖ ^ 2) with hF
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) R) :=
    (hc.mono hsub).mul (by fun_prop)
  obtain ⟨z0, hz0, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR0.le⟩ hFc
  have key : F z0 ≤ 2 * R := by
    by_cases hpos : F z0 ≤ 0
    · linarith
    push Not at hpos
    have hz0R : ‖z0‖ ≤ R := by simpa using hz0
    have hz0lt : ‖z0‖ < R := by
      rcases hz0R.lt_or_eq with h | h
      · exact h
      · exfalso
        have : F z0 = 0 := by simp [hF, h]
        linarith
    have hs0 : 0 < R ^ 2 - ‖z0‖ ^ 2 := by nlinarith [norm_nonneg z0]
    have hz01 : ‖z0‖ < 1 := by linarith
    have hlam0 : 0 < lam z0 := by
      rcases (h0 z0 hz01).lt_or_eq with h | h
      · exact h
      · exfalso
        have : F z0 = 0 := by simp [hF, ← h]
        linarith
    -- local max of `log lam + log s`
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z0 := Metric.isOpen_ball.mem_nhds (by simpa using hz01)
    have hlamev : ∀ᶠ w in 𝓝 z0, 0 < lam w :=
      ((hc.continuousAt hball).eventually (lt_mem_nhds hlam0))
    have hsev : ∀ᶠ w in 𝓝 z0, 0 < R ^ 2 - ‖w‖ ^ 2 := by
      have : ContinuousAt (fun w : ℂ => R ^ 2 - ‖w‖ ^ 2) z0 := by fun_prop
      exact this.eventually (lt_mem_nhds hs0)
    have hRev : ∀ᶠ w in 𝓝 z0, w ∈ Metric.closedBall (0 : ℂ) R := by
      have : Metric.ball (0 : ℂ) R ∈ 𝓝 z0 := Metric.isOpen_ball.mem_nhds (by simpa using hz0lt)
      exact Filter.mem_of_superset this Metric.ball_subset_closedBall
    have hlocmax : IsLocalMax ((fun w => Real.log (lam w)) + (fun w : ℂ => Real.log (R ^ 2 - ‖w‖ ^ 2))) z0 := by
      filter_upwards [hlamev, hsev, hRev] with w hw1 hw2 hw3
      have hle : F w ≤ F z0 := hmax hw3
      simp only [Pi.add_apply]
      rw [← Real.log_mul hw1.ne' hw2.ne', ← Real.log_mul hlam0.ne' hs0.ne']
      exact Real.log_le_log (mul_pos hw1 hw2) hle
    have hc1 : ContDiffAt ℝ 2 (fun w => Real.log (lam w)) z0 :=
      contDiffAt_log lam z0 hd hz01 hlam0 hc
    have hc2 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (R ^ 2 - ‖w‖ ^ 2)) z0 :=
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt).log hs0.ne'
    have hle := laplacian_nonpos_of_isLocalMax _ z0 (hc1.add hc2) hlocmax
    have hadd := hc1.laplacian_add hc2
    rw [laplacian_log_sub_normSq R z0 hs0] at hadd
    have hle' : Δ (fun w => Real.log (lam w)) z0 + -4 * R ^ 2 / (R ^ 2 - ‖z0‖ ^ 2) ^ 2 ≤ 0 := by
      rw [← hadd]; exact hle
    have hk := hcurv z0 hz01 hlam0
    have hlam2 : 0 < lam z0 ^ 2 := by positivity
    have hge : lam z0 ^ 2 ≤ Δ (fun w => Real.log (lam w)) z0 := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hlam2] at hk
      linarith
    have h3 : lam z0 ^ 2 ≤ 4 * R ^ 2 / (R ^ 2 - ‖z0‖ ^ 2) ^ 2 := by
      have : -4 * R ^ 2 / (R ^ 2 - ‖z0‖ ^ 2) ^ 2 = -(4 * R ^ 2 / (R ^ 2 - ‖z0‖ ^ 2) ^ 2) := by
        ring
      linarith
    rw [le_div_iff₀ (by positivity)] at h3
    by_contra hcon
    push Not at hcon
    have : (F z0) ^ 2 ≤ (2 * R) ^ 2 := by
      calc (F z0) ^ 2 = lam z0 ^ 2 * (R ^ 2 - ‖z0‖ ^ 2) ^ 2 := by simp only [hF]; ring
        _ ≤ 4 * R ^ 2 := h3
        _ = (2 * R) ^ 2 := by ring
    nlinarith
  intro z hz
  have : F z ≤ F z0 := hmax (by simpa using hz)
  exact le_trans this key


/-- **Ahlfors' lemma** (statement A), proved by the maximum principle on shrinking disks. -/
theorem main : A.Statement := by
  intro lam h0 hc _ hd hcurv z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hs : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [le_div_iff₀ hs]
  have hlim : Filter.Tendsto (fun R : ℝ => 2 * R - lam z * (R ^ 2 - ‖z‖ ^ 2))
      (𝓝[<] 1) (𝓝 (2 * 1 - lam z * (1 ^ 2 - ‖z‖ ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ R : ℝ in 𝓝[<] 1, 0 ≤ 2 * R - lam z * (R ^ 2 - ‖z‖ ^ 2) := by
    have h1 : ∀ᶠ R : ℝ in 𝓝[<] 1, ‖z‖ < R := by
      have : Set.Ioi ‖z‖ ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds hz1
      exact nhdsWithin_le_nhds this
    filter_upwards [h1, self_mem_nhdsWithin] with R hR hR1
    have hR1' : R < 1 := hR1
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg z) hR
    have := bound_on_disk lam hc (fun w hw => h0 w (by simpa using hw)) (by simpa using hd)
      (fun w hw hp => hcurv w (by simpa using hw) hp) R hR0 hR1' z hR.le
    linarith
  have := ge_of_tendsto hlim hev
  nlinarith

end TuriMath.SchwarzAhlforsPick
