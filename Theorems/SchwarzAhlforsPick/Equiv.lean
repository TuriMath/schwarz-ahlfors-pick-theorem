import Mathlib
import Theorems.SchwarzAhlforsPick.A
import Theorems.SchwarzAhlforsPick.B

/-!
# Equivalence of statements A and B (Schwarz–Ahlfors–Pick)

The two statements differ only in how the Laplacian of `log lam` is written (Mathlib's `Δ` in A,
two hand-written iterated real derivatives `lap` in B) and in the order of hypotheses. The key
lemma: for a function that is `C²` near `z`, the two Laplacians agree. This is applied to
`log ∘ lam` at points where `lam > 0` (an open set on which `lam` is `C²`).
-/

namespace TuriMath.SchwarzAhlforsPick

open Laplacian

/-- Second derivative along a line, for `u` of class `C²` near `z`. -/
lemma deriv_deriv_line (u : ℂ → ℝ) (z a v : ℂ) (t0 : ℝ) (hz : a + (t0 : ℝ) • v = z)
    (hu : ContDiffAt ℝ 2 u z) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => u (a + s • v)) t) t0
      = fderiv ℝ (fderiv ℝ u) z v v := by
  have hev : ∀ᶠ w in nhds z, ContDiffAt ℝ 2 u w := hu.eventually (by simp)
  have hline : Continuous (fun t : ℝ => a + t • v) := by fun_prop
  have hlt : Filter.Tendsto (fun t : ℝ => a + t • v) (nhds t0) (nhds z) := by
    have := hline.tendsto t0
    rwa [hz] at this
  have hev2 : ∀ᶠ t in nhds t0, ContDiffAt ℝ 2 u (a + t • v) := hlt.eventually hev
  have h1 : (fun t : ℝ => deriv (fun s : ℝ => u (a + s • v)) t)
      =ᶠ[nhds t0] fun t => fderiv ℝ u (a + t • v) v := by
    filter_upwards [hev2] with t ht
    have hd : DifferentiableAt ℝ u (a + t • v) := ht.differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => a + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add a
    exact (hd.hasFDerivAt.comp_hasDerivAt t hl).deriv
  rw [Filter.EventuallyEq.deriv_eq h1]
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => a + s • v) v t0 := by
    simpa using ((hasDerivAt_id t0).smul_const v).const_add a
  have hl' : HasDerivAt (fun s : ℝ => a + s • v) v t0 := hl
  have hc : HasDerivAt (fun t : ℝ => fderiv ℝ u (a + t • v)) (fderiv ℝ (fderiv ℝ u) z v) t0 := by
    have h0 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) (a + t0 • v) := by
      rw [hz]; exact hdd.hasFDerivAt
    exact h0.comp_hasDerivAt t0 hl'
  have := hc.clm_apply (hasDerivAt_const t0 v)
  simpa using this.deriv

lemma lap_eq_laplacian (u : ℂ → ℝ) (z : ℂ) (hu : ContDiffAt ℝ 2 u z) :
    B.lap u z = Δ u z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  unfold B.lap
  have hu' : ContDiffAt ℝ 2 u z := hu
  have e1 := deriv_deriv_line u z ((z.im : ℝ) * Complex.I) 1 z.re
    (by apply Complex.ext <;> simp) hu
  have e2 := deriv_deriv_line u z (z.re : ℂ) Complex.I z.im
    (by apply Complex.ext <;> simp) hu
  have f1 : (fun x' : ℝ => u ⟨x', z.im⟩) = fun s : ℝ => u (((z.im : ℝ) : ℂ) * Complex.I + s • (1:ℂ)) := by
    funext s; congr 1; apply Complex.ext <;> simp
  have f2 : (fun y' : ℝ => u ⟨z.re, y'⟩) = fun s : ℝ => u (((z.re : ℝ) : ℂ) + s • Complex.I) := by
    funext s; congr 1; apply Complex.ext <;> simp
  rw [f1, f2, e1, e2]
  simp

/-- Where `lam > 0` on the open ball and `lam` is `C²` there, `log ∘ lam` is `C²` at `z`. -/
lemma contDiffAt_log (lam : ℂ → ℝ) (z : ℂ)
    (h : ContDiffOn ℝ 2 lam {w : ℂ | ‖w‖ < 1 ∧ 0 < lam w}) (hz : ‖z‖ < 1) (hp : 0 < lam z)
    (hc : ContinuousOn lam (Metric.ball (0 : ℂ) 1)) :
    ContDiffAt ℝ 2 (fun w => Real.log (lam w)) z := by
  have hopen : IsOpen {w : ℂ | ‖w‖ < 1 ∧ 0 < lam w} := by
    have : {w : ℂ | ‖w‖ < 1 ∧ 0 < lam w} = Metric.ball (0 : ℂ) 1 ∩ {w | 0 < lam w} := by
      ext w; simp
    rw [this]
    exact hc.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Ioi (a := (0:ℝ)))
  have hmem : z ∈ {w : ℂ | ‖w‖ < 1 ∧ 0 < lam w} := ⟨hz, hp⟩
  have hl : ContDiffAt ℝ 2 lam z := h.contDiffAt (hopen.mem_nhds hmem)
  exact hl.log hp.ne'

theorem equiv : A.Statement ↔ B.Statement := by
  have key : ∀ lam : ℂ → ℝ, ContinuousOn lam (Metric.ball (0 : ℂ) 1) →
      ContDiffOn ℝ 2 lam {w : ℂ | ‖w‖ < 1 ∧ 0 < lam w} →
      ∀ z : ℂ, ‖z‖ < 1 → 0 < lam z →
        B.curvature lam z = -(Δ (fun w => Real.log (lam w)) z) / lam z ^ 2 := by
    intro lam hc hd z hz hp
    unfold B.curvature
    rw [lap_eq_laplacian _ _ (contDiffAt_log lam z hd hz hp hc)]
  constructor
  · intro hA lam hc h0 hne hd hcurv z hz
    refine hA lam (fun w hw => h0 w (by simpa using hw)) hc ?_ ?_ ?_ z (by simpa using hz)
    · obtain ⟨w, hw, hw'⟩ := hne
      exact ⟨w, by simpa using hw, hw'⟩
    · simpa using hd
    · intro w hw hp
      rw [← key lam hc hd w (by simpa using hw) hp]
      exact hcurv w (by simpa using hw) hp
  · intro hB lam h0 hc hne hd hcurv z hz
    refine hB lam hc (fun w hw => h0 w (by simpa using hw)) ?_ ?_ ?_ z (by simpa using hz)
    · obtain ⟨w, hw, hw'⟩ := hne
      exact ⟨w, by simpa using hw, hw'⟩
    · simpa using hd
    · intro w hw hp
      rw [key lam hc (by simpa using hd) w hw hp]
      exact hcurv w (by simpa using hw) hp

end TuriMath.SchwarzAhlforsPick
