import Mathlib

/-!
# Schwarz–Ahlfors–Pick theorem (Ahlfors' lemma), statement A

Source: D. Kraus and O. Roth, "Conformal metrics", arXiv:0805.2235, Lemma 3.1 (Ahlfors' Lemma),
with Definitions 2.1, 2.2 and 2.4. Original: L. V. Ahlfors, Trans. AMS 43 (1938) 359–364.

Formalizer A (Noether). Choices:
* ℂ is viewed as the real inner product space ℝ²; `Δ` is Mathlib's Laplacian
  (`InnerProductSpace` instance of `Laplacian`), i.e. ∂²/∂x² + ∂²/∂y².
* The density `lam` is a function `ℂ → ℝ`; every hypothesis and the conclusion only look at
  points of `𝔻 = Metric.ball 0 1`, so its values off `𝔻` are irrelevant.
  (`λ` is a Lean keyword, hence the name `lam`.)
* "Regular": `C²` as a real function (`ContDiffOn ℝ 2`) on the open set `{z ∈ 𝔻 | 0 < lam z}`.
* "λ ≢ 0" (Definition 2.1) is kept as a hypothesis, to follow the source literally.
* The curvature bound is imposed only where `lam z > 0`, where `κ_λ` is defined (Def. 2.4).
-/

namespace TuriMath.SchwarzAhlforsPick.A

open Laplacian

/-- **Ahlfors' Lemma** (Kraus–Roth, Lemma 3.1).

Mapping from the source to the Lean:
* "λ(z)|dz| … on 𝔻"                      — `lam : ℂ → ℝ`, looked at on `Metric.ball (0 : ℂ) 1`.
* "λ : G → [0, +∞)" (Def. 2.1)            — `∀ z ∈ 𝔻, 0 ≤ lam z`.
* "continuous" (Def. 2.1)                 — `ContinuousOn lam 𝔻`.
* "λ ≢ 0" (Def. 2.1)                      — `∃ z ∈ 𝔻, lam z ≠ 0`.
* "regular: λ is C² in {z ∈ G : λ(z) > 0}" (Def. 2.2) — `ContDiffOn ℝ 2 lam {z | z ∈ 𝔻 ∧ 0 < lam z}`.
* "κ_λ(z) := −Δ(log λ)(z)/λ(z)², for z with λ(z) > 0" (Def. 2.4)
  "curvature bounded above by −1"         — `∀ z ∈ 𝔻, 0 < lam z →
                                               -(Δ (fun w ↦ Real.log (lam w)) z) / lam z ^ 2 ≤ -1`.
* "λ(z) ≤ λ_𝔻(z) for every z ∈ 𝔻", with λ_𝔻(z) = 2/(1 − |z|²)
                                          — `∀ z ∈ 𝔻, lam z ≤ 2 / (1 - ‖z‖ ^ 2)`.
-/
def Statement : Prop :=
  ∀ lam : ℂ → ℝ,
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ lam z) →
    ContinuousOn lam (Metric.ball (0 : ℂ) 1) →
    (∃ z ∈ Metric.ball (0 : ℂ) 1, lam z ≠ 0) →
    ContDiffOn ℝ 2 lam {z | z ∈ Metric.ball (0 : ℂ) 1 ∧ 0 < lam z} →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < lam z →
      -(Δ (fun w => Real.log (lam w)) z) / lam z ^ 2 ≤ -1) →
    ∀ z ∈ Metric.ball (0 : ℂ) 1, lam z ≤ 2 / (1 - ‖z‖ ^ 2)

/-! ## Sanity section

The hypotheses can all hold at once: `lam z = exp (‖z‖² − 1)` is positive and smooth, and
`log lam = ‖z‖² − 1` has Laplacian `4 ≥ 1 ≥ lam z ²` on `𝔻`, so its curvature is `≤ −1`.
-/

lemma laplacian_normSq_sub_one :
    Δ (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) = (fun _ : ℂ => (4 : ℝ)) := by
  have h1 : fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) = ⇑((2 : ℝ) • (innerSL ℝ (E := ℂ))) := by
    funext x
    rw [fderiv_sub_const, fderiv_norm_sq_apply]
    ext
    simp [two_smul]
  funext z
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, h1]
  rw [ContinuousLinearMap.fderiv]
  simp
  change 2 * inner ℝ (1 : ℂ) 1 + 2 * inner ℝ Complex.I Complex.I = 4
  norm_num

/-- All hypotheses of `Statement` hold simultaneously for `lam z = exp (‖z‖² − 1)`. -/
example :
    let lam : ℂ → ℝ := fun z => Real.exp (‖z‖ ^ 2 - 1)
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ lam z) ∧
    ContinuousOn lam (Metric.ball (0 : ℂ) 1) ∧
    (∃ z ∈ Metric.ball (0 : ℂ) 1, lam z ≠ 0) ∧
    ContDiffOn ℝ 2 lam {z | z ∈ Metric.ball (0 : ℂ) 1 ∧ 0 < lam z} ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < lam z →
      -(Δ (fun w => Real.log (lam w)) z) / lam z ^ 2 ≤ -1) := by
  intro lam
  have hsmooth : ContDiff ℝ 2 lam := by
    have : ContDiff ℝ 2 (fun z : ℂ => ‖z‖ ^ 2 - 1) := contDiff_norm_sq ℝ |>.sub contDiff_const
    exact Real.contDiff_exp.comp this
  refine ⟨fun z _ => (Real.exp_pos _).le, hsmooth.continuous.continuousOn,
    ⟨0, by simp, (Real.exp_pos _).ne'⟩, hsmooth.contDiffOn, ?_⟩
  intro z hz _
  have hlog : (fun w => Real.log (lam w)) = fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ) := by
    funext w; simp [lam, Real.log_exp]
  rw [hlog, laplacian_normSq_sub_one]
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hle : lam z ≤ 1 := by
    simp only [lam]
    rw [Real.exp_le_one_iff]
    nlinarith [norm_nonneg z]
  have hpos : 0 < lam z := Real.exp_pos _
  show -(4 : ℝ) / lam z ^ 2 ≤ -1
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith

end TuriMath.SchwarzAhlforsPick.A
