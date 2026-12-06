import Mathlib

/-!
# Schwarz–Ahlfors–Pick theorem (Ahlfors' lemma, planar form): statement B

Source: D. Kraus and O. Roth, *Conformal metrics*, arXiv:0805.2235, Lemma 3.1, with
Definitions 2.1, 2.2 and 2.4. (Original: L. V. Ahlfors, *An extension of Schwarz's lemma*,
Trans. AMS 43 (1938).)

> **Lemma 3.1 (Ahlfors' Lemma)** Let λ(z) |dz| be a regular conformal pseudo–metric on 𝔻 with
> curvature bounded above by −1. Then λ(z) ≤ λ_𝔻(z) for every z ∈ 𝔻.

This version is written as elementarily as possible: the Laplacian is the sum of the two
iterated one-variable second derivatives along the real and imaginary directions, written out
by hand (`lap` below), rather than Mathlib's `InnerProductSpace.laplacian`.

## Mapping from the source to the Lean

* "𝔻"                                     ↦ the points `z : ℂ` with `‖z‖ < 1`.
* "λ : G → [0, +∞)" (Def. 2.1)             ↦ `lam : ℂ → ℝ` with `0 ≤ lam z` for `‖z‖ < 1`
                                             (values of `lam` off 𝔻 play no role anywhere).
* "continuous" (Def. 2.1)                  ↦ `ContinuousOn lam (Metric.ball 0 1)`.
* "λ ≢ 0" (Def. 2.1)                       ↦ `∃ z, ‖z‖ < 1 ∧ lam z ≠ 0`.
* "pseudo–metric" (Def. 2.2)               ↦ zeros of `lam` in 𝔻 are allowed (no positivity).
* "regular: λ is C² in {z ∈ G : λ(z) > 0}" ↦ `ContDiffOn ℝ 2 lam {z | ‖z‖ < 1 ∧ 0 < lam z}`
                                             (ℂ viewed as the real plane ℝ²).
* "κ_λ(z) := −Δ(log λ)(z)/λ(z)²" (Def 2.4) ↦ `-(lap (fun w => Real.log (lam w)) z) / lam z ^ 2`,
                                             only used at points with `0 < lam z`.
* "Δ"                                      ↦ `lap u z = ∂²u/∂x² + ∂²u/∂y²` at `z = x + iy`.
* "curvature bounded above by −1"          ↦ `∀ z, ‖z‖ < 1 → 0 < lam z → κ ≤ -1`.
* "λ_𝔻(z) = 2 / (1 − |z|²)"                ↦ `2 / (1 - ‖z‖ ^ 2)`.
* "λ(z) ≤ λ_𝔻(z) for every z ∈ 𝔻"          ↦ `∀ z, ‖z‖ < 1 → lam z ≤ 2 / (1 - ‖z‖ ^ 2)`.
-/

namespace TuriMath.SchwarzAhlforsPick.B

/-- The Euclidean Laplacian `∂²u/∂x² + ∂²u/∂y²` of `u : ℂ → ℝ` at `z = x + iy`, written out as
two iterated one-variable derivatives: first along the horizontal line through `z`, then along
the vertical line through `z`. -/
noncomputable def lap (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ => deriv (fun x' : ℝ => u ⟨x', z.im⟩) x) z.re +
  deriv (fun y : ℝ => deriv (fun y' : ℝ => u ⟨z.re, y'⟩) y) z.im

/-- Gauss curvature `κ_λ(z) = −Δ(log λ)(z) / λ(z)²` of the density `lam` at `z`
(meaningful where `lam z > 0`). -/
noncomputable def curvature (lam : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(lap (fun w => Real.log (lam w)) z) / lam z ^ 2

/-- **Ahlfors' lemma.** A regular conformal pseudo-metric `lam(z) |dz|` on the unit disk whose
curvature is at most `−1` (wherever `lam > 0`) is bounded by the hyperbolic density
`2 / (1 − |z|²)`. -/
def Statement : Prop :=
  ∀ lam : ℂ → ℝ,
    ContinuousOn lam (Metric.ball (0 : ℂ) 1) →
    (∀ z : ℂ, ‖z‖ < 1 → 0 ≤ lam z) →
    (∃ z : ℂ, ‖z‖ < 1 ∧ lam z ≠ 0) →
    ContDiffOn ℝ 2 lam {z : ℂ | ‖z‖ < 1 ∧ 0 < lam z} →
    (∀ z : ℂ, ‖z‖ < 1 → 0 < lam z → curvature lam z ≤ -1) →
    ∀ z : ℂ, ‖z‖ < 1 → lam z ≤ 2 / (1 - ‖z‖ ^ 2)

/-! ## Concrete checks of `lap` -/

/-- `Δ(x² + y²) = 4`, here at `z = 0`. -/
example : lap (fun w => w.re ^ 2 + w.im ^ 2) 0 = 4 := by
  have h1 : (fun x : ℝ => deriv (fun x' : ℝ => x' ^ 2 + (0 : ℂ).im ^ 2) x) = fun x => 2 * x := by
    funext x; simp
  have h2 : (fun y : ℝ => deriv (fun y' : ℝ => (0 : ℂ).re ^ 2 + y' ^ 2) y) = fun y => 2 * y := by
    funext y; simp
  simp only [lap]
  rw [h1, h2]
  simp; norm_num

/-- `x² − y²` is harmonic: `Δ(x² − y²) = 0`, here at `z = 1 + 2i`. -/
example : lap (fun w => w.re ^ 2 - w.im ^ 2) ⟨1, 2⟩ = 0 := by
  have h1 : (fun x : ℝ => deriv (fun x' : ℝ => x' ^ 2 - (2 : ℝ) ^ 2) x) = fun x => 2 * x := by
    funext x; simp
  have h2 : (fun y : ℝ => deriv (fun y' : ℝ => (1 : ℝ) ^ 2 - y' ^ 2) y) = fun y => -(2 * y) := by
    funext y; simp
  simp only [lap]
  rw [h1, h2]
  simp

/-- The hyperbolic bound at `z = 1/2`: `2 / (1 − 1/4) = 8/3`. -/
example : (2 : ℝ) / (1 - ‖((1 : ℂ) / 2)‖ ^ 2) = 8 / 3 := by
  rw [norm_div, norm_one]; simp; norm_num

/-! ## Sanity section: the hypotheses can all hold at once

The density `lam(z) = (1/10) · exp(x²)` (`z = x + iy`) is positive, smooth, and
`Δ log lam = Δ (x² + log(1/10)) = 2 ≥ e²/100 ≥ lam(z)²` on 𝔻, so its curvature is `≤ −1`. -/

/-- The example density. -/
noncomputable def lamEx (z : ℂ) : ℝ := (1 / 10) * Real.exp (z.re ^ 2)

lemma lap_log_lamEx (z : ℂ) : lap (fun w => Real.log (lamEx w)) z = 2 := by
  have hlog : ∀ t : ℝ, Real.log ((1 / 10) * Real.exp (t ^ 2)) = Real.log (1 / 10) + t ^ 2 := by
    intro t
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h1 : (fun x : ℝ => deriv (fun x' : ℝ => Real.log (lamEx ⟨x', z.im⟩)) x)
      = fun x => 2 * x := by
    funext x
    simp only [lamEx, hlog]
    simp
  have h2 : (fun y : ℝ => deriv (fun y' : ℝ => Real.log (lamEx ⟨z.re, y'⟩)) y)
      = fun _ => 0 := by
    funext y
    simp only [lamEx]
    simp
  simp only [lap]
  rw [h1, h2]
  simp

example :
    ContinuousOn lamEx (Metric.ball (0 : ℂ) 1) ∧
    (∀ z : ℂ, ‖z‖ < 1 → 0 ≤ lamEx z) ∧
    (∃ z : ℂ, ‖z‖ < 1 ∧ lamEx z ≠ 0) ∧
    ContDiffOn ℝ 2 lamEx {z : ℂ | ‖z‖ < 1 ∧ 0 < lamEx z} ∧
    (∀ z : ℂ, ‖z‖ < 1 → 0 < lamEx z → curvature lamEx z ≤ -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold lamEx; fun_prop
  · intro z _; unfold lamEx; positivity
  · refine ⟨0, by simp, ?_⟩; unfold lamEx; positivity
  · have : ContDiff ℝ 2 lamEx := by
      unfold lamEx
      exact contDiff_const.mul (Real.contDiff_exp.comp
        ((Complex.reCLM.contDiff).pow 2))
    exact this.contDiffOn
  · intro z hz hpos
    have hre : z.re ^ 2 ≤ 1 := by
      have h := Complex.abs_re_le_norm z
      have h0 : |z.re| ≤ 1 := by linarith
      nlinarith [abs_nonneg z.re, sq_abs z.re]
    have hexp : Real.exp (z.re ^ 2) ≤ 3 := by
      calc Real.exp (z.re ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hsq : lamEx z ^ 2 ≤ 2 := by
      unfold lamEx
      have : 0 < Real.exp (z.re ^ 2) := Real.exp_pos _
      nlinarith
    unfold curvature
    rw [lap_log_lamEx, div_le_iff₀ (by positivity)]
    linarith

/-- The conclusion holds for the example at `z = 0`: `lamEx 0 = 1/10 ≤ 2 = 2/(1 − 0)`. -/
example : lamEx 0 ≤ 2 / (1 - ‖(0 : ℂ)‖ ^ 2) := by
  simp [lamEx]; norm_num

end TuriMath.SchwarzAhlforsPick.B
