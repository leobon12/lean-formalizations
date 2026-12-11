import GMCTilings.Frozen.Coupling
import GMCTilings.Frozen.Alpha
import GMCTilings.Frozen.Theta
import GMCTilings.Frozen.Kappa
import GMCTilings.Frozen.InRange
import Mathlib

/-!
# Thin module: `Prototype/Params`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `coupling`, `alpha`, `theta`, `kappa`, `InRange`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GMCTilings

namespace InRange

variable {d : ℕ} {γ : ℝ} (h : InRange d γ)

include h

lemma three_le_real : (3 : ℝ) ≤ d := by exact_mod_cast h.three_le

/-- `√(2d) - √(2d-1) ≤ 1/4`, since `√(2d) + √(2d-1) ≥ 4`. -/
lemma lt_quarter : γ < 1 / 4 := by
  have hd := h.three_le_real
  have h1 : (2 : ℝ) ≤ Real.sqrt (2 * d) := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have h2 : (2 : ℝ) ≤ Real.sqrt (2 * d - 1) := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hprod : (Real.sqrt (2 * d) - Real.sqrt (2 * d - 1)) * (Real.sqrt (2 * d) + Real.sqrt (2 * d - 1)) = 1 := by
    have e1 : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
    have e2 : Real.sqrt (2 * d - 1) ^ 2 = 2 * d - 1 := Real.sq_sqrt (by linarith)
    nlinarith
  have hpos : 0 < Real.sqrt (2 * d) - Real.sqrt (2 * d - 1) := h.pos.trans h.lt
  have : Real.sqrt (2 * d) - Real.sqrt (2 * d - 1) ≤ 1 / 4 := by nlinarith
  linarith [h.lt]

lemma lt_half : γ < 1 / 2 := h.lt_quarter.trans (by norm_num)

lemma coupling_gt_two : 2 < coupling d γ := by
  have hd := h.three_le_real
  have hγ := h.pos
  have hhalf := h.lt_half
  unfold coupling
  have : (2 : ℝ) < d / γ := by
    rw [lt_div_iff₀ hγ]; nlinarith
  linarith

lemma sq_sub_four_pos : 0 < coupling d γ ^ 2 - 4 := by nlinarith [h.coupling_gt_two]

lemma gamma_lt_coupling : γ < coupling d γ := by
  have hd := h.three_le_real
  have hγ := h.pos
  have hhalf := h.lt_half
  unfold coupling
  have : γ < d / γ := by
    rw [lt_div_iff₀ hγ]; nlinarith
  linarith

/-- (1.2), first identity: `γQ - γ²/2 = d`. -/
lemma gamma_identity : γ * coupling d γ - γ ^ 2 / 2 = d := by
  have hγ := h.pos.ne'
  unfold coupling
  field_simp
  ring

/-- (1.2), second identity: `αQ - α²/2 = 2`. -/
lemma alpha_identity : alpha d γ * coupling d γ - alpha d γ ^ 2 / 2 = 2 := by
  have hs : Real.sqrt (coupling d γ ^ 2 - 4) ^ 2 = coupling d γ ^ 2 - 4 :=
    Real.sq_sqrt h.sq_sub_four_pos.le
  unfold alpha
  nlinarith

lemma sqrt_lt_coupling : Real.sqrt (coupling d γ ^ 2 - 4) < coupling d γ := by
  have hQ := h.coupling_gt_two
  rw [Real.sqrt_lt' (by linarith)]
  linarith

lemma alpha_pos : 0 < alpha d γ := by
  unfold alpha; linarith [h.sqrt_lt_coupling]

/-- `α < γ`: `x ↦ xQ - x²/2` increases on `[0, Q]`, takes the value `2` at `α` and `d ≥ 3` at `γ`. -/
lemma alpha_lt_gamma : alpha d γ < γ := by
  have hα := h.alpha_identity
  have hγ := h.gamma_identity
  have hd := h.three_le_real
  have hγQ := h.gamma_lt_coupling
  have hαQ : alpha d γ < coupling d γ := by
    unfold alpha; linarith [Real.sqrt_pos.2 h.sq_sub_four_pos]
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-- `κ = √(Q² - 4) > 0`. -/
lemma kappa_pos : 0 < kappa d γ := by
  unfold kappa alpha
  have := Real.sqrt_pos.2 h.sq_sub_four_pos
  linarith

lemma theta_pos : 0 < theta d γ := div_pos h.alpha_pos h.pos

lemma theta_lt_one : theta d γ < 1 := (div_lt_one h.pos).2 h.alpha_lt_gamma

/-- (1.2), third identity: `2 = dϑ + (γ²/2) ϑ(1-ϑ)`. -/
lemma theta_identity : 2 = d * theta d γ + γ ^ 2 / 2 * (theta d γ * (1 - theta d γ)) := by
  have hγ := h.pos.ne'
  have hα := h.alpha_identity
  have hγi := h.gamma_identity
  have hth : theta d γ * γ = alpha d γ := by unfold theta; field_simp
  have e : d * theta d γ + γ ^ 2 / 2 * (theta d γ * (1 - theta d γ)) =
      (γ * coupling d γ - γ ^ 2 / 2) * theta d γ +
        γ ^ 2 / 2 * (theta d γ * (1 - theta d γ)) := by rw [hγi]
  rw [e]
  have : (γ * coupling d γ - γ ^ 2 / 2) * theta d γ + γ ^ 2 / 2 * (theta d γ * (1 - theta d γ)) =
      (theta d γ * γ) * coupling d γ - (theta d γ * γ) ^ 2 / 2 := by ring
  rw [this, hth]
  linarith

/-- The GMC range used by T3 and G11: `γ² < 1/16`. -/
lemma gamma_sq_lt_sixteenth : γ ^ 2 < 1 / 16 := by
  have hγ := h.pos
  have hq := h.lt_quarter
  nlinarith

end InRange

/-- The range (1.1) is nonempty for every `d ≥ 3`: non-vacuity of the parameters. -/
lemma exists_inRange {d : ℕ} (hd : 3 ≤ d) : ∃ γ, InRange d γ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : Real.sqrt (2 * d - 1) < Real.sqrt (2 * d) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  obtain ⟨γ, h0, h1⟩ := exists_between (sub_pos.2 hlt)
  exact ⟨γ, ⟨hd, h0, h1⟩⟩

end GMCTilings
