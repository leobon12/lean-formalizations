import MinkowskiContent.Moments.Scale

/-!
# The exponent `Δ_q = dq/χ(q)` (blueprint B §0, F0 (iv); packet MB-1)

Source: blueprint `blueprint/B.md` §0, F0 (iv) (the small-radius exponent of Proposition 3.2 in the blueprint's form).
With `Q = d/γ + γ/2`, `Δ = γ/ξ`, `χ(s) = ξQs − ξ²s²/2` (MA-2's `chi`) and `q⁺ = 2Q/ξ − Δ`:

* `deltaQ_gt`: `Δ < Δ_q` for `q > Δ` (`χ(q)/q = ξQ − ξ²q/2` is strictly decreasing and equals `d/Δ` at `q = Δ`);
* `deltaQ_lt`: `Δ_q < q` for `q ∈ (Δ, q⁺)` (`χ(q) > d`, MA-3's `lt_chi_of_mem`);
* `lt_chi_deltaQ`: `χ(Δ_q) > d` (so `Δ_q ∈ (Δ, q⁺)` is itself an admissible exponent);
* `tendsto_deltaQ`: `Δ_q → Δ` as `q → Δ`.

Only `γ, ξ > 0` and `d ≥ 1` are used. (With `Scale/Moments.lean` any exponent `p ∈ (Δ, q⁺)` with a full-cube moment can be
used directly as the small-radius exponent; `Δ_q` is provided for the blueprint's parameter bookkeeping.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace MinkowskiContent.Scale

open MinkowskiContent.Coarse (chi)

/-- `Δ_q = d q / χ(q)`. -/
def deltaQ (d : ℕ) (ξ Q q : ℝ) : ℝ := d * q / chi ξ Q q

variable {d : ℕ} {γ ξ : ℝ}

/-- `χ(q) = q (ξQ − ξ²q/2)`. -/
theorem chi_eq_mul (ξ Q q : ℝ) : chi ξ Q q = q * (ξ * Q - ξ ^ 2 * q / 2) := by
  unfold chi; ring

theorem chi_pos_of_mem (hd : 0 < d) (hγ : 0 < γ) (hξ : 0 < ξ) {q : ℝ} (h1 : γ / ξ < q)
    (h2 : q < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) : 0 < chi ξ ((d : ℝ) / γ + γ / 2) q :=
  lt_trans (Nat.cast_pos.2 hd) (MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' h1 h2)

/-- **F0 (iv)**: `Δ < Δ_q` for `q ∈ (Δ, q⁺)`. -/
theorem deltaQ_gt (hd : 0 < d) (hγ : 0 < γ) (hξ : 0 < ξ) {q : ℝ} (h1 : γ / ξ < q)
    (h2 : q < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) :
    γ / ξ < deltaQ d ξ ((d : ℝ) / γ + γ / 2) q := by
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQ
  have hχ := chi_pos_of_mem hd hγ hξ h1 h2
  have hΔ0 : 0 < γ / ξ := div_pos hγ hξ
  have hq0 : 0 < q := hΔ0.trans h1
  have hdΔ : chi ξ Q (γ / ξ) = d := MinkowskiContent.Moments.chi_div_eq d hγ.ne' hξ.ne'
  rw [deltaQ, lt_div_iff₀ hχ]
  rw [chi_eq_mul] at hdΔ ⊢
  -- `Δ χ(q) = Δ q (ξQ − ξ²q/2) < Δ q (ξQ − ξ²Δ/2) = q χ(Δ) = d q`
  have hdec : ξ * Q - ξ ^ 2 * q / 2 < ξ * Q - ξ ^ 2 * (γ / ξ) / 2 := by
    have : ξ ^ 2 * (γ / ξ) < ξ ^ 2 * q := mul_lt_mul_of_pos_left h1 (by positivity)
    linarith
  calc γ / ξ * (q * (ξ * Q - ξ ^ 2 * q / 2)) < γ / ξ * (q * (ξ * Q - ξ ^ 2 * (γ / ξ) / 2)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdec hq0) hΔ0
    _ = q * (γ / ξ * (ξ * Q - ξ ^ 2 * (γ / ξ) / 2)) := by ring
    _ = d * q := by rw [hdΔ]; ring

/-- **F0 (iv)**: `Δ_q < q` for `q ∈ (Δ, q⁺)`. -/
theorem deltaQ_lt (hd : 0 < d) (hγ : 0 < γ) (hξ : 0 < ξ) {q : ℝ} (h1 : γ / ξ < q)
    (h2 : q < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) :
    deltaQ d ξ ((d : ℝ) / γ + γ / 2) q < q := by
  have hχ := chi_pos_of_mem hd hγ hξ h1 h2
  have hq0 : 0 < q := (div_pos hγ hξ).trans h1
  rw [deltaQ, div_lt_iff₀ hχ]
  have := MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' h1 h2
  nlinarith

/-- `χ(Δ_q) > d`: `Δ_q ∈ (Δ, q⁺)`. -/
theorem lt_chi_deltaQ (hd : 0 < d) (hγ : 0 < γ) (hξ : 0 < ξ) {q : ℝ} (h1 : γ / ξ < q)
    (h2 : q < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) :
    (d : ℝ) < chi ξ ((d : ℝ) / γ + γ / 2) (deltaQ d ξ ((d : ℝ) / γ + γ / 2) q) :=
  MinkowskiContent.Moments.lt_chi_of_mem d hγ.ne' hξ.ne' (deltaQ_gt hd hγ hξ h1 h2)
    ((deltaQ_lt hd hγ hξ h1 h2).trans h2)

/-- `Δ_q → Δ` as `q → Δ`. -/
theorem tendsto_deltaQ (hd : 0 < d) (hγ : 0 < γ) (hξ : 0 < ξ) :
    Tendsto (deltaQ d ξ ((d : ℝ) / γ + γ / 2)) (𝓝 (γ / ξ)) (𝓝 (γ / ξ)) := by
  have hdΔ : chi ξ ((d : ℝ) / γ + γ / 2) (γ / ξ) = d := MinkowskiContent.Moments.chi_div_eq d hγ.ne' hξ.ne'
  have hcont : Continuous fun q : ℝ => chi ξ ((d : ℝ) / γ + γ / 2) q := by unfold chi; fun_prop
  have hnum : Continuous fun q : ℝ => (d : ℝ) * q := continuous_const.mul continuous_id
  have h := (hnum.tendsto (γ / ξ)).div (hcont.tendsto (γ / ξ))
    (by rw [hdΔ]; exact Nat.cast_ne_zero.2 hd.ne')
  have hval : (d : ℝ) * (γ / ξ) / chi ξ ((d : ℝ) / γ + γ / 2) (γ / ξ) = γ / ξ := by
    rw [hdΔ]; field_simp
  rw [hval] at h
  exact h

end MinkowskiContent.Scale
