import ChargeContinuity.SkelCDef

/-!
# `StC5`, part 2: comparison of the penalties of two sequences of levels

`pen_le_add`: if the increments `f_{m+l}(x) - f_m(z_i)` of two sequences differ by at most `S(x_{j_i})` on the sections, and `∫_{J_i} S ≤ c |J_i|`, then `U_i(A; f) ≤ U_i(A; f') + c`. `A` is any set; only `S` has to be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open NonposCharge.Proofs.Mean (Fld kf)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal

namespace ChargeContinuity.C5

variable {d : ℕ}

theorem lexc_le_add {α : ℝ} {m : ℕ} {c x : Space d} {f f' : Fld d} {s : ℝ≥0∞}
    (h : ∀ l : ℕ, ENNReal.ofReal |(f (m + l) x - f m c) - (f' (m + l) x - f' m c)| ≤ s) : lexc α m c f x ≤ lexc α m c f' x + s := by
  refine iSup_le fun l => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun l : ℕ => ENNReal.ofReal (f' (m + l) x - f' m c - α * (l * Real.log 2))) l) (h l))
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [le_abs_self ((f (m + l) x - f m c) - (f' (m + l) x - f' m c))]

theorem secPen_le_add {α : ℝ} {m : ℕ} {T : Tgt d} {i : Fin 2} {f f' : Fld d} {A : Set (Space d)} {τ : ℝ} {s : ℝ≥0∞}
    (h : ∀ x ∈ A ∩ T.W m i, x (T.j i) = τ → ∀ l : ℕ, ENNReal.ofReal |(f (m + l) x - f m (T.z i)) - (f' (m + l) x - f' m (T.z i))| ≤ s) :
    secPen α m T i f A τ ≤ secPen α m T i f' A τ + s := by
  rw [secPen, secPen, ← min_add_add_right]
  refine le_min ((min_le_left _ _).trans le_self_add) ((min_le_right _ _).trans ?_)
  simp only [ENNReal.iInf_add]
  exact iInf₂_mono fun x hx => lexc_le_add (h x hx.1 hx.2)

/-- **Comparison of `U_i(A)` at two sequences of levels.** -/
theorem pen_le_add [NeZero d] {α : ℝ} {m : ℕ} {T : Tgt d} {i : Fin 2} {f f' : Fld d} {A : Set (Space d)} {S : ℝ → ℝ≥0∞} (hS : Measurable S) {c : ℝ≥0∞}
    (h : ∀ x ∈ A ∩ T.W m i, x (T.j i) ∈ T.J m i → ∀ l : ℕ, ENNReal.ofReal |(f (m + l) x - f m (T.z i)) - (f' (m + l) x - f' m (T.z i))| ≤ S (x (T.j i)))
    (hI : ∫⁻ s in T.J m i, S s ≤ c * volume (T.J m i)) : pen α m T i f A ≤ pen α m T i f' A + c := by
  obtain ⟨h0, h1⟩ := volume_J T m i
  have h2 : ∫⁻ s in T.J m i, secPen α m T i f A s ≤ (∫⁻ s in T.J m i, secPen α m T i f' A s) + c * volume (T.J m i) := by
    refine le_trans ?_ (add_le_add le_rfl hI)
    rw [← lintegral_add_right _ hS]
    exact setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun s hs => secPen_le_add fun x hx hxs l => by
      subst hxs; exact h x hx hs l
  rw [pen, pen]
  refine (ENNReal.div_le_div_right h2 _).trans_eq ?_
  rw [ENNReal.add_div, ENNReal.mul_div_cancel_right h0 h1]

theorem pen_ne_top [NeZero d] (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) : pen α m T i f A ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (pen_le α m T i f A)

/-- the real form -/
theorem toReal_pen_le_add [NeZero d] {α : ℝ} {m : ℕ} {T : Tgt d} {i : Fin 2} {f f' : Fld d} {A : Set (Space d)} {c : ℝ} (hc : 0 ≤ c)
    (h : pen α m T i f A ≤ pen α m T i f' A + ENNReal.ofReal c) : (pen α m T i f A).toReal ≤ (pen α m T i f' A).toReal + c := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨pen_ne_top α m T i f' A, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add (pen_ne_top α m T i f' A) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at this

/-- the increments of `f + v` and `f + v'` differ by the increment of `v - v'` -/
theorem incr_sub (K : NoiseKernel d) (f : Fld d) (v v' : WhiteNoiseIndex d) (m l : ℕ) (x z : Space d) :
    ((f + kf K v) (m + l) x - (f + kf K v) m z) - ((f + kf K v') (m + l) x - (f + kf K v') m z) = kf K (v - v') (m + l) x - kf K (v - v') m z := by
  simp only [Pi.add_apply, ContinuousMap.add_apply, NonposCharge.Proofs.Mean.kf_apply, inner_sub_left]; ring

end ChargeContinuity.C5
