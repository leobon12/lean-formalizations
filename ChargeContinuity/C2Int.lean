import ChargeContinuity.SkelCDef
import StrongConfluence.AttLevel

/-!
# `StC2`, part 1: the penalty along one cheap step, (3.7) (deterministic)

* `level_int`: (2.7) as an integral over the levels of a height `g`: the first hits of the levels.
* `StepData`: a piece `[a,c]` of a path which starts near the target `z`, first reaches distance `r = 2^{-m}` at `b` with a rise `≥ r/d` of the signed coordinate, reaches distance `3r` at `c`, has length `≤ 3e^{ηm}u_m(z)`, and whose exits to distance `2^{-m-l}` cost at least `e^{-η(m+l)}u_{m+l}`.
* `pen_le_step`: then the penalty of every set which contains the step, seen from `v`, `|v| ≤ r/(100d)`, is at most `ηm + 2ηm/t + 18d/(t(1-q₀))`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge.Proofs.Mean (Fld sh)
open HigherDimLFPP.DGZ (cbox)
open StrongConfluence.Att (hitTime hitTime_mem hitTime_mono le_hitTime apply_hitTime integral_increment_le)
open scoped ENNReal NNReal

namespace ChargeContinuity.C2
open Skel Skel.Sec3

/-- **(2.7), integrated**: `∫ low(x(w)) dw ≤ h · len P`, `x(w)` the first point of `P` at the level `w` of `g`. -/
theorem level_int {X : Type*} (D : ExtMetric X) {P : ℝ → X} {g : X → ℝ} {u v : ℝ} (hP : D.IsCurve P u v) (hfin : D.len P u v ≠ ∞) (hg : ContinuousOn (fun r => g (P r)) (Icc u v))
    {α β h : ℝ} (hαβ : α ≤ β) (hh : 0 ≤ h) (hstart : g (P u) ≤ α) (hend : β + h ≤ g (P v)) {low : X → ℝ≥0∞}
    (hlow : ∀ s ∈ Icc u v, ∀ s' ∈ Icc s v, g (P s) + h ≤ g (P s') → low (P s) ≤ D.len P s s') :
    ∫⁻ w in Icc α β, low (P (hitTime (fun r => g (P r)) u v w)) ≤ ENNReal.ofReal h * D.len P u v := by
  have huv := hP.1
  set f : ℝ → ℝ := fun r => g (P r)
  set τ : ℝ → ℝ := hitTime f u v
  have hτ : ∀ t, τ t ∈ Icc u v := hitTime_mem huv
  have hτm : Monotone τ := hitTime_mono huv
  have hle : ∀ t, D.len P u (τ t) ≤ D.len P u v := fun t => eVariationOn.mono _ (Icc_subset_Icc le_rfl (hτ t).2)
  have hne : ∀ t, D.len P u (τ t) ≠ ⊤ := fun t => ((hle t).trans_lt hfin.lt_top).ne
  set F : ℝ → ℝ := fun t => (D.len P u (τ t)).toReal
  have hF : Monotone F := fun s t hst => ENNReal.toReal_mono (hne t) (eVariationOn.mono _ (Icc_subset_Icc le_rfl (hτm hst)))
  have hF0 : ∀ t, 0 ≤ F t := fun t => ENNReal.toReal_nonneg
  have hFB : ∀ t, F t ≤ (D.len P u v).toReal := fun t => ENNReal.toReal_mono hfin (hle t)
  have hinc : ∀ s t, s ≤ t → ENNReal.ofReal (F t - F s) = D.len P (τ s) (τ t) := by
    intro s t hst
    have hadd := D.len_add P (hτ s).1 (hτm hst)
    rw [ENNReal.ofReal_sub _ (hF0 s), ENNReal.ofReal_toReal (hne t), ENNReal.ofReal_toReal (hne s), ← hadd, ENNReal.add_sub_cancel_left (hne s)]
  have hnn : ∀ t, 0 ≤ F (t + h) - F t := fun t => sub_nonneg.2 (hF (by linarith))
  have hii : IntervalIntegrable (fun t => F (t + h) - F t) volume α β :=
    (show Monotone fun t => F (t + h) from fun s t hst => hF (by linarith)).intervalIntegrable.sub hF.intervalIntegrable
  calc _ ≤ ∫⁻ t in Icc α β, ENNReal.ofReal (F (t + h) - F t) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hst : t ≤ t + h := by linarith
        have htv : t ≤ f v := by linarith [ht.2]
        have hft : f (τ t) = t := apply_hitTime hg huv (hstart.trans ht.1) htv
        rw [hinc t _ hst]
        refine hlow (τ t) (hτ t) _ ⟨hτm hst, (hτ _).2⟩ ?_
        rw [show g (P (τ t)) = t from hft]
        exact le_hitTime hg huv (by linarith [ht.2] : t + h ≤ f v)
    _ ≤ _ := by
        rw [← setLIntegral_congr Ioc_ae_eq_Icc, ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).1 hii) (ae_of_all _ hnn), ← intervalIntegral.integral_of_le hαβ]
        calc _ ≤ ENNReal.ofReal (h * (D.len P u v).toReal) := ENNReal.ofReal_le_ofReal (integral_increment_le hF hF0 hFB hh)
          _ = _ := by rw [ENNReal.ofReal_mul hh, ENNReal.ofReal_toReal hfin]

variable {d : ℕ}

theorem msh_exp (k : ℕ) : msh k = Real.exp (-(k * Real.log 2)) := by
  rw [msh, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← Real.exp_nat_mul, Real.log_inv]; congr 1; ring

theorem msh_add (m l : ℕ) : msh (m + l) = msh m * msh l := pow_add _ _ _

/-- the unit `2^{-kχ}e^{tf_k(x)}` -/
def un (χ t : ℝ) (f : Fld d) (k : ℕ) (x : Space d) : ℝ := msh k ^ χ * Real.exp (t * f k x)

theorem un_exp (χ t : ℝ) (f : Fld d) (k : ℕ) (x : Space d) : un χ t f k x = Real.exp (-(k * Real.log 2) * χ + t * f k x) := by
  rw [un, msh_exp, ← Real.exp_mul, ← Real.exp_add]

/-- the ratio of the geometric series in (3.7) -/
def q₀ : ℝ := Real.exp (-(Real.log 2 / 4))

theorem q₀_lt : q₀ < 1 := by
  have := Real.log_pos one_lt_two
  rw [q₀, Real.exp_lt_one_iff]; linarith

theorem q₀_pos : 0 < q₀ := Real.exp_pos _

/-- **a cheap step at the target `(z, j, σ)`**; see the head of the file. `f` are the levels, `D` the metric. -/
structure StepData (D : ExtMetric (Space d)) (f : Fld d) (χ t η : ℝ) (m : ℕ) (z : Space d) (j : Fin d) (σ : ℝ) (P : ℝ → Space d) (a b c : ℝ) : Prop where
  path : IsPath D P a c
  cont : ContinuousOn P (Icc a c)
  mem : b ∈ Icc a c
  near : ∀ s ∈ Icc a b, ‖P s - P a‖ ≤ msh m
  far : 3 * msh m ≤ ‖P c - P a‖
  sgn : σ = 1 ∨ σ = -1
  rise : msh m / d ≤ σ * (P b j - P a j)
  ctr : ∀ k, |P a k - z k| ≤ msh m / (100 * d)
  cheap : D.len P a c ≤ ENNReal.ofReal (3 * Real.exp (η * m) * un χ t f m z)
  exit : ∀ l : ℕ, ∀ s ∈ Icc a c, ∀ s' ∈ Icc s c, msh (m + l) ≤ ‖P s' - P s‖ → ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) (P s)) ≤ D.len P s s'

section
variable {D : ExtMetric (Space d)} {f : Fld d} {χ t η : ℝ} {m : ℕ} {z : Space d} {j : Fin d} {σ : ℝ} {P : ℝ → Space d} {a b c : ℝ}

theorem abs_coord_le (x : Space d) (j : Fin d) : |x j| ≤ ‖x‖ := by simpa using EuclideanSpace.norm_eq x ▸ (Real.abs_le_sqrt (by
  have := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  simpa using this) : |x j| ≤ √(∑ i, ‖x i‖ ^ 2))

/-- the first point of the step at the level `w` of the signed coordinate -/
def hit (P : ℝ → Space d) (j : Fin d) (σ a b w : ℝ) : Space d := P (hitTime (fun r => σ * P r j) a b w)

namespace StepData
variable (h : StepData D f χ t η m z j σ P a b c)
include h

omit h in
theorem dpos (j : Fin d) : (0 : ℝ) < d := Nat.cast_pos.2 (Fin.pos j)
theorem hab : a ≤ b := h.mem.1
theorem contb : ContinuousOn P (Icc a b) := h.cont.mono (Icc_subset_Icc le_rfl h.mem.2)
theorem contg : ContinuousOn (fun r => σ * P r j) (Icc a b) := continuousOn_const.mul (((EuclideanSpace.proj j : Space d →L[ℝ] ℝ).continuous).comp_continuousOn h.contb)

theorem measurable_hit : Measurable (hit P j σ a b) := by
  have h1 : Measurable fun w => (⟨hitTime (fun r => σ * P r j) a b w, hitTime_mem h.hab w⟩ : Icc a b) := (hitTime_mono h.hab).measurable.subtype_mk
  exact (continuousOn_iff_continuous_domRestrict.1 h.contb).measurable.comp h1

theorem hit_mem (w : ℝ) : ∃ s ∈ Icc a b, hit P j σ a b w = P s := ⟨_, hitTime_mem h.hab w, rfl⟩

theorem hit_level {w : ℝ} (h1 : σ * P a j ≤ w) (h2 : w ≤ σ * P a j + msh m / d) : σ * hit P j σ a b w j = w :=
  apply_hitTime (f := fun r => σ * P r j) h.contg h.hab h1 (by linarith [h.rise, mul_sub σ (P b j) (P a j)])

/-- the exits from the first hits, integrated over the levels -/
theorem exits_int (l : ℕ) : ∫⁻ w in Icc (σ * P a j + msh m / (5 * d)) (σ * P a j + 4 * msh m / (5 * d)), ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) (hit P j σ a b w)) ≤
    ENNReal.ofReal (3 * msh (m + l)) * D.len P a c := by
  have hd := dpos j
  have hr := msh_pos m
  have hrl := msh_pos (m + l)
  have hle : D.len P a b ≤ D.len P a c := eVariationOn.mono _ (Icc_subset_Icc le_rfl h.mem.2)
  have h5 : 0 < msh m / (5 * d) := by positivity
  have h4 : 4 * msh m / (5 * d) = 4 * (msh m / (5 * d)) := by ring
  have h1 : msh m / d = 5 * (msh m / (5 * d)) := by field_simp
  have hrise := h.rise
  rw [h1, mul_sub] at hrise
  rw [h4]
  by_cases hl : msh (m + l) ≤ msh m / (5 * d)
  · refine (level_int D (g := fun x => σ * x j) (P := P) (h := msh (m + l)) (low := fun x => ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) x))
      ⟨h.hab, h.path.curve.2.mono (Icc_subset_Icc le_rfl h.mem.2)⟩ (ne_top_of_le_ne_top h.path.finite hle) h.contg (by linarith) hrl.le (by linarith) (by linarith) fun s hs s' hs' hss => ?_).trans ?_
    · refine h.exit l s ⟨hs.1, hs.2.trans h.mem.2⟩ s' ⟨hs'.1, hs'.2.trans h.mem.2⟩ ?_
      have h2 := abs_coord_le (P s' - P s) j
      have h3 : |σ * (P s' j - P s j)| = |P s' j - P s j| := by rcases h.sgn with h | h <;> simp [h, abs_sub_comm]
      rw [PiLp.sub_apply, ← h3] at h2
      linarith [le_abs_self (σ * (P s' j - P s j)), mul_sub σ (P s' j) (P s j)]
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hle
  · rw [not_le] at hl
    have h2 : ∀ w, ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) (hit P j σ a b w)) ≤ D.len P a c := fun w => by
      obtain ⟨s, hs, hs'⟩ := h.hit_mem w
      have hsc : s ∈ Icc a c := ⟨hs.1, hs.2.trans h.mem.2⟩
      rw [hs']
      refine (h.exit l s hsc c ⟨hsc.2, le_rfl⟩ ?_).trans (eVariationOn.mono _ (Icc_subset_Icc hs.1 le_rfl))
      have h6 : msh (m + l) ≤ msh m := by rw [msh_add]; exact mul_le_of_le_one_right hr.le (msh_le_one l)
      have h7 : P c - P a = (P c - P s) + (P s - P a) := by abel
      have h8 := h.far
      rw [h7] at h8
      linarith [norm_add_le (P c - P s) (P s - P a), h.near s hs]
    refine (setLIntegral_mono' measurableSet_Icc fun w _ => h2 w).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **(3.7)** in exponential form -/
theorem exp_int (ht : 0 < t) {δ : ℝ} (hδ : t * δ ≤ 1 / 2) (hη : η ≤ Real.log 2 / 4) (l : ℕ) :
    ∫⁻ w in Icc (σ * P a j + msh m / (5 * d)) (σ * P a j + 4 * msh m / (5 * d)), ENNReal.ofReal (Real.exp (t * (f (m + l) (hit P j σ a b w) - f m z - (χ / t - δ) * (l * Real.log 2)))) ≤
      ENNReal.ofReal (9 * msh m * Real.exp (2 * η * m) * q₀ ^ l) := by
  have hlog := Real.log_pos one_lt_two
  set A : ℝ := η * ↑(m + l) + ↑(m + l) * Real.log 2 * χ - t * f m z - (χ - t * δ) * (l * Real.log 2) with hA
  have h1 : ∀ x : Space d, Real.exp (t * (f (m + l) x - f m z - (χ / t - δ) * (l * Real.log 2))) = Real.exp A * (Real.exp (-η * ↑(m + l)) * un χ t f (m + l) x) := fun x => by
    rw [un_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have : t * (χ / t - δ) = χ - t * δ := by field_simp
    rw [mul_sub, ← mul_assoc, this, hA]; push_cast; ring
  simp_rw [h1, ENNReal.ofReal_mul (Real.exp_pos A).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl ((h.exits_int l).trans (mul_le_mul' le_rfl h.cheap))).trans ?_
  have hr := msh_pos (m + l)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [un_exp, msh_exp, msh_exp, q₀, ← Real.exp_nat_mul]
  have e1 : Real.exp A * (3 * Real.exp (-(↑(m + l) * Real.log 2)) * (3 * Real.exp (η * m) * Real.exp (-(m * Real.log 2) * χ + t * f m z))) =
      9 * Real.exp (A + -(↑(m + l) * Real.log 2) + η * m + (-(m * Real.log 2) * χ + t * f m z)) := by simp only [Real.exp_add]; ring
  have e2 : 9 * Real.exp (-(m * Real.log 2)) * Real.exp (2 * η * m) * Real.exp (l * -(Real.log 2 / 4)) = 9 * Real.exp (-(m * Real.log 2) + 2 * η * m + l * -(Real.log 2 / 4)) := by
    simp only [Real.exp_add]; ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have h2 := mul_le_mul_of_nonneg_right hη hl
  have h3 := mul_le_mul_of_nonneg_right hδ (mul_nonneg hl hlog.le)
  rw [hA]; push_cast
  nlinarith
end StepData
end

end ChargeContinuity.C2
