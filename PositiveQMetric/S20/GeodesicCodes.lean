import PositiveQMetric.S20.ObstacleInternal
import PositiveQMetric.S20.CutNeighbourhoods
import PositiveQMetric.S20.SmallReplacements

/-!
# Geodesic quotient codes lie in the obstacle class (SV-20.3, deterministic core)

SV-20.3 (proof of Lemma 13.39, paper pp. 89–90, text lines 4718–4741): "Collapse `Ω^c` to a
cemetery point `∗` … the quotient curve parameterized by normalized time satisfies
`d_Y(α(s),α(t)) ≤ M|s-t|^a`, `χ(α(s))χ(α(t))|s-t| ≤ M d_Y(α(s),α(t))^β` (13.34). Its time
interval is extended at `∗` to `[0, A]`. Choose two separated crossing times in a fixed port
band, with fixed positive-size windows in that band."

This file proves the deterministic part of the event clause. `s20GeoCode` is the quotient
code of a geodesic portion `P` on `[0, T]` in normalized time, extended by its terminal
value to `[0, A]`. Since `P T ∉ Ω`, that value is the cemetery point.
`s20_geoCode_mem_obstacleClass` proves that the code lies in `obstacleClass` when the sample
satisfies:

* the first modulus `dist (P s) (P t) ≤ M₁ |s-t|^a` (from the inverse Hölder bound, SV-14.2,
  `S14.canonical_inverse_holder`, since `E(P s, P t) = |s-t|`);
* the second modulus `|s-t| ≤ M₂ dist (P s) (P t)^β` for visits to the compact buffer `K₂`
  (13.13, e.g. `S15.interior_span_power_law` with uniform constants);
* `T ≤ A` (the span cap of Lemma 13.37 with `D = E`, SV-20.15's `ThinShellSpanCapInput`);
* two separated crossing times whose windows stay in the port set `Kp`.

The cutoff `χ ∈ [0,1]` vanishes outside `K₂`, and `K₂` has margin `m` from `Ω^c`. The
constant of (13.34) is any `M ≥ max(M₁, M₂, A/(2m)^β)`.

`s20_window_in_band` provides the windows. A crossing of the middle radius `ρ` of a port band
`{ρ-w ≤ r ≤ ρ+w}` keeps its whole window of half-width `h` in the band once `M₁ h^a ≤ w`
("lower shell bounds give a common positive window size").

The quantiles of `M₁`, `M₂` and `A` over the sample are not done here. The choice of the
two crossing times with separation `τ` from compact crossing lower bounds is not done here
either.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace PositiveQMetric

variable {d : ℕ}

/-- The quotient code of a geodesic portion `P` on `[0, T]`, extended at its terminal value
to `[0, A]`. -/
def s20GeoCode {A T : ℝ} (P : ℝ → Space d) (hP : ContinuousOn P (Icc 0 T)) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) A, CollapsedAnnulus d) :=
  ⟨fun s => annulusQuotient (P (min (s : ℝ) T)), by
    have hm : Continuous (fun s : Icc (0 : ℝ) A => min (s : ℝ) T) :=
      continuous_subtype_val.min continuous_const
    have hmaps : ∀ s : Icc (0 : ℝ) A, min (s : ℝ) T ∈ Icc 0 T :=
      fun s => ⟨le_min s.2.1 hT, min_le_right _ _⟩
    exact (collapseMap_lipschitz _).continuous.comp (hP.comp_continuous hm hmaps)⟩

theorem s20GeoCode_apply {A T : ℝ} (P : ℝ → Space d) (hP : ContinuousOn P (Icc 0 T))
    (hT : 0 ≤ T) (s : Icc (0 : ℝ) A) :
    s20GeoCode P hP hT s = annulusQuotient (P (min (s : ℝ) T)) := rfl

/-- **SV-20.3, deterministic core.** The quotient code of a geodesic portion satisfying the
two moduli, the span cap and the window conditions lies in the obstacle class (13.34). -/
theorem s20_geoCode_mem_obstacleClass {A T M M₁ M₂ a β h τ m : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hTA : T ≤ A) (ha : 0 < a) (hβ : 0 < β) (hm : 0 < m) (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    (hM₁0 : 0 ≤ M₁) (hM₁ : M₁ ≤ M) (hM₂ : M₂ ≤ M) (hM₂0 : 0 ≤ M₂) (hMA : A ≤ M * (2 * m) ^ β)
    {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 T)) (hPT : P T ∉ s20Annulus d)
    {K₂ Kp : Set (Space d)} (hK₂ : K₂ ⊆ s20Annulus d)
    (hmargin : ∀ x ∈ K₂, m ≤ infDist x (s20Annulus d)ᶜ)
    (χ : C(CollapsedAnnulus d, ℝ)) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχsupp : ∀ x, x ∉ K₂ → χ (annulusQuotient x) = 0)
    (hhold : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (P s) (P t) ≤ M₁ * |s - t| ^ a)
    (hspan : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, P s ∈ K₂ → P t ∈ K₂ →
      |s - t| ≤ M₂ * dist (P s) (P t) ^ β)
    {tm tp : ℝ} (htm : h ≤ tm) (htp : tp + h ≤ T) (hsep : tm + h + τ ≤ tp - h)
    (hwm : ∀ u ∈ Icc (-1 : ℝ) 1, P (tm + h * u) ∈ Kp)
    (hwp : ∀ u ∈ Icc (-1 : ℝ) 1, P (tp + h * u) ∈ Kp) :
    ((s20GeoCode (A := A) P hP hT, tm, tp) : ObstacleCode A (CollapsedAnnulus d)) ∈
      obstacleClass A M a β h τ hA χ (annulusPort Kp) := by
  have hM0 : 0 ≤ M := hM₂0.trans hM₂
  have hmin : ∀ s : Icc (0 : ℝ) A, min (s : ℝ) T ∈ Icc 0 T :=
    fun s => ⟨le_min s.2.1 hT, min_le_right _ _⟩
  have hminabs : ∀ s t : ℝ, |min s T - min t T| ≤ |s - t| := fun s t => by
    have := abs_min_sub_min_le_max s T t T
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the first modulus
    intro s t
    rw [s20GeoCode_apply, s20GeoCode_apply, Subtype.dist_eq, Real.dist_eq]
    calc dist (annulusQuotient (P (min (s : ℝ) T))) (annulusQuotient (P (min (t : ℝ) T)))
        ≤ dist (P (min (s : ℝ) T)) (P (min (t : ℝ) T)) := by
          have := (collapseMap_lipschitz (s20Annulus d)ᶜ).dist_le_mul (P (min (s : ℝ) T))
            (P (min (t : ℝ) T))
          simpa using this
      _ ≤ M₁ * |min (s : ℝ) T - min (t : ℝ) T| ^ a := hhold _ (hmin s) _ (hmin t)
      _ ≤ M₁ * |(s : ℝ) - t| ^ a := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hminabs _ _) ha.le) hM₁0
      _ ≤ M * |(s : ℝ) - t| ^ a :=
          mul_le_mul_of_nonneg_right hM₁ (Real.rpow_nonneg (abs_nonneg _) _)
  · -- the second modulus
    intro s t
    rw [s20GeoCode_apply, s20GeoCode_apply, Subtype.dist_eq, Real.dist_eq]
    set s' := min (s : ℝ) T
    set t' := min (t : ℝ) T
    have hRHS : 0 ≤ M * dist (annulusQuotient (P s')) (annulusQuotient (P t')) ^ β :=
      mul_nonneg hM0 (Real.rpow_nonneg dist_nonneg _)
    by_cases hs : P s' ∈ K₂
    swap
    · rw [hχsupp _ hs, zero_mul, zero_mul]; exact hRHS
    by_cases ht : P t' ∈ K₂
    swap
    · rw [hχsupp _ ht, mul_zero, zero_mul]; exact hRHS
    -- both visits lie in `K₂`, hence before `T`
    have hsT : (s : ℝ) < T := by
      by_contra hge
      push Not at hge
      have : s' = T := min_eq_right hge
      exact hPT (this ▸ hK₂ hs)
    have htT : (t : ℝ) < T := by
      by_contra hge
      push Not at hge
      have : t' = T := min_eq_right hge
      exact hPT (this ▸ hK₂ ht)
    have hs' : s' = s := min_eq_left hsT.le
    have ht' : t' = t := min_eq_left htT.le
    have hχχ : χ (annulusQuotient (P s')) * χ (annulusQuotient (P t')) ≤ 1 := by
      have h1 := hχ01 (annulusQuotient (P s'))
      have h2 := hχ01 (annulusQuotient (P t'))
      nlinarith
    have hχχ0 : 0 ≤ χ (annulusQuotient (P s')) * χ (annulusQuotient (P t')) :=
      mul_nonneg (hχ01 _).1 (hχ01 _).1
    have hst : |(s : ℝ) - t| ≤ M * dist (annulusQuotient (P s')) (annulusQuotient (P t')) ^ β := by
      rw [collapsed_annulus_dist_formula]
      have hms := hmargin _ hs
      have hmt := hmargin _ ht
      rcases le_or_gt (dist (P s') (P t')) (2 * m) with hle | hgt
      · have heq : min (dist (P s') (P t')) (infDist (P s') (s20Annulus d)ᶜ +
            infDist (P t') (s20Annulus d)ᶜ) = dist (P s') (P t') :=
          min_eq_left (by linarith)
        rw [heq]
        have := hspan s' (hmin s) t' (hmin t) hs ht
        rw [hs', ht'] at this
        rw [← hs', ← ht'] at this ⊢
        calc |s' - t'| ≤ M₂ * dist (P s') (P t') ^ β := by rw [hs', ht'] at this ⊢; exact this
          _ ≤ M * dist (P s') (P t') ^ β :=
            mul_le_mul_of_nonneg_right hM₂ (Real.rpow_nonneg dist_nonneg _)
      · have hge : 2 * m ≤ min (dist (P s') (P t')) (infDist (P s') (s20Annulus d)ᶜ +
            infDist (P t') (s20Annulus d)ᶜ) := le_min hgt.le (by linarith)
        have hpow : (2 * m) ^ β ≤ (min (dist (P s') (P t')) (infDist (P s') (s20Annulus d)ᶜ +
            infDist (P t') (s20Annulus d)ᶜ)) ^ β :=
          Real.rpow_le_rpow (by positivity) hge hβ.le
        have habs : |(s : ℝ) - t| ≤ A := by
          rw [abs_le]
          constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
        calc |(s : ℝ) - t| ≤ A := habs
          _ ≤ M * (2 * m) ^ β := hMA
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow hM0
    calc χ (annulusQuotient (P s')) * χ (annulusQuotient (P t')) * |(s : ℝ) - t|
        ≤ 1 * |(s : ℝ) - t| := mul_le_mul_of_nonneg_right hχχ (abs_nonneg _)
      _ = |(s : ℝ) - t| := one_mul _
      _ ≤ _ := hst
  · -- the window centers
    intro i
    cases i
    · simp only [obstacleCenter, Bool.false_eq_true, ↓reduceIte]
      exact ⟨htm, by linarith⟩
    · simp only [obstacleCenter, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
  · -- the separation
    simp only [obstacleCenter, Bool.false_eq_true, ↓reduceIte]
    exact hsep
  · -- the windows lie in the port
    intro i u
    have hu := u.property
    have hlo := mul_le_mul_of_nonneg_left hu.1 hh
    have hhi := mul_le_mul_of_nonneg_left hu.2 hh
    simp only [mul_neg, mul_one] at hlo hhi
    have key : ∀ c : ℝ, h ≤ c → c + h ≤ T → (∀ u ∈ Icc (-1 : ℝ) 1, P (c + h * u) ∈ Kp) →
        IccExtend hA (s20GeoCode (A := A) P hP hT) (c + h * (u : ℝ)) ∈ annulusPort Kp := by
      intro c hc1 hc2 hw
      have hmem : c + h * (u : ℝ) ∈ Icc (0 : ℝ) A := ⟨by linarith, by linarith⟩
      rw [IccExtend_of_mem hA _ hmem, s20GeoCode_apply]
      simp only
      rw [min_eq_left (by linarith)]
      exact ⟨⟨P (c + h * (u : ℝ)), hw u u.property⟩, rfl⟩
    cases i
    · exact key tm htm (by linarith) hwm
    · exact key tp (by linarith) htp hwp

/-- SV-20.3, the window size: a crossing of the middle radius `ρ` of the port band keeps its
whole window of half-width `h` in the band `{ρ - w ≤ r ≤ ρ + w}` once `M₁ h^a ≤ w`. -/
theorem s20_window_in_band {T M₁ a ρ w h t₀ : ℝ} {P : ℝ → Space d} (ha : 0 < a) (hh : 0 ≤ h)
    (hM₁0 : 0 ≤ M₁)
    (hhold : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (P s) (P t) ≤ M₁ * |s - t| ^ a)
    (hrad : s20Rad (P t₀) = ρ) (h0 : h ≤ t₀) (h1 : t₀ + h ≤ T) (hMw : M₁ * h ^ a ≤ w) :
    ∀ u ∈ Icc (-1 : ℝ) 1, P (t₀ + h * u) ∈ {x | ρ - w ≤ s20Rad x ∧ s20Rad x ≤ ρ + w} := by
  intro u hu
  have hlo := mul_le_mul_of_nonneg_left hu.1 hh
  have hhi := mul_le_mul_of_nonneg_left hu.2 hh
  simp only [mul_neg, mul_one] at hlo hhi
  have hsI : t₀ + h * u ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have ht₀I : t₀ ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hd := hhold _ hsI _ ht₀I
  have habs : |t₀ + h * u - t₀| ≤ h := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hh]
    have : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
    nlinarith [abs_nonneg u]
  have hpow : |t₀ + h * u - t₀| ^ a ≤ h ^ a := Real.rpow_le_rpow (abs_nonneg _) habs ha.le
  have hM₁w : dist (P (t₀ + h * u)) (P t₀) ≤ w :=
    hd.trans ((mul_le_mul_of_nonneg_left hpow hM₁0).trans hMw)
  have hrad' : |s20Rad (P (t₀ + h * u)) - s20Rad (P t₀)| ≤ dist (P (t₀ + h * u)) (P t₀) := by
    have h1 := abs_norm_sub_norm_le (WithLp.ofLp (P (t₀ + h * u))) (WithLp.ofLp (P t₀))
    have h2 : ‖WithLp.ofLp (P (t₀ + h * u)) - WithLp.ofLp (P t₀)‖ ≤
        dist (P (t₀ + h * u)) (P t₀) := by
      rw [← WithLp.ofLp_sub]
      refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun i => ?_
      have := s20_coord_le_dist (P (t₀ + h * u)) (P t₀) i
      simpa [Real.norm_eq_abs] using this
    exact h1.trans h2
  rw [hrad] at hrad'
  have := abs_le.mp (hrad'.trans hM₁w)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

#print axioms s20_geoCode_mem_obstacleClass
#print axioms s20_window_in_band

end PositiveQMetric
