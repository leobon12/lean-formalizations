import PositiveQMetric.S20.CheapDetours
import PositiveQMetric.S20.FixedChoices
import PositiveQMetric.S13.Cubical

/-!
# Cheap protected replacements at every geodesic point: the deterministic step of SV-20.9

SV-20.9 (proof of Proposition 13.40, paper pp. 90–91, text lines 4784–4803), third
paragraph: "Fix an interior point `x` of a canonical geodesic `J` and choose the nearest
common grid center `w_n(x)`. It is within `r/16` of `x` at every candidate radius. An actual
subarm of `J` crosses that center's test shell, so Lemma 13.13 gives
`r^η s_r(w_n(x)) ≤ X_r(w_n(x)) ≤ span_J(B_{3r}(x)) ≤ C_{J,x} r^β`. Choose `η < β`.
Consequently `K s_r(w_n(x)) → 0` on successful annuli. Their detours lie in shrinking
Euclidean neighborhoods of `x`, and their contact times lie in its shrinking original
geodesic visit span."

`s20_small_replacements_of_grid` proves this deduction on one sample from two hypotheses.

* `hgrid` is what the almost sure grid event of the first two paragraphs gives at a point
  (`s20_grid_borel_cantelli` with the union bounds of `CheapDetours.lean`), for each rational
  `η > 0`. For all large `n` there are a center `w` with `x ∈ cbox w (r/16)` and a successful
  radius `r ≤ 2^(-n)`. At that center and radius the local detour event of SV-20.8 holds at
  scale `r`: every finite canonical geodesic through the inner test region `obox w (r/8)`
  with endpoints outside the outer buffer `obox w (ρ r)` has a simple protected replacement
  inside that buffer whose interior misses the whole old geodesic and whose contacts
  bracket the test time. Its length is at most `K s_r(w) ≤ K r^(-η) X_r(w)`, where
  `X_r(w) = cross E w r (2r)` is the shell crossing distance (S13) and the second
  inequality is the negative-moment event.
* `h1313` is Lemma 13.13 at an interior point of the geodesic: the `E`-distance between
  any two visits to `cbox (J t) r` is at most `C r^β` for small `r`.

The conclusion, for every finite canonical geodesic in the sense of `S20GeodesicPiece`
(`B2_Replacements.lean`, PR-SV-20-B2), is literally `S20SmallProtectedReplacement` there,
i.e. the per-sample conclusion `S20SmallReplacements` of SV-20.9. Time closeness of the
contacts follows from the injectivity of the geodesic. The cost bound
`K r^(-η) C (3r)^β → 0` uses `s20_detour_cost_tendsto`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox cbox)
open HigherDimLQGMetric.DGZ (lsph)

namespace PositiveQMetric

variable {d : ℕ}

theorem s20_mem_obox_iff {w z : Space d} {r : ℝ} (hr : 0 < r) :
    z ∈ obox w r ↔ s20Rad (z - w) < r := by
  simp only [s20Rad, obox, mem_setOf_eq, WithLp.ofLp_sub, pi_norm_lt_iff hr, Pi.sub_apply,
    Real.norm_eq_abs]

theorem s20_mem_cbox_iff {w z : Space d} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ cbox w r ↔ s20Rad (z - w) ≤ r := by
  simp only [s20Rad, cbox, mem_setOf_eq, WithLp.ofLp_sub, pi_norm_le_iff_of_nonneg hr,
    Pi.sub_apply, Real.norm_eq_abs]

theorem s20Rad_sub_le (a b w : Space d) :
    s20Rad (a - b) ≤ s20Rad (a - w) + s20Rad (w - b) := by
  simp only [s20Rad, WithLp.ofLp_sub]
  calc ‖WithLp.ofLp a - WithLp.ofLp b‖
      = ‖(WithLp.ofLp a - WithLp.ofLp w) + (WithLp.ofLp w - WithLp.ofLp b)‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _

theorem s20Rad_sub_comm (a b : Space d) : s20Rad (a - b) = s20Rad (b - a) := by
  simp only [s20Rad, WithLp.ofLp_sub]
  exact norm_sub_rev _ _

theorem s20Rad_sub_eq_zero {a b : Space d} (h : s20Rad (a - b) = 0) : a = b := by
  simp only [s20Rad, norm_eq_zero] at h
  exact sub_eq_zero.mp ((WithLp.ofLp_eq_zero _).mp h)

theorem s20Rad_nonneg (a : Space d) : 0 ≤ s20Rad a := norm_nonneg _

/-- Along an injective continuous curve on a compact interval, spatial closeness to `J t`
forces time closeness to `t`. -/
theorem s20_time_close_of_injOn {J : ℝ → Space d} {c e t : ℝ}
    (hJ : ContinuousOn J (Icc c e)) (hinj : InjOn J (Icc c e)) (ht : t ∈ Icc c e)
    {εt : ℝ} (hεt : 0 < εt) :
    ∃ ρ > 0, ∀ s ∈ Icc c e, s20Rad (J s - J t) < ρ → |s - t| < εt := by
  set Kc : Set ℝ := Icc c e ∩ {s | εt ≤ |s - t|} with hKcdef
  have hKc : IsCompact Kc := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hf : ContinuousOn (fun s => s20Rad (J s - J t)) Kc :=
    ((continuous_s20Rad d).comp_continuousOn (hJ.sub continuousOn_const)).mono
      inter_subset_left
  rcases Kc.eq_empty_or_nonempty with h | hne
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    by_contra hge
    push Not at hge
    have : s ∈ Kc := ⟨hs, hge⟩
    rw [h] at this
    exact this
  · obtain ⟨s₀, hs₀, hmin⟩ := hKc.exists_isMinOn hne hf
    have hpos : 0 < s20Rad (J s₀ - J t) := by
      rcases (s20Rad_nonneg (J s₀ - J t)).eq_or_lt with h | h
      · exfalso
        have hst := hinj hs₀.1 ht (s20Rad_sub_eq_zero h.symm)
        have h2 : εt ≤ |s₀ - t| := hs₀.2
        rw [hst, sub_self, abs_zero] at h2
        linarith
      · exact h
    refine ⟨_, hpos, fun s hs hlt => ?_⟩
    by_contra hge
    push Not at hge
    exact absurd (hmin (show s ∈ Kc from ⟨hs, hge⟩)) (not_le.mpr hlt)

/-- The local detour event of SV-20.8 at center `w` and scale `r` (Lemma 13.39 scaled), with
length budget `L`: every finite canonical geodesic `J` on `[c, e]` passing at time `t`
through the inner test region `obox w (r/8)`, with endpoints outside the outer buffer
`obox w (ρ r)`, has a simple replacement `R` inside the outer buffer, from `J sm` to `J sp`
with `sm < t < sp`, whose interior misses the whole old geodesic, of length `≤ L`, and which
traverses a protected middle `R([u,v])` with the strict tests `len_E R|[u,v] < c₀ a` and
`a < D(R u, R v)`. -/
def S20LocalDetourEvent (E D : ExtMetric (Space d)) (c₀ ρ : ℝ) (w : Space d) (r : ℝ)
    (L : ℝ≥0∞) : Prop :=
  ∀ (J : ℝ → Space d) (c e : ℝ), c < e → E.IsCurve J c e → ContinuousOn J (Icc c e) →
    InjOn J (Icc c e) → E.len J c e ≠ ∞ →
    (∀ a b, c ≤ a → a ≤ b → b ≤ e → E.len J a b = E (J a, J b)) →
    ∀ t ∈ Ioo c e, J t ∈ obox w (r / 8) → J c ∉ obox w (ρ * r) → J e ∉ obox w (ρ * r) →
    ∃ (R : ℝ → Space d) (sm sp u v a : ℝ), sm < t ∧ t < sp ∧ c ≤ sm ∧ sp ≤ e ∧
      E.IsCurve R 0 1 ∧ ContinuousOn R (Icc 0 1) ∧ InjOn R (Icc 0 1) ∧
      R 0 = J sm ∧ R 1 = J sp ∧ (∀ σ ∈ Ioo (0 : ℝ) 1, R σ ∉ J '' Icc c e) ∧
      MapsTo R (Icc 0 1) (obox w (ρ * r)) ∧ E.len R 0 1 ≤ L ∧
      0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧ E.len R u v < ENNReal.ofReal (c₀ * a) ∧
      ENNReal.ofReal a < D (R u, R v)

/-- Larger budgets keep the local detour event. -/
theorem S20LocalDetourEvent.mono {E D : ExtMetric (Space d)} {c₀ ρ : ℝ} {w : Space d} {r : ℝ}
    {L L' : ℝ≥0∞} (h : S20LocalDetourEvent E D c₀ ρ w r L) (hL : L ≤ L') :
    S20LocalDetourEvent E D c₀ ρ w r L' := by
  intro J c e hce hJc hJcont hinj hfin hgeo t ht hin hc he
  obtain ⟨R, sm, sp, u, v, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hlen, rest⟩ :=
    h J c e hce hJc hJcont hinj hfin hgeo t ht hin hc he
  exact ⟨R, sm, sp, u, v, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hlen.trans hL, rest⟩

/-- **SV-20.9, the deterministic step on one sample.** From the grid detour event at every
point (`hgrid`, for each rational `η > 0`) and Lemma 13.13 at interior geodesic points
(`h1313`), every interior point of every finite canonical geodesic has arbitrarily small
protected replacements (the conclusion of SV-20.9, `S20SmallReplacements`). -/
theorem s20_small_replacements_of_grid (E D : ExtMetric (Space d)) {c₀ K ρ : ℝ}
    (hK : 0 ≤ K) (hρ : 2 ≤ ρ)
    (hgrid : ∀ x : Space d, ∀ η : ℚ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ w : Space d, ∃ r : ℝ,
      0 < r ∧ r ≤ ((2 : ℝ)⁻¹) ^ n ∧ x ∈ cbox w (r / 16) ∧
      S20LocalDetourEvent E D c₀ ρ w r
        (ENNReal.ofReal (K * r ^ (-(η : ℝ))) * S13.cross E w r (2 * r)))
    (h1313 : ∀ (J : ℝ → Space d) (c e : ℝ), c < e → E.IsCurve J c e →
      ContinuousOn J (Icc c e) → InjOn J (Icc c e) → E.len J c e ≠ ∞ →
      (∀ a b, c ≤ a → a ≤ b → b ≤ e → E.len J a b = E (J a, J b)) →
      ∀ t ∈ Ioo c e, ∃ C β r₀ : ℝ, 0 ≤ C ∧ 0 < β ∧ 0 < r₀ ∧
        ∀ r, 0 < r → r ≤ r₀ → ∀ s ∈ Icc c e, ∀ s' ∈ Icc c e,
          J s ∈ cbox (J t) r → J s' ∈ cbox (J t) r → E (J s, J s') ≤ ENNReal.ofReal (C * r ^ β)) :
    ∀ (J : ℝ → Space d) (c e : ℝ), c < e → E.IsCurve J c e → ContinuousOn J (Icc c e) →
      InjOn J (Icc c e) → E.len J c e ≠ ∞ →
      (∀ a b, c ≤ a → a ≤ b → b ≤ e → E.len J a b = E (J a, J b)) →
      ∀ t ∈ Ioo c e, ∀ εx εt εL : ℝ, 0 < εx → 0 < εt → 0 < εL →
        ∃ (R : ℝ → Space d) (sm sp u v a : ℝ),
          sm ∈ Ioo (t - εt) t ∧ sp ∈ Ioo t (t + εt) ∧ c ≤ sm ∧ sp ≤ e ∧
          E.IsCurve R 0 1 ∧ ContinuousOn R (Icc 0 1) ∧ InjOn R (Icc 0 1) ∧
          R 0 = J sm ∧ R 1 = J sp ∧ (∀ σ ∈ Ioo (0 : ℝ) 1, R σ ∉ J '' Icc c e) ∧
          MapsTo R (Icc 0 1) (Metric.ball (J t) εx) ∧ E.len R 0 1 < ENNReal.ofReal εL ∧
          0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧ E.len R u v < ENNReal.ofReal (c₀ * a) ∧
          ENNReal.ofReal a < D (R u, R v) := by
  intro J c e hce hJc hJcont hinj hfin hgeo t ht εx εt εL hεx hεt hεL
  have hcI : c ∈ Icc c e := ⟨le_rfl, hce.le⟩
  have heI : e ∈ Icc c e := ⟨hce.le, le_rfl⟩
  have htI : t ∈ Icc c e := Ioo_subset_Icc_self ht
  obtain ⟨C, β, r₀, hC, hβ, hr₀, hspan⟩ := h1313 J c e hce hJc hJcont hinj hfin hgeo t ht
  obtain ⟨η, hη0', hηβ⟩ := exists_rat_btwn hβ
  have hη0 : (0 : ℚ) < η := by exact_mod_cast hη0'
  -- the endpoints are away from `J t`
  have hδc : 0 < s20Rad (J c - J t) := by
    rcases (s20Rad_nonneg (J c - J t)).eq_or_lt with h | h
    · exact absurd (hinj hcI htI (s20Rad_sub_eq_zero h.symm)) ht.1.ne
    · exact h
  have hδe : 0 < s20Rad (J e - J t) := by
    rcases (s20Rad_nonneg (J e - J t)).eq_or_lt with h | h
    · exact absurd (hinj heI htI (s20Rad_sub_eq_zero h.symm)) ht.2.ne'
    · exact h
  -- time closeness
  obtain ⟨ρt, hρt, htime⟩ := s20_time_close_of_injOn hJcont hinj htI hεt
  -- the cost bound tends to zero
  obtain ⟨r₂, hr₂, hr₂cost⟩ : ∃ r₂ > 0, ∀ r : ℝ, 0 < r → r < r₂ →
      K * (C * 3 ^ β) * r ^ (β - η) < εL := by
    have hev := (s20_detour_cost_tendsto (K := K) (A := C * 3 ^ β) hηβ).eventually
      (gt_mem_nhds hεL)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₂, hr₂, h⟩ := hev
    refine ⟨r₂, hr₂, fun r hr hrr => h ?_ hr⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact hrr
  -- the admissible radii
  set M₁ : ℝ := ρ + 1 / 16 with hM₁def
  have hM₁ : 0 < M₁ := by rw [hM₁def]; linarith
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set rs : ℝ := min (min (r₀ / 3) r₂) (min (ρt / M₁) (min (εx / (((d : ℝ) + 1) * M₁))
    (min (s20Rad (J c - J t)) (s20Rad (J e - J t)) / M₁))) with hrsdef
  have hrs : 0 < rs := by
    simp only [hrsdef, lt_min_iff]
    exact ⟨⟨by positivity, hr₂⟩, by positivity, by positivity,
      div_pos (lt_min hδc hδe) hM₁⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)⁻¹) ^ n < rs :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds hrs)
  obtain ⟨n, ⟨w, r, hr, hrn, hxw, hdet⟩, hn⟩ := ((hgrid (J t) η hη0).and hsmall).exists
  have hrs' : r < rs := hrn.trans_lt hn
  have hr3 : 3 * r ≤ r₀ := by
    have : r < r₀ / 3 := hrs'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hr2 : r < r₂ := hrs'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrt : M₁ * r < ρt := by
    have : r < ρt / M₁ := hrs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ hM₁] at this
    linarith
  have hrx : ((d : ℝ) + 1) * (M₁ * r) < εx := by
    have : r < εx / (((d : ℝ) + 1) * M₁) :=
      hrs'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hrce : M₁ * r < min (s20Rad (J c - J t)) (s20Rad (J e - J t)) := by
    have : r < min (s20Rad (J c - J t)) (s20Rad (J e - J t)) / M₁ :=
      hrs'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [lt_div_iff₀ hM₁] at this
    linarith
  -- position of `J t` relative to the center
  have hxw' : s20Rad (J t - w) ≤ r / 16 := (s20_mem_cbox_iff (by positivity)).mp hxw
  have hwx : s20Rad (w - J t) ≤ r / 16 := by rw [s20Rad_sub_comm]; exact hxw'
  have hin : J t ∈ obox w (r / 8) := (s20_mem_obox_iff (by positivity)).mpr (by linarith)
  have hout : ∀ s, M₁ * r < s20Rad (J s - J t) → J s ∉ obox w (ρ * r) := by
    intro s hs hbox
    have h1 := (s20_mem_obox_iff (by positivity)).mp hbox
    have h2 := s20Rad_sub_le (J s) (J t) w
    rw [hM₁def] at hs
    linarith
  have hcout := hout c (hrce.trans_le (min_le_left _ _))
  have heout := hout e (hrce.trans_le (min_le_right _ _))
  obtain ⟨R, sm, sp, u, v, a, hsm, hsp, hcsm, hspe, hRc, hRcont, hRinj, hR0, hR1, havoid,
      hRbox, hRlen, hu, huv, hv, ha, hmid, hmark⟩ :=
    hdet J c e hce hJc hJcont hinj hfin hgeo t ht hin hcout heout
  -- points of the outer buffer are close to `J t`
  have hnear : ∀ y ∈ obox w (ρ * r), s20Rad (y - J t) < M₁ * r := by
    intro y hy
    have h1 := (s20_mem_obox_iff (by positivity)).mp hy
    have h2 := s20Rad_sub_le y (J t) w
    rw [hM₁def]
    linarith
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsmI : sm ∈ Icc c e := ⟨hcsm, hsm.le.trans htI.2⟩
  have hspI : sp ∈ Icc c e := ⟨htI.1.trans hsp.le, hspe⟩
  have htsm : |sm - t| < εt := htime sm hsmI (by
    rw [← hR0]; exact (hnear _ (hRbox h0I)).trans hrt)
  have htsp : |sp - t| < εt := htime sp hspI (by
    rw [← hR1]; exact (hnear _ (hRbox h1I)).trans hrt)
  refine ⟨R, sm, sp, u, v, a, ⟨?_, hsm⟩, ⟨hsp, ?_⟩, hcsm, hspe, hRc, hRcont, hRinj, hR0, hR1,
    havoid, ?_, ?_, hu, huv, hv, ha, hmid, hmark⟩
  · have := (abs_lt.mp htsm).1
    linarith
  · have := (abs_lt.mp htsp).2
    linarith
  · -- the replacement lies in a small Euclidean ball
    intro σ hσ
    have hy := hnear _ (hRbox hσ)
    have hyb : R σ ∈ obox (J t) (M₁ * r) := (s20_mem_obox_iff (by positivity)).mpr hy
    have hdist := s20_dist_le_of_mem_obox (by positivity) hyb
    exact Metric.mem_ball.mpr (hdist.trans_lt hrx)
  · -- the cost: crossing of the test shell by the geodesic, then Lemma 13.13
    have hg : ContinuousOn (fun s => s20Rad (J s - w)) (Icc t e) :=
      ((continuous_s20Rad d).comp_continuousOn (hJcont.sub continuousOn_const)).mono
        (Icc_subset_Icc htI.1 le_rfl)
    have hge : 2 * r ≤ s20Rad (J e - w) := by
      by_contra hlt
      push Not at hlt
      exact heout ((s20_mem_obox_iff (by positivity)).mpr (by nlinarith))
    obtain ⟨s₁, hs₁, hgs₁⟩ := intermediate_value_Icc htI.2 hg
      (show r ∈ Icc (s20Rad (J t - w)) (s20Rad (J e - w)) from ⟨by linarith, by linarith⟩)
    obtain ⟨s₂, hs₂, hgs₂⟩ := intermediate_value_Icc hs₁.2 (hg.mono (Icc_subset_Icc hs₁.1 le_rfl))
      (show 2 * r ∈ Icc (s20Rad (J s₁ - w)) (s20Rad (J e - w)) from
        ⟨by simp only at hgs₁; linarith, hge⟩)
    simp only at hgs₁ hgs₂
    have hl₁ : J s₁ ∈ lsph w r := ⟨(s20_mem_cbox_iff hr.le).mpr hgs₁.le, fun h => by
      have := (s20_mem_obox_iff hr).mp h
      linarith⟩
    have h2r : (0 : ℝ) < 2 * r := by positivity
    have hl₂ : J s₂ ∈ lsph w (2 * r) := ⟨(s20_mem_cbox_iff h2r.le).mpr hgs₂.le, fun h => by
      have := (s20_mem_obox_iff h2r).mp h
      linarith⟩
    have hcross : S13.cross E w r (2 * r) ≤ E (J s₁, J s₂) := by
      unfold S13.cross
      exact (iInf₂_le (J s₁) hl₁).trans (iInf₂_le (J s₂) hl₂)
    have hs₁I : s₁ ∈ Icc c e := ⟨htI.1.trans hs₁.1, hs₁.2⟩
    have hs₂I : s₂ ∈ Icc c e := ⟨htI.1.trans (hs₁.1.trans hs₂.1), hs₂.2⟩
    have hb₁ : J s₁ ∈ cbox (J t) (3 * r) := by
      rw [s20_mem_cbox_iff (by positivity)]
      have := s20Rad_sub_le (J s₁) (J t) w
      linarith
    have hb₂ : J s₂ ∈ cbox (J t) (3 * r) := by
      rw [s20_mem_cbox_iff (by positivity)]
      have := s20Rad_sub_le (J s₂) (J t) w
      linarith
    have hEspan := hspan (3 * r) (by positivity) hr3 s₁ hs₁I s₂ hs₂I hb₁ hb₂
    have hKr : 0 ≤ K * r ^ (-(η : ℝ)) := mul_nonneg hK (Real.rpow_nonneg hr.le _)
    have hval : K * r ^ (-(η : ℝ)) * (C * (3 * r) ^ β) = K * (C * 3 ^ β) * r ^ (β - η) := by
      rw [Real.mul_rpow (by norm_num) hr.le, sub_eq_add_neg, Real.rpow_add hr]
      ring
    calc E.len R 0 1 ≤ ENNReal.ofReal (K * r ^ (-(η : ℝ))) * S13.cross E w r (2 * r) := hRlen
      _ ≤ ENNReal.ofReal (K * r ^ (-(η : ℝ))) * ENNReal.ofReal (C * (3 * r) ^ β) :=
          mul_le_mul_right (hcross.trans hEspan) _
      _ = ENNReal.ofReal (K * (C * 3 ^ β) * r ^ (β - η)) := by
          rw [← ENNReal.ofReal_mul hKr, hval]
      _ < ENNReal.ofReal εL := (ENNReal.ofReal_lt_ofReal_iff hεL).mpr (hr₂cost r hr hr2)

#print axioms s20_time_close_of_injOn
#print axioms s20_small_replacements_of_grid

end PositiveQMetric
