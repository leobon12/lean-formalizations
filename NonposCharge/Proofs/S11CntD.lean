import NonposCharge.Proofs.S11CntC

/-!
# Proposition 11.17 (`prop:count`), part A4: failing contracts through continuous paths

`nb_iff`: a bump is not binding if and only if there are a continuous path on `ℝ`, a time `T` and two times in the support of the bump which violate both alternatives. `nc_iff`: the same for contracts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

/-! ### Paths on `ℝ` -/

theorem exists_ext {P : ℝ → Space d} {T : ℝ} (hT : 0 ≤ T) (hP : ContinuousOn P (Icc 0 T)) : ∃ P' : C(ℝ, Space d), EqOn P P' (Icc 0 T) :=
  ⟨⟨IccExtend hT ((Icc 0 T).domRestrict P), (continuousOn_iff_continuous_domRestrict.1 hP).Icc_extend'⟩, fun s hs => by
    change P s = IccExtend hT ((Icc 0 T).domRestrict P) s
    rw [IccExtend_of_mem hT _ hs]; rfl⟩

theorem curve_congr {X : ExtMetric (Space d)} {P P' : ℝ → Space d} {a b : ℝ} (h : EqOn P P' (Icc a b)) (hP : X.IsCurve P a b) : X.IsCurve P' a b :=
  ⟨hP.1, hP.2.congr fun _ hs => congrArg X.pt (h hs).symm⟩

theorem len_congr {X : ExtMetric (Space d)} {P P' : ℝ → Space d} {a b : ℝ} (h : EqOn P P' (Icc a b)) : X.len P a b = X.len P' a b :=
  curveLength_congr fun _ hs => congrArg X.pt (h hs)

theorem ilc_congr {X : ExtMetric (Space d)} {AP T : ℝ} {P P' : ℝ → Space d} (h : EqOn P P' (Icc 0 T)) (hP : InLevelClass X AP T P) : InLevelClass X AP T P' where
  pos := hP.pos
  le := hP.le
  curve := curve_congr h hP.curve
  mapsTo := hP.mapsTo.congr h
  start := by rw [← h (left_mem_Icc.2 hP.pos.le)]; exact hP.start
  stop := by rw [← h (right_mem_Icc.2 hP.pos.le)]; exact hP.stop
  len_le s s' h1 h2 h3 := by rw [← len_congr (h.mono (Icc_subset_Icc h1 h3))]; exact hP.len_le s s' h1 h2 h3

theorem adm_time {ξ : ℝ} {f : Space d → ℝ} {X : ExtMetric (Space d)} {P : ℝ → Space d} {T : ℝ} (hP : IsAdmissible ξ f X P T) : 0 ≤ T := by
  obtain ⟨s, hs, -⟩ := hP.meets; exact hs.1.trans hs.2

theorem adm_congr {ξ : ℝ} {f : Space d → ℝ} {X : ExtMetric (Space d)} {P P' : ℝ → Space d} {T : ℝ} (h : EqOn P P' (Icc 0 T)) (hP : IsAdmissible ξ f X P T) :
    IsAdmissible ξ f X P' T where
  continuousOn := hP.continuousOn.congr h.symm
  start := by rw [← h (left_mem_Icc.2 (adm_time hP))]; exact hP.start
  stop := by rw [← h (right_mem_Icc.2 (adm_time hP))]; exact hP.stop
  meets := by obtain ⟨s, hs, h1⟩ := hP.meets; exact ⟨s, hs, by rw [← h hs]; exact h1⟩
  param s s' h1 h2 h3 hm := by
    have h4 : EqOn P P' (Icc s s') := h.mono (Icc_subset_Icc h1 h3)
    obtain ⟨h5, h6⟩ := hP.param s s' h1 h2 h3 (hm.congr h4.symm)
    exact ⟨curve_congr h4 h5, by rw [← len_congr h4]; exact h6⟩

/-! ### Failure of a binding -/

/-- The alternative (act), without the redundant conditions. -/
def ActB (Y : ExtMetric (Space d)) (R : Set (Space d)) (c : ℝ) (b : ℝ≥0∞) (P : ℝ → Space d) (T : ℝ) : Prop :=
  ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ T ∧ intDist Y R (P s₁) (P s₂) ≤ ENNReal.ofReal (c * (s₂ - s₁)) ∧ b ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR}

/-- The alternative (byp), without the redundant conditions. -/
def BypB (E : ExtMetric (Space d)) (ε : ℝ) (P : ℝ → Space d) (T tm tp : ℝ) : Prop :=
  ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ tm ∧ tp ≤ s₂ ∧ s₂ ≤ T ∧ intDist E ringR (P s₁) (P s₂) ≤ ENNReal.ofReal ε

/-- The violation of both alternatives by one path. -/
def NbB (ξ : ℝ) (f : Space d → ℝ) (c b ε : ℝ) (D E : ExtMetric (Space d)) (T : ℝ) (P : ℝ → Space d) (tm tp : ℝ) : Prop :=
  IsAdmissible ξ f D P T ∧ (0 ≤ tm ∧ tm ≤ T ∧ P tm ∈ tsupport f) ∧ (0 ≤ tp ∧ tp ≤ T ∧ P tp ∈ tsupport f) ∧
    ¬ ActB (discMet ξ f E) ringR c (ENNReal.ofReal b) P T ∧ ¬ BypB E ε P T tm tp

theorem nb_iff {ξ : ℝ} {f : Space d → ℝ} {c b ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hb : 0 < b) (hε : 0 < ε) (hf : NonposCharge.IsBump f) (D E : ExtMetric (Space d)) :
    ¬ IsBinding ξ f c b ε D E ↔ ∃ (T : ℝ) (P : C(ℝ, Space d)) (tm tp : ℝ), NbB ξ f c b ε D E T P tm tp := by
  constructor
  · intro h
    have h1 : ¬ ∀ (P : ℝ → Space d) (T : ℝ), _ := fun h' => h ⟨hc, hb, hε, hf, h'⟩
    push Not at h1
    obtain ⟨P, T, hP, tm, tp, hm, hp, h2, h3⟩ := h1
    obtain ⟨P', hP'⟩ := exists_ext (adm_time hP) hP.continuousOn
    refine ⟨T, P', tm, tp, adm_congr hP' hP, ⟨hm.1.1.1, hm.1.1.2, hP' hm.1.1 ▸ hm.1.2⟩, ⟨hp.1.1.1, hp.1.1.2, hP' hp.1.1 ▸ hp.1.2⟩, ?_, ?_⟩
    · rintro ⟨s₁, s₂, e1, e2, e3, e4, e5⟩
      have hs1 : s₁ ∈ Icc 0 T := ⟨e1, e2.trans e3⟩
      have hs2 : s₂ ∈ Icc 0 T := ⟨e1.trans e2, e3⟩
      rw [← hP' hs1, ← hP' hs2] at e4
      have hR := mem_of_intDist_lt (e4.trans_lt ENNReal.ofReal_lt_top)
      have hset : {s | s ∈ Icc s₁ s₂ ∧ P' s ∈ ringR} = {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR} := by
        ext s
        refine and_congr_right fun hs => ?_
        rw [hP' ⟨e1.trans hs.1, hs.2.trans e3⟩]
      rw [hset] at e5
      have hlt : s₁ < s₂ := by
        refine lt_of_le_of_ne e2 fun he => ?_
        subst he
        have h5 : volume {s | s ∈ Icc s₁ s₁ ∧ P s ∈ ringR} = 0 := measure_mono_null (t := {s₁}) (fun s hs => by simpa using hs.1) Real.volume_singleton
        rw [h5] at e5
        exact absurd (ENNReal.ofReal_pos.2 hb) (not_lt.2 e5)
      exact absurd e5 (not_le.2 (h2 s₁ s₂ e1 hlt e3 hR.1 hR.2 e4))
    · rintro ⟨s₁, s₂, e1, e2, e3, e4, e5⟩
      have hs1 : s₁ ∈ Icc 0 T := ⟨e1, e2.trans hm.1.1.2⟩
      have hs2 : s₂ ∈ Icc 0 T := ⟨hp.1.1.1.trans e3, e4⟩
      rw [← hP' hs1, ← hP' hs2] at e5
      have hR := mem_of_intDist_lt (e5.trans_lt ENNReal.ofReal_lt_top)
      exact absurd e5 (not_le.2 (h3 s₁ s₂ e1 e2 e3 e4 hR.1 hR.2))
  · rintro ⟨T, P, tm', tp', hP, hm, hp, h1, h2⟩ hB
    have hK : IsCompact {s | s ∈ Icc 0 T ∧ P s ∈ tsupport f} := isCompact_Icc.inter_right ((isClosed_tsupport f).preimage P.continuous)
    obtain ⟨tm, htm⟩ := hK.exists_isLeast ⟨tm', ⟨hm.1, hm.2.1⟩, hm.2.2⟩
    obtain ⟨tp, htp⟩ := hK.exists_isGreatest ⟨tm', ⟨hm.1, hm.2.1⟩, hm.2.2⟩
    rcases hB.alt P T hP tm tp htm htp with ⟨s₁, s₂, e1, e2, e3, -, -, e4, e5⟩ | ⟨s₁, s₂, e1, e2, e3, e4, -, -, e5⟩
    · exact h1 ⟨s₁, s₂, e1, e2.le, e3, e4, e5⟩
    · exact h2 ⟨s₁, s₂, e1, e2.trans (htm.2 ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩), (htp.2 ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩).trans e3, e4, e5⟩

/-- The gain of a path. -/
def gn (ξ : ℝ) (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ) : ℝ := ∫ s in (0 : ℝ)..T, (1 - Real.exp (-ξ * f (P s)))

/-- Witnesses for a failing binding: `(T,P,t⁻,t⁺)`. -/
abbrev Wit (d : ℕ) := ℝ × C(ℝ, Space d) × ℝ × ℝ

theorem nc_iff {K : NoiseKernel d} {ξ : ℝ} {v : ℕ → TestNoise d} {AP ℓ₀ ε₀ : ℝ} (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) (hv : ∀ i, NonposCharge.IsBump ((v i).T K))
    (D E : ExtMetric (Space d)) (hD : IsLocallyRegular D) :
    ¬ IsContracted K ξ v AP ℓ₀ ε₀ M D E ↔ ∃ (T : ℝ) (P : C(ℝ, Space d)) (w : ℕ → Wit d), InLevelClass D AP T P ∧ ∀ i ≤ M,
      gn ξ ((v i).T K) P T < 1 / 2 * ℓ₀ ∨ NbB ξ ((v i).T K) (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ D E (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2 := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hb : 0 < 1 / (M : ℝ) := by positivity
  have hb1 : 1 / (M : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hc : 1 - 1 / (M : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnb := fun i => nb_iff (ξ := ξ) hc hb hε (hv i) D E
  constructor
  · intro h
    simp only [IsContracted] at h
    push Not at h
    obtain ⟨T, P, hP, h1⟩ := h
    obtain ⟨P', hP'⟩ := exists_ext hP.pos.le (isCurve_continuousOn hD hP.curve)
    have hg : ∀ i, gn ξ ((v i).T K) P' T = ∫ s in (0 : ℝ)..T, (1 - Real.exp (-ξ * (v i).T K (P s))) := fun i => by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hP.pos.le] at hs
      simp only [hP' hs]
    have h2 : ∀ i, ∃ w : Wit d, i ≤ M → gn ξ ((v i).T K) P' T < 1 / 2 * ℓ₀ ∨ NbB ξ ((v i).T K) (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ D E w.1 w.2.1 w.2.2.1 w.2.2.2 := by
      intro i
      by_cases hi : i ≤ M
      · by_cases hB : IsBinding ξ ((v i).T K) (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ D E
        · exact ⟨(0, 0, 0, 0), fun _ => Or.inl (by rw [hg]; exact h1 i hi hB)⟩
        · obtain ⟨T', P'', tm, tp, h3⟩ := (hnb i).1 hB
          exact ⟨(T', P'', tm, tp), fun _ => Or.inr h3⟩
      · exact ⟨(0, 0, 0, 0), fun h' => absurd h' hi⟩
    choose w hw using h2
    exact ⟨T, P', w, ilc_congr hP' hP, hw⟩
  · rintro ⟨T, P, w, hP, h1⟩ hC
    obtain ⟨i, hi, hB, hg⟩ := hC T P hP
    rcases h1 i hi with h2 | h2
    · exact absurd hg (not_le.2 h2)
    · exact (hnb i).2 ⟨_, _, _, _, h2⟩ hB

end NonposCharge.Proofs.Cnt
