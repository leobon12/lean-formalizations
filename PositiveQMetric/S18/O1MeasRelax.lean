import PositiveQMetric.S18.O1CertSSplit3

/-!
# O1-Meas, part 1: the strictly relaxed certified set, monotonicity, and measurability along lines

`O1BuildSlackInput` (`S18/O1Robust.lean`) and its split (`S18/O1CertSSplit3.lean`) bound the outer law of the
complement of the certified set `o1slackGood … Λ κ`: some `Λ`-bounded template has a certificate with slack at
`2κ` and carrier margin `rκ`. This file proves the measure-free facts that the measurability argument needs.

* `o1meas_good_mono` — the certified set increases in `Λ` and decreases in `κ` (every real `Λ, κ`). The slack is
  monotone in the error (`o1meas_slack_mono`); the cutoff needs `C ≥ 0`, which the certificate's comparison gives.
* `o1measGoodPlus` — the **strict relaxation**
  `G⁺(Λ, κ) = ⋃ₙ G(Λ - 1/(n+1), κ + 1/(n+1))`, the union of the strictly stronger certified sets. It lies inside
  `G(Λ, κ)` and contains `G(Λ', κ')` whenever `Λ' < Λ` and `κ' > κ`.
* `o1meas_uniform_iff`, `o1meas_perReal_iff` — the uniformity clause `O1UniformAt` and the per-realization clause
  `O1PerRealAt` are **equivalent** to the same clauses with `G⁺` in place of `G`. So the inputs only ever need the
  measurability of `G⁺`.
* `o1meas_plus_nullMeasurable_codes` — the abstract coding step: countably many null-measurable sets, each inside
  a certified set, that almost surely catch every certified point at strictly weaker parameters make every `G⁺`
  null-measurable.
* `o1meas_countable_not_nullMeasurable` — an antitone family whose strict relaxations are null-measurable is
  null-measurable at all but countably many parameters (finite measure). Applied along every anti-diagonal line
  `s ↦ (Λ₀ - s, κ₀ + s)` (`o1meas_good_line_countable`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Abstract: strict relaxation of a two-parameter monotone family -/

section Abstract

variable {Ω : Type*}

/-- **The strict relaxation** of a two-parameter family: the union of the strictly stronger members
`G (Λ - 1/(n+1)) (κ + 1/(n+1))`. -/
def o1measPlus (G : ℝ → ℝ → Set Ω) (Λ κ : ℝ) : Set Ω :=
  ⋃ n : ℕ, G (Λ - 1 / ((n : ℝ) + 1)) (κ + 1 / ((n : ℝ) + 1))

/-- Monotonicity of a two-parameter family: increasing in the bound `Λ`, decreasing in the tolerance `κ`. -/
def O1MeasMono (G : ℝ → ℝ → Set Ω) : Prop :=
  ∀ Λ Λ' κ κ' : ℝ, Λ ≤ Λ' → κ' ≤ κ → G Λ κ ⊆ G Λ' κ'

theorem o1meas_plus_subset {G : ℝ → ℝ → Set Ω} (hG : O1MeasMono G) (Λ κ : ℝ) :
    o1measPlus G Λ κ ⊆ G Λ κ := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact hG _ _ _ _ (by linarith) (by linarith) hn

theorem o1meas_subset_plus {G : ℝ → ℝ → Set Ω} (hG : O1MeasMono G) {Λ Λ' κ κ' : ℝ}
    (hΛ : Λ < Λ') (hκ : κ' < κ) : G Λ κ ⊆ o1measPlus G Λ' κ' := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hΛ) (sub_pos.2 hκ))
  have h1 := min_le_left (Λ' - Λ) (κ - κ')
  have h2 := min_le_right (Λ' - Λ) (κ - κ')
  intro x hx
  exact mem_iUnion.2 ⟨n, hG _ _ _ _ (by linarith) (by linarith) hx⟩

theorem o1meas_plus_mono {G : ℝ → ℝ → Set Ω} (hG : O1MeasMono G) : O1MeasMono (o1measPlus G) := by
  intro Λ Λ' κ κ' hΛ hκ x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨n, hG _ _ _ _ (by linarith) (by linarith) hn⟩

/-- **Coding, a.e. form.** Sets `F k`, each inside the certified set at its own parameters, that almost surely
catch every point of `G Λ₁ κ₁` at strictly weaker parameters: every strict relaxation is a.e. the union of the
codes with strictly stronger parameters. -/
theorem o1meas_plus_ae_eq_codes [MeasurableSpace Ω] {μ : Measure Ω} {G : ℝ → ℝ → Set Ω}
    (hG : O1MeasMono G) {ι : Type*} (F : ι → Set Ω) (Λc κc : ι → ℝ)
    (hsound : ∀ k, F k ⊆ G (Λc k) (κc k))
    (hcomp : ∀ᵐ x ∂μ, ∀ Λ₁ Λ₂ κ₁ κ₂ : ℝ, Λ₁ < Λ₂ → κ₂ < κ₁ → x ∈ G Λ₁ κ₁ →
      ∃ k, Λc k < Λ₂ ∧ κ₂ < κc k ∧ x ∈ F k) (Λ κ : ℝ) :
    o1measPlus G Λ κ =ᵐ[μ] ⋃ k, ⋃ (_ : Λc k < Λ ∧ κ < κc k), F k := by
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hcomp] with x hx
  constructor
  · intro hxP
    obtain ⟨n, hn⟩ := mem_iUnion.1 hxP
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk1, hk2, hk⟩ := hx _ Λ _ κ (by linarith) (by linarith) hn
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨⟨hk1, hk2⟩, hk⟩⟩
  · intro hxU
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxU
    obtain ⟨⟨hk1, hk2⟩, hkx⟩ := mem_iUnion.1 hk
    exact o1meas_subset_plus hG hk1 hk2 (hsound k hkx)

/-- **Coding gives null-measurability of every strict relaxation** (countably many null-measurable codes). -/
theorem o1meas_plus_nullMeasurable_codes [MeasurableSpace Ω] {μ : Measure Ω} {G : ℝ → ℝ → Set Ω}
    (hG : O1MeasMono G) {ι : Type*} [Countable ι] (F : ι → Set Ω) (Λc κc : ι → ℝ)
    (hF : ∀ k, NullMeasurableSet (F k) μ) (hsound : ∀ k, F k ⊆ G (Λc k) (κc k))
    (hcomp : ∀ᵐ x ∂μ, ∀ Λ₁ Λ₂ κ₁ κ₂ : ℝ, Λ₁ < Λ₂ → κ₂ < κ₁ → x ∈ G Λ₁ κ₁ →
      ∃ k, Λc k < Λ₂ ∧ κ₂ < κc k ∧ x ∈ F k) (Λ κ : ℝ) :
    NullMeasurableSet (o1measPlus G Λ κ) μ := by
  have hU : NullMeasurableSet (⋃ k, ⋃ (_ : Λc k < Λ ∧ κ < κc k), F k) μ :=
    NullMeasurableSet.iUnion fun k => NullMeasurableSet.iUnion fun _ => hF k
  exact hU.congr (o1meas_plus_ae_eq_codes hG F Λc κc hsound hcomp Λ κ).symm

/-- **Null-measurability off a countable set.** For a finite measure, an antitone one-parameter family whose
strict relaxations `⋃ₙ g (s + 1/(n+1))` are all null-measurable is itself null-measurable at every continuity
point of `s ↦ μ(⋃ₙ g (s + 1/(n+1)))`, hence at all but countably many `s`. -/
theorem o1meas_countable_not_nullMeasurable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : ℝ → Set Ω} (hg : Antitone g)
    (hplus : ∀ s, NullMeasurableSet (⋃ n : ℕ, g (s + 1 / ((n : ℝ) + 1))) μ) :
    {s | ¬ NullMeasurableSet (g s) μ}.Countable := by
  set P : ℝ → Set Ω := fun s => ⋃ n : ℕ, g (s + 1 / ((n : ℝ) + 1)) with hPdef
  have hPanti : Antitone P := by
    intro s t hst x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n, hg (by linarith) hn⟩
  set F : ℝ → ℝ := fun s => μ.real (P s) with hFdef
  have hFanti : Antitone F := fun s t hst => measureReal_mono (hPanti hst)
  refine hFanti.countable_not_continuousAt.mono ?_
  intro s hs hcont
  apply hs
  -- lower and upper null-measurable bounds
  have hPg : P s ⊆ g s := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hg (by linarith) hn
  set Q : Set Ω := ⋂ m : ℕ, P (s - 1 / ((m : ℝ) + 1)) with hQdef
  have hgQ : g s ⊆ Q := by
    intro x hx
    refine mem_iInter.2 fun m => mem_iUnion.2 ⟨m, ?_⟩
    rw [sub_add_cancel]
    exact hx
  have hP : NullMeasurableSet (P s) μ := hplus s
  have hQ : NullMeasurableSet Q μ := NullMeasurableSet.iInter fun m => hplus _
  -- equal measures by left continuity
  have hlim : Tendsto (fun m : ℕ => F (s - 1 / ((m : ℝ) + 1))) atTop (𝓝 (F s)) := by
    have h1 : Tendsto (fun m : ℕ => s - 1 / ((m : ℝ) + 1)) atTop (𝓝 s) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub s
      simpa using this
    exact hcont.tendsto.comp h1
  have hQle : μ.real Q ≤ F s :=
    ge_of_tendsto' hlim fun m => measureReal_mono (iInter_subset _ m)
  have hPQ : P s ⊆ Q := hPg.trans hgQ
  have hdiff : μ (Q \ P s) = 0 := by
    rw [measure_sdiff hPQ hP (measure_ne_top μ _)]
    refine tsub_eq_zero_of_le ?_
    have := (ENNReal.toReal_le_toReal (measure_ne_top μ Q) (measure_ne_top μ (P s))).1 hQle
    exact this
  have hae : g s =ᵐ[μ] P s := by
    refine ae_eq_set.2 ⟨measure_mono_null (sdiff_subset_sdiff_left hgQ) hdiff, ?_⟩
    rw [sdiff_eq_empty.2 hPg, measure_empty]
  exact hP.congr hae.symm

end Abstract

/-! ## §2. Monotonicity of the certified set -/

/-- `Λ`-bounded templates are `Λ'`-bounded for every `Λ' ≥ Λ`. -/
theorem o1meas_tplBnd_mono {d : ℕ} {K₀ : T18C7Consts} {Λ Λ' : ℝ}
    {τ : T18C7Consts × (T18O1Template d × Set (Space d))} (h : O1TplBnd K₀ Λ τ) (hΛ : Λ ≤ Λ') :
    O1TplBnd K₀ Λ' τ := by
  obtain ⟨hok, hΛ0, hb, hrG, hlip, hbuf, hband, hW, hf, hdisc, hsep⟩ := h
  have hΛ'0 : 0 < Λ' := lt_of_lt_of_le hΛ0 hΛ
  have hinv : Λ'⁻¹ ≤ Λ⁻¹ := inv_anti₀ hΛ0 hΛ
  refine ⟨hok, hΛ'0, hinv.trans hb, hrG.trans hΛ, fun x y => (hlip x y).trans ?_,
    fun k hk => hbuf k (hΛ.trans hk), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun k x hx y hy => hinv.trans (hsep k x hx y hy)⟩
  · exact mul_le_mul_of_nonneg_right hΛ (norm_nonneg _)
  · obtain ⟨h1, h2⟩ := hband x hx
    constructor <;> linarith
  · have := hW x hx
    linarith
  · obtain ⟨h1, h2⟩ := hf x hx
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hdisc x hx
    constructor <;> linarith

/-- **The slack is monotone in the profile error** (`ξ ≥ 0`, and `C ≥ 0` for the cutoff). -/
theorem o1meas_slack_mono {X : Type*} [MetricSpace X] {cert : S17.WallCertificate X} {ξ t t' : ℝ}
    (h : O1RobustSlack cert ξ t') (hξ : 0 ≤ ξ) (htt : t ≤ t') (hC : 0 ≤ cert.C) :
    O1RobustSlack cert ξ t := by
  have hm : Real.exp (-ξ * t') ≤ Real.exp (-ξ * t) := Real.exp_le_exp.2 (by nlinarith)
  have hp : Real.exp (ξ * t) ≤ Real.exp (ξ * t') := Real.exp_le_exp.2 (by nlinarith)
  have hm0 := Real.exp_pos (-ξ * t')
  have hBm := cert.Bminus_pos
  have hBp := cert.Bplus_nonneg
  have hlp := cert.lamPlus_pos
  have hlm := cert.lamMinus_pos
  have hη := cert.η₀_nonneg
  have hLT := cert.LT_nonneg
  have hδ := cert.δ_nonneg
  have hηc := cert.ηcut_nonneg
  have hcs := cert.cstar_pos
  have hcp := cert.cprime_pos
  have hA := cert.A_nonneg
  refine ⟨?_, fun R s => ?_, ?_, fun R => ?_, fun R => ?_, ?_⟩
  · exact h.wall.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hBm.le)
      cert.aWall_pos.le)
  · exact (h.cutWall R s).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hBm.le) (cert.cutWallLow_pos R s).le)
  · refine lt_of_le_of_lt ?_ h.insertion
    refine div_le_div_of_nonneg_right ?_ hcs.le
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hη) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hlp.le) hLT)
  · have hmu : 0 ≤ cert.markUpper R + 2 * cert.ηcut := by
      have := cert.markUpper_nonneg R
      linarith
    refine lt_of_le_of_lt ?_ ((h.shortcut R).trans_le ?_)
    · exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp hBp) (by norm_num)) hδ)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hlp.le) hmu)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm hlm.le) hcp.le) (cert.cutLow_pos R).le
  · exact (h.threshold R).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hlm.le) (cert.cutLow_pos R).le)
  · refine le_trans ?_ h.cutoff
    exact div_le_div_of_nonneg_left (mul_nonneg hC hA) (mul_pos hlm hm0)
      (mul_le_mul_of_nonneg_left hm hlm.le)

/-- **The certified set is monotone**: increasing in `Λ`, decreasing in `κ`, for all real parameters. -/
theorem o1meas_good_mono (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) :
    O1MeasMono (fun Λ κ => o1slackGood p D E c c₁ K₀ v σ j z Λ κ) := by
  intro Λ Λ' κ κ' hΛ hκ h hh
  obtain ⟨τ, cert, eX, hb, hc, hs, hm, hd⟩ := hh
  have hv := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC : 0 ≤ cert.C := hv.comparable.lower_pos.le.trans hv.comparable.constants_le
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  refine ⟨τ, cert, eX, o1meas_tplBnd_mono hb hΛ, hc,
    o1meas_slack_mono hs p.ξ.2.le (by linarith) hC, ?_, hd⟩
  rintro x ⟨y, hy, hxy⟩
  exact hm ⟨y, hy, hxy.trans (mul_le_mul_of_nonneg_left hκ hr.le)⟩

/-! ## §3. The strictly relaxed certified set and the equivalent inputs -/

/-- **The strictly relaxed certified set** `G⁺(Λ, κ) = ⋃ₙ G(Λ - 1/(n+1), κ + 1/(n+1))`: some template, bounded
strictly better than `Λ`, has a certificate with slack strictly above `2κ` and carrier margin strictly above `rκ`. -/
def o1measGoodPlus (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) (Λ κ : ℝ) : Set (Distribution p.d) :=
  o1measPlus (fun Λ κ => o1slackGood p D E c c₁ K₀ v σ j z Λ κ) Λ κ

theorem o1meas_goodPlus_subset (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ)
    (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) (Λ κ : ℝ) :
    o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ ⊆ o1slackGood p D E c c₁ K₀ v σ j z Λ κ :=
  o1meas_plus_subset (o1meas_good_mono p D E c c₁ K₀ v σ j z) Λ κ

theorem o1meas_subset_goodPlus (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ)
    (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) {Λ Λ' κ κ' : ℝ}
    (hΛ : Λ < Λ') (hκ : κ' < κ) :
    o1slackGood p D E c c₁ K₀ v σ j z Λ κ ⊆ o1measGoodPlus p D E c c₁ K₀ v σ j z Λ' κ' :=
  o1meas_subset_plus (o1meas_good_mono p D E c c₁ K₀ v σ j z) hΛ hκ

/-- (b) with the strictly relaxed certified set. -/
def O1UniformPlusAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
    ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        {h | h ∉ o1measGoodPlus p D E c c₁ K₀ G.v σ j z Λ κ}) ≤ ENNReal.ofReal η

/-- (a) with the strictly relaxed certified set. -/
def O1PerRealPlusAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
      {h | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → h ∉ o1measGoodPlus p D E c c₁ K₀ G.v σ j z Λ κ}) = 0

/-- **The uniformity clause is unchanged by the strict relaxation.** -/
theorem o1meas_uniform_iff {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) :
    O1UniformAt p D E c c₁ ARev pRev b₂ η G ↔ O1UniformPlusAt p D E c c₁ ARev pRev b₂ η G := by
  constructor
  · intro H σ hσ β hβ
    obtain ⟨Λ, κ, hΛ, hκ, HC⟩ := H σ hσ β hβ
    refine ⟨Λ + 1, κ / 2, by linarith, by linarith, fun j hj z => le_trans (measure_mono ?_) (HC j hj z)⟩
    rintro h ⟨hg, hn⟩
    exact ⟨hg, fun hG => hn (o1meas_subset_goodPlus p D E c c₁ K₀ G.v σ j z
      (by linarith : Λ < Λ + 1) (by linarith : κ / 2 < κ) hG)⟩
  · intro H σ hσ β hβ
    obtain ⟨Λ, κ, hΛ, hκ, HC⟩ := H σ hσ β hβ
    refine ⟨Λ, κ, hΛ, hκ, fun j hj z => le_trans (measure_mono ?_) (HC j hj z)⟩
    rintro h ⟨hg, hn⟩
    exact ⟨hg, fun hG => hn (o1meas_goodPlus_subset p D E c c₁ K₀ G.v σ j z Λ κ hG)⟩

/-- **The per-realization clause is unchanged by the strict relaxation** (pointwise the two "never certified" sets
coincide). -/
theorem o1meas_perReal_iff {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) :
    O1PerRealAt p D E c c₁ ARev pRev b₂ G ↔ O1PerRealPlusAt p D E c c₁ ARev pRev b₂ G := by
  have key : ∀ σ j z, {h : Distribution p.d | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ →
      h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ} =
      {h | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → h ∉ o1measGoodPlus p D E c c₁ K₀ G.v σ j z Λ κ} := by
    intro σ j z
    ext h
    simp only [mem_ofPred_eq]
    constructor
    · intro H Λ κ hΛ hκ hG
      exact H Λ κ hΛ hκ (o1meas_goodPlus_subset p D E c c₁ K₀ G.v σ j z Λ κ hG)
    · intro H Λ κ hΛ hκ hG
      exact H (Λ + 1) (κ / 2) (by linarith) (by linarith)
        (o1meas_subset_goodPlus p D E c c₁ K₀ G.v σ j z (by linarith : Λ < Λ + 1)
          (by linarith : κ / 2 < κ) hG)
  constructor
  · intro H σ hσ β hβ j hj z
    rw [← key]
    exact H σ hσ β hβ j hj z
  · intro H σ hσ β hβ j hj z
    have := H σ hσ β hβ j hj z
    rw [← key] at this
    exact this

/-- `O1BuildSlackInput` from the relaxed uniformity clause at a geometry. -/
theorem o1meas_buildSlack_of_plus {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (H : O1UniformPlusAt p D E c c₁ ARev pRev b₂ η G) :
    O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀ :=
  o1split3_slack_of_uniform G ((o1meas_uniform_iff G).2 H)

/-! ## §4. Along every anti-diagonal line -/

/-- **The certified set is null-measurable off a countable set of every anti-diagonal line**
`s ↦ (Λ₀ - s, κ₀ + s)`, as soon as every strict relaxation is null-measurable. -/
theorem o1meas_good_line_countable (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ)
    (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (hplus : ∀ Λ κ : ℝ, NullMeasurableSet (o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ) (i11Law p))
    (Λ₀ κ₀ : ℝ) :
    {s : ℝ | ¬ NullMeasurableSet (o1slackGood p D E c c₁ K₀ v σ j z (Λ₀ - s) (κ₀ + s))
      (i11Law p)}.Countable := by
  have hmono := o1meas_good_mono p D E c c₁ K₀ v σ j z
  refine o1meas_countable_not_nullMeasurable
    (g := fun s => o1slackGood p D E c c₁ K₀ v σ j z (Λ₀ - s) (κ₀ + s)) ?_ ?_
  · intro s t hst
    exact hmono _ _ _ _ (by linarith) (by linarith)
  · intro s
    have e : (⋃ n : ℕ, (fun s => o1slackGood p D E c c₁ K₀ v σ j z (Λ₀ - s) (κ₀ + s))
        (s + 1 / ((n : ℝ) + 1))) = o1measGoodPlus p D E c c₁ K₀ v σ j z (Λ₀ - s) (κ₀ + s) := by
      unfold o1measGoodPlus o1measPlus
      refine iUnion_congr fun n => ?_
      dsimp only
      rw [show Λ₀ - (s + 1 / ((n : ℝ) + 1)) = Λ₀ - s - 1 / ((n : ℝ) + 1) by ring,
        show κ₀ + (s + 1 / ((n : ℝ) + 1)) = κ₀ + s + 1 / ((n : ℝ) + 1) by ring]
    rw [e]
    exact hplus _ _

end PositiveQMetric

#print axioms PositiveQMetric.o1meas_plus_nullMeasurable_codes
#print axioms PositiveQMetric.o1meas_countable_not_nullMeasurable
#print axioms PositiveQMetric.o1meas_good_mono
#print axioms PositiveQMetric.o1meas_uniform_iff
#print axioms PositiveQMetric.o1meas_perReal_iff
#print axioms PositiveQMetric.o1meas_buildSlack_of_plus
#print axioms PositiveQMetric.o1meas_good_line_countable
