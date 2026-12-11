import PositiveQMetric.S21.F3TailFresh

/-!
# F3-Tail (6/6): field 3's tail provider

**`t21r5r4f_tailFieldBands_of_inputs`**: `Interfaces.T21R5TailFieldBandsR4F p` from `0 < Q p` and
field 3's remaining inputs `T21R5F3Remaining p` (Lemma 13.39 in local form; §20's export with the
plateau bound and the annular construction event, I1 + I2). Everything else follows R7-F3Final's
recipe (§5) from proved theorems:

1. T3c + T3d: `t21r5r4f_workBlock` (`q₀ κ lam a`, then `aX εA Hr Rsh` at `(ρS, ρX) = (29/10, 3)`,
   `cR = C/2`, then `Work G Jf` for the construction event);
2. the ratio chain `τ-ratio < c₀ < c_A < c₁ < C` (the template event contains `τ-ratio < C`);
3. §20 (`familyLocal`, given `l1339`) at level `1 − q₀/2`: the gain `g₀`; `gain = min g₀ (1/C)`,
   `ε₀ = C·gain/32`; the family, threshold `b₀`, plateau bound and local events at `ε₀`;
4. the bundle's family `Fam` and `T21R5ConstructionImplies` (`t21r5r4f_construction_of_family`,
   with the gain lowered, `t21r5S20Works_mono_gain`), the local clause (`f3t_localClause`);
5. per tail call: `εS = min(1/64, 2(r₁−γ₁)/9, 2(γ₂−r₂)/9, 1/2, C·gain/8)`, the working block,
   and the field inputs `f3t_fieldInputs` (data `f3tData`, `m = 31`, the tie `aD`
   (`t21r5r4f_exists_tie`), `bexp = B₀ + 1`, `N` = the failure set of the insertion clause in range
   and `univ` off it);
6. the insertion clause SV-21.10–.13 for the step data, proved: `f3t_freshInput_holds` (SV-21.11),
   `f3t_insertionCore_of_fresh` (SV-21.10, the multi-label gain), `f3t_insertionInput_of_core`
   (continuity, closed endpoint sets, finiteness, positivity, the thin-shell contracts).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry

/-- `B₀ = 2ξQ + ξ(2d+6) ≥ 0`. -/
theorem f3tB₀_nonneg (p : Parameters) (hQ : 0 < Q p) : 0 ≤ f3tB₀ p := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  unfold f3tB₀
  positivity

open Classical in
/-- **The field inputs `T21R5cFieldInputsR4F` from the insertion clause** (SV-21.10–.13 at the
provider's step data, `F3TailInsertionInput`), for every `Work` whose labels carry the certificate
and every small `εS`. -/
theorem f3t_fieldInputs (p : Parameters) (hQ : 0 < Q p) {Ecan Dcomp : Rule p}
    (hCan : Canonical p Ecan) (hE : Strong p Ecan) (hNorm : Normalized Ecan) (hD : Strong p Dcomp)
    {C : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C) (hins : F3TailInsertionInput p)
    {β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam AH : ℝ}
    (h65 : 65 / 64 ≤ β₁) (hβ₁ : β₁ < β₁') (hβ₁b : β₁' < b₁) (hb₁γ : b₁ ≤ γ₁) (hγ : γ₁ < γ₂)
    (hγa₂ : γ₂ ≤ a₂) (ha₂β : a₂ < β₂) (hβ₂ : β₂ < β₂') (h127 : β₂' ≤ 127 / 64) (ha₁ : 1 / 4 ≤ a₁)
    (ha₁β : a₁ < β₁) (hb₂β : β₂' < b₂) (hb₂ : b₂ ≤ 4) (hκ : 0 < κ) (hlam : 1 < lam)
    (hAH : 0 < AH) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    {ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (haX : 0 < aX) (hεA : 0 < εA) (hcR : 0 < cR) (hcRC : cR < C) (hHr : 0 ≤ Hr) (hc₁ : 0 ≤ c₁)
    (hc₁C : c₁ < C) (hb₀ : 0 < b₀) (hgain : 0 < gain)
    (hCgain : C * gain ≤ 1 + (1 - εA / (cR + εA)) * Hr) (hε₀ : 0 ≤ ε₀)
    (hε₀g : ε₀ < C * gain / 16)
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (hFamρ : ∀ κ', (Fam κ').ρ₂ = ρS) (hρRsh : ρS < Rsh 0) (hρX : ρS < ρX) (hρX4 : ρX < 4)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (hcert : ∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric
      (Ecan g).toExtMetric g aX εA (εA / (cR + εA)) Hr Rsh z j)
    {ℓ₀ ρm r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (Jf : ℝ → Set ℤ)
    (hℓ₀ : 0 < ℓ₀) (hρm : 0 < ρm) (hr₁ : γ₁ < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < γ₂)
    (hεS : 0 < εS) (hεS64 : εS ≤ 1 / 64) (hz₁ : 9 * εS ≤ 2 * (r₁ - γ₁))
    (hz₂ : 9 * εS ≤ 2 * (γ₂ - r₂)) (herr : 2 * εS ≤ min 1 (C * gain / 4)) :
    T21R5cFieldInputsR4F p Ecan Dcomp C AH κ lam (f3tB₀ p + 1) ℓ₀ ρm r₁ r₂ γ₁ γ₂ W₁ W₂
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂)
      Work Jf εS Fam ρS ρX gain aX εA cR (εA / (cR + εA)) Hr c₁ b₀ ε₀ Rsh := by
  have hC : 0 < C := hopt.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hγ₁ : 1 ≤ γ₁ := by linarith
  -- the failure set of the insertion clause, in range; `univ` off the range
  let Nf : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → Set (DistRd p.d) :=
    fun ε e b => if T21R5Sb.T21R5SbRange p C κ lam εS W₁ W₂ ε e b.1 then
      {g | ¬ f3tInsAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam gain εA cR Hr c₁ b₀ ε₀
        AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b g} else univ
  let X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → (ℕ × ℤ) × Fin nF → T21R5cFieldData p.d :=
    fun ε e b => f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1) (t2attBand p.d β₁ β₁')
      (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) ε e b (Nf ε e b)
  have hins' : ∀ ε e (b : (ℕ × ℤ) × Fin nF), T21R5Sb.T21R5SbRange p C κ lam εS W₁ W₂ ε e b.1 →
      ∀ᵐ g ∂(normLGFLaw p.d), f3tInsAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam gain
        εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b g := by
    intro ε e b hr
    obtain ⟨hε, -, hb⟩ := hr
    exact hins Ecan Dcomp hCan hE hNorm hD C hopt β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam Fam Wc
      ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b h65 hβ₁ hβ₁b hb₁γ hγ hγa₂
      ha₂β hβ₂ h127 ha₁ ha₁β hb₂β hb₂ hκ hlam hAH haX hεA hcR hcRC hHr hc₁ hc₁C hb₀ hgain hCgain
      hε₀ hε₀g hRsh hRsh' hFamρ hρRsh hρX hρX4 hcert hℓ₀ hρm hr₁ hr₁₂ hr₂ hε.1
      (by linarith [hε.2]) (by linarith [hε.2]) (by linarith [hε.2])
      (le_trans (by linarith [hε.2]) herr) hb
  have hNnull : ∀ ε e (b : (ℕ × ℤ) × Fin nF), T21R5Sb.T21R5SbRange p C κ lam εS W₁ W₂ ε e b.1 →
      normLGFLaw p.d (Nf ε e b) = 0 := by
    intro ε e b hr
    have h1 : Nf ε e b = {g | ¬ f3tInsAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam gain
        εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b g} := ite_eq_left hr
    rw [h1]
    exact ae_iff.mp (hins' ε e b hr)
  obtain ⟨aD, haD, htie⟩ := t21r5r4f_exists_tie Fam hξ.le hC haX
  have hqR1 : εA / (cR + εA) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hB₀ := f3tB₀_nonneg p hQ
  have herr' : 2 * εS ^ (f3tB₀ p + 1 - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) ≤
      min 1 (C * gain / 4) := by
    have e1 : f3tB₀ p + 1 - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) = 1 := by
      unfold f3tB₀; ring
    rw [e1, Real.rpow_one]
    exact herr
  refine ⟨X, 31, aD, hC, hc₁, hc₁C, hcR, hcRC, hqR1, hHr, hb₀, hgain, ?_, hε₀, hε₀g, haX, haD,
    htie, hz₁, hz₂, hB₀, by unfold f3tB₀; linarith, by linarith, herr', ?_, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  · -- `C·gain ≤ 1 + (1 − qR)Hr`
    exact hCgain
  · -- `hEv`
    intro ε e b Z
    by_cases hr : T21R5Sb.T21R5SbRange p C κ lam εS W₁ W₂ ε e b.1
    · exact f3t_hEv p Ecan Dcomp hE hD Fam γ₁ γ₂ gain (f3tB₀ p + 1)
        (t2att_band_isCompact (by linarith) (by linarith))
        (t2att_band_isCompact (by linarith) (by linarith))
        (t2att_band_isCompact ha₁ (by linarith)) (t2att_band_isCompact (by linarith) hb₂)
        ε e b (Nf ε e b) (hNnull ε e b hr) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z
    · have hN : (X ε e b).N = univ := ite_eq_right hr
      rw [hN, univ_union]
      exact MeasurableSet.univ.nullMeasurableSet
  · -- the range clauses
    intro ε hε e he b hb
    have hr : T21R5Sb.T21R5SbRange p C κ lam εS W₁ W₂ ε e b.1 := ⟨hε, he, hb⟩
    refine ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
      fun _ _ => rfl, rfl, f3t_region_near p Ecan Dcomp Fam γ₁ γ₂ gain _ _ _ _ _ ε e b _, rfl,
      hNnull ε e b hr, fun Z _ => f3t_sphereMean_zero Fam hγ₁ b Z,
      ⟨fun _ _ => rfl, fun Z hZ hmono => f3t_sphereMean_label_zero Fam γ₁ γ₂ b Z hZ hmono⟩, ?_⟩
    intro g V V' hV hV' hbin hmem hgN I hI hIne hmono
    have hgood : f3tInsAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam gain εA cR Hr c₁ b₀
        ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b g := by
      have h1 : (X ε e b).N = {g | ¬ f3tInsAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam
          gain εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b g} := ite_eq_left hr
      have h2 := hgN
      rw [h1] at h2
      simpa using h2
    exact hgood V V' hV hV' hbin hmem I hI hIne hmono

/-- **Target (F3-Tail): field 3's tail provider.** `Interfaces.T21R5TailFieldBandsR4F p` from
`0 < Q p` and field 3's remaining inputs: Lemma 13.39 in local form and §20's export with the
plateau bound and the annular construction event (R7-F3Final's I1 + I2). With R7-F3Final's
`Interfaces.t21r5r4f_asm6TransferCountField_of_tailFieldBandsR4F` this gives field 3. -/
theorem t21r5r4f_tailFieldBands_of_inputs (p : Parameters) (hQ : 0 < Q p)
    (h : T21R5F3Remaining p) : Interfaces.T21R5TailFieldBandsR4F p := by
  classical
  intro Ecan hCan hE hNorm Dcomp hD C hopt τ hτ AH₀
  have hC : 0 < C := hopt.1
  have hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y) := hopt.2.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  -- T3c + T3d: the working block
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hWB⟩ := t21r5r4f_workBlock p hCan hE hD hC hEC
  -- the ratio chain below `C`
  have hτC : ((τ.2.2.1 : ℚ) : ℝ) < C := by
    obtain ⟨g, hg⟩ := nonempty_of_measure_ne_zero hτ.ne'
    exact hg.1
  set m₀ : ℝ := max ((τ.2.2.1 : ℚ) : ℝ) 0 with hm₀
  have hm₀C : m₀ < C := max_lt hτC hC
  have hm₀0 : 0 ≤ m₀ := le_max_right _ _
  have hτm : ((τ.2.2.1 : ℚ) : ℝ) ≤ m₀ := le_max_left _ _
  have hτc₀ : ((τ.2.2.1 : ℚ) : ℝ) < m₀ + (C - m₀) / 4 := by linarith
  have hcA : 0 < m₀ + (C - m₀) / 2 := by linarith
  have hc₀A : m₀ + (C - m₀) / 4 < m₀ + (C - m₀) / 2 := by linarith
  have hcA₁ : m₀ + (C - m₀) / 2 < m₀ + 3 * (C - m₀) / 4 := by linarith
  have hc₁0 : 0 ≤ m₀ + 3 * (C - m₀) / 4 := by linarith
  have hc₁C : m₀ + 3 * (C - m₀) / 4 < C := by linarith
  -- §20 with I1 + I2 at level `1 − q₀/2`
  have hpr : ENNReal.ofReal (1 - q₀ / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
  obtain ⟨gain₀, hgain₀, hfam⟩ := h.familyLocal h.l1339 Ecan hCan hE hNorm Dcomp hD C hopt τ hτ
    _ _ _ hτc₀ hcA hc₀A hcA₁ _ hpr
  set gain : ℝ := min gain₀ (1 / C) with hgaindef
  have hgain : 0 < gain := lt_min hgain₀ (by positivity)
  have hgain_le : gain ≤ gain₀ := min_le_left _ _
  have hCgain1 : C * gain ≤ 1 := by
    calc C * gain ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 := by field_simp
  set ε₀ : ℝ := C * gain / 32 with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨profiles, b₀, cpl, hb₀, hcpl, hlow, hEv⟩ := hfam ε₀ hε₀
  choose Ev hEvloc hEvpr hEvworks using hEv
  let EvL : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    Ev z ((64 : ℝ) ^ j) (t21r5r4f_pos64 j)
  obtain ⟨Fam, hFamρ, himp⟩ := t21r5r4f_construction_of_family p Ecan Dcomp hd1 profiles
    (ρ₁' := 17 / 10) (ρ₂' := 23 / 10) (by norm_num) (by norm_num) (by norm_num) hcpl hlow
    (gain := gain) (c₁ := m₀ + 3 * (C - m₀) / 4) (b₀ := b₀) (ε₀ := ε₀) EvL
    (fun z j g hg => by
      obtain ⟨f, hf, hw⟩ := hEvworks z _ _ g hg
      exact ⟨f, hf, t21r5S20Works_mono_gain hw hgain_le⟩)
  have hloc : T21R5W2LocalClause p 5 (fun g z j => g ∈ EvL z j) (q₀ / 2) :=
    f3t_localClause p EvL (by positivity) (fun z j => hEvloc z _ _)
      (fun z j => by
        have := hEvpr z ((64 : ℝ) ^ j) (t21r5r4f_pos64 j)
        exact this)
  -- T3d's constants at `(ρS, ρX) = (29/10, 3)` and `cR = C/2`
  obtain ⟨aX, εA, Hr₀, Rsh, haX, hεA, hRshm, hRsh, hWB3⟩ :=
    hWB (29 / 10) 3 (by norm_num) (by norm_num) (by norm_num) (C / 2) (by positivity)
  have hHr : 0 ≤ max Hr₀ 0 := le_max_right _ _
  have hqR1 : εA / (C / 2 + εA) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hCgain : C * gain ≤ 1 + (1 - εA / (C / 2 + εA)) * max Hr₀ 0 := by
    have : 0 ≤ (1 - εA / (C / 2 + εA)) * max Hr₀ 0 :=
      mul_nonneg (by linarith) hHr
    linarith
  refine ⟨max AH₀ 1, le_max_left _ _, lt_of_lt_of_le one_pos (le_max_right _ _),
    65 / 64, 33 / 32, 63 / 32, 127 / 64, 23 / 16, 25 / 16, 1 / 4, 23 / 16, 25 / 16, 4,
    κ, lam, a, f3tB₀ p + 1, profiles.card, Fam, fun g z j => g ∈ EvL z j, q₀ / 2, 29 / 10, 3,
    gain, aX, εA, C / 2, εA / (C / 2 + εA), max Hr₀ 0, m₀ + 3 * (C - m₀) / 4, b₀, ε₀, Rsh,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith [f3tB₀_nonneg p hQ], hκ, hlam, ha, haX, hεA, by positivity, by linarith, rfl, hHr,
    hc₁0, hc₁C, hb₀, hε₀.le, hRshm, hRsh, hFamρ, by linarith [(hRsh 0).1], by norm_num,
    by norm_num, hloc, himp, ?_⟩
  -- the tail
  intro ℓ₀ ρm r₁ r₂ W₁ W₂ hℓ₀ hρm hr₁ hr₁₂ hr₂
  set εS : ℝ := min (min (1 / 64) (2 * (r₁ - 23 / 16) / 9))
    (min (2 * (25 / 16 - r₂) / 9) (min (1 / 2) (C * gain / 8))) with hεSdef
  have hεS : 0 < εS := by
    have h1 : 0 < 2 * (r₁ - 23 / 16) / 9 := by linarith
    have h2 : 0 < 2 * (25 / 16 - r₂) / 9 := by linarith
    have h3 : 0 < C * gain / 8 := by positivity
    exact lt_min (lt_min (by norm_num) h1) (lt_min h2 (lt_min (by norm_num) h3))
  have hεS64 : εS ≤ 1 / 64 := (min_le_left _ _).trans (min_le_left _ _)
  have hεS1 : εS ≤ 2 * (r₁ - 23 / 16) / 9 := (min_le_left _ _).trans (min_le_right _ _)
  have hεS2 : εS ≤ 2 * (25 / 16 - r₂) / 9 := (min_le_right _ _).trans (min_le_left _ _)
  have hεS3 : εS ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεS4 : εS ≤ C * gain / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Work, G, Jf, -, hdense, hcert, hwin, hgrid, henv⟩ :=
    hWB3 (fun g z j => g ∈ EvL z j) (q₀ / 2) hloc le_rfl ρm hρm εS hεS
  have hcert' : ∀ g z j, Work g z j → T21R5LabelCertF p (29 / 10) 3 (fun g z j => g ∈ EvL z j)
      (Dcomp g).toExtMetric (Ecan g).toExtMetric g aX εA (εA / (C / 2 + εA)) (max Hr₀ 0) Rsh z j :=
    fun g z j hw => t21r5LabelCertF_mono_Hr (hcert g z j hw) (le_max_left _ _)
  refine ⟨Work, G, Jf, εS, hεS, hdense, hcert', hwin, hgrid, henv, ?_⟩
  exact f3t_fieldInputs p hQ hCan hE hNorm hD hopt
    (f3t_insertionInput_of_core p (f3t_insertionCore_of_fresh p (f3t_freshInput_holds p)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hκ hlam (lt_of_lt_of_le one_pos (le_max_right _ _)) Fam
    (fun g z j => g ∈ EvL z j) haX hεA (by positivity) (by linarith) hHr hc₁0 hc₁C hb₀ hgain
    hCgain hε₀.le (by rw [hε₀def]; linarith [mul_pos hC hgain]) hRshm hRsh hFamρ
    (by linarith [(hRsh 0).1]) (by norm_num) (by norm_num) Work hcert' W₁ W₂ Jf hℓ₀ hρm hr₁ hr₁₂
    hr₂ hεS hεS64 (by linarith) (by linarith)
    (by
      refine le_min (by linarith) ?_
      linarith)

end PositiveQMetric

#print axioms PositiveQMetric.f3t_fieldInputs
#print axioms PositiveQMetric.t21r5r4f_tailFieldBands_of_inputs
