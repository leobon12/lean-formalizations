import PositiveQMetric.S18.AssemblyPairPredecessorFieldM
import PositiveQMetric.S18.AssemblyCappedTranslation
import PositiveQMetric.S18.T18PDbPlug

/-!
# T18-PDa: part (a) of `S18PairPredecessorDataR` — the trial-radius transport

The record `S18PairPredecessorDataR` (`S18/AssemblyPairPredecessorFieldM.lean`, PR-SV-18 round 4)
carries the profile levels `Gprof : Set ℤ` and the microscopic index shift `σ : ℤ` as its own
data, and the field
```
htransport : ∀ b₂, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
  ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D) (unit) ARev pRev b₂, j + σ ∈ Gprof
```
The only other fields that mention `Gprof` are `hlabCR` and `hlabLCV`, and only through the premise
`S18ScaleDensityAt θ Gprof ε R`, which is monotone in `Gprof`. So:

* `t18pdaProfLevels p D E c ARev pRev σ` — the shifted reverse capped good levels of every threshold
  of the record's range — satisfies the field exactly as typed (`t18pda_htransport`);
* the field holds for `Gprof` iff `Gprof` contains it (`t18pda_htransport_iff`);
* it is the best choice for the record's other fields: `S18PairPredecessorDataR` holds iff it holds
  with `Gprof := t18pdaProfLevels … σ` (`t18pda_dataR_iff`, through `T18PDaDataMin`);
* the reverse capped good levels decrease in the threshold (`t18pda_cappedGoodLevels_antitone`).

The content of Lemma 13.28 at the trial radius enters wherever the profile levels are used: in
part (c) through T18-PDb's marginal bound `T18PDbMarginalBound p q₀ Work Gprof`. At the minimal
`Gprof` that bound is exactly `T18PDaTrialRadiusMarks` (`t18pda_marginalBound_iff`), and
`t18pda_trialRadiusMarks_of_trials` derives it from XR-F04's trial hypotheses
(`capped_levels_transport_canonical`) at each centre.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-- The reverse thresholds of the record's transport field:
`(i11Upper p D E)⁻¹ < b₂`, `i11Upper p E D / 2 ≤ b₂`, `b₂ < i11Upper p E D`. -/
def T18PDaRange (p : Parameters) (D E : Rule p) (b₂ : ℝ) : Prop :=
  (i11Upper p D E)⁻¹ < b₂ ∧ i11Upper p E D / 2 ≤ b₂ ∧ b₂ < i11Upper p E D

/-- The reverse capped good levels of the record at threshold `b₂` (reverse order `(E,D)`,
centred raw unit of `c`). -/
abbrev t18pdaCapLevels (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) : Set ℤ :=
  S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D) (fun R h => i11RawUnit p c R 0 h)
    ARev pRev b₂

/-- **The minimal profile levels**: the levels `J` such that `J - σ` is a reverse capped good
level for some threshold of the record's range. -/
def t18pdaProfLevels (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ) (σ : ℤ) :
    Set ℤ :=
  {J | ∃ b₂, T18PDaRange p D E b₂ ∧ J - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂}

/-- **Part (a) exactly as typed** (the field `htransport` of `S18PairPredecessorDataR`) for the
profile levels `t18pdaProfLevels p D E c ARev pRev σ` and any shift `σ`. -/
theorem t18pda_htransport (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ) (σ : ℤ) :
    ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂,
        j + σ ∈ t18pdaProfLevels p D E c ARev pRev σ := by
  intro b₂ h1 h2 h3 j hj
  exact ⟨b₂, ⟨h1, h2, h3⟩, by simpa using hj⟩

/-- **The field holds for `Gprof` iff `Gprof` contains the minimal profile levels.** -/
theorem t18pda_htransport_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (Gprof : Set ℤ) (σ : ℤ) :
    (∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) ↔
      t18pdaProfLevels p D E c ARev pRev σ ⊆ Gprof := by
  constructor
  · rintro h J ⟨b₂, ⟨h1, h2, h3⟩, hJ⟩
    simpa using h b₂ h1 h2 h3 (J - σ) hJ
  · intro h b₂ h1 h2 h3 j hj
    exact h (t18pda_htransport p D E c ARev pRev σ b₂ h1 h2 h3 j hj)

/-- `S18ScaleDensityAt` is monotone in the level set. -/
theorem t18pda_scaleDensityAt_mono {θ : ℝ} {G G' : Set ℤ} (hGG : G ⊆ G') {ε R : ℝ}
    (h : S18ScaleDensityAt θ G ε R) : S18ScaleDensityAt θ G' ε R := by
  unfold S18ScaleDensityAt at h ⊢
  by_cases hfin : (scaleWin ε R).Finite
  · have hsub : {j ∈ scaleWin ε R | j ∈ G} ⊆ {j ∈ scaleWin ε R | j ∈ G'} :=
      fun j hj => ⟨hj.1, hGG hj.2⟩
    refine h.trans ?_
    exact_mod_cast Set.ncard_le_ncard hsub (hfin.subset fun j hj => hj.1)
  · rw [Set.Infinite.ncard hfin]
    simp

/-- **A premise `S18ScaleDensityAt θ G' · ·` can be replaced by the same premise for any
`G ⊆ G'`** (this is how `hlabCR`, `hlabLCV` pass to a smaller `Gprof`). -/
theorem t18pda_restrict_density {θ : ℝ} {G G' : Set ℤ} (hGG : G ⊆ G') {Φ : ℝ → ℝ → Prop}
    (h : ∀ ε R, S18ScaleDensityAt θ G' ε R → Φ ε R) :
    ∀ ε R, S18ScaleDensityAt θ G ε R → Φ ε R :=
  fun ε R hd => h ε R (t18pda_scaleDensityAt_mono hGG hd)

/-- A capped witness at threshold `c` is one at every threshold `c' ≤ c`. -/
theorem t18pda_cappedWitness_mono {d : ℕ} {A B : ExtMetric (Space d)} {z : Space d}
    {r c c' s AH : ℝ} (hcc : c' ≤ c) (h : CappedWitness A B z r c s AH) :
    CappedWitness A B z r c' s AH := by
  obtain ⟨a, b, P, u, v, hab, hgeo, hunit, hcont, hlen, ha, hb, hau, huv, hvb, hu, hv, hmid,
    hlt⟩ := h
  exact ⟨a, b, P, u, v, hab, hgeo, hunit, hcont, hlen, ha, hb, hau, huv, hvb, hu, hv, hmid,
    lt_of_le_of_lt (by gcongr) hlt⟩

/-- **The capped good levels decrease in the threshold.** -/
theorem t18pda_cappedGoodLevels_antitone {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ) (AH q : ℝ) {b b' : ℝ}
    (hbb : b ≤ b') : S18CappedGoodLevels P D E s AH q b' ⊆ S18CappedGoodLevels P D E s AH q b := by
  intro j hj
  exact hj.trans (measure_mono fun ω hω => t18pda_cappedWitness_mono hbb hω)

/-- The minimal profile levels are the union over the whole range of thresholds of the shifted
capped good levels, `t18pdaProfLevels = ⋃_{b₂ ∈ range} (G_cap(b₂) + σ)`. By
`t18pda_cappedGoodLevels_antitone` the union is governed by the small thresholds of the range. -/
theorem t18pda_profLevels_eq_iUnion (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (σ : ℤ) :
    t18pdaProfLevels p D E c ARev pRev σ =
      ⋃ b₂ ∈ {b | T18PDaRange p D E b}, (fun j => j + σ) '' t18pdaCapLevels p D E c ARev pRev b₂ := by
  ext J
  simp only [t18pdaProfLevels, mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨b₂, hb, hJ⟩
    exact ⟨b₂, hb, J - σ, hJ, by ring⟩
  · rintro ⟨b₂, hb, j, hj, rfl⟩
    exact ⟨b₂, hb, by simpa using hj⟩

/-- When the range of thresholds is empty (e.g. when the optimal constants agree,
`i11Upper p E D ≤ (i11Upper p D E)⁻¹`), the minimal profile levels are empty. -/
theorem t18pda_profLevels_eq_empty (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (σ : ℤ) (h : i11Upper p E D ≤ (i11Upper p D E)⁻¹) :
    t18pdaProfLevels p D E c ARev pRev σ = ∅ := by
  ext J
  simp only [t18pdaProfLevels, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro b₂ hb
  exact absurd (hb.1.trans hb.2.2) (not_lt.mpr h)

/-- **Lemma 13.28 at the trial radius, in T18-PDb's terms**: for every threshold `b₂` of the
record's range, at every reverse capped good level `j` of `b₂`, the working events at the profile
level `j + σ` fail with probability `≤ q₀` at every centre. -/
def T18PDaTrialRadiusMarks (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev q₀ : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (σ : ℤ) : Prop :=
  ∀ b₂, T18PDaRange p D E b₂ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
    j + σ ∈ t18pdbGoodLevels p q₀ Work

/-- **T18-PDb's marginal bound at the minimal profile levels is exactly Lemma 13.28 at the trial
radius** (equivalently: the field `htransport` for `Gprof := t18pdbGoodLevels p q₀ Work`). -/
theorem t18pda_marginalBound_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev q₀ : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (σ : ℤ) :
    T18PDbMarginalBound p q₀ Work (t18pdaProfLevels p D E c ARev pRev σ) ↔
      T18PDaTrialRadiusMarks p D E c ARev pRev q₀ Work σ := by
  rw [T18PDbMarginalBound, ← t18pda_htransport_iff]
  exact ⟨fun h b₂ hb j hj => h b₂ hb.1 hb.2.1 hb.2.2 j hj,
    fun h b₂ h1 h2 h3 j hj => h b₂ ⟨h1, h2, h3⟩ j hj⟩

/-- **When the bottom of the range is attained** (`(i11Upper p D E)⁻¹ < i11Upper p E D / 2`,
i.e. `C/c* > 2`), the minimal profile levels are the shifted capped good levels of the single
threshold `b₂ = i11Upper p E D / 2`. -/
theorem t18pda_profLevels_eq_bottom (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (σ : ℤ) (hlow : (i11Upper p D E)⁻¹ < i11Upper p E D / 2) (hpos : 0 < i11Upper p E D) :
    t18pdaProfLevels p D E c ARev pRev σ =
      {J | J - σ ∈ t18pdaCapLevels p D E c ARev pRev (i11Upper p E D / 2)} := by
  ext J
  constructor
  · rintro ⟨b₂, hb, hJ⟩
    exact t18pda_cappedGoodLevels_antitone _ _ _ _ _ _ hb.2.1 hJ
  · intro hJ
    exact ⟨i11Upper p E D / 2, ⟨hlow, le_rfl, by linarith⟩, hJ⟩

/-- In the same case, Lemma 13.28 at the trial radius is needed at the single threshold
`i11Upper p E D / 2`. -/
theorem t18pda_trialRadiusMarks_iff_bottom (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev q₀ : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (σ : ℤ)
    (hlow : (i11Upper p D E)⁻¹ < i11Upper p E D / 2) (hpos : 0 < i11Upper p E D) :
    T18PDaTrialRadiusMarks p D E c ARev pRev q₀ Work σ ↔
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev (i11Upper p E D / 2),
        j + σ ∈ t18pdbGoodLevels p q₀ Work := by
  rw [← t18pda_marginalBound_iff, T18PDbMarginalBound,
    t18pda_profLevels_eq_bottom p D E c ARev pRev σ hlow hpos]
  constructor
  · intro h j hj
    exact h (show j + σ - σ ∈ _ by simpa using hj)
  · intro h J hJ
    simpa using h (J - σ) hJ

open Classical in
/-- **`S18PairPredecessorDataR` in normal form**: the same record without `Gprof` and
`htransport`, with `hlabCR` and `hlabLCV` asked at the minimal profile levels
`t18pdaProfLevels p D E c ARev pRev σ` (generated from the record's text: two lines removed, the
two density premises re-targeted). -/
inductive T18PDaDataMin (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      (badL : ℝ → ℝ → Set (Distribution p.d))
      (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ badL ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWS p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f (grid ε R e b) (((grid ε R e b).powersetCard m).filter fun Z => addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))) (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
      : T18PDaDataMin p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀

open Classical in
/-- The normal form gives the record (part (a) by `t18pda_htransport`). -/
theorem t18pda_dataR_of_min {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {AUp pUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ : ℝ}
    (X : T18PDaDataMin p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀) :
    S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ := by
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, badL, hbadL, hlabCR, hlabLCV⟩ := X
  exact S18PairPredecessorDataR.intro C hCdef hpt₁ hpt₂ hU₁ hU₂ B₀ hB₀ Lab nc J θ₀ H hθ₀ hH grid f hf U hUo hUb F M hF (t18pdaProfLevels p D E c ARev pRev σ) σ r k hk θ v₀ α κ hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb c₁ bl Arest H₀ hc₁ hCc hbl hArest εMax₀ hεMax₀ hεsmall hgrid hxy badL hbadL hlabCR hlabLCV (t18pda_htransport p D E c ARev pRev σ)

open Classical in
/-- Every record has a normal form: its `htransport` forces `t18pdaProfLevels … σ ⊆ Gprof`, and
`hlabCR`, `hlabLCV` pass to the smaller level set (`t18pda_scaleDensityAt_mono`). -/
theorem t18pda_min_of_dataR {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {AUp pUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ : ℝ}
    (X : S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀) :
    T18PDaDataMin p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ := by
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, Gprof, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, badL, hbadL, hlabCR, hlabLCV, htransport⟩ := X
  have hsub := (t18pda_htransport_iff p D E c ARev pRev Gprof σ).1 htransport
  exact T18PDaDataMin.intro C hCdef hpt₁ hpt₂ hU₁ hU₂ B₀ hB₀ Lab nc J θ₀ H hθ₀ hH grid f hf U hUo hUb F M hF σ r k hk θ v₀ α κ hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb c₁ bl Arest H₀ hc₁ hCc hbl hArest εMax₀ hεMax₀ hεsmall hgrid hxy badL hbadL
    (fun Sel hSel ε hε R hR hd => hlabCR Sel hSel ε hε R hR (t18pda_scaleDensityAt_mono hsub hd))
    (fun Sel hSel ε hε R hR hd => hlabLCV Sel hSel ε hε R hR (t18pda_scaleDensityAt_mono hsub hd))

/-- **Part (a) loses nothing at the minimal profile levels**: the record holds iff its normal form
does. -/
theorem t18pda_dataR_iff {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {AUp pUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ : ℝ} :
    S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ ↔
      T18PDaDataMin p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ :=
  ⟨t18pda_min_of_dataR, t18pda_dataR_of_min⟩

open Classical in
/-- **`S18PairPredecessorDataR` with parts (a) and (b) discharged**: T18-PDb's `t18pdb_dataR`
(`badL := t18pdbBadL … ∪ Ex`) with `Gprof := t18pdaProfLevels p D E c ARev pRev σ` and the field
`htransport` from `t18pda_htransport`. Binders are those of `t18pdb_dataR` minus `Gprof` and
`htransport`; `hlabCR`, `hlabLCV` are asked at the minimal profile levels. -/
theorem t18pda_dataR_ab (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ) (hpUp : 0 < pUp)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap ρ : ℝ) (hρ : 0 < ρ)
    (C : ℝ)
    (hCdef : C = i11Upper p D E)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ)
    (hB₀ : 0 ≤ B₀)
    (Lab : Type)
    [decLab : DecidableEq Lab]
    (nc : ℕ)
    (J : ℕ)
    (θ₀ : ℝ)
    (H : ℝ)
    (hθ₀ : 0 ≤ θ₀)
    (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ)
    (hf : ∀ i, Continuous (f i))
    (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j))
    (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
    (M : ℝ)
    (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    (σ : ℤ)
    (r : ℕ)
    (k : ℕ)
    (hk : 1 ≤ k)
    (θ : ℝ)
    (v₀ : ℝ)
    (α : ℝ)
    (κ : ℝ)
    (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀)
    (hv₀1 : v₀ ≤ 1)
    (hα0 : 0 < α)
    (hα1 : α < 1)
    (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (hθb : ∀ b, 0 ≤ θb b)
    (c₁ : ℝ)
    (bl : ℝ)
    (Arest : ℝ)
    (H₀ : ℝ)
    (hc₁ : 0 ≤ c₁)
    (hCc : c₁ < C)
    (hbl : 0 < bl)
    (hArest : 0 ≤ Arest)
    (εMax₀ : ℝ)
    (hεMax₀ : 0 < εMax₀)
    (hεle : εMax₀ ≤ t18pdbEps0 p D c Work G hpUp hwork hspan Lcap hρ)
    (Ex : ℝ → ℝ → Set (Distribution p.d))
    (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWS p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f (grid ε R e b) (((grid ε R e b).powersetCard m).filter fun Z => addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))) (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
    : S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ :=
  t18pdb_dataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ hpUp Work G hwork hspan Lcap ρ hρ C hCdef hpt₁ hpt₂ hU₁ hU₂ B₀ hB₀ Lab nc J θ₀ H hθ₀ hH grid f hf U hUo hUb F M hF (t18pdaProfLevels p D E c ARev pRev σ) σ r k hk θ v₀ α κ hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb c₁ bl Arest H₀ hc₁ hCc hbl hArest εMax₀ hεMax₀ hεle Ex hEx hεsmall hgrid hxy hlabCR hlabLCV (t18pda_htransport p D E c ARev pRev σ)

/-- **Lemma 13.28 at the trial radius from XR-F04's trial hypotheses**, at every centre `z`
(`capped_levels_transport_canonical` with one target box at `z` and marks `Work · z (j+σ)`). For
each threshold `b₂` of the range, centre `z`, capped good level `j` and trial `i`: trial copies of
the reverse capped event at centres `zc b₂ z j i` (radius `64^j`), Lemma 13.30's strict local
witness `Wfull` off the barrier/menu failures `B₁, B₂` (each `≤ pRev/8`), the Weyl transfer to the
fine witness `Wfine` off the coarse-oscillation failure `O'ᶜ` (`≤ 3pRev/8`), independence of the
fine witnesses (SV-12.16), restoration `Wfine ∩ O ⊆ M` off `Oᶜ` (`≤ q₀/(2n)`), and the restored
mark is a working event at `(z, j+σ)`; `n` trials with `(1 - 3pRev/8)^n ≤ q₀/2`. -/
theorem t18pda_trialRadiusMarks_of_trials (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (Work : Distribution p.d → Space p.d → ℤ → Prop) (σ : ℤ) {n : ℕ} (hn : 0 < n)
    (zc : ℝ → Space p.d → ℤ → Fin n → Space p.d)
    (B₁ B₂ Wfull Wfine O O' M : ℝ → Space p.d → ℤ → Fin n → Set (Distribution p.d))
    (hB₁ : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      i11Law p (B₁ b₂ z j i) ≤ ENNReal.ofReal (pRev / 8))
    (hB₂ : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      i11Law p (B₂ b₂ z j i) ≤ ENNReal.ofReal (pRev / 8))
    (h1330 : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      s18CappedEvent p E D c (zc b₂ z j i) ((64 : ℝ) ^ j) b₂ ARev ⊆
        Wfull b₂ z j i ∪ B₁ b₂ z j i ∪ B₂ b₂ z j i)
    (hO' : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      i11Law p (O' b₂ z j i)ᶜ ≤ ENNReal.ofReal (3 * pRev / 4 / 2))
    (hweyl : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      Wfull b₂ z j i ∩ O' b₂ z j i ⊆ Wfine b₂ z j i)
    (hmeas : ∀ b₂ z j i, MeasurableSet (Wfine b₂ z j i))
    (hind : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ProbabilityTheory.iIndepSet (Wfine b₂ z j) (i11Law p))
    (hO : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      i11Law p (O b₂ z j i)ᶜ ≤ ENNReal.ofReal (q₀ / (2 * n)))
    (hrestore : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      Wfine b₂ z j i ∩ O b₂ z j i ⊆ M b₂ z j i)
    (hMark : ∀ b₂, T18PDaRange p D E b₂ → ∀ z, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ i,
      M b₂ z j i ⊆ {h | Work h z (j + σ)})
    (htrials : (1 - 3 * pRev / 8) ^ n ≤ q₀ / 2) :
    T18PDaTrialRadiusMarks p D E c ARev pRev q₀ Work σ := by
  intro b₂ hb j hj z
  have hcard : ((({()} : Finset Unit).card : ℕ) : ℝ) = 1 := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hO2 : ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ b ∈ ({()} : Finset Unit), ∀ i,
      i11Law p (O b₂ z j i)ᶜ ≤
        ENNReal.ofReal (2 * q₀ / (({()} : Finset Unit).card : ℝ) / (4 * n)) := by
    intro j hj _ _ i
    have he : 2 * q₀ / (({()} : Finset Unit).card : ℝ) / (4 * n) = q₀ / (2 * n) := by
      rw [hcard]; field_simp; ring
    rw [he]
    exact hO b₂ hb z j hj i
  have htr2 : (1 - 3 * pRev / 8) ^ n ≤ 2 * q₀ / (({()} : Finset Unit).card : ℝ) / 4 := by
    rw [hcard]; linarith
  have key := capped_levels_transport_canonical p hD hE c (b₂ := b₂) hp hp1 σ
    ({()} : Finset Unit) (Finset.singleton_nonempty _) hn (ζ := 2 * q₀) (by positivity)
    (fun j _ i => zc b₂ z j i) (fun j _ i => B₁ b₂ z j i) (fun j _ i => B₂ b₂ z j i)
    (fun j _ i => Wfull b₂ z j i) (fun j _ i => Wfine b₂ z j i) (fun j _ i => O b₂ z j i)
    (fun j _ i => O' b₂ z j i) (fun j _ i => M b₂ z j i) (fun J _ => {h | Work h z J})
    (fun j hj _ _ i => hB₁ b₂ hb z j hj i) (fun j hj _ _ i => hB₂ b₂ hb z j hj i)
    (fun j hj _ _ i => h1330 b₂ hb z j hj i) (fun j hj _ _ i => hO' b₂ hb z j hj i)
    (fun j hj _ _ i => hweyl b₂ hb z j hj i) (fun j _ i => hmeas b₂ z j i)
    (fun j hj _ _ => hind b₂ hb z j hj) hO2 (fun j hj _ _ i => hrestore b₂ hb z j hj i)
    (fun j hj _ _ i => hMark b₂ hb z j hj i) htr2 j hj
  have hq : 2 * q₀ / 2 = q₀ := by ring
  simp only [mem_ofPred_eq, Finset.set_biUnion_singleton, hq] at key
  simpa [Set.compl_ofPred] using key

end PositiveQMetric

#print axioms PositiveQMetric.t18pda_htransport
#print axioms PositiveQMetric.t18pda_htransport_iff
#print axioms PositiveQMetric.t18pda_scaleDensityAt_mono
#print axioms PositiveQMetric.t18pda_restrict_density
#print axioms PositiveQMetric.t18pda_cappedWitness_mono
#print axioms PositiveQMetric.t18pda_cappedGoodLevels_antitone
#print axioms PositiveQMetric.t18pda_profLevels_eq_iUnion
#print axioms PositiveQMetric.t18pda_profLevels_eq_empty
#print axioms PositiveQMetric.t18pda_marginalBound_iff
#print axioms PositiveQMetric.t18pda_profLevels_eq_bottom
#print axioms PositiveQMetric.t18pda_trialRadiusMarks_iff_bottom
#print axioms PositiveQMetric.t18pda_dataR_of_min
#print axioms PositiveQMetric.t18pda_min_of_dataR
#print axioms PositiveQMetric.t18pda_dataR_iff
#print axioms PositiveQMetric.t18pda_dataR_ab
#print axioms PositiveQMetric.t18pda_trialRadiusMarks_of_trials
