import PositiveQMetric.S15.BridgedCappedConsumer
import PositiveQMetric.Prelim.E24DenseLabels
import PositiveQMetric.S15.BridgedSpanAssembly

/-!
# PR-SV-15 round 4: the shell density of Lemma 13.13 from a local Lemma 12.9

`I11UniformShellDensityInput` (all-point density of successful all-arm shells, uniformly over
canonical rules) from a **local** single-shell statement, through E-24's Lemma 2.9
(`e24_dense_label_concentration`: annular-local bad events of probability `≤ q₀` leave, outside
probability `Cc e^{-|J|}`, at least half of the window levels good near every point).

* `I11LocalShellInput`: Lemma 12.9 at every middle centre and small scale, uniformly over canonical
  rules — for every `q > 0` a coefficient `C` such that the all-arm property of the shell
  `cbox z (2·64^j) ⊂ obox z (32·64^j)` (connectors in the radius-one capped constraint) holds almost
  surely outside an event of probability `≤ q` that is measurable for the field on
  `ann(z, 64^j, 64(√d+1)·64^j)` modulo constants.
* `AllArmAnnulus.mono`: smaller hole, larger outer region, larger buffer.
* **`i11UniformShellDensity_of_local`**: `I11LocalShellInput p → I11UniformShellDensityInput p`
  (with `b = 64`, `R₀ = 64^{-2}`, `θ = 1/8`). A good shell about a nearby centre `z`
  (`|x - z|_∞ < 64^j/2`) contains a good shell about `x`.
* **`i11_cappedUniformOccupation_of_local`**, **`i11_cappedParentOccupation_of_local`**,
  **`i11_cappedToBuffered_of_local`**: hence the capped Lemma 13.13 at radius one and at every radius,
  and its consumer SV-18.6, from XFER-1 and the local Lemma 12.9 only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

variable {d : ℕ}

/-- The all-arm property is monotone: smaller hole, larger outer region, larger buffer. -/
theorem AllArmAnnulus.mono {X : Type*} [TopologicalSpace X] {D : ExtMetric X}
    {hole hole' outer outer' buffer buffer' K : Set X} {C : ℝ}
    (h : AllArmAnnulus D hole outer buffer K C) (hh : hole' ⊆ hole) (ho : outer ⊆ outer')
    (hb : buffer ⊆ buffer') : AllArmAnnulus D hole' outer' buffer' K C := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2, h3⟩ :=
    h P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK (hh hPa) (fun hx => hPb (ho hx)) (hh hQa)
      (fun hx => hQb (ho hx))
  exact ⟨u, hu, v, hv, γ, s, t, hγ, fun τ hτ => ⟨hb (hγK hτ).1, (hγK hτ).2⟩, h1, h2, h3⟩

theorem cbox_subset_cbox_of_near {x z : Space d} {r : ℝ} (hxz : cubicalRadius (x - z) < r / 2) :
    HigherDimLFPP.DGZ.cbox x r ⊆ HigherDimLFPP.DGZ.cbox z (2 * r) := by
  intro y hy i
  have h1 := abs_apply_le_cubicalRadius (x - z) i
  simp only [PiLp.sub_apply] at h1
  have h2 := hy i
  have h3 := abs_sub_le (y i) (x i) (z i)
  have h0 : 0 ≤ cubicalRadius (x - z) := norm_nonneg _
  linarith

theorem obox_subset_obox_of_near {x z : Space d} {r : ℝ} (hxz : cubicalRadius (x - z) < r / 2) :
    HigherDimLFPP.DGZ.obox z (32 * r) ⊆ HigherDimLFPP.DGZ.obox x (64 * r) := by
  intro y hy i
  have h1 := abs_apply_le_cubicalRadius (x - z) i
  simp only [PiLp.sub_apply] at h1
  have h2 := hy i
  have h3 := abs_sub_le (y i) (z i) (x i)
  have h4 : |z i - x i| = |x i - z i| := abs_sub_comm _ _
  have h0 : 0 ≤ cubicalRadius (x - z) := norm_nonneg _
  linarith

/-- The shell about `z` at scale `64^j` used by the local Lemma 12.9. -/
def zShell (A : ExtMetric (Space d)) (C : ℝ) (z : Space d) (j : ℤ) : Prop :=
  AllArmAnnulus A (HigherDimLFPP.DGZ.cbox z (2 * (64 : ℝ) ^ j))
    (HigherDimLFPP.DGZ.obox z (32 * (64 : ℝ) ^ j)) univ (cappedConstraint (0 : Space d) 1) C

/-- Middle centres and small scales. -/
def shellSite (z : Space d) (j : ℤ) : Prop :=
  3 / 4 ≤ cubicalRadius (z - 0) ∧ cubicalRadius (z - 0) ≤ 3 ∧ (64 : ℝ) ^ j ≤ 1 / 128

/-- **Lemma 12.9, local form, uniformly over canonical rules** (owner §12, PR-SV-12/11): for every
`q > 0` a coefficient `C ≥ 0` such that at every middle centre `z` and scale `64^j ≤ 1/128`, the
shell `zShell` succeeds almost surely outside an event of probability `≤ q` that is measurable
for the field on `ann(z, 64^j, 64(√d+1)·64^j)` modulo constants. -/
def I11LocalShellInput (p : Parameters) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
    ∀ (z : Space p.d) (j : ℤ), shellSite z j →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → zShell (i11Metric E' h) C z j

theorem sixtyfour_zpow_toNat {j : ℤ} (hj : j ≤ -2) :
    (1 / 4096 : ℝ) / 64 ^ (-j - 2).toNat = (64 : ℝ) ^ j := by
  have hkz : (((-j - 2).toNat : ℕ) : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
  have hpow : (64 : ℝ) ^ (-j - 2).toNat = (64 : ℝ) ^ (-j - 2) := by
    rw [← zpow_natCast, hkz]
  rw [hpow, zpow_sub₀ (by norm_num), zpow_neg]
  have h0 : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) _
  field_simp
  norm_num

open Classical in
/-- **The all-point shell density from the local Lemma 12.9** (via E-24's Lemma 2.9). -/
theorem i11UniformShellDensity_of_local {p : Parameters} (hL : I11LocalShellInput p) :
    I11UniformShellDensityInput p := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hd : 1 ≤ p.d := by omega
  have hs0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have hab : (1 : ℝ) < 64 * (Real.sqrt p.d + 1) := by nlinarith
  obtain ⟨q₀, hq₀, -, Cc, hCc, hconc⟩ := e24_dense_label_concentration hd one_pos hab
  obtain ⟨C, hC, hloc⟩ := hL q₀ hq₀
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  refine ⟨C, 64, 1 / 4096, 1 / 8, hC, by norm_num, by norm_num, by norm_num, by norm_num,
    fun q hq => ?_⟩
  refine ⟨max 4 ⌈2 * Real.log (8 * Cc / q)⌉₊, fun N hN E' hE' hE'pre => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNlog : 2 * Real.log (8 * Cc / q) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  set m : ℕ := (N + 1) / 2 with hm
  have hm2 : 2 ≤ m := by omega
  have h2m : 2 * m ≤ N + 1 := by omega
  have hNm : N ≤ 2 * m := by omega
  have h64 : (1 : ℝ) < 64 := by norm_num
  set ε : ℝ := (64 : ℝ) ^ (-(m : ℤ)) with hε
  have hεpos : 0 < ε := zpow_pos (by norm_num) _
  have hε64 : ε < 1 / 64 := by
    rw [hε, show (1 / 64 : ℝ) = (64 : ℝ) ^ (-(1 : ℤ)) by rw [zpow_neg, zpow_one]; norm_num]
    exact zpow_lt_zpow_right₀ h64 (by omega)
  have hWeq : HigherDimLQGMetric.scaleWin ε 1 = Icc (-(2 * (m : ℤ))) (-(m : ℤ)) := by
    ext j
    simp only [HigherDimLQGMetric.scaleWin, mem_Icc, mul_one, mem_ofPred_eq]
    have hε2 : ε ^ 2 = (64 : ℝ) ^ (-(2 * (m : ℤ))) := by
      rw [hε, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [hε2, hε, zpow_le_zpow_iff_right₀ h64, zpow_le_zpow_iff_right₀ h64]
  have hWcard : ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) = m + 1 := by
    rw [hWeq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    have : (-(m : ℤ) + 1 - -(2 * (m : ℤ))).toNat = m + 1 := by omega
    rw [this]
    push_cast
    ring
  -- the local failure events
  have hex : ∀ z j, shellSite z j → ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
      i11Law p F ≤ ENNReal.ofReal q₀ ∧
      ∀ᵐ h ∂(i11Law p), h ∉ F → zShell (i11Metric E' h) C z j :=
    fun z j hg => hloc E' hE' hE'pre z j hg
  choose! F hFm hFP hFae using hex
  set bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {h | shellSite z j ∧ (h ∈ F z j ∨ ¬ zShell (i11Metric E' h) C z j)} with hbad
  have hbadloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z (1 * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] E ∧ bad z j =ᵐ[i11Law p] E := by
    intro z j
    by_cases hg : shellSite z j
    · refine ⟨F z j, hFm z j hg, ?_⟩
      filter_upwards [hFae z j hg] with h hh
      show (h ∈ bad z j) = (h ∈ F z j)
      apply propext
      constructor
      · rintro ⟨-, hF | hns⟩
        · exact hF
        · by_contra hnF
          exact hns (hh hnF)
      · intro hF
        exact ⟨hg, Or.inl hF⟩
    · refine ⟨∅, MeasurableSpace.measurableSet_empty _, Filter.Eventually.of_forall fun h => ?_⟩
      show (h ∈ bad z j) = (h ∈ (∅ : Set (Distribution p.d)))
      apply propext
      exact ⟨fun hb => (hg hb.1).elim, fun hb => hb.elim⟩
  have hmarg : ∀ z, ∀ j ∈ HigherDimLQGMetric.scaleWin ε 1,
      i11Law p (bad z j) ≤ ENNReal.ofReal q₀ := by
    intro z j _
    by_cases hg : shellSite z j
    · have hnull : i11Law p {h | ¬ (h ∉ F z j → zShell (i11Metric E' h) C z j)} = 0 :=
        ae_iff.mp (hFae z j hg)
      calc i11Law p (bad z j)
          ≤ i11Law p (F z j ∪ {h | ¬ (h ∉ F z j → zShell (i11Metric E' h) C z j)}) := by
            refine measure_mono fun h hb => ?_
            rcases hb.2 with hF | hns
            · exact Or.inl hF
            · by_cases hF : h ∈ F z j
              · exact Or.inl hF
              · exact Or.inr fun himp => hns (himp hF)
        _ ≤ _ := measure_union_le _ _
        _ = i11Law p (F z j) := by rw [hnull, add_zero]
        _ ≤ _ := hFP z j hg
    · calc i11Law p (bad z j) ≤ i11Law p ∅ := measure_mono fun h hb => (hg hb.1).elim
        _ = 0 := measure_empty
        _ ≤ _ := bot_le
  have hJ4 : (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) <
      ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) := by
    rw [hWcard]; have : (0 : ℝ) < m + 1 := by positivity
    linarith
  have hmain := hconc (i11Law p) id hh bad hbadloc 1 one_pos ε hεpos hε64
    (HigherDimLQGMetric.scaleWin ε 1) subset_rfl hJ4 hmarg
  refine (measure_mono ?_).trans (hmain.trans ?_)
  · intro h hT
    show ¬ _
    intro hall
    apply hT
    intro x hx1 hx2
    have hxK : x ∈ cappedConstraint (0 : Space p.d) 1 := ⟨by linarith, by linarith⟩
    have hJ := hall x hxK
    have hinj : {j ∈ HigherDimLQGMetric.scaleWin ε 1 | ∃ z : Space p.d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ h ∉ bad z j}.ncard ≤
        ((Finset.range N).filter fun k => shellGood (i11Metric E' h) C 64 (1 / 4096) x k).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun j => (-j - 2).toNat) ?_ ?_ (Finset.finite_toSet _)
      · intro j hj
        obtain ⟨hjW, z, hz, hzb⟩ := hj
        rw [hWeq] at hjW
        obtain ⟨hj1, hj2⟩ := hjW
        have hj2' : j ≤ -2 := by omega
        have h64j : (64 : ℝ) ^ j ≤ 1 / 4096 := by
          calc (64 : ℝ) ^ j ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj2'
            _ = 1 / 4096 := by norm_num
        have hz0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
        have hzsite : shellSite z j := by
          have t1 := cubicalRadius_sub_le x z 0
          have t2 := cubicalRadius_sub_le z x 0
          have t3 := cubicalRadius_sub_comm z x
          refine ⟨by linarith, by linarith, by linarith⟩
        have hAz : zShell (i11Metric E' h) C z j := by
          by_contra hns
          exact hzb ⟨hzsite, Or.inr hns⟩
        simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
        refine ⟨by omega, ?_⟩
        unfold shellGood
        rw [sixtyfour_zpow_toNat hj2']
        exact decide_eq_true (AllArmAnnulus.mono hAz (cbox_subset_cbox_of_near hz)
          (obox_subset_obox_of_near hz) subset_rfl)
      · intro j₁ hj₁ j₂ hj₂ heq
        have hw1 := hj₁.1
        have hw2 := hj₂.1
        rw [hWeq] at hw1 hw2
        obtain ⟨-, b1⟩ := hw1
        obtain ⟨-, b2⟩ := hw2
        have e1 : (((-j₁ - 2).toNat : ℕ) : ℤ) = -j₁ - 2 := Int.toNat_of_nonneg (by omega)
        have e2 : (((-j₂ - 2).toNat : ℕ) : ℤ) = -j₂ - 2 := Int.toNat_of_nonneg (by omega)
        simp only at heq
        rw [heq] at e1
        omega
    have hJr : ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) ≤
        2 * ({j ∈ HigherDimLQGMetric.scaleWin ε 1 | ∃ z : Space p.d,
          cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ h ∉ bad z j}.ncard : ℝ) := by
      exact_mod_cast hJ
    have hinjr : ({j ∈ HigherDimLQGMetric.scaleWin ε 1 | ∃ z : Space p.d,
          cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ h ∉ bad z j}.ncard : ℝ) ≤
        (((Finset.range N).filter fun k =>
          shellGood (i11Metric E' h) C 64 (1 / 4096) x k).card : ℝ) := by
      exact_mod_cast hinj
    rw [hWcard] at hJr
    have hNr : (N : ℝ) ≤ 2 * m := by exact_mod_cast hNm
    linarith
  · apply ENNReal.ofReal_le_ofReal
    rw [hWcard]
    have hNr : (N : ℝ) ≤ 2 * m := by exact_mod_cast hNm
    have hlogle : Real.log (8 * Cc / q) ≤ (m : ℝ) + 1 := by linarith
    have hpos : 0 < 8 * Cc / q := by positivity
    calc Cc * Real.exp (-((m : ℝ) + 1)) ≤ Cc * Real.exp (-Real.log (8 * Cc / q)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCc.le
      _ = q / 8 := by
          rw [Real.exp_neg, Real.exp_log hpos]
          field_simp

/-- **Lemma 13.13 at radius one for capped parents, uniformly over canonical rules, from the local
Lemma 12.9** (and XFER-1). -/
theorem i11_cappedUniformOccupation_of_local {p : Parameters} (H : XferS11Inputs p)
    (hL : I11LocalShellInput p) : I11CappedUniformOccupationInput p :=
  i11_cappedUniformOccupation H (i11UniformShellDensity_of_local hL)

/-- **Lemma 13.13 at every radius for parents of length `≤ A_H s_R(0)`, from the local Lemma 12.9**
(IF-11's dilation with the cap). -/
theorem i11_cappedParentOccupation_of_local {p : Parameters} (H : XferS11Inputs p)
    (hL : I11LocalShellInput p) {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    {AH : ℝ} (hAH : 0 ≤ AH) : I11CappedParentOccupationInput p E c AH :=
  i11_cappedParentOccupation H (i11UniformShellDensity_of_local hL) hc hAH

/-- **SV-18.6 (capped witness → buffered witness) for canonical rules, from the local
Lemma 12.9** (the only consumer of the occupation input). -/
theorem i11_cappedToBuffered_of_local {p : Parameters} (H : XferS11Inputs p)
    (hL : I11LocalShellInput p) {E D : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {C₀ AH qCap : ℝ} (hAH : 0 < AH) (hq : 0 < qCap) :
    S18CappedToBufferedInput (i11Law p) (i11Metric E) (i11Metric D)
      (fun R ω => i11RawUnit p c R 0 ω) C₀ AH qCap :=
  i11_cappedToBuffered_of_xfer H (i11UniformShellDensity_of_local hL) hc hAH hq

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.AllArmAnnulus.mono
#print axioms PositiveQMetric.S15.sixtyfour_zpow_toNat
#print axioms PositiveQMetric.S15.i11UniformShellDensity_of_local
#print axioms PositiveQMetric.S15.i11_cappedUniformOccupation_of_local
#print axioms PositiveQMetric.S15.i11_cappedParentOccupation_of_local
#print axioms PositiveQMetric.S15.i11_cappedToBuffered_of_local
