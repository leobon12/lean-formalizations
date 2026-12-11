import PositiveQMetric.S08.GeodAttachGeom
import PositiveQMetric.S15.BridgedCappedTransport
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# T08-GA (2/4): the vertex-shell density at every window and at every radius

* `S08GALocalVertexShellInput p`: Lemma 12.9 in PR-SV-15's local form (`S15.I11LocalShellInput`)
  with the shell `S15.zShell` replaced by the vertex shell `S08GAVertexShell … 1 z j` (Lemma 12.9's
  all-arm success and Proposition 11.2's attachment to a dyadic vertex, both retained in the
  limit). Proved in `GeodAttachLocal` from the transfer bundle and the standard capped input.
* `t08ga_density`: E-24's Lemma 2.9 (all-point form) on the window `s08gaWin 1 M`: outside
  probability `≤ Cc e^{-M}` every point of `K_{0,1}` sees vertex shells at no fewer than half of
  the `M` window scales, uniformly over canonical PreStrong rules.
* `t08ga_goodAll`: summing over `M ≥ M₀`, outside probability `≤ ζ/2` the access conclusion
  `S08GAAccess · C 1 M` holds at radius one for **every** window `M ≥ M₀` (with `t08ga_access`).
* `t08ga_goodR`: the same at every radius `R > 0` for a rule with a rescaling profile
  (`t08ga_access_dilate` and IF-11's transport by `s19NormalizedDilation`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {p : Parameters}

/-- **Lemma 12.9 with Proposition 11.2's attachment, local form, radius one** (vertex shells):
for every `q > 0` a coefficient `C ≥ 0` such that at every middle centre `z` and scale
`64^j ≤ 1/128`, the vertex shell succeeds almost surely outside an event of probability `≤ q`
measurable for the field on `ann(z, 64^j, 64(√d+1)·64^j)` modulo constants, for every canonical
PreStrong rule. -/
def S08GALocalVertexShellInput (p : Parameters) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
    ∀ (z : Space p.d) (j : ℤ), s08gaSite 1 z j →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → S08GAVertexShell (i11Metric E' h) C 1 z j

theorem t08ga_continuous_val_of_mbb {d : ℕ} (M : LSCMetric (Space d))
    (h : MetricBallsBoundedInput M.toExtMetric) : Continuous M.toExtMetric.val := by
  refine LSCMetric.continuous_val_of_bounded_balls M fun x => ?_
  refine (h x 1 ENNReal.one_lt_top).subset fun y hy => ?_
  show M.toExtMetric (x, y) ≤ 1
  rw [M.toExtMetric.comm]
  exact hy

theorem t08ga_top_one (M : ℕ) : s08gaTop 1 M = -(M : ℤ) - 2 := by
  unfold s08gaTop
  rw [Int.log_one_right]
  ring

theorem t08ga_win_ncard (R : ℝ) (M : ℕ) : (s08gaWin R M).ncard = M := by
  unfold s08gaWin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun i i' h => by
    have h' : s08gaTop R M - (i : ℤ) = s08gaTop R M - (i' : ℤ) := h
    omega), Finset.card_range]

/-! ### The density at radius one -/

open Classical in
/-- **The vertex-shell density on the window `s08gaWin 1 M`** (E-24's Lemma 2.9, all-point form),
uniformly over canonical PreStrong rules. -/
theorem t08ga_density (hL : S08GALocalVertexShellInput p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Cc : ℝ, 0 < Cc ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
      ∀ M : ℕ, 2 ≤ M → i11Law p {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) 1,
        M ≤ 2 * {j ∈ s08gaWin 1 M | ∃ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell (i11Metric E' h) C 1 z j)}.ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(M : ℝ))) := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hd : 1 ≤ p.d := by omega
  have hs0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have hab : (1 : ℝ) < 64 * (Real.sqrt p.d + 1) := by nlinarith
  obtain ⟨q₀, hq₀, -, Cc, hCc, hconc⟩ := e24_dense_label_concentration hd one_pos hab
  obtain ⟨C, hC, hloc⟩ := hL q₀ hq₀
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  refine ⟨C, hC, Cc, hCc, fun E' hE' hE'pre M hM => ?_⟩
  set m : ℕ := M + 2 with hm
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
  have hJsub : s08gaWin 1 M ⊆ HigherDimLQGMetric.scaleWin ε 1 := by
    intro j hj
    simp only [s08gaWin, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [hWeq, t08ga_top_one]
    constructor <;> omega
  have hJcard : (s08gaWin 1 M).ncard = M := t08ga_win_ncard 1 M
  -- the local failure events
  have hex : ∀ z j, s08gaSite 1 z j → ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
      i11Law p F ≤ ENNReal.ofReal q₀ ∧
      ∀ᵐ h ∂(i11Law p), h ∉ F → S08GAVertexShell (i11Metric E' h) C 1 z j :=
    fun z j hg => hloc E' hE' hE'pre z j hg
  choose! F hFm hFP hFae using hex
  set bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {h | s08gaSite 1 z j ∧ (h ∈ F z j ∨ ¬ S08GAVertexShell (i11Metric E' h) C 1 z j)} with hbad
  have hbadloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z (1 * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] E ∧ bad z j =ᵐ[i11Law p] E := by
    intro z j
    by_cases hg : s08gaSite 1 z j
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
  have hmarg : ∀ z, ∀ j ∈ s08gaWin 1 M, i11Law p (bad z j) ≤ ENNReal.ofReal q₀ := by
    intro z j _
    by_cases hg : s08gaSite 1 z j
    · have hnull : i11Law p {h | ¬ (h ∉ F z j →
          S08GAVertexShell (i11Metric E' h) C 1 z j)} = 0 := ae_iff.mp (hFae z j hg)
      calc i11Law p (bad z j)
          ≤ i11Law p (F z j ∪ {h | ¬ (h ∉ F z j →
              S08GAVertexShell (i11Metric E' h) C 1 z j)}) := by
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
      ((s08gaWin 1 M).ncard : ℝ) := by
    rw [hWcard, hJcard, hm]
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    push_cast
    linarith
  have hmain := hconc (i11Law p) id hh bad hbadloc 1 one_pos ε hεpos hε64 (s08gaWin 1 M) hJsub
    hJ4 hmarg
  rw [hJcard] at hmain
  refine (measure_mono ?_).trans hmain
  intro h hT
  show ¬ _
  intro hall
  apply hT
  intro x hx
  have hJ := hall x hx
  refine hJ.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_
    ((Finset.finite_toSet _).subset fun j hj => hj.1)))
  rintro j ⟨hj, z, hz, hzb⟩
  refine ⟨hj, z, hz, fun hsite => ?_⟩
  by_contra hns
  exact hzb ⟨hsite, Or.inr hns⟩

/-! ### Every window at once -/

theorem t08ga_exp_neg_one_lt : Real.exp (-1) < 1 / 2 := by
  have h := Real.add_one_lt_exp (x := 1) one_ne_zero
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num
  linarith

/-- **The access conclusion at radius one for every window `M ≥ M₀`**, outside probability
`≤ ζ/2`, uniformly over canonical PreStrong rules. -/
theorem t08ga_goodAll (H : XferS11InputsA p) (hL : S08GALocalVertexShellInput p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℝ, 0 < ζ → ∃ M₀ : ℕ, 4 ≤ M₀ ∧
      ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
        i11Law p {h | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric E' h) C 1 M} ≤
          ENNReal.ofReal (ζ / 2) := by
  obtain ⟨C, hC, Cc, hCc, hdens⟩ := t08ga_density hL
  refine ⟨C, hC, fun ζ hζ => ?_⟩
  set M₀ : ℕ := max 4 ⌈Real.log (4 * Cc / ζ)⌉₊ with hM₀
  have hM₀4 : 4 ≤ M₀ := le_max_left _ _
  have hM₀log : Real.log (4 * Cc / ζ) ≤ M₀ :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨M₀, hM₀4, fun E' hE' hE'pre => ?_⟩
  have hcont : ∀ᵐ h ∂(i11Law p), Continuous (i11Metric E' h).val := by
    filter_upwards [I13CanonicalBoundedBallsInput_holdsA H E' hE'] with h hh
    exact t08ga_continuous_val_of_mbb (E' h) hh
  set B : ℕ → Set (Distribution p.d) := fun n => {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) 1,
      M₀ + n ≤ 2 * {j ∈ s08gaWin 1 (M₀ + n) | ∃ z : Space p.d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell (i11Metric E' h) C 1 z j)}.ncard} with hB
  have hBle : ∀ n, i11Law p (B n) ≤ ENNReal.ofReal (Cc * Real.exp (-(M₀ : ℝ)) *
      Real.exp (-1) ^ n) := by
    intro n
    refine (hdens E' hE' hE'pre (M₀ + n) (by omega)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1) < 1 := by have := t08ga_exp_neg_one_lt; linarith
  have hsum : Summable fun n : ℕ => Cc * Real.exp (-(M₀ : ℝ)) * Real.exp (-1) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htsum : ∑' n : ℕ, Cc * Real.exp (-(M₀ : ℝ)) * Real.exp (-1) ^ n ≤ ζ / 2 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have h2 : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      have := t08ga_exp_neg_one_lt
      linarith
    have h3 : Cc * Real.exp (-(M₀ : ℝ)) ≤ ζ / 4 := by
      have hpos : 0 < 4 * Cc / ζ := by positivity
      have h4 : Real.exp (-(M₀ : ℝ)) ≤ Real.exp (-Real.log (4 * Cc / ζ)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg (Real.log _), Real.exp_log hpos] at h4
      calc Cc * Real.exp (-(M₀ : ℝ)) ≤ Cc * (4 * Cc / ζ)⁻¹ :=
            mul_le_mul_of_nonneg_left h4 hCc.le
        _ = ζ / 4 := by field_simp
    have h5 : 0 ≤ Cc * Real.exp (-(M₀ : ℝ)) := by positivity
    calc Cc * Real.exp (-(M₀ : ℝ)) * (1 - Real.exp (-1))⁻¹ ≤ Cc * Real.exp (-(M₀ : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left h2 h5
      _ ≤ ζ / 4 * 2 := by linarith
      _ = ζ / 2 := by ring
  have hsub : {h | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric E' h) C 1 M} ⊆
      {h | ¬ Continuous (i11Metric E' h).val} ∪ ⋃ n, B n := by
    intro h hh
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_not] at hnot
    obtain ⟨hc, hgood⟩ := hnot
    apply hh
    intro M hM
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
    have hn := hgood n
    simp only [hB, mem_ofPred_eq, not_not] at hn
    exact t08ga_access' hc hC one_pos (by omega) hn
  calc i11Law p {h | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric E' h) C 1 M}
      ≤ i11Law p ({h | ¬ Continuous (i11Metric E' h).val} ∪ ⋃ n, B n) := measure_mono hsub
    _ ≤ i11Law p {h | ¬ Continuous (i11Metric E' h).val} + i11Law p (⋃ n, B n) :=
        measure_union_le _ _
    _ ≤ 0 + ∑' n, i11Law p (B n) := add_le_add (le_of_eq (ae_iff.1 hcont)) (measure_iUnion_le _)
    _ ≤ 0 + ∑' n : ℕ, ENNReal.ofReal (Cc * Real.exp (-(M₀ : ℝ)) * Real.exp (-1) ^ n) := by
        gcongr with n
        exact hBle n
    _ = ENNReal.ofReal (∑' n : ℕ, Cc * Real.exp (-(M₀ : ℝ)) * Real.exp (-1) ^ n) := by
        rw [zero_add, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    _ ≤ ENNReal.ofReal (ζ / 2) := ENNReal.ofReal_le_ofReal htsum

/-! ### Every radius -/

/-- **The access conclusion at every radius**, for a rule with a rescaling profile: outside
probability `≤ ζ/2`, for every window `M ≥ M₀` (constants independent of the radius). -/
theorem t08ga_goodR (H : XferS11InputsA p) (hL : S08GALocalVertexShellInput p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℝ, 0 < ζ → ∃ M₀ : ℕ, 4 ≤ M₀ ∧
      ∀ (D : Rule p) (cD : ℝ → ℝ), I11RescalingProfile p D cD → ∀ R : ℝ, 0 < R →
        i11Law p {h | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric D h) C R M} ≤
          ENNReal.ofReal (ζ / 2) := by
  obtain ⟨C, hC, hall⟩ := t08ga_goodAll H hL
  refine ⟨C, hC, fun ζ hζ => ?_⟩
  obtain ⟨M₀, hM₀, hunif⟩ := hall ζ hζ
  refine ⟨M₀, hM₀, fun D cD hcD R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, hE'p, hid⟩ := hcD R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric D h) C R M}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric E' g) C 1 M}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        intro M hM
        have hl : 0 < cD R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) :=
          mul_pos hcR (Real.exp_pos _)
        refine t08ga_access_dilate (i11Metric D h)
          (i11Metric E' (s19NormalizedDilation p R h)) hR hl (fun x y => ?_) (hgood M hM)
        change D h (R • x, R • y) = _ * E' (s19NormalizedDilation p R h) (x, y)
        rw [hh x y, ← mul_assoc, ← ENNReal.ofReal_mul hcR.le]
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric E' g) C 1 M} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric E' g) C 1 M} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal (ζ / 2) := hunif E' hE'c hE'p

end PositiveQMetric

#print axioms PositiveQMetric.t08ga_density
#print axioms PositiveQMetric.t08ga_goodAll
#print axioms PositiveQMetric.t08ga_goodR
