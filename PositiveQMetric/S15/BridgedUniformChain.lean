import PositiveQMetric.S15.BridgedCoreSpan
import PositiveQMetric.S15.BridgedSpanAssembly

/-!
# Lemma 13.14 per chain with a cap that is uniform over chains

SV-15.15's chain density (`capped_envelope_chain_density`) chooses its envelope cap `b` inside the
proof. S18's span constant `AH = e^{b+a} - 1` must be fixed before radii and centres are quantified.
The cap depends only on the core-moment bound (`exists_exponential_tail_cap`), so it can be fixed
uniformly:

* `capped_envelope_chain_density_of_cap`: SV-15.15's chain density with the cap `b` and the cap
  property as hypotheses (same proof);
* `exists_uniform_log_core_cap`: one cap for every core with a given moment bound;
* `capped_envelope_chain_density_intrinsic_of_cap`, **`constrained_lemma_13_14_chain_of_cap`**:
  the intrinsic-core chain density and the per-chain Lemma 13.14 on constrained geodesics with
  that cap, so the span constant `e^{b+a} - 1` is the same for every chain whose retained cores
  share the moment bound `Mt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- The closed annulus `cbox x R \ obox x r`, the working set of an annular core. -/
def annulusBox (x : Space d) (r R : ℝ) : Set (Space d) :=
  HigherDimLFPP.DGZ.cbox x R ∩ (HigherDimLFPP.DGZ.obox x r)ᶜ

theorem isCompact_annulusBox (x : Space d) (r R : ℝ) : IsCompact (annulusBox x r R) :=
  (HigherDimLQGMetric.DGZ.isCompact_cbox x R).inter_right
    (HigherDimLFPP.DGZ.isOpen_obox x r).isClosed_compl

/-- **Lemma 13.14, one shell, constrained geodesic, annular intrinsic core.** The arms of the
recurrence never enter the open inner box, so the core lives on the closed annulus
`annulusBox x r R = cbox x R \\ obox x r` (the paper's annular connectors); its local σ-fields
are then annular, as Lemma 2.3's block inequality requires. -/
theorem constrained_core_shell_ann {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {Kg U : Set (Space d)} (hUK : U ⊆ Kg) (x : Space d) {r R ε sU Y : ℝ} (hrR : r ≤ R)
    (hε : 0 ≤ ε) (hsU : 0 < sU) (hY : 0 ≤ Y)
    (hKU : annulusBox x r R ∩ Kg ⊆ U)
    (hcore : localCoreExcess (localRho A U) (annulusBox x r R ∩ Kg)
      (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R) ε sU ≤ ENNReal.ofReal Y)
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic A Kg P L) (hPK : MapsTo P (Icc 0 L) Kg)
    (hstart : P 0 ∉ HigherDimLFPP.DGZ.obox x R) (hend : P L ∉ HigherDimLFPP.DGZ.obox x R) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
      ε * (visitSpan P L (HigherDimLFPP.DGZ.cbox x R) -
        visitSpan P L (HigherDimLFPP.DGZ.cbox x r)) + sU * Y := by
  classical
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR
  have hcl : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R) (HigherDimLFPP.DGZ.isClosed_cbox x R)
  have hsYnn : 0 ≤ sU * Y := mul_nonneg hsU.le hY
  by_cases hin : (visitTimes P L (HigherDimLFPP.DGZ.cbox x r)).Nonempty
  · have hout : (visitTimes P L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
      hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
    obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
    obtain ⟨s, t, hs, ht, hst, hspanIn, hinIn⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
    -- arms inside the working box
    obtain ⟨a', ha', hPa', hafter⟩ := exists_last_exit hambient
      (HigherDimLFPP.DGZ.isOpen_obox x R) hs.1 hstart
    obtain ⟨b', hb', hPb', hbefore⟩ := exists_first_exit hambient
      (HigherDimLFPP.DGZ.isOpen_obox x R) ht.1 hend
    have hL0 : 0 ≤ L := hP.1
    have hsL : s ≤ L := hs.1.2
    have hobr : HigherDimLFPP.DGZ.obox x r ⊆ HigherDimLFPP.DGZ.obox x R :=
      fun z hz i => (hz i).trans_le hrR
    have hnotin : ∀ τ ∈ Icc 0 L, (τ < s ∨ t < τ) → P τ ∉ HigherDimLFPP.DGZ.cbox x r := by
      intro τ hτ hτst hPτ
      have h1 := hinIn τ ⟨hτ, hPτ⟩
      rcases hτst with h | h <;> linarith [h1.1, h1.2]
    have hcompl : IsClosed (HigherDimLFPP.DGZ.obox x r)ᶜ :=
      (HigherDimLFPP.DGZ.isOpen_obox x r).isClosed_compl
    have hcs : (HigherDimLFPP.DGZ.cbox x r)ᶜ ⊆ (HigherDimLFPP.DGZ.obox x r)ᶜ :=
      compl_subset_compl.mpr (HigherDimLFPP.DGZ.obox_subset_cbox x r)
    have harm1 : MapsTo P (Icc a' s) (annulusBox x r R ∩ Kg) := by
      intro τ hτ
      have hτL : τ ∈ Icc 0 L := ⟨ha'.1.trans hτ.1, hτ.2.trans hsL⟩
      refine ⟨⟨?_, ?_⟩, hPK hτL⟩
      · rcases eq_or_lt_of_le hτ.1 with hτa | hτa
        · rw [← hτa]
          rcases eq_or_lt_of_le ha'.2 with has | has
          · rw [has]; exact hnest hs.2
          · have hcw : ContinuousWithinAt P (Ioc a' s) a' :=
              (hambient a' ⟨ha'.1, has.le.trans hsL⟩).mono
                (fun z hz => ⟨ha'.1.trans hz.1.le, hz.2.trans hsL⟩)
            have hmem : a' ∈ closure (Ioc a' s) := by
              rw [closure_Ioc has.ne]; exact left_mem_Icc.mpr has.le
            have h1 := hcw.mem_closure_image hmem
            have h2 : P '' Ioc a' s ⊆ HigherDimLFPP.DGZ.obox x R := by
              rintro _ ⟨z, hz, rfl⟩; exact hafter z hz
            exact hcl (closure_mono h2 h1)
        · exact HigherDimLFPP.DGZ.obox_subset_cbox x R (hafter τ ⟨hτa, hτ.2⟩)
      · rcases eq_or_lt_of_le hτ.2 with hτs | hτs
        · rw [hτs]
          rcases eq_or_lt_of_le ha'.2 with has | has
          · rw [← has]; exact fun h => hPa' (hobr h)
          · have hcw : ContinuousWithinAt P (Ico a' s) s :=
              (hambient s ⟨ha'.1.trans has.le, hsL⟩).mono
                (fun z hz => ⟨ha'.1.trans hz.1, hz.2.le.trans hsL⟩)
            have hmem : s ∈ closure (Ico a' s) := by
              rw [closure_Ico has.ne]; exact right_mem_Icc.mpr has.le
            have h1 := hcw.mem_closure_image hmem
            have h2 : P '' Ico a' s ⊆ (HigherDimLFPP.DGZ.obox x r)ᶜ := by
              rintro _ ⟨z, hz, rfl⟩
              exact hcs (hnotin z ⟨ha'.1.trans hz.1, hz.2.le.trans hsL⟩ (Or.inl hz.2))
            exact closure_minimal h2 hcompl h1
        · exact hcs (hnotin τ hτL (Or.inl hτs))
    have harm2 : MapsTo P (Icc t b') (annulusBox x r R ∩ Kg) := by
      intro τ hτ
      have hτL : τ ∈ Icc 0 L := ⟨ht.1.1.trans hτ.1, hτ.2.trans hb'.2⟩
      refine ⟨⟨?_, ?_⟩, hPK hτL⟩
      · rcases eq_or_lt_of_le hτ.2 with hτb | hτb
        · rw [hτb]
          rcases eq_or_lt_of_le hb'.1 with htb | htb
          · rw [← htb]; exact hnest ht.2
          · have hcw : ContinuousWithinAt P (Ico t b') b' :=
              (hambient b' ⟨ht.1.1.trans htb.le, hb'.2⟩).mono
                (fun z hz => ⟨ht.1.1.trans hz.1, hz.2.le.trans hb'.2⟩)
            have hmem : b' ∈ closure (Ico t b') := by
              rw [closure_Ico htb.ne]; exact right_mem_Icc.mpr htb.le
            have h1 := hcw.mem_closure_image hmem
            have h2 : P '' Ico t b' ⊆ HigherDimLFPP.DGZ.obox x R := by
              rintro _ ⟨z, hz, rfl⟩; exact hbefore z hz
            exact hcl (closure_mono h2 h1)
        · exact HigherDimLFPP.DGZ.obox_subset_cbox x R (hbefore τ ⟨hτ.1, hτb⟩)
      · rcases eq_or_lt_of_le hτ.1 with hτt | hτt
        · rw [← hτt]
          rcases eq_or_lt_of_le hb'.1 with htb | htb
          · rw [htb]; exact fun h => hPb' (hobr h)
          · have hcw : ContinuousWithinAt P (Ioc t b') t :=
              (hambient t ⟨ht.1.1, htb.le.trans hb'.2⟩).mono
                (fun z hz => ⟨ht.1.1.trans hz.1.le, hz.2.trans hb'.2⟩)
            have hmem : t ∈ closure (Ioc t b') := by
              rw [closure_Ioc htb.ne]; exact left_mem_Icc.mpr htb.le
            have h1 := hcw.mem_closure_image hmem
            have h2 : P '' Ioc t b' ⊆ (HigherDimLFPP.DGZ.obox x r)ᶜ := by
              rintro _ ⟨z, hz, rfl⟩
              exact hcs (hnotin z ⟨ht.1.1.trans hz.1.le, hz.2.trans hb'.2⟩ (Or.inr hz.1))
            exact closure_minimal h2 hcompl h1
        · exact hcs (hnotin τ hτL (Or.inr hτt))
    -- the outer window contains both arms
    have haa' : a ≤ a' := (hlastOut a' ⟨⟨ha'.1, ha'.2.trans hsL⟩,
      (harm1 (left_mem_Icc.mpr ha'.2)).1.1⟩).1
    have hb'b : b' ≤ b := (hlastOut b' ⟨⟨ht.1.1.trans hb'.1, hb'.2⟩,
      (harm2 (right_mem_Icc.mpr hb'.1)).1.1⟩).2
    -- the reversed incoming arm and the outgoing arm
    let A₁ : ℝ → Space d := fun τ => P (a' + s - τ)
    have hmaps : MapsTo (fun τ => a' + s - τ) (Icc a' s) (Icc 0 L) := by
      intro τ hτ
      constructor <;> linarith [ha'.1, hτ.1, hτ.2]
    have hmaps' : MapsTo (fun τ => a' + s - τ) (Icc a' s) (Icc a' s) := by
      intro τ hτ
      constructor <;> linarith [hτ.1, hτ.2]
    have hA₁ : A.IsCurve A₁ a' s := ⟨ha'.2, hP.2.comp (by fun_prop) hmaps⟩
    have hsub₂ : Icc t b' ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 hb'.2
    have hA₂ : A.IsCurve P t b' := ⟨hb'.1, hP.2.mono hsub₂⟩
    have hlenA₁ : A.len A₁ a' s = A.len P a' s := A.len_reverse P ha'.2
    have hlen1 : A.len P a' s = ENNReal.ofReal (s - a') := hspd a' s ha'.1 ha'.2 hsL
    have hlen2 : A.len P t b' = ENNReal.ofReal (b' - t) := hspd t b' ht.1.1 hb'.1 hb'.2
    have hf₁ : A.len A₁ a' s < ∞ := by rw [hlenA₁, hlen1]; exact ENNReal.ofReal_lt_top
    have hf₂ : A.len P t b' < ∞ := by rw [hlen2]; exact ENNReal.ofReal_lt_top
    have hK₁ : MapsTo A₁ (Icc a' s) (annulusBox x r R ∩ Kg) := fun τ hτ => harm1 (hmaps' hτ)
    have hs₁ : A₁ a' ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [A₁] using hs.2
    have ho₁ : A₁ s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [A₁] using hPa'
    have hshort := shortcut_of_localCoreExcess A hval hKU (ε := ε) hsU hA₁ hA₂ hf₁ hf₂ hK₁ harm2 hs₁ ho₁
      ht.2 hPb'
    -- lower bound for the left side
    have hlow : ENNReal.ofReal (t - s) ≤ ⨅ (τ : Icc a' s) (τ' : Icc t b'),
        internalEDist (A.pt '' U) (A.pt (A₁ τ)) (A.pt (P τ')) := by
      refine le_iInf fun τ => le_iInf fun τ' => ?_
      have hσ := hmaps' τ.2
      have hle := elapsed_le_internalEDist hUK hgeo (hmaps τ.2).1
        (show a' + s - (τ : ℝ) ≤ τ' by linarith [hσ.2, τ'.2.1, hst])
        (hsub₂ τ'.2).2 (hKU (harm1 hσ)) (hKU (harm2 τ'.2))
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle
      linarith [hσ.2, τ'.2.1]
    have hrhs : ENNReal.ofReal ε * (A.len A₁ a' s + A.len P t b') +
        ENNReal.ofReal sU * localCoreExcess (localRho A U) (annulusBox x r R ∩ Kg)
          (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R) ε sU ≤
        ENNReal.ofReal (ε * ((s - a') + (b' - t)) + sU * Y) := by
      rw [hlenA₁, hlen1, hlen2, ← ENNReal.ofReal_add (sub_nonneg.mpr ha'.2)
        (sub_nonneg.mpr hb'.1), ← ENNReal.ofReal_mul hε]
      calc _ ≤ ENNReal.ofReal (ε * ((s - a') + (b' - t))) + ENNReal.ofReal sU * ENNReal.ofReal Y :=
            add_le_add le_rfl (mul_le_mul_right hcore _)
        _ = _ := by
            rw [← ENNReal.ofReal_mul hsU.le, ← ENNReal.ofReal_add
              (mul_nonneg hε (by linarith [ha'.2, hb'.1])) hsYnn]
    have hreal : t - s ≤ ε * ((s - a') + (b' - t)) + sU * Y :=
      (ENNReal.ofReal_le_ofReal_iff (by nlinarith [ha'.2, hb'.1])).mp
        ((hlow.trans hshort).trans hrhs)
    rw [hspanIn, hspanOut]
    have harms : (s - a') + (b' - t) ≤ (b - a) - (t - s) := by linarith
    nlinarith
  · simp only [visitSpan, ite_eq_right hin, sub_zero]
    exact add_nonneg (mul_nonneg hε (visitSpan_nonneg P L _)) hsYnn

/-- SV-15.15's chain density with an explicit envelope cap (same proof as
`capped_envelope_chain_density`). -/
theorem capped_envelope_chain_density_of_cap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    (A Y R : ℕ → Ω → ℝ)
    (hA : ∀ k, Measurable (A k)) (hY : ∀ k, Measurable (Y k))
    (hR : ∀ k, Measurable (R k))
    (hA0 : ∀ k ω, 0 ≤ A k ω) (hY0 : ∀ k ω, 0 ≤ Y k ω)
    (hR0 : ∀ k ω, 0 < R k ω)
    (hrec : ∀ ω k, A (k + 1) ω ≤
      Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω)
    (hYlocal : ∀ k, Measurable[localSigma k] (Y (k + 1)))
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    {b : ℝ} (hb : 0 ≤ b)
    (hcap : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Y k ω)) - b) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A 0 ω))) ∂μ ≤ Cinit) :
    ∀ n : ℕ,
      μ {ω | δ * n < (((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ≤
        Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  let B (k : ℕ) (ω : Ω) := Real.log (1 + A k ω)
  let V (k : ℕ) (ω : Ω) := max (Real.log (R k ω) + Real.log 2) 0
  let W (k : ℕ) (ω : Ω) := max (Real.log (2 * (1 + Y k ω)) - b) 0
  have hBm (k : ℕ) : Measurable (B k) := by dsimp [B]; fun_prop
  have hVm (k : ℕ) : Measurable (V k) := by dsimp [V]; fun_prop
  have hWm (k : ℕ) : Measurable (W k) := by dsimp [W]; fun_prop
  have hqueue (ω : Ω) (k : ℕ) : max (B (k + 1) ω - b) 0 ≤
      V (k + 1) ω + W (k + 1) ω + max (max (B k ω - b) 0 - a) 0 := by
    simpa only [B, V, W, add_comm] using
      log_envelope_queue (hA0 (k + 1) ω) (hA0 k ω) (hY0 (k + 1) ω)
        (hR0 (k + 1) ω) hb (hrec ω k)
  have hinitial : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * max (B 0 ω - b) 0)) ∂μ ≤ Cinit := by
    apply le_trans (lintegral_mono _) hinit
    intro ω
    have hBpos : 0 ≤ B 0 ω := Real.log_nonneg (by linarith [hA0 0 ω])
    have hBmax : max (B 0 ω - b) 0 ≤ B 0 ω := max_le (by linarith) hBpos
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by dsimp [B] at *; linarith))
  intro n
  have hVsum : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, V (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (κV * n)) := by
    simpa only [Finset.card_range] using
      colored_block_exponential_sum_bound localSigma hSigma (Finset.range n) hℓ color hp
        (hblock (Finset.range n)) (fun k => V (k + 1))
        (fun k _ => (hVlocal k).max measurable_const) (fun k _ => hgauss k)
  have hWsum : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (3 * ∑ k ∈ Finset.range n, W (k + 1) ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (1 * n)) := by
    simpa only [Finset.card_range, mul_one] using
      colored_block_exponential_sum_bound localSigma hSigma (Finset.range n) hℓ color hp
        (hblock (Finset.range n)) (fun k => W (k + 1))
        (fun k _ => by dsimp [W]; fun_prop)
        (fun k _ => by simpa only [W, mul_one] using hcap (k + 1))
  have htail := queue_density_tail_three B V W (δ := δ) ha hBm hVm hWm hqueue n hinitial hVsum hWsum
  have heq : (fun ω => ((Finset.range n).filter
      (fun k => b + a < B (k + 1) ω)).card) =
      (fun ω => ((Finset.range n).filter
        (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card) := by
    funext ω
    congr 1
    apply Finset.filter_congr
    intro k hk
    dsimp [B]
    rw [Real.lt_log_iff_exp_lt (by linarith [hA0 (k + 1) ω])]
    constructor <;> intro h <;> linarith
  have heq' (ω : Ω) := congrFun heq ω
  simp_rw [heq'] at htail
  exact htail

/-- **A uniform core cap.** The cap of `exists_log_core_tail_cap` depends only on `t`, `K` and the
`(t+1)`-th moment bound `M`, so one cap serves every core with that moment bound. -/
theorem exists_uniform_log_core_cap {t K : ℝ} (ht : 0 ≤ t) (hK : 0 < K) {M : ℝ≥0∞} (hM : M < ∞) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ (t + 1) ∂μ ≤ M →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * max (Real.log (2 * (1 + Z ω)) - b) 0)) ∂μ ≤
        ENNReal.ofReal (Real.exp K) := by
  let Mexp : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (t + 1) * (2 : ℝ≥0∞) ^ t * (1 + M)
  have hMexp : Mexp ≠ ∞ := by dsimp [Mexp]; finiteness
  obtain ⟨b, hb, hcap⟩ := exists_exponential_tail_cap ENNReal.toReal_nonneg hK
    (M := Mexp.toReal)
  refine ⟨b, hb, fun μ _ Z hZ hZ0 hZM => ?_⟩
  have hcore : ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((t + 1) * Real.log (2 * (1 + Z ω)))) ∂μ ≤ Mexp := by
    simpa only [add_sub_cancel_right] using
      log_core_exponential_moment hZ.aemeasurable (ae_of_all μ hZ0) (by linarith) hZM
  apply (posPart_tail_exponential_moment (by fun_prop) ht hb hcore).trans
  have hcap' := ENNReal.ofReal_le_ofReal hcap
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hMexp] at hcap'
  exact hcap'

/-- SV-15.15 with intrinsic local cores and an explicit uniform cap. -/
theorem capped_envelope_chain_density_intrinsic_of_cap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (D : Ω → ExtMetric (Space d)) (ξ ε : ℝ) (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hc : ∀ k, 0 < c k) (K U hole outer : ℕ → Set (Space d))
    (hK : ∀ k, IsCompact (K k)) (hhole : ∀ k, IsClosed (hole k)) (houter : ∀ k, IsOpen (outer k))
    (F : ℕ → Ω → S) (hF : ∀ k, Measurable[localSigma k] (F k))
    (hloc : ∀ k, ∀ᵐ ω ∂μ, ∀ x ∈ K k, ∀ y ∈ K k,
      ev (F k ω) x y = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) * localRho (D ω) (U k) x y)
    (Yret : ℕ → Ω → ℝ≥0∞)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, localCoreExcess (localRho (D ω) (U k)) (K k) (hole k) (outer k) ε
      (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω)
    {Mt : ℝ≥0∞} (hretM : ∀ k, ∫⁻ ω, Yret k ω ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt)
    {b : ℝ} (hb : 0 ≤ b)
    (hbcap : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))))
    (R : ℕ → Ω → ℝ) (hR : ∀ k, Measurable (R k)) (hR0 : ∀ k ω, 0 < R k ω)
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    (A₀ : Ω → ℝ) (hA₀ : Measurable A₀) (hA₀0 : ∀ ω, 0 ≤ A₀ ω) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂μ ≤ Cinit) :
    ∃ Y A : ℕ → Ω → ℝ,
      (∀ k ω, 0 ≤ Y k ω) ∧ (∀ k ω, 0 ≤ A k ω) ∧
      (∀ k, Measurable[localSigma k] (Y (k + 1))) ∧
      (∀ k, ∀ᵐ ω ∂μ, ENNReal.ofReal (Y (k + 1) ω) =
        localCoreExcess (localRho (D ω) (U k)) (K k) (hole k) (outer k) ε
          (c k * Real.exp (ξ * avg k ω)) ∨ Yret k ω = ∞) ∧
      A 0 = A₀ ∧ (∀ ω k, A (k + 1) ω = Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω) ∧
      ∀ n : ℕ,
        μ {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ≤
          Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
            ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  choose Yh hYhm hYheq using fun k => exists_local_core_version μ localSigma k (hSigma k)
    ev hev D (avg k) ξ (hK k) (hhole k) (houter k) ε (c k) (hc k) (F k) (hF k) (hloc k)
  let Y : ℕ → Ω → ℝ := fun j ω => if j = 0 then 0 else (Yh (j - 1) ω).toReal
  have hYs : ∀ k, Y (k + 1) = fun ω => (Yh k ω).toReal := fun k => by
    funext ω; simp [Y]
  let A : ℕ → Ω → ℝ := fun k => Nat.rec A₀ (fun k Ak ω => Y (k + 1) ω +
    Real.exp (-a) * R (k + 1) ω * Ak ω) k
  have hA0 : A 0 = A₀ := rfl
  have hAs : ∀ ω k, A (k + 1) ω = Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω :=
    fun ω k => rfl
  have hYloc : ∀ k, Measurable[localSigma k] (Y (k + 1)) := fun k => by
    rw [hYs k]; exact (hYhm k).ennreal_toReal
  have hYm : ∀ k, Measurable (Y k) := by
    intro k
    rcases k with _ | k
    · change Measurable fun ω => if (0 : ℕ) = 0 then (0 : ℝ) else _
      simp
    · exact (hYloc k).mono (hSigma k) le_rfl
  have hY0 : ∀ k ω, 0 ≤ Y k ω := by
    intro k ω; simp only [Y]; split_ifs <;> simp
  have hAm : ∀ k, Measurable (A k) := by
    intro k
    induction k with
    | zero => exact hA₀
    | succ k ih =>
        change Measurable fun ω => Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω
        exact (hYm (k + 1)).add ((measurable_const.mul (hR (k + 1))).mul ih)
  have hAnn : ∀ k ω, 0 ≤ A k ω := by
    intro k ω
    induction k with
    | zero => exact hA₀0 ω
    | succ k ih =>
        rw [hAs]
        exact add_nonneg (hY0 _ _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (hR0 _ _).le) ih)
  have hmomk : ∀ k, ∫⁻ ω, (ENNReal.ofReal |Y k ω|) ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt := by
    intro k
    have hu : 0 < p * (ℓ : ℝ) * 3 + 1 := by positivity
    rcases k with _ | k
    · have hz : (fun ω => (ENNReal.ofReal |Y 0 ω|) ^ (p * (ℓ : ℝ) * 3 + 1)) = fun _ => 0 := by
        funext ω
        simp only [Y, ite_eq_left rfl, abs_zero, ENNReal.ofReal_zero]
        exact ENNReal.zero_rpow_of_pos hu
      rw [hz, lintegral_zero]; exact bot_le
    · refine (lintegral_mono_ae ?_).trans (hretM k)
      filter_upwards [hYheq k, hdom k] with ω heq hd
      rw [hYs k]
      simp only [abs_of_nonneg ENNReal.toReal_nonneg]
      refine ENNReal.rpow_le_rpow ?_ hu.le
      exact ENNReal.ofReal_toReal_le.trans (heq ▸ hd)
  have hcapY : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
      (p * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Y k ω)) - b) 0)) ∂μ ≤
        ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))) :=
    fun k => hbcap (Y k) (hYm k) (hY0 k) (hmomk k)
  have hbound := capped_envelope_chain_density_of_cap (δ := δ) (Cinit := Cinit)
    localSigma hSigma hℓ color hp ha
    hblock A Y R hAm hYm hR hAnn hY0 hR0 (fun ω k => (hAs ω k).le) hYloc hVlocal hb hcapY
    hgauss hinit
  refine ⟨Y, A, hY0, hAnn, hYloc, fun k => ?_, hA0, hAs, hbound⟩
  filter_upwards [hYheq k, hdom k] with ω heq hd
  by_cases htop : Yret k ω = ∞
  · exact Or.inr htop
  · left
    rw [hYs k]
    simp only
    rw [ENNReal.ofReal_toReal (heq ▸ ne_top_of_le_ne_top htop hd), heq]

open Classical in
/-- **Lemma 13.14 on one shell chain with an explicit envelope cap `b`** (so `AH = e^{b+a} - 1`
can be fixed uniformly over chains with uniform core moments).
For the nested boxes `cbox x ρ_k` about a fixed centre, with S15's intrinsic local cores, outside
probability `C e^{-c n}` at most `δ n` of the first `n` shells fail the span envelope
`span(cbox x ρ_{k+1}) ≤ (e^{b+a} - 1) v_{k+1}` for **every** admissible constrained geodesic.
The hypotheses are exactly those of `capped_envelope_chain_density_intrinsic` (owners: Lemma 2.3
`hblock`; §12 local Borel rule `F, hloc`; (13.1) retained cores `Yret` and their moments
§10/SV-13.2; Gaussian unit ratios `R, hgauss` §2/F-0; initial envelope `A₀`), the geometry of
the chain, and the unit relations `u_k ≤ v_{k+1}`, `v_k ≤ v_{k+1} R_{k+1}`. -/
theorem constrained_lemma_13_14_chain_of_cap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (D : Ω → ExtMetric (Space d)) (hval : ∀ᵐ ω ∂μ, Continuous (D ω).val)
    (ξ ε : ℝ) (hε : 0 ≤ ε) (hqa : ε / (1 + ε) ≤ Real.exp (-a))
    (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (x : Space d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k)
    (Kg : Set (Space d)) (hKg : IsClosed Kg) (U : ℕ → Set (Space d)) (hUK : ∀ k, U k ⊆ Kg)
    (hKU : ∀ k, annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k)
    (F : ℕ → Ω → S) (hF : ∀ k, Measurable[localSigma k] (F k))
    (hloc : ∀ k, ∀ᵐ ω ∂μ, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg,
      ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg,
        ev (F k ω) y z = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) * localRho (D ω) (U k) y z)
    (Yret : ℕ → Ω → ℝ≥0∞) (hYretm : ∀ k, AEMeasurable (Yret k) μ)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, localCoreExcess (localRho (D ω) (U k))
      (annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg) (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω)
    (hret1 : ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂μ ≤ M)
    {Mt : ℝ≥0∞} (hretM : ∀ k, ∫⁻ ω, Yret k ω ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt)
    {b : ℝ} (hb : 0 ≤ b)
    (hbcap : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ (p * (ℓ : ℝ) * 3 + 1) ∂μ ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ))))
    (R : ℕ → Ω → ℝ) (hR : ∀ k, Measurable (R k)) (hR0 : ∀ k ω, 0 < R k ω)
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    (A₀ : Ω → ℝ) (hA₀ : Measurable A₀) (hA₀0 : ∀ ω, 0 ≤ A₀ ω) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂μ ≤ Cinit)
    (v : ℕ → Ω → ℝ) (hv0 : ∀ k ω, 0 ≤ v k ω)
    (hvu : ∀ k ω, c k * Real.exp (ξ * avg k ω) ≤ v (k + 1) ω)
    (hvR : ∀ k ω, v k ω ≤ v (k + 1) ω * R (k + 1) ω) :
    ∀ n : ℕ,
      μ {ω | δ * n < (((Finset.range n).filter (fun k => ¬ ∀ (P : ℝ → Space d) (L : ℝ),
          ChainAdmissible (D ω) Kg x ρ (v 0 ω * A₀ ω) P L →
          visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} ≤
        Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  obtain ⟨Y, A, hY0, hAnn, -, hYeq, hA0, hAs, hbound⟩ :=
    capped_envelope_chain_density_intrinsic_of_cap (δ := δ) (Cinit := Cinit) localSigma hSigma hℓ
      color hp ha hblock ev hev D ξ ε avg c hc
      (fun k => annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg) U (fun k => HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (fun k => HigherDimLFPP.DGZ.obox x (ρ k))
      (fun k => (isCompact_annulusBox x (ρ (k + 1)) (ρ k)).inter_right hKg)
      (fun k => HigherDimLFPP.DGZ.isClosed_cbox x (ρ (k + 1)))
      (fun k => HigherDimLFPP.DGZ.isOpen_obox x (ρ k)) F hF hloc Yret hdom hretM hb hbcap R hR hR0
      hVlocal hgauss A₀ hA₀ hA₀0 hinit
  intro n
  -- the retained cores are a.s. finite, so the cores are a.s. the `ofReal` of `Y`
  have hfin : ∀ k, ∀ᵐ ω ∂μ, Yret k ω < ∞ := by
    intro k
    obtain ⟨M, hM, hMb⟩ := hret1
    refine ae_lt_top' (hYretm k) (ne_top_of_le_ne_top hM.ne ?_)
    simpa using hMb k
  set good : Ω → Prop := fun ω => Continuous (D ω).val ∧ ∀ k, ENNReal.ofReal (Y (k + 1) ω) =
      localCoreExcess (localRho (D ω) (U k)) (annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (c k * Real.exp (ξ * avg k ω)) with hgooddef
  have hgoodω : ∀ᵐ ω ∂μ, good ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ k, ENNReal.ofReal (Y (k + 1) ω) =
        localCoreExcess (localRho (D ω) (U k)) (annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
          (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
          (c k * Real.exp (ξ * avg k ω)) := by
      rw [ae_all_iff]
      intro k
      filter_upwards [hYeq k, hfin k] with ω h1 h2
      exact h1.resolve_right h2.ne
    filter_upwards [hval, hall] with ω h1 h2
    exact ⟨h1, h2⟩
  have hsub : {ω | δ * n < (((Finset.range n).filter (fun k => ¬ ∀ (P : ℝ → Space d) (L : ℝ),
          ChainAdmissible (D ω) Kg x ρ (v 0 ω * A₀ ω) P L →
          visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} ⊆
      {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ∪ {ω | ¬ good ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_cases hg : good ω
    · left
      rw [Set.mem_ofPred_eq]
      refine lt_of_lt_of_le hω ?_
      have hfilt : ((Finset.range n).filter (fun k => ¬ ∀ (P : ℝ → Space d) (L : ℝ),
          ChainAdmissible (D ω) Kg x ρ (v 0 ω * A₀ ω) P L →
          visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))) ⊆
          (Finset.range n).filter (fun k => Real.exp (b + a) - 1 < A (k + 1) ω) := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        by_contra hA
        push Not at hA
        apply hk.2
        intro P L hadm
        obtain ⟨hP, hamb, hspd, hgeo, hend, htop, hPK⟩ := hadm
        have hrec : ∀ j, visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (j + 1))) ≤
            Real.exp (-a) * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) +
              c j * Real.exp (ξ * avg j ω) * Y (j + 1) ω := by
          intro j
          have hu : 0 < c j * Real.exp (ξ * avg j ω) := mul_pos (hc j) (Real.exp_pos _)
          have h1 := constrained_core_shell_ann hg.1 (hUK j) x (hρ j) hε hu (hY0 (j + 1) ω)
            (hKU j) (hg.2 j).ge hP hamb hspd hgeo hPK (hend j).1 (hend j).2
          have h2 := affine_of_shortcut hε h1
          have hTs0 : 0 ≤ visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) := visitSpan_nonneg P L _
          have hq0 : 0 ≤ ε / (1 + ε) := div_nonneg hε (by linarith)
          have h3 : (1 - ε / (1 + ε)) * (c j * Real.exp (ξ * avg j ω) * Y (j + 1) ω) ≤
              c j * Real.exp (ξ * avg j ω) * Y (j + 1) ω := by
            nlinarith [mul_nonneg hu.le (hY0 (j + 1) ω)]
          have h4 : ε / (1 + ε) * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) ≤
              Real.exp (-a) * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) :=
            mul_le_mul_of_nonneg_right hqa hTs0
          linarith
        have h0 : visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ 0)) ≤ v 0 ω * A 0 ω := by
          rw [hA0]; exact htop
        have hspan := span_le_unit_mul_envelope
          (T := fun j => visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)))
          (u := fun j => c j * Real.exp (ξ * avg j ω)) (v := fun j => v j ω)
          (Y := fun j => Y j ω) (A := fun j => A j ω) (R := fun j => R j ω) (q := Real.exp (-a))
          (Real.exp_pos _).le hrec (fun j => hY0 j ω) (fun j => hvu j ω) (fun j => hvR j ω)
          (fun j => hAs ω j) (fun j => hAnn j ω) h0 (k + 1)
        exact hspan.trans (mul_le_mul_of_nonneg_left hA (hv0 _ _))
      exact_mod_cast Finset.card_le_card hfilt
    · exact Or.inr hg
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ = μ {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} := by
        rw [show μ {ω | ¬ good ω} = 0 from ae_iff.mp hgoodω, add_zero]
    _ ≤ _ := hbound n

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.capped_envelope_chain_density_of_cap
#print axioms PositiveQMetric.S15.exists_uniform_log_core_cap
#print axioms PositiveQMetric.S15.capped_envelope_chain_density_intrinsic_of_cap
#print axioms PositiveQMetric.S15.constrained_core_shell_ann
#print axioms PositiveQMetric.S15.constrained_lemma_13_14_chain_of_cap
