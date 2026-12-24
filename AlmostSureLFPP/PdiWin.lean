import AlmostSureLFPP.PdiDet
import AlmostSureLFPP.SkelB4
import AlmostSureLFPP.MnwMain
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.NerNrm
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.StpMain
import AlmostSureLFPP.ExpMedian

/-!
# Step D3, `d = 2`, part 4: the good events

* `windows`: from the package at all depths, contact at a quarter of the levels of `[m/2, m]` around `0` and `e₁`, off probability `C 2^{-m}` (MANY).
* `events`: for `h ∗ ϱ_ε` with `T_ε/m_ε → D(h)` in probability: off probability `ζ` all windows between `m₀(ζ)` and `v/2` are good at once, and all `D`-curves have partners with a constant factor and errors `2^{-v/100}` (B6), `v = log₂(1/ε)`.
Hypotheses: B1 (field model), B3, B6, B6r.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open HigherDimLFPP (e₁)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pdi

theorem zero_mem_mesh (m : ℕ) : (0 : Space 2) ∈ mesh 2 m ∩ cbox 0 1 := ⟨⟨0, fun i => by simp⟩, fun i => by simp⟩

theorem e₁_mem_mesh (m : ℕ) : e₁ 2 ∈ mesh 2 m ∩ cbox 0 1 := by
  have h2 : (0 : ℝ) < 2 ^ (m : ℝ) := Real.rpow_pos_of_pos two_pos _
  refine ⟨⟨fun i => if (i : ℕ) = 0 then 100 * 2 ^ m else 0, fun i => ?_⟩, fun i => ?_⟩
  · simp only [e₁]
    split_ifs
    · rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; push_cast; field_simp
    · simp
  · simp only [e₁, PiLp.zero_apply, sub_zero]; split_ifs <;> norm_num

/-- **many good levels around `0` and `e₁`** -/
theorem windows (hF : StB1F 2) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ Λ : ℝ, 0 < ψ → 1 ≤ Λ → ∃ v₀ C Λ' : ℝ, 1 ≤ v₀ ∧ 0 < C ∧ 0 ≤ Λ' ∧ ∀ (q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsLQGMetric ψ q D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none → ∀ (o : Option (Mollifier 2)) (ρ₀ : ℝ) (a : Scale → ℝ) (v p : ℝ), p ≤ p₀ → W.Fam o ψ a D ρ₀ Λ p v →
      ∀ m : ℕ, v₀ * vk ρ₀ + m ≤ v → P {ω | ¬ ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), Win (W.T o ψ a v ω) Λ' z m} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(m : ℝ))) := by
  classical
  have hM : StMANY 2 := many_of (Mnw.main 2) hF fun hd => absurd hd (by norm_num)
  obtain ⟨p₀, hp₀, hM⟩ := hM le_rfl none (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num)
  refine ⟨p₀, hp₀, fun ψ Λ hψ hΛ => ?_⟩
  obtain ⟨B, b, -, -, hM⟩ := hM ψ hψ
  obtain ⟨v₀, C, hv₀, hC, hM⟩ := hM (.pkg Λ) hΛ
  refine ⟨v₀, C, Λ * Real.exp b, hv₀, hC, by positivity, ?_⟩
  intro q D hD Ω _ P _ W hW o ρ₀ a v p hp hFam m hm
  have h4 := four_le_vk ρ₀
  let J : Finset ℕ := Finset.Icc (m / 2) m
  have hJc : (m : ℝ) / 2 ≤ J.card := by
    have : m ≤ 2 * J.card := by change m ≤ 2 * (Finset.Icc (m / 2) m).card; rw [Nat.card_Icc]; omega
    have : (m : ℝ) ≤ 2 * J.card := by exact_mod_cast this
    linarith
  have h := hM q D hD P W hW o ρ₀ hFam.adm a hFam.nrm v 1 m J le_rfl (fun j hj => by
    have hj1 : j ≤ m := (Finset.mem_Icc.1 hj).2
    have hj2 : (j : ℝ) ≤ m := by exact_mod_cast hj1
    have hj3 : v₀ * vk ρ₀ ≤ v - j := by linarith
    refine ⟨hj1, hj3, ?_⟩
    have h5 := hFam.pkg (v - j) ⟨le_trans (by nlinarith) hj3, by linarith [j.cast_nonneg (α := ℝ)]⟩
    exact le_trans h5 (ENNReal.ofReal_le_ofReal hp)) (by linarith)
  refine (measure_mono fun ω hω => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal (by simp)))
  by_contra hno
  refine hω fun z hz => ?_
  have hzm : z ∈ mesh 2 m ∩ cbox 0 1 := by
    rcases hz with rfl | rfl
    · exact zero_mem_mesh m
    · exact e₁_mem_mesh m
  have h6 : (({j | j ∈ J ∧ ¬ ((Tst.pkg Λ).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℕ) : ℝ) ≤ 1 / 2 * J.card := not_lt.1 fun hlt => hno ⟨z, hzm, hlt⟩
  set Bd := J.filter fun j => ¬ ((Tst.pkg Λ).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j with hBd
  set S := J.filter fun j => ((Tst.pkg Λ).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j with hS
  have h7 : {j | j ∈ J ∧ ¬ ((Tst.pkg Λ).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard = Bd.card := by
    rw [← ncard_coe_finset, hBd, Finset.coe_filter]
  rw [h7] at h6
  have h8 : S.card + Bd.card = J.card := Finset.card_filter_add_card_filter_not _
  have h8' : (S.card : ℝ) + Bd.card = J.card := by exact_mod_cast h8
  refine ⟨S, ?_, fun j hj => ?_⟩
  · have : (m : ℝ) ≤ 4 * S.card := by linarith
    exact_mod_cast this
  · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hj3 := Finset.mem_Icc.1 hj1
    exact ⟨by omega, hj3.2, (Stp.of_at hFam.nrm hj2).2.1⟩

theorem tendsto_dpt : Tendsto dpt Assembly.smallScales atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [Exp.eventually_scale_lt (Real.rpow_pos_of_pos two_pos (-K))] with ε hε
  have h1 := (Real.logb_le_iff_le_rpow one_lt_two ε.2).2 hε.le
  rw [dpt]; linarith

/-- the normalized cutoff metric -/
def TT (ψ : ℝ) (ϱ : Mollifier 2) (m : Scale → ℝ) (ε : Scale) (g : Distribution 2) : ExtMetric (Space 2) := pathMet ψ (nfld ψ (m ε) (mollifiedField ϱ ε g))

theorem fam (h3 : StB3 2) : ∃ p₃ : ℝ, 0 < p₃ ∧ ∀ p : ℝ, 0 < p → p ≤ p₃ → ∀ {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)}, 0 < ψ → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2}
    (hh : IsNormalizedLGF h P) (ϱ : Mollifier 2) {m : Scale → ℝ}, (∀ ε, 0 < m ε) → ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) →
      ∃ ρ₁ Λ : ℝ, 1 ≤ Λ ∧ ∀ v, (World.field h hh).Fam (some ϱ) ψ m D ρ₁ Λ p v := by
  obtain ⟨p₃, hp₃, -, h3⟩ := h3 le_rfl none
  refine ⟨p₃, hp₃, ?_⟩
  intro p hp hpp ψ q D hψ hD Ω _ P _ h hh ϱ m hm H
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 ϱ.1.hasCompactSupport.isCompact.isBounded
  let W : World (d := 2) P := .field h hh
  have ho : W.Adm (some ϱ) R := hR
  obtain ⟨f, hf⟩ := Dir.main_g 2 le_rfl none
  obtain ⟨V₀, hV₀, hV⟩ := Ner.main_b 2 le_rfl ψ q D hD P W (some ϱ) R ho m hm H
  obtain ⟨ρ₁, hρ, hvk⟩ : ∃ ρ₁, R ≤ ρ₁ ∧ V₀ ≤ vk ρ₁ := by
    refine ⟨max R ((2 : ℝ) ^ V₀), le_max_left _ _, ?_⟩
    have h1 : (0 : ℝ) < (2 : ℝ) ^ V₀ := Real.rpow_pos_of_pos two_pos _
    have h2 : (2 : ℝ) ^ V₀ ≤ max (max R ((2 : ℝ) ^ V₀)) 0 := (le_max_right _ _).trans (le_max_left _ _)
    rw [vk, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    linarith
  have hnr : NrmOn m (vk ρ₁) := fun V => by
    obtain ⟨C, hC, h⟩ := hV V
    exact ⟨C, hC, fun v hv => h v ⟨hvk.trans hv.1, hv.2⟩⟩
  obtain ⟨Λ, hΛ, hF⟩ := h3 ψ q D hD f hf.dir p 1 hp hpp le_rfl P W rfl (some ϱ) ρ₁ (ho.mono hρ) m hm hnr
    fun v hv => near_of (Dir.main 2) (Slf.main_law 2) (Ner.main_a 2) le_rfl hf hψ hD P W rfl (ho.mono hρ) hm H hv
  exact ⟨ρ₁, Λ, hΛ, hF⟩

/-- **the good events** -/
theorem events (h1 : StB1F 2) (h3 : StB3 2) (h6 : StB6 2) (h6r : StB6r 2) {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) (ϱ : Mollifier 2) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω))) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧ ∀ ζ : ℝ, 0 < ζ → ∃ m₀ : ℕ, ∀ᶠ ε in Assembly.smallScales,
      P {ω | ¬ ((∀ k : ℕ, m₀ ≤ k → 2 * (k : ℝ) ≤ dpt ε → ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), Win (TT ψ ϱ m ε (h ω)) C z k) ∧ AllPart (D (h ω)).toExtMetric (TT ψ ϱ m ε (h ω)) 2 1 C₀ ((2 : ℝ) ^ (-(dpt ε / 100))))} ≤ ENNReal.ofReal ζ := by
  obtain ⟨p₁, hp₁, h1⟩ := windows h1
  obtain ⟨p₃, hp₃, h3⟩ := fam h3
  obtain ⟨p₆, hp₆, h6⟩ := b6b_of h6 h6r le_rfl none
  have hp : 0 < min p₃ (min p₁ p₆) := lt_min hp₃ (lt_min hp₁ hp₆)
  obtain ⟨ρ₁, Λ, hΛ, hF⟩ := h3 _ hp (min_le_left _ _) hψ hD hh ϱ hm H
  obtain ⟨v₀, C, Λ', hv₀, hC, hΛ', h1⟩ := h1 ψ Λ hψ hΛ
  obtain ⟨C₀, γ, hC₀, hγ, h6⟩ := h6 ψ q D hD Λ hΛ
  obtain ⟨C', v₁, m₁, hC', -, h6⟩ := h6 2 1 (by norm_num) one_pos
  have h1 := h1 q D hD P (World.field h hh) rfl (some ϱ) ρ₁ m
  have h6 := h6 P (World.field h hh) rfl (some ϱ) ρ₁ m
  have hT : ∀ ε ω, (World.field h hh).T (some ϱ) ψ m (dpt ε) ω = TT ψ ϱ m ε (h ω) := fun ε ω => by
    change pathMet ψ (nfld ψ (m (dep (dpt ε))) (mollifiedField ϱ (dep (dpt ε)) (h ω))) = _
    rw [dep_dpt]; rfl
  refine ⟨Λ', C₀, hΛ', by linarith, fun ζ hζ => ?_⟩
  have hgeo : Tendsto (fun k : ℕ => 2 * (C * (2 : ℝ) ^ (-(k : ℝ)))) atTop (𝓝 (2 * (C * 0))) :=
    ((((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).const_mul C).const_mul 2
  rw [mul_zero, mul_zero] at hgeo
  obtain ⟨m₀, hm₀⟩ := (hgeo.eventually (gt_mem_nhds (half_pos hζ))).exists
  refine ⟨m₀, ?_⟩
  have hfl : Tendsto (fun ε => ⌊dpt ε / 8⌋₊) Assembly.smallScales atTop := tendsto_nat_floor_atTop.comp (tendsto_dpt.atTop_div_const (by norm_num))
  have hpa : Tendsto (fun ε => C' * (2 : ℝ) ^ (-(γ * (⌊dpt ε / 8⌋₊ : ℝ)))) Assembly.smallScales (𝓝 (C' * 0)) :=
    ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.comp hfl).const_mul_atTop hγ))).const_mul C'
  rw [mul_zero] at hpa
  filter_upwards [tendsto_dpt.eventually_ge_atTop (max 200 (max (2 * (v₀ * vk ρ₁)) (v₁ * vk ρ₁))), hfl.eventually_ge_atTop m₁, hpa.eventually (gt_mem_nhds (half_pos hζ))] with ε e1 e2 e3
  set v := dpt ε with hv
  have v1 : 200 ≤ v := (le_max_left _ _).trans e1
  have v2 : 2 * (v₀ * vk ρ₁) ≤ v := ((le_max_left _ _).trans (le_max_right _ _)).trans e1
  have v3 : v₁ * vk ρ₁ ≤ v := ((le_max_right _ _).trans (le_max_right _ _)).trans e1
  have f1 := Nat.floor_le (show 0 ≤ v / 8 by linarith)
  have f2 := Nat.lt_floor_add_one (v / 8)
  -- the part of B6
  let A : Set Ω := {ω | ¬ AllPart (D (h ω)).toExtMetric (TT ψ ϱ m ε (h ω)) 2 1 C₀ ((2 : ℝ) ^ (-(v / 100)))}
  have hA : P A ≤ ENNReal.ofReal (ζ / 2) := by
    have h7 := (h6 v ((hF v).mono (by linarith) le_rfl ((min_le_right _ _).trans (min_le_right _ _)) le_rfl) v3 ⌊v / 8⌋₊ e2 (by linarith)).1
    have h8 : A ⊆ {ω | ¬ AllPart ((World.field h hh).M D ω) ((World.field h hh).T (some ϱ) ψ m v ω) 2 1 C₀ ((2 : ℝ) ^ (-((⌊v / 8⌋₊ : ℝ) / 8)))} := fun ω hω h' => by
      rw [hv, hT ε ω] at h'
      have h9 : ¬ AllPart (D (h ω)).toExtMetric (TT ψ ϱ m ε (h ω)) 2 1 C₀ ((2 : ℝ) ^ (-(v / 100))) := hω
      exact h9 fun Q s t hQ hl => (h' Q s t hQ hl).mono (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) le_rfl
    exact (measure_mono h8).trans (h7.trans (ENNReal.ofReal_le_ofReal e3.le))
  -- the windows
  let E : ℕ → Set Ω := fun k => {ω | 2 * ((m₀ + k : ℕ) : ℝ) ≤ v ∧ ¬ ∀ z ∈ ({0, e₁ 2} : Set (Space 2)), Win (TT ψ ϱ m ε (h ω)) Λ' z (m₀ + k)}
  have hE : ∀ k, P (E k) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(m₀ : ℝ))) * 2⁻¹ ^ k := fun k => by
    by_cases hk : 2 * ((m₀ + k : ℕ) : ℝ) ≤ v
    · refine (measure_mono fun ω hω => ?_).trans ((h1 v _ ((min_le_right _ _).trans (min_le_left _ _)) (hF v) (m₀ + k) (by linarith)).trans (le_of_eq ?_))
      · have h8 := hω.2
        rw [← hT ε ω] at h8; exact h8
      · have e5 : (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) := by
          rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        rw [e5, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add two_pos]
        push_cast; congr 3; ring
    · have : E k = ∅ := eq_empty_of_forall_notMem fun ω hω => hk hω.1
      rw [this, measure_empty]; exact bot_le
  have hEs : P (⋃ k, E k) ≤ ENNReal.ofReal (ζ / 2) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hE).trans ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (measure_mono (t := (⋃ k, E k) ∪ A) fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add hEs hA).trans ?_))
  · by_contra hno
    simp only [mem_union, not_or] at hno
    refine hω ⟨fun k hk hkv => ?_, not_not.1 hno.2⟩
    by_contra hw
    refine hno.1 (mem_iUnion.2 ⟨k - m₀, ?_⟩)
    have hk' : m₀ + (k - m₀) = k := Nat.add_sub_of_le hk
    exact ⟨by rw [hk']; exact hkv, by rw [hk']; exact hw⟩
  · rw [← ENNReal.ofReal_add (half_pos hζ).le (half_pos hζ).le, add_halves]

end AlmostSureLFPP.Pdi
