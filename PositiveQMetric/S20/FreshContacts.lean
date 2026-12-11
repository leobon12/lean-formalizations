import PositiveQMetric.S20.Restoration

/-!
# Per-arm exports of SV-20.17–SV-20.20 for fresh contacts (XR-F14)

Audit finding XR-F14 (`planning/audits/XR-1.md`): SV-21.11 needs, for **any fresh pair** of
surviving original attachment arms, the core-versus-germ and short-middle implications of
the 13.42 gate proof (SV-20.17–SV-20.20, proof of Proposition 13.42, paper pp. 93–94, text
lines 4895–4944; used at lines 5088–5090), not only
the existential bracketing pair of the universal contract. This file exports them for
prescribed arms and prescribed contacts.

* `fresh_incoming_contact`, `fresh_outgoing_contact`: every bounded incoming (outgoing)
  original arm, starting (ending) outside the gate buffer and ending (starting) in the
  closed tube, has a germ contact anchored at a tree point with internal `H`-access `< η`
  (SV-20.11 gate, as used in SV-20.17).
* `fresh_pair_short_middle`: for any two such contacts, either a full protected mark
  separates their tree anchors (`k₁ ∈ Lu i`, `k₂ ∈ Rv i`: the long-middle alternative, which
  SV-21.11 must rule out through the original no-active condition), or the two contacts
  are joined in `W = {r < 4}` at original internal cost `< 2η + δtree` (13.35, SV-20.20).
* `fresh_arms_restore`: the two combined for one incoming and one outgoing arm.
* `long_middle_active` (SV-20.17) and `marked_middle_active` (SV-20.19): for prescribed germ
  contacts of an admissible chronological path, a middle of mass above `T₀λ`, or a middle of
  mass at most `T₀λ` whose anchors are separated by a full mark, gives a charged active
  interval. The proofs are those of `inactive_has_short_germ_middle` and
  `fixed_depth_contract`, stated for prescribed contacts.
* `gap_middle_active` (SV-20.17): contacts of any type with an untouched gap crossing
  between them give a charged active interval, so fresh contacts are germs.
* `fresh_pair_gate`: the gate conclusion of paper lines 5088–5100 for a fresh pair. If the
  original path has no charged active interval, any two prescribed germ contacts are joined
  in `W` at original internal cost `< 2η + δtree`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- XR-F14: a germ contact on any bounded incoming original arm. -/
theorem fresh_incoming_contact (Q : ℝ → Space d) (a e : ℝ) (hQ : K.E.IsCurve Q a e)
    (hc : ContinuousOn Q (Icc a e)) (hlen : K.E.len Q a e ≤ ENNReal.ofReal K.B)
    (ha : Q a ∉ K.Buf) (he : Q e ∈ closure K.N) :
    ∃ k ∈ K.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ K.H, ∃ hk : k ∈ K.H,
      K.E.internal K.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal K.η :=
  K.hgate Q a e hQ hc hlen ha he

/-- XR-F14: a germ contact on any bounded outgoing original arm. -/
theorem fresh_outgoing_contact (Q : ℝ → Space d) (a e : ℝ) (hQ : K.E.IsCurve Q a e)
    (hc : ContinuousOn Q (Icc a e)) (hlen : K.E.len Q a e ≤ ENNReal.ofReal K.B)
    (ha : Q a ∈ closure K.N) (he : Q e ∉ K.Buf) :
    ∃ k ∈ K.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ K.H, ∃ hk : k ∈ K.H,
      K.E.internal K.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal K.η :=
  K.exit_gate Q a e hQ hc hlen ha he

/-- XR-F14, short middle for a prescribed pair of contacts: either a full mark separates
the tree anchors, or the contacts are joined in `W` at original cost `< 2η + δtree`. -/
theorem fresh_pair_short_middle {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (hUW : K.U ⊆ s20W d) {x₁ x₂ k₁ k₂ : Space d} (hx₁ : x₁ ∈ K.H) (hx₂ : x₂ ∈ K.H)
    (hk₁T : k₁ ∈ K.T) (hk₂T : k₂ ∈ K.T) (hk₁H : k₁ ∈ K.H) (hk₂H : k₂ ∈ K.H)
    (hacc₁ : K.E.internal K.H (⟨x₁, hx₁⟩, ⟨k₁, hk₁H⟩) < ENNReal.ofReal K.η)
    (hacc₂ : K.E.internal K.H (⟨x₂, hx₂⟩, ⟨k₂, hk₂H⟩) < ENNReal.ofReal K.η) :
    (∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i) ∨
      K.E.internal (s20W d) (⟨x₁, K.H_sub_W hx₁⟩, ⟨x₂, K.H_sub_W hx₂⟩) <
        ENNReal.ofReal (2 * K.η + δtree) := by
  by_cases hmark : ∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i
  · exact Or.inl hmark
  right
  push Not at hmark
  have hpos : ∀ {r : ℝ} {z : ℝ≥0∞}, z < ENNReal.ofReal r → 0 < r := fun {r} {z} h => by
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg] at h
    exact absurd h (not_lt.mpr bot_le)
  have hk₁U := MT.T_sub_U hk₁T
  have hk₂U := MT.T_sub_U hk₂T
  have hEU := MT.unmarked k₁ k₂ hk₁U hk₂U hk₁T hk₂T (fun i h => hmark i h.1 h.2)
  have hδ := hpos hEU
  have hη := hpos hacc₁
  have hx₁W := K.H_sub_W hx₁
  have hx₂W := K.H_sub_W hx₂
  have hk₁W := hUW hk₁U
  have hk₂W := hUW hk₂U
  have e1 : K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨k₁, hk₁W⟩) < ENNReal.ofReal K.η :=
    (K.E.internal_anti K.H_sub_W ⟨x₁, hx₁⟩ ⟨k₁, hk₁H⟩).trans_lt hacc₁
  have e2 : K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨k₂, hk₂W⟩) < ENNReal.ofReal δtree :=
    (K.E.internal_anti hUW ⟨k₁, hk₁U⟩ ⟨k₂, hk₂U⟩).trans_lt hEU
  have e3 : K.E.internal (s20W d) (⟨k₂, hk₂W⟩, ⟨x₂, hx₂W⟩) < ENNReal.ofReal K.η := by
    rw [K.E.internal_comm]
    exact (K.E.internal_anti K.H_sub_W ⟨x₂, hx₂⟩ ⟨k₂, hk₂H⟩).trans_lt hacc₂
  calc K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨x₂, hx₂W⟩)
      ≤ K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨k₁, hk₁W⟩) +
        K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨x₂, hx₂W⟩) := K.E.internal_triangle _ _ _ _
    _ ≤ K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨k₁, hk₁W⟩) +
        (K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨k₂, hk₂W⟩) +
          K.E.internal (s20W d) (⟨k₂, hk₂W⟩, ⟨x₂, hx₂W⟩)) :=
        add_le_add le_rfl (K.E.internal_triangle _ _ _ _)
    _ < ENNReal.ofReal K.η + (ENNReal.ofReal δtree + ENNReal.ofReal K.η) :=
        ENNReal.add_lt_add e1 (ENNReal.add_lt_add e2 e3)
    _ = ENNReal.ofReal (2 * K.η + δtree) := by
        rw [← ENNReal.ofReal_add hδ.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
        congr 1
        ring

/-- XR-F14 for one incoming and one outgoing bounded original arm: each has a germ contact,
and either a full mark separates their tree anchors or the two contacts are joined in `W`
at original cost `< 2η + δtree`. -/
theorem fresh_arms_restore {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (hUW : K.U ⊆ s20W d)
    (Q₁ : ℝ → Space d) (a₁ e₁ : ℝ) (hQ₁ : K.E.IsCurve Q₁ a₁ e₁)
    (hc₁ : ContinuousOn Q₁ (Icc a₁ e₁)) (hlen₁ : K.E.len Q₁ a₁ e₁ ≤ ENNReal.ofReal K.B)
    (ha₁ : Q₁ a₁ ∉ K.Buf) (he₁ : Q₁ e₁ ∈ closure K.N)
    (Q₂ : ℝ → Space d) (a₂ e₂ : ℝ) (hQ₂ : K.E.IsCurve Q₂ a₂ e₂)
    (hc₂ : ContinuousOn Q₂ (Icc a₂ e₂)) (hlen₂ : K.E.len Q₂ a₂ e₂ ≤ ENNReal.ofReal K.B)
    (ha₂ : Q₂ a₂ ∈ closure K.N) (he₂ : Q₂ e₂ ∉ K.Buf) :
    ∃ t₁ ∈ Icc a₁ e₁, ∃ t₂ ∈ Icc a₂ e₂, ∃ k₁ ∈ K.T, ∃ k₂ ∈ K.T,
      ∃ h₁ : Q₁ t₁ ∈ K.H, ∃ h₂ : Q₂ t₂ ∈ K.H,
      ((∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i) ∨
        K.E.internal (s20W d) (⟨Q₁ t₁, K.H_sub_W h₁⟩, ⟨Q₂ t₂, K.H_sub_W h₂⟩) <
          ENNReal.ofReal (2 * K.η + δtree)) := by
  obtain ⟨k₁, hk₁T, t₁, ht₁, h₁, hk₁H, hacc₁⟩ :=
    K.fresh_incoming_contact Q₁ a₁ e₁ hQ₁ hc₁ hlen₁ ha₁ he₁
  obtain ⟨k₂, hk₂T, t₂, ht₂, h₂, hk₂H, hacc₂⟩ :=
    K.fresh_outgoing_contact Q₂ a₂ e₂ hQ₂ hc₂ hlen₂ ha₂ he₂
  exact ⟨t₁, ht₁, t₂, ht₂, k₁, hk₁T, k₂, hk₂T, h₁, h₂,
    K.fresh_pair_short_middle MT hUW h₁ h₂ hk₁T hk₂T hk₁H hk₂H hacc₁ hacc₂⟩

/-- XR-F14, the marked case for prescribed contacts (SV-20.19, the marked alternative of
`fixed_depth_contract`): two germ contacts at times `a ≤ t` of an admissible chronological
path, with middle mass at most `T₀λ` and tree anchors separated by a full mark
(`k₁ ∈ Lu i`, `k₂ ∈ Rv i`), give a charged active interval. With
`fresh_pair_short_middle` this is the full gate conclusion for a fresh pair of contacts:
either the original path is active or the contacts are joined at cost `< 2η + δtree`. -/
theorem marked_middle_active {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
    (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i))
    (gu : ∀ i, S20CutGate K.E (MT.u i) (MT.Lu i) (MT.Ru i) (closure K.N) K.H (Fu i).NL
      (Fu i).NR K.B K.η (Fu i).θ)
    (gv : ∀ i, S20CutGate K.E (MT.v i) (MT.Lv i) (MT.Rv i) (closure K.N) K.H (Fv i).NL
      (Fv i).NR K.B K.η (Fv i).θ)
    {εN εT δsm δbig bar ζ : ℝ} (hδsm : 0 < δsm) (hδbig : 0 ≤ δbig) (hεN : 0 ≤ εN)
    (hεT : 0 ≤ εT)
    (hbar : ∀ x y, x ∈ K.U → y ∈ K.U → K.E (x, y) < ENNReal.ofReal bar → dist x y < δsm)
    (hζ : ∀ x y (hx : x ∈ K.U) (hy : y ∈ K.U), x ∈ K.T → y ∈ K.T →
      K.E.internal K.U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT)
    (hDlsc : ∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
      ENNReal.ofReal (MT.aR i) < K.D (x, y))
    (hδu : ∀ i, δsm ≤ (Fu i).δ) (hδv : ∀ i, δsm ≤ (Fv i).δ)
    (huv : ∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i))
    (hLu_v : ∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ))
    (hv_u : ∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ)
    (hnear_u : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN)
    (hnear_v : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN)
    (hboxu : ∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig)
    (hboxv : ∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
      dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ)
    (hη : 0 ≤ K.η) {cA b T₀ : ℝ} (hcA : 0 < cA) (hb : 0 < b) (hbT : b < T₀ * K.lam)
    (hin_mass : T₀ * K.lam < K.a₀ * K.ain) (hout_mass : T₀ * K.lam < K.a₀ * K.aout)
    (hBcap : (K.C : ℝ) * (T₀ * K.lam / K.lam) ≤ K.B)
    (hexc_bar : (K.C : ℝ) * (T₀ * K.lam / K.a₀) < bar)
    (hacc_bar : K.η + εT < bar)
    (hmod : 2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀) < ζ)
    (hratio : ∀ i, 2 * (K.η + K.lam * (εN + εT)) + K.lam * (c₀ * MT.aR i) ≤
      cA * (K.lam * MT.aR i))
    (hbmark : ∀ i, b < K.lam * MT.aR i)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1)
    {k₁ k₂ : Space d} (hk₁T : k₁ ∈ K.T) (hk₂T : k₂ ∈ K.T) (hPaH : P a ∈ K.H)
    (hPtH : P t ∈ K.H) (hk₁H : k₁ ∈ K.H) (hk₂H : k₂ ∈ K.H)
    (hacc₁ : K.E.internal K.H (⟨P a, hPaH⟩, ⟨k₁, hk₁H⟩) < ENNReal.ofReal K.η)
    (hacc₂ : K.E.internal K.H (⟨P t, hPtH⟩, ⟨k₂, hk₂H⟩) < ENNReal.ofReal K.η)
    (hmass : μ (Icc a t) ≤ ENNReal.ofReal (T₀ * K.lam))
    (hmark : ∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i) :
    S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  haveI := MT.fin
  have hρa := K.hH hPaH
  have hρt := K.hH hPtH
  have hT0pos : 0 < T₀ * K.lam := hb.trans hbT
  -- Step 1 (SV-20.18): the short middle is confined to the annular buffer
  have hmassle : ∀ α β, a ≤ α → β ≤ t → μ (Icc α β) ≤ ENNReal.ofReal (T₀ * K.lam) :=
    fun α β hα hβ => (measure_mono (Icc_subset_Icc hα hβ)).trans hmass
  have hconf : ∀ r ∈ Icc a t, K.i₁ < s20Rad (P r) ∧ s20Rad (P r) < K.e₂ := by
    intro r hr
    have hPc : ContinuousOn P (Icc a r) := hP.mono (Icc_subset_Icc ha0 (hr.2.trans ht1))
    constructor
    · by_contra hle
      push Not at hle
      obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_down_crossing hr.1
        (s20_rad_cont_on hPc) K.hi.1 (by linarith [hρa.1, K.hi.2]) hle
      have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
        have := (K.hZ (Or.inr hN)).1
        linarith [(hbet u hu).2, K.hi.2]
      have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
        K.hU _ (hbet u hu).1 (by linarith [(hbet u hu).2, K.hi.2, K.ht₁₂])
      have hlen := s20_len_le_of_admissible K.D hadm (ha0.trans hα) hαβ.le
        (hβ.trans (hr.2.trans ht1)) hU' (fun u hu => K.hw_off _ (havoid u hu))
      have hm : ENNReal.ofReal (K.a₀ * K.ain) ≤ μ (Icc α β) := by
        rw [ENNReal.ofReal_mul K.ha₀.le]
        exact (mul_le_mul_right ((K.hin _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans hlen
      have := hm.trans (hmassle α β hα (hβ.trans hr.2))
      exact absurd ((ENNReal.ofReal_le_ofReal_iff hT0pos.le).mp this) (not_le.mpr hin_mass)
    · by_contra hle
      push Not at hle
      obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_up_crossing hr.1
        (s20_rad_cont_on hPc) h9 (by linarith [hρa.2]) hle
      have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
        have := (K.hZ (Or.inr hN)).2
        linarith [(hbet u hu).1]
      have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
        K.hU' _ (by linarith [(hbet u hu).1, K.ht₁₂]) (hbet u hu).2
      have hlen := s20_len_le_of_admissible K.D hadm (ha0.trans hα) hαβ.le
        (hβ.trans (hr.2.trans ht1)) hU' (fun u hu => K.hw_off _ (havoid u hu))
      have hm : ENNReal.ofReal (K.a₀ * K.aout) ≤ μ (Icc α β) := by
        rw [ENNReal.ofReal_mul K.ha₀.le]
        exact (mul_le_mul_right ((K.hout _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans hlen
      have := hm.trans (hmassle α β hα (hβ.trans hr.2))
      exact absurd ((ENNReal.ofReal_le_ofReal_iff hT0pos.le).mp this) (not_le.mpr hout_mass)
  have hmidU : MapsTo P (Icc a t) K.U := fun r hr =>
    K.hU _ (hconf r hr).1.le (hconf r hr).2.le
  have hmidW : MapsTo P (Icc a t) (s20W d) := fun r hr => by
    show s20Rad (P r) < 4
    linarith [(hconf r hr).2]
  have hXnn : 0 ≤ (K.C : ℝ) * (T₀ * K.lam / K.a₀) :=
    mul_nonneg K.C.coe_nonneg (div_nonneg hT0pos.le K.ha₀.le)
  have hbarpos : 0 < bar := lt_of_le_of_lt hXnn hexc_bar
  -- exterior excursions are short
  have hexcD : ∀ s s', a ≤ s → s < s' → s' ≤ t → (∀ r ∈ Ioo s s', P r ∉ closure K.N) →
      K.E.len P s s' ≤ ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) := by
    intro s s' hs hss' hs' hfree
    have hlen := s20_excursion_len K.D hadm K.hlam K.hw_lo K.ha₀.le (ha0.trans hs) hss'
      (hs'.trans ht1) (hmidU.mono_left (Icc_subset_Icc hs hs'))
      (fun r hr => K.hw_off _ (hfree r hr))
    have hD := s20_len_bound K.ha₀ hlen (hmassle s s' hs hs')
    exact (s20_len_le_of_comparison K.E K.D K.hEC P s s').trans
      ((mul_le_mul_right hD _).trans (s20_coe_mul_ofReal _ _).le)
  have hexc : ∀ s s', a ≤ s → s ≤ s' → s' ≤ t → (∀ r ∈ Ioo s s', P r ∉ closure K.N) →
      dist (P s) (P s') < δsm := by
    intro s s' hs hss' hs' hfree
    rcases eq_or_lt_of_le hss' with h | h
    · rw [h, dist_self]; exact hδsm
    · have hE : K.E (P s, P s') < ENNReal.ofReal bar :=
        ((K.E.le_len P h.le).trans (hexcD s s' hs h hs' hfree)).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hbarpos).mpr hexc_bar)
      exact hbar _ _ (hmidU ⟨hs, h.le.trans hs'⟩) (hmidU ⟨hs.trans h.le, hs'⟩) hE
  -- closeness from small canonical access
  have hclose : ∀ {s : ℝ} {c : Space d}, s ∈ Icc a t → c ∈ K.T →
      K.E (P s, c) < ENNReal.ofReal (K.η + εT) → dist (P s) c < δsm := fun hs hc hE =>
    hbar _ _ (hmidU hs) (MT.T_sub_U hc) (hE.trans_le (ENNReal.ofReal_le_ofReal hacc_bar.le))
  have hPa_close : dist (P a) k₁ < δsm :=
    hclose ⟨le_rfl, hat⟩ hk₁T (((K.E.le_internal K.H (⟨P a, hPaH⟩, ⟨k₁, hk₁H⟩)).trans_lt
      hacc₁).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hPt_close : dist (P t) k₂ < δsm :=
    hclose ⟨hat, le_rfl⟩ hk₂T (((K.E.le_internal K.H (⟨P t, hPtH⟩, ⟨k₂, hk₂H⟩)).trans_lt
      hacc₂).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  -- excursion contacts give cut accesses through the tree modulus
  have hexc_acc : ∀ {c : Space d} {left right : Set (Space d)} (hcT : c ∈ K.T)
      (hleftT : left ⊆ K.T) (hrightT : right ⊆ K.T)
      (hmono : ∀ x ∈ left, ∀ y ∈ right, MT.dT x c ≤ MT.dT x y)
      {α β s s' τL τR : ℝ} (_hα : a ≤ α) (_hβ : β ≤ t) (hτL : α ≤ τL) (hτLs : τL ≤ s)
      (hss' : s < s') (hs'τR : s' ≤ τR) (hτR : τR ≤ β)
      (hfree : ∀ r ∈ Ioo τL τR, P r ∉ closure K.N)
      {x y : Space d} (hx : x ∈ left) (hy : y ∈ right) (hxH : x ∈ K.H) (hyH : y ∈ K.H)
      (hPs : P s ∈ K.H) (hPs' : P s' ∈ K.H)
      (haccx : K.E.internal K.H (⟨P s, hPs⟩, ⟨x, hxH⟩) < ENNReal.ofReal K.η)
      (haccy : K.E.internal K.H (⟨P s', hPs'⟩, ⟨y, hyH⟩) < ENNReal.ofReal K.η),
      K.CutAcc P s c εT := by
    intro c left right hcT hleftT hrightT hmono α β s s' τL τR hα hβ hτL hτLs hss' hs'τR hτR
      hfree x y hx hy hxH hyH hPs hPs' haccx haccy
    have hsI : Icc s s' ⊆ Icc a t := Icc_subset_Icc (hα.trans (hτL.trans hτLs))
      (hs'τR.trans (hτR.trans hβ))
    have hD := s20_isCurve_of_admissible K.D hadm K.hlam (ha0.trans (hα.trans (hτL.trans hτLs)))
      hss'.le ((hs'τR.trans (hτR.trans hβ)).trans ht1) (hmidU.mono_left hsI)
      (fun r _ => K.hw_lo _)
    have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
    have hlen : K.E.len P s s' ≤ ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) :=
      (curveLength_mono _ hτLs hs'τR).trans (hexcD τL τR (hα.trans hτL)
        (hτLs.trans_lt (hss'.trans_le hs'τR)) (hτR.trans hβ) hfree)
    have hxU := K.H_sub_U hxH
    have hyU := K.H_sub_U hyH
    have hPsU := K.H_sub_U hPs
    have hPs'U := K.H_sub_U hPs'
    have hint : K.E.internal K.U (⟨x, hxU⟩, ⟨y, hyU⟩) < ENNReal.ofReal ζ := by
      have e1 : K.E.internal K.U (⟨x, hxU⟩, ⟨P s, hPsU⟩) < ENNReal.ofReal K.η := by
        rw [K.E.internal_comm]
        exact (K.E.internal_anti K.H_sub_U ⟨P s, hPs⟩ ⟨x, hxH⟩).trans_lt haccx
      have e2 : K.E.internal K.U (⟨P s, hPsU⟩, ⟨P s', hPs'U⟩) ≤
          ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) :=
        (K.E.internal_le_len K.U hE (hmidU.mono_left hsI)).trans hlen
      have e3 : K.E.internal K.U (⟨P s', hPs'U⟩, ⟨y, hyU⟩) < ENNReal.ofReal K.η :=
        (K.E.internal_anti K.H_sub_U ⟨P s', hPs'⟩ ⟨y, hyH⟩).trans_lt haccy
      calc K.E.internal K.U (⟨x, hxU⟩, ⟨y, hyU⟩)
          ≤ K.E.internal K.U (⟨x, hxU⟩, ⟨P s, hPsU⟩) +
            K.E.internal K.U (⟨P s, hPsU⟩, ⟨y, hyU⟩) := K.E.internal_triangle _ _ _ _
        _ ≤ K.E.internal K.U (⟨x, hxU⟩, ⟨P s, hPsU⟩) +
            (K.E.internal K.U (⟨P s, hPsU⟩, ⟨P s', hPs'U⟩) +
              K.E.internal K.U (⟨P s', hPs'U⟩, ⟨y, hyU⟩)) :=
            add_le_add le_rfl (K.E.internal_triangle _ _ _ _)
        _ < ENNReal.ofReal K.η + (ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) +
              ENNReal.ofReal K.η) := by
            apply ENNReal.add_lt_add e1
            exact ENNReal.add_lt_add_of_le_of_lt
              (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e2) e2 e3
        _ = ENNReal.ofReal (2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀)) := by
            rw [← ENNReal.ofReal_add hXnn hη, ← ENNReal.ofReal_add hη (add_nonneg hXnn hη)]
            congr 1
            ring
        _ < ENNReal.ofReal ζ := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
            (add_nonneg (by linarith) hXnn) hmod)).mpr hmod
    have hdT : MT.dT x y < εT := hζ x y hxU hyU (hleftT hx) (hrightT hy) hint
    exact K.cutAcc_of_anchor MT hη (hleftT hx) hcT hPs hxH haccx (MT.dT_nonneg _ _)
      ((hmono x hx y hy).trans_lt hdT)
  obtain ⟨i, hk₁L, hk₂R⟩ := hmark
  -- SV-20.19: the contact near `v`
  obtain ⟨sv, hsv, hsvacc, hPsv_close, hPsv_δ⟩ : ∃ sv ∈ Icc a t,
      K.CutAcc P sv (MT.v i) (εN + εT) ∧ dist (P sv) (MT.v i) < δsm + δbig ∧
      dist (P sv) (MT.v i) ≤ (Fu i).δ := by
    by_cases hnear : k₂ ∈ obox (MT.v i) (Fv i).θ
    · have hb := hboxv i k₂ hnear
      have htri := dist_triangle (P t) k₂ (MT.v i)
      exact ⟨t, ⟨hat, le_rfl⟩, K.cutAcc_mono (K.cutAcc_of_anchor MT hη hk₂T (MT.v_mem i) hPtH
        hk₂H hacc₂ (MT.dT_nonneg _ _) (hnear_v i k₂ hk₂T hnear)) (by linarith),
        by linarith [hb.1], by linarith [hb.2]⟩
    · have hPaFL : P a ∈ (Fv i).FL := (Fv i).farL k₁ (MT.Lu_sub_Lv i hk₁L)
        (fun h => disjoint_left.mp (hLu_v i) hk₁L h) (P a) (hPa_close.le.trans (hδv i))
      have hPtFR : P t ∈ (Fv i).FR := (Fv i).farR k₂ hk₂R hnear (P t)
        (hPt_close.le.trans (hδv i))
      obtain ⟨s, hs, hPs, hcase⟩ := K.cut_contact (gv i) (Fv i).FL_closed (Fv i).FR_closed
        (Fv i).FL_out (Fv i).sepFF (Fv i).sepNF (Fv i).sepFN hP hadm ha0 hat ht1 hmidU hmass
        hBcap (fun s s' h1 h2 h3 h4 => (hexc s s' h1 h2 h3 h4).trans_le (hδv i)) hPaFL hPtFR
      have hfin : ∀ s, s ∈ Icc a t → K.CutAcc P s (MT.v i) εT →
          ∃ sv ∈ Icc a t, K.CutAcc P sv (MT.v i) (εN + εT) ∧
            dist (P sv) (MT.v i) < δsm + δbig ∧ dist (P sv) (MT.v i) ≤ (Fu i).δ := by
        intro s hs hacc
        have hcl := hclose hs (MT.v_mem i) hacc.2.2
        have hbig : 0 ≤ δbig := hδbig
        exact ⟨s, hs, K.cutAcc_mono hacc (by linarith), by linarith, hcl.le.trans (hδu i)⟩
      rcases hcase with ⟨hcH, hacc⟩ | ⟨x, hx, y, hy, hxH, hyH, haccx, s', hs', hss', hPs',
          haccy, τL, τR, hτL, hτLs, hs'τR, hτR, hfree⟩
      · exact hfin s hs (K.cutAcc_of_direct hη hεT hPs hcH hacc)
      · exact hfin s hs (hexc_acc (MT.v_mem i) (MT.Lv_sub_T i) (MT.Rv_sub_T i)
          (MT.cut_mono_v i) le_rfl le_rfl hτL hτLs hss' hs'τR hτR hfree hx hy hxH hyH hPs hPs'
          haccx haccy)
  -- SV-20.19: an earlier contact near `u`
  obtain ⟨su, hsu, hsuacc, hPsu_close⟩ : ∃ su ∈ Icc a sv,
      K.CutAcc P su (MT.u i) (εN + εT) ∧ dist (P su) (MT.u i) < δsm + δbig := by
    by_cases hnear : k₁ ∈ obox (MT.u i) (Fu i).θ
    · have hb := hboxu i k₁ hnear
      have htri := dist_triangle (P a) k₁ (MT.u i)
      exact ⟨a, ⟨le_rfl, hsv.1⟩, K.cutAcc_mono (K.cutAcc_of_anchor MT hη hk₁T (MT.u_mem i) hPaH
        hk₁H hacc₁ (MT.dT_nonneg _ _) (hnear_u i k₁ hk₁T hnear)) (by linarith), by linarith⟩
    · have hPaFL : P a ∈ (Fu i).FL := (Fu i).farL k₁ hk₁L hnear (P a)
        (hPa_close.le.trans (hδu i))
      have hPsvFR : P sv ∈ (Fu i).FR := (Fu i).farR (MT.v i) (MT.v_in_Ru i) (hv_u i) (P sv)
        hPsv_δ
      obtain ⟨s, hs, hPs, hcase⟩ := K.cut_contact (gu i) (Fu i).FL_closed (Fu i).FR_closed
        (Fu i).FL_out (Fu i).sepFF (Fu i).sepNF (Fu i).sepFN hP hadm ha0 hsv.1
        (hsv.2.trans ht1) (hmidU.mono_left (Icc_subset_Icc le_rfl hsv.2))
        (hmassle a sv le_rfl hsv.2) hBcap
        (fun s s' h1 h2 h3 h4 => (hexc s s' h1 h2 (h3.trans hsv.2) h4).trans_le (hδu i))
        hPaFL hPsvFR
      have hfin : ∀ s, s ∈ Icc a sv → K.CutAcc P s (MT.u i) εT →
          ∃ su ∈ Icc a sv, K.CutAcc P su (MT.u i) (εN + εT) ∧
            dist (P su) (MT.u i) < δsm + δbig := by
        intro s hs hacc
        have hcl := hclose ⟨hs.1, hs.2.trans hsv.2⟩ (MT.u_mem i) hacc.2.2
        have hbig : 0 ≤ δbig := hδbig
        exact ⟨s, hs, K.cutAcc_mono hacc (by linarith), by linarith⟩
      rcases hcase with ⟨hcH, hacc⟩ | ⟨x, hx, y, hy, hxH, hyH, haccx, s', hs', hss', hPs',
          haccy, τL, τR, hτL, hτLs, hs'τR, hτR, hfree⟩
      · exact hfin s hs (K.cutAcc_of_direct hη hεT hPs hcH hacc)
      · exact hfin s hs (hexc_acc (MT.u_mem i) (MT.Lu_sub_T i) (MT.Ru_sub_T i)
          (MT.cut_mono_u i) le_rfl hsv.2 hτL hτLs hss' hs'τR hτR hfree hx hy hxH hyH hPs hPs'
          haccx haccy)
  have hsuI : su ∈ Icc a t := ⟨hsu.1, hsu.2.trans hsv.2⟩
  have hsusv : su < sv := by
    rcases eq_or_lt_of_le hsu.2 with h | h
    · exfalso
      rw [h] at hPsu_close
      have htri := dist_triangle (MT.u i) (P sv) (MT.v i)
      rw [dist_comm (MT.u i) (P sv)] at htri
      linarith [huv i]
    · exact h
  -- the global mark test and the chronological mass
  have hDlow := hDlsc i (P su) (P sv) hPsu_close hPsv_close
  have hJU : MapsTo P (Icc su sv) K.U := hmidU.mono_left (Icc_subset_Icc hsu.1 hsv.2)
  have hlenJ := s20_len_le_of_admissible K.D hadm (ha0.trans hsu.1) hsusv.le
    (hsv.2.trans ht1) hJU (fun r _ => K.hw_lo _)
  have hlam0 : ENNReal.ofReal K.lam ≠ 0 := (ENNReal.ofReal_pos.mpr K.hlam).ne'
  have hmassJ : ENNReal.ofReal (K.lam * MT.aR i) < μ (Icc su sv) := by
    rw [ENNReal.ofReal_mul K.hlam.le]
    calc ENNReal.ofReal K.lam * ENNReal.ofReal (MT.aR i)
        < ENNReal.ofReal K.lam * K.D (P su, P sv) :=
          ENNReal.mul_lt_mul_right hlam0 ENNReal.ofReal_ne_top hDlow
      _ ≤ ENNReal.ofReal K.lam * K.D.len P su sv := mul_le_mul_right (K.D.le_len P hsusv.le) _
      _ ≤ μ (Icc su sv) := hlenJ
  have haR := MT.aR_pos i
  have hlama : 0 < K.lam * MT.aR i := mul_pos K.hlam haR
  -- the shortcut through the protected middle
  have hcost : K.E.weightedDistOn K.w (s20W d) (P su, P sv) <
      ENNReal.ofReal cA * μ (Icc su sv) := by
    have hroute := K.route_weighted MT (MT.u_mem i) (MT.v_mem i)
    have hsym : K.E.weightedDistOn K.w (s20W d) (MT.v i, P sv) =
        K.E.weightedDistOn K.w (s20W d) (P sv, MT.v i) :=
      HigherDimLQGMetric.weylDistOn_comm _ _
    have hdT := MT.mark_len i
    have hdT0 := MT.dT_nonneg (MT.u i) (MT.v i)
    have hA1 : 0 ≤ K.η + K.lam * (εN + εT) :=
      add_nonneg hη (mul_nonneg K.hlam.le (add_nonneg hεN hεT))
    calc K.E.weightedDistOn K.w (s20W d) (P su, P sv)
        ≤ K.E.weightedDistOn K.w (s20W d) (P su, MT.u i) +
          K.E.weightedDistOn K.w (s20W d) (MT.u i, P sv) :=
          HigherDimLQGMetric.weylDistOn_triangle (w := K.w ∘ K.E.val) (S := K.E.pt '' _) _ _ _
      _ ≤ K.E.weightedDistOn K.w (s20W d) (P su, MT.u i) +
          (K.E.weightedDistOn K.w (s20W d) (MT.u i, MT.v i) +
            K.E.weightedDistOn K.w (s20W d) (MT.v i, P sv)) :=
          add_le_add le_rfl (HigherDimLQGMetric.weylDistOn_triangle (w := K.w ∘ K.E.val)
            (S := K.E.pt '' _) _ _ _)
      _ ≤ ENNReal.ofReal (K.η + K.lam * (εN + εT)) +
          (ENNReal.ofReal (K.lam * MT.dT (MT.u i) (MT.v i)) +
            ENNReal.ofReal (K.η + K.lam * (εN + εT))) :=
          add_le_add hsuacc.2.1 (add_le_add hroute (hsym ▸ hsvacc.2.1))
      _ = ENNReal.ofReal (2 * (K.η + K.lam * (εN + εT)) + K.lam * MT.dT (MT.u i) (MT.v i)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg K.hlam.le hdT0) hA1,
            ← ENNReal.ofReal_add hA1 (add_nonneg (mul_nonneg K.hlam.le hdT0) hA1)]
          congr 1
          ring
      _ < ENNReal.ofReal (cA * (K.lam * MT.aR i)) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hcA hlama)]
          have := hratio i
          nlinarith [K.hlam]
      _ = ENNReal.ofReal cA * ENNReal.ofReal (K.lam * MT.aR i) := ENNReal.ofReal_mul hcA.le
      _ ≤ ENNReal.ofReal cA * μ (Icc su sv) := mul_le_mul_right hmassJ.le _
  have hbJ : ENNReal.ofReal b < μ (Icc su sv) :=
    ((ENNReal.ofReal_lt_ofReal_iff hlama).mpr (hbmark i)).trans hmassJ
  exact ⟨su, sv, ha0.trans hsu.1, hsusv, hsv.2.trans ht1, hJU ⟨le_rfl, hsusv.le⟩,
    hJU ⟨hsusv.le, le_rfl⟩, hbJ, hcost, su, sv, le_rfl, hsusv.le, le_rfl,
    fun r hr => hmidW ⟨hsu.1.trans hr.1, hr.2.trans hsv.2⟩, hbJ⟩

/-- XR-F14, the long-middle case for prescribed contacts (SV-20.17): two germ contacts at
times `s ≤ t` whose middle carries chronological mass above `T₀λ` give a charged active
interval. -/
theorem long_middle_active (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT) {cA b T₀ : ℝ} (hcA : 0 < cA)
    (hb : 0 < b) (hbT : b < T₀ * K.lam) (hbout : b < K.a₀ * K.aout)
    (hlong : 2 * K.η + K.lam * K.LT < cA * (T₀ * K.lam))
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst' : s ≤ t) (ht1 : t ≤ 1)
    (hsg : K.GermContact P s) (htg : K.GermContact P t)
    (hlarge : ENNReal.ofReal (T₀ * K.lam) < μ (Icc s t)) :
    S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  have hfin : IsFiniteMeasure μ := hadm.1
  have hnull : NullSingletonClass μ := hadm.2.1
  have hT0 : 0 < T₀ * K.lam := hb.trans hbT
  have hst : s < t := s20_lt_of_mass_pos hT0 hst' hlarge.le
  have hPsU : P s ∈ K.U := K.H_sub_U (K.germ_mem_H hsg)
  have hPtU : P t ∈ K.U := K.H_sub_U (K.germ_mem_H htg)
  refine ⟨s, t, hs0, hst, ht1, hPsU, hPtU,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT0).mpr hbT) hlarge.le,
    (K.germ_cost hη hLT hsg htg).trans_lt
      (s20_active_ratio hcA hT0 hlarge.le hlong), ?_⟩
  by_cases hW : MapsTo P (Icc s t) (s20W d)
  · exact ⟨s, t, le_rfl, hst.le, le_rfl, hW,
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT0).mpr hbT) hlarge.le⟩
  · -- the middle leaves `W`: it crosses the untouched outer exit strip inside `W`
    simp only [MapsTo, not_forall] at hW
    obtain ⟨v, hv, hPv⟩ := hW
    have hrv : 4 ≤ s20Rad (P v) := not_lt.mp hPv
    have hrs : s20Rad (P s) ≤ K.e₁ := by linarith [(K.hH (K.germ_mem_H hsg)).2]
    obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_up_crossing hv.1
      (s20_rad_cont_on (hP.mono (Icc_subset_Icc hs0 (hv.2.trans ht1)))) h9 hrs
      (by linarith)
    have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
      have := (K.hZ (Or.inr hN)).2
      linarith [(hbet u hu).1]
    have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
      K.hU' _ (by linarith [(hbet u hu).1, K.ht₁₂]) (hbet u hu).2
    have hW' : MapsTo P (Icc α β) (s20W d) := fun u hu => by
      show s20Rad (P u) < 4
      linarith [(hbet u hu).2]
    have hlen := s20_len_le_of_admissible K.D hadm (hs0.trans hα) hαβ.le
      (hβ.trans (hv.2.trans ht1)) hU' (fun u hu => K.hw_off _ (havoid u hu))
    have hmo : ENNReal.ofReal (K.a₀ * K.aout) ≤ μ (Icc α β) := by
      rw [ENNReal.ofReal_mul K.ha₀.le]
      exact (mul_le_mul_right ((K.hout _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans
        hlen
    exact ⟨α, β, hα, hαβ.le, hβ.trans hv.2, hW',
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hb.trans hbout)).mpr hbout) hmo⟩

/-- XR-F14, the core alternative for prescribed contacts (SV-20.17): two contacts of any
type (germ or core) at times `s ≤ t` with an untouched gap crossing `[γ₁, γ₂] ⊆ [s, t]`
inside `W` (chronological mass `≥ a₀ agap`, as produced by `left_contact`/`right_contact`
for a core contact) give a charged active interval. Hence fresh contacts of an original
path with no active interval are germs whenever such a gap crossing lies between them. -/
theorem gap_middle_active (hη₀ : 0 ≤ K.η₀) (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT) {cA b : ℝ}
    (hcA : 0 < cA) (hb : 0 < b) (hbgap : b < K.a₀ * K.agap)
    (hcore : 2 * K.η₀ + 2 * K.η + K.lam * K.LT < cA * (K.a₀ * K.agap))
    {P : ℝ → Space d} {μ : Measure ℝ} (hnull : NullSingletonClass μ)
    {s t γ₁ γ₂ : ℝ} (hs0 : 0 ≤ s) (hsγ : s ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hγt : γ₂ ≤ t) (ht1 : t ≤ 1)
    (hsA : K.AnyContact P s) (htA : K.AnyContact P t)
    (hgW : MapsTo P (Icc γ₁ γ₂) (s20W d))
    (hgm : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc γ₁ γ₂)) :
    S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ := by
  have hgap0 : 0 < K.a₀ * K.agap := hb.trans hbgap
  have hγlt : γ₁ < γ₂ := s20_lt_of_mass_pos hgap0 hγ hgm
  have hst : s < t := lt_of_le_of_lt hsγ (hγlt.trans_le hγt)
  have hmass : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc s t) :=
    hgm.trans (measure_mono (Icc_subset_Icc hsγ hγt))
  exact ⟨s, t, hs0, hst, ht1, K.any_mem_U hsA, K.any_mem_U htA,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hmass,
    (K.any_cost hη₀ hη hLT hsA htA).trans_lt (s20_active_ratio hcA hgap0 hmass hcore),
    γ₁, γ₂, hsγ, hγ, hγt, hgW,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hgm⟩

/-- **XR-F14, the gate conclusion for a fresh pair (paper lines 5088–5100).** Two germ
contacts at prescribed times `a ≤ t` of an admissible chronological path with no charged
active interval are joined in `W` at original internal cost `< 2η + δtree`: a heavy middle
would be active (`long_middle_active`), a marked anchor route would be active
(`marked_middle_active`), and otherwise (13.35) applies (`fresh_pair_short_middle`). -/
theorem fresh_pair_gate {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
    (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i))
    (gu : ∀ i, S20CutGate K.E (MT.u i) (MT.Lu i) (MT.Ru i) (closure K.N) K.H (Fu i).NL
      (Fu i).NR K.B K.η (Fu i).θ)
    (gv : ∀ i, S20CutGate K.E (MT.v i) (MT.Lv i) (MT.Rv i) (closure K.N) K.H (Fv i).NL
      (Fv i).NR K.B K.η (Fv i).θ)
    {εN εT δsm δbig bar ζ : ℝ} (hδsm : 0 < δsm) (hδbig : 0 ≤ δbig) (hεN : 0 ≤ εN)
    (hεT : 0 ≤ εT) (hUW : K.U ⊆ s20W d)
    (hbar : ∀ x y, x ∈ K.U → y ∈ K.U → K.E (x, y) < ENNReal.ofReal bar → dist x y < δsm)
    (hζ : ∀ x y (hx : x ∈ K.U) (hy : y ∈ K.U), x ∈ K.T → y ∈ K.T →
      K.E.internal K.U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT)
    (hDlsc : ∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
      ENNReal.ofReal (MT.aR i) < K.D (x, y))
    (hδu : ∀ i, δsm ≤ (Fu i).δ) (hδv : ∀ i, δsm ≤ (Fv i).δ)
    (huv : ∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i))
    (hLu_v : ∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ))
    (hv_u : ∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ)
    (hnear_u : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN)
    (hnear_v : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN)
    (hboxu : ∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig)
    (hboxv : ∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
      dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ)
    (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT) {cA b T₀ : ℝ} (hcA : 0 < cA) (hb : 0 < b)
    (hbT : b < T₀ * K.lam) (hbout : b < K.a₀ * K.aout)
    (hlong : 2 * K.η + K.lam * K.LT < cA * (T₀ * K.lam))
    (hin_mass : T₀ * K.lam < K.a₀ * K.ain) (hout_mass : T₀ * K.lam < K.a₀ * K.aout)
    (hBcap : (K.C : ℝ) * (T₀ * K.lam / K.lam) ≤ K.B)
    (hexc_bar : (K.C : ℝ) * (T₀ * K.lam / K.a₀) < bar)
    (hacc_bar : K.η + εT < bar)
    (hmod : 2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀) < ζ)
    (hratio : ∀ i, 2 * (K.η + K.lam * (εN + εT)) + K.lam * (c₀ * MT.aR i) ≤
      cA * (K.lam * MT.aR i))
    (hbmark : ∀ i, b < K.lam * MT.aR i)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    (hno : ¬ S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ)
    {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1)
    (hga : K.GermContact P a) (hgt : K.GermContact P t) :
    K.E.internal (s20W d) (⟨P a, K.H_sub_W (K.germ_mem_H hga)⟩,
      ⟨P t, K.H_sub_W (K.germ_mem_H hgt)⟩) < ENNReal.ofReal (2 * K.η + δtree) := by
  have hmass : μ (Icc a t) ≤ ENNReal.ofReal (T₀ * K.lam) := by
    by_contra hlarge
    exact hno (K.long_middle_active hη hLT hcA hb hbT hbout hlong hP hadm ha0 hat ht1 hga hgt
      (not_le.mp hlarge))
  obtain ⟨k₁, hk₁T, hPaH, hk₁H, hacc₁⟩ := hga
  obtain ⟨k₂, hk₂T, hPtH, hk₂H, hacc₂⟩ := hgt
  rcases K.fresh_pair_short_middle MT hUW hPaH hPtH hk₁T hk₂T hk₁H hk₂H hacc₁ hacc₂ with
    hmark | hcheap
  · exact absurd (K.marked_middle_active MT Fu Fv gu gv hδsm hδbig hεN hεT hbar hζ hDlsc hδu
      hδv huv hLu_v hv_u hnear_u hnear_v hboxu hboxv hη hcA hb hbT hin_mass hout_mass hBcap
      hexc_bar hacc_bar hmod hratio hbmark hP hadm ha0 hat ht1 hk₁T hk₂T hPaH hPtH hk₁H hk₂H
      hacc₁ hacc₂ hmass hmark) hno
  · exact hcheap

end S20BracketData

#print axioms S20BracketData.fresh_incoming_contact
#print axioms S20BracketData.fresh_outgoing_contact
#print axioms S20BracketData.fresh_pair_short_middle
#print axioms S20BracketData.fresh_arms_restore
#print axioms S20BracketData.marked_middle_active
#print axioms S20BracketData.long_middle_active
#print axioms S20BracketData.fresh_pair_gate
#print axioms S20BracketData.gap_middle_active

end PositiveQMetric
