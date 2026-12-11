import PositiveQMetric.S20.S20I1I2Local
import PositiveQMetric.S17.Comparison
import PositiveQMetric.Prelim.E24InternalTransfer
import PositiveQMetric.Prelim.E24LocalVersion

/-!
# S20-I1I2 (I2): the annular contract is local

`S20I1I2Local` proves I2 from `S20LocalCatalogInput`, whose success events are assumed local.
This file removes the locality assumption: it is a theorem once the contract reads the
internal metrics of the annulus `Wi = {1/2 < ‖·‖_∞ < 4}` in place of the ball `W = {‖·‖_∞ < 4}`.
That is the form of the paper's construction (text 4870–4955: every route of SV-20.16–.21 lies in
the annulus `U ∪ shells ∪ band ∪ tree ⊆ {1 < ‖·‖_∞ < 15/4}`).

* `S20I2ActiveA`, `S20I2ContractA`, `S20I2WorksA`: the annular active alternative, contract
  and working event (paths still start and end outside the ball `W`; only the two metric
  reads `weightedDistOn w Wi` and `internal Wi` change);
* `s20i2_worksA_toProfileWorks`: annular success implies §20's `ProfileWorks` (monotonicity of
  internal and weighted distances in the domain);
* transfer lemmas for two lower semicontinuous metrics with the same internal metric on an open
  `V`: lengths (`s20i2_len_eq`), weighted lengths (`s20i2_weightedLen_eq`), weighted distances
  in `Wi ⊆ V` (`s20i2_weightedDistOn_le`), and metric-to-ambient continuity of paths in a compact
  set (`s20i2_continuousOn_of_metric`);
* `s20i2_worksA_transfer`, `s20i2_worksA_local`: the annular event is fibre-constant for the
  field on `V = {1/2 < ‖·‖_∞ < 5}`, hence local on `t21r5w2VB p.d 5 0 1` (fibre criterion
  `e24_localVersion_of_fiber`, as `s20l_template_local`);
* the named input `S20AnnularCatalogInput` (SV-20.22–.23 with the annular reads: no locality
  clause), `s20i2_localCatalog_of_annular : S20AnnularCatalogInput → S20LocalCatalogInput`, and
  the two consumer statements from it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-! ### The annular contract -/

/-- The active alternative with the shortcut read in the annulus `Wi`; the own-charge
subinterval still only has to stay in `W`. -/
def S20I2ActiveA {X : Type*} (E : ExtMetric X) (w : X → ℝ) (U W Wi : Set X) (c b : ℝ)
    (P : ℝ → X) (μ : Measure ℝ) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ U ∧ P t ∈ U ∧
    ENNReal.ofReal b < μ (Icc a t) ∧
    E.weightedDistOn w Wi (P a, P t) < ENNReal.ofReal c * μ (Icc a t) ∧
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ t ∧ MapsTo P (Icc u v) W ∧
      ENNReal.ofReal b < μ (Icc u v)

/-- The annular chronological contract: the same quantifier as
`S20.LocalChronologicalContract E D w f U W` (paths with both ends outside `W`), with the
shortcut and the restoration read in `Wi`. -/
def S20I2ContractA {X : Type*} [TopologicalSpace X] (E D : ExtMetric X) (w f : X → ℝ)
    (U W Wi : Set X) (c b ε : ℝ) : Prop :=
  ∀ (P : ℝ → X) (μ : Measure ℝ), ContinuousOn P (Icc (0 : ℝ) 1) →
    S20.ChronologicalAdmissible D w U P μ → P 0 ∉ W → P 1 ∉ W →
    (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s)) →
    S20I2ActiveA E w U W Wi c b P μ ∨ S20.LocalInactiveRestore E U Wi f ε P

/-- The annular working event of a deterministic profile (`S20.ProfileWorks` with the
annular contract). -/
def S20I2WorksA {d : ℕ} {O : Set (Space d)} (E D : ExtMetric (Space d)) (ξ : ℝ)
    (U W Wi : Set (Space d)) (crossing : (ℝ → Space d) → Prop) (f : S20.PureProfile O)
    (g c b ε : ℝ) : Prop :=
  S20.InsertionGain D (S20.discount ξ f.1) crossing g ∧
    S20I2ContractA E D (S20.discount ξ f.1) f.1 U W Wi c b ε

/-- Annular success implies §20's success: internal and weighted distances decrease when the
domain grows from `Wi` to `W`. -/
theorem s20i2_worksA_toProfileWorks {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    {E D : Ω → ExtMetric (Space d)} {ξ : ℝ} {U W Wi : Set (Space d)} (hWi : Wi ⊆ W)
    {crossing : (ℝ → Space d) → Prop} {f : S20.PureProfile O} {g c b ε : ℝ} {ω : Ω}
    (h : S20I2WorksA (E ω) (D ω) ξ U W Wi crossing f g c b ε) :
    S20.ProfileWorks E D ξ U W crossing f g c b ε ω := by
  refine ⟨h.1, fun P μ hc hadm h0 h1 hvis => ?_⟩
  rcases h.2 P μ hc hadm h0 h1 hvis with hact | hin
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hb, hwd, rest⟩ := hact
    exact ⟨a, t, ha, hat, ht, haU, htU, hb,
      ((E ω).weightedDistOn_anti _ hWi _).trans_lt hwd, rest⟩
  · right
    obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hvis', hint⟩ := hin
    exact ⟨a, t, ha, hat, ht, haU, htU, hWi haW, hWi htW, hvis',
      ((E ω).internal_anti hWi ⟨P a, haW⟩ ⟨P t, htW⟩).trans_lt hint⟩

/-! ### Transfer under equal internal metrics -/

/-- One-sided length transfer: an `A`-continuous path in `V` has `A'`-length at most its
`A`-length when `A` and `A'` have the same internal metric on `V`. -/
theorem s20i2_curveLength_le {α : Type*} {A A' : ExtMetric α} {V : Set α}
    (h : E24SameInternal A A' V) {P : ℝ → α} {s t : ℝ}
    (hc : ContinuousOn (A.pt ∘ P) (Icc s t)) (hV : MapsTo P (Icc s t) V) :
    curveLength (A'.pt ∘ P) s t ≤ curveLength (A.pt ∘ P) s t := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, hus⟩ := p
  calc ∑ i ∈ Finset.range n, edist ((A'.pt ∘ P) (u (i + 1))) ((A'.pt ∘ P) (u i))
      ≤ ∑ i ∈ Finset.range n, curveLength (A.pt ∘ P) (u i) (u (i + 1)) :=
        Finset.sum_le_sum fun i _ => by
          have hi : u i ≤ u (i + 1) := hu (Nat.le_succ i)
          have hsub : Icc (u i) (u (i + 1)) ⊆ Icc s t :=
            Icc_subset_Icc (hus i).1 (hus (i + 1)).2
          rw [edist_comm]
          exact e24_dist_le_curveLength h hi (hc.mono hsub) (hV.mono_left hsub)
    _ = curveLength (A.pt ∘ P) (u 0) (u n) := sum_curveLength_eq _ hu n
    _ ≤ curveLength (A.pt ∘ P) s t := curveLength_mono _ (hus 0).1 (hus n).2

/-- Equal lengths: for two lower semicontinuous metrics with the same internal metric on `V`,
every ambient-continuous path in `V` has the same length (finite or not). -/
theorem s20i2_len_eq {X : Type*} [TopologicalSpace X] {A A' : LSCMetric X} {V : Set X}
    (h : E24SameInternal A.toExtMetric A'.toExtMetric V) {P : ℝ → X} {s t : ℝ}
    (hP : ContinuousOn P (Icc s t)) (hV : MapsTo P (Icc s t) V) :
    A.toExtMetric.len P s t = A'.toExtMetric.len P s t := by
  by_cases hA : A.toExtMetric.len P s t < ∞
  · have hcA := LSCMetric.continuousOn_of_finite_len A hP hA
    have hle : A'.toExtMetric.len P s t ≤ A.toExtMetric.len P s t :=
      s20i2_curveLength_le h hcA hV
    have hcA' := LSCMetric.continuousOn_of_finite_len A' hP (hle.trans_lt hA)
    exact (e24_curveLength_eq h hcA hcA' hV).symm
  · by_cases hA' : A'.toExtMetric.len P s t < ∞
    · exfalso
      apply hA
      have hcA' := LSCMetric.continuousOn_of_finite_len A' hP hA'
      exact (s20i2_curveLength_le h.symm hcA' hV).trans_lt hA'
    · rw [not_lt, top_le_iff] at hA hA'
      rw [hA, hA']

/-- A weighted length is infinite when the length is, for a weight bounded below by `m > 0`. -/
theorem s20i2_weightedLen_top {α : Type*} (A : ExtMetric α) {w : α → ℝ} {P : ℝ → α} {s t m : ℝ}
    (hst : s ≤ t) (hm : 0 < m) (hmw : ∀ τ ∈ Icc s t, m ≤ w (P τ))
    (htop : A.len P s t = ∞) : A.weightedLen w P s t = ∞ := by
  have hle : ENNReal.ofReal m * curveLength (A.pt ∘ P) s t ≤
      HigherDimLQGMetric.weightedLength (w ∘ A.val) (A.pt ∘ P) s t :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hst (fun τ hτ => hmw τ hτ)
  have hlen : curveLength (A.pt ∘ P) s t = ∞ := htop
  rw [hlen, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hm).ne', top_le_iff] at hle
  exact hle

/-- Equal weighted lengths: same hypotheses as `s20i2_len_eq`, for a weight bounded below by a
positive constant along the path. -/
theorem s20i2_weightedLen_eq {X : Type*} [TopologicalSpace X] {A A' : LSCMetric X} {V : Set X}
    (h : E24SameInternal A.toExtMetric A'.toExtMetric V) {P : ℝ → X} {s t : ℝ}
    (hP : ContinuousOn P (Icc s t)) (hV : MapsTo P (Icc s t) V) (hst : s ≤ t)
    {w : X → ℝ} {m : ℝ} (hm : 0 < m) (hmw : ∀ τ ∈ Icc s t, m ≤ w (P τ)) :
    A.toExtMetric.weightedLen w P s t = A'.toExtMetric.weightedLen w P s t := by
  by_cases hA : A.toExtMetric.len P s t < ∞
  · have hcA := LSCMetric.continuousOn_of_finite_len A hP hA
    have hlen := s20i2_len_eq h hP hV
    have hcA' := LSCMetric.continuousOn_of_finite_len A' hP (hlen ▸ hA)
    unfold ExtMetric.weightedLen HigherDimLQGMetric.weightedLength
    refine partitionSup_congr fun u v hu huv hv => ?_
    have hsub : Icc u v ⊆ Icc s t := Icc_subset_Icc hu hv
    rw [e24_curveLength_eq h (hcA.mono hsub) (hcA'.mono hsub) (hV.mono_left hsub)]
    rfl
  · rw [not_lt, top_le_iff] at hA
    have hA' : A'.toExtMetric.len P s t = ∞ := (s20i2_len_eq h hP hV) ▸ hA
    rw [s20i2_weightedLen_top _ hst hm hmw hA, s20i2_weightedLen_top _ hst hm hmw hA']

/-- Metric continuity implies ambient continuity for a path with values in a compact set
(lower semicontinuity of the metric and uniqueness of cluster points). -/
theorem s20i2_continuousOn_of_metric {X : Type*} [TopologicalSpace X] (D : LSCMetric X)
    {K : Set X} (hK : IsCompact K) {P : ℝ → X} {S : Set ℝ}
    (hP : ContinuousOn (D.toExtMetric.pt ∘ P) S) (hPK : MapsTo P S K) :
    ContinuousOn P S := by
  intro s hs
  have hmetric : Tendsto (fun τ => D (P τ, P s)) (𝓝[S] s) (𝓝 0) :=
    (tendsto_iff_edist_tendsto_0).mp (hP s hs)
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.mono self_mem_nhdsWithin fun τ hτ => hPK hτ) ?_
  intro x _ hx
  by_contra hne
  have hpos : 0 < D (x, P s) := by
    rcases eq_zero_or_pos (D (x, P s)) with h0 | h0
    · exact absurd ((D.toExtMetric.eq_zero_iff _ _).mp h0) hne
    · exact h0
  obtain ⟨δ, hδ0, hδ⟩ := exists_between hpos
  have hlsc : LowerSemicontinuous (fun y : X => D (y, P s)) :=
    D.lowerSemicontinuous.comp (continuous_id.prodMk continuous_const)
  have hfreq := hx.frequently (hlsc x δ hδ)
  have hev : ∀ᶠ τ in 𝓝[S] s, D (P τ, P s) < δ := hmetric.eventually (gt_mem_nhds hδ0)
  obtain ⟨τ, h1, h2⟩ := (hfreq.and_eventually hev).exists
  exact lt_asymm h1 h2

/-- Weighted-distance transfer in `Wi ⊆ V` (with `Wi` inside a compact set and the weight
bounded below on `Wi`): the `A'`-distance is at most the `A`-distance. -/
theorem s20i2_weightedDistOn_le {X : Type*} [TopologicalSpace X] {A A' : LSCMetric X}
    {V Wi K : Set X} (h : E24SameInternal A.toExtMetric A'.toExtMetric V) (hWV : Wi ⊆ V)
    (hK : IsCompact K) (hWK : Wi ⊆ K) {w : X → ℝ} {m : ℝ} (hm : 0 < m)
    (hmw : ∀ x ∈ Wi, m ≤ w x) (x y : X) :
    A'.toExtMetric.weightedDistOn w Wi (x, y) ≤ A.toExtMetric.weightedDistOn w Wi (x, y) := by
  rw [ExtMetric.weightedDistOn_eq_iInf_weightedLen, ExtMetric.weightedDistOn_eq_iInf_weightedLen]
  refine le_iInf fun P => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hW => ?_
  have hPc : ContinuousOn P (Icc 0 1) :=
    s20i2_continuousOn_of_metric A hK hc (hW.mono_right hWK)
  have hPV : MapsTo P (Icc 0 1) V := hW.mono_right hWV
  have hmw' : ∀ τ ∈ Icc (0 : ℝ) 1, m ≤ w (P τ) := fun τ hτ => hmw _ (hW hτ)
  by_cases hfin : A.toExtMetric.len P 0 1 < ∞
  · have hcA' : ContinuousOn (A'.toExtMetric.pt ∘ P) (Icc 0 1) :=
      LSCMetric.continuousOn_of_finite_len A' hPc ((s20i2_len_eq h hPc hPV) ▸ hfin)
    refine iInf_le_of_le P <| iInf_le_of_le hcA' <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
      iInf_le_of_le hW ?_
    rw [s20i2_weightedLen_eq h hPc hPV zero_le_one hm hmw']
  · rw [not_lt, top_le_iff] at hfin
    rw [s20i2_weightedLen_top _ zero_le_one hm hmw' hfin]
    exact le_top

/-- **Transfer of the annular event.** Two pairs of lower semicontinuous metrics with the same
internal metrics on `V`; the buffer `U`, the annulus `Wi` and the coded crossings lie in `V`,
and `Wi` lies in a compact set. Then annular success for `(E, D)` gives annular success for
`(E', D')`. -/
theorem s20i2_worksA_transfer {d : ℕ} {E E' D D' : LSCMetric (Space d)} {V : Set (Space d)}
    (hE : E24SameInternal E.toExtMetric E'.toExtMetric V)
    (hD : E24SameInternal D.toExtMetric D'.toExtMetric V)
    {U W Wi K : Set (Space d)} (hUV : U ⊆ V) (hWiV : Wi ⊆ V) (hK : IsCompact K)
    (hWiK : Wi ⊆ K) {codes : Set C(unitInterval, Space d)}
    (hcodes : ∀ γ ∈ codes, ∀ t, γ t ∈ V) {O : Set (Space d)} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (f : S20.PureProfile O) {g c b ε : ℝ}
    (hw : S20I2WorksA E.toExtMetric D.toExtMetric ξ U W Wi (S20.CodedCrossing codes) f g c b ε) :
    S20I2WorksA E'.toExtMetric D'.toExtMetric ξ U W Wi (S20.CodedCrossing codes) f g c b ε := by
  obtain ⟨-, ⟨m, hm, hmw⟩, -⟩ := S20.discount_bounds f hξ
  obtain ⟨hgain, hcon⟩ := hw
  refine ⟨?_, ?_⟩
  · intro P hP hfin
    obtain ⟨γ, hγ, hEq⟩ := hP
    have hPc : ContinuousOn P (Icc 0 1) :=
      γ.continuous.Icc_extend'.continuousOn.congr hEq
    have hPV : MapsTo P (Icc 0 1) V := fun t ht => by
      rw [hEq ht, IccExtend_of_mem _ _ ht]
      exact hcodes γ hγ _
    have hlen := s20i2_len_eq hD hPc hPV
    have hwl := s20i2_weightedLen_eq hD hPc hPV zero_le_one hm (fun τ _ => hmw (P τ))
    rw [← hlen] at hfin
    rw [← hlen, ← hwl]
    exact hgain P ⟨γ, hγ, hEq⟩ hfin
  · intro P μ hc hadm h0 h1 hvis
    have hadm' : S20.ChronologicalAdmissible D.toExtMetric (S20.discount ξ f.1) U P μ := by
      obtain ⟨hfinμ, hnull, hout, hdom⟩ := hadm
      refine ⟨hfinμ, hnull, hout, fun a b' ha hab hb hU => ?_⟩
      rw [s20i2_weightedLen_eq hD (hc.mono (Icc_subset_Icc ha hb)) (hU.mono_right hUV) hab hm
        (fun τ _ => hmw (P τ))]
      exact hdom a b' ha hab hb hU
    rcases hcon P μ hc hadm' h0 h1 hvis with hact | hin
    · left
      obtain ⟨a, t, ha, hat, ht, haU, htU, hb, hwd, rest⟩ := hact
      exact ⟨a, t, ha, hat, ht, haU, htU, hb,
        (s20i2_weightedDistOn_le hE hWiV hK hWiK hm (fun x _ => hmw x) _ _).trans_lt hwd, rest⟩
    · right
      obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hvis', hint⟩ := hin
      refine ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hvis', ?_⟩
      have heq := e24_internal_eq_of_sameInternal hWiV hE (P a) (P t)
      change internalEDist (E'.toExtMetric.pt '' Wi) (E'.toExtMetric.pt (P a))
        (E'.toExtMetric.pt (P t)) < _
      rw [heq]
      exact hint

/-! ### Locality of the annular event -/

/-- The annulus read by the annular contract, `Wi = {1/2 < ‖·‖_∞ < 4} ⊆ W`. -/
def s20i2Wi (d : ℕ) : Set (Space d) := {x | 1 / 2 < s20Rad x ∧ s20Rad x < 4}

/-- The field domain of the fibre argument, `V = {1/2 < ‖·‖_∞ < 5}`, the cubical part of
`t21r5w2VB d 5 0 1`. -/
def s20i2Vann (d : ℕ) : TopologicalSpace.Opens (Space d) :=
  ⟨{x | 1 / 2 < s20Rad x ∧ s20Rad x < 5},
    (isOpen_lt continuous_const (continuous_s20Rad d)).inter
      (isOpen_lt (continuous_s20Rad d) continuous_const)⟩

theorem s20i2_Wi_sub_W (d : ℕ) : s20i2Wi d ⊆ s20W d := fun _ hx => hx.2

theorem s20i2_Vann_le (d : ℕ) : s20i2Vann d ≤ t21r5w2VB d 5 0 1 := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  refine Or.inl ⟨?_, ?_⟩
  · change 1 / 2 < cubicalRadius (x - 0)
    rw [sub_zero]
    exact h1
  · rw [sub_zero, mul_one]
    exact h2

theorem s20i2_U_sub_Vann (d : ℕ) : s20chU d ⊆ (s20i2Vann d : Set (Space d)) :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem s20i2_Wi_sub_Vann (d : ℕ) : s20i2Wi d ⊆ (s20i2Vann d : Set (Space d)) :=
  fun _ hx => ⟨hx.1, by linarith [hx.2]⟩

theorem s20i2_codes_sub_Vann (d : ℕ) :
    ∀ γ ∈ s20chCodes d, ∀ t, γ t ∈ (s20i2Vann d : Set (Space d)) := by
  intro γ hγ t
  have h := hγ.1 t
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem s20i2_isCompact_K (d : ℕ) : IsCompact {x : Space d | s20Rad x ≤ 4} :=
  s20_isCompact_radLe 4

theorem s20i2_Wi_sub_K (d : ℕ) : s20i2Wi d ⊆ {x : Space d | s20Rad x ≤ 4} :=
  fun _ hx => hx.2.le

/-- **The annular event is local** on `t21r5w2VB p.d 5 0 1` modulo constants, for PreStrong rules
(given its null-measurability): it is constant on the fibres of the recentred field on
`V = {1/2 < ‖·‖_∞ < 5}` (`s20i2_worksA_transfer`), and the fibre criterion applies. -/
theorem s20i2_worksA_local (p : Parameters) (Ecan Dcomp : Rule p) (hE : PreStrong p Ecan)
    (hD : PreStrong p Dcomp) (f : S20.PureProfile (s20chO p.d)) (g c b ε : ℝ)
    (hmeas : NullMeasurableSet {h : Distribution p.d | S20I2WorksA (Ecan h).toExtMetric
      (Dcomp h).toExtMetric p.ξ.1 (s20chU p.d) (s20W p.d) (s20i2Wi p.d)
      (S20.CodedCrossing (s20chCodes p.d)) f g c b ε} (normLGFLaw p.d)) :
    S20I2LocalOn p.d (s20i2V0 p.d) {h : Distribution p.d | S20I2WorksA (Ecan h).toExtMetric
      (Dcomp h).toExtMetric p.ξ.1 (s20chU p.d) (s20W p.d) (s20i2Wi p.d)
      (S20.CodedCrossing (s20chCodes p.d)) f g c b ε} := by
  set Ev := {h : Distribution p.d | S20I2WorksA (Ecan h).toExtMetric
      (Dcomp h).toExtMetric p.ξ.1 (s20chU p.d) (s20W p.d) (s20i2Wi p.d)
      (S20.CodedCrossing (s20chCodes p.d)) f g c b ε} with hEv
  set V := s20i2Vann p.d with hVdef
  have hid := i11_isNormalizedLGF_id p
  obtain ⟨FD, -, hFD⟩ := hD.locality (i11Law p) id hid.1.isLGFPlusCont V
  obtain ⟨FE, -, hFE⟩ := hE.locality (i11Law p) id hid.1.isLGFPlusCont V
  let Good : Distribution p.d → Prop := fun h => sphereAvg h 1 0 = 0 ∧
    (∀ z : V × V, internal (Dcomp h) V z.1 z.2 = FD (restrictTo V h) z) ∧
    (∀ z : V × V, internal (Ecan h) V z.1 z.2 = FE (restrictTo V h) z)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hid.2, hFD, hFE] with h h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hK := s20i2_isCompact_K p.d
  obtain ⟨F, hFm, hFeq⟩ := e24_localVersion_of_fiber p (s20i2_Vann_le p.d) 0 one_pos
    (t21r5w2VB_sphere 5 0 one_pos) Ev hmeas Good hGood
    (by
      intro h h' hg hg' hrec
      have hres : restrictTo V h = restrictTo V h' := by
        have h0 := hrec
        simp only [e24Recentered, hg.1, hg'.1, neg_zero, addConst_zero] at h0
        exact h0
      have sD := s20l_sameInternal p Dcomp V FD hg.2.1 hg'.2.1 hres
      have sE := s20l_sameInternal p Ecan V FE hg.2.2 hg'.2.2 hres
      constructor
      · intro hw
        exact s20i2_worksA_transfer sE sD (s20i2_U_sub_Vann p.d) (s20i2_Wi_sub_Vann p.d) hK
          (s20i2_Wi_sub_K p.d) (s20i2_codes_sub_Vann p.d) hξ f hw
      · intro hw
        exact s20i2_worksA_transfer sE.symm sD.symm (s20i2_U_sub_Vann p.d)
          (s20i2_Wi_sub_Vann p.d) hK (s20i2_Wi_sub_K p.d) (s20i2_codes_sub_Vann p.d) hξ f hw)
  exact ⟨F, hFm, hFeq⟩

/-! ### The named input without locality, and the reduction -/

/-- **Named input (I2), annular form.** SV-20.22–.23 for the annular contract: for every level
`pr < 1` an insertion gain and a plateau constant fixed before the budget, and for every budget
`ε > 0` a countable catalog of pure profiles on `s20chO`, each `≥ c₀` on the plateau, whose
annular working events (`S20I2WorksA`, the contract read in `Wi = {1/2 < ‖·‖_∞ < 4}`) at rational
thresholds are null-measurable and cover probability `> pr`. No locality is assumed. -/
def S20AnnularCatalogInput (p : Parameters) (Ecan Dcomp : Rule p) (c₁ : ℝ) : Prop :=
  ∀ pr : ℝ≥0∞, pr < 1 → ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ F : Set (S20.PureProfile (s20chO p.d)), F.Countable ∧
      (∀ f ∈ F, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
      (∀ f ∈ F, ∀ q : {q : ℚ // 0 < q}, NullMeasurableSet
        {g : Distribution p.d | S20I2WorksA (Ecan g).toExtMetric (Dcomp g).toExtMetric p.ξ.1
          (s20chU p.d) (s20W p.d) (s20i2Wi p.d) (S20.CodedCrossing (s20chCodes p.d)) f gain c₁
          ((q.1 : ℚ) : ℝ) ε} (normLGFLaw p.d)) ∧
      pr < normLGFLaw p.d (⋃ f ∈ F, ⋃ q : {q : ℚ // 0 < q},
        {g : Distribution p.d | S20I2WorksA (Ecan g).toExtMetric (Dcomp g).toExtMetric p.ξ.1
          (s20chU p.d) (s20W p.d) (s20i2Wi p.d) (S20.CodedCrossing (s20chCodes p.d)) f gain c₁
          ((q.1 : ℚ) : ℝ) ε})

/-- **The reduction**: the annular catalog gives the local catalog of `S20I1I2Local`. -/
theorem s20i2_localCatalog_of_annular (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : PreStrong p Ecan) (hD : PreStrong p Dcomp) {c₁ : ℝ}
    (H : S20AnnularCatalogInput p Ecan Dcomp c₁) : S20LocalCatalogInput p Ecan Dcomp c₁ := by
  intro pr hpr
  obtain ⟨gain, c₀, hgain, hc₀, hall⟩ := H pr hpr
  refine ⟨gain, c₀, hgain, hc₀, fun ε hε => ?_⟩
  obtain ⟨F, hFc, hpl, hmeas, hcov⟩ := hall ε hε
  refine ⟨F, fun f q => {g : Distribution p.d | S20I2WorksA (Ecan g).toExtMetric
      (Dcomp g).toExtMetric p.ξ.1 (s20chU p.d) (s20W p.d) (s20i2Wi p.d)
      (S20.CodedCrossing (s20chCodes p.d)) f gain c₁ ((q.1 : ℚ) : ℝ) ε}, hFc, hpl,
    fun f hf q => s20i2_worksA_local p Ecan Dcomp hE hD f _ _ _ _ (hmeas f hf q),
    fun f _ q g hg => s20i2_worksA_toProfileWorks (s20i2_Wi_sub_W p.d) hg, hcov⟩

/-- **Proposition 13.42 at labels with the plateau bound and a local event (I1 + I2), from the
annular catalog** (`s20_prop1342_atLabels_local_ofCatalog` composed with the reduction). -/
theorem s20_prop1342_atLabels_local_annular (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {c₁ : ℝ}
    (H : S20AnnularCatalogInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          S20I2LocalOn p.d (t21r5w2VB p.d 5 z r) Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d) ((s20chAff hr z).toEquiv.symm ∘ P'))
                (s21Unit p r z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
                (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
                (s21Unit p r z g * b) (s21Unit p r z g * ε) :=
  s20_prop1342_atLabels_local_ofCatalog p hE hD
    (s20i2_localCatalog_of_annular p hE.2.1 hD.2.1 H) hpr

/-- **The consumer's form from the annular catalog** (`s20_prop1342_atLabels_localClause_ofCatalog`
composed with the reduction): `T21R5W2LocalClause p 5` for the label events at `(z, 64^j)`
with marginal `1 − pr`, the plateau bound in `cubicalRadius` form, and `T21R5S20Works`'s body. -/
theorem s20_prop1342_atLabels_localClause_annular (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {c₁ : ℝ}
    (H : S20AnnularCatalogInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ y, 17 / 10 ≤ cubicalRadius y → cubicalRadius y ≤ 23 / 10 →
          c₀ ≤ f.1 y) ∧
        ∃ Ev : Space p.d → ℤ → Set (Distribution p.d),
          T21R5W2LocalClause p 5 (fun g z j => g ∈ Ev z j) (1 - pr.toReal) ∧
          ∀ (z : Space p.d) (j : ℤ), ∀ g ∈ Ev z j, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff (s20i2_pos64 j) z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff (s20i2_pos64 j) z).toEquiv.symm ∘ P'))
                (s21Unit p ((64 : ℝ) ^ j) z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff (s20i2_pos64 j) z).symm)
                (f.1 ∘ (s20chAff (s20i2_pos64 j) z).symm)
                (s20chAff (s20i2_pos64 j) z '' s20chU p.d)
                (s20chAff (s20i2_pos64 j) z '' s20W p.d) c₁
                (s21Unit p ((64 : ℝ) ^ j) z g * b) (s21Unit p ((64 : ℝ) ^ j) z g * ε) :=
  s20_prop1342_atLabels_localClause_ofCatalog p hE hD
    (s20i2_localCatalog_of_annular p hE.2.1 hD.2.1 H) hpr

end PositiveQMetric

#print axioms PositiveQMetric.s20i2_worksA_toProfileWorks
#print axioms PositiveQMetric.s20i2_curveLength_le
#print axioms PositiveQMetric.s20i2_len_eq
#print axioms PositiveQMetric.s20i2_weightedLen_top
#print axioms PositiveQMetric.s20i2_weightedLen_eq
#print axioms PositiveQMetric.s20i2_continuousOn_of_metric
#print axioms PositiveQMetric.s20i2_weightedDistOn_le
#print axioms PositiveQMetric.s20i2_worksA_transfer
#print axioms PositiveQMetric.s20i2_Vann_le
#print axioms PositiveQMetric.s20i2_worksA_local
#print axioms PositiveQMetric.s20i2_localCatalog_of_annular
#print axioms PositiveQMetric.s20_prop1342_atLabels_local_annular
#print axioms PositiveQMetric.s20_prop1342_atLabels_localClause_annular
