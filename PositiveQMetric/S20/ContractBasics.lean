import PositiveQMetric.S20.B_Inputs
import PositiveQMetric.S16.TreeRoutes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Chronological path calculus for the pure-discount contract

Helpers for SV-20.17–SV-20.21 (Proposition 13.42, paper pp. 92–94, text lines
4895–4944): first and last contact times, radial crossing times, length bounds and
metric continuity from local length domination by a finite nonatomic measure, and
weighted access/tree-route bounds. The contract vocabulary
(`ChronologicalAdmissible`, `ActiveWithOwnCharge`) is the shared one of
`S20/B_Inputs.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-! ### First and last contact times -/

/-- The first time in `[a,b]` at which a continuous path meets a closed set. -/
theorem s20_first_time {X : Type*} [TopologicalSpace X] {P : ℝ → X} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) {Z : Set X} (hZ : IsClosed Z)
    (hmeet : ∃ t ∈ Icc a b, P t ∈ Z) :
    ∃ τ ∈ Icc a b, P τ ∈ Z ∧ ∀ t ∈ Ico a τ, P t ∉ Z := by
  have hS : IsCompact (Icc a b ∩ P ⁻¹' Z) :=
    isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hZ)
      inter_subset_left
  obtain ⟨t₀, ht₀, hPt₀⟩ := hmeet
  obtain ⟨τ, hτ, hmin⟩ := hS.exists_isLeast ⟨t₀, ht₀, hPt₀⟩
  refine ⟨τ, hτ.1, hτ.2, fun t ht hPt => ?_⟩
  have := hmin ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, hPt⟩
  linarith [ht.2]

/-- The last time in `[a,b]` at which a continuous path meets a closed set. -/
theorem s20_last_time {X : Type*} [TopologicalSpace X] {P : ℝ → X} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) {Z : Set X} (hZ : IsClosed Z)
    (hmeet : ∃ t ∈ Icc a b, P t ∈ Z) :
    ∃ τ ∈ Icc a b, P τ ∈ Z ∧ ∀ t ∈ Ioc τ b, P t ∉ Z := by
  have hS : IsCompact (Icc a b ∩ P ⁻¹' Z) :=
    isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hZ)
      inter_subset_left
  obtain ⟨t₀, ht₀, hPt₀⟩ := hmeet
  obtain ⟨τ, hτ, hmax⟩ := hS.exists_isGreatest ⟨t₀, ht₀, hPt₀⟩
  refine ⟨τ, hτ.1, hτ.2, fun t ht hPt => ?_⟩
  have := hmax ⟨⟨hτ.1.1.trans ht.1.le, ht.2⟩, hPt⟩
  linarith [ht.1]

/-- Downward radial crossing: if `g ≥ r₁` at `a` and `g ≤ r₀ < r₁` at `b`, there is a
subinterval `[α,β] ⊆ [a,b]` on which `r₀ ≤ g ≤ r₁`, with `g α = r₁`, `g β = r₀`. -/
theorem s20_down_crossing {g : ℝ → ℝ} {a b r₀ r₁ : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hr : r₀ < r₁) (ha : r₁ ≤ g a) (hb : g b ≤ r₀) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ g α = r₁ ∧ g β = r₀ ∧
      ∀ t ∈ Icc α β, r₀ ≤ g t ∧ g t ≤ r₁ := by
  -- last time with `g ≥ r₁`
  obtain ⟨α, hα, hgα, hafter⟩ := s20_last_time (Z := Ici r₁) hg isClosed_Ici
    ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hαb : α < b := by
    rcases eq_or_lt_of_le hα.2 with h | h
    · subst h; exact absurd (le_trans hgα hb) (not_le.mpr hr)
    · exact h
  obtain ⟨β, hβ, hgβ, hbefore⟩ := s20_first_time (Z := Iic r₀) (a := α) (b := b)
    (hg.mono (Icc_subset_Icc hα.1 le_rfl)) isClosed_Iic ⟨b, ⟨hαb.le, le_rfl⟩, hb⟩
  have hαβ : α < β := by
    rcases eq_or_lt_of_le hβ.1 with h | h
    · subst h; exact absurd (le_trans (mem_Ici.mp hgα) hgβ) (not_le.mpr hr)
    · exact h
  -- `g α = r₁`: points just after `α` have `g < r₁`
  have hgα' : g α = r₁ := by
    apply le_antisymm _ hgα
    have hc : ContinuousWithinAt g (Ioc α b) α :=
      (hg α ⟨hα.1, hαb.le⟩).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hα.1 le_rfl))
    have hne : (𝓝[Ioc α b] α).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hαb.ne]
      exact ⟨le_rfl, hαb.le⟩
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht =>
      (not_le.mp (hafter t ht)).le)
  have hgβ' : g β = r₀ := by
    apply le_antisymm hgβ
    have hc : ContinuousWithinAt g (Ico α β) β :=
      (hg β ⟨hα.1.trans hβ.1, hβ.2⟩).mono (Ico_subset_Icc_self.trans
        (Icc_subset_Icc hα.1 hβ.2))
    have hne : (𝓝[Ico α β] β).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hαβ.ne]
      exact ⟨hαβ.le, le_rfl⟩
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht =>
      (not_le.mp (hbefore t ht)).le)
  refine ⟨α, β, hα.1, hαβ, hβ.2, hgα', hgβ', fun t ht => ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hgβ']
    · exact (not_le.mp (hbefore t ⟨ht.1, h⟩)).le
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hgα']
    · exact (not_le.mp (hafter t ⟨h, ht.2.trans hβ.2⟩)).le

/-- Upward radial crossing, the time reversal of `s20_down_crossing`. -/
theorem s20_up_crossing {g : ℝ → ℝ} {a b r₀ r₁ : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hr : r₀ < r₁) (ha : g a ≤ r₀) (hb : r₁ ≤ g b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ g α = r₀ ∧ g β = r₁ ∧
      ∀ t ∈ Icc α β, r₀ ≤ g t ∧ g t ≤ r₁ := by
  have hg' : ContinuousOn (fun t => g (a + b - t)) (Icc a b) :=
    hg.comp (continuousOn_const.sub continuousOn_id) (fun t ht => ⟨by linarith [ht.2],
      by linarith [ht.1]⟩)
  obtain ⟨α, β, hα, hαβ, hβ, hgα, hgβ, hbetween⟩ := s20_down_crossing hab hg' hr
    (by simpa using hb) (by simpa using ha)
  refine ⟨a + b - β, a + b - α, by linarith, by linarith, by linarith, hgβ, hgα, ?_⟩
  intro t ht
  have := hbetween (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using this

/-! ### Length domination by a chronological measure -/

/-- Local domination and a positive lower weight bound control the original length. -/
theorem s20_len_le_of_admissible {X : Type*} (D : ExtMetric X) {w : X → ℝ} {U : Set X}
    {P : ℝ → X} {μ : Measure ℝ} (hadm : S20.ChronologicalAdmissible D w U P μ)
    {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hU : MapsTo P (Icc a b) U)
    (hw : ∀ t ∈ Icc a b, m ≤ w (P t)) :
    ENNReal.ofReal m * D.len P a b ≤ μ (Icc a b) :=
  (HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength (w := w ∘ D.val)
    (P := D.pt ∘ P) hab hw).trans (hadm.2.2.2 a b ha hab hb hU)

/-- Metric continuity along a locally dominated path (blueprint SV-20.22: "this also
gives metric continuity locally along an admissible path"). -/
theorem s20_isCurve_of_admissible {X : Type*} (D : ExtMetric X) {w : X → ℝ} {U : Set X}
    {P : ℝ → X} {μ : Measure ℝ} (hadm : S20.ChronologicalAdmissible D w U P μ)
    {a b m : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hU : MapsTo P (Icc a b) U) (hw : ∀ t ∈ Icc a b, m ≤ w (P t)) :
    D.IsCurve P a b := by
  obtain ⟨hfin, hnull, hsupp, hdom⟩ := hadm
  refine ⟨hab, fun t₀ ht₀ => ?_⟩
  rw [ContinuousWithinAt, EMetric.tendsto_nhds]
  intro ε hε
  -- `μ(Icc (t₀-δ) (t₀+δ)) → 0`
  have hlim := tendsto_measure_Icc μ t₀
  have hm' : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hεm : 0 < ε * ENNReal.ofReal m := ENNReal.mul_pos hε.ne' hm'
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (gt_mem_nhds hεm))
  filter_upwards [inter_mem_nhdsWithin (Icc a b) (Metric.ball_mem_nhds t₀ (half_pos hδ))]
    with t ht
  obtain ⟨htI, htball⟩ := ht
  have hdist : |t - t₀| < δ / 2 := by simpa [Real.dist_eq] using htball
  set lo := min t t₀
  set hi := max t t₀
  have hlo : a ≤ lo := le_min htI.1 ht₀.1
  have hhi : hi ≤ b := max_le htI.2 ht₀.2
  have hlohi : lo ≤ hi := min_le_max
  have hlen : ENNReal.ofReal m * D.len P lo hi ≤ μ (Icc lo hi) :=
    s20_len_le_of_admissible D ⟨hfin, hnull, hsupp, hdom⟩ (ha.trans hlo) hlohi (hhi.trans hb)
      (fun s hs => hU ⟨hlo.trans hs.1, hs.2.trans hhi⟩)
      (fun s hs => hw s ⟨hlo.trans hs.1, hs.2.trans hhi⟩)
  have hsub : Icc lo hi ⊆ Icc (t₀ - δ / 2) (t₀ + δ / 2) := by
    have habs := abs_lt.mp hdist
    apply Icc_subset_Icc
    · exact le_min (by linarith) (by linarith)
    · exact max_le (by linarith) (by linarith)
  have hμ : μ (Icc lo hi) < ε * ENNReal.ofReal m := by
    refine (measure_mono hsub).trans_lt ?_
    have := hsmall (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    exact this
  have hedist : edist ((D.pt ∘ P) t) ((D.pt ∘ P) t₀) ≤ D.len P lo hi := by
    change D (P t, P t₀) ≤ _
    rcases le_total t t₀ with h | h
    · simp only [lo, hi, min_eq_left h, max_eq_right h]
      exact D.le_len P h
    · simp only [lo, hi, min_eq_right h, max_eq_left h]
      rw [D.comm]
      exact D.le_len P h
  calc edist ((D.pt ∘ P) t) ((D.pt ∘ P) t₀) ≤ D.len P lo hi := hedist
    _ < ε := by
      by_contra hge
      push_neg at hge
      have := (mul_le_mul_right hge (ENNReal.ofReal m)).trans hlen
      rw [mul_comm] at this
      exact absurd hμ (not_lt.mpr this)

/-! ### Weighted access and tree routes -/

/-- An access of internal cost `< η` in `H ⊆ W` has weighted cost `< η` for weights `≤ 1`. -/
theorem s20_weighted_access_le {X : Type*} (E : ExtMetric X) {w : X → ℝ} {H W : Set X}
    (hHW : H ⊆ W) (hw1 : ∀ x, w x ≤ 1) (x y : H) :
    E.weightedDistOn w W (x, y) ≤ E.internal H (x, y) := by
  calc E.weightedDistOn w W (x, y) ≤ E.weightedDistOn w H (x, y) :=
        E.weightedDistOn_anti w hHW _
    _ ≤ E.weightedDistOn (fun _ => (1 : ℝ)) H (x, y) :=
        E.weightedDistOn_mono_weight H (fun z _ => hw1 z) _
    _ = E.internal H (x, y) := by
        rw [E.weightedDistOn_const H zero_lt_one x y, ENNReal.ofReal_one, one_mul]

/-- A tree route of original length at most `L`, on which the weight is at most `lam`,
has weighted cost at most `lam * L`. -/
theorem s20_weighted_route_le {X : Type*} (E : ExtMetric X) {w : X → ℝ} {T W : Set X}
    (hTW : T ⊆ W) {lam : ℝ} (hwT : ∀ x ∈ T, w x ≤ lam) {L : ℝ≥0∞}
    (hroutes : S16CarrierRoutes E T L) {x y : X} (hx : x ∈ T) (hy : y ∈ T) :
    E.weightedDistOn w W (x, y) ≤ ENNReal.ofReal lam * L := by
  obtain ⟨Q, hQT, hQL⟩ := hroutes x hx y hy
  let P : ℝ → X := fun t => E.val (Q.extend t)
  have hP : E.IsCurve P 0 1 := ⟨zero_le_one, Q.continuous_extend.continuousOn⟩
  have hPW : MapsTo P (Icc (0 : ℝ) 1) W := fun t _ => hTW (hQT _)
  have h0 : P 0 = x := by simp [P]
  have h1 : P 1 = y := by simp [P]
  calc E.weightedDistOn w W (x, y) = E.weightedDistOn w W (P 0, P 1) := by rw [h0, h1]
    _ ≤ E.weightedLen w P 0 1 := E.weightedDistOn_le_weightedLen w W hP hPW
    _ ≤ ENNReal.ofReal lam * E.len P 0 1 :=
        HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
          (w := w ∘ E.val) (P := E.pt ∘ P) (fun t _ => hwT _ (hQT _))
    _ ≤ ENNReal.ofReal lam * L := mul_le_mul_right hQL _

/-- Access–tree–access: two path points with accesses `< η₁`, `< η₂` to tree points
`k₁, k₂` (accesses in `H₁, H₂ ⊆ W`) have weighted distance in `W` at most
`η₁ + lam·L + η₂`. -/
theorem s20_weighted_access_tree_access {X : Type*} (E : ExtMetric X) {w : X → ℝ}
    {T W H₁ H₂ : Set X} (hTW : T ⊆ W) (hH₁ : H₁ ⊆ W) (hH₂ : H₂ ⊆ W)
    (hw1 : ∀ x, w x ≤ 1) {lam : ℝ} (hwT : ∀ x ∈ T, w x ≤ lam) {L : ℝ≥0∞}
    (hroutes : S16CarrierRoutes E T L) {p q k₁ k₂ : X} (hk₁ : k₁ ∈ T) (hk₂ : k₂ ∈ T)
    (hp : p ∈ H₁) (hk₁H : k₁ ∈ H₁) (hq : q ∈ H₂) (hk₂H : k₂ ∈ H₂) {η₁ η₂ : ℝ≥0∞}
    (hacc₁ : E.internal H₁ (⟨p, hp⟩, ⟨k₁, hk₁H⟩) ≤ η₁)
    (hacc₂ : E.internal H₂ (⟨k₂, hk₂H⟩, ⟨q, hq⟩) ≤ η₂) :
    E.weightedDistOn w W (p, q) ≤ η₁ + ENNReal.ofReal lam * L + η₂ := by
  have h1 : E.weightedDistOn w W (p, k₁) ≤ η₁ :=
    (s20_weighted_access_le E hH₁ hw1 ⟨p, hp⟩ ⟨k₁, hk₁H⟩).trans hacc₁
  have h2 : E.weightedDistOn w W (k₁, k₂) ≤ ENNReal.ofReal lam * L :=
    s20_weighted_route_le E hTW hwT hroutes hk₁ hk₂
  have h3 : E.weightedDistOn w W (k₂, q) ≤ η₂ :=
    (s20_weighted_access_le E hH₂ hw1 ⟨k₂, hk₂H⟩ ⟨q, hq⟩).trans hacc₂
  calc E.weightedDistOn w W (p, q)
      ≤ E.weightedDistOn w W (p, k₁) + E.weightedDistOn w W (k₁, q) :=
        HigherDimLQGMetric.weylDistOn_triangle (w := w ∘ E.val) (S := E.pt '' W) _ _ _
    _ ≤ E.weightedDistOn w W (p, k₁) + (E.weightedDistOn w W (k₁, k₂) +
          E.weightedDistOn w W (k₂, q)) :=
        add_le_add le_rfl (HigherDimLQGMetric.weylDistOn_triangle (w := w ∘ E.val) (S := E.pt '' W) _ _ _)
    _ ≤ η₁ + (ENNReal.ofReal lam * L + η₂) := add_le_add h1 (add_le_add h2 h3)
    _ = η₁ + ENNReal.ofReal lam * L + η₂ := (add_assoc _ _ _).symm

#print axioms s20_first_time
#print axioms s20_last_time
#print axioms s20_down_crossing
#print axioms s20_up_crossing
#print axioms s20_len_le_of_admissible
#print axioms s20_isCurve_of_admissible
#print axioms s20_weighted_access_tree_access

end PositiveQMetric
