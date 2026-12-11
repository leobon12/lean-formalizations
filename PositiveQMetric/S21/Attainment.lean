import PositiveQMetric.S21.EndpointProblems
import PositiveQMetric.S18.Constrained
import LQGMetric.Metric.CurveNatural
import LQGMetric.Metric.LengthSpace

/-!
# SV-21.7: attainment of the compact endpoint problem

Lemma 13.45, paper p. 95, text lines 5020–5030 (SV-21.7 of the blueprint):
for compact `K` and closed endpoint sets `K₁, K₂ ⊆ K` with finite constrained
distance `L = D[K](K₁,K₂)`, the infimum is attained by a constrained curve with
endpoints in `K₁`, `K₂` and `D`-speed at most `L` on `[0,1]`; it is a
constrained geodesic of length exactly `L`.

The proof is the compact ambient extraction of SV-13.10
(`S13.exists_minimizing_speed_path`), adapted to the closed constraint and to
set-valued endpoints: the sets of maps `unitInterval → K` with endpoints in
`K₁`, `K₂` and speed at most `L + 1/(n+1)` are closed in the compact product
(lower semicontinuity of `D`), nonempty (near-minimizing constrained curves,
reparametrized at constant speed) and decreasing. We do not assume that a
global geodesic stays in `K`. No selector measurability (Appendix A.8) is
claimed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X : Type*} [MetricSpace X]

/-- **SV-21.7, compact extraction.** -/
theorem s21_exists_constrained_minimizing_path (D : LSCMetric X) {K K₁ K₂ : Set X}
    (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK₁K : K₁ ⊆ K)
    (hK₂K : K₂ ⊆ K) (hfin : s21SetDist D.toExtMetric K K₁ K₂ < ⊤) :
    ∃ P : unitInterval → K, (P 0 : X) ∈ K₁ ∧ (P 1 : X) ∈ K₂ ∧
      ∀ s t, D (P s, P t) ≤ s21SetDist D.toExtMetric K K₁ K₂ * edist s t := by
  set L := s21SetDist D.toExtMetric K K₁ K₂ with hLdef
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  let c : ℕ → ℝ≥0∞ := fun n => L + ENNReal.ofReal (δ n)
  let A : ℕ → Set (unitInterval → K) := fun n =>
    {P | (P 0 : X) ∈ K₁ ∧ (P 1 : X) ∈ K₂ ∧ ∀ s t, D (P s, P t) ≤ c n * edist s t}
  have hclosed : ∀ n, IsClosed (A n) := by
    intro n
    refine (hK₁.preimage (by fun_prop)).inter ((hK₂.preimage (by fun_prop)).inter ?_)
    change IsClosed {P : unitInterval → K | ∀ s t, D (P s, P t) ≤ c n * edist s t}
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
    exact (D.lowerSemicontinuous.comp
      (show Continuous (fun P : unitInterval → K => ((P s : X), (P t : X))) by
        fun_prop)).isClosed_preimage _
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    have hless : L < c n := ENNReal.lt_add_right hfin.ne
      (ENNReal.ofReal_pos.mpr (hδpos n)).ne'
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ K₁, ∃ y ∈ K₂,
        internalEDist (D.toExtMetric.pt '' K) (D.toExtMetric.pt x) (D.toExtMetric.pt y) < c n := by
      simpa only [hLdef, s21SetDist, iInf_lt_iff, exists_prop] using hless
    obtain ⟨P, a, b, hP, hPK, ha, hb, hlen⟩ := exists_constrained_curve_lt D.toExtMetric K
      (⟨x, hK₁K hx⟩, ⟨y, hK₂K hy⟩) hxy
    obtain ⟨γ, hγlen, htrace⟩ := exists_path_of_curve hP.1 hP.2
    have hcfin : c n < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩
    have hγfin : pathLength γ ≠ ⊤ := by
      rw [hγlen]; exact (hlen.trans hcfin).ne
    obtain ⟨ζ, hζlen, hζtrace, hζlip⟩ := exists_lipschitz_path γ hγfin
    have hζK : ∀ t, D.toExtMetric.val (ζ t) ∈ K := by
      intro t
      obtain ⟨s, hs, hst⟩ := htrace (hζtrace (mem_range_self t))
      have hpoint : P s = D.toExtMetric.val (ζ t) := congrArg D.toExtMetric.val hst
      rw [← hpoint]
      exact hPK hs
    refine ⟨fun t => ⟨D.toExtMetric.val (ζ t), hζK t⟩, ?_, ?_, ?_⟩
    · change D.toExtMetric.val (ζ 0) ∈ K₁
      rw [ζ.source]
      change P a ∈ K₁
      rw [ha]; exact hx
    · change D.toExtMetric.val (ζ 1) ∈ K₂
      rw [ζ.target]
      change P b ∈ K₂
      rw [hb]; exact hy
    · intro s t
      have h := hζlip s t
      rw [ENNReal.coe_toNNReal hγfin, hγlen] at h
      exact h.trans (mul_le_mul' hlen.le le_rfl)
  have hdec : ∀ n, A (n + 1) ⊆ A n := by
    intro n P hP
    refine ⟨hP.1, hP.2.1, fun s t => (hP.2.2 s t).trans ?_⟩
    apply mul_le_mul' _ le_rfl
    apply add_le_add le_rfl
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hdec hne (hclosed 0).isCompact hclosed
  have hPn : ∀ n, P ∈ A n := mem_iInter.mp hP
  refine ⟨P, (hPn 0).1, (hPn 0).2.1, fun s t => ?_⟩
  have hlim : Tendsto (fun n => c n * edist s t) atTop (𝓝 (L * edist s t)) := by
    have hδ : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa [δ] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc : Tendsto c atTop (𝓝 L) := by
      simpa [c] using tendsto_const_nhds.add hδ
    exact ENNReal.Tendsto.mul_const hc (Or.inr (by simp))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => (hPn n).2.2 s t)

/-- **SV-21.7, attainment.** The extracted path, extended to `ℝ` by clamping,
is a constrained curve in `K` from `K₁` to `K₂` whose `D`-length and constrained
endpoint distance both equal `L = D[K](K₁,K₂)`: a constrained geodesic
realizing the endpoint problem. -/
theorem s21_exists_constrained_geodesic (D : LSCMetric X) {K K₁ K₂ : Set X}
    (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK₁K : K₁ ⊆ K)
    (hK₂K : K₂ ⊆ K) (hfin : s21SetDist D.toExtMetric K K₁ K₂ < ⊤) :
    ∃ Q : ℝ → K, (Q 0 : X) ∈ K₁ ∧ (Q 1 : X) ∈ K₂ ∧
      ConstrainedGeodesic D.toExtMetric K Q 0 1 ∧
      D.toExtMetric.len (fun t => (Q t : X)) 0 1 = s21SetDist D.toExtMetric K K₁ K₂ := by
  set L := s21SetDist D.toExtMetric K K₁ K₂ with hLdef
  obtain ⟨P, hP0, hP1, hspeed⟩ :=
    s21_exists_constrained_minimizing_path D hK hK₁ hK₂ hK₁K hK₂K hfin
  let Q : ℝ → K := fun t => P (projIcc 0 1 zero_le_one t)
  have hQ0 : Q 0 = P 0 := by simp [Q]
  have hQ1 : Q 1 = P 1 := by simp [Q]
  have hLip : LipschitzOnWith L.toNNReal (D.toExtMetric.pt ∘ fun t => (Q t : X)) (Icc 0 1) := by
    intro s hs t ht
    change D ((Q s : X), (Q t : X)) ≤ _
    have hQs : Q s = P ⟨s, hs⟩ := by simp [Q, projIcc_of_mem zero_le_one hs]
    have hQt : Q t = P ⟨t, ht⟩ := by simp [Q, projIcc_of_mem zero_le_one ht]
    rw [hQs, hQt, ENNReal.coe_toNNReal hfin.ne]
    exact (hspeed ⟨s, hs⟩ ⟨t, ht⟩).trans_eq (by rw [Subtype.edist_eq])
  have hcurve : D.toExtMetric.IsCurve (fun t => (Q t : X)) 0 1 := ⟨zero_le_one, hLip.continuousOn⟩
  have hlen_le : D.toExtMetric.len (fun t => (Q t : X)) 0 1 ≤ L := by
    calc D.toExtMetric.len (fun t => (Q t : X)) 0 1
        = eVariationOn ((D.toExtMetric.pt ∘ fun t => (Q t : X)) ∘ id) (Icc 0 1) := rfl
      _ ≤ (L.toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
          hLip.comp_eVariationOn_le (mapsTo_id _)
      _ = L := by rw [eVariationOn_id_Icc, ENNReal.coe_toNNReal hfin.ne]; simp
  have hint_ge : L ≤ D.toExtMetric.internal K (Q 0, Q 1) := by
    have hm0 : (Q 0 : X) ∈ K₁ := by rw [hQ0]; exact hP0
    have hm1 : (Q 1 : X) ∈ K₂ := by rw [hQ1]; exact hP1
    exact (iInf₂_le _ hm0).trans (iInf₂_le _ hm1)
  have hint_le : D.toExtMetric.internal K (Q 0, Q 1) ≤ D.toExtMetric.len (fun t => (Q t : X)) 0 1 :=
    D.toExtMetric.internal_le_len K hcurve (fun t _ => (Q t).2)
  have hlen : D.toExtMetric.len (fun t => (Q t : X)) 0 1 = L :=
    le_antisymm hlen_le (hint_ge.trans hint_le)
  refine ⟨Q, by rw [hQ0]; exact hP0, by rw [hQ1]; exact hP1, ⟨hcurve, ?_⟩, hlen⟩
  exact le_antisymm (hlen ▸ hint_ge) hint_le

end PositiveQMetric

#print axioms PositiveQMetric.s21_exists_constrained_minimizing_path
#print axioms PositiveQMetric.s21_exists_constrained_geodesic
