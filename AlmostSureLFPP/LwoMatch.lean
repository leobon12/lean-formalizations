import AlmostSureLFPP.LwoCurve

/-!
# Step C10b, part 4: local match is coded

The partner has to attain the bound `(1+ζ) len P + ζ`, so an infimum over the open buffer is not enough: the partner is asked in one compact set `F n` of an exhaustion, where the infimum is attained (`partner_iff`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Lwo
variable {d : ℕ}

local instance lwoSecondMet'' : SecondCountableTopology (LSCMetric (Space d)) := by
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := by
    let _ : MetricSpace (LSC d) := metrizableSpaceMetric _
    infer_instance
  exact LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

/-- two small vectors -/
abbrev Bx (d : ℕ) (e : ℝ) : Type := cbox (0 : Space d) e × cbox (0 : Space d) e

/-- the ends of the curve, moved by the two vectors -/
def ends (e : ℝ) (q : (Sp d × (C(I, Space d) × ℝ)) × Bx d e) : Sp d × (Space d × Space d) := (q.1.1, (q.1.2.1 0 + (q.2.1 : Space d), q.1.2.1 1 + (q.2.2 : Space d)))

theorem continuous_ends (e : ℝ) : Continuous (ends (d := d) e) := by
  have c0 : ∀ s : I, Continuous fun q : (Sp d × (C(I, Space d) × ℝ)) × Bx d e => q.1.2.1 s := fun s => (continuous_eval_const s).comp (by fun_prop)
  exact (by fun_prop : Continuous fun q : (Sp d × (C(I, Space d) × ℝ)) × Bx d e => q.1.1).prodMk (((c0 0).add (by fun_prop)).prodMk ((c0 1).add (by fun_prop)))

/-- the distance in `K` between the `e`-boxes about the ends of the curve -/
def gapE (K : Set (Space d)) (e : ℝ) (q : Sp d × (C(I, Space d) × ℝ)) : ℝ≥0∞ := ⨅ t : Bx d e, NonposCharge.intDist (ends e (q, t)).1.toExtMetric K (ends e (q, t)).2.1 (ends e (q, t)).2.2

local instance lwoCompactBox (e : ℝ) : CompactSpace (cbox (0 : Space d) e) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)

theorem measurable_gapE {K : Set (Space d)} (hK : IsCompact K) (e : ℝ) : Measurable (gapE (d := d) K e) := measurable_inf hK (continuous_ends e)

theorem partner_iff {F : ℕ → Set (Space d)} {U : Set (Space d)} (hF : ∀ n, IsCompact (F n)) (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) {N : Sp d} (hN : IsLocallyRegular N.toExtMetric) (f : C(I, Space d) × ℝ) (e : ℝ) {B : ℝ≥0∞} (hB : B ≠ ∞) :
    (∃ n, gapE (F n) e (N, f) ≤ B) ↔ ∃ (P' : ℝ → Space d) (a' b' : ℝ), FinCurve N.toExtMetric U P' a' b' ∧ P' a' ∈ cbox (f.1 0) e ∧ P' b' ∈ cbox (f.1 1) e ∧ N.toExtMetric.len P' a' b' ≤ B := by
  constructor
  · rintro ⟨n, hn⟩
    have hne : Nonempty (Bx d e) := by
      by_contra hY
      have : IsEmpty (Bx d e) := not_nonempty_iff.1 hY
      exact hB (top_le_iff.1 ((iInf_of_empty _).symm.le.trans hn))
    have hl : LowerSemicontinuous fun t : Bx d e => NonposCharge.intDist (ends e ((N, f), t)).1.toExtMetric (F n) (ends e ((N, f), t)).2.1 (ends e ((N, f), t)).2.2 :=
      (lsc_internal_joint (hF n)).comp ((continuous_ends e).comp (by fun_prop : Continuous fun t : Bx d e => ((N, f), t)))
    obtain ⟨t, -, ht⟩ := LowerSemicontinuousOn.exists_isMinOn (s := univ) univ_nonempty isCompact_univ (hl.lowerSemicontinuousOn _)
    have hle : NonposCharge.intDist N.toExtMetric (F n) (f.1 0 + t.1) (f.1 1 + t.2) ≤ B := (le_iInf fun t' => ht (mem_univ t')).trans hn
    obtain ⟨P, a, b, hP, hPF, ha, hb, hlen⟩ := exists_geodesic_compact hN (hF n) (hle.trans_lt hB.lt_top)
    refine ⟨P, a, b, ⟨hP, hlen ▸ ne_top_of_le_ne_top hB hle, fun s hs => h1 n (hPF hs)⟩, ?_, ?_, hlen.le.trans hle⟩
    · rw [ha]; intro i; simpa using t.1.2 i
    · rw [hb]; intro i; simpa using t.2.2 i
  · rintro ⟨P, a, b, hP, ha, hb, hlen⟩
    obtain ⟨n, hn⟩ := h2 _ (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hN hP.curve)) (image_subset_iff.2 hP.mapsTo)
    refine ⟨n, (iInf_le_of_le (⟨P a - f.1 0, fun i => by simpa using ha i⟩, ⟨P b - f.1 1, fun i => by simpa using hb i⟩) ?_).trans hlen⟩
    simpa [ends] using Proofs.intDist_le_len hP.curve (mapsTo_iff_image_subset.2 hn)

theorem cod_lm (cap η ζ : ℝ) : Cod fun F G : ExtMetric (Space d) => LocalMatch F G 1 1 0 1 cap η ζ := by
  obtain ⟨F, hF, h1, h2⟩ := exists_exhaustion (isOpen_buf (0 : Space d) 1)
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ≥0∞, B = fun L => ENNReal.ofReal ((1 + ζ) * (1 / 1)) * ENNReal.ofReal L + ENNReal.ofReal (ζ * 1) := ⟨_, rfl⟩
  have hBm : Measurable B := by rw [hB]; fun_prop
  have hBt : ∀ L, B L ≠ ∞ := fun L => by rw [hB]; exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  let S : Set ((Sp d × Sp d) × (C(I, Space d) × ℝ)) := {q | Ar 0 1 q.1.1.toExtMetric q.2} ∩ ({q | ENNReal.ofReal q.2.2 ≤ ENNReal.ofReal (cap * 1)} ∩ ⋂ n, {q | B q.2.2 < gapE (F n) (η * 1) (q.1.2, q.2)})
  have hS : MeasurableSet S := by
    have m1 := ((isClosed_Ar (0 : Space d) 1).preimage (f := fun q : (Sp d × Sp d) × (C(I, Space d) × ℝ) => (q.1.1, q.2)) (by fun_prop)).measurableSet
    have m2 : Measurable fun q : (Sp d × Sp d) × (C(I, Space d) × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
    exact m1.inter ((measurableSet_le (ENNReal.measurable_ofReal.comp m2) measurable_const).inter (.iInter fun n => measurableSet_lt (hBm.comp m2)
      ((measurable_gapE (hF n) _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  refine ⟨_, (An.of_meas hS).proj, fun M N hM hN => ?_⟩
  have key := fun f : C(I, Space d) × ℝ => partner_iff hF h1 h2 hN f (η * 1) (hBt f.2)
  constructor
  · rintro ⟨f, g₁, hc, hlt⟩ H
    obtain ⟨a₁, l₁⟩ := Ar.isArm g₁
    obtain ⟨P', a', b', k1, k2, k3, k4⟩ := H _ _ _ a₁ (l₁.trans hc)
    rw [IccExtend_left] at k2
    rw [IccExtend_right] at k3
    obtain ⟨n, hn⟩ := (key f).2 ⟨P', a', b', k1, k2, k3, k4.trans (by rw [hB]; dsimp only; gcongr)⟩
    exact absurd hn (not_le.2 (mem_iInter.1 hlt n))
  · intro H
    simp only [LocalMatch, not_forall] at H
    obtain ⟨P, a, b, hP, hl, hno⟩ := H
    obtain ⟨f, g₁, -, f0, f1⟩ := exists_Ar hM hP
    have el := ENNReal.ofReal_toReal hP.finite
    refine ⟨(f, _), g₁, el.le.trans hl, mem_iInter.2 fun n => ?_⟩
    by_contra hcon
    obtain ⟨P', a', b', k1, k2, k3, k4⟩ := (key (f, _)).1 ⟨n, not_lt.1 hcon⟩
    exact hno ⟨P', a', b', k1, f0 ▸ k2, f1 ▸ k3, by simpa only [hB, el] using k4⟩

end AlmostSureLFPP.Lwo
