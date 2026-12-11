import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.Metric.Internal
import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.S15.Contacts

/-!
# The compact contact carrier and its Hölder estimate (SV-15.17)

(13.12) and the contact-compactness passage of §13.4, paper text lines
3469–3479. The quantitative estimate for ORIGINAL eligible contacts is
`contact_holder_of_terminal_arms` (actual constrained paths in the closed
exterior collar). Here it is transferred to the compact carrier of
`compact_contact_carrier` (the endpoint image of the closure of the original
bounded arm codes) by the joint lower semicontinuity of the compactly
constrained metric (Lemma A.2, `lemmaA2_compact_internal_lsc`), and a finite
intrinsic net of the carrier is extracted. No diameter statement for the
whole cubical boundary is made, and no forward Lemma 13.21 is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- A.2 for one actual extended metric on `ℝ^d`: its compactly constrained
internal distance is jointly lower semicontinuous in the Euclidean endpoints. -/
theorem lowerSemicontinuous_internalEDist_compact {d : ℕ} (D : LSCMetric (Space d))
    {W : Set (Space d)} (hW : IsCompact W) :
    LowerSemicontinuous (fun p : Space d × Space d =>
      LQGMetric.MetricGeometry.internalEDist (D.toExtMetric.pt '' W)
        (D.toExtMetric.pt p.1) (D.toExtMetric.pt p.2)) := by
  let m : EMetricSpace (Space d) := (inferInstance : EMetricSpace D.toExtMetric.Space)
  have hm : LowerSemicontinuous (fun p : Unit × (Space d × Space d) =>
      Appendix.testedDistance m p.2.1 p.2.2) := by
    have := D.lowerSemicontinuous
    exact this.comp continuous_snd
  have h := Appendix.lemmaA2_compact_internal_lsc (S := Unit) (fun _ => m) hm hW
  have h2 : LowerSemicontinuous (fun p : Space d × Space d =>
      Appendix.testedInternalDistance m W p.1 p.2) :=
    h.comp ((continuous_const (y := ())).prodMk continuous_id)
  convert h2 using 2 with p
  unfold Appendix.testedInternalDistance
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨y, hy, rfl⟩


/-- A bound by a continuous function, valid for pairs from a set `S` in an
open region, extends by lower semicontinuity to pairs from its closure. -/
theorem le_on_closure_of_lsc {Y : Type*} [TopologicalSpace Y]
    {f g : Y × Y → ℝ≥0∞} (hf : LowerSemicontinuous f) (hg : Continuous g)
    {U : Set (Y × Y)} (hU : IsOpen U) {S : Set Y}
    (hS : ∀ x ∈ S, ∀ y ∈ S, (x, y) ∈ U → f (x, y) ≤ g (x, y)) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, (x, y) ∈ U → f (x, y) ≤ g (x, y) := by
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hgc, hcf⟩ := exists_between hlt
  have h1 : ∀ᶠ p in 𝓝 (x, y), c < f p := hf (x, y) c hcf
  have h2 : ∀ᶠ p in 𝓝 (x, y), g p < c := hg.continuousAt.eventually (gt_mem_nhds hgc)
  have h3 : ∀ᶠ p in 𝓝 (x, y), p ∈ U := hU.mem_nhds hxy
  have hcl : (x, y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  obtain ⟨p, hpS, hp1, hp2, hp3⟩ :=
    (mem_closure_iff_frequently.mp hcl).and_eventually (h1.and (h2.and h3)) |>.exists
  have := hS p.1 hpS.1 p.2 hpS.2 hp3
  exact absurd (lt_of_lt_of_le hp1 (this.trans hp2.le)) (lt_irrefl c)

/-- SV-15.17: the compact contact carrier with its Hölder estimate and finite
intrinsic nets. `W = K ∩ F` is the compact closed-exterior collar; the arm
codes have speed at most `M` in `W` from the closed contact set `A` to the
disjoint closed outer collar set `B`. `horigHolder` is the estimate (13.12)
for original contacts. -/
theorem compact_contact_carrier_holder {d : ℕ} (D : LSCMetric (Space d))
    {W A B : Set (Space d)} (hW : IsCompact W) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (M : ℝ≥0) (original : Set (unitInterval → W))
    (horiginal : original ⊆ boundedIncomingArms D W A B M)
    {K₀ s r Δ₀ β : ℝ} (hr : 0 < r) (hΔ₀ : 0 < Δ₀) (hβ : 0 < β) (hK₀s : 0 ≤ K₀ * s)
    (horigHolder : ∀ x ∈ (fun P : unitInterval → W => (P 0 : Space d)) '' original,
      ∀ y ∈ (fun P : unitInterval → W => (P 0 : Space d)) '' original,
      dist x y / r < Δ₀ →
        LQGMetric.MetricGeometry.internalEDist (D.toExtMetric.pt '' W)
          (D.toExtMetric.pt x) (D.toExtMetric.pt y) ≤
            ENNReal.ofReal (K₀ * s * (dist x y / r) ^ β)) :
    ∃ C : Set (Space d), (fun P : unitInterval → W => (P 0 : Space d)) '' original ⊆ C ∧
      IsCompact C ∧ C ⊆ A ∧
      (∀ x ∈ C, D.toExtMetric.Nonsingular x ∧
        ∃ y ∈ B, ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y),
          (∀ t, γ t ∈ D.toExtMetric.pt '' W) ∧
            LQGMetric.MetricGeometry.pathLength γ ≤ (M : ℝ≥0∞)) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y / r < Δ₀ →
        LQGMetric.MetricGeometry.internalEDist (D.toExtMetric.pt '' W)
          (D.toExtMetric.pt x) (D.toExtMetric.pt y) ≤
            ENNReal.ofReal (K₀ * s * (dist x y / r) ^ β)) ∧
      (∀ ε > 0, ∃ net : Finset (Space d), (↑net : Set (Space d)) ⊆ C ∧
        ∀ x ∈ C, ∃ y ∈ net, LQGMetric.MetricGeometry.internalEDist (D.toExtMetric.pt '' W)
          (D.toExtMetric.pt x) (D.toExtMetric.pt y) < ENNReal.ofReal ε) := by
  obtain ⟨C, hsub, hcl, hC, hCA, hCarm⟩ :=
    compact_contact_carrier D hW hA hB hAB M original horiginal
  have hg : Continuous fun p : Space d × Space d =>
      ENNReal.ofReal (K₀ * s * (dist p.1 p.2 / r) ^ β) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((continuous_dist.div_const r).rpow_const fun _ => Or.inr hβ.le))
  have hU : IsOpen {p : Space d × Space d | dist p.1 p.2 / r < Δ₀} :=
    isOpen_lt (continuous_dist.div_const r) continuous_const
  have hholder : ∀ x ∈ C, ∀ y ∈ C, dist x y / r < Δ₀ →
      LQGMetric.MetricGeometry.internalEDist (D.toExtMetric.pt '' W)
        (D.toExtMetric.pt x) (D.toExtMetric.pt y) ≤
          ENNReal.ofReal (K₀ * s * (dist x y / r) ^ β) := by
    intro x hx y hy hxy
    exact le_on_closure_of_lsc (lowerSemicontinuous_internalEDist_compact D hW) hg hU
      (fun x hx y hy hxy => horigHolder x hx y hy hxy) x (hcl hx) y (hcl hy) hxy
  refine ⟨C, hsub, hC, hCA, hCarm, hholder, fun ε hε => ?_⟩
  -- a Euclidean scale with intrinsic cost below ε
  have hlim : Tendsto (fun t : ℝ => K₀ * s * t ^ β) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_id.rpow_const fun _ => Or.inr hβ.le).const_mul (K₀ * s)).tendsto 0
    rw [id, Real.zero_rpow hβ.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) ∧ t < Δ₀ ∧ K₀ * s * t ^ β < ε :=
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < Δ₀ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hΔ₀)
    eventually_mem_nhdsWithin.and (hI.and (hlim.eventually (gt_mem_nhds hε)))
  obtain ⟨t, ht, htΔ, htε⟩ := hev.exists
  obtain ⟨net, hnetC, hcover⟩ := hC.elim_nhds_subcover (fun x => Metric.ball x (r * t))
    (fun x _ => Metric.ball_mem_nhds x (mul_pos hr (show (0:ℝ) < t from ht)))
  refine ⟨net, fun x hx => hnetC x hx, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  refine ⟨y, hy, ?_⟩
  have hd : dist x y / r < t := by
    rw [div_lt_iff₀ hr, mul_comm]; exact Metric.mem_ball.mp hxy
  have hle := hholder x hx y (hnetC y hy) (hd.trans htΔ)
  refine hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_)
  calc K₀ * s * (dist x y / r) ^ β ≤ K₀ * s * t ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dist_nonneg hr.le) hd.le hβ.le)
          hK₀s
    _ < ε := htε

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.lowerSemicontinuous_internalEDist_compact
#print axioms PositiveQMetric.S15.le_on_closure_of_lsc
#print axioms PositiveQMetric.S15.compact_contact_carrier_holder
