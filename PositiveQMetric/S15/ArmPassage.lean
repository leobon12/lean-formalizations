import PositiveQMetric.S15.Recovery
import PositiveQMetric.S15.GeometryInputs
import LQGMetric.Metric.CurveNatural
import PositiveQMetric.S12.OriginalSpaceExtraction

/-!
# Retained all-arm successes pass to the limit (SV-15.8, second clause)

Proposition 13.11, paper p. 63, text lines 3353–3359 (the argument of
Lemma 12.9 / SV-11.20 applied to the ORIGINAL weak sequence). Fix a retained
prelimit annulus `(hole', outer', buffer')` whose success bit is eventually
one, i.e. every pair of finite crossing arms of `Dn n` is joined inside
`buffer'` by an actual connector of length at most `C` times their total
length. If the limiting regions `(hole, outer, buffer)` are separated from the
prelimit ones by a positive Euclidean buffer and `closure buffer' ⊆ buffer`,
then the limit has the same universal all-arm property. The proof is
deterministic: recover both limiting arms (SV-15.8, `original_sequence_recovery`),
apply the prelimit success to the recovered arms, reparametrize the
connectors at bounded speed and extract a limit connector by compact path
extraction (`CompactPathExtractionInput`, A.9 / SV-11.12 for the original
sequence); its contacts lie on the limiting arms and its length is bounded by
the `liminf`. No uncountable union of exceptional sets is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S15

/-- The affine map `[0,1] → [a,b]` is onto. -/
theorem image_affine_unit {a b : ℝ} (hab : a < b) :
    (fun s : ℝ => a + s * (b - a)) '' Icc 0 1 = Icc a b := by
  ext x
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨hx1, hx2⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (by linarith) hba.le, ?_⟩, ?_⟩
    · rw [div_le_one hba]; linarith
    · field_simp; ring

/-- Affine reparametrization from `[a,b]` onto `[0,1]` keeps curves and lengths. -/
theorem affine_to_unit_curve {α : Type*} (E : ExtMetric α) {P : ℝ → α} {a b : ℝ}
    (hP : E.IsCurve P a b) (hab : a < b) :
    E.IsCurve (fun s => P (a + s * (b - a))) 0 1 ∧
      E.len (fun s => P (a + s * (b - a))) 0 1 = E.len P a b := by
  have hmaps : MapsTo (fun s : ℝ => a + s * (b - a)) (Icc 0 1) (Icc a b) := by
    intro s hs
    rw [← image_affine_unit hab]
    exact mem_image_of_mem _ hs
  have hmono : MonotoneOn (fun s : ℝ => a + s * (b - a)) (Icc 0 1) := by
    intro s _ t _ hst
    have : 0 ≤ b - a := by linarith
    simp only
    nlinarith
  refine ⟨⟨zero_le_one, hP.2.comp (by fun_prop) hmaps⟩, ?_⟩
  unfold ExtMetric.len curveLength
  have hc : (E.pt ∘ fun s => P (a + s * (b - a))) =
      (E.pt ∘ P) ∘ (fun s : ℝ => a + s * (b - a)) := rfl
  rw [hc, eVariationOn.comp_eq_of_monotoneOn _ _ hmono, image_affine_unit hab]

/-- A finite metric curve has a unit-interval reparametrization, Lipschitz in
the metric with constant its length, with the same endpoints and image inside
the original image. -/
theorem exists_lipschitz_unit_code {α : Type*} (E : ExtMetric α) {γ : ℝ → α} {e f : ℝ}
    (hγ : E.IsCurve γ e f) (hfin : E.len γ e f < ∞) :
    ∃ Γ : ℝ → α, E.IsCurve Γ 0 1 ∧
      LipschitzOnWith (E.len γ e f).toNNReal (E.pt ∘ Γ) (Icc 0 1) ∧
      Γ 0 = γ e ∧ Γ 1 = γ f ∧ MapsTo Γ (Icc 0 1) (γ '' Icc e f) ∧
      E.len Γ 0 1 = E.len γ e f := by
  obtain ⟨β, hβlen, hβrange⟩ := exists_path_of_curve hγ.1 hγ.2
  have hβfin : pathLength β ≠ ∞ := by rw [hβlen]; exact hfin.ne
  obtain ⟨β', hβ'len, hβ'range, hβ'lip⟩ := exists_lipschitz_path β hβfin
  refine ⟨fun t => E.val (β'.extend t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨zero_le_one, β'.continuous_extend.continuousOn⟩
  · intro s hs t ht
    change edist (β'.extend s) (β'.extend t) ≤ _
    rw [β'.extend_apply hs, β'.extend_apply ht]
    have h := hβ'lip ⟨s, hs⟩ ⟨t, ht⟩
    rw [hβlen] at h
    exact h
  · change E.val (β'.extend 0) = γ e
    rw [Path.extend_zero]; rfl
  · change E.val (β'.extend 1) = γ f
    rw [Path.extend_one]; rfl
  · intro t ht
    have h1 : β'.extend t ∈ range β' := by
      rw [β'.extend_apply ht]; exact mem_range_self _
    obtain ⟨s, hs, hse⟩ := hβrange (hβ'range h1)
    refine ⟨s, hs, ?_⟩
    change γ s = E.val (β'.extend t)
    rw [← hse]; rfl
  · change pathLength β' = E.len γ e f
    rw [hβ'len, hβlen]; rfl

/-- Uniform convergence along a sequence passes to any index sequence tending
to infinity. -/
theorem tendstoUniformlyOn_comp_index {ι κ α β : Type*} [UniformSpace β]
    {F : ι → α → β} {f : α → β} {s : Set α} {p : Filter ι} {q : Filter κ} {σ : κ → ι}
    (h : TendstoUniformlyOn F f p s) (hσ : Tendsto σ q p) :
    TendstoUniformlyOn (fun k => F (σ k)) f q s :=
  fun u hu => hσ.eventually (h u hu)


/-- SV-15.8, second clause: a retained all-arm success of the original
sequence (eventually true, at fixed prelimit regions) passes to the limit at
buffered limiting regions. `C` is the common connector coefficient. -/
theorem allArm_passage {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hval : Continuous D.val)
    (hquant : QuantitativeRationalLinkRecoveryInput Dn D)
    (hepi : EpigraphConvergenceInput Dn D)
    (hext : CompactPathExtractionInput Dn D)
    {hole outer buffer hole' outer' buffer' Kb : Set (Space d)} {C : ℝ}
    (hholeOuter : hole ⊆ outer) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hholeBuf : ∀ y ∈ hole, ∀ z, dist z y < a₀ → z ∈ hole')
    (houterBuf : ∀ y, y ∉ outer → ∀ z, dist z y < a₀ → z ∉ outer')
    (hKb : IsCompact Kb) (hbufK : buffer' ⊆ Kb) (hbufcl : closure buffer' ⊆ buffer)
    (hsucc : ∀ᶠ n in atTop, AllArmAnnulus (Dn n) hole' outer' buffer' univ C) :
    AllArmAnnulus D hole outer buffer univ C := by
  classical
  intro P Q a b c' d' hP hQ hPc hQc hPfin hQfin _ _ hPa hPb hQa hQb
  have hab : a < b := lt_of_le_of_ne hP.1 (by rintro rfl; exact hPb (hholeOuter hPa))
  have hcd : c' < d' := lt_of_le_of_ne hQ.1 (by rintro rfl; exact hQb (hholeOuter hQa))
  set P' : ℝ → Space d := fun s => P (a + s * (b - a)) with hP'def
  set Q' : ℝ → Space d := fun s => Q (c' + s * (d' - c')) with hQ'def
  obtain ⟨hP'c, hP'len⟩ := affine_to_unit_curve D hP hab
  obtain ⟨hQ'c, hQ'len⟩ := affine_to_unit_curve D hQ hcd
  have hmapsP : MapsTo (fun s : ℝ => a + s * (b - a)) (Icc 0 1) (Icc a b) := fun s hs => by
    rw [← image_affine_unit hab]; exact mem_image_of_mem _ hs
  have hmapsQ : MapsTo (fun s : ℝ => c' + s * (d' - c')) (Icc 0 1) (Icc c' d') := fun s hs => by
    rw [← image_affine_unit hcd]; exact mem_image_of_mem _ hs
  have hP'e : ContinuousOn P' (Icc 0 1) := hPc.comp (by fun_prop) hmapsP
  have hQ'e : ContinuousOn Q' (Icc 0 1) := hQc.comp (by fun_prop) hmapsQ
  have hP'0 : P' 0 = P a := by simp [hP'def]
  have hP'1 : P' 1 = P b := by simp [hP'def]
  have hQ'0 : Q' 0 = Q c' := by simp [hQ'def]
  have hQ'1 : Q' 1 = Q d' := by simp [hQ'def]
  have hP'fin : D.len P' 0 1 < ∞ := by rw [hP'len]; exact hPfin
  have hQ'fin : D.len Q' 0 1 < ∞ := by rw [hQ'len]; exact hQfin
  obtain ⟨N1, Pn, hPn, hPunif, hPlen, -, -⟩ :=
    original_sequence_recovery Dn D hval hquant hepi hP'c hP'fin isOpen_univ (mapsTo_univ _ _)
  obtain ⟨N2, Qn, hQn, hQunif, hQlen, -, -⟩ :=
    original_sequence_recovery Dn D hval hquant hepi hQ'c hQ'fin isOpen_univ (mapsTo_univ _ _)
  have hEP : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (Pn n t) (P' t) < a₀ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hPunif a₀ ha₀] with n hn t ht
    rw [dist_comm]; exact hn t ht
  have hEQ : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (Qn n t) (Q' t) < a₀ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQunif a₀ ha₀] with n hn t ht
    rw [dist_comm]; exact hn t ht
  have hLP : ∀ᶠ n in atTop, (Dn n).len (Pn n) 0 1 < D.len P' 0 1 + 1 :=
    hPlen.eventually (gt_mem_nhds (ENNReal.lt_add_right hP'fin.ne one_ne_zero))
  have hLQ : ∀ᶠ n in atTop, (Dn n).len (Qn n) 0 1 < D.len Q' 0 1 + 1 :=
    hQlen.eventually (gt_mem_nhds (ENNReal.lt_add_right hQ'fin.ne one_ne_zero))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop N1).and
    ((eventually_ge_atTop N2).and (hEP.and (hEQ.and (hLP.and (hLQ.and hsucc))))))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Mtop : ℝ≥0∞ := ENNReal.ofReal C * ((D.len P' 0 1 + 1) + (D.len Q' 0 1 + 1)) with hMtop
  have hMtopfin : Mtop ≠ ∞ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hP'fin.ne, ENNReal.one_ne_top⟩,
      ENNReal.add_ne_top.mpr ⟨hQ'fin.ne, ENNReal.one_ne_top⟩⟩
  -- prelimit connectors for the recovered arms
  have hconn : ∀ k : ℕ, ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      ∃ (γ : ℝ → Space d) (e f : ℝ),
        (Dn (k + N)).IsCurve γ e f ∧ MapsTo γ (Icc e f) (buffer' ∩ univ) ∧
        γ e = Pn (k + N) u ∧ γ f = Qn (k + N) v ∧
        (Dn (k + N)).len γ e f ≤ ENNReal.ofReal C *
          ((Dn (k + N)).len (Pn (k + N)) 0 1 + (Dn (k + N)).len (Qn (k + N)) 0 1) := by
    intro k
    obtain ⟨hn1, hn2, hnP, hnQ, hnLP, hnLQ, hnS⟩ := hN (k + N) (Nat.le_add_left N k)
    obtain ⟨hPc', hPe', -⟩ := hPn (k + N) hn1
    obtain ⟨hQc', hQe', -⟩ := hQn (k + N) hn2
    exact hnS (Pn (k + N)) (Qn (k + N)) 0 1 0 1 hPc' hQc' hPe' hQe'
      (hnLP.trans (ENNReal.add_lt_top.mpr ⟨hP'fin, ENNReal.one_lt_top⟩))
      (hnLQ.trans (ENNReal.add_lt_top.mpr ⟨hQ'fin, ENNReal.one_lt_top⟩))
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      (hholeBuf _ (by rw [hP'0]; exact hPa) _ (hnP 0 h0))
      (houterBuf _ (by rw [hP'1]; exact hPb) _ (hnP 1 h1))
      (hholeBuf _ (by rw [hQ'0]; exact hQa) _ (hnQ 0 h0))
      (houterBuf _ (by rw [hQ'1]; exact hQb) _ (hnQ 1 h1))
  choose u hu v hv γ e f hγ using hconn
  have hγlenM : ∀ k, (Dn (k + N)).len (γ k) (e k) (f k) ≤ Mtop := by
    intro k
    obtain ⟨-, -, -, -, hnLP, hnLQ, -⟩ := hN (k + N) (Nat.le_add_left N k)
    exact (hγ k).2.2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add hnLP.le hnLQ.le) (zero_le))
  have hγfin : ∀ k, (Dn (k + N)).len (γ k) (e k) (f k) < ∞ := fun k =>
    (hγlenM k).trans_lt (lt_top_iff_ne_top.mpr hMtopfin)
  choose Γ hΓc hΓlip hΓ0 hΓ1 hΓmaps hΓlen using
    fun k => exists_lipschitz_unit_code (Dn (k + N)) (hγ k).1 (hγfin k)
  have hΓbuf : ∀ k, MapsTo (Γ k) (Icc 0 1) buffer' := by
    intro k t ht
    obtain ⟨s, hs, hse⟩ := hΓmaps k ht
    rw [← hse]; exact ((hγ k).2.1 hs).1
  have hΓlipM : ∀ k, LipschitzOnWith Mtop.toNNReal ((Dn (k + N)).pt ∘ Γ k) (Icc 0 1) :=
    fun k => (hΓlip k).weaken (ENNReal.toNNReal_mono hMtopfin (hγlenM k))
  obtain ⟨ψ, hψ, Γlim, hΓlc, -, hΓunif, hΓlimlen⟩ :=
    hext (fun k => k + N) (fun i j hij => Nat.add_lt_add_right hij N) Kb hKb Mtop.toNNReal Γ
      hΓc (fun k t ht => hbufK (hΓbuf k ht)) hΓlipM
  obtain ⟨⟨us, vs⟩, huvs, χ, hχ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun k => (u (ψ k), v (ψ k))) (fun k => ⟨hu (ψ k), hv (ψ k)⟩)
  have hσ : Tendsto (fun m => ψ (χ m) + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp ((hψ.comp hχ).tendsto_atTop)
  have hΓunifχ := tendstoUniformlyOn_comp_index hΓunif hχ.tendsto_atTop
  have hu_lim : Tendsto (fun m => u (ψ (χ m))) atTop (𝓝[Icc 0 1] us) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).comp hlim,
      Eventually.of_forall fun m => hu _⟩
  have hv_lim : Tendsto (fun m => v (ψ (χ m))) atTop (𝓝[Icc 0 1] vs) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.tendsto _).comp hlim,
      Eventually.of_forall fun m => hv _⟩
  have hstart : Γlim 0 = P' us := by
    have hA := hΓunifχ.tendsto_at h0
    have hB := (tendstoUniformlyOn_comp_index hPunif hσ).tendsto_comp (hP'e us huvs.1) hu_lim
    refine tendsto_nhds_unique hA ?_
    convert hB using 2 with m
    rw [hΓ0, (hγ _).2.2.1]
  have hend : Γlim 1 = Q' vs := by
    have hA := hΓunifχ.tendsto_at h1
    have hB := (tendstoUniformlyOn_comp_index hQunif hσ).tendsto_comp (hQ'e vs huvs.2) hv_lim
    refine tendsto_nhds_unique hA ?_
    convert hB using 2 with m
    rw [hΓ1, (hγ _).2.2.2.1]
  have hΓlimbuf : MapsTo Γlim (Icc 0 1) (buffer ∩ univ) := by
    intro t ht
    refine ⟨hbufcl (mem_closure_of_tendsto (hΓunifχ.tendsto_at ht)
      (Eventually.of_forall fun m => hΓbuf _ ht)), mem_univ _⟩
  -- the length bound
  have hb : Tendsto (fun k => ENNReal.ofReal C * ((Dn (ψ k + N)).len (Pn (ψ k + N)) 0 1 +
      (Dn (ψ k + N)).len (Qn (ψ k + N)) 0 1)) atTop
      (𝓝 (ENNReal.ofReal C * (D.len P' 0 1 + D.len Q' 0 1))) := by
    have hτ : Tendsto (fun k => ψ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    exact ENNReal.Tendsto.const_mul ((hPlen.comp hτ).add (hQlen.comp hτ))
      (Or.inr ENNReal.ofReal_ne_top)
  have hlen : D.len Γlim 0 1 ≤ ENNReal.ofReal C * (D.len P' 0 1 + D.len Q' 0 1) := by
    refine hΓlimlen.trans ?_
    rw [← hb.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    change (Dn (ψ k + N)).len (Γ (ψ k)) 0 1 ≤ _
    rw [hΓlen]
    exact (hγ (ψ k)).2.2.2.2
  refine ⟨a + us * (b - a), hmapsP huvs.1, c' + vs * (d' - c'), hmapsQ huvs.2, Γlim, 0, 1,
    hΓlc, hΓlimbuf, hstart, hend, ?_⟩
  rw [← hP'len, ← hQ'len]
  exact hlen


/-- SV-15.11, certificate persistence: a finite certificate of retained
successful shells (each eventually successful along the original sequence,
with strict geometric buffers) is a certificate of the limit, simultaneously
for all its shells. Combined with `finite_shell_relative_access` and a
retained reference germ this gives the limiting access estimate. -/
theorem retained_certificates_pass {d N : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hval : Continuous D.val)
    (hquant : QuantitativeRationalLinkRecoveryInput Dn D)
    (hepi : EpigraphConvergenceInput Dn D)
    (hext : CompactPathExtractionInput Dn D)
    (hole outer buffer hole' outer' buffer' Kb : Fin N → Set (Space d)) {C : ℝ}
    (hholeOuter : ∀ i, hole i ⊆ outer i) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hholeBuf : ∀ i, ∀ y ∈ hole i, ∀ z, dist z y < a₀ → z ∈ hole' i)
    (houterBuf : ∀ i, ∀ y, y ∉ outer i → ∀ z, dist z y < a₀ → z ∉ outer' i)
    (hKb : ∀ i, IsCompact (Kb i)) (hbufK : ∀ i, buffer' i ⊆ Kb i)
    (hbufcl : ∀ i, closure (buffer' i) ⊆ buffer i)
    (hsucc : ∀ i, ∀ᶠ n in atTop, AllArmAnnulus (Dn n) (hole' i) (outer' i) (buffer' i) univ C) :
    ∀ i, AllArmAnnulus D (hole i) (outer i) (buffer i) univ C := fun i =>
  allArm_passage Dn D hval hquant hepi hext (hholeOuter i) ha₀ (hholeBuf i) (houterBuf i)
    (hKb i) (hbufK i) (hbufcl i) (hsucc i)


/-- `allArm_passage` with the compact-extraction input discharged by the landed
SV-12 theorem `compactPathExtractionInput_of_epigraph`: it suffices that each
original metric has a Euclidean-continuous identity map on its finite part
(bounded metric balls, Proposition 12.7). -/
theorem allArm_passage_of_continuous {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : LSCMetric (Space d))
    (hval : Continuous D.toExtMetric.val) (hvaln : ∀ n, Continuous (Dn n).val)
    (hquant : QuantitativeRationalLinkRecoveryInput Dn D.toExtMetric)
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    {hole outer buffer hole' outer' buffer' Kb : Set (Space d)} {C : ℝ}
    (hholeOuter : hole ⊆ outer) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hholeBuf : ∀ y ∈ hole, ∀ z, dist z y < a₀ → z ∈ hole')
    (houterBuf : ∀ y, y ∉ outer → ∀ z, dist z y < a₀ → z ∉ outer')
    (hKb : IsCompact Kb) (hbufK : buffer' ⊆ Kb) (hbufcl : closure buffer' ⊆ buffer)
    (hsucc : ∀ᶠ n in atTop, AllArmAnnulus (Dn n) hole' outer' buffer' univ C) :
    AllArmAnnulus D.toExtMetric hole outer buffer univ C :=
  allArm_passage Dn D.toExtMetric hval hquant hepi
    (compactPathExtractionInput_of_epigraph D Dn hvaln hepi) hholeOuter ha₀ hholeBuf
    houterBuf hKb hbufK hbufcl hsucc

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.affine_to_unit_curve
#print axioms PositiveQMetric.S15.exists_lipschitz_unit_code
#print axioms PositiveQMetric.S15.allArm_passage
#print axioms PositiveQMetric.S15.retained_certificates_pass
#print axioms PositiveQMetric.S15.allArm_passage_of_continuous
