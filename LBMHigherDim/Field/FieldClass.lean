import LBMHigherDim.Field.GMCScaling
import LBMHigherDim.Field.SphereUnif

/-!
# The field class `𝔉₁`: the GMC of `h + f` (blueprint L0, Lemma L0.6(b))

For a normalized LGF `h`, a random continuous function `f` (jointly measurable) and `α`, given GMC2's named input
`CanonIsGMCOfInput d α` (Lemma L0.6(a): `Ψ_α(h)` is the spherical-average GMC of `h`):
**`isGMCOf_gmcAddFun`**: `e^{αf} Ψ_α(h)` (the prototype `gmcAddFun`) is the `α`-GMC of `h + f` in the sense of Definition L0.5.

Proof (the blueprint's): along a subsequence of any sequence `ε_k → 0`, a.s. the approximating measures
`μ_ε = ε^{α²/2} e^{α h_ε} dx` converge vaguely to `Ψ_α(h)` (convergence in probability for the countable family `cutoffBall`,
`vagueFam`, a diagonal subsequence `exists_subseq_ae_tendsto_family`, GMC2's `exists_isVagueLimitSeq_of_family`); a.s.
`(h + f)_ε = h_ε + f_ε` at every `(ε, x)`, and `e^{αf_ε} → e^{αf}` uniformly on compacts; every sequence has a subsequence
converging a.s., which is convergence in probability (`exists_seq_tendstoInMeasure_atTop_iff`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### A diagonal subsequence for countably many sequences converging in probability -/

/-- If `X j k → L j` in probability for every `j ∈ ℕ`, some subsequence converges a.s. for all `j` simultaneously. -/
theorem exists_subseq_ae_tendsto_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    {L : ℕ → Ω → ℝ} (hX : ∀ j, TendstoInMeasure P (X j) atTop (L j)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ j, Tendsto (fun i => X j (ns i) ω) atTop (𝓝 (L j ω)) := by
  set m : ℕ → ℕ → Ω → ℝ := fun j k ω => min 1 |X j k ω - L j ω| with hm
  have hm0 : ∀ j k ω, 0 ≤ m j k ω := fun j k ω => le_min zero_le_one (abs_nonneg _)
  have hm1 : ∀ j k ω, m j k ω ≤ 1 := fun j k ω => min_le_left _ _
  have hsumm : ∀ k ω, Summable fun j => (1 / 2 : ℝ) ^ j * m j k ω := fun k ω =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hm0 j k ω))
      (fun j => mul_le_of_le_one_right (by positivity) (hm1 j k ω))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  set Y : ℕ → Ω → ℝ := fun k ω => ∑' j, (1 / 2 : ℝ) ^ j * m j k ω with hY
  have hY0 : ∀ k ω, 0 ≤ Y k ω := fun k ω => tsum_nonneg fun j => mul_nonneg (by positivity) (hm0 j k ω)
  -- `Y → 0` in probability
  have hYt : TendstoInMeasure P Y atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
    have hsub : ∀ k, {ω | δ ≤ dist (Y k ω) 0} ⊆ ⋃ j ∈ Finset.range (J + 1), {ω | δ / 4 ≤ dist (X j k ω) (L j ω)} := by
      intro k ω hω
      by_contra hcon
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le, Finset.mem_range] at hcon
      simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hY0 k ω)] at hω
      have hsplit := (hsumm k ω).sum_add_tsum_nat_add (J + 1)
      have h1 : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j * m j k ω ≤
          ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j * (δ / 4) := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hcon j (Finset.mem_range.1 hj)
        rw [Real.dist_eq] at this
        exact (min_le_right _ _).trans this.le
      have h2 : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j * (δ / 4) ≤ δ / 2 := by
        rw [← Finset.sum_mul]
        have := sum_geometric_two_le (J + 1)
        nlinarith
      have h3 : ∑' j, (1 / 2 : ℝ) ^ (j + (J + 1)) * m (j + (J + 1)) k ω ≤ (1 / 2 : ℝ) ^ J := by
        calc ∑' j, (1 / 2 : ℝ) ^ (j + (J + 1)) * m (j + (J + 1)) k ω ≤ ∑' j, (1 / 2 : ℝ) ^ (j + (J + 1)) :=
              Summable.tsum_le_tsum (fun j => mul_le_of_le_one_right (by positivity) (hm1 _ k ω))
                ((summable_nat_add_iff (J + 1)).2 (hsumm k ω))
                ((summable_nat_add_iff (J + 1)).2 summable_geometric_two)
          _ = (1 / 2 : ℝ) ^ J := by
              simp_rw [pow_add, tsum_mul_right, tsum_geometric_two, pow_succ]
              ring
      have : Y k ω < δ := by
        show ∑' j, (1 / 2 : ℝ) ^ j * m j k ω < δ
        rw [← hsplit]
        linarith
      linarith
    have hbound : ∀ k, P {ω | δ ≤ dist (Y k ω) 0} ≤
        ∑ j ∈ Finset.range (J + 1), P {ω | δ / 4 ≤ dist (X j k ω) (L j ω)} := fun k =>
      (measure_mono (hsub k)).trans (measure_biUnion_finset_le _ _)
    have hlim : Tendsto (fun k => ∑ j ∈ Finset.range (J + 1), P {ω | δ / 4 ≤ dist (X j k ω) (L j ω)}) atTop
        (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range (J + 1))]
      exact tendsto_finset_sum _ fun j _ => (tendstoInMeasure_iff_dist.1 (hX j)) _ (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => bot_le) hbound
  obtain ⟨ns, hns, hae⟩ := hYt.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω j
  -- `m j (ns i) ω ≤ 2^j Y (ns i) ω → 0`
  have hle : ∀ i, m j (ns i) ω ≤ 2 ^ j * Y (ns i) ω := fun i => by
    have := (hsumm (ns i) ω).le_tsum j fun j' _ => mul_nonneg (by positivity) (hm0 j' _ ω)
    have h2 : (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * m j (ns i) ω) = m j (ns i) ω := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [← h2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hmt : Tendsto (fun i => m j (ns i) ω) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => (2 : ℝ) ^ j * Y (ns i) ω) atTop (𝓝 0) := by
      simpa using hω.const_mul ((2 : ℝ) ^ j)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun i => hm0 j _ ω) hle
  rw [tendsto_iff_dist_tendsto_zero]
  have hev : ∀ᶠ i in atTop, m j (ns i) ω = dist (X j (ns i) ω) (L j ω) := by
    filter_upwards [hmt.eventually (gt_mem_nhds zero_lt_one)] with i hi
    rw [Real.dist_eq]
    have hi' : min 1 |X j (ns i) ω - L j ω| < 1 := hi
    rcases le_total 1 |X j (ns i) ω - L j ω| with h | h
    · rw [min_eq_left h] at hi'; exact absurd hi' (lt_irrefl 1)
    · exact min_eq_right h
  exact hmt.congr' hev

/-! ### Convergence in probability over `𝓝[>] 0` through sequences -/

/-- If along every positive sequence `u_n → 0` some subsequence of `F (u_n)` converges a.s. to `g`, then `F ε → g` in probability
as `ε ↓ 0`. -/
theorem tendstoInMeasure_nhdsGT_of_subseq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : ℝ → Ω → ℝ} {g : Ω → ℝ} (hF : ∀ ε, AEStronglyMeasurable (F ε) P)
    (h : ∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto u atTop (𝓝 0) →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun i => F (u (ns i)) ω) atTop (𝓝 (g ω))) :
    TendstoInMeasure P F (𝓝[>] 0) g := by
  intro δ hδ
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  -- make the sequence positive (it is eventually)
  set u' : ℕ → ℝ := fun n => if 0 < u n then u n else ((n : ℝ) + 1)⁻¹ with hu'
  have hpos : ∀ n, 0 < u' n := fun n => by
    simp only [hu']; split_ifs with hn
    · exact hn
    · positivity
  have hev : u' =ᶠ[atTop] u := by
    filter_upwards [hu.eventually self_mem_nhdsWithin] with n hn
    simp only [hu', if_pos (show 0 < u n from hn)]
  have hu'0 : Tendsto u' atTop (𝓝 0) := (hu.mono_right nhdsWithin_le_nhds).congr' hev.symm
  have hT : TendstoInMeasure P (fun n => F (u' n)) atTop g := by
    refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => hF _)).2 fun ns hns => ?_
    obtain ⟨ns', hns', hae⟩ := h (u' ∘ ns) (fun n => hpos _) (hu'0.comp hns.tendsto_atTop)
    exact ⟨ns', hns', hae⟩
  refine (hT δ hδ).congr' ?_
  filter_upwards [hev] with n hn
  simp only [Function.comp_apply, hn]

/-! ### Integrals of uniformly convergent integrands against vaguely convergent measures -/

theorem tendsto_integral_of_tendstoUniformlyOn {μs : ℕ → Measure (Rd d)} {μ : Measure (Rd d)}
    (hv : IsVagueLimitSeq μs μ) (hlf : ∀ k, IsLocallyFiniteMeasure (μs k)) {Φ : ℕ → Rd d → ℝ} {Φ₀ : Rd d → ℝ}
    (hΦ : ∀ k, Continuous (Φ k)) (hΦ₀ : Continuous Φ₀) {n₀ : ℕ}
    (hsupp : ∀ k x, x ∉ Metric.closedBall (0 : Rd d) n₀ → Φ k x = 0)
    (hsupp₀ : ∀ x, x ∉ Metric.closedBall (0 : Rd d) n₀ → Φ₀ x = 0)
    (hunif : TendstoUniformlyOn Φ Φ₀ atTop (Metric.closedBall (0 : Rd d) n₀)) :
    Tendsto (fun k => ∫ x, Φ k x ∂(μs k)) atTop (𝓝 (∫ x, Φ₀ x ∂μ)) := by
  have hcpt : ∀ {φ : Rd d → ℝ}, (∀ x, x ∉ Metric.closedBall (0 : Rd d) n₀ → φ x = 0) → HasCompactSupport φ :=
    fun hφ => HasCompactSupport.intro (isCompact_closedBall 0 _) hφ
  have hχ := continuous_cutoffBall (d := d) n₀
  have hχc := hasCompactSupport_cutoffBall (d := d) n₀
  have h0 := hv.2 Φ₀ hΦ₀ (hcpt hsupp₀)
  have hc := hv.2 _ hχ hχc
  -- a bound `B` for the masses `∫ χ dμ_k`
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ k in atTop, ∫ x, cutoffBall d n₀ x ∂(μs k) ≤ B :=
    ⟨_, hc.eventually (ge_mem_nhds (lt_add_one _))⟩
  have hB0 : ∀ k, 0 ≤ ∫ x, cutoffBall d n₀ x ∂(μs k) := fun k => integral_nonneg fun x => cutoffBall_nonneg _ x
  rw [Metric.tendsto_atTop]
  intro e he
  set η := e / (2 * (|B| + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hu := Metric.tendstoUniformlyOn_iff.1 hunif η hη0
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 h0 (e / 2) (half_pos he)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hu.and hB)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hN₂ k (le_of_max_le_right hk)
  haveI := hlf k
  have hdiff : |∫ x, Φ k x ∂(μs k) - ∫ x, Φ₀ x ∂(μs k)| ≤ η * ∫ x, cutoffBall d n₀ x ∂(μs k) := by
    rw [abs_sub_comm]
    refine abs_integral_sub_le_of_le hΦ₀ (hcpt hsupp₀) (hΦ k) (hcpt (hsupp k)) hχ hχc fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Rd d) n₀
    · rw [cutoffBall_eq_one hx, mul_one, ← Real.dist_eq]
      exact (hk1 x hx).le
    · rw [hsupp k x hx, hsupp₀ x hx, sub_zero, abs_zero]
      exact mul_nonneg hη0.le (cutoffBall_nonneg _ x)
  have h1 : η * ∫ x, cutoffBall d n₀ x ∂(μs k) ≤ e / 2 := by
    calc η * ∫ x, cutoffBall d n₀ x ∂(μs k) ≤ η * (|B| + 1) :=
          mul_le_mul_of_nonneg_left (hk2.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) hη0.le
      _ = e / 2 := by rw [hη]; field_simp
  have h2 := hN₁ k (le_of_max_le_left hk)
  rw [Real.dist_eq] at h2 ⊢
  calc |∫ x, Φ k x ∂(μs k) - ∫ x, Φ₀ x ∂μ|
      ≤ |∫ x, Φ k x ∂(μs k) - ∫ x, Φ₀ x ∂(μs k)| + |∫ x, Φ₀ x ∂(μs k) - ∫ x, Φ₀ x ∂μ| := abs_sub_le _ _ _
    _ < e / 2 + e / 2 := by linarith
    _ = e := add_halves e

/-- Uniform convergence on a compact set of `H(ε_i, ·) → H(0, ·)` for a jointly continuous `H` and `ε_i → 0`. -/
theorem tendstoUniformlyOn_of_continuous_uncurry {H : ℝ → Rd d → ℝ} (hH : Continuous (Function.uncurry H))
    {K : Set (Rd d)} (hK : IsCompact K) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i => H (ε i)) (H 0) atTop K := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : Continuous (Function.uncurry fun (e : ℝ) (p : K) => H e p) :=
    hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hU := Continuous.tendstoUniformly (fun (e : ℝ) (p : K) => H e p) hc 0
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  intro v hv
  exact hε.eventually (hU v hv)

/-- `ω ↦ h + f` is measurable for a measurable random distribution `h` and a jointly measurable random continuous `f`. -/
theorem measurable_addFun_field {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} (hh : Measurable h)
    {f : Ω → C(Rd d, ℝ)} (hf : Measurable fun p : Ω × Rd d => f p.1 p.2) :
    Measurable fun ω => addFun (h ω) (f ω) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [addFun_apply]
  refine ((measurable_distOn_apply φ).comp hh).add ?_
  have : Measurable fun p : Ω × Rd d => φ p.2 * f p.1 p.2 := (φ.continuous.measurable.comp measurable_snd).mul hf
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

universe u

/-- **Lemma L0.6(b)** (class `𝔉₁`): for a normalized LGF `h` and a random continuous function `f` (jointly measurable),
`e^{αf} Ψ_α(h)` (`gmcAddFun`) is the `α`-GMC of `h + f` (Definition L0.5), given `CanonIsGMCOfInput d α` (Lemma L0.6(a)). -/
theorem isGMCOf_gmcAddFun {α : ℝ} (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{u} d α) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {f : Ω → C(Rd d, ℝ)}
    (hf : Measurable fun p : Ω × Rd d => f p.1 p.2) :
    IsGMCOf P α (fun ω => addFun (h ω) (f ω)) univ (fun ω => gmcAddFun α (h ω) (f ω)) := by
  intro ψ hψ hψc _
  have hd1 : 1 ≤ d := by omega
  -- the countable family: cutoffs at even indices, `vagueFam` at odd ones
  set φ : ℕ → Rd d → ℝ := fun j => if j % 2 = 0 then cutoffBall d (j / 2)
    else vagueFam d (Nat.unpair (j / 2)).1 (Nat.unpair (j / 2)).2 with hφdef
  have hφc : ∀ j, Continuous (φ j) := fun j => by
    simp only [hφdef]; split_ifs
    · exact continuous_cutoffBall _
    · exact continuous_vagueFam _ _
  have hφs : ∀ j, HasCompactSupport (φ j) := fun j => by
    simp only [hφdef]; split_ifs
    · exact hasCompactSupport_cutoffBall _
    · exact hasCompactSupport_vagueFam _ _
  have hφcut : ∀ n, φ (2 * n) = cutoffBall d n := fun n => by
    simp only [hφdef, Nat.mul_mod_right, if_true]
    congr 1; omega
  have hφfam : ∀ n k, φ (2 * Nat.pair n k + 1) = vagueFam d n k := fun n k => by
    have h1 : (2 * Nat.pair n k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * Nat.pair n k + 1) / 2 = Nat.pair n k := by omega
    simp only [hφdef, if_neg h1, h2, Nat.unpair_pair]
  have hconvj : ∀ j, TendstoInMeasure P
      (fun (ε : ℝ) ω => ∫ x, φ j x * (ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) ε x))) (𝓝[>] 0)
      (fun ω => ∫ x, φ j x ∂(canonGMC α (h ω))) := fun j => hin hh (φ j) (hφc j) (hφs j) (subset_univ _)
  have hg := measurable_addFun_field hh.1.measurable hf
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge R
  have hψ0 : ∀ x, x ∉ Metric.closedBall (0 : Rd d) n₀ → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem => hx (Metric.closedBall_subset_closedBall hn₀ (hR hmem))
  refine tendstoInMeasure_nhdsGT_of_subseq (fun ε => ?_) (fun u hu0 hu => ?_)
  · have hs : Measurable fun p : Ω × Rd d => sphereAvg (addFun (h p.1) (f p.1)) ε p.2 :=
      Measurable.comp (g := fun q : DistRd d × ℝ × Rd d => sphereAvg q.1 q.2.1 q.2.2)
        (f := fun p : Ω × Rd d => ((addFun (h p.1) (f p.1), ε, p.2) : DistRd d × ℝ × Rd d)) measurable_sphereAvg
        ((hg.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
    have : Measurable fun p : Ω × Rd d =>
        ψ p.2 * (ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (addFun (h p.1) (f p.1)) ε p.2)) :=
      (hψ.measurable.comp measurable_snd).mul (measurable_const.mul ((hs.const_mul α).exp))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hu' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hu0⟩
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_family fun j => (hconvj j).comp hu'
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hh.1.ae_continuousOn_sphereAvg hd] with ω hω hc
  -- the approximating measures `μ_i = ε_i^{α²/2} e^{α h_{ε_i}} dx`
  have hε0 : ∀ i, 0 < u (ns i) := fun i => hu0 _
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → Rd d → ℝ,
      D = fun i x => u (ns i) ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) (u (ns i)) x) := ⟨_, rfl⟩
  have hDc : ∀ i, Continuous (D i) := fun i => by
    have h1 : Continuous fun x : Rd d => sphereAvg (h ω) (u (ns i)) x := by
      have := hc.2.comp_continuous (f := fun x : Rd d => ((u (ns i), x) : ℝ × Rd d))
        (continuous_const.prodMk continuous_id) (fun x => ⟨hε0 i, mem_univ _⟩)
      simpa only [Function.comp_def] using this
    rw [hDdef]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h1))
  have hD0 : ∀ i x, 0 ≤ D i x := fun i x => by
    rw [hDdef]; exact mul_nonneg (Real.rpow_nonneg (hε0 i).le _) (Real.exp_pos _).le
  set μk : ℕ → Measure (Rd d) := fun i => volume.withDensity fun x => ENNReal.ofReal (D i x) with hμk
  have hlf : ∀ i, IsLocallyFiniteMeasure (μk i) := fun i => IsLocallyFiniteMeasure.withDensity_ofReal (hDc i)
  have hint : ∀ i (g : Rd d → ℝ), ∫ x, g x ∂(μk i) = ∫ x, g x * D i x := fun i g => by
    rw [hμk, integral_withDensity_eq_integral_toReal_smul (hDc i).measurable.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    congr 1; funext x
    rw [ENNReal.toReal_ofReal (hD0 i x), smul_eq_mul, mul_comm]
  have hcut : ∀ n, Tendsto (fun i => ∫ x, cutoffBall d n x ∂(μk i)) atTop
      (𝓝 (∫ x, cutoffBall d n x ∂(canonGMC α (h ω)))) := fun n => by
    have := hω (2 * n)
    simp only [hφcut] at this
    refine this.congr fun i => ?_
    rw [hint, hDdef]
    simp only [Function.comp_apply]
  have hfam : ∀ n k, Tendsto (fun i => ∫ x, vagueFam d n k x ∂(μk i)) atTop
      (𝓝 (∫ x, vagueFam d n k x ∂(canonGMC α (h ω)))) := fun n k => by
    have := hω (2 * Nat.pair n k + 1)
    simp only [hφfam] at this
    refine this.congr fun i => ?_
    rw [hint, hDdef]
    simp only [Function.comp_apply]
  obtain ⟨μ', hμ'⟩ := exists_isVagueLimitSeq_of_family hlf (fun n => ⟨_, hcut n⟩) (fun n k => ⟨_, hfam n k⟩)
  haveI := hμ'.1
  haveI := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  have hμeq : μ' = canonGMC α (h ω) := ext_of_integral_vagueFam_eq fun n k =>
    tendsto_nhds_unique (hμ'.2 _ (continuous_vagueFam n k) (hasCompactSupport_vagueFam n k)) (hfam n k)
  rw [hμeq] at hμ'
  -- the shifted integrand `H(ε, x) = ψ(x) e^{α f_ε(x)}`
  set Fm : ℝ → Rd d → ℝ := fun e x => ∫ v, f ω (x + e • v) ∂(unitSphereProb d) with hFm
  have hFmc : Continuous (Function.uncurry Fm) := by
    refine continuous_integral_unitSphereProb (g := fun (p : ℝ × Rd d) v => f ω (p.2 + p.1 • v)) ?_
    exact (f ω).continuous.comp ((continuous_snd.comp continuous_fst).add
      ((continuous_fst.comp continuous_fst).smul continuous_snd))
  have hFm0 : ∀ x, Fm 0 x = f ω x := fun x => by
    simp only [hFm, zero_smul, add_zero]
    exact integral_unitSphereProb_const hd1 _
  set H : ℝ → Rd d → ℝ := fun e x => ψ x * Real.exp (α * Fm e x) with hH
  have hHc : Continuous (Function.uncurry H) :=
    (hψ.comp continuous_snd).mul (Real.continuous_exp.comp (continuous_const.mul hFmc))
  have hlim := tendsto_integral_of_tendstoUniformlyOn hμ' hlf (Φ := fun i => H (u (ns i))) (Φ₀ := H 0)
    (fun i => hHc.comp (continuous_const.prodMk continuous_id)) (hHc.comp (continuous_const.prodMk continuous_id))
    (n₀ := n₀) (fun i x hx => by simp only [hH, hψ0 x hx, zero_mul]) (fun x hx => by simp only [hH, hψ0 x hx, zero_mul])
    (tendstoUniformlyOn_of_continuous_uncurry hHc (isCompact_closedBall 0 _) (hu.comp hns.tendsto_atTop))
  -- identify both sides
  have hT : ∫ x, ψ x ∂(gmcAddFun α (h ω) (f ω)) = ∫ x, H 0 x ∂(canonGMC α (h ω)) := by
    have hmeas : Measurable fun x : Rd d => ENNReal.ofReal (Real.exp (α * f ω x)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((f ω).continuous.measurable.const_mul α))
    rw [gmcAddFun, integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    congr 1; funext x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    simp only [hH, hFm0]
    ring
  rw [hT]
  refine hlim.congr fun i => ?_
  rw [hint]
  congr 1; funext x
  rw [sphereAvg_addFun_of_tendsto (hc.1 (u (ns i)) (hε0 i) x) (f ω), hDdef]
  simp only [hH, hFm, mul_add, Real.exp_add]
  ring

end LBMHigherDim
