import ChargeContinuity.S1Det
import PositiveQMetric.Appendix.A34Topology

/-!
# `StS4a`, deterministic part: extension of a family of epigraphs from `S` to the closure

`exists_ext`: `M_s`, `s ∈ S`, are lsc on `U × U`, `U` open, and for each test function of the countable family `tf (z₀,ρ,β)` (`z₀` in a dense sequence, `ρ`, `β` rational) `s ↦ sup f` over the epigraph is uniformly continuous on `S`. Then `s ↦ M_s` extends continuously in the epigraph topology (`EpiExt`) to every set `I` of parameters.

Proof. The space `EpigraphFun (U × U)` is compact and metrizable. If two limits `G`, `G'` along sequences with the same limit parameter differ, `G(z) < c₁ < c < G'(z)`, then a test function at `z` with height between `φ(c₁)` and `φ(c)` has `Y ≥ η > 0` along the first sequence and `Y = 0` along the second (`le_of_limits`).
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric PositiveQMetric.Appendix
open scoped ENNReal NNReal

namespace ChargeContinuity.S4a
open ChargeContinuity.Skel

variable {d : ℕ}

theorem phi_strictMono : StrictMono phi := fun l m h => by
  have h1 : (1 + m)⁻¹ < (1 + l)⁻¹ := ENNReal.inv_lt_inv.2 (ENNReal.add_lt_add_left ENNReal.one_ne_top h)
  have h2 : ((1 + m)⁻¹).toReal < ((1 + l)⁻¹).toReal := (ENNReal.toReal_lt_toReal (by simp) (by simp)).2 h1
  unfold phi; linarith

variable {U : Set (Space d)}

/-- the test function `min(ρ - |z - z₀|, β - a)⁺` -/
def tf (z₀ : Space d × Space d) (ρ β : ℝ) (e : Space d × Space d × ℝ) : ℝ := max 0 (min (ρ - dist (e.1, e.2.1) z₀) (β - e.2.2))

theorem tf_ne {z₀ : Space d × Space d} {ρ β : ℝ} {e : Space d × Space d × ℝ} (h : tf z₀ ρ β e ≠ 0) : dist (e.1, e.2.1) z₀ < ρ ∧ e.2.2 < β := by
  by_contra h1
  refine h (max_eq_left ?_)
  rcases not_and_or.1 h1 with h2 | h2
  · exact (min_le_left _ _).trans (by linarith [not_lt.1 h2])
  · exact (min_le_right _ _).trans (by linarith [not_lt.1 h2])

theorem isTest_tf {U : Set (Space d)} {z₀ : Space d × Space d} {ρ : ℝ} (β : ℝ) (hρ : 0 < ρ) (h : Metric.closedBall z₀ ρ ⊆ U ×ˢ U) : IsTest U (tf z₀ ρ β) := by
  refine ⟨fun e => le_max_left _ _, ?_, ⟨Metric.closedBall z₀.1 ρ ∪ Metric.closedBall z₀.2 ρ, (isCompact_closedBall _ _).union (isCompact_closedBall _ _), ?_, fun e he => ?_⟩⟩
  · have h1 : LipschitzWith 1 fun e : Space d × Space d × ℝ => (e.1, e.2.1) := by
      simpa using LipschitzWith.prod_fst.prodMk (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)
    have h2 : LipschitzWith 1 fun e : Space d × Space d × ℝ => dist (e.1, e.2.1) z₀ := by simpa [Function.comp_def] using (LipschitzWith.dist_left z₀).comp h1
    have h3 : LipschitzWith 1 fun e : Space d × Space d × ℝ => e.2.2 := by simpa [Function.comp_def] using LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd (α := Space d))
    have h4 : LipschitzWith 1 fun e : Space d × Space d × ℝ => ρ - dist (e.1, e.2.1) z₀ := by simpa using (LipschitzWith.const ρ).sub h2
    have h5 : LipschitzWith 1 fun e : Space d × Space d × ℝ => β - e.2.2 := by simpa using (LipschitzWith.const β).sub h3
    exact ⟨_, (h4.min h5).const_max 0⟩
  · rintro p (hp | hp)
    · exact (h (show (p, z₀.2) ∈ Metric.closedBall z₀ ρ by rw [Metric.mem_closedBall, Prod.dist_eq]; exact max_le hp (by simpa using hρ.le))).1
    · exact (h (show (z₀.1, p) ∈ Metric.closedBall z₀ ρ by rw [Metric.mem_closedBall, Prod.dist_eq]; exact max_le (by simpa using hρ.le) hp)).2
  · have h1 := (tf_ne he).1
    rw [Prod.dist_eq, max_lt_iff] at h1
    exact ⟨Or.inl h1.1.le, Or.inr h1.2.le⟩

/-- a point with a small value near `z₀` makes `Y` positive -/
theorem hit_le {F : Space d → Space d → ℝ≥0∞} {z₀ : Space d × Space d} {ρ ρ' β : ℝ} {c₁ : ℝ≥0∞} (hT : IsTest U (tf z₀ ρ β)) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hd : dist (x, y) z₀ < ρ') (hc : F x y < c₁) :
    min (ρ - ρ') (β - phi c₁) ≤ Yt U (tf z₀ ρ β) F := by
  have h3 : (x, y, phi c₁) ∈ epiS U F := ⟨hx, hy, ⟨S1.phi_nonneg _, S1.phi_le_one _⟩, S1.phi_mono hc.le⟩
  have h4 : tf z₀ ρ β (x, y, phi c₁) ≤ Yt U (tf z₀ ρ β) F := le_csSup (S1.bddAbove hT F) (mem_image_of_mem _ h3)
  exact ((min_le_min (sub_le_sub_left hd.le ρ) le_rfl).trans (le_max_right _ _)).trans h4

/-- if all values near `z₀` are large then `Y = 0` -/
theorem miss_le {F : Space d → Space d → ℝ≥0∞} {z₀ : Space d × Space d} {ρ β : ℝ} {c : ℝ≥0∞} (hβ : β < phi c) (h : ∀ x ∈ U, ∀ y ∈ U, dist (x, y) z₀ < ρ → c < F x y) : Yt U (tf z₀ ρ β) F ≤ 0 := by
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨e, ⟨he1, he2, -, he3⟩, rfl⟩
  by_contra h4
  obtain ⟨h5, h6⟩ := tf_ne (not_le.1 h4).ne'
  linarith [phi_strictMono (h _ he1 _ he2 h5)]

/-- the element of the epigraph space over `U × U` -/
def toE {U : Set (Space d)} (M : Space d → Space d → ℝ≥0∞) (h : LowerSemicontinuousOn (fun q : Space d × Space d => M q.1 q.2) (U ×ˢ U)) : EpigraphFun (U ×ˢ U : Set (Space d × Space d)) :=
  ⟨fun z => M z.1.1 z.1.2, lowerSemicontinuous_restrict_iff.2 h⟩

variable {S : Set ℝ} {M : ℝ → Space d → Space d → ℝ≥0∞}

/-- the hypothesis on the countable family of test functions -/
def UC (U : Set (Space d)) (S : Set ℝ) (M : ℝ → Space d → Space d → ℝ≥0∞) : Prop :=
  ∀ (i : ℕ) (ρ β : ℚ), 0 < (ρ : ℝ) → Metric.closedBall (denseSeq (Space d × Space d) i) (ρ : ℝ) ⊆ U ×ˢ U →
    UniformContinuousOn (fun s => Yt U (tf (denseSeq (Space d × Space d) i) ρ β) (M s)) S

theorem locallyCompact (hU : IsOpen U) : LocallyCompactSpace (U ×ˢ U : Set (Space d × Space d)) := (hU.prod hU).locallyCompactSpace

/-- **Two limits along sequences with the same limit parameter agree** (one inequality) -/
theorem le_of_limits (hU : IsOpen U) (hM : ∀ s ∈ S, LowerSemicontinuousOn (fun q : Space d × Space d => M s q.1 q.2) (U ×ˢ U)) (hY : UC U S M) {t : ℝ} {sn sn' : ℕ → S}
    (h : Tendsto (fun n => (sn n : ℝ)) atTop (𝓝 t)) (h' : Tendsto (fun n => (sn' n : ℝ)) atTop (𝓝 t)) {G G' : EpigraphFun (U ×ˢ U : Set (Space d × Space d))} :
    have := locallyCompact hU
    Tendsto (fun n => toE (M (sn n)) (hM _ (sn n).2)) atTop (𝓝 G) → Tendsto (fun n => toE (M (sn' n)) (hM _ (sn' n).2)) atTop (𝓝 G') → ∀ z, G' z ≤ G z := by
  intro _ hG hG' z
  by_contra hz
  obtain ⟨c₁, h1, hz⟩ := exists_between (not_le.1 hz)
  obtain ⟨c, h2, h3⟩ := exists_between hz
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (phi_strictMono h2)
  -- the ball
  have hW : IsOpen (Subtype.val '' {z' | c < G' z'} : Set (Space d × Space d)) := (hU.prod hU).isOpenMap_subtype_val _ (G'.2.isOpen_preimage c)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW z.1 ⟨z, h3, rfl⟩
  obtain ⟨ρ, hρ0, hρr⟩ := exists_rat_btwn (half_pos hr)
  obtain ⟨i, hz₀⟩ := (denseRange_denseSeq (Space d × Space d)).exists_mem_open Metric.isOpen_ball ⟨z.1, Metric.mem_ball_self hρ0⟩
  have huc' := hY i ρ β hρ0
  generalize denseSeq (Space d × Space d) i = z₀ at hz₀ huc'
  rw [Metric.mem_ball'] at hz₀
  have hsub : Metric.closedBall z₀ (ρ : ℝ) ⊆ Subtype.val '' {z' | c < G' z'} := fun q hq => hrW <| by
    have h4 := dist_triangle q z₀ z.1
    have h5 := Metric.mem_closedBall.1 hq
    rw [dist_comm z₀] at h4
    rw [Metric.mem_ball]; linarith
  have hsubU : Metric.closedBall z₀ (ρ : ℝ) ⊆ U ×ˢ U := fun q hq => by obtain ⟨q', -, rfl⟩ := hsub hq; exact q'.2
  have huc := huc' hsubU
  have hT := isTest_tf (U := U) (β : ℝ) hρ0 hsubU
  obtain ⟨ρ', hρ1, hρ2⟩ := exists_between hz₀
  -- the first sequence hits
  have hhit : ∀ᶠ n in atTop, min ((ρ : ℝ) - ρ') (β - phi c₁) ≤ Yt U (tf z₀ ρ β) (M (sn n)) := by
    have hO : IsOpen (Subtype.val ⁻¹' Metric.ball z₀ ρ' : Set (U ×ˢ U : Set (Space d × Space d))) := Metric.isOpen_ball.preimage continuous_subtype_val
    filter_upwards [hG.eventually ((EpigraphFun.isOpen_hit hO c₁).mem_nhds ⟨z, hρ1, h1⟩)] with n ⟨q, hq, hqc⟩
    exact hit_le hT q.2.1 q.2.2 hq hqc
  -- the second sequence misses
  have hmiss : ∀ᶠ n in atTop, Yt U (tf z₀ ρ β) (M (sn' n)) ≤ 0 := by
    have hK : IsCompact (Subtype.val ⁻¹' Metric.closedBall z₀ (ρ : ℝ) : Set (U ×ˢ U : Set (Space d × Space d))) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hsubU) |>.2 (isCompact_closedBall _ _)
    have hin : G' ∈ EpigraphFun.miss (Subtype.val ⁻¹' Metric.closedBall z₀ (ρ : ℝ)) c := fun q hq => by
      obtain ⟨q', h4, h5⟩ := hsub hq
      rwa [Subtype.ext h5] at h4
    filter_upwards [hG'.eventually ((EpigraphFun.isOpen_miss hK c).mem_nhds hin)] with n hn
    exact miss_le hβ2 fun x hx y hy h5 => hn ⟨(x, y), hx, hy⟩ h5.le
  -- the values are close to each other
  have hη : 0 < min ((ρ : ℝ) - ρ') (β - phi c₁) := lt_min (by linarith) (by linarith)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 huc _ hη
  have hd : Tendsto (fun n => dist (sn n : ℝ) (sn' n)) atTop (𝓝 0) := by simpa using h.dist h'
  obtain ⟨n, h4, h5, h6⟩ := (hhit.and (hmiss.and (hd.eventually (gt_mem_nhds hδ)))).exists
  have h7 := hu _ (sn n).2 _ (sn' n).2 h6
  rw [Real.dist_eq] at h7
  linarith [(abs_lt.1 h7).2]

/-- **The extension.** -/
theorem exists_ext (hU : IsOpen U) (hM : ∀ s ∈ S, LowerSemicontinuousOn (fun q : Space d × Space d => M s q.1 q.2) (U ×ˢ U)) (hY : UC U S M) (I : Set ℝ) : ∃ F, EpiExt S I U M F := by
  classical
  have := locallyCompact hU
  let E : S → EpigraphFun (U ×ˢ U : Set (Space d × Space d)) := fun s => toE (M s) (hM s s.2)
  have key : ∀ t : ℝ, ∃ G : EpigraphFun (U ×ˢ U : Set (Space d × Space d)), ∀ sn : ℕ → S, Tendsto (fun n => (sn n : ℝ)) atTop (𝓝 t) → Tendsto (fun n => E (sn n)) atTop (𝓝 G) := fun t => by
    by_cases h : ∃ sn : ℕ → S, Tendsto (fun n => (sn n : ℝ)) atTop (𝓝 t)
    · obtain ⟨s₀, h₀⟩ := h
      obtain ⟨G, φ, hφ, hG⟩ := EpigraphFun.exists_subseq_tendsto fun n => E (s₀ n)
      refine ⟨G, fun sn h => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
      obtain ⟨G', ψ, hψ, hG'⟩ := EpigraphFun.exists_subseq_tendsto fun n => E (sn (ns n))
      have h1 : Tendsto (fun n => (s₀ (φ n) : ℝ)) atTop (𝓝 t) := h₀.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun n => (sn (ns (ψ n)) : ℝ)) atTop (𝓝 t) := h.comp (hns.comp hψ.tendsto_atTop)
      have h3 : G' = G := EpigraphFun.ext fun z => le_antisymm (le_of_limits hU hM hY (sn := fun n => s₀ (φ n)) (sn' := fun n => sn (ns (ψ n))) h1 h2 hG hG' z)
        (le_of_limits hU hM hY (sn := fun n => sn (ns (ψ n))) (sn' := fun n => s₀ (φ n)) h2 h1 hG' hG z)
      exact ⟨ψ, h3 ▸ hG'⟩
    · exact ⟨⟨fun _ => 0, lowerSemicontinuous_const⟩, fun sn h' => (h ⟨sn, h'⟩).elim⟩
  choose G hG using key
  refine ⟨fun t x y => if h : (x, y) ∈ U ×ˢ U then G t ⟨(x, y), h⟩ else 0, fun t _ sn hs hst => ?_⟩
  obtain ⟨hL, hR⟩ := EpigraphFun.tendsto_iff_epiConverges.1 (hG t (fun n => ⟨sn n, hs n⟩) hst)
  refine ⟨fun x hx y hy xn yn hxn hyn => ?_, fun x hx y hy => ?_⟩
  · have hxy : (x, y) ∈ U ×ˢ U := ⟨hx, hy⟩
    have hp := hxn.prodMk_nhds hyn
    have hev : ∀ᶠ n in atTop, (xn n, yn n) ∈ U ×ˢ U := hp.eventually ((hU.prod hU).mem_nhds hxy)
    let p : ℕ → (U ×ˢ U : Set (Space d × Space d)) := fun n => if h : (xn n, yn n) ∈ U ×ˢ U then ⟨_, h⟩ else ⟨(x, y), hxy⟩
    have hpe : ∀ᶠ n in atTop, (p n).1 = (xn n, yn n) := hev.mono fun n hn => by simp only [p, dite_eq_left hn]
    have h1 := hL p ⟨(x, y), hxy⟩ (tendsto_subtype_rng.2 (hp.congr' (hpe.mono fun n hn => hn.symm)))
    simp only [dite_eq_left hxy]
    refine h1.trans (le_of_eq (liminf_congr (hpe.mono fun n hn => ?_)))
    change M (sn n) (p n).1.1 (p n).1.2 = _
    rw [hn]
  · have hxy : (x, y) ∈ U ×ˢ U := ⟨hx, hy⟩
    obtain ⟨p, h1, h2⟩ := hR ⟨(x, y), hxy⟩
    have h3 := tendsto_subtype_rng.1 h1
    simp only [dite_eq_left hxy]
    exact ⟨fun n => (p n).1.1, fun n => (p n).1.2, (continuous_fst.tendsto _).comp h3, (continuous_snd.tendsto _).comp h3, h2⟩

end ChargeContinuity.S4a
