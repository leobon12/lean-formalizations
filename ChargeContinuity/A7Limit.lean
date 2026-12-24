import StrongConfluence.TktLocal

/-!
# `StA7`, part 3: compactness of paths of bounded length, lower semicontinuity of the length (every `d`)

* `len_le_liminf`: for a locally regular `D` the length is lower semicontinuous under pointwise convergence in a compact set (the limit has to be `D`-continuous). It is used with `w·D` in place of `D` too: `w·D` is locally regular (`Tkt.Reg.weyl`).
* `exists_subseq_limit`: arcs of length `≤ M` in compact sets `G n ↓ F` have a subsequence whose lengths converge and which converges uniformly to a path in `F` with speed `≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open scoped ENNReal

namespace ChargeContinuity.A7
variable {d : ℕ} {D : ExtMetric (Space d)} {S F V : Set (Space d)} {a b M : ℝ}

theorem liminf_add_liminf_le (u v : ℕ → ℝ≥0∞) : liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add_iSup_of_monotone]
  · exact iSup_mono fun n => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)
  · exact fun m n h => le_iInf₂ fun i hi => iInf₂_le i (h.trans hi)
  · exact fun m n h => le_iInf₂ fun i hi => iInf₂_le i (h.trans hi)

theorem sum_liminf_le {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ≥0∞) : ∑ i ∈ I, liminf (f i) atTop ≤ liminf (fun n => ∑ i ∈ I, f i n) atTop := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (liminf_add_liminf_le (f i) fun n => ∑ i ∈ I, f i n)

/-- Lower semicontinuity of the length. -/
theorem len_le_liminf (hD : Reg D) (hV : IsCompact V) {P : ℕ → ℝ → Space d} {Q : ℝ → Space d} (hQ : D.IsCurve Q a b) (hPV : ∀ n, MapsTo (P n) (Icc a b) V)
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun n => P n t) atTop (𝓝 (Q t))) : D.len Q a b ≤ liminf (fun n => D.len (P n) a b) atTop := by
  obtain ⟨r, hr, hlsc⟩ := hD.lsc_below V hV
  have hQV : MapsTo Q (Icc a b) V := fun t ht => hV.isClosed.mem_of_tendsto (hlim t ht) (Eventually.of_forall fun n => hPV n ht)
  have hpt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, D (Q s, Q t) < r → D (Q s, Q t) ≤ liminf (fun n => D (P n s, P n t)) atTop := fun s hs t ht h => by
    rcases lt_or_ge (liminf (fun n => D (P n s, P n t)) atTop) r with h' | h'
    · exact hlsc _ _ _ _ (fun n => hPV n hs) (fun n => hPV n ht) (hQV hs) (hQV ht) (hlim s hs) (hlim t ht) h'
    · exact h.le.trans h'
  -- on a short interval
  have hloc : ∀ u v, a ≤ u → v ≤ b → (∀ s ∈ Icc u v, ∀ t ∈ Icc u v, D (Q s, Q t) < r) → D.len Q u v ≤ liminf (fun n => D.len (P n) u v) atTop := fun u v hu hv h => by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    refine iSup_le fun p => ?_
    refine (Finset.sum_le_sum fun i _ => hpt _ (hsub (p.2.2.2 (i + 1))) _ (hsub (p.2.2.2 i)) (h _ (p.2.2.2 (i + 1)) _ (p.2.2.2 i))).trans ((sum_liminf_le _ _).trans ?_)
    exact liminf_le_liminf (Eventually.of_forall fun n => eVariationOn.sum_le (f := D.pt ∘ P n) (n := p.1) p.2.2.1 fun i => p.2.2.2 i)
  -- cut `[a,b]` into short intervals
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hQ.2
  obtain ⟨δ, hδ, hunif⟩ := EMetric.uniformContinuousOn_iff.1 huc r hr
  obtain ⟨δ', hδ', hδ''⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    exact ⟨q, by exact_mod_cast hq0, by rw [ENNReal.ofReal_coe_nnreal]; exact hq.le⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ')
  let c : ℕ → ℝ := fun k => min b (a + k * (δ' / 2))
  have hc0 : c 0 = a := by simp [c, hQ.1]
  have hcm : Monotone c := fun i j hij => min_le_min le_rfl (by gcongr)
  have hcN : c (2 * N) = b := min_eq_left (by rw [div_lt_iff₀ hδ'] at hN; push_cast; nlinarith)
  have hca : ∀ k, a ≤ c k := fun k => hc0 ▸ hcm (Nat.zero_le k)
  have hstep : ∀ k, c (k + 1) ≤ c k + δ' / 2 := fun k => by
    simp only [c]; push_cast
    rcases le_total b (a + k * (δ' / 2)) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  have key : ∀ k, D.len Q a (c k) ≤ liminf (fun n => D.len (P n) a (c k)) atTop := fun k => by
    induction k with
    | zero => rw [hc0, D.len_self]; exact zero_le
    | succ k ih =>
      have h1 := hloc (c k) (c (k + 1)) (hca k) (min_le_left _ _) fun s hs t ht => by
        refine hunif ⟨(hca k).trans hs.1, hs.2.trans (min_le_left _ _)⟩ ⟨(hca k).trans ht.1, ht.2.trans (min_le_left _ _)⟩ (lt_of_lt_of_le ?_ hδ'')
        rw [edist_dist, Real.dist_eq]
        refine (ENNReal.ofReal_lt_ofReal_iff hδ').2 ?_
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hstep k]
      rw [← D.len_add Q (hca k) (hcm (Nat.le_succ k))]
      refine (add_le_add ih h1).trans ((liminf_add_liminf_le _ _).trans_eq ?_)
      refine congrArg (fun f => liminf f atTop) (funext fun n => ?_)
      exact D.len_add (P n) (hca k) (hcm (Nat.le_succ k))
  have := key (2 * N); rwa [hcN] at this

/-- **Compactness.** Arcs `P n` of length `L n ≤ M` in compact sets `G n ↓ F`. There are a subsequence and a path `Q : [0,L₀] → F` of speed `≤ 1` such that the lengths converge to `L₀`, the paths (stopped at their ends) converge uniformly, and `P (φ n) (t n) → Q t` for all
times `t n → t`. In particular the ends converge to the ends, and the length of `Q` is at most `L₀ = lim L (φ n)`. For arcs in one compact `F` take `G n = F`. -/
theorem exists_subseq_limit (hD : Reg D) {G : ℕ → Set (Space d)} (hG : ∀ n, IsCompact (G n)) (hanti : Antitone G) (hF : ⋂ n, G n = F) {P : ℕ → ℝ → Space d} {L : ℕ → ℝ}
    (hP : ∀ n, IsArc D (G n) (P n) (L n)) (hM : ∀ n, L n ≤ M) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d) (L₀ : ℝ), StrictMono φ ∧ L₀ ∈ Icc 0 M ∧ Tendsto (fun n => L (φ n)) atTop (𝓝 L₀) ∧
      TendstoUniformlyOn (fun n s => P (φ n) (min s (L (φ n)))) Q atTop (Icc 0 L₀) ∧ MapsTo Q (Icc 0 L₀) F ∧ ContinuousOn Q (Icc 0 L₀) ∧ D.IsCurve Q 0 L₀ ∧
      (∀ s ∈ Icc 0 L₀, ∀ t ∈ Icc 0 L₀, D (Q s, Q t) ≤ ENNReal.ofReal |s - t|) ∧ (∀ s t, 0 ≤ s → s ≤ t → t ≤ L₀ → D.len Q s t ≤ ENNReal.ofReal (t - s)) ∧
      ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ n, t n ∈ Icc 0 (L (φ n))) → Tendsto t atTop (𝓝 t₀) → Tendsto (fun n => P (φ n) (t n)) atTop (𝓝 (Q t₀)) := by
  obtain ⟨L₀, hL₀, ψ, hψ, hψl⟩ := isCompact_Icc.tendsto_subseq (x := L) fun n => (⟨(hP n).1, hM n⟩ : L n ∈ Icc 0 M)
  have hPG : ∀ n, MapsTo (P n) (Icc 0 (L n)) (G 0) := fun n => (hP n).2.mono_right (hanti (Nat.zero_le n))
  obtain ⟨φ, Q, hφ, hu, hlip, hend, -⟩ := limit_paths hD (hG 0) (fun n => P (ψ n)) (fun n => L (ψ n)) L₀ (fun n => (hP _).1) (fun n => hPG _) (fun n s hs t ht => (hP _).dist_le hs ht) hψl
  have hl : Tendsto (fun n => L (ψ (φ n))) atTop (𝓝 L₀) := hψl.comp hφ.tendsto_atTop
  have hc : D.IsCurve Q 0 L₀ := ⟨hL₀.1, (lip_iff.2 hlip).continuousOn⟩
  have hQc : ContinuousOn Q (Icc 0 L₀) := isCurve_continuousOn hD hc
  have hsub : Tendsto (ψ ∘ φ) atTop atTop := (hψ.comp hφ).tendsto_atTop
  refine ⟨ψ ∘ φ, Q, L₀, hψ.comp hφ, hL₀, hl, hu, fun s hs => ?_, hQc, hc, hlip, fun s t hs hst ht => ?_, fun t t₀ ht hlim => ?_⟩
  · rw [← hF]
    refine mem_iInter.2 fun m => (hG m).isClosed.mem_of_tendsto (hu.tendsto_at hs) ?_
    filter_upwards [hsub.eventually_ge_atTop m] with n hn
    exact hanti hn ((hP _).2 ⟨le_min hs.1 (hP _).1, min_le_right _ _⟩)
  · exact len_le_of_lip ((lip_iff.2 hlip).mono (Icc_subset_Icc hs ht))
  · have ht₀ : t₀ ∈ Icc 0 L₀ := ⟨ge_of_tendsto' hlim fun n => (ht n).1, le_of_tendsto_of_tendsto' hlim hl fun n => (ht n).2⟩
    -- the times, cut at `L₀`
    replace ht : ∀ n, t n ∈ Icc 0 (L (ψ (φ n))) := ht
    have h1 : Tendsto (fun n => min (t n) L₀) atTop (𝓝 t₀) := by simpa [min_eq_left ht₀.2] using hlim.min (tendsto_const_nhds (x := L₀))
    have h2 : Tendsto (fun n => min (t n) L₀) atTop (𝓝[Icc 0 L₀] t₀) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => ⟨le_min (ht n).1 hL₀.1, min_le_right _ _⟩⟩
    have h3 : Tendsto (fun n => P (ψ (φ n)) (min (t n) L₀)) atTop (𝓝 (Q t₀)) :=
      (hu.tendsto_comp (hQc t₀ ht₀) h2).congr fun n => by rw [min_eq_left ((min_le_left _ _).trans (ht n).2)]
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨m, hm, hsep⟩ := Tkt.exists_sep_pos hD (hG 0) (half_pos hε)
    have h4 : Tendsto (fun n => t n - min (t n) L₀) atTop (𝓝 0) := by simpa using hlim.sub h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h4.eventually (gt_mem_nhds hm)).and (Metric.tendsto_nhds.1 h3 (ε / 2) (half_pos hε)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h5, h6⟩ := hN n hn
    have hmem : min (t n) L₀ ∈ Icc 0 (L (ψ (φ n))) := ⟨le_min (ht n).1 hL₀.1, (min_le_left _ _).trans (ht n).2⟩
    have h7 : dist (P (ψ (φ n)) (t n)) (P (ψ (φ n)) (min (t n) L₀)) < ε / 2 := by
      by_contra hcon
      have h8 := (hsep _ (hPG _ (ht n)) _ (not_lt.1 hcon)).trans ((hP _).dist_le (ht n) hmem)
      rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _)), ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (min_le_left _ _))] at h8
      linarith
    change dist (P (ψ (φ n)) (t n)) (Q t₀) < ε
    exact (dist_triangle _ (P (ψ (φ n)) (min (t n) L₀)) _).trans_lt (by linarith)

end ChargeContinuity.A7
