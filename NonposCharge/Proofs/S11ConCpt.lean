import NonposCharge.Proofs.S11ConReg

/-!
# `prop:contract`, part 4: compactness (Step 2) and the gain (end of Step 3)

Sequences are used instead of coverings. `exists_coarse_limit`: `𝔹_a` is sequentially compact for the uniform topology. `exists_path_limit`: paths `P_n` with `(T_n,P_n) ∈ 𝒦(D^{h_n},A_P)`, `h_n → 0`, `T_n ≥ ℓ₀ > 0`, have a limit in
`𝒦(D,A_P)`, and the time integrals of a continuous function with values in `[0,1]` are lower semicontinuous. For this `P_n` is run with the speed `e^{-ξε_n}`; then it is `1`-Lipschitz for `D`, and Lemma 9.2(b) applies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con

variable {d : ℕ}

theorem exists_coarse_limit {a : ℝ} (ha : 0 ≤ a) {g : ℕ → Space d → ℝ} (hg : ∀ n, IsCoarseFn a (g n)) :
    ∃ (φ : ℕ → ℕ) (g₀ : Space d → ℝ) (ε : ℕ → ℝ), StrictMono φ ∧ IsCoarseFn a g₀ ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n x, |g (φ n) x - g₀ x| ≤ ε n := by
  let S := {x : Space d // x ∈ cbox (0 : Space d) 17}
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_cbox (0 : Space d) 17)
  let p : ℕ → BoundedContinuousFunction S ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => g n x.1, (coarse_continuous ha (hg n)).comp continuous_subtype_val⟩
  have hp : ∀ n (x : S), p n x = g n x.1 := fun n x => rfl
  have hequi : Equicontinuous ((↑) : range p → S → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hK : (0 : ℝ) < d * a + 1 := by positivity
    refine ⟨ε / (d * a + 1), by positivity, fun y hy f => ?_⟩
    obtain ⟨n, hn⟩ := f.2
    rw [← hn]
    change dist (g n x.1) (g n y.1) < ε
    rw [dist_comm, Real.dist_eq]
    have h1 := coarse_dist (hg n) y.2 x.2
    have h2 : dist y.1 x.1 < ε / (d * a + 1) := hy
    rw [lt_div_iff₀ hK] at h2
    have h3 : (0 : ℝ) ≤ dist y.1 x.1 := dist_nonneg
    nlinarith
  have hcomp : IsCompact (closure (range p)) := BoundedContinuousFunction.arzela_ascoli (Icc (-a) a) isCompact_Icc _ (by
    rintro f x ⟨n, rfl⟩
    exact abs_le.1 (coarse_bdd (hg n) x.1)) hequi
  obtain ⟨q, -, φ, hφ, hq⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  let π : Space d → S := fun x => ⟨cubeProj 17 x, cubeProj_mem (by norm_num) x⟩
  have hb : ∀ n x, |g (φ n) x - q (π x)| ≤ dist (p (φ n)) q := fun n x => by
    rw [(hg (φ n)).2.2 x, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := p (φ n)) (g := q) (π x)
  have hε : Tendsto (fun n => dist (p (φ n)) q) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hq
  have hlim : ∀ x, Tendsto (fun n => g (φ n) x) atTop (𝓝 (q (π x))) := fun x =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hb n x) hε)
  refine ⟨φ, fun x => q (π x), _, hφ, ⟨fun x hx => ?_, fun x hx y hy r hr => ?_, fun x => ?_⟩, hε, hb⟩
  · exact le_of_tendsto' (hlim x).abs fun n => (hg _).1 x hx
  · exact le_of_tendsto' ((hlim x).sub (hlim y)).abs fun n => (hg _).2.1 x hx y hy r hr
  · refine tendsto_nhds_unique (hlim x) ((hlim (cubeProj 17 x)).congr fun n => ?_)
    exact ((hg (φ n)).2.2 x).symm

/-- `1`-Lipschitz after a change of speed. -/
theorem slow_lip {ξ ε : ℝ} (hξ : 0 < ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {h : Space d → ℝ} (hh : Continuous h) (hε : ∀ x, |h x| ≤ ε)
    {AP T : ℝ} {P : ℝ → Space d} (hP : InLevelClass (tiltMet ξ h D) AP T P) :
    ∀ s ∈ Icc 0 (Real.exp (ξ * ε) * T), ∀ s' ∈ Icc 0 (Real.exp (ξ * ε) * T),
      D (P (Real.exp (-(ξ * ε)) * s), P (Real.exp (-(ξ * ε)) * s')) ≤ ENNReal.ofReal |s - s'| := by
  set m := Real.exp (-(ξ * ε)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hmM : m * Real.exp (ξ * ε) = 1 := by rw [hm, ← Real.exp_add]; simp
  have key : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ Real.exp (ξ * ε) * T → D (P (m * s), P (m * s')) ≤ ENNReal.ofReal |s - s'| := fun s s' h0 h1 h2 => by
    have k1 : m * s ≤ m * s' := mul_le_mul_of_nonneg_left h1 hm0.le
    have k2 : m * s' ≤ T := by
      have := mul_le_mul_of_nonneg_left h2 hm0.le
      rwa [← mul_assoc, hmM, one_mul] at this
    have k0 : 0 ≤ m * s := by positivity
    have h3 := ((tiltMet ξ h D).le_len P k1).trans (hP.len_le _ _ k0 k1 k2)
    have h4 := (le_tilt hξ hD hh hε (P (m * s), P (m * s'))).trans h3
    rw [← mul_sub, ENNReal.ofReal_mul hm0.le] at h4
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hm0).ne' ENNReal.ofReal_ne_top).1 h4
  intro s hs s' hs'
  rcases le_total s s' with h | h
  · exact key s s' hs.1 h hs'.2
  · rw [D.comm, abs_sub_comm]; exact key s' s hs'.1 h hs.2

theorem exists_path_limit {ξ : ℝ} (hξ : 0 < ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {h : ℕ → Space d → ℝ} (hh : ∀ n, Continuous (h n))
    {ε : ℕ → ℝ} (hε : ∀ n x, |h n x| ≤ ε n) (hε0 : Tendsto ε atTop (𝓝 0)) {AP l₀ : ℝ} (hl₀ : 0 < l₀) {T : ℕ → ℝ} {P : ℕ → ℝ → Space d}
    (hP : ∀ n, InLevelClass (tiltMet ξ (h n) D) AP (T n) (P n)) (hT : ∀ n, l₀ ≤ T n) :
    ∃ (φ : ℕ → ℕ) (T₀ : ℝ) (Q : ℝ → Space d), StrictMono φ ∧ InLevelClass D AP T₀ Q ∧
      ∀ F : Space d → ℝ, Continuous F → (∀ x, F x ∈ Icc (0 : ℝ) 1) → ∀ c : ℝ, c < ∫ s in (0 : ℝ)..T₀, F (Q s) →
        ∀ᶠ n in atTop, c < ∫ s in (0 : ℝ)..T (φ n), F (P (φ n) s) := by
  obtain ⟨T₀, hT₀, φ, hφ, hTl⟩ := (isCompact_Icc (a := l₀) (b := AP)).tendsto_subseq fun n => ⟨hT n, (hP n).le⟩
  have hT0 : 0 < T₀ := hl₀.trans_le hT₀.1
  have hεφ := hε0.comp hφ.tendsto_atTop
  have hMl : Tendsto (fun n => Real.exp (ξ * ε (φ n))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp (hεφ.const_mul ξ)
    simpa [Function.comp_def] using this
  have hml : Tendsto (fun n => Real.exp (-(ξ * ε (φ n)))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp (hεφ.const_mul ξ).neg
    simpa [Function.comp_def] using this
  let R : ℕ → ℝ → Space d := fun n s => P (φ n) (Real.exp (-(ξ * ε (φ n))) * s)
  let l : ℕ → ℝ := fun n => Real.exp (ξ * ε (φ n)) * T (φ n)
  have hl : ∀ n, 0 ≤ l n := fun n => mul_nonneg (Real.exp_pos _).le (hP _).pos.le
  have hlim : Tendsto l atTop (𝓝 T₀) := by simpa using hMl.mul hTl
  have hmem : ∀ n, ∀ s ∈ Icc 0 (l n), Real.exp (-(ξ * ε (φ n))) * s ∈ Icc 0 (T (φ n)) := fun n s hs => by
    refine ⟨mul_nonneg (Real.exp_pos _).le hs.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos (-(ξ * ε (φ n)))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  have hend : ∀ n, Real.exp (-(ξ * ε (φ n))) * l n = T (φ n) := fun n => by
    change _ * (_ * _) = _
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hK : IsCompact (cbox (0 : Space d) 6 \ obox 0 5) := (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have hRF : ∀ n, MapsTo (R n) (Icc 0 (l n)) (cbox 0 6 \ obox 0 5) := fun n s hs => (hP _).mapsTo (hmem n s hs)
  have hRlip : ∀ n, ∀ s ∈ Icc 0 (l n), ∀ s' ∈ Icc 0 (l n), D (R n s, R n s') ≤ ENNReal.ofReal |s - s'| := fun n =>
    slow_lip hξ hD (hh _) (hε _) (hP _)
  obtain ⟨ψ, Q, hψ, hunif, hlip, hQe, -⟩ := limit_paths hD hK R l T₀ hl hRF hRlip hlim
  have hmin : ∀ n (s : ℝ), 0 ≤ s → min s (l n) ∈ Icc 0 (l n) := fun n s hs => ⟨le_min hs (hl n), min_le_right _ _⟩
  have hpt : ∀ s ∈ Icc 0 T₀, Tendsto (fun n => R (ψ n) (min s (l (ψ n)))) atTop (𝓝 (Q s)) := fun s hs => hunif.tendsto_at hs
  have hQlip := lip_iff.2 hlip
  have hcs : ∀ r : ℝ, IsClosed (lsph (0 : Space d) r) := fun r => (HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  refine ⟨φ ∘ ψ, T₀, Q, hφ.comp hψ, ⟨hT0, hT₀.2, ⟨hT0.le, hQlip.continuousOn⟩, fun s hs => ?_, ?_, ?_, fun s s' h0 h1 h2 => ?_⟩, fun F hF hF1 c hc => ?_⟩
  · exact hK.isClosed.mem_of_tendsto (hpt s hs) (Eventually.of_forall fun n => hRF _ (hmin _ s hs.1))
  · refine (hcs 5).mem_of_tendsto (hpt 0 ⟨le_rfl, hT0.le⟩) (Eventually.of_forall fun n => ?_)
    rw [min_eq_left (hl _)]
    change P _ (_ * 0) ∈ _
    rw [mul_zero]; exact (hP _).start
  · refine (hcs 6).mem_of_tendsto hQe (Eventually.of_forall fun n => ?_)
    change P _ (_ * l _) ∈ _
    rw [hend]; exact (hP _).stop
  · exact len_le_of_lip (hQlip.mono (Icc_subset_Icc h0 h2))
  · -- the time integrals
    have hRc : ∀ n, ContinuousOn (R n) (Icc 0 (l n)) := fun n => isCurve_continuousOn hD ⟨hl n, (lip_iff.2 (hRlip n)).continuousOn⟩
    let G : ℕ → ℝ → ℝ := fun n s => F (R (ψ n) (min s (l (ψ n))))
    have hGc : ∀ n, ContinuousOn (G n) (Ici 0) := fun n =>
      hF.comp_continuousOn ((hRc _).comp (continuous_id.min continuous_const).continuousOn fun s hs => hmin _ s hs)
    have hGi : ∀ n (s s' : ℝ), 0 ≤ s → 0 ≤ s' → IntervalIntegrable (G n) volume s s' := fun n s s' h0 h1 =>
      ((hGc n).mono fun r hr => (le_min h0 h1).trans hr.1).intervalIntegrable
    have hint : Tendsto (fun n => ∫ s in (0 : ℝ)..T₀, G n s) atTop (𝓝 (∫ s in (0 : ℝ)..T₀, F (Q s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun n => ?_)
        (Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_) intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
      · rw [uIoc_of_le hT0.le]
        exact ((hGc n).mono fun r hr => hr.1.le).aestronglyMeasurable measurableSet_Ioc
      · rw [Real.norm_eq_abs, abs_of_nonneg (hF1 _).1]; exact (hF1 _).2
      · rw [uIoc_of_le hT0.le] at hs
        exact (hF.tendsto _).comp (hpt s ⟨hs.1.le, hs.2⟩)
    have hlψ : Tendsto (fun n => l (ψ n)) atTop (𝓝 T₀) := hlim.comp hψ.tendsto_atTop
    have hle : ∀ n, ∫ s in (0 : ℝ)..T₀, G n s ≤ (∫ s in (0 : ℝ)..l (ψ n), F (R (ψ n) s)) + |T₀ - l (ψ n)| := fun n => by
      have e1 : ∫ s in (0 : ℝ)..l (ψ n), F (R (ψ n) s) = ∫ s in (0 : ℝ)..l (ψ n), G n s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (hl _)] at hs
        simp only [G, min_eq_left hs.2]
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hGi n 0 (l (ψ n)) le_rfl (hl _)) (hGi n (l (ψ n)) T₀ (hl _) hT0.le)
      have e3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l (ψ n)) (b := T₀) (f := G n) (C := 1) fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF1 _).1]; exact (hF1 _).2
      rw [e1, ← e2]
      rw [Real.norm_eq_abs, one_mul] at e3
      linarith [le_abs_self (∫ s in l (ψ n)..T₀, G n s)]
    have hsub : ∀ n, ∫ s in (0 : ℝ)..T (φ (ψ n)), F (P (φ (ψ n)) s) = Real.exp (-(ξ * ε (φ (ψ n)))) * ∫ s in (0 : ℝ)..l (ψ n), F (R (ψ n) s) := fun n => by
      have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := l (ψ n)) (f := fun s => F (P (φ (ψ n)) s)) (Real.exp (-(ξ * ε (φ (ψ n)))))
      rw [mul_zero, hend] at this
      exact this.symm
    have hlow : Tendsto (fun n => Real.exp (-(ξ * ε (φ (ψ n)))) * ((∫ s in (0 : ℝ)..T₀, G n s) - |T₀ - l (ψ n)|)) atTop (𝓝 (∫ s in (0 : ℝ)..T₀, F (Q s))) := by
      have k1 : Tendsto (fun n => |T₀ - l (ψ n)|) atTop (𝓝 0) := by simpa using (hlψ.const_sub T₀).abs
      simpa using (hml.comp hψ.tendsto_atTop).mul (hint.sub k1)
    filter_upwards [hlow.eventually (lt_mem_nhds hc)] with n hn
    refine hn.trans_le ?_
    change _ ≤ ∫ s in (0 : ℝ)..T (φ (ψ n)), F (P (φ (ψ n)) s)
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (by linarith [hle n]) (Real.exp_pos _).le

/-- The gain of the limit path: the time in `int A`, where `e^{-ξf} = λ ≤ 1/4`. -/
theorem gain_limit {ξ T₀ l₀ lam : ℝ} {f : Space d → ℝ} (hξ : 0 < ξ) (hf : NonposCharge.IsBump f) (hT₀ : 0 ≤ T₀) (hl₀ : 0 < l₀) {Q : ℝ → Space d} (hQ : ContinuousOn Q (Icc 0 T₀)) {U : Set (Space d)}
    (hU : IsOpen U) (hfU : ∀ x ∈ U, Real.exp (-ξ * f x) = lam) (hlam : lam ≤ 1 / 4)
    (hvol : ENNReal.ofReal (7 / 8 * l₀) ≤ volume {s | s ∈ Icc 0 T₀ ∧ Q s ∈ U}) : 1 / 2 * l₀ < ∫ s in (0 : ℝ)..T₀, (1 - Real.exp (-ξ * f (Q s))) := by
  set S := {s | s ∈ Icc 0 T₀ ∧ Q s ∈ U} with hS
  have hSm : MeasurableSet S := by
    obtain ⟨W, hW, hWe⟩ := continuousOn_iff'.1 hQ U hU
    have : S = W ∩ Icc 0 T₀ := by rw [← hWe]; ext s; exact and_comm
    rw [this]; exact hW.measurableSet.inter measurableSet_Icc
  have hSf : volume S ≠ ∞ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono fun s hs => hs.1 : volume S ≤ volume (Icc 0 T₀))
  have hc : ContinuousOn (fun s => 1 - Real.exp (-ξ * f (Q s))) (Icc 0 T₀) :=
    continuousOn_const.sub ((Bind.continuous_wt (ξ := ξ) hf).comp_continuousOn hQ)
  have hi := hc.integrableOn_Icc (μ := volume)
  rw [intervalIntegral.integral_of_le hT₀, ← integral_Icc_eq_integral_Ioc]
  have h1 : ∫ s in S, (3 / 4 : ℝ) ≤ ∫ s in S, (1 - Real.exp (-ξ * f (Q s))) := by
    refine setIntegral_mono_on (integrableOn_const hSf) (hi.mono_set fun s hs => hs.1) hSm fun s hs => ?_
    rw [hfU _ hs.2]; linarith
  have h2 : ∫ s in S, (1 - Real.exp (-ξ * f (Q s))) ≤ ∫ s in Icc 0 T₀, (1 - Real.exp (-ξ * f (Q s))) :=
    setIntegral_mono_set hi (Eventually.of_forall fun s => sub_nonneg.2 (Bind.wt_le_one hξ hf _)) (Eventually.of_forall fun s hs => hs.1)
  rw [setIntegral_const, smul_eq_mul] at h1
  have h3 : 7 / 8 * l₀ ≤ volume.real S := (ENNReal.ofReal_le_iff_le_toReal hSf).1 hvol
  linarith

end NonposCharge.Proofs.Con
