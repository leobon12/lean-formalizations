import AlmostSureLFPP.LimPkgB
import AlmostSureLFPP.LimNear

/-!
# Step B6n: limits are comparable with `D`, for all weights

* `one_dir`: for one weight `f_i` the change of measure gives a world with the field `h + f_i - c` on a measure with the same null sets; it has the same package (`pkg_transfer`), so B6b holds for it, and its bad events have small probability for the first measure too.
* `near_core`: along a subsequence almost surely no bad event happens; a limit of the pairs is then in `KComp` (`lim_one`).
* `main`: the statement `StB6n` from `StB6b` and `StB11`. Only `S_∞` for the given `(ψ,q,D)` is used (`near_core`, hypothesis `HS`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Lim
variable {d : ℕ}

/-! ### Numbers -/

theorem tendsto_two_neg {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) : Tendsto (fun n => (2 : ℝ) ^ (-u n)) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp hu)

/-- the level `m_n = ⌊v_n/8⌋` -/
def lvl (v : ℕ → ℝ) (n : ℕ) : ℕ := ⌊v n / 8⌋₊

theorem tendsto_lvl {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Tendsto (lvl v) atTop atTop := tendsto_nat_floor_atTop.comp (hv.atTop_div_const (by norm_num))

theorem tendsto_err {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Tendsto (fun n => (2 : ℝ) ^ (-((lvl v n : ℝ) / 8))) atTop (𝓝 0) :=
  tendsto_two_neg ((tendsto_natCast_atTop_atTop.comp (tendsto_lvl hv)).atTop_div_const (by norm_num))

theorem eventually_mul_vk {v ρ : ℕ → ℝ} (hv : Tendsto v atTop atTop) (hρ : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) {A : ℝ} (hA : 0 < A) : ∀ᶠ n in atTop, A * vk (ρ n) ≤ v n := by
  filter_upwards [hρ.eventually (gt_mem_nhds (inv_pos.2 hA)), hv.eventually (eventually_gt_atTop 0)] with n h1 h2
  rw [div_lt_iff₀ h2] at h1
  calc A * vk (ρ n) ≤ A * (A⁻¹ * v n) := mul_le_mul_of_nonneg_left h1.le hA.le
    _ = v n := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]

/-- `ε_n (1 + ρ_n) → 0` -/
theorem tendsto_rad {v ρ : ℕ → ℝ} (hv : Tendsto v atTop atTop) (hρ : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, (dep (v n)).1 * (1 + max (ρ n) 0) ≤ η := by
  have h1 := (tendsto_two_neg (hv.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually (gt_mem_nhds hη)
  filter_upwards [h1, eventually_mul_vk hv hρ two_pos] with n h1 h2
  have h3 : (2 : ℝ) ^ vk (ρ n) = 16 * max (ρ n) 0 + 16 := Real.rpow_logb two_pos (by norm_num) (by positivity)
  have h4 : 1 + max (ρ n) 0 ≤ (2 : ℝ) ^ vk (ρ n) := by rw [h3]; linarith [le_max_right (ρ n) 0]
  calc (dep (v n)).1 * (1 + max (ρ n) 0) ≤ (2 : ℝ) ^ (-v n) * (2 : ℝ) ^ vk (ρ n) := mul_le_mul_of_nonneg_left h4 (Real.rpow_pos_of_pos two_pos _).le
    _ = (2 : ℝ) ^ (-v n + vk (ρ n)) := (Real.rpow_add two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ (-(v n / 2)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ ≤ η := h1.le

/-! ### Scaling of lsc functions -/

/-- `K · M` -/
def scl (K : ℝ≥0∞) (hK : K ≠ ∞) (M : LSC d) : LSC d := ⟨fun p => K * M p, (ENNReal.continuous_const_mul hK).comp_lowerSemicontinuous M.2 fun _ _ h => mul_le_mul_right h K⟩

theorem continuous_scl (K : ℝ≥0∞) (hK : K ≠ ∞) : Continuous (scl (d := d) K hK) := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  let _ : MetricSpace (LSC d) := metrizableSpaceMetric _
  refine continuous_iff_seqContinuous.2 fun F M hF => (lsc_tendsto_iff _ _).2 (Dir.epi_perturb hK (T' := fun n p => F n p) (fun η hη => Eventually.of_forall fun n p => ?_) ((lsc_tendsto_iff _ _).1 hF))
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp η) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hη.le)
  exact ⟨le_mul_of_one_le_left bot_le h1, le_mul_of_one_le_left bot_le h1⟩

/-! ### One weight -/

variable [NeZero d]

/-- the bad event of B6b -/
def Bad (C₀ : ℝ) (F G : ExtMetric (Space d)) (R K δ : ℝ) : Prop := ¬ (AllPart F G R K C₀ δ ∧ AllPart G F R K C₀ δ)

/-- B6b for one metric and one package, at integers `R, K` -/
def Cmp6 (d : ℕ) [NeZero d] (k : Option (NoiseKernel d)) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ p₀ C₀ γ : ℝ) : Prop := ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ (C v₁ : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v → ∀ m : ℕ, m₀ ≤ m → 8 * (m : ℝ) ≤ v →
      P {ω | ¬ AllPart (W.M D ω) (W.T o ψ a v ω) R M C₀ ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))) ∧
      P {ω | ¬ AllPart (W.T o ψ a v ω) (W.M D ω) R M C₀ ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))

/-- the sequence version of B6b -/
theorem bad_tendsto {k : Option (NoiseKernel d)} {ψ : ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ p₀ C₀ γ : ℝ} (hγ : 0 < γ) (H : Cmp6 d k ψ D Λ p₀ C₀ γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : World (d := d) P} (hW : W.ker = k)
    {o : ℕ → Option (Mollifier d)} {ρ : ℕ → ℝ} {a : ℕ → Scale → ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) (hρ : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) (hF : ∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    Tendsto (fun n => P {ω | Bad C₀ (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) R K ((2 : ℝ) ^ (-((lvl v n : ℝ) / 8)))}) atTop (𝓝 0) := by
  obtain ⟨C, v₁, m₀, hC, hv₁, H⟩ := H R K hR hK
  have h0 : Tendsto (fun n => C * (2 : ℝ) ^ (-(γ * lvl v n))) atTop (𝓝 0) := by
    have := (tendsto_two_neg ((tendsto_natCast_atTop_atTop.comp (tendsto_lvl hv)).const_mul_atTop hγ)).const_mul C
    rwa [mul_zero] at this
  have h1 : Tendsto (fun n => ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * lvl v n))) + ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * lvl v n)))) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal h0).add (ENNReal.tendsto_ofReal h0)
    rwa [ENNReal.ofReal_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_mul_vk hv hρ (by linarith : (0 : ℝ) < v₁), (tendsto_lvl hv).eventually (eventually_ge_atTop m₀), hv.eventually (eventually_ge_atTop 0)] with n h1 h2 h3
  have h4 : 8 * (lvl v n : ℝ) ≤ v n := by have := Nat.floor_le (show 0 ≤ v n / 8 by linarith); change (lvl v n : ℝ) ≤ _ at this; linarith
  obtain ⟨e1, e2⟩ := H P W hW (o n) (ρ n) (a n) (v n) (hF n) h1 _ h2 h4
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add e1 e2))
  exact not_and_or.1 hω

/-- **One weight.** -/
theorem one_dir (hd : 2 ≤ d) {k : Option (NoiseKernel d)} {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space d, ℝ)} (hf : GirsDir d k f) {Λ p₀ C₀ γ : ℝ} (hγ : 0 < γ) (H : Cmp6 d k ψ D Λ p₀ C₀ γ)
    (HS : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : World (d := d) P} (hW : W.ker = k) {o : ℕ → Option (Mollifier d)} {ρ : ℕ → ℝ} {a : ℕ → Scale → ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hρ : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) (hF : ∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) (i : ℕ) :
    ∃ (c : ℝ) (g : ℕ → C(Space d, ℝ)) (h' : Ω → Distribution d), Measurable h' ∧ (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, |g n x - f i x| ≤ η) ∧
      (∀ᵐ ω ∂P, (∀ p, expWeight ψ (f i) (D (W.h ω)) p = ENNReal.ofReal (Real.exp (ψ * c)) * D (h' ω) p) ∧ (D (h' ω)).toExtMetric.IsLength ∧ EucCont (D (h' ω)).toExtMetric ∧ SInf (D (h' ω)).toExtMetric) ∧
      ∀ R K : ℝ, 1 ≤ R → 0 < K → Tendsto (fun n => P {ω | Bad C₀ (D (h' ω)).toExtMetric (pathMet ψ (W.φ (o n) ψ (a n) (v n) ω + (g n - ContinuousMap.const _ c))) R K ((2 : ℝ) ^ (-((lvl v n : ℝ) / 8)))}) atTop (𝓝 0) := by
  obtain ⟨c, fc, hr, hg⟩ := hf.girs i
  obtain ⟨P', _, W', h1, h2, hk, h3⟩ := hg P W hW
  refine ⟨c, fun n => fc (o n) (dep (v n)), W'.h, W'.isNormalizedLGF.1.measurable, fun η hη => ?_, ?_, fun R K hR hK => ?_⟩
  · obtain ⟨δ, hδ, hr⟩ := hr η hη
    filter_upwards [tendsto_rad hv hρ hδ] with n hn
    exact hr (o n) (max (ρ n) 0) (le_max_right _ _) (fun κ hκ => (adm_supp (hF n).adm κ hκ).trans (Metric.closedBall_subset_closedBall (le_max_left _ _))) _ hn
  · filter_upwards [h3, Dir.ae_weyl hD W.isNormalizedLGF, h2.ae_le (ST.ae_isLength hD P' W'.h W'.isNormalizedLGF), h2.ae_le (Nzr.ae_continuous_val P' W'.h hD W'.isNormalizedLGF), h2.ae_le (HS P' W'.h W'.isNormalizedLGF)] with ω e1 e2 e3 e4 e5
    exact ⟨fun p => by rw [e1.1, e2, Dir.expWeight_shift ψ c], e3, eucCont_of e4, e5⟩
  · have hF' : ∀ n, W'.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n) := fun n => ⟨adm_congr (hW.trans hk.symm) (hF n).adm, (hF n).nrm, fun w hw =>
      pkg_transfer hd hD (hW.trans hk.symm) (hF n).adm (by linarith [four_le_vk (ρ n), hw.1]) ((hF n).pkg w hw)⟩
    have h4 := tendsto_ac h2 (bad_tendsto hγ H hk hv hρ hF' hR hK)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
    refine measure_mono_ae ?_
    filter_upwards [h3] with ω hω hb
    have e : W'.φ (o n) ψ (a n) (v n) ω = W.φ (o n) ψ (a n) (v n) ω + (fc (o n) (dep (v n)) - ContinuousMap.const _ c) := by
      rw [World.φ, World.φ, hω.2 (o n) (ρ n) (hF n).adm _ (dep_le_one hn), nfld, nfld]; abel
    change Bad C₀ (D (W'.h ω)).toExtMetric (pathMet ψ (W'.φ (o n) ψ (a n) (v n) ω)) R K _
    rw [e]; exact hb

/-! ### All weights -/

local instance limMeasurableSpaceLSC' : MeasurableSpace (LSC d) := borel _
local instance limBorelSpaceLSC' : BorelSpace (LSC d) := ⟨rfl⟩

omit [NeZero d] in
theorem ewLSC_apply {ψ : ℝ} {f : C(Space d, ℝ)} {M : LSCMetric (Space d)} (h : LowerSemicontinuous (expWeight ψ f M)) (p : Space d × Space d) : ewLSC ψ f M p = expWeight ψ f M p := by
  have he : ewLSC ψ f M = ⟨expWeight ψ f M, h⟩ := dite_eq_left h
  rw [he]

/-- **B6n for one metric**, from B6b and `S_∞` for this metric. -/
theorem near_core (hd : 2 ≤ d) {k : Option (NoiseKernel d)} {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space d, ℝ)} (hf : GirsDir d k f) {Λ p₀ C₀ γ : ℝ} (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (H : Cmp6 d k ψ D Λ p₀ C₀ γ)
    (HS : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (hW : W.ker = k) (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (hρ : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) (hF : ∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) :
    Near P ψ C₀ f (fun ω => D (W.h ω)) fun n => W.φ (o n) ψ (a n) (v n) := by
  have hmeas : ∀ᶠ n in atTop, AEMeasurable (W.φ (o n) ψ (a n) (v n)) P := by
    filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
    exact (Slf.main_law d hd P P W W rfl (o n) (ρ n) (hF n).adm (dep (v n)) (Or.inr (dep_le_one hn))).1.snd.sub_const _
  refine ⟨hmeas, fun U hU hKU => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := inferInstance
  choose c g h' hm hg hae hbad using one_dir hd hD hf hγ H HS hW hv hρ hF
  obtain ⟨s, hs, hgood⟩ := exists_diag (P := P) (S := fun e n => {ω | Bad C₀ (D (h' e.unpair.1 ω)).toExtMetric (pathMet ψ (W.φ (o n) ψ (a n) (v n) ω + (g e.unpair.1 n - ContinuousMap.const _ (c e.unpair.1)))) ((e.unpair.2.unpair.1 + 1 : ℕ) : ℝ) ((e.unpair.2.unpair.2 + 1 : ℕ) : ℝ) ((2 : ℝ) ^ (-((lvl v n : ℝ) / 8)))})
    (fun e => hbad e.unpair.1 _ _ (by exact_mod_cast Nat.succ_pos _) (by positivity)) hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hns.comp hs.tendsto_atTop).eventually hmeas)
  set m : ℕ → ℕ := fun j => ns (s (j + N)) with hmdef
  have hm1 : Tendsto m atTop atTop := (hns.comp hs.tendsto_atTop).comp (tendsto_add_atTop_nat N)
  have hT : ∀ i j, AEMeasurable (fun ω => pLSC ψ (W.φ (o (m j)) ψ (a (m j)) (v (m j)) ω + f i)) P := fun i j => (Ner.measurable_pLSC ψ).comp_aemeasurable ((hN _ (Nat.le_add_left N j)).add_const _)
  have hlsc : ∀ i ω, (∀ p, expWeight ψ (f i) (D (W.h ω)) p = ENNReal.ofReal (Real.exp (ψ * c i)) * D (h' i ω) p) → expWeight ψ (f i) (D (W.h ω)) = scl _ ENNReal.ofReal_ne_top (D (h' i ω)).toEpigraph := fun i ω h => funext h
  have hA : ∀ i, AEMeasurable (fun ω => ewLSC ψ (f i) (D (W.h ω))) P := fun i => by
    have h1 : Measurable fun ω => scl _ (ENNReal.ofReal_ne_top (r := Real.exp (ψ * c i))) (D (h' i ω)).toEpigraph :=
      ((continuous_scl _ (ENNReal.ofReal_ne_top (r := Real.exp (ψ * c i)))).comp LSCMetric.isEmbedding_toEpigraph.continuous).measurable.comp ((measurable_D hD).comp (hm i))
    refine ⟨_, h1, ?_⟩
    filter_upwards [hae i] with ω hω
    have h2 := hlsc i ω hω.1
    refine Subtype.ext (funext fun p => ?_)
    exact (ewLSC_apply (by rw [h2]; exact (scl _ _ _).2) p).trans (congrFun h2 p)
  refine ⟨fun j => s (j + N), Ner.tendsto_measure_zero (fun j => ?_) ?_⟩
  · have h1 : AEMeasurable (fun ω i => (ewLSC ψ (f i) (D (W.h ω)), pLSC ψ (W.φ (o (m j)) ψ (a (m j)) (v (m j)) ω + f i))) P := AEMeasurable.of_eval fun i => (hA i).prodMk (hT i j)
    exact h1.nullMeasurableSet_preimage hU.measurableSet.compl
  · filter_upwards [ae_all_iff.2 hae, hgood] with ω h1 h2
    by_contra hcon
    obtain ⟨t, ht, h3⟩ := extraction_of_frequently_atTop (show ∃ᶠ j in atTop, (fun i => (ewLSC ψ (f i) (D (W.h ω)), pLSC ψ (W.φ (o (m j)) ψ (a (m j)) (v (m j)) ω + f i))) ∉ U from fun h => hcon (h.mono fun j hj hj' => hj hj'))
    obtain ⟨L, r, hr, hL⟩ := CompactSpace.tendsto_subseq fun j => (fun i => (ewLSC ψ (f i) (D (W.h ω)), pLSC ψ (W.φ (o (m (t j))) ψ (a (m (t j))) (v (m (t j))) ω + f i)) : ℕ → LSC d × LSC d)
    have hLU : L ∉ U := hU.isClosed_compl.mem_of_tendsto hL (Eventually.of_forall fun j => h3 (r j))
    refine hLU (hKU fun i p => ?_)
    set u : ℕ → ℕ := fun j => m (t (r j)) with hu
    have hu1 : Tendsto (fun j => t (r j) + N) atTop atTop := (tendsto_add_atTop_nat N).comp ((ht.comp hr).tendsto_atTop)
    have hu2 : Tendsto u atTop atTop := hm1.comp (ht.comp hr).tendsto_atTop
    have hLi := (tendsto_pi_nhds.1 hL) i
    have e1 : (L i).1 = ewLSC ψ (f i) (D (W.h ω)) := (tendsto_nhds_unique ((continuous_fst.tendsto _).comp hLi) tendsto_const_nhds)
    have e2 : Tendsto (fun j => pLSC ψ (W.φ (o (u j)) ψ (a (u j)) (v (u j)) ω + f i)) atTop (𝓝 (L i).2) := (continuous_snd.tendsto _).comp hLi
    obtain ⟨w1, w2, w3, w4⟩ := h1 i
    have key := lim_one (psi_pos hD) hC₀ w1 w2 w3 w4 (φ := fun j => W.φ (o (u j)) ψ (a (u j)) (v (u j)) ω) (g := fun j => g i (u j)) (fun η hη => hu2.eventually (hg i η hη)) ((tendsto_err hv).comp hu2) (fun R K hR hK => ?_) e2 p
    · rw [e1, ewLSC_apply (by rw [hlsc i ω w1]; exact (scl _ _ _).2)]
      exact key
    · have h4 := hu1.eventually (h2 (Nat.pair i (Nat.pair (R - 1) (K - 1))))
      filter_upwards [h4] with j hj
      simp only [Nat.unpair_pair, Nat.sub_add_cancel hR, Nat.sub_add_cancel hK] at hj
      exact not_not.1 hj

/-- **Step B6n.** -/
theorem main (d : ℕ) [NeZero d] (h6 : Skel.StB6b d) (h11 : Skel.StB11 d) : Skel.StB6n d := by
  intro hd k
  obtain ⟨p₀, hp₀, h6⟩ := h6 hd k
  refine ⟨p₀, hp₀, fun ψ q D hD f hf Λ hΛ => ?_⟩
  obtain ⟨C₀, γ, hC₀, hγ, H⟩ := h6 ψ q D hD Λ hΛ
  exact ⟨C₀, hC₀, fun P _ W hW o ρ a v hv hρ hF => near_core hd hD hf hC₀ hγ H (fun P _ h hh => h11 hd ψ q D hD P h hh) P W hW o ρ a v hv hρ hF⟩

end AlmostSureLFPP.Lim
