import PositiveQMetric.S12.WeightedReconstruction
import PositiveQMetric.S12.IntrinsicConnections
import SupercriticalLQGUniqueness.B2.DG20Lim.Diagonal
import Mathlib.Topology.Metrizable.Uniformity

/-!
# SV-12.14: global weighted epigraph and rational convergence

Proposition 12.16, paper p. 49, text lines 2610–2615. Common global
positive lower and finite upper weight bounds are retained. Compact
extraction, confinement, and path recovery are conclusions already proved
for the weighted metrics; no weighted convergence assertion is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric
variable {d : ℕ}

/-- A common global lower weight bound transfers the original large-annular
confinement conclusion to the weighted metrics. -/
theorem weighted_boundedCostConfinement
    (Dn : ℕ → ExtMetric (Space d)) (hvaln : ∀ n, Continuous (Dn n).val)
    (hconf : BoundedCostConfinementInput Dn)
    (wn : ℕ → Space d → ℝ) (hwn : ∀ n, Continuous (wn n))
    (hposn : ∀ n x, 0 < wn n x) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ n x, m ≤ wn n x) :
    BoundedCostConfinementInput
      (fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n)) := by
  intro K₀ hK₀ L
  obtain ⟨K, hK, N, hN⟩ := hconf K₀ hK₀ (Real.toNNReal ((L : ℝ) / m))
  refine ⟨K, hK, N, ?_⟩
  intro n hn P a b hP hstart hcost
  have hPc : (Dn n).IsCurve P a b := ⟨hP.1,
    ((Dn n).continuous_from_weighted (wn n) ((hwn n).comp (hvaln n))
      (hposn n)).comp_continuousOn hP.2⟩
  have hlen : (Dn n).len P a b ≤ ENNReal.ofReal ((L : ℝ) / m) := by
    apply (Dn n).len_le_of_weightedLen_le hP.1 hm (fun t _ => hlo n (P t))
    rw [← (Dn n).len_weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n) hPc.2]
    exact hcost
  apply hN n hn P a b hPc hstart
  simpa only [Real.coe_toNNReal _ (div_nonneg L.coe_nonneg hm.le)] using hlen

/-- Compact path extraction plus bounded-cost confinement gives the global
moving-endpoint lower inequality. This helper uses actual near-minimizing
metric-continuous curves and permits infinite limiting distances. -/
theorem global_distance_le_liminf_of_extraction_confinement
    (En : ℕ → ExtMetric (Space d)) (E : ExtMetric (Space d))
    (hEn : ∀ n, LengthMetricInput (En n))
    (hextract : CompactPathExtractionInput En E)
    (hconf : BoundedCostConfinementInput En)
    {xn yn : ℕ → Space d} {x y : Space d}
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y)) :
    E (x, y) ≤ liminf (fun n => En n (xn n, yn n)) atTop := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hLfin
  let L := liminf (fun n => En n (xn n, yn n)) atTop
  let r : ℝ≥0∞ := L + ε
  have hrfin : r < ⊤ := ENNReal.add_lt_top.mpr ⟨hLfin, by simp⟩
  have hLr : L < r := ENNReal.lt_add_right hLfin.ne (by exact_mod_cast hε.ne')
  let K₀ := insert x (range xn)
  have hK₀ : IsCompact K₀ := hx.isCompact_insert_range
  obtain ⟨K, hK, N, hN⟩ := hconf K₀ hK₀ r.toNNReal
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) hLr).and_eventually
      (eventually_ge_atTop N))
  have hInt (n : ℕ) : (En (φ n)).internal univ
      (⟨xn (φ n), mem_univ _⟩, ⟨yn (φ n), mem_univ _⟩) < r := by
    rw [(En (φ n)).internal_univ (hEn (φ n))]
    exact (hφr n).1
  choose Pn hPn hPU hP0 hP1 hlen hlip using
    fun n => (En (φ n)).exists_lipschitz_curve_of_internal_lt _ _ hrfin (hInt n)
  have hPK (n : ℕ) : MapsTo (Pn n) (Icc 0 1) K := by
    apply hN (φ n) (hφr n).2 (Pn n) 0 1 (hPn n)
    · rw [hP0 n]
      exact mem_insert_of_mem _ (mem_range_self (φ n))
    · simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hrfin.ne] using (hlen n).le
  obtain ⟨ψ, hψ, P, hP, _, hconv, hlenlim⟩ := hextract φ hφ K hK r.toNNReal Pn hPn hPK hlip
  have hP0' : P 0 = x := by
    have hcv := hconv.tendsto_at (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    have hcx : Tendsto (fun n => Pn (ψ n) 0) atTop (𝓝 x) := by
      simpa only [hP0, Function.comp_def] using hx.comp (hφ.comp hψ).tendsto_atTop
    exact tendsto_nhds_unique hcv hcx
  have hP1' : P 1 = y := by
    have hcv := hconv.tendsto_at (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    have hcy : Tendsto (fun n => Pn (ψ n) 1) atTop (𝓝 y) := by
      simpa only [hP1, Function.comp_def] using hy.comp (hφ.comp hψ).tendsto_atTop
    exact tendsto_nhds_unique hcv hcy
  have hdist : E (x, y) ≤ E.len P 0 1 := by
    simpa only [hP0', hP1'] using E.le_len P zero_le_one
  exact hdist.trans (hlenlim.trans
    (liminf_le_of_frequently_le (Frequently.of_forall fun n => (hlen (ψ n)).le)))

end PositiveQMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- Finite-path recovery gives the upper epigraph sequence. The existing
metric diagonal lemma chooses slowly among finite near-minimizing paths;
the lower clause supplies convergence of their actual endpoint distances. -/
theorem global_epigraph_recovery_of_finitePathRecovery
    (En : ℕ → ExtMetric (Space d)) (E : ExtMetric (Space d))
    (hE : LengthMetricInput E) (hrec : FinitePathRecoveryInput En E)
    (hlower : ∀ {xn yn : ℕ → Space d} {x y : Space d},
      Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) →
        E (x, y) ≤ liminf (fun n => En n (xn n, yn n)) atTop)
    (x y : Space d) :
    ∃ z : ℕ → Space d × Space d, Tendsto z atTop (𝓝 (x, y)) ∧
      Tendsto (fun n => En n (z n)) atTop (𝓝 (E (x, y))) := by
  by_cases htop : E (x, y) = ⊤
  · refine ⟨fun _ => (x, y), tendsto_const_nhds, ?_⟩
    have hlow := hlower (xn := fun _ => x) (yn := fun _ => y)
      tendsto_const_nhds tendsto_const_nhds
    rw [htop] at hlow ⊢
    exact tendsto_of_le_liminf_of_limsup_le hlow le_top
  have hfin : E (x, y) < ⊤ := lt_top_iff_ne_top.mpr htop
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδpos (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδ : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) :=
    by simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hInt (m : ℕ) : E.internal univ (⟨x, mem_univ _⟩, ⟨y, mem_univ _⟩) <
      E (x, y) + ENNReal.ofReal (δ m) := by
    rw [E.internal_univ hE]
    exact ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr (hδpos m)).ne'
  choose P a b hP hPU hP0 hP1 hlen using fun m => E.exists_curve_of_internal_lt _ _ (hInt m)
  have hlenfin (m : ℕ) : E.len (P m) (a m) (b m) < ⊤ :=
    (hlen m).trans (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩)
  have hlenlim : Tendsto (fun m => E.len (P m) (a m) (b m)) atTop (𝓝 (E (x, y))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hδ)
    · exact Eventually.of_forall fun m => by simpa only [hP0 m, hP1 m] using E.le_len (P m) (hP m).1
    · exact Eventually.of_forall fun m => (hlen m).le
  choose Q hQ hconv hlenQ hstart hend using fun m =>
    hrec (P m) (a m) (b m) (hP m) (hlenfin m) univ isOpen_univ (mapsTo_univ _ _)
  let : MetricSpace ℝ≥0∞ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  let F : ℕ → ℕ → (Space d × Space d) × ℝ≥0∞ := fun n m =>
    ((Q m n (a m), Q m n (b m)), (En n).len (Q m n) (a m) (b m))
  let A : ℕ → (Space d × Space d) × ℝ≥0∞ := fun m =>
    ((x, y), E.len (P m) (a m) (b m))
  have hF (m : ℕ) : Tendsto (fun n => F n m) atTop (𝓝 (A m)) := by
    have ha := (hconv m).tendsto_at (left_mem_Icc.mpr (hP m).1)
    have hb := (hconv m).tendsto_at (right_mem_Icc.mpr (hP m).1)
    rw [hP0 m] at ha
    rw [hP1 m] at hb
    exact (ha.prodMk_nhds hb).prodMk_nhds (hlenQ m)
  have hA : Tendsto A atTop (𝓝 ((x, y), E (x, y))) :=
    tendsto_const_nhds.prodMk_nhds hlenlim
  obtain ⟨k, _, hk⟩ := SupercriticalLQGUniqueness.B2.DG20Lim.exists_tendsto_diagonal F A
    ((x, y), E (x, y)) hF hA
  let z : ℕ → Space d × Space d := fun n => (F n (k n)).1
  have hz : Tendsto z atTop (𝓝 (x, y)) := hk.fst_nhds
  refine ⟨z, hz, tendsto_of_le_liminf_of_limsup_le
    (hlower hz.fst_nhds hz.snd_nhds) ?_⟩
  have hcost (n : ℕ) : En n (z n) ≤ (F n (k n)).2 :=
    (En n).le_len (Q (k n) n) (hQ (k n) n).1.1
  exact (limsup_le_limsup (Eventually.of_forall hcost)).trans hk.snd_nhds.limsup_eq.le

/-- The complete raw epigraph criterion follows from compact path lower
limits, confinement and finite-path recovery. -/
theorem epigraphConvergenceInput_of_path_limits
    (En : ℕ → ExtMetric (Space d)) (E : ExtMetric (Space d))
    (hE : LengthMetricInput E) (hEn : ∀ n, LengthMetricInput (En n))
    (hextract : CompactPathExtractionInput En E)
    (hconf : BoundedCostConfinementInput En)
    (hrec : FinitePathRecoveryInput En E) : EpigraphConvergenceInput En E := by
  have hlower : ∀ {xn yn : ℕ → Space d} {x y : Space d},
      Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) →
        E (x, y) ≤ liminf (fun n => En n (xn n, yn n)) atTop :=
    fun hx hy => global_distance_le_liminf_of_extraction_confinement En E hEn hextract hconf hx hy
  constructor
  · intro z q hz
    have hlow : (E q : EReal) ≤ (liminf (fun n => En n (z n)) atTop : ℝ≥0∞) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hlower hz.fst_nhds hz.snd_nhds)
    have hm : Monotone ((↑) : ℝ≥0∞ → EReal) := fun _ _ h =>
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
    rwa [hm.map_liminf_of_continuousAt _ continuous_coe_ennreal_ereal.continuousAt] at hlow
  · intro q
    obtain ⟨z, hz, hcost⟩ := global_epigraph_recovery_of_finitePathRecovery En E hE hrec hlower q.1 q.2
    exact ⟨z, hz, continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hcost⟩

/-- Fixed rational endpoints in the path-recovery predecessor give actual
rational evaluation convergence, including possible infinite values. -/
theorem rational_evaluation_tendsto_of_path_limits
    (En : ℕ → ExtMetric (Space d)) (E : ExtMetric (Space d))
    (hE : LengthMetricInput E) (hEn : ∀ n, LengthMetricInput (En n))
    (hextract : CompactPathExtractionInput En E)
    (hconf : BoundedCostConfinementInput En)
    (hrec : FinitePathRecoveryInput En E) (p q : Fin d → ℚ) :
    Tendsto (fun n => En n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
      (𝓝 (E (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) := by
  apply tendsto_of_le_liminf_of_limsup_le
    (global_distance_le_liminf_of_extraction_confinement En E hEn hextract hconf
      tendsto_const_nhds tendsto_const_nhds)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  let x := HigherDimLFPP.ratPt p
  let y := HigherDimLFPP.ratPt q
  have hstrict : E.internal univ (⟨x, mem_univ _⟩, ⟨y, mem_univ _⟩) < E (x, y) + ε := by
    rw [E.internal_univ hE]
    exact ENNReal.lt_add_right hfin.ne (by exact_mod_cast hε.ne')
  obtain ⟨P, a, b, hP, _, hP0, hP1, hlen⟩ := E.exists_curve_of_internal_lt _ _ hstrict
  have hlenfin : E.len P a b < ⊤ := hlen.trans (ENNReal.add_lt_top.mpr ⟨hfin, by simp⟩)
  obtain ⟨Qn, hQn, _, hlenQ, hQ0, hQ1⟩ := hrec P a b hP hlenfin univ isOpen_univ (mapsTo_univ _ _)
  have hcost (n : ℕ) : En n (x, y) ≤ (En n).len (Qn n) a b := by
    have hleft : Qn n a = x := (hQ0 p hP0 n).trans hP0
    have hright : Qn n b = y := (hQ1 q hP1 n).trans hP1
    simpa only [hleft, hright] using (En n).le_len (Qn n) (hQn n).1.1
  exact (limsup_le_limsup (Eventually.of_forall hcost)).trans (hlenQ.limsup_eq.le.trans hlen.le)

end PositiveQMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.14, Proposition 12.16: under common global two-sided weight bounds,
the weighted metrics converge epigraphically jointly with all their actual
rational evaluations, and every limiting rational evaluation is finite.
The common upper bound is retained exactly as in the paper. -/
theorem weighted_epigraph_tendsto
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : LengthMetricInput D.toExtMetric) (hb : MetricBallsBoundedInput D.toExtMetric)
    (hvaln : ∀ n, Continuous (Dn n).val) (hDn : ∀ n, LengthMetricInput (Dn n))
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    (hextract : CompactPathExtractionInput Dn D.toExtMetric)
    (hconf : BoundedCostConfinementInput Dn)
    (hrec : FinitePathRecoveryInput Dn D.toExtMetric)
    (hcoordinate : FiniteRationalCubeCoordinateInput Dn)
    (w : Space d → ℝ) (wn : ℕ → Space d → ℝ)
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K)
    (m M : ℝ) (hm : 0 < m)
    (hwnbounds : ∀ n x, m ≤ wn n x ∧ wn n x ≤ M)
    (hwbounds : ∀ x, m ≤ w x ∧ w x ≤ M) :
    let hpos := fun x => hm.trans_le (hwbounds x).1
    let hposn := fun n x => hm.trans_le (hwnbounds n x).1
    let W := D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos
    let Wn := fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n)
    EpigraphConvergenceInput Wn W ∧
      ∀ p q : Fin d → ℚ,
        Tendsto (fun n => Wn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
          (𝓝 (W (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) ∧
        W (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ⊤ := by
  let hpos := fun x => hm.trans_le (hwbounds x).1
  let hposn := fun n x => hm.trans_le (hwnbounds n x).1
  have hval := sv12_continuous_val D hb
  let W := D.toExtMetric.weighted w (hw.comp hval) hpos
  let Wn := fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n)
  have hW : LengthMetricInput W := D.toExtMetric.weighted_isLength w (hw.comp hval) hpos
  have hWn (n : ℕ) : LengthMetricInput (Wn n) :=
    (Dn n).weighted_isLength (wn n) ((hwn n).comp (hvaln n)) (hposn n)
  have hWextract : CompactPathExtractionInput Wn W :=
    weighted_compactPathExtraction D Dn hD hb hvaln hepi hextract w wn hw hwn hpos hposn hlimw
  have hWrec : FinitePathRecoveryInput Wn W :=
    weighted_finitePathRecovery D Dn hb hvaln hDn hepi hrec w wn hw hwn hpos hposn hlimw
  have hWconf : BoundedCostConfinementInput Wn := weighted_boundedCostConfinement Dn hvaln
    hconf wn hwn hposn hm (fun n x => (hwnbounds n x).1)
  refine ⟨epigraphConvergenceInput_of_path_limits Wn W hW hWn hWextract hWconf hWrec, ?_⟩
  intro p q
  refine ⟨rational_evaluation_tendsto_of_path_limits Wn W hW hWn hWextract hWconf hWrec p q, ?_⟩
  have hrat := intrinsic_rational_lt_top Dn D.toExtMetric hcoordinate hextract
    isOpen_univ isConnected_univ p q (mem_univ _) (mem_univ _)
  have hDfin : D.toExtMetric.FiniteDist (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) :=
    (D.toExtMetric.le_internal univ _).trans_lt hrat
  exact (D.toExtMetric.finiteDist_weighted_iff hD w (hw.comp hval) hpos _ _).mpr hDfin

end PositiveQMetric
