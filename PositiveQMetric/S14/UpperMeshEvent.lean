import PositiveQMetric.S14.UpperMesh

/-!
# SV-14.11 assembled: upper nice-mesh representatives and shrinking links

Lemma 13.7, item 1 and display (13.8), paper text lines 2997–3076 (PDF
pp. 56–57). One measurable event, of failure at most
`2(2N+1)^d Σ_(m ≥ L-1) 2^{dm} exp(-log 2 (1+m)^2)` (the §3 Peierls tail of
Lemma 3.1/3.3, i.e. `Σ_ℓ C 2^{dℓ} exp(-c(1+ℓ)^2)`), on which every point `x`
of the test band has lattice representatives `q_ℓ(x)` within
`C(1+ℓ)^2 ρ_ℓ` of `x` and actual E-links `q_ℓ(x) → q_(ℓ+1)(x)` inside `V` and
within the shrinking routing neighbourhood of `x`, of length at most the upper
charge (13.8) `C (1+ℓ)^{2d} T c_(σ_ℓ) exp(ξ G_(σ_ℓ)(v) + ξ O_ℓ(v))`, `v` the
level-`ℓ` cell centre of `x`, whenever `O_ℓ` dominates the coarse oscillation
on that neighbourhood (controlled on the SV-14.12 event).

Composition of `infinite_mesh_event_of_peierls` (the §3 good-mesh events at all
levels; no independence between levels) with the pathwise
`upper_mesh_representative_links`. Labels are the literal level-`m` good-edge
events `GoodEv m a`; nice labels are `NiceSitesOf` of two consecutive levels.
Inspected sites are finitely many: all others are artificially good
(`hNG`), which gives the finite-complement hypothesis of the routing lemma.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- Sites within sup distance `n` of the origin form a finite set. -/
theorem withinInf_origin_finite {d : ℕ} (n : ℤ) :
    {a : Zd d | WithinInf n a 0}.Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-n) n)
    (fun _ => Set.finite_Icc _ _)).subset
  intro a ha
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have h : |a i| ≤ n := by simpa using ha i
  exact abs_le.mp h

/-- The nice-label events of two consecutive levels. -/
def niceEvent {d : ℕ} {Ω : Type*} (GoodEv : ℕ → Zd d → Set Ω) (m : ℕ) (a : Zd d) : Set Ω :=
  {ω | a ∈ NiceSitesOf {b | ω ∈ GoodEv m b} {b | ω ∈ GoodEv (m + 1) b}}

/-- SV-14.11 (`upper_mesh_links`, assembled). -/
theorem upper_mesh_links {d : ℕ} (hd : 3 ≤ d) : ∃ L₀ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → ExtMetric (Fin d → ℝ)) (GoodEv : ℕ → Zd d → Set Ω)
    (_hmG : ∀ m a, MeasurableSet (GoodEv m a))
    (_hmN : ∀ m a, MeasurableSet (niceEvent GoodEv m a))
    (R N : ℕ) (ε θ : ℝ≥0∞) (_hθ : θ ≤ 1)
    (_hεθ : ε ≤ θ ^ ((R + 1) ^ d)) (_h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (_hεG : ∀ m a, P (GoodEv m a)ᶜ ≤ ε)
    (_hεN : ∀ m a, P (niceEvent GoodEv m a)ᶜ ≤ ε)
    (_hPBG : ∀ m, ProductBound P (fun a => (GoodEv m a)ᶜ) R)
    (_hPBN : ∀ m, ProductBound P (fun a => (niceEvent GoodEv m a)ᶜ) R)
    (_hNG : ∀ m a ω, ω ∉ GoodEv m a → WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (_hNN : ∀ m a ω, ω ∉ niceEvent GoodEv m a → WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (z : Fin d → ℝ) (r T : ℝ) (_hr : 0 < r) (_hT : 0 < T) (c : ℕ → ℝ) (_hc : ∀ m, 0 < c m)
    (ξ : ℝ) (G O : Ω → ℕ → (Fin d → ℝ) → ℝ) (inspection : Set (Fin d → ℝ))
    (_hins : workingAnnulus z r ⊆ inspection)
    (_hedge : ∀ ω m a, ω ∈ GoodEv m a →
      (fun i => z i + r * latPt (rscale m) a i) ∈ inspection →
      ∀ a', LAdj a a' →
        (E ω).weightedDistOn (fun y => Real.exp (-ξ * G ω m y))
          {y | ‖y - (fun i => z i + r * latPt (rscale m) a i)‖ < 2 * r * rscale m}
          ((fun i => z i + r * latPt (rscale m) a i),
            (fun i => z i + r * latPt (rscale m) a' i)) ≤ ENNReal.ofReal (T * c m)),
    ∀ L : ℕ, L₀ ≤ L → ∃ event : Set Ω, MeasurableSet event ∧
      (P eventᶜ).toReal ≤ (2 * (2 * (N : ℝ) + 1) ^ d) *
        (∑' m : ℕ, if L - 1 ≤ m then meshTailWeight d m else 0) ∧
      (∀ ω ∈ event, ∀ m, L - 1 ≤ m →
        SmallClusters {a | ω ∈ GoodEv m a} (2 * (1 + m) ^ 2) ∧
        SmallClusters (NiceSitesOf {a | ω ∈ GoodEv m a} {a | ω ∈ GoodEv (m + 1) a})
          (2 * (1 + m) ^ 2)) ∧
      ∀ ω ∈ event, ∀ x : Rd d, (fun i => z i + r * x i) ∈ testBand z r →
      (∀ m, L ≤ m → ∀ y : Fin d → ℝ,
        ‖y - (fun i => z i + r * x i)‖ <
          ((3 * 2 + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) * r →
        ξ * G ω (m + 1) y ≤
          ξ * G ω (m + 1) (cellCenter z (r * rscale m) (fun i => z i + r * x i)) +
          ξ * O ω m (cellCenter z (r * rscale m) (fun i => z i + r * x i))) →
      ∃ sx : ℕ → Zd d,
        (∀ m, L ≤ m →
          sx m ∈ infCluster (NiceSitesOf {b | ω ∈ GoodEv m b} {b | ω ∈ GoodEv (m + 1) b}) ∧
          ‖(fun i => z i + r * latPt (rscale m) (sx m) i) - (fun i => z i + r * x i)‖ ≤
            ((2 : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m * r) ∧
        ∀ m, L ≤ m →
          ∃ J : Path ((E ω).pt (fun i => z i + r * latPt (rscale m) (sx m) i))
              ((E ω).pt (fun i => z i + r * latPt (rscale (m + 1)) (sx (m + 1)) i)),
            pathLength J ≤ ENNReal.ofReal
              ((2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T) *
                (1 + (m : ℝ)) ^ (2 * d) * c (m + 1) * Real.exp
                  (ξ * G ω (m + 1) (cellCenter z (r * rscale m) (fun i => z i + r * x i)) +
                    ξ * O ω m (cellCenter z (r * rscale m) (fun i => z i + r * x i)))) ∧
            (∀ t, (E ω).val (J t) ∈ workingAnnulus z r) ∧
            ∀ t, ‖(E ω).val (J t) - (fun i => z i + r * x i)‖ <
              (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r := by
  obtain ⟨L₀, hL₀⟩ := upper_mesh_representative_links hd 2
  refine ⟨L₀, fun {Ω} _ P _ E GoodEv hmG hmN R N ε θ hθ hεθ h3 hεG hεN hPBG hPBN hNG hNN
    z r T hr hT c hc ξ G O inspection hins hedge L hL => ?_⟩
  obtain ⟨event, hmeas, hP, hsmall⟩ := infinite_mesh_event_of_peierls P GoodEv
    (niceEvent GoodEv) hmG hmN R N ε θ hθ hεθ h3 hεG hεN hPBG hPBN hNG hNN L
  refine ⟨event, hmeas, hP, fun ω hω m hm => hsmall ω hω m hm, fun ω hω x hx hosc => ?_⟩
  have hfin : ∀ m, ({a | ω ∈ GoodEv m a})ᶜ.Finite := fun m =>
    (withinInf_origin_finite ((N * 2 ^ m : ℕ) : ℤ)).subset fun a ha => hNG m a ω ha
  obtain ⟨sx, hsx, hlinks⟩ := hL₀ (E ω) (fun m => {a | ω ∈ GoodEv m a}) hfin L hL
    (fun m hm => (hsmall ω hω m (by omega)).1)
    (fun m hm => (hsmall ω hω m (by omega)).2)
    z r T hr hT c hc ξ (G ω) (O ω) inspection hins
    (fun m a ha hin a' hadj => hedge ω m a ha hin a' hadj) x hx hosc
  exact ⟨sx, fun m hm => ⟨(hsx m hm).1, by exact_mod_cast (hsx m hm).2⟩, hlinks⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.upper_mesh_links

namespace PositiveQMetric.S14

open MeasureTheory

/-- SV-14.10 → SV-14.11: a uniform moment bound for the normalized fine edge
distances (`fine_point_moment_bound`) gives a deterministic good-edge threshold
`T` whose vertex failure probability is at most any prescribed `ε > 0`
(`fine_vertex_failure_of_edge_moments`). -/
theorem goodEdge_threshold_of_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (Y : ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hY : ∀ m a i neg, AEMeasurable (fun ω => Y m a i neg ω ^ p) P)
    (hmom : ∀ m a i neg, (∫⁻ ω, Y m a i neg ω ^ p ∂P) ≤ C)
    (ε : ℝ≥0∞) (hε : 0 < ε) (_hεt : ε ≠ ⊤) :
    ∃ T : ℝ≥0∞, T ≠ 0 ∧ T ≠ ⊤ ∧ ∀ m a, P {ω | ¬ ∀ i neg, Y m a i neg ω ≤ T} ≤ ε := by
  set K : ℝ≥0∞ := (2 * d : ℝ≥0∞) * C with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.natCast_ne_top d)) hC
  set T : ℝ≥0∞ := (K / ε + 1) ^ (1 / p) with hT
  have hbase0 : K / ε + 1 ≠ 0 := by simp
  have hbaset : K / ε + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top hKt hε.ne', by simp⟩
  have hT0 : T ≠ 0 := by
    rw [hT]; exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hbase0) hbaset).ne'
  have hTt : T ≠ ⊤ := by
    rw [hT]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hbaset
  refine ⟨T, hT0, hTt, fun m a => ?_⟩
  have hb := fine_vertex_failure_of_edge_moments P (Y m a) hp C T hT0 hTt (hY m a) (hmom m a)
  refine hb.trans ?_
  have hTp : T ^ p = K / ε + 1 := by
    rw [hT, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [hTp, ← hK]
  calc K / (K / ε + 1) ≤ K / (K / ε) := ENNReal.div_le_div_left le_self_add _
    _ ≤ ε := by
        by_cases hK0 : K = 0
        · simp [hK0]
        · rw [ENNReal.div_div_cancel hK0 hKt]

/-- The nice-label marginal from the good-label marginal: a nice site needs its
own good label and the `13^d` labels of the next level within distance 6 of
`2a`. -/
theorem niceEvent_failure_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (GoodEv : ℕ → Zd d → Set Ω) (ε : ℝ≥0∞) (hε : ∀ m a, P (GoodEv m a)ᶜ ≤ ε) (m : ℕ)
    (a : Zd d) : P (niceEvent GoodEv m a)ᶜ ≤ (1 + 13 ^ d) * ε := by
  classical
  let box : Finset (Zd d) := Fintype.piFinset fun i => Finset.Icc ((2 • a) i - 6) ((2 • a) i + 6)
  have hbox : box.card = 13 ^ d := by
    rw [Fintype.card_piFinset]
    have h13 : ∀ i, (Finset.Icc ((2 • a) i - 6) ((2 • a) i + 6)).card = 13 := fun i => by
      rw [Int.card_Icc]; omega
    simp only [h13, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : (niceEvent GoodEv m a)ᶜ ⊆ (GoodEv m a)ᶜ ∪ ⋃ w ∈ box, (GoodEv (m + 1) w)ᶜ := by
    intro ω hω
    simp only [niceEvent, NiceSitesOf, mem_compl_iff, mem_setOf_eq, not_and, not_forall] at hω
    by_cases hg : ω ∈ GoodEv m a
    · obtain ⟨w, hw, hwg⟩ := hω hg
      refine Or.inr (mem_iUnion₂.mpr ⟨w, ?_, hwg⟩)
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have := abs_le.mp (hw i)
      constructor <;> linarith [this.1, this.2]
    · exact Or.inl hg
  calc P (niceEvent GoodEv m a)ᶜ ≤ P ((GoodEv m a)ᶜ ∪ ⋃ w ∈ box, (GoodEv (m + 1) w)ᶜ) :=
        measure_mono hsub
    _ ≤ P (GoodEv m a)ᶜ + ∑ w ∈ box, P (GoodEv (m + 1) w)ᶜ :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ε + ∑ _w ∈ box, ε := add_le_add (hε m a) (Finset.sum_le_sum fun w _ => hε (m + 1) w)
    _ = (1 + 13 ^ d) * ε := by
        rw [Finset.sum_const, hbox, nsmul_eq_mul, add_mul, one_mul]
        push_cast
        rfl

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.goodEdge_threshold_of_moments
#print axioms PositiveQMetric.S14.niceEvent_failure_le
