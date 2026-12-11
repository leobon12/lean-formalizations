import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.Field.StandardBorel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lemma A.1: a Polish model of the distributions in which every test pairing is continuous

Paper, Lemma A.1 (text lines 5170–5211, pp. 98–99): "Every smooth test pairing is a continuous
linear functional on the appropriate local H⁻ˢ space, because the test has finite Hˢ norm."
What the coupled extractions (SV-11.2, I08) actually use is a complete separable metric topology
on the field carrier, compatible with its Borel σ-field, for which **every** smooth test pairing
is continuous. This file constructs one on the actual carrier `Distribution d = 𝒟'(ℝ^d)` with its
cylinder σ-algebra, without Sobolev spaces.

Construction. `pairJ ⊤ h` (HigherDimLQGMetric) records the pairings of `h` with the countable
family of integer combinations `comb c` of the dense sequences `distGen` in the spaces `𝓓_{K_n}`.
We add, for every compact `K_n` of the library's exhaustion and every order `N`, the best
order-`N` constant
`M_{n,N}(h) = sup_c |h(comb c)| / p_N(comb c) ∈ [0, ∞]` over the `comb c` supported in `K_n`
(`i08OrderConst`). The map `i08Embed h = (pairJ ⊤ h, (M_{n,N}(h))_{n,N})` into the Polish space
`I08Coord = ℝ^J × [0,∞]^{ℕ×ℕ}` is a measurable injection (Lusin–Souslin gives a Borel range).
Mathlib's change of topology (`MeasurableSet.isClopenable`) gives a finer Polish topology on
`I08Coord` with the same Borel sets in which the range is closed; `I08FieldModel d` carries the
induced topology. It is Polish and its Borel σ-algebra is the cylinder σ-algebra.

Continuity of a pairing `h ↦ h ψ` (`i08_tendsto_pairing`): `ψ` is supported in some `K_n`, and `h₀`
has a finite order constant `M_{n,N}(h₀)` for some `N` (every distribution has locally finite
order; `range_pairJ_subset`). Near `h₀` the coordinate `M_{n,N}(h) < M_{n,N}(h₀) + 1`, so
`|h φ| ≤ (M_{n,N}(h₀)+1) p_N(φ)` on all of `𝓓_{K_n}` (`i08_order_bound`, by density of the
combinations). Approximating `ψ` within `p_N`-distance `δ` by a combination `comb c` and using the
coordinate `h(comb c)` gives `|h ψ - h₀ ψ| < ε`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal Distributions

namespace PositiveQMetric.Interfaces

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The order-`N` seminorm `p_N` on `𝓓_{K_n}`, `K_n` the library's compact exhaustion of `ℝ^d`. -/
abbrev i08Sem (d n N : ℕ) : Seminorm ℝ 𝓓^{⊤}_{exhaustK (⊤ : Opens (Rd d)) n}(Rd d, ℝ) :=
  ContDiffMapSupportedIn.supSeminorm ℝ (Rd d) ℝ ⊤ (exhaustK ⊤ n) N

/-- The best order-`N` constant on `K_n` of a coordinate vector `a = pairJ ⊤ h`:
`sup_c |a c| / p_N(comb c)` over the combinations supported in `K_n`. -/
def i08OrderConst (d n N : ℕ) (a : CoordJ → ℝ) : ℝ≥0∞ :=
  ⨆ (c : CoordJ) (hc : tsupport (comb (⊤ : Opens (Rd d)) c : Rd d → ℝ) ⊆
      (exhaustK (⊤ : Opens (Rd d)) n : Set (Rd d))),
    ENNReal.ofReal |a c| / ENNReal.ofReal (i08Sem d n N (mkT (K := exhaustK ⊤ n) ⊤ (comb ⊤ c) hc))

theorem measurable_i08OrderConst (d n N : ℕ) : Measurable (i08OrderConst d n N) := by
  unfold i08OrderConst
  refine Measurable.iSup fun c => Measurable.iSup fun hc => ?_
  exact (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (measurable_pi_apply c))).div_const _

/-- The Polish coordinate space: all `distGen`-combination pairings and all order constants. -/
abbrev I08Coord : Type := (CoordJ → ℝ) × (ℕ × ℕ → ℝ≥0∞)

instance : PolishSpace (CoordJ → ℝ) :=
  { toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := inferInstance }

instance : PolishSpace (ℕ × ℕ → ℝ≥0∞) :=
  { toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := inferInstance }

/-- The coordinate embedding of the distributions. -/
def i08Embed (d : ℕ) (h : Distribution d) : I08Coord :=
  (pairJ ⊤ h, fun nN => i08OrderConst d nN.1 nN.2 (pairJ ⊤ h))

theorem measurable_i08Embed (d : ℕ) : Measurable (i08Embed d) :=
  (measurable_pairJ ⊤).prodMk (Measurable.of_eval fun nN =>
    (measurable_i08OrderConst d nN.1 nN.2).comp (measurable_pairJ ⊤))

theorem injective_i08Embed (d : ℕ) : Function.Injective (i08Embed d) :=
  fun _ _ e => injective_pairJ ⊤ (congrArg Prod.fst e)

/-- The cylinder σ-algebra is the pull-back of the coordinate σ-algebra. -/
theorem i08_measurableSpace_eq_comap (d : ℕ) :
    (inferInstance : MeasurableSpace (Distribution d)) =
      MeasurableSpace.comap (i08Embed d) inferInstance := by
  refine le_antisymm ?_ (measurable_i08Embed d).comap_le
  change DistOn.measurableSpace (⊤ : Opens (Rd d)) ≤ _
  rw [distOn_measurableSpace_eq_comap_pairJ ⊤]
  have : pairJ (⊤ : Opens (Rd d)) = Prod.fst ∘ i08Embed d := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Every distribution satisfies, on all of `𝓓_{K_n}`, the bound by its order constant. -/
theorem i08_order_bound {d : ℕ} (h : Distribution d) (n N : ℕ)
    (hM : i08OrderConst d n N (pairJ ⊤ h) ≠ ∞)
    (ψ : 𝓓^{⊤}_{exhaustK (⊤ : Opens (Rd d)) n}(Rd d, ℝ)) :
    ENNReal.ofReal |h (iotaK ⊤ n ψ)| ≤
      i08OrderConst d n N (pairJ ⊤ h) * ENNReal.ofReal (i08Sem d n N ψ) := by
  set M := i08OrderConst d n N (pairJ ⊤ h) with hMdef
  let L : 𝓓^{⊤}_{exhaustK (⊤ : Opens (Rd d)) n}(Rd d, ℝ) →L[ℝ] ℝ :=
    (h : TestOn (⊤ : Opens (Rd d)) →L[ℝ] ℝ).comp (iotaK ⊤ n)
  have hcont : Continuous (i08Sem d n N) :=
    (ContDiffMapSupportedIn.withSeminorms' ℝ (Rd d) ℝ ⊤ (exhaustK ⊤ n)).continuous_seminorm N
  have hclosed : IsClosed {φ : 𝓓^{⊤}_{exhaustK (⊤ : Opens (Rd d)) n}(Rd d, ℝ) |
      ENNReal.ofReal |L φ| ≤ M * ENNReal.ofReal (i08Sem d n N φ)} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (continuous_abs.comp L.continuous))
      ((ENNReal.continuous_const_mul hM).comp (ENNReal.continuous_ofReal.comp hcont))
  have hsub : (combSub (⊤ : Opens (Rd d)) n : Set _) ⊆
      {φ | ENNReal.ofReal |L φ| ≤ M * ENNReal.ofReal (i08Sem d n N φ)} := by
    rintro φ ⟨c, hc⟩
    have hsupp : tsupport (comb (⊤ : Opens (Rd d)) c : Rd d → ℝ) ⊆
        (exhaustK (⊤ : Opens (Rd d)) n : Set (Rd d)) := by
      rw [hc]
      exact φ.tsupport_subset
    have hmk : mkT (K := exhaustK ⊤ n) ⊤ (comb ⊤ c) hsupp = φ := by
      ext x
      change (comb (⊤ : Opens (Rd d)) c) x = φ x
      rw [hc]
      rfl
    have hle : ENNReal.ofReal |pairJ ⊤ h c| /
        ENNReal.ofReal (i08Sem d n N (mkT (K := exhaustK ⊤ n) ⊤ (comb ⊤ c) hsupp)) ≤ M :=
      le_iSup₂ (f := fun (c : CoordJ)
        (hc : tsupport (comb (⊤ : Opens (Rd d)) c : Rd d → ℝ) ⊆
          (exhaustK (⊤ : Opens (Rd d)) n : Set (Rd d))) =>
          ENNReal.ofReal |pairJ ⊤ h c| /
            ENNReal.ofReal (i08Sem d n N (mkT (K := exhaustK ⊤ n) ⊤ (comb ⊤ c) hc)))
        c hsupp
    rw [hmk, ENNReal.div_le_iff_le_mul (Or.inr hM) (Or.inl ENNReal.ofReal_ne_top)] at hle
    change ENNReal.ofReal |h (iotaK ⊤ n φ)| ≤ _
    rw [← hc]
    exact hle
  have hall := hclosed.closure_subset_iff.mpr hsub
  rw [(dense_combSub (⊤ : Opens (Rd d)) n).closure_eq] at hall
  exact hall (mem_univ ψ)

/-- Every distribution has a finite order constant on every `K_n`. -/
theorem i08_order_finite {d : ℕ} (h : Distribution d) (n : ℕ) :
    ∃ N, i08OrderConst d n N (pairJ ⊤ h) ≠ ∞ := by
  have hr := range_pairJ_subset (⊤ : Opens (Rd d)) ⟨h, rfl⟩
  obtain ⟨C, hC⟩ := mem_iUnion.mp (mem_iInter.mp hr.2 n)
  obtain ⟨N, hN⟩ := mem_iUnion.mp hC
  refine ⟨N, ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_⟩
  refine iSup₂_le fun c hc => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg C)]
  exact ENNReal.ofReal_le_ofReal (hN c hc)

/-- **Continuity of every test pairing** for the topology induced by the coordinate embedding
(stated as a filter limit). -/
theorem i08_tendsto_pairing {d : ℕ} (ψ : Test d) (h₀ : Distribution d) :
    Tendsto (fun h : Distribution d => h ψ) (comap (i08Embed d) (𝓝 (i08Embed d h₀)))
      (𝓝 (h₀ ψ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_exhaustK_superset (⊤ : Opens (Rd d))
    (ψ.hasCompactSupport.isCompact) (subset_univ _)
  let φ := mkT (⊤ : Opens (Rd d)) ψ hn
  have hφ : iotaK ⊤ n φ = ψ := by ext; rfl
  obtain ⟨N, hN⟩ := i08_order_finite h₀ n
  set M₀ := i08OrderConst d n N (pairJ ⊤ h₀) with hM₀
  set B : ℝ := M₀.toReal + 1 with hBdef
  have hB : 0 < B := by positivity
  have hBM : ENNReal.ofReal B = M₀ + 1 := by
    rw [hBdef, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hN,
      ENNReal.ofReal_one]
  set δ : ℝ := ε / (4 * B) with hδdef
  have hδ : 0 < δ := by positivity
  have hcont : Continuous (i08Sem d n N) :=
    (ContDiffMapSupportedIn.withSeminorms' ℝ (Rd d) ℝ ⊤ (exhaustK ⊤ n)).continuous_seminorm N
  have hopen : IsOpen {x : 𝓓^{⊤}_{exhaustK (⊤ : Opens (Rd d)) n}(Rd d, ℝ) |
      i08Sem d n N (φ - x) < δ} :=
    isOpen_lt (hcont.comp (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨x, hxS, hxV⟩ := (dense_combSub (⊤ : Opens (Rd d)) n).exists_mem_open hopen
    ⟨φ, by simp only [mem_ofPred_eq, sub_self, map_zero]; exact hδ⟩
  obtain ⟨c, hc⟩ := hxS
  have hxV' : i08Sem d n N (φ - x) < δ := hxV
  -- the two coordinate conditions near `h₀`
  have hE1 : ∀ᶠ h in comap (i08Embed d) (𝓝 (i08Embed d h₀)),
      i08OrderConst d n N (pairJ ⊤ h) < M₀ + 1 := by
    have hg : Continuous (fun y : I08Coord => y.2 (n, N)) :=
      (continuous_apply (n, N)).comp continuous_snd
    have : ∀ᶠ y in 𝓝 (i08Embed d h₀), y.2 (n, N) < M₀ + 1 :=
      hg.continuousAt.eventually (gt_mem_nhds (ENNReal.lt_add_right hN one_ne_zero))
    exact this.comap _
  have hE2 : ∀ᶠ h in comap (i08Embed d) (𝓝 (i08Embed d h₀)),
      dist (h (comb ⊤ c)) (h₀ (comb ⊤ c)) < ε / 2 := by
    have hg : Continuous (fun y : I08Coord => y.1 c) :=
      (continuous_apply c).comp continuous_fst
    have : ∀ᶠ y in 𝓝 (i08Embed d h₀), dist (y.1 c) ((i08Embed d h₀).1 c) < ε / 2 :=
      Metric.tendsto_nhds.mp (hg.tendsto (i08Embed d h₀)) (ε / 2) (by positivity)
    exact this.comap _
  filter_upwards [hE1, hE2] with h h1 h2
  have bound (g : Distribution d) (hg : i08OrderConst d n N (pairJ ⊤ g) ≤ M₀ + 1) :
      |g (iotaK ⊤ n (φ - x))| ≤ B * δ := by
    have hgt : i08OrderConst d n N (pairJ ⊤ g) ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [← hBM]; exact ENNReal.ofReal_ne_top) hg
    have hb := i08_order_bound g n N hgt (φ - x)
    have h2' : ENNReal.ofReal |g (iotaK ⊤ n (φ - x))| ≤ ENNReal.ofReal (B * δ) := by
      calc ENNReal.ofReal |g (iotaK ⊤ n (φ - x))|
          ≤ i08OrderConst d n N (pairJ ⊤ g) * ENNReal.ofReal (i08Sem d n N (φ - x)) := hb
        _ ≤ (M₀ + 1) * ENNReal.ofReal δ :=
          mul_le_mul' hg (ENNReal.ofReal_le_ofReal hxV'.le)
        _ = ENNReal.ofReal (B * δ) := by rw [ENNReal.ofReal_mul hB.le, hBM]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2'
  have hb1 := bound h h1.le
  have hb0 := bound h₀ le_self_add
  have hdec : h ψ - h₀ ψ = h (iotaK ⊤ n (φ - x)) +
      (h (comb ⊤ c) - h₀ (comb ⊤ c)) - h₀ (iotaK ⊤ n (φ - x)) := by
    rw [map_sub, map_sub, map_sub, hφ, ← hc]
    ring
  rw [Real.dist_eq, hdec]
  rw [Real.dist_eq] at h2
  have htri : |h (iotaK ⊤ n (φ - x)) + (h (comb ⊤ c) - h₀ (comb ⊤ c)) -
      h₀ (iotaK ⊤ n (φ - x))| ≤ |h (iotaK ⊤ n (φ - x))| +
        |h (comb ⊤ c) - h₀ (comb ⊤ c)| + |h₀ (iotaK ⊤ n (φ - x))| := by
    have e1 := abs_sub (h (iotaK ⊤ n (φ - x)) + (h (comb ⊤ c) - h₀ (comb ⊤ c)))
      (h₀ (iotaK ⊤ n (φ - x)))
    have e2 := abs_add_le (h (iotaK ⊤ n (φ - x))) (h (comb ⊤ c) - h₀ (comb ⊤ c))
    linarith
  have hBδ : B * δ = ε / 4 := by
    rw [hδdef]; field_simp
  linarith

/-- The Borel range of the coordinate embedding (Lusin–Souslin). -/
theorem measurableSet_range_i08Embed (d : ℕ) : MeasurableSet (range (i08Embed d)) :=
  ((measurable_i08Embed d).measurableEmbedding (injective_i08Embed d)).measurableSet_range

set_option warn.classDefReducibility false in
/-- A finer Polish topology on the coordinate space, with the same Borel sets, in which the range
of the embedding is closed (Mathlib's change of topology). -/
def i08FineTopology (d : ℕ) : TopologicalSpace I08Coord :=
  Classical.choose (measurableSet_range_i08Embed d).isClopenable

theorem i08FineTopology_spec (d : ℕ) :
    i08FineTopology d ≤ (inferInstance : TopologicalSpace I08Coord) ∧
      @PolishSpace I08Coord (i08FineTopology d) ∧
      IsClosed[i08FineTopology d] (range (i08Embed d)) ∧
      IsOpen[i08FineTopology d] (range (i08Embed d)) :=
  Classical.choose_spec (measurableSet_range_i08Embed d).isClopenable

/-- **Lemma A.1 field model.** The distribution carrier with its cylinder σ-algebra and a Polish
topology, compatible with that σ-algebra, for which every smooth test pairing is continuous. -/
def I08FieldModel (d : ℕ) : Type := Distribution d

namespace I08FieldModel

/-- The identity to the distribution carrier. -/
def toDist {d : ℕ} (h : I08FieldModel d) : Distribution d := h

/-- The identity from the distribution carrier. -/
def ofDist {d : ℕ} (h : Distribution d) : I08FieldModel d := h

instance (d : ℕ) : MeasurableSpace (I08FieldModel d) :=
  inferInstanceAs (MeasurableSpace (Distribution d))

instance (d : ℕ) : TopologicalSpace (I08FieldModel d) :=
  (i08FineTopology d).induced (i08Embed d)

theorem measurable_toDist (d : ℕ) : Measurable (toDist : I08FieldModel d → Distribution d) :=
  measurable_id

theorem measurable_ofDist (d : ℕ) : Measurable (ofDist : Distribution d → I08FieldModel d) :=
  measurable_id

/-- The model changes only the topology: laws are those of the distribution carrier. -/
theorem map_ofDist {d : ℕ} (μ : Measure (Distribution d)) :
    (μ.map ofDist).map toDist = μ := by
  rw [Measure.map_map (measurable_toDist d) (measurable_ofDist d)]
  exact Measure.map_id

instance (d : ℕ) : PolishSpace (I08FieldModel d) := by
  obtain ⟨-, hP, hcl, -⟩ := i08FineTopology_spec d
  have hemb : @Topology.IsClosedEmbedding (I08FieldModel d) I08Coord
      ((i08FineTopology d).induced (i08Embed d)) (i08FineTopology d) (i08Embed d) :=
    @Topology.IsClosedEmbedding.mk (I08FieldModel d) I08Coord
      ((i08FineTopology d).induced (i08Embed d)) (i08FineTopology d) (i08Embed d)
      (@Topology.IsEmbedding.mk (I08FieldModel d) I08Coord
        ((i08FineTopology d).induced (i08Embed d)) (i08FineTopology d) (i08Embed d)
        (@Topology.IsInducing.mk (I08FieldModel d) I08Coord
          ((i08FineTopology d).induced (i08Embed d)) (i08FineTopology d) (i08Embed d) rfl)
        (injective_i08Embed d)) hcl
  exact @Topology.IsClosedEmbedding.polishSpace (I08FieldModel d) I08Coord
    ((i08FineTopology d).induced (i08Embed d)) (i08FineTopology d) hP (i08Embed d) hemb

instance (d : ℕ) : BorelSpace (I08FieldModel d) := by
  obtain ⟨hle, hP, -, -⟩ := i08FineTopology_spec d
  refine ⟨?_⟩
  change (inferInstance : MeasurableSpace (Distribution d)) =
    @borel _ ((i08FineTopology d).induced (i08Embed d))
  rw [borel_comap, MeasureTheory.borel_eq_borel_of_le hP inferInstance hle,
    ← BorelSpace.measurable_eq]
  exact i08_measurableSpace_eq_comap d

/-- **Every smooth test pairing is continuous** on the field model. -/
theorem continuous_pairing {d : ℕ} (ψ : Test d) :
    Continuous (fun h : I08FieldModel d => toDist h ψ) := by
  rw [continuous_iff_continuousAt]
  intro h₀
  have hle := (i08FineTopology_spec d).1
  change Tendsto (fun h : I08FieldModel d => toDist h ψ)
    (@nhds (I08FieldModel d) ((i08FineTopology d).induced (i08Embed d)) h₀) _
  rw [@nhds_induced I08Coord (I08FieldModel d) (i08FineTopology d) (i08Embed d) h₀]
  exact (i08_tendsto_pairing ψ (toDist h₀)).mono_left (comap_mono (nhds_mono hle))

/-- **For §§12.1–12.4 (SV-11.2) and the assembly's `IsCoupledLimit`:** almost-sure convergence
of the field copies in the field model gives, on one probability-one event, convergence of every
smooth test pairing. This is the test-pairing clause of `Assembly.IsCoupledLimit`. -/
theorem ae_tendsto_pairings {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → I08FieldModel d) (Y : Ω → I08FieldModel d)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    ∀ᵐ ω ∂P, ∀ ψ : Test d,
      Tendsto (fun n => toDist (X n ω) ψ) atTop (𝓝 (toDist (Y ω) ψ)) :=
  hconv.mono fun _ h ψ => ((continuous_pairing ψ).tendsto _).comp h

end I08FieldModel

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i08_tendsto_pairing
#print axioms PositiveQMetric.Interfaces.I08FieldModel.continuous_pairing
#print axioms PositiveQMetric.Interfaces.I08FieldModel.ae_tendsto_pairings
#print axioms PositiveQMetric.Interfaces.I08FieldModel.instBorelSpace
#print axioms PositiveQMetric.Interfaces.I08FieldModel.instPolishSpace
