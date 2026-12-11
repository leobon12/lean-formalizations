import PositiveQMetric.S04.PathStops
import PositiveQMetric.S04.CrossingConcentration
import HigherDimLQGMetric.DGZ.AcrossAroundTools

/-!
# Radius-three bad shell components (SV-04.7)

Proposition 4.4, proof of (4.9), source text lines 1044–1069 (PDF p. 20).
Coordinatewise division by three converts radius-three adjacency to equality
or unit-star adjacency. The proved library diameter estimate can consequently
be reused; its diameter bound is converted to an actual finite component
cardinality bound for the erasure theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Relation
open Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

open S04

/-- Side-three block containing a lattice vertex. Integer division is floor
division, including for negative coordinates. -/
def shellBlock3 {d : ℕ} (v : Zd d) : Zd d := fun i => v i / 3

/-- The `3^d` original sites in a side-three block. -/
def shellBlock3Sites {d : ℕ} (v : Zd d) : Finset (Zd d) :=
  Fintype.piFinset fun i => Finset.Icc (3 * v i) (3 * v i + 2)

theorem mem_shellBlock3Sites {d : ℕ} {u v : Zd d} :
    u ∈ shellBlock3Sites v ↔ shellBlock3 u = v := by
  simp only [shellBlock3Sites, Fintype.mem_piFinset, Finset.mem_Icc, shellBlock3,
    funext_iff]
  constructor
  · intro h i
    have := h i
    omega
  · intro h i
    have := h i
    omega

theorem card_shellBlock3Sites {d : ℕ} (v : Zd d) :
    (shellBlock3Sites v).card = 3 ^ d := by
  rw [shellBlock3Sites, Fintype.card_piFinset]
  have hc : ∀ i : Fin d, (Finset.Icc (3 * v i) (3 * v i + 2)).card = 3 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A block is bad if any of its original sites is bad. -/
def shellBlock3Bad {d : ℕ} (bad : Zd d → Prop) (v : Zd d) : Prop :=
  ∃ u ∈ shellBlock3Sites v, bad u

theorem shellBlock3Bad_of_bad {d : ℕ} {bad : Zd d → Prop} {u : Zd d}
    (hu : bad u) : shellBlock3Bad bad (shellBlock3 u) :=
  ⟨u, mem_shellBlock3Sites.mpr rfl, hu⟩

/-- Radius-three adjacent vertices map to equal or unit-star adjacent blocks. -/
theorem shellBlock3_adjacent {d : ℕ} {u v : Zd d} (h : WithinInf 3 u v) :
    shellBlock3 u = shellBlock3 v ∨ SAdj (shellBlock3 u) (shellBlock3 v) := by
  by_cases he : shellBlock3 u = shellBlock3 v
  · exact Or.inl he
  · refine Or.inr ⟨he, fun i => ?_⟩
    have hi := h i
    dsimp [shellBlock3]
    rw [abs_le] at hi ⊢
    omega

/-- A diameter `D` in block units gives diameter `3D+2` in original units. -/
theorem withinInf_of_shellBlock3 {d : ℕ} {u v : Zd d} {D : ℕ}
    (h : WithinInf (D : ℤ) (shellBlock3 u) (shellBlock3 v)) :
    WithinInf (3 * (D : ℤ) + 2) u v := by
  intro i
  have hi := h i
  dsimp [shellBlock3] at hi
  rw [abs_le] at hi ⊢
  omega

private theorem shellBlock3_bad_reachable {d : ℕ} {bad : Zd d → Prop}
    {u v : Zd d} (hconn : (badMeshGraph bad).Reachable u v) :
    ReflTransGen (StepIn {x | shellBlock3Bad bad x} SAdj)
      (shellBlock3 u) (shellBlock3 v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hconn
  induction hconn with
  | refl => exact ReflTransGen.refl
  | @tail w z huw hwz ih =>
    rcases shellBlock3_adjacent hwz.2.2.2 with he | hadj
    · simpa only [he] using ih
    · exact ih.tail ⟨shellBlock3Bad_of_bad hwz.1,
        shellBlock3Bad_of_bad hwz.2.1, hadj⟩

/-- Deterministic coarsening bridge required in SV-04.7. Unit-star block
diameters imply finite cardinality bounds for the radius-three bad components
used by the path-erasure argument. -/
theorem badComponentsSmall_of_block_smallClusters {d : ℕ} (bad : Zd d → Prop)
    (D : ℕ) (hsmall : SmallClusters {x | ¬ shellBlock3Bad bad x} D) :
    BadComponentsSmall bad ((6 * D + 5) ^ d) := by
  classical
  intro u hu
  let O : Set (Zd d) := {x | ¬ shellBlock3Bad bad x}
  have heO : Oᶜ = {x | shellBlock3Bad bad x} := by ext x; simp [O]
  have hclosed : shellBlock3 u ∉ O := by
    exact fun h => h (shellBlock3Bad_of_bad hu)
  have hcl := isClosedCluster_closedComp hclosed
  have hdiam := (hsmall (closedComp O (shellBlock3 u)) hcl).2
  have hwithin : ∀ v, (badMeshGraph bad).Reachable u v → WithinInf (3 * (D : ℤ) + 2) v u := by
    intro v huv
    apply withinInf_of_shellBlock3
    have hv : shellBlock3 v ∈ closedComp O (shellBlock3 u) := by
      simpa only [closedComp, Set.mem_setOf_eq, heO] using shellBlock3_bad_reachable huv
    exact hdiam _ hv _ (mem_closedComp_self O (shellBlock3 u))
  let C := (boxF u (3 * D + 2)).filter (fun v => (badMeshGraph bad).Reachable u v)
  refine ⟨C, ?_, ?_⟩
  · calc
      C.card ≤ (boxF u (3 * D + 2)).card := Finset.card_filter_le _ _
      _ = (6 * D + 5) ^ d := by rw [card_boxF]; congr 1; omega
  · intro v
    simp only [C, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_boxF.mpr (by simpa using hwithin v h), h⟩⟩

/-- Event-valued version of side-three coarsening. -/
def shellBlock3Closed {d : ℕ} {Ω : Type*} (Bad : Zd d → Set Ω) (v : Zd d) : Set Ω :=
  {ω | shellBlock3Bad (fun u => ω ∈ Bad u) v}

theorem shellBlock3Closed_eq_biUnion {d : ℕ} {Ω : Type*}
    (Bad : Zd d → Set Ω) (v : Zd d) :
    shellBlock3Closed Bad v = ⋃ u ∈ shellBlock3Sites v, Bad u := by
  ext ω
  simp only [shellBlock3Closed, shellBlock3Bad, mem_setOf_eq, mem_iUnion, exists_prop]

/-- Only a union bound over `3^d` original sites is needed for a block's bad
probability; no within-block independence is assumed. -/
theorem measure_shellBlock3Closed_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Bad : Zd d → Set Ω) {ε : ℝ≥0∞}
    (hBad : ∀ u, P (Bad u) ≤ ε) (v : Zd d) :
    P (shellBlock3Closed Bad v) ≤ (3 : ℝ≥0∞) ^ d * ε := by
  rw [shellBlock3Closed_eq_biUnion]
  calc
    _ ≤ ∑ u ∈ shellBlock3Sites v, P (Bad u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ shellBlock3Sites v, ε := Finset.sum_le_sum fun u _ => hBad u
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_shellBlock3Sites]; norm_cast

/-- Finite-box truncation is preserved under block coarsening, with a harmless
extra lattice unit allowing negative-coordinate floor division. -/
theorem shellBlock3Closed_support {d : ℕ} {Ω : Type*} (Bad : Zd d → Set Ω)
    (N : ℕ) (hN : ∀ u ω, ω ∈ Bad u → WithinInf (N : ℤ) u 0)
    (v : Zd d) (ω : Ω) (hω : ω ∈ shellBlock3Closed Bad v) :
    WithinInf ((N + 1 : ℕ) : ℤ) v 0 := by
  obtain ⟨u, hu, hub⟩ := hω
  have he := mem_shellBlock3Sites.mp hu
  intro i
  have hi := hN u ω hub i
  have hq := congrFun he i
  dsimp [shellBlock3] at hq
  simp only [Pi.zero_apply, sub_zero] at hi ⊢
  rw [abs_le] at hi ⊢
  omega

/-- Universe-independent form of the library's finite-label diameter bound.
The configuration is pushed forward to the countable coordinate space
`Zd d → ℕ`, which lives in universe zero. Exact preimages preserve every
finite product bound and the finite configuration event. -/
theorem measure_not_smallClusters_le_measurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (closed : Zd d → Set Ω)
    (hm : ∀ v, MeasurableSet (closed v)) (r : ℕ) (ε θ : ℝ≥0∞)
    (hε : ∀ v, P (closed v) ≤ ε) (hPB : ProductBound P closed r)
    (hθ1 : θ ≤ 1) (hεθ : ε ≤ θ ^ ((r + 1) ^ d))
    (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹) (N D : ℕ)
    (hN : ∀ v ω, ω ∈ closed v → WithinInf (N : ℤ) v 0) :
    P {ω | ¬ SmallClusters {v | ω ∉ closed v} D} ≤
      (2 * (N : ℝ≥0∞) + 1) ^ d * 2⁻¹ ^ (D / 2) := by
  classical
  let code : Ω → Zd d → ℕ := fun ω v => if ω ∈ closed v then 1 else 0
  have hcode : Measurable code := by
    apply measurable_pi_iff.mpr
    intro v
    exact measurable_const.piecewise (hm v) measurable_const
  let F := boxF (0 : Zd d) N
  let C : Zd d → Set (Zd d → ℕ) := fun v => {σ | v ∈ F ∧ σ v = 1}
  have hC : ∀ v, MeasurableSet (C v) := by
    intro v
    exact (MeasurableSet.const (v ∈ F)).inter
      (measurableSet_eq_fun (measurable_pi_apply v) measurable_const)
  have hpre : ∀ v, code ⁻¹' C v = closed v := by
    intro v
    ext ω
    simp only [mem_preimage, C, mem_setOf_eq, code]
    by_cases hω : ω ∈ closed v
    · have hv : v ∈ F := mem_boxF.mpr (hN v ω hω)
      simp only [hω, if_true, hv, true_and]
    · simp only [hω, if_false, Nat.zero_ne_one, and_false]
  have hmap : ∀ v, (P.map code) (C v) = P (closed v) := by
    intro v
    rw [Measure.map_apply hcode (hC v), hpre]
  have hPB' : ProductBound (P.map code) C r := by
    intro S hS
    rw [Measure.map_apply hcode (Finset.measurableSet_biInter S (fun v _ => hC v))]
    simpa only [preimage_iInter, hpre, hmap] using hPB S hS
  have hN' : ∀ v σ, σ ∈ C v → WithinInf (N : ℤ) v 0 :=
    fun v _ h => mem_boxF.mp h.1
  have ht := measure_not_smallClusters_le (P.map code) C r ε θ
    (fun v => by rw [hmap]; exact hε v) hPB' hθ1 hεθ h3 N D hN'
  have hF : ∀ v, v ∉ F → C v = ∅ := by
    intro v hv
    ext σ
    simp only [C, mem_setOf_eq, mem_empty_iff_false, hv, false_and]
  have hmeas := measurableSet_setOf_config C F hF hC (fun O => ¬ SmallClusters O D)
  rw [Measure.map_apply hcode hmeas] at ht
  have hconfig : ∀ ω, {v | code ω ∉ C v} = {v | ω ∉ closed v} := by
    intro ω
    ext v
    change (¬ code ω ∈ C v) ↔ ¬ ω ∈ closed v
    apply not_congr
    change ω ∈ code ⁻¹' C v ↔ ω ∈ closed v
    rw [hpre]
  have he : code ⁻¹' {σ | ¬ SmallClusters {v | σ ∉ C v} D} =
      {ω | ¬ SmallClusters {v | ω ∉ closed v} D} := by
    ext ω
    simp only [mem_preimage, mem_setOf_eq]
    rw [hconfig]
  simpa only [he] using ht

/-- The radius-three component probability adapter. The hypothesis is the
ordinary finite-range product bound of the coarsened labels, not a component
estimate. It is supplied from independent field restrictions below. -/
theorem measure_not_badComponentsSmall_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Bad : Zd d → Set Ω) (hm : ∀ v, MeasurableSet (Bad v))
    (r : ℕ) (ε θ : ℝ≥0∞)
    (hBad : ∀ u, P (Bad u) ≤ ε) (hPB : ProductBound P (shellBlock3Closed Bad) r)
    (hθ1 : θ ≤ 1) (hεθ : (3 : ℝ≥0∞) ^ d * ε ≤ θ ^ ((r + 1) ^ d))
    (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹) (N D : ℕ)
    (hN : ∀ u ω, ω ∈ Bad u → WithinInf (N : ℤ) u 0) :
    P {ω | ¬ BadComponentsSmall (fun u => ω ∈ Bad u) ((6 * D + 5) ^ d)} ≤
      (2 * ((N + 1 : ℕ) : ℝ≥0∞) + 1) ^ d * 2⁻¹ ^ (D / 2) := by
  have hblockMeas : ∀ v, MeasurableSet (shellBlock3Closed Bad v) := by
    intro v
    rw [shellBlock3Closed_eq_biUnion]
    exact Finset.measurableSet_biUnion _ (fun u _ => hm u)
  have ht := measure_not_smallClusters_le_measurable P (shellBlock3Closed Bad) hblockMeas r _ θ
    (measure_shellBlock3Closed_le P Bad hBad) hPB hθ1 hεθ h3 (N + 1) D
    (shellBlock3Closed_support Bad N hN)
  apply (measure_mono ?_).trans ht
  intro ω hω hsmall
  exact hω (badComponentsSmall_of_block_smallClusters (fun u => ω ∈ Bad u) D hsmall)

/-- Arbitrarily small lower-shell probability at a fixed Gaussian number of
standard deviations below the sharp crossing median, uniformly in both
integer cutoffs and in the deterministic shell center. -/
theorem fine_shell_lower_tail_small {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ N j : ℕ, j < N → ∀ w : Space d,
      P {ω | acrossDist ξ (fun z => Y N z ω - Y j z ω) w
        (2 * (2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ j) <
          (2 : ℝ)⁻¹ ^ j * crossingMedian P ξ Y (N - j) *
            Real.exp (-A * Real.sqrt (((N - j : ℕ) : ℝ) + 1))} ≤
        ENNReal.ofReal p := by
  obtain ⟨C, hC, htail⟩ := log_crossing_median_tail_pos hd K hξ
  obtain ⟨A, hA, hsmall⟩ := HigherDimLFPP.Crude.exists_two_mul_exp_le
    (c := C) (δ := 2 * p / C) hC (by positivity)
  refine ⟨A, hA, ?_⟩
  intro Ω _ P W Y hY N j hj w
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hn : 0 < N - j := Nat.sub_pos_of_lt hj
  have hs : 0 < (2 : ℝ)⁻¹ ^ j := by positivity
  rw [measure_acrossDist_band_lt_eq K.2 hY hj.le
    (isBandVersion_sub_of_realization K.2 hY hj.le) ξ w]
  have he : ((2 : ℝ)⁻¹ ^ j * crossingMedian P ξ Y (N - j) *
      Real.exp (-A * Real.sqrt (((N - j : ℕ) : ℝ) + 1))) / (2 : ℝ)⁻¹ ^ j =
      crossingMedian P ξ Y (N - j) * Real.exp (-A * Real.sqrt (((N - j : ℕ) : ℝ) + 1)) := by
    field_simp
  rw [he]
  have hband : IsBandVersion P W K.1 ((2 : ℝ) ^ (N - j))⁻¹ 1 (Y (N - j)) := by
    simpa only [inv_pow] using hY.band (N - j)
  have hcpos : 0 < crossingMedian P ξ Y (N - j) :=
    crossingQuantile_pos hd P ξ Y (N - j) hband.continuous hband.measurable
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsub : {ω | acrossDist ξ (fun z => Y (N - j) z ω) 0 2 1 <
      crossingMedian P ξ Y (N - j) * Real.exp (-A * Real.sqrt (((N - j : ℕ) : ℝ) + 1))} ⊆
      {ω | A * Real.sqrt (((N - j : ℕ) : ℝ) + 1) <
        |Real.log (crossingDistance ξ Y (N - j) ω) - crossingLogMedian P ξ Y (N - j)|} := by
    intro ω hω
    have hpos := crossingDistance_pos hd ξ Y (N - j) ω (hband.continuous ω)
    have hlog := Real.log_lt_log hpos hω
    rw [Real.log_mul hcpos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    change A * Real.sqrt (((N - j : ℕ) : ℝ) + 1) <
      |Real.log (crossingDistance ξ Y (N - j) ω) - Real.log (crossingMedian P ξ Y (N - j))|
    have habs := neg_le_abs (Real.log (crossingDistance ξ Y (N - j) ω) -
      Real.log (crossingMedian P ξ Y (N - j)))
    change Real.log (crossingDistance ξ Y (N - j) ω) < _ at hlog
    linarith
  have ht := htail hW Y (N - j) hn hband
    (A * Real.sqrt (((N - j : ℕ) : ℝ) + 1)) (by positivity)
  refine (measure_mono hsub).trans (ht.trans (ENNReal.ofReal_le_ofReal ?_))
  have hexp : -(A * Real.sqrt (((N - j : ℕ) : ℝ) + 1)) ^ 2 /
      (C * (((N - j : ℕ) : ℝ) + 1)) = -(A ^ 2 / C) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hexp]
  have h := hsmall A le_rfl 1 le_rfl
  norm_num only [mul_one] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ C / 2 by positivity)
  have heq : C / 2 * (2 * p / C) = p := by field_simp
  rw [heq] at hh
  nlinarith

/-- Literal fine-shell bad label with an explicit finite inspection set.
Sites outside this set are deterministically good. -/
def truncatedShellBad {d : ℕ} {Ω : Type*} (ξ : ℝ) (G : Space d → Ω → ℝ)
    (s T : ℝ) (F : Finset (Zd d)) (v : Zd d) : Set Ω :=
  {ω | v ∈ F ∧ acrossDist ξ (fun z => G z ω)
    (HigherDimLFPP.DGZ.latPt s v) (2 * s) s < T}

theorem truncatedShellBad_support {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (G : Space d → Ω → ℝ) (s T : ℝ) (N : ℕ) (v : Zd d) (ω : Ω)
    (hω : ω ∈ truncatedShellBad ξ G s T (boxF 0 N) v) : WithinInf (N : ℤ) v 0 :=
  mem_boxF.mp hω.1

private theorem shellBlock3_box_subset {d : ℕ} {s : ℝ} (hs : 0 < s)
    {u v : Zd d} (hu : u ∈ shellBlock3Sites v) :
    HigherDimLFPP.DGZ.cbox (HigherDimLFPP.DGZ.latPt s u) (2 * s) ⊆
      HigherDimLFPP.DGZ.cbox (HigherDimLFPP.DGZ.latPt (3 * s) v) (4 * s) := by
  intro x hx i
  have hui : 0 ≤ u i - 3 * v i ∧ u i - 3 * v i ≤ 2 := by
    have h := (Fintype.mem_piFinset.mp hu) i
    simp only [Finset.mem_Icc] at h
    omega
  have hui' : |(u i : ℝ) - 3 * (v i : ℝ)| ≤ 2 := by
    have : |u i - 3 * v i| ≤ 2 := by rw [abs_le]; omega
    exact_mod_cast this
  have hcent : |HigherDimLFPP.DGZ.latPt s u i -
      HigherDimLFPP.DGZ.latPt (3 * s) v i| ≤ 2 * s := by
    simp only [HigherDimLFPP.DGZ.latPt_apply]
    rw [show s * (u i : ℝ) - 3 * s * (v i : ℝ) = s * ((u i : ℝ) - 3 * (v i : ℝ)) by ring,
      abs_mul, abs_of_pos hs]
    nlinarith
  exact (abs_sub_le (x i) (HigherDimLFPP.DGZ.latPt s u i)
    (HigherDimLFPP.DGZ.latPt (3 * s) v i)).trans (by linarith [hx i])

/-- A block of shell labels is measurable from the fine field on the radius
`4s` cube about its block origin `3sv`. -/
theorem truncatedShellBad_block_local {d : ℕ} {Ω : Type*}
    (ξ : ℝ) (G : Space d → Ω → ℝ) (hc : ∀ ω, Continuous fun z => G z ω)
    {s : ℝ} (hs : 0 < s) (T : ℝ) (F : Finset (Zd d)) (v : Zd d) :
    MeasurableSet[MeasurableSpace.comap
      (fun ω (z : HigherDimLFPP.DGZ.cbox (HigherDimLFPP.DGZ.latPt (3 * s) v) (4 * s)) => G z ω)
      MeasurableSpace.pi] (shellBlock3Closed (truncatedShellBad ξ G s T F) v) := by
  let B := HigherDimLFPP.DGZ.cbox (HigherDimLFPP.DGZ.latPt (3 * s) v) (4 * s)
  let mb : MeasurableSpace Ω := MeasurableSpace.comap
    (fun ω (z : B) => G z ω) MeasurableSpace.pi
  change MeasurableSet[mb] _
  rw [shellBlock3Closed_eq_biUnion]
  apply Finset.measurableSet_biUnion
  intro u hu
  let A := HigherDimLFPP.DGZ.cbox (HigherDimLFPP.DGZ.latPt s u) (2 * s)
  have hsub : A ⊆ B := shellBlock3_box_subset hs hu
  have hm : Measurable[mb] (fun ω (z : A) => G z ω) := by
    letI : MeasurableSpace Ω := mb
    exact measurable_pi_iff.mpr fun z =>
      (measurable_pi_apply (⟨z, hsub z.2⟩ : B)).comp
        (comap_measurable (fun ω (y : B) => G y ω))
  have hdist := measurable_acrossDist_comap hc ξ (HigherDimLFPP.DGZ.latPt s u)
    (by positivity : 0 ≤ 2 * s) (by linarith : s < 2 * s)
  have hloc : MeasurableSet[MeasurableSpace.comap (fun ω (z : A) => G z ω)
      MeasurableSpace.pi] (truncatedShellBad ξ G s T F u) :=
    (MeasurableSet.const (u ∈ F)).inter (measurableSet_lt hdist measurable_const)
  exact hm.comap_le _ hloc

/-- Actual sharp-band independence gives the product bound for the coarsened
shell labels. The coarse lattice mesh is `3s`; no pairwise-independence
substitute or component-probability hypothesis is used. -/
theorem truncatedShellBad_block_productBound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    {ρ : ℝ} (hρ : ∀ y, ρ ≤ ‖y‖ → κ y = 0) {a b s : ℝ} (ha : 0 < a)
    {G : Space d → Ω → ℝ} (hG : IsBandVersion P W κ a b G)
    (hs : 0 < s) (hbs : b ≤ s) (ξ T : ℝ) (F : Finset (Zd d)) :
    ProductBound P (shellBlock3Closed (truncatedShellBad ξ G s T F))
      ((⌈2 * ((4 / 3 : ℝ) + ρ)⌉₊ : ℕ) : ℤ) := by
  apply productBound_of_local hκ hW hρ ha hG (by positivity : 0 < 3 * s)
    (by linarith : b ≤ 3 * s) (R := (4 / 3 : ℝ))
  intro v
  rw [show (4 / 3 : ℝ) * (3 * s) = 4 * s by ring]
  exact truncatedShellBad_block_local ξ G hG.continuous hs T F v

/-- SV-04.7's actual sharp fine-shell labels, truncated to the lattice box
of physical radius `M`. The fine depth is `N-j`, and the threshold uses the
lower reference crossing median at that depth. -/
def fineSharpShellBad {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (A : ℝ) (M N j : ℕ) : Zd d → Set Ω :=
  truncatedShellBad ξ (fun z ω => Y N z ω - Y j z ω) ((2 : ℝ)⁻¹ ^ j)
    ((2 : ℝ)⁻¹ ^ j * crossingMedian P ξ Y (N - j) *
      Real.exp (-A * Real.sqrt (((N - j : ℕ) : ℝ) + 1))) (boxF 0 (M * 2 ^ j))

/-- Any finite bad-label configuration property is measurable, in particular
the exact radius-three finite-cardinality property used here. -/
theorem measurableSet_badComponentsSmall {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Bad : Zd d → Set Ω) (F : Finset (Zd d))
    (hF : ∀ v, v ∉ F → Bad v = ∅) (hm : ∀ v, MeasurableSet (Bad v)) (L : ℕ) :
    MeasurableSet {ω | BadComponentsSmall (fun v => ω ∈ Bad v) L} := by
  have h := measurableSet_setOf_config Bad F hF hm
    (fun O => BadComponentsSmall (fun v => v ∉ O) L)
  simpa only [mem_setOf_eq, not_not] using h

/-- Exact source-level probability bound in SV-04.7 before selecting a linear
block-diameter threshold. All finite-range and one-site estimates are proved
from the actual sharp field. -/
theorem fine_shell_bad_components_probability_bound {d : ℕ} (hd : 3 ≤ d)
    (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ M N j D : ℕ, j < N →
      P {ω | ¬ BadComponentsSmall (fun v => ω ∈ fineSharpShellBad P ξ Y A M N j v)
        ((6 * D + 5) ^ d)} ≤
      (2 * ((M * 2 ^ j + 1 : ℕ) : ℝ≥0∞) + 1) ^ d * 2⁻¹ ^ (D / 2) := by
  obtain ⟨ρ, hρ0, hρ⟩ := K.2.exists_radius
  let r : ℕ := ⌈2 * ((4 / 3 : ℝ) + ρ)⌉₊
  let θ₀ : ℝ := (2 * 3 ^ d : ℝ)⁻¹
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity
  let p : ℝ := θ₀ ^ ((r + 1) ^ d) / (3 : ℝ) ^ d
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨A, hA, hsite⟩ := fine_shell_lower_tail_small hd K hξ hp
  refine ⟨A, hA, ?_⟩
  intro Ω _ P W Y hY M N j D hj
  let Bad := fineSharpShellBad P ξ Y A M N j
  have hBad : ∀ v, P (Bad v) ≤ ENNReal.ofReal p := by
    intro v
    exact (measure_mono fun ω hω => hω.2).trans
      (hsite hY N j hj (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ j) v))
  have hG := isBandVersion_sub_of_realization K.2 hY hj.le
  have hBadMeas : ∀ v, MeasurableSet (Bad v) := by
    intro v
    exact (MeasurableSet.const (v ∈ boxF 0 (M * 2 ^ j))).inter
      (measurableSet_lt (measurable_acrossDist hG.continuous hG.measurable ξ _ _ _)
        measurable_const)
  have hPB : ProductBound P (shellBlock3Closed Bad) (r : ℤ) :=
    truncatedShellBad_block_productBound K.2 hY.whiteNoise hρ (by positivity)
      hG (by positivity) le_rfl ξ _ _
  have hεθ : (3 : ℝ≥0∞) ^ d * ENNReal.ofReal p ≤
      (ENNReal.ofReal θ₀) ^ ((r + 1) ^ d) := by
    have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h3, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow hθ₀.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [p]
    have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
    field_simp
    norm_num
  exact measure_not_badComponentsSmall_le P Bad hBadMeas r (ENNReal.ofReal p)
    (ENNReal.ofReal θ₀) hBad hPB (HigherDimLFPP.L33.theta_le_one d) hεθ
    (HigherDimLFPP.L33.three_pow_mul_theta_le d) (M * 2 ^ j) D
    (truncatedShellBad_support ξ _ _ _ _)

/-- The good radius-three component event is measurable for the actual
finite-box sharp shell labels. -/
theorem measurableSet_fine_shell_bad_components {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ)
    (A : ℝ) (M N j L : ℕ)
    (hc : ∀ ω, Continuous fun z => Y N z ω - Y j z ω)
    (hm : ∀ z, Measurable fun ω => Y N z ω - Y j z ω) :
    MeasurableSet {ω | BadComponentsSmall
      (fun v => ω ∈ fineSharpShellBad P ξ Y A M N j v) L} := by
  apply measurableSet_badComponentsSmall _ (boxF 0 (M * 2 ^ j))
  · intro v hv
    ext ω
    simp only [fineSharpShellBad, truncatedShellBad, mem_setOf_eq, mem_empty_iff_false,
      hv, false_and]
  · intro v
    exact (MeasurableSet.const (v ∈ boxF 0 (M * 2 ^ j))).inter
      (measurableSet_lt (measurable_acrossDist hc hm ξ _ _ _) measurable_const)

private theorem exists_shell_component_gap (d M : ℕ) :
    ∃ k : ℕ, ∀ j : ℕ,
      (2 * ((M * 2 ^ j + 1 : ℕ) : ℝ≥0∞) + 1) ^ d *
        (2⁻¹ : ℝ≥0∞) ^ (d * j + k) ≤ ENNReal.ofReal (1 / 100 : ℝ) := by
  let A : ℝ≥0∞ := (2 * (M : ℝ≥0∞) + 3) ^ d
  have hA : A ≠ ∞ := by dsimp [A]; finiteness
  have ht : Tendsto (fun k : ℕ => A * (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) (Or.inr hA)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 100))))
  refine ⟨k, fun j => ?_⟩
  have hp : (1 : ℝ≥0∞) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hbase : 2 * ((M * 2 ^ j + 1 : ℕ) : ℝ≥0∞) + 1 ≤
      (2 * (M : ℝ≥0∞) + 3) * (2 : ℝ≥0∞) ^ j := by
    push_cast
    calc
      2 * ((M : ℝ≥0∞) * 2 ^ j + 1) + 1 = 2 * M * 2 ^ j + 3 := by ring
      _ ≤ 2 * M * 2 ^ j + 3 * 2 ^ j := by
        gcongr
        exact le_mul_of_one_le_right (by norm_num : (0 : ℝ≥0∞) ≤ 3) hp
      _ = _ := by ring
  have hcard : (2 * ((M * 2 ^ j + 1 : ℕ) : ℝ≥0∞) + 1) ^ d ≤
      A * (2 : ℝ≥0∞) ^ (d * j) := by
    calc
      _ ≤ ((2 * (M : ℝ≥0∞) + 3) * (2 : ℝ≥0∞) ^ j) ^ d := by gcongr
      _ = _ := by dsimp [A]; rw [mul_pow, ← pow_mul, Nat.mul_comm j d]
  calc
    _ ≤ (A * (2 : ℝ≥0∞) ^ (d * j)) * (2⁻¹ : ℝ≥0∞) ^ (d * j + k) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = A * (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [pow_add]
      calc
        _ = A * ((2 : ℝ≥0∞) ^ (d * j) * (2⁻¹ : ℝ≥0∞) ^ (d * j)) *
            (2⁻¹ : ℝ≥0∞) ^ k := by ring
        _ = A * (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [← mul_pow]
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    _ ≤ ENNReal.ofReal (1 / 100 : ℝ) := (hk k le_rfl).le

/-- SV-04.7: with probability at least `0.99`, every radius-three component
of the actual finite-box fine-shell bad labels has at most `C₁(j+1)^d`
vertices. Artificial far labels are good; no global coarse-field event is
assumed. -/
theorem fine_shell_bad_components {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C₁ : ℕ, 0 < C₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ N j : ℕ, j < N →
      ∃ G : Set Ω, MeasurableSet G ∧ ENNReal.ofReal (99 / 100 : ℝ) ≤ P G ∧
        ∀ ω ∈ G, BadComponentsSmall
          (fun v => ω ∈ fineSharpShellBad P ξ Y A M N j v) (C₁ * (j + 1) ^ d) := by
  obtain ⟨A, hA, hprob⟩ := fine_shell_bad_components_probability_bound hd K hξ
  obtain ⟨k, hk⟩ := exists_shell_component_gap d M
  let C₁ : ℕ := (12 * (d + k) + 5) ^ d
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨A, hA, C₁, hC₁, ?_⟩
  intro Ω _ P W Y hY N j hj
  haveI : IsProbabilityMeasure P := hY.whiteNoise.isProbabilityMeasure
  let D : ℕ := 2 * (d * j + k)
  let L : ℕ := C₁ * (j + 1) ^ d
  let G : Set Ω := {ω | BadComponentsSmall
    (fun v => ω ∈ fineSharpShellBad P ξ Y A M N j v) L}
  have hG : MeasurableSet G := measurableSet_fine_shell_bad_components P ξ Y A M N j L
    (fun ω => (hY.band N).continuous ω |>.sub ((hY.band j).continuous ω))
    (fun z => (hY.band N).measurable z |>.sub ((hY.band j).measurable z))
  have hL : (6 * D + 5) ^ d ≤ L := by
    calc
      _ ≤ ((12 * (d + k) + 5) * (j + 1)) ^ d := by
        gcongr
        dsimp [D]
        nlinarith
      _ = L := by dsimp [L, C₁]; rw [mul_pow]
  have hmono : ∀ ω, BadComponentsSmall
      (fun v => ω ∈ fineSharpShellBad P ξ Y A M N j v) ((6 * D + 5) ^ d) → ω ∈ G := by
    intro ω h u hu
    obtain ⟨C, hC, hmem⟩ := h u hu
    exact ⟨C, hC.trans hL, hmem⟩
  have hfail : P Gᶜ ≤ ENNReal.ofReal (1 / 100 : ℝ) := by
    have ht := hprob hY M N j D hj
    have hD : D / 2 = d * j + k := by dsimp [D]; omega
    rw [hD] at ht
    have hsub : Gᶜ ⊆ {ω | ¬ BadComponentsSmall
        (fun v => ω ∈ fineSharpShellBad P ξ Y A M N j v) ((6 * D + 5) ^ d)} := by
      intro ω hω h
      exact hω (hmono ω h)
    exact (measure_mono hsub).trans (ht.trans (hk j))
  refine ⟨G, hG, ?_, fun ω hω => hω⟩
  have hsum : ENNReal.ofReal (99 / 100 : ℝ) + ENNReal.ofReal (1 / 100 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1 / 100 : ℝ)) ENNReal.ofReal_ne_top
  rw [hsum]
  have hcover : (1 : ℝ≥0∞) ≤ P G + P Gᶜ := by
    simpa only [union_compl_self, measure_univ] using measure_union_le (μ := P) G Gᶜ
  exact hcover.trans (add_le_add le_rfl hfail)

#print axioms badComponentsSmall_of_block_smallClusters
#print axioms measure_not_smallClusters_le_measurable
#print axioms fine_shell_lower_tail_small
#print axioms truncatedShellBad_block_productBound
#print axioms fine_shell_bad_components_probability_bound
#print axioms fine_shell_bad_components

end PositiveQMetric
