import PositiveQMetric.S07.BridgedRawCoreMesh
import PositiveQMetric.S04.PointMomentsMain
import PositiveQMetric.S07.PolygonFallback

/-!
# SV-04.14 completed (second prover PR-SV-04-B3): random good depth and the raw core


Adopted by §7 (PR-SV-07, 2026-12-10): copied unchanged from PR-SV-04-B3's withdrawn draft
(`planning/drafts/PR-SV-04-B3/withdrawn/`), with declarations renamed `b3_…` → `s07rc_…`
(and `s04RawCoreConstructionInput_*` → `s07_s04RawCoreConstructionInput_*`), so that it cannot
clash with a later §4 landing of the same proof.

Lemma 4.5, proof of (4.10), paper pp. 21–22, source text lines 1148–1171; blueprint
`blueprint/SV-04.md`, step SV-04.14 ("random good depth and a macroscopic starting core").

The forward prover proved the pieces: the measurable first good depth
(`firstGoodDepth`, `RandomCore`), its Gaussian tail (`mesh_series_gaussian`,
`gaussian_le_goodDepth_weight`, `PointMomentsSource`), and the deterministic chain bound on
§3's good mesh event from level `r` (`macroscopic_chain_bound`, `MacroscopicChain`):
starting core at level `r`, two endpoint chains, two terminal segments. This file assembles
them into the packaged statement of SV-04.14 that §7 consumes, the named input
`S04RawCoreConstructionInput` (`S07/Inputs.lean:124`), for the actual fields
(F-0's sharp field `H`, stationary convolution field `X`, fine field `F`), with **no named
input**: `s07_s04RawCoreConstructionInput_source`.

Construction, for a buffered family `Γ` (common data `R`, clearance, segment count):
* working cube `W⁺ = B̄_R(0)`, the same for every member; §3's event `E(j,n)` on it, with the
  threshold `q₀` uniform over working cubes (`s07rc_good_mesh_event_uniform_source`);
* depth `M_n = firstGoodDepth j₀ n E(·,n)`, `T_n = M_n` if `M_n < n`, else the fallback
  value `n+1` (the case `M_n = n` is sent to the fallback, which the statement allows: its
  bound is only required on `T_n ≤ n`); `P(T_n > r) ≤ P(M_n ≥ r) ≤ C e^{-c r²/log(r+2)}`;
* the member geometry `s07rcGeometry Γ g`: route region the open cube neighbourhood of radius
  `2β` of the prescribed polygon, clearance `β = clearance/(8(√d+1))`, so one depth `j₀`
  (depending only on `β` and the tube constant) fits every member;
* on `T_n = r < n`, `macroscopic_chain_bound`, then: the core count
  `≤ (2R+11)^d 4^{dr} ≤ C e^{Cr}`, the core supremum over `B̄_{R+R_ρ}(0)` is
  `s07_globalSup … (R+R_ρ)`, the singleton tubes lie in the boxes of `s07_localSup` with
  `a = 2d`, and the level sum over `[r,n)` is at most the sum over `[0,n)`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (SmallClusters)

namespace PositiveQMetric

variable {d : ℕ}

/-! ### A common fitting depth -/

/-- The polynomially enlarged dyadic radius is eventually below any `β > 0`. -/
theorem s07rc_exists_depth_rad (A : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ j₀ : ℕ, ∀ m : ℕ, j₀ ≤ m → (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m < β := by
  have hlim : Filter.Tendsto (fun m : ℕ => (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (show |(2 : ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num))
    have h2 := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (show |(2 : ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)))
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num))
    have hsum := ((h.add (h2.const_mul 2)).add h0).const_mul (A + 8)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun m => ?_)
    simp only [rscale, pow_one]
    ring
  exact Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hβ))

/-- The four geometric fitting conditions of `macroscopic_chain_bound` at depth `r`, for
every geometry whose clearance dominates the enlarged radius at all depths `≥ r` (the proof
of `BufferedPointGeometry.eventually_fits`, with the depth made explicit). -/
theorem s07rc_fits_geom (G : BufferedPointGeometry d) {A : ℝ} (hA : 0 ≤ A) {r : ℕ}
    (hrad : ∀ m : ℕ, r ≤ m → (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m < G.β) :
    cbox G.x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      cbox G.y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      (∀ w ∈ G.V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ G.U) ∧
      (∀ j, r ≤ j → tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R ∧
        tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R) := by
  have hpow : ∀ m : ℕ, 0 ≤ (1 + (m : ℝ)) ^ 2 * rscale m := fun m => by
    have := rscale_pos m; positivity
  have hone : ∀ m : ℕ, rscale m ≤ (1 + (m : ℝ)) ^ 2 * rscale m := fun m => by
    have := rscale_pos m
    have : (1 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have h4 : 4 * (1 + (r : ℝ)) ^ 2 * rscale r ≤ G.β := by
    have := hrad r le_rfl; have := hpow r; nlinarith
  refine ⟨(HigherDimLQGMetric.DGZ.cbox_mono h4).trans G.x_box,
    (HigherDimLQGMetric.DGZ.cbox_mono h4).trans G.y_box, ?_, ?_⟩
  · intro w hw z hz
    apply G.buffer w hw
    intro i
    have hzi := (hz i).le
    have hb : ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ≤ G.β := by
      have := hrad r le_rfl; have := hpow r; have := hone r
      push_cast
      nlinarith
    linarith
  · intro j hj
    have hrad' : A * (1 + (j : ℝ)) ^ 2 * rscale j ≤ G.β := by
      have := hrad j hj; have := hpow j; nlinarith
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hz' := HigherDimLQGMetric.DGZ.cbox_mono hrad' (tube_singleton_subset_cbox hA j G.x hz)
      exact ⟨G.buffer G.x G.x_mem_V hz', G.U_sub (G.buffer G.x G.x_mem_V hz')⟩
    · have hz' := HigherDimLQGMetric.DGZ.cbox_mono hrad' (tube_singleton_subset_cbox hA j G.y hz)
      exact ⟨G.buffer G.y G.y_mem_V hz', G.U_sub (G.buffer G.y G.y_mem_V hz')⟩

/-- The fitting conditions of `macroscopic_chain_bound` at depth `r`, including the
mollifier buffer. -/
theorem s07rc_fits_of_rad (G : BufferedPointGeometry d) {A : ℝ} (hA : 0 ≤ A) {Rρ : ℝ}
    (hRρ : 0 ≤ Rρ) (ρ : Mollifier d) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {r : ℕ}
    (hrad : ∀ m : ℕ, r ≤ m → (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m < G.β) :
    cbox G.x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      cbox G.y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      (∀ w ∈ G.V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ G.U) ∧
      (∀ j, r ≤ j → tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R ∧ tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R) ∧
      (∀ n, edgeMollifierBuffer ρ n G.U ⊆ cbox 0 (G.R + Rρ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := s07rc_fits_geom G hA hrad
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro n z hz
  simp only [edgeMollifierBuffer, mem_iUnion] at hz
  obtain ⟨u, hu, hzu⟩ := hz
  have h1 := mollifierTest_tsupport_subset ρ hρ n u hzu
  have h2 := G.U_sub hu
  have hr1 : rscale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  intro i
  have a1 := h1 i
  have a2 := h2 i
  simp only [PiLp.zero_apply, sub_zero] at a2 ⊢
  have : Rρ * rscale n ≤ Rρ := by nlinarith
  calc |z i| ≤ |z i - u i| + |u i| := by
        have := abs_sub_abs_le_abs_sub (z i) (u i); linarith
    _ ≤ Rρ + G.R := by linarith
    _ = G.R + Rρ := by ring

/-! ### The buffered point geometry of a family member -/

/-- The common clearance `β = clearance / (8(√d+1))` of the member geometries. -/
def s07rcBeta {ι : Type*} (Γ : E22BufferedFamily d ι) : ℝ :=
  Γ.clearance / (8 * (Real.sqrt d + 1))

theorem s07rcBeta_pos {ι : Type*} (Γ : E22BufferedFamily d ι) : 0 < s07rcBeta Γ := by
  unfold s07rcBeta
  have := Γ.clearance_pos
  positivity

/-- The route region of a member: the open cube neighbourhood of radius `2β` of the
prescribed polygon. -/
def s07rcRoute {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) : Set (Space d) :=
  ⋃ (j : ℕ) (_ : j < Γ.segments) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1),
    obox (AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t) (2 * s07rcBeta Γ)

theorem s07rc_route_point_mem {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) {j : ℕ}
    (hj : j < Γ.segments) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    obox (AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t) (2 * s07rcBeta Γ) ⊆
      s07rcRoute Γ g := by
  intro z hz
  simp only [s07rcRoute, mem_iUnion]
  exact ⟨j, hj, t, ht, hz⟩

theorem isOpen_s07rcRoute {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) :
    IsOpen (s07rcRoute Γ g) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _

/-- Every point within `β` (max norm) of the route region lies in the member's domain. -/
theorem s07rc_cbox_route_subset {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι)
    {w : Space d} (hw : w ∈ s07rcRoute Γ g) : cbox w (s07rcBeta Γ) ⊆ Γ.domain g := by
  simp only [s07rcRoute, mem_iUnion] at hw
  obtain ⟨j, hj, t, ht, hwp⟩ := hw
  set p := AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t
  intro z hz
  apply Γ.buffer g j hj t ht
  have hβ := s07rcBeta_pos Γ
  have hbox : z ∈ HigherDimLFPP.Osc.box p (3 * s07rcBeta Γ) := by
    intro i
    have h1 := hz i
    have h2 := hwp i
    calc |z i - p i| ≤ |z i - w i| + |w i - p i| := by
          have := abs_sub_le (z i) (w i) (p i); linarith
      _ ≤ 3 * s07rcBeta Γ := by linarith
  have hn := HigherDimLFPP.Osc.norm_sub_le_of_mem_box (by positivity) hbox
  rw [Metric.mem_ball, dist_eq_norm]
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hcl := Γ.clearance_pos
  have heq : Real.sqrt d * (3 * s07rcBeta Γ) =
      Γ.clearance * (3 * Real.sqrt d / (8 * (Real.sqrt d + 1))) := by
    unfold s07rcBeta; field_simp
  have hfrac : 3 * Real.sqrt d / (8 * (Real.sqrt d + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  calc ‖z - p‖ ≤ Real.sqrt d * (3 * s07rcBeta Γ) := hn
    _ = Γ.clearance * (3 * Real.sqrt d / (8 * (Real.sqrt d + 1))) := heq
    _ < Γ.clearance * 1 := mul_lt_mul_of_pos_left hfrac hcl
    _ = Γ.clearance := mul_one _

theorem s07rc_domain_subset_cbox {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) :
    Γ.domain g ⊆ cbox 0 Γ.R := by
  intro z hz i
  simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using
    (PiLp.norm_apply_le z i).trans (Γ.bounded g z hz)

theorem s07rc_route_subset_domain {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) :
    s07rcRoute Γ g ⊆ Γ.domain g := fun w hw =>
  s07rc_cbox_route_subset Γ g hw (fun i => by simp [(s07rcBeta_pos Γ).le])

theorem s07rc_segment_subset_route {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) {j : ℕ}
    (hj : j < Γ.segments) :
    segment ℝ (Γ.vertex g j) (Γ.vertex g (j + 1)) ⊆ s07rcRoute Γ g := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  exact s07rc_route_point_mem Γ g hj ht
    (HigherDimLFPP.DGZ.mem_obox_self _ (by have := s07rcBeta_pos Γ; positivity))

theorem s07rc_route_joined {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) :
    JoinedIn (s07rcRoute Γ g) (Γ.x g) (Γ.y g) := by
  have hj : ∀ n ≤ Γ.segments, JoinedIn (s07rcRoute Γ g) (Γ.vertex g 0) (Γ.vertex g n) := by
    intro n hn
    induction n with
    | zero =>
        exact JoinedIn.refl (s07rc_segment_subset_route Γ g Γ.segments_pos
          (left_mem_segment ℝ _ _))
    | succ n ih =>
        exact (ih (by omega)).trans
          (JoinedIn.of_segment_subset (s07rc_segment_subset_route Γ g (by omega)))
  have h := hj Γ.segments le_rfl
  rwa [Γ.start, Γ.finish] at h

/-- A route vertex's closed `β`-cube lies in the route region. -/
theorem s07rc_cbox_point_subset_route {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) {j : ℕ}
    (hj : j < Γ.segments) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cbox (AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t) (s07rcBeta Γ) ⊆
      s07rcRoute Γ g := by
  have hβ := s07rcBeta_pos Γ
  have hsub : cbox (AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t) (s07rcBeta Γ) ⊆
      obox (AffineMap.lineMap (Γ.vertex g j) (Γ.vertex g (j + 1)) t) (2 * s07rcBeta Γ) :=
    fun z hz i => lt_of_le_of_lt (hz i) (by linarith)
  exact hsub.trans (s07rc_route_point_mem Γ g hj ht)

theorem s07rc_cbox_x_subset_route {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) :
    cbox (Γ.x g) (s07rcBeta Γ) ⊆ s07rcRoute Γ g := by
  have h := s07rc_cbox_point_subset_route Γ g Γ.segments_pos (t := 0) ⟨le_rfl, zero_le_one⟩
  rwa [AffineMap.lineMap_apply_zero, Γ.start] at h

theorem s07rc_cbox_y_subset_route {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) :
    cbox (Γ.y g) (s07rcBeta Γ) ⊆ s07rcRoute Γ g := by
  have h := s07rc_cbox_point_subset_route Γ g (j := Γ.segments - 1) (by have := Γ.segments_pos; omega)
    (t := 1) ⟨zero_le_one, le_rfl⟩
  rwa [AffineMap.lineMap_apply_one, Nat.sub_add_cancel Γ.segments_pos, Γ.finish] at h

/-- The buffered point geometry of the member `g` of an E-22 family. -/
def s07rcGeometry {ι : Type*} (Γ : E22BufferedFamily d ι) (g : ι) : BufferedPointGeometry d where
  x := Γ.x g
  y := Γ.y g
  U := Γ.domain g
  V := s07rcRoute Γ g
  isOpen_V := isOpen_s07rcRoute Γ g
  joined := s07rc_route_joined Γ g
  R := Γ.R
  R_pos := Γ.R_pos
  U_sub := s07rc_domain_subset_cbox Γ g
  V_sub := (s07rc_route_subset_domain Γ g).trans (s07rc_domain_subset_cbox Γ g)
  β := s07rcBeta Γ
  β_pos := s07rcBeta_pos Γ
  x_box := s07rc_cbox_x_subset_route Γ g
  y_box := s07rc_cbox_y_subset_route Γ g
  buffer := fun w hw => s07rc_cbox_route_subset Γ g hw

/-! ### The selected depth and its tail -/

/-- The tail of the first good depth, from a Gaussian failure bound of the candidate
events (the argument inside `point_moment_upper_of_mesh`, stated on its own). -/
theorem s07rc_firstGoodDepth_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {j₀ n : ℕ} {E : ℕ → Set Ω} {cm C C₀ : ℝ}
    (hweight : ∀ j : ℕ, (if j ≤ j₀ + 1 then (1 : ℝ) else
        C * Real.exp (-(cm / 2) * ((j : ℝ) - 2) ^ 2)) ≤
        C₀ * Real.exp (-(cm / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2)))
    (hfail : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      P (E i)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(cm / 2) * ((i : ℝ) - 1) ^ 2))) (j : ℕ) :
    P {ω | j ≤ firstGoodDepth j₀ n E ω} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(cm / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) := by
  have hw := hweight j
  by_cases hjJ : j ≤ j₀ + 1
  · rw [if_pos hjJ] at hw
    exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hw)
  · rw [if_neg hjJ] at hw
    by_cases hjn : n + 1 < j
    · have hempty : {ω | j ≤ firstGoodDepth j₀ n E ω} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have := firstGoodDepth_le_succ j₀ n E ω
        have hω' : j ≤ firstGoodDepth j₀ n E ω := hω
        omega
      rw [hempty, measure_empty]; exact bot_le
    · have hjn' : j ≤ n + 1 := not_lt.mp hjn
      have hj1n : j - 1 ≤ n := by omega
      have hsub : {ω | j ≤ firstGoodDepth j₀ n E ω} ⊆ (E (j - 1))ᶜ := by
        intro ω hω
        apply firstGoodDepth_tail_subset (E := E) (j₀ := j₀) (n := n) (j := j - 1)
          (by omega) hj1n
        have hω' : j ≤ firstGoodDepth j₀ n E ω := hω
        show j - 1 < firstGoodDepth j₀ n E ω
        omega
      have hcast : ((j - 1 : ℕ) : ℝ) - 1 = (j : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hf := hfail (j - 1) (by omega) hj1n
      rw [hcast] at hf
      exact (measure_mono hsub).trans (hf.trans (ENNReal.ofReal_le_ofReal hw))

/-! ### Supremum comparisons -/

theorem s07rc_iSup_box_mono (f : C(Space d, ℝ)) (x : Space d) {r r' : ℝ} (hr : 0 ≤ r)
    (h : r ≤ r') :
    ⨆ z : HigherDimLFPP.Osc.box x r, f z ≤ ⨆ z : HigherDimLFPP.Osc.box x r', f z := by
  haveI : Nonempty (HigherDimLFPP.Osc.box x r) := ⟨⟨x, fun i => by simp [hr]⟩⟩
  haveI : CompactSpace (HigherDimLFPP.Osc.box x r') :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x r')
  have hbdd : BddAbove (range fun z : HigherDimLFPP.Osc.box x r' => f z) :=
    (isCompact_range (f.continuous.comp continuous_subtype_val)).bddAbove
  exact ciSup_le fun z => le_ciSup hbdd ⟨z.1, fun i => (z.2 i).trans h⟩

/-- A singleton tube supremum is at most §7's local supremum with exponent `a = 2d`. -/
theorem s07rc_tubeSup_le_localSup (hd : 1 ≤ d) (f : C(Space d, ℝ)) {A : ℝ} (hA : 0 ≤ A)
    (m : ℕ) (x : Space d) :
    tubeSup f A m {x} ≤ s07_localSup f x A ((2 * d : ℕ) : ℝ) m := by
  refine (tubeSup_singleton_le f hA m x).trans ?_
  unfold s07_localSup
  rw [Real.rpow_natCast]
  have hm1 : (1 : ℝ) ≤ 1 + (m : ℝ) := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hpow : (1 + (m : ℝ)) ^ 2 ≤ (1 + (m : ℝ)) ^ (2 * d) := pow_le_pow_right₀ hm1 (by omega)
  have hr := rscale_pos m
  exact s07rc_iSup_box_mono f x (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) hr.le)

/-! ### SV-04.14: the packaged raw core for the actual fields -/

/-- **SV-04.14 (Lemma 4.5, text lines 1148–1171), actual fields, no named input.** §7's
`S04RawCoreConstructionInput`: for a threshold `q₀ < 1` uniform over buffered families,
every `q ∈ (q₀,1)` and every buffered family `Γ`, a measurable depth `T_n ≤ n+1` with the
uniform tail `P(T_n > r) ≤ C e^{-c r²/log(r+2)}`, such that on `T_n ≤ n` the cutoff
distance is at most the raw starting core at depth `T_n` (count `C e^{C T_n}`, fine
threshold `2^{-T_n} b_{n-T_n}`, coarse supremum over the fixed region `B̄_{R+R_ρ}(0)`)
plus the two endpoint chains and the two terminal terms. -/
theorem s07_s04RawCoreConstructionInput_source [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ) (Qp : ℝ) :
    S04RawCoreConstructionInput P
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) (n : ℝ≥0))
      (fun n : ℕ => sourceStationary ρ Fd (n : ℝ≥0)) ξ Qp := by
  haveI := hW.isProbabilityMeasure
  intro _hQ
  obtain ⟨q₀, hq₀, hq₀1, hev⟩ := s07rc_good_mesh_event_uniform_source hd hW K hF ρ hH hK hRρ hρ
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 ι Γ => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  obtain ⟨cm, Cm, B, hcm, hCm, _hB, hmesh⟩ := hev 0 Γ.R
  set Hn := sourceSharp Hs (fun k => (hH k).continuous) with hHn
  set Xn := sourceStationary ρ Fd with hXn
  set Fn := sourceFine ρ Fd Hs (fun k => (hH k).continuous) with hFn
  have hX : ∀ t, Measurable (Xn t) := fun t => measurable_sourceStationary ρ hF.measurable t
  set A := rawTubeConstant Rρ with hAdef
  have hA0 : 0 < A := by rw [hAdef]; unfold rawTubeConstant; linarith
  obtain ⟨j₀, hj₀⟩ := s07rc_exists_depth_rad A (s07rcBeta_pos Γ)
  obtain ⟨C₁, hC₁, hser⟩ := mesh_series_gaussian d hcm
  obtain ⟨C₀, hC₀, hweight⟩ := gaussian_le_goodDepth_weight (c := cm) (C := Cm * C₁) hcm
    (by positivity) (j₀ + 1)
  -- the candidate events and the selected depth
  let E' : ℕ → ℕ → Set Ω := fun n j =>
    if j ≤ n then sourceGoodMeshEvent P ρ Hn Xn Fn ξ q (cbox 0 Γ.R) j n else univ
  have hE'm : ∀ n j, MeasurableSet (E' n j) := by
    intro n j
    by_cases hjn : j ≤ n
    · simp only [E', hjn, if_true]; exact (hmesh ξ q hq hq1 j n hjn).1
    · simp only [E', hjn, if_false]; exact MeasurableSet.univ
  let M : ℕ → Ω → ℕ := fun n => firstGoodDepth j₀ n (E' n)
  have hMm : ∀ n, Measurable (M n) := fun n => measurable_firstGoodDepth j₀ n (hE'm n)
  have hfail : ∀ n i : ℕ, 1 ≤ i → i ≤ n → P (E' n i)ᶜ ≤
      ENNReal.ofReal (Cm * C₁ * Real.exp (-(cm / 2) * ((i : ℝ) - 1) ^ 2)) := by
    intro n i hi hin
    have hE : E' n i = sourceGoodMeshEvent P ρ Hn Xn Fn ξ q (cbox 0 Γ.R) i n := by
      simp only [E', hin, if_true]
    rw [hE]
    have hm := (hmesh ξ q hq hq1 i n hin).2.1
    have hs := hser (i - 1)
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi]; push_cast; ring
    rw [hcast] at hs
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    calc _ ≤ _ := hm
      _ ≤ Cm * (C₁ * Real.exp (-(cm / 2) * ((i : ℝ) - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hs hCm.le
      _ = _ := by ring
  have htail : ∀ n j : ℕ, P {ω | j ≤ M n ω} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(cm / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) :=
    fun n j => s07rc_firstGoodDepth_tail P hweight (hfail n) j
  let T : ℕ → ι → Ω → ℕ := fun n _ ω => if M n ω < n then M n ω else n + 1
  -- constants
  set Rc : ℝ := Γ.R + Rρ with hRcdef
  have hR0 := Γ.R_pos
  have hRc : 0 < Rc := by rw [hRcdef]; linarith
  have hR11 : 0 ≤ (2 * Γ.R + 11) ^ d := by positivity
  have hlog4 : 0 ≤ (d : ℝ) * Real.log 4 := by positivity
  have hsd : 0 ≤ 15 * Real.sqrt d := by positivity
  have h47 : (0 : ℝ) ≤ 47 ^ d := by positivity
  set C : ℝ := (2 * Γ.R + 11) ^ d + d * Real.log 4 + 47 ^ d + 15 * Real.sqrt d + C₀ + 1
    with hCdef
  have hC : 0 < C := by rw [hCdef]; linarith
  have hCcnt : (2 * Γ.R + 11) ^ d ≤ C := by rw [hCdef]; linarith
  have hClog : (d : ℝ) * Real.log 4 ≤ C := by rw [hCdef]; linarith
  have hC47 : (47 : ℝ) ^ d ≤ C := by rw [hCdef]; linarith
  have hCsd : 15 * Real.sqrt d ≤ C := by rw [hCdef]; linarith
  have hC0 : C₀ ≤ C := by rw [hCdef]; linarith
  refine ⟨C, A, ((2 * d : ℕ) : ℝ), Rc, cm / 8, hC, hA0, Nat.cast_nonneg _, hRc, by positivity,
    0, T, ?_, ?_, ?_, ?_⟩
  · -- measurability
    intro n g
    exact Measurable.ite ((hMm n) (MeasurableSet.of_discrete : MeasurableSet (Iio n)))
      (hMm n) measurable_const
  · -- range
    intro n g ω
    show (if M n ω < n then M n ω else n + 1) ≤ n + 1
    split_ifs with h
    · omega
    · exact le_rfl
  · -- uniform tail
    intro n g r _hr
    have hsub : {ω | r < T n g ω} ⊆ {ω | r ≤ M n ω} := by
      intro ω hω
      have hω' : r < (if M n ω < n then M n ω else n + 1) := hω
      show r ≤ M n ω
      split_ifs at hω' with h
      · omega
      · omega
    have h1 := (measure_mono (μ := P) hsub).trans (htail n r)
    rw [Measure.real]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
    exact mul_le_mul_of_nonneg_right hC0 (Real.exp_pos _).le
  · -- the pathwise bound
    intro n g ω hT
    have hMn : M n ω < n := by
      by_contra h
      have : T n g ω = n + 1 := if_neg h
      omega
    have hTeq : T n g ω = M n ω := if_pos hMn
    rw [hTeq, if_pos hMn]
    beta_reduce
    have hgood := firstGoodDepth_good (j₀ := j₀) (n := n) (E := E' n) (ω := ω)
      (show M n ω ≤ n by omega)
    have hj₀r : j₀ ≤ M n ω := hgood.1
    have hE : ω ∈ sourceGoodMeshEvent P ρ Hn Xn Fn ξ q (cbox 0 Γ.R) (M n ω) n := by
      have h := hgood.2
      change ω ∈ (if M n ω ≤ n then
        sourceGoodMeshEvent P ρ Hn Xn Fn ξ q (cbox 0 Γ.R) (M n ω) n else univ) at h
      rw [if_pos (by omega)] at h
      exact h
    set r := M n ω with hrdef
    set G := s07rcGeometry Γ g with hGdef
    obtain ⟨hxV, hyV, hbuf, htube, hmoll⟩ := s07rc_fits_of_rad G hA0.le hRρ ρ hρ (r := r)
      (fun m hm => hj₀ m (hj₀r.trans hm))
    have hfitx : ∀ j ∈ Finset.Icc r n, tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R :=
      fun j hj => (htube j (Finset.mem_Icc.mp hj).1).1
    have hfity : ∀ j ∈ Finset.Icc r n, tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R :=
      fun j hj => (htube j (Finset.mem_Icc.mp hj).1).2
    have hbound := macroscopic_chain_bound hd P ρ Hn Xn Fn hX hξ hq0 hq1 hRρ hρ
      (Wplus := cbox 0 G.R) (zplus := 0) (Rplus := G.R) le_rfl hMn hE
      (V := G.V) (U := G.U) (T := cbox 0 (G.R + Rρ)) (R := G.R) G.isOpen_V G.V_sub G.joined
      hxV hyV hbuf G.U_sub (HigherDimLQGMetric.DGZ.isCompact_cbox 0 _) (hmoll n) hfitx hfity
    set b := pointQuantile P (fun k : ℕ => Xn k) ξ q with hbdef
    have hb : ∀ k, 0 < b k :=
      point_quantile_pos hd P (fun k => Xn k) (fun k => hX k) ξ q hq0 hq1
    have hrs : ∀ k, 0 < rscale k := rscale_pos
    -- the real form of the chain bound
    set cnt : ℝ := (((2 * ⌈Γ.R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ)
      with hcntdef
    set core₀ : ℝ := cnt * Real.exp (ξ * sSup ((Hn r ω) '' cbox 0 (Γ.R + Rρ))) *
      (rscale r * b (n - r)) with hcore₀
    set chain₀ : ℝ := (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
      b (n - j) * (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
        Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) with hchain₀
    set term₀ : ℝ := 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      (Real.exp (ξ * tubeSup (Xn n ω) A n {Γ.x g}) +
        Real.exp (ξ * tubeSup (Xn n ω) A n {Γ.y g})) with hterm₀
    have hcore0 : 0 ≤ core₀ := by
      have := hrs r; have := hb (n - r); positivity
    have hchain0 : 0 ≤ chain₀ := by
      apply mul_nonneg h47
      apply Finset.sum_nonneg; intro j _
      have := hrs j; have := hb (n - j); positivity
    have hterm0 : 0 ≤ term₀ := by have := hrs n; positivity
    have hj : PcwJoined (Γ.domain g) (Γ.x g) (Γ.y g) :=
      (buffered_family_distance_le_sup Γ hξ.le (Xn n ω) g).1
    have hw : weightedDistanceIn ξ (Xn n ω) (Γ.domain g) (Γ.x g) (Γ.y g) =
        ENNReal.ofReal (lfppDistOn ξ (Xn n ω) (Γ.domain g) (Γ.x g) (Γ.y g)) :=
      weightedDistanceIn_eq_ofReal ξ (Xn n ω).continuous hj
    have hbound' : weightedDistanceIn ξ (Xn n ω) (Γ.domain g) (Γ.x g) (Γ.y g) ≤
        ENNReal.ofReal (core₀ + chain₀ + term₀) := hbound
    rw [hw] at hbound'
    have hreal : lfppDistOn ξ (Xn n ω) (Γ.domain g) (Γ.x g) (Γ.y g) ≤ core₀ + chain₀ + term₀ :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hbound'
    -- core
    have hcnt : cnt ≤ C * Real.exp (C * r) := by
      have h := macroscopic_good_core_count_le hR0.le 2 d r
      have h4 : (4 : ℝ) ^ (d * r) = Real.exp (d * Real.log 4 * r) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
      have hexp : Real.exp (d * Real.log 4 * r) ≤ Real.exp (C * r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hClog (Nat.cast_nonneg r))
      calc cnt ≤ (2 * Γ.R + 2 * ((2 : ℕ) : ℝ) + 7) ^ d * (4 : ℝ) ^ (d * r) := h
        _ = (2 * Γ.R + 11) ^ d * Real.exp (d * Real.log 4 * r) := by
          rw [h4]; norm_num; ring_nf
        _ ≤ C * Real.exp (C * r) := mul_le_mul hCcnt hexp (Real.exp_pos _).le hC.le
    have hsup : sSup ((Hn r ω) '' cbox 0 (Γ.R + Rρ)) ≤ s07_globalSup (Hn r ω) Rc :=
      sSup_image_cbox_le_iSup (Hn r ω) hRc.le
    have hcore : core₀ ≤ C * Real.exp (C * r) * rscale r * b (n - r) *
        Real.exp (ξ * s07_globalSup (Hn r ω) Rc) := by
      have he : Real.exp (ξ * sSup ((Hn r ω) '' cbox 0 (Γ.R + Rρ))) ≤
          Real.exp (ξ * s07_globalSup (Hn r ω) Rc) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup hξ.le)
      have hcnt0 : 0 ≤ cnt := by positivity
      calc core₀ ≤ (C * Real.exp (C * r)) * Real.exp (ξ * s07_globalSup (Hn r ω) Rc) *
            (rscale r * b (n - r)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hrs r).le (hb _).le)
            exact mul_le_mul hcnt he (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    -- chains
    have hchain : chain₀ ≤ C * ∑ k ∈ Finset.range n, (1 + (k : ℝ)) ^ ((2 * d : ℕ) : ℝ) *
        rscale k * b (n - k) *
        (Real.exp (ξ * s07_localSup (Hn k ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) k) +
          Real.exp (ξ * s07_localSup (Hn k ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) k)) := by
      have hterm : ∀ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
            Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) ≤
          (1 + (j : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale j * b (n - j) *
          (Real.exp (ξ * s07_localSup (Hn j ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) j) +
            Real.exp (ξ * s07_localSup (Hn j ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) j)) := by
        intro j _
        rw [Real.rpow_natCast]
        have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (s07rc_tubeSup_le_localSup (by omega) (Hn j ω) hA0.le j (Γ.x g)) hξ.le)
        have hy := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (s07rc_tubeSup_le_localSup (by omega) (Hn j ω) hA0.le j (Γ.y g)) hξ.le)
        have h0 : 0 ≤ (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) := by
          have := hrs j; have := hb (n - j); positivity
        exact mul_le_mul_of_nonneg_left (add_le_add hx hy) h0
      have hnn : ∀ k ∈ Finset.range n, 0 ≤ (1 + (k : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale k *
          b (n - k) *
          (Real.exp (ξ * s07_localSup (Hn k ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) k) +
            Real.exp (ξ * s07_localSup (Hn k ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) k)) := by
        intro k _
        have := hrs k; have := hb (n - k)
        have : 0 ≤ (1 + (k : ℝ)) ^ ((2 * d : ℕ) : ℝ) := Real.rpow_nonneg (by positivity) _
        positivity
      have hsub : Finset.Ico r n ⊆ Finset.range n := by
        intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega
      have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
            Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) := by
        apply Finset.sum_nonneg; intro j _
        have := hrs j; have := hb (n - j); positivity
      calc chain₀ ≤ C * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
            (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
              Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) :=
            mul_le_mul_of_nonneg_right hC47 hsum0
        _ ≤ C * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale j *
            b (n - j) *
            (Real.exp (ξ * s07_localSup (Hn j ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) j) +
              Real.exp (ξ * s07_localSup (Hn j ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) j)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)) hC.le
    -- terminal terms
    have hterm : term₀ ≤ C * (1 + (n : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale n *
        (Real.exp (ξ * s07_localSup (Xn n ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) n) +
          Real.exp (ξ * s07_localSup (Xn n ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) n)) := by
      rw [Real.rpow_natCast]
      have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (s07rc_tubeSup_le_localSup (by omega) (Xn n ω) hA0.le n (Γ.x g)) hξ.le)
      have hy := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (s07rc_tubeSup_le_localSup (by omega) (Xn n ω) hA0.le n (Γ.y g)) hξ.le)
      have h0 : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n := by have := hrs n; positivity
      calc term₀ = (15 * Real.sqrt d) * ((1 + (n : ℝ)) ^ (2 * d) * rscale n) *
            (Real.exp (ξ * tubeSup (Xn n ω) A n {Γ.x g}) +
              Real.exp (ξ * tubeSup (Xn n ω) A n {Γ.y g})) := by rw [hterm₀]; ring
        _ ≤ C * ((1 + (n : ℝ)) ^ (2 * d) * rscale n) *
            (Real.exp (ξ * s07_localSup (Xn n ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) n) +
              Real.exp (ξ * s07_localSup (Xn n ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) n)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCsd h0) (add_le_add hx hy)
              (by positivity) (by positivity)
        _ = _ := by ring
    exact hreal.trans (add_le_add (add_le_add hcore hchain) hterm)

end PositiveQMetric

#print axioms PositiveQMetric.s07_s04RawCoreConstructionInput_source
