import PositiveQMetric.Interfaces.I08Coupling
import PositiveQMetric.S11.TriangleLimit
import PositiveQMetric.S11.AnnularDensity
import PositiveQMetric.S11.Bridges

/-!
# I08: the triangle inequality of every enhanced coupled limit

SV-11.8, Proposition 12.3 (paper p. 42, text lines 2263–2270): "For the triangle inequality,
suppose D(x,z) + D(z,y) = L < ∞. Fix N successful annuli about z with disjoint working buffers
avoiding x, y. … Let N → ∞. This proves the triangle inequality without assuming endpoint
continuity."

The pathwise argument is PR-SV-11's `S11.epiLimit_triangle`. Its two coupling-level hypotheses
are produced here:
* the all-point density of successful annuli (SV-11.3, Lemma 12.1) from PR-SV-11's
  `s11_annular_density_on_coupling`, applied to the success bits retained by the enhanced
  extraction `i08_enhancedCompactness` (SV-11.2), with the Lemma 2.9 bound transferred from the
  field law through the coupled laws;
* the eventual prelimit connector events (SV-11.1) from the retained bits (eventually constant)
  and the Proposition 11.2 implication of `I08SuccessBitsInput`.

The only change to PR-SV-11's density statement is that the selected annuli are recorded as the
dyadic annuli they are (`i08_dyadic_annuli_every_point`), so that a success bit indexed by
(centre, level) refers to the annulus actually used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Under I01 the normalized smooth metric has exactly the normalized LFPP values. -/
theorem i08_normalizedMetric_apply (p : Parameters) (hnormal : NormalizerStatement p)
    (ε : Scale) (h : Distribution p.d) (q : Space p.d × Space p.d) :
    ENNReal.ofReal ((i08NormalizedMetric p ε h).1 q) = normalizedLFPP p ε h q := by
  have ha := hnormal.1 ε
  simp only [i08NormalizedMetric, ha, ↓reduceDIte]
  rw [HigherDimLQGMetric.ContMetric.smul_apply, ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  unfold normalizedLFPP
  congr 1
  rw [← HigherDimLQGMetric.ContMetric.edist_pt, lfppMetric_edist]

theorem i08_normalizedMetric_isLength (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    (i08NormalizedMetric p ε h).IsLength := by
  unfold i08NormalizedMetric
  split_ifs with ha
  · exact HigherDimLQGMetric.ContMetric.isLength_smul (inv_pos.mpr ha)
      (lfppMetric_isLength p.ξ.1 p.ρ ε h)
  · exact lfppMetric_isLength p.ξ.1 p.ρ ε h

open Classical in
/-- SV-11.3, the every-point conclusion of PR-SV-11's `s11_successful_annuli_every_point`, with
the selected annuli recorded as dyadic annuli `(centre, level)`. The proof is PR-SV-11's, with the
dyadic witness kept in the index. -/
theorem i08_dyadic_annuli_every_point {d L Cg : ℕ}
    (hL : 0 < L) (hCg : 0 < Cg) (a : {r : ℚ // 0 < r})
    {b : ℝ} (hb : 0 < b) (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : (Fin d → ℚ) → ℕ → Prop)
    (hgrid : ∀ R : ℕ, ∀ᶠ k in atTop,
      ∀ z ∈ s11RationalGrid d (R + 1) Cg k,
        (1 / (4 * (L : ℝ))) * k ≤
          (((Finset.univ : Finset (Fin (k / L + 1))).filter
            (fun i => success z (k + L * i.val))).card : ℝ))
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    S11.B_AnnularDensityInput
      (fun c : (Fin d → ℚ) × ℕ => s11AnnularInner a (s11DyadicAnnulus c.1 c.2))
      (fun c => work (s11DyadicAnnulus c.1 c.2)) (fun c => success c.1 c.2) := by
  intro x N r hr
  have ha : (0 : ℝ) < a.1 := by exact_mod_cast a.2
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ HigherDimLFPP.Osc.box (0 : Space d) (R + 1 : ℕ) := by
    intro i
    have hh := PiLp.norm_apply_le x i
    have hhi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using hh
    simpa only [PiLp.zero_apply, sub_zero, Nat.cast_add, Nat.cast_one] using
      hhi.trans (by linarith : ‖x‖ ≤ (R : ℝ) + 1)
  let P : (Fin d → ℚ) × ℕ → ℕ → Prop := fun c j =>
    success c.1 c.2 ∧ x ∈ (s11AnnularInner a (s11DyadicAnnulus c.1 c.2)).openSet ∧
      ∀ y ∈ work (s11DyadicAnnulus c.1 c.2),
        (∃ i, ((a.1 : ℝ) / 2) * (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) ≤ |y i - x i|) ∧
        (∀ i, |y i - x i| ≤ (b + (a.1 : ℝ)) * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j))
  have h3 : Tendsto (fun j : ℕ => (3 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hex : ∀ᶠ j in atTop, ∃ c, P c j := by
    filter_upwards [h3.eventually ((hgrid R).and (eventually_ge_atTop 1))] with j hj
    have hpos (z : Fin d → ℚ) (hz : z ∈ s11RationalGrid d (R + 1) Cg ((3 : ℕ) ^ j)) :
        0 < (((Finset.univ : Finset (Fin ((3 : ℕ) ^ j / L + 1))).filter
          (fun i => success z ((3 : ℕ) ^ j + L * i.val))).card : ℝ) := by
      have hh := hj.1 z hz
      have hp : (0 : ℝ) < (((3 : ℕ) ^ j : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hj.2)
      exact (mul_pos (by positivity : 0 < 1 / (4 * (L : ℝ))) hp).trans_le hh
    obtain ⟨z, m, hkm, hmk, hs, hz⟩ :=
      s11_successful_stage_at_point hL hCg success ((3 : ℕ) ^ j) hpos x hx
    have hh := s11_working_shell_at_point a hb hCg hmesh z x hkm hmk hz work hwork
    exact ⟨(z, m), hs, hh.1, hh.2⟩
  have hchoose (j : ℕ) : ∃ c, (∃ c', P c' j) → P c j := by
    by_cases h : ∃ c, P c j
    · obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨(fun _ => 0, 0), fun h' => (h h').elim⟩
  choose A hA using hchoose
  have hprop : ∀ᶠ j in atTop, P (A j) j := hex.mono fun j hj => hA j hj
  obtain ⟨J, hgood, hsub, hdisj⟩ := s11_finite_disjoint_triadic_shells x
    (fun j => work (s11DyadicAnnulus (A j).1 (A j).2)) (by positivity : 0 < (a.1 : ℝ) / 2)
    (by positivity : 0 < b + (a.1 : ℝ))
    (hprop.mono fun _ h => h.2.2)
    (fun j => success (A j).1 (A j).2 ∧
      x ∈ (s11AnnularInner a (s11DyadicAnnulus (A j).1 (A j).2)).openSet)
    (hprop.mono fun _ h => ⟨h.1, h.2.1⟩) N hr
  exact ⟨fun i => A (J + i.val), (fun i => (hgood i).1),
    (fun i => (hgood i).2), hsub, hdisj⟩

/-- **SV-11.8 (triangle inequality of Proposition 12.3)** on the enhanced coupled extraction.
Every scale sequence has a subsequence and a raw coupled limit (SV-11.2) whose epigraph coordinate
satisfies the triangle inequality on one probability-one event, for all triples of points.
Hypotheses: I01 (positivity of `a`), the field model of A.1 and the law-level Proposition 11.2 /
Lemma 2.9 input. -/
theorem i08_triangle (p : Parameters) (hQ : 0 < Q p) (hnormal : NormalizerStatement p)
    (huniform : UniformEstimates p) (hconn : ConnectorEstimates p)
    (hmodel : I08FieldRealizationInput p) (hbitsIn : I08SuccessBitsInput p)
    (ε : ℕ → Scale) (hε : Tendsto ε atTop smallScales) :
    ∃ (φ : ℕ → ℕ) (C : I08RawCoupling p), StrictMono φ ∧ I08IsRawCoupledLimit p (ε ∘ φ) C ∧
      ∀ᵐ ω ∂C.P, ∀ x y z : Space p.d,
        C.limit ω (x, z) ≤ C.limit ω (x, y) + C.limit ω (y, z) := by
  obtain ⟨L, aw, a, bf, bw, Ccon, bit, hL, hawa, hab, hbfbw, hbitm, hblock, hsucc⟩ :=
    hbitsIn hQ hnormal huniform hconn
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  -- the grid mesh of SV-11.3 is a free parameter: any `Cg ≥ 4 / aw` works
  have haw : (0 : ℝ) < aw.1 := by exact_mod_cast aw.2
  obtain ⟨Cg, hCgw⟩ := exists_nat_gt (4 / (aw.1 : ℝ))
  have hCgpos : (0 : ℝ) < Cg := lt_trans (by positivity) hCgw
  have hCg : 0 < Cg := by exact_mod_cast hCgpos
  have hmesh : 1 / (Cg : ℝ) ≤ (aw.1 : ℝ) / 4 := by
    rw [one_div_le hCgpos (by positivity), one_div_div]
    exact hCgw.le
  let bitsOf : Scale → Distribution p.d → ℕ × (Fin p.d → ℚ) × ℕ → Bool :=
    fun e h i => bit i.1 e i.2.1 i.2.2 h
  obtain ⟨φ, C, B, R, hφ, hC, hBm, hRm, hgraph, hBconv⟩ :=
    i08_enhancedCompactness p hmodel bitsOf (fun e i => hbitm _ _ _ _) ε hε
  refine ⟨φ, C, hφ, hC, ?_⟩
  have hCcopy := hC
  obtain ⟨hεφ, hP, hfields, -, -, -, hconv⟩ := hCcopy
  -- the coupling-level success array and its retained limit
  let success : ℕ → ℕ → (Fin p.d → ℚ) → ℕ → C.Ω → Bool := fun k n z m ω => B n ω (k, z, m)
  let retained : ℕ → (Fin p.d → ℚ) → ℕ → C.Ω → Bool := fun k z m ω => R ω (k, z, m)
  have hs : ∀ k n z m, Measurable (success k n z m) := fun k n z m =>
    (measurable_pi_apply (k, z, m)).comp (hBm n)
  have hr : ∀ k z m, Measurable (retained k z m) := fun k z m =>
    (measurable_pi_apply (k, z, m)).comp hRm
  have hc : ∀ k z m, ∀ᵐ ω ∂C.P,
      Tendsto (fun n => success k n z m ω) atTop (𝓝 (retained k z m ω)) := fun k z m =>
    hBconv.mono fun ω h => tendsto_pi_nhds.mp h (k, z, m)
  -- Lemma 2.9 transferred from the field law to the coupled success array
  have hblockC : S11AnnularBlockInput C.P L success := by
    intro B0 hB0
    obtain ⟨k, hk⟩ := hblock B0 hB0
    refine ⟨k, fun z N m hm => ?_⟩
    filter_upwards [hεφ.eventually (hk z N m hm)] with n hn
    let g : Distribution p.d → (Fin N → Bool) := fun h i => bit k (ε (φ n)) z (m i) h
    have hg : Measurable g := Measurable.of_eval fun i => hbitm _ _ _ _
    let S : Set (Fin N → Bool) :=
      {v | (((Finset.univ.filter (fun i => v i = true)).card : ℕ) : ℝ) < (N : ℝ) / 2}
    have hS : MeasurableSet (g ⁻¹' S) := hg (Set.toFinite S).measurableSet
    have hae : {ω | (((Finset.univ.filter (fun i => success k n z (m i) ω = true)).card : ℕ) : ℝ)
          < (N : ℝ) / 2} =ᵐ[C.P] C.fields n ⁻¹' (g ⁻¹' S) := by
      filter_upwards [hgraph n] with ω hω
      simp only [success, hω, bitsOf]
      rfl
    rw [measure_congr hae, ← Measure.map_apply (hfields n).1 hS, (hfields n).2]
    exact hn
  -- all-point density of successful annuli (PR-SV-11, SV-11.3)
  let work : S11AnnularIndex p.d → Set (Space p.d) := fun A =>
    S11.B_band (s11AnnularInner aw A) (S11.s11AnnularOuter bw A)
  have hbw : (0 : ℝ) < bw.1 := by exact_mod_cast bw.2
  obtain ⟨k0, hk0⟩ := s11_annular_density_on_coupling C.P hL hCg aw hbw hmesh success retained
    hs hr hc hblockC work (fun A y hy => S11.B_band_shell aw bw A y hy)
  -- the pathwise argument on the good event
  filter_upwards [hk0, hBconv, ae_all_iff.mpr hgraph, hconv] with ω hω hBω hgω hcω x y z
  let Dc : ℕ → HigherDimLQGMetric.ContMetric p.d := fun n =>
    i08NormalizedMetric p ((ε ∘ φ) n) (C.fields n ω)
  have key : ∀ n q, (smoothDistanceEpigraph (Dc n)) q =
      normalizedLFPP p ((ε ∘ φ) n) (C.fields n ω) q := fun n q =>
    i08_normalizedMetric_apply p hnormal _ _ q
  have hE : Appendix.EpigraphFun.EpiConverges
      (fun n => smoothDistanceEpigraph (Dc n)) (C.limit ω) := by
    obtain ⟨h1, h2⟩ := hcω.2
    refine ⟨fun s q hs => ?_, fun q => ?_⟩
    · simp only [key]
      exact h1 s q hs
    · obtain ⟨s, hs, hlim⟩ := h2 q
      exact ⟨s, hs, by simp only [key]; exact hlim⟩
  have hD := S11.lscTendsto_of_epiConverges Dc (C.limit ω) hE
  let inner : (Fin p.d → ℚ) × ℕ → RationalCube p.d := fun c => i08Inner a c.1 c.2
  let outer : (Fin p.d → ℚ) × ℕ → RationalCube p.d := fun c => i08Outer bf c.1 c.2
  have hIO : ∀ c, closure (inner c).openSet ⊆ (outer c).openSet := by
    intro c
    rw [RationalCube.closure_openSet_eq_closedSet]
    intro w hw i
    have hlt : ((a.1 * ((2 : ℚ) ^ c.2)⁻¹ : ℚ) : ℝ) < ((bf.1 * ((2 : ℚ) ^ c.2)⁻¹ : ℚ) : ℝ) := by
      exact_mod_cast mul_lt_mul_of_pos_right hab (by positivity)
    exact (hw i).trans_lt hlt
  let workT : (Fin p.d → ℚ) × ℕ → Set (Space p.d) := fun c =>
    S11.B_band (i08Inner aw c.1 c.2) (i08Outer bw c.1 c.2)
  have hinnerMono : ∀ c : (Fin p.d → ℚ) × ℕ,
      (i08Inner aw c.1 c.2).openSet ⊆ (inner c).openSet := by
    intro c w hw i
    have hle : ((aw.1 * ((2 : ℚ) ^ c.2)⁻¹ : ℚ) : ℝ) ≤ ((a.1 * ((2 : ℚ) ^ c.2)⁻¹ : ℚ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_right hawa (by positivity)
    exact (hw i).trans_le hle
  have hband : ∀ c, S11.B_band (inner c) (outer c) ⊆ workT c := by
    rintro c w ⟨hwO, hwI⟩
    have hle : ((bf.1 * ((2 : ℚ) ^ c.2)⁻¹ : ℚ) : ℝ) ≤ ((bw.1 * ((2 : ℚ) ^ c.2)⁻¹ : ℚ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_right hbfbw (by positivity)
    exact ⟨fun i => (hwO i).trans hle, fun hw' => hwI (hinnerMono c hw')⟩
  have hDensityW := i08_dyadic_annuli_every_point hL hCg aw hbw hmesh
    (fun z m => retained k0 z m ω = true) (by convert hω.1) work
    (fun A y hy => S11.B_band_shell aw bw A y hy)
  have hDensity : S11.B_AnnularDensityInput inner workT
      (fun c => retained k0 c.1 c.2 ω = true) := by
    intro x N r hr
    obtain ⟨ann, h1, h2, h3, h4⟩ := hDensityW x N r hr
    exact ⟨ann, h1, fun i => hinnerMono _ (h2 i), h3, h4⟩
  have hConn : ∀ c, retained k0 c.1 c.2 ω = true → ∀ᶠ n in atTop,
      S11PrelimitConnectorEvent (S11.contExtMetric (Dc n)) (inner c) (outer c)
        (workT c) (Ccon k0) := by
    intro c hcs
    have hev := s11_bit_eventually_eq (tendsto_pi_nhds.mp hBω (k0, c.1, c.2))
    filter_upwards [hev] with n hn
    apply hsucc
    have := congrFun (hgω n) (k0, c.1, c.2)
    simp only [bitsOf] at this
    show bit k0 (ε (φ n)) c.1 c.2 (C.fields n ω) = true
    rw [← this, hn]
    exact hcs
  exact S11.epiLimit_triangle hd (fun n => S11.contExtMetric (Dc n))
    (fun n => S11.contExtMetric_isLength _ (i08_normalizedMetric_isLength _ _ _))
    (fun n => S11.contExtMetric_lt_top _) (fun n => S11.continuous_contExtMetric_val _)
    (fun q => C.limit ω q) hD inner outer workT
    (fun c => retained k0 c.1 c.2 ω = true) (Ccon k0) hIO hband hDensity hConn x y z

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i08_dyadic_annuli_every_point
#print axioms PositiveQMetric.Interfaces.i08_triangle
