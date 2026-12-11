import PositiveQMetric.S21.T131M
import PositiveQMetric.S09.BridgedNetCurve
import PositiveQMetric.S11.PathRecovery
import PositiveQMetric.S15.BridgedCoreSpan

/-!
# Proposition 8.2 as S15's core excess, and its moments under a bounded record ratio
(PR-SV-08, round 5)

Round 5's target `T131MPrelimitCoreMoments p` is BLOCKED (see the report): it needs §10's Theorem 10.3
(`R_N` bounded), normalizer comparisons at real cutoffs and a law bridge, none landed unconditionally,
plus clipped templates. This file proves the §8 step that every route to it, clipped or not,
goes through: Proposition 8.2 in the form of S15's intrinsic core excess (`localCoreExcess`), with the
dependence on the record ratio explicit.

* `s08_connection_of_curve`, `s08_connection_of_internalSetDist`: connections (`NetworkConnection`)
  from a finite curve in a set and from a strict internal set-distance bound.
* `s08_coreExcess_le_of_attach` (deterministic): if every admissible arm code has a point joined to
  a set `G` at cost `≤ ε · codeLen`, and any two points of `G` are joined at cost `≤ Kmass`, then
  S15's core excess is `≤ Kmass`.
* `s08_trim_code` (deterministic): an arm code from the hole `cbox 0 r₀` to outside `obox 0 r₁`
  contains a Proposition 8.2 arm (the last exit from the hole before the first exit from `obox 0 r₁`),
  of `D`-length at most the code's length.
* **`s08_bandCoreExcess_actual`**: for the actual fields and the closed enlarged band
  `s08BandK r₀ r₁ η = cbox 0 (r₁+η) \ obox 0 (r₀−η)` (hole `cbox 0 r₀`, outer `obox 0 r₁`), the core
  excess of the prelimit metric `D_N` is `≤ B_N Y_{N,L}` whenever `2 C R_N 2^{-cL} ≤ ε`.
* **`s08_bandCoreExcess_moments_of_bounded`**: if the record ratio is bounded (`R_N ≤ K_R`, the output
  of §10's Theorem 10.3), one `L` serves every `N` and the core excess divided by `B_N` has every
  moment bounded uniformly in `N`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-! ### Deterministic glue -/

/-- A finite `D`-curve inside `K` is a connection of its endpoints, at its length. -/
theorem s08_connection_of_curve (D : ExtMetric (Space d)) {K : Set (Space d)} {γ : ℝ → Space d}
    (hγ : D.IsCurve γ 0 1) (hK : MapsTo γ (Icc 0 1) K) :
    NetworkConnection D K (γ 0) (γ 1) (D.len γ 0 1) := by
  obtain ⟨p, hplen, hprange⟩ := exists_path_of_curve (X := D.Space) (P := D.pt ∘ γ)
    zero_le_one hγ.2
  refine ⟨p, fun t => ?_, hplen.le⟩
  obtain ⟨σ, hσ, hσe⟩ := hprange (mem_range_self t)
  have : D.val (p t) = γ σ := by rw [← hσe]; rfl
  rw [this]
  exact hK hσ

/-- A strict bound on an internal set distance gives a connection between the two sets. -/
theorem s08_connection_of_internalSetDist (D : ExtMetric (Space d)) {U : Set (Space d)}
    {S T : Set U} {c : ℝ≥0∞} (h : D.internalSetDist U S T < c) :
    ∃ x ∈ S, ∃ y ∈ T, NetworkConnection D U (x : Space d) y c := by
  simp only [ExtMetric.internalSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  unfold ExtMetric.internal internalEDist at hxy
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hxy
  refine ⟨x, hx, y, hy, γ.1, fun t => ?_, hγ.le⟩
  obtain ⟨z, hz, hze⟩ := γ.2 t
  rw [← hze]
  exact hz

theorem s08_connection_mono {D : ExtMetric (Space d)} {K K' : Set (Space d)} {x y : Space d}
    {c c' : ℝ≥0∞} (h : NetworkConnection D K x y c) (hK : K ⊆ K') (hc : c ≤ c') :
    NetworkConnection D K' x y c' := by
  obtain ⟨γ, hγK, hlen⟩ := h
  exact ⟨γ, fun t => hK (hγK t), hlen.trans hc⟩

/-- **S15's core excess from attachments.** If every admissible arm code has a point joined to `G`
at cost `≤ ε · codeLen`, and any two points of `G` are joined at cost `≤ Kmass`, all inside `K`, then
the intrinsic core excess is at most `Kmass`. -/
theorem s08_coreExcess_le_of_attach (D : ExtMetric (Space d)) {K hole outer G : Set (Space d)}
    {ε : ℝ} {Kmass : ℝ≥0∞}
    (hG : ∀ x ∈ G, ∀ y ∈ G, NetworkConnection D K x y Kmass)
    (hatt : ∀ (P : CurveCode d) (M : ℕ), IsArmCode K hole outer P →
      IsLipCode (localRho D K) M P → ∃ t, ∃ g ∈ G,
        NetworkConnection D K (P t) g (ENNReal.ofReal ε * codeLen (localRho D K) P)) :
    localCoreExcess (localRho D K) K hole outer ε 1 ≤ Kmass := by
  refine iSup₂_le fun x hx => ?_
  obtain ⟨hP, hQ, hPl, hQl⟩ := hx
  obtain ⟨t, g, hg, hcP⟩ := hatt x.1.1 x.2 hP hPl
  obtain ⟨t', g', hg', hcQ⟩ := hatt x.1.2 x.2 hQ hQl
  have hconn := (hcP.trans (hG g hg g' hg')).trans hcQ.symm
  have hdist : codeSetDist (localRho D K) K x.1.1 x.1.2 ≤
      ENNReal.ofReal ε * codeLen (localRho D K) x.1.1 + Kmass +
        ENNReal.ofReal ε * codeLen (localRho D K) x.1.2 :=
    (iInf_le (fun uv : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
      Appendix.constrainedSpeedInf (localRho D K) K (x.1.1 uv.1) (x.1.2 uv.2)) (t, t')).trans
      (t131m_csi_le_of_connection D hconn)
  unfold coreExcessValue
  rw [ENNReal.ofReal_one, div_one, tsub_le_iff_right]
  calc _ ≤ _ := hdist
    _ = Kmass + ENNReal.ofReal ε * (codeLen (localRho D K) x.1.1 +
          codeLen (localRho D K) x.1.2) := by ring

/-- **Trimming an arm code to a Proposition 8.2 arm.** An arm code from `cbox 0 r₀` to the outside of
`obox 0 r₁`, Lipschitz for the internal metric of `K`, contains a `D`-curve crossing the test band
`s08TestBand r₀ r₁` (from its last exit of `cbox 0 r₀` before its first exit of `obox 0 r₁`), whose
points are points of the code and whose `D`-length is at most the code's length. -/
theorem s08_trim_code (D : ExtMetric (Space d)) {K : Set (Space d)} {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    {P : CurveCode d} {M : ℕ} (hP0 : P code0 ∈ cbox (0 : Space d) r₀)
    (hP1 : P code1 ∉ obox (0 : Space d) r₁) (hlip : IsLipCode (localRho D K) M P) :
    ∃ Parm : ℝ → Space d, D.IsCurve Parm 0 1 ∧ D.len Parm 0 1 ≠ ⊤ ∧
      ContinuousOn Parm (Icc 0 1) ∧ MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) ∧
      (∀ i, |Parm 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parm 1 i|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ t, Parm s = P t) ∧ D.len Parm 0 1 ≤ codeLen (localRho D K) P := by
  set P' : ℝ → Space d := IccExtend zero_le_one P with hP'
  have hP'c : Continuous P' := P.continuous.Icc_extend'
  -- speed and length
  have hspeed : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      localRho D K (P' u) (P' v) ≤ ENNReal.ofReal ((M : ℝ) * (v - u)) := by
    intro u v hu huv hv
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
    rw [hP', IccExtend_of_mem zero_le_one P hu', IccExtend_of_mem zero_le_one P hv']
    have h := hlip ⟨u, hu'⟩ ⟨v, hv'⟩
    have he : edist (⟨u, hu'⟩ : Icc (0 : ℝ) 1) ⟨v, hv'⟩ = ENNReal.ofReal (v - u) := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    rw [he, ← ENNReal.ofReal_natCast] at h
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact h
  have hcodeLen : codeLen (localRho D K) P ≤ M := by
    unfold codeLen
    refine (s6b_curveLengthWith_le_of_speed (Nat.cast_nonneg M) hspeed).trans (le_of_eq ?_)
    rw [sub_zero, mul_one, ENNReal.ofReal_natCast]
  have hlipD : LipschitzOnWith (M : ℝ≥0) (D.pt ∘ P') (Icc (0 : ℝ) 1) := by
    intro u hu v hv
    change D (P' u, P' v) ≤ _
    rw [hP', IccExtend_of_mem zero_le_one P hu, IccExtend_of_mem zero_le_one P hv]
    refine (le_localRho D K _ _).trans ((hlip ⟨u, hu⟩ ⟨v, hv⟩).trans (le_of_eq ?_))
    rw [Subtype.edist_eq]
    rfl
  have hlen01 : D.len P' 0 1 ≤ codeLen (localRho D K) P := by
    unfold codeLen ExtMetric.len
    rw [← curveLengthWith_edist]
    change curveLengthWith (fun x y : Space d => D (x, y)) P' 0 1 ≤ _
    exact curveLengthWith_mono fun u v _ _ _ => le_localRho D K _ _
  -- the trimming times
  have hP'0 : P' 0 ∈ cbox (0 : Space d) r₀ := by
    rw [hP', IccExtend_of_mem zero_le_one P ⟨le_rfl, zero_le_one⟩]; exact hP0
  have hP'1 : P' 1 ∉ obox (0 : Space d) r₁ := by
    rw [hP', IccExtend_of_mem zero_le_one P ⟨zero_le_one, le_rfl⟩]; exact hP1
  obtain ⟨b, hb, hPb, hbefore⟩ := exists_first_exit hP'c.continuousOn
    (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) r₁) ⟨le_rfl, zero_le_one⟩ hP'1
  obtain ⟨a, ha, hPa, hafter⟩ := exists_last_exit hP'c.continuousOn
    (HigherDimLFPP.DGZ.isClosed_cbox (0 : Space d) r₀).isOpen_compl hb
    (by rw [mem_compl_iff, not_not]; exact hP'0)
  rw [mem_compl_iff, not_not] at hPa
  have hcb : cbox (0 : Space d) r₀ ⊆ obox (0 : Space d) r₁ := fun x hx i => (hx i).trans_lt hr
  have hab : a < b := by
    rcases ha.2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at hPa; exact hPb (hcb hPa)
  have hclo1 : ∀ τ ∈ Icc a b, P' τ ∈ cbox (0 : Space d) r₁ := by
    intro τ hτ
    have hτc : τ ∈ closure (Ico a b) := by rw [closure_Ico hab.ne]; exact hτ
    have hmaps : MapsTo P' (Ico a b) (cbox (0 : Space d) r₁) := fun u hu i =>
      (hbefore u ⟨ha.1.trans hu.1, hu.2⟩ i).le
    have := map_mem_closure hP'c hτc hmaps
    rwa [(HigherDimLFPP.DGZ.isClosed_cbox _ _).closure_eq] at this
  have hclo2 : ∀ τ ∈ Icc a b, P' τ ∉ obox (0 : Space d) r₀ := by
    intro τ hτ
    have hτc : τ ∈ closure (Ioc a b) := by rw [closure_Ioc hab.ne]; exact hτ
    have hmaps : MapsTo P' (Ioc a b) (obox (0 : Space d) r₀)ᶜ := fun u hu hin =>
      hafter u hu (fun i => (hin i).le)
    have := map_mem_closure hP'c hτc hmaps
    rwa [(HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl.closure_eq] at this
  have hnot_obox : ∀ {x : Space d} {r : ℝ}, x ∉ obox (0 : Space d) r → ∃ i, r ≤ |x i| := by
    intro x r hx
    simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, by simpa using hi⟩
  have hcbox : ∀ {x : Space d} {r : ℝ}, x ∈ cbox (0 : Space d) r → ∀ i, |x i| ≤ r := by
    intro x r hx i
    simpa using hx i
  -- the arm
  have hcurveP' : D.IsCurve P' a b :=
    ⟨hab.le, hlipD.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)⟩
  obtain ⟨hcurve, hleneq⟩ := S11.isCurve_len_affine_to_unit D hcurveP' hab
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hlen_ab : D.len P' a b ≤ D.len P' 0 1 := by
    have h1 := D.len_add P' ha.1 (hab.le.trans hb.2)
    have h2 := D.len_add P' hab.le hb.2
    rw [← h1, ← h2]
    exact le_add_left le_self_add
  have hlenle : D.len (fun s => P' (a + s * (b - a))) 0 1 ≤ codeLen (localRho D K) P := by
    rw [hleneq]; exact hlen_ab.trans hlen01
  refine ⟨fun s => P' (a + s * (b - a)), hcurve,
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hlenle.trans hcodeLen),
    (hP'c.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn,
    fun s hs => ⟨hcbox (hclo1 _ (hsub s hs)), hnot_obox (hclo2 _ (hsub s hs))⟩, ?_, ?_,
    fun s hs => ⟨_, IccExtend_of_mem zero_le_one P (⟨ha.1.trans (hsub s hs).1,
      (hsub s hs).2.trans hb.2⟩)⟩, hlenle⟩
  · intro i
    have := hcbox hPa i
    simpa using this
  · simpa using hnot_obox hPb

/-! ### The band template for the actual fields -/

/-- The closed enlarged band `r₀ - η ≤ ‖x‖_∞ ≤ r₁ + η`, the working set `K` of the core excess. -/
def s08BandK (r₀ r₁ η : ℝ) : Set (Space d) := cbox (0 : Space d) (r₁ + η) \ obox (0 : Space d) (r₀ - η)

theorem s08Band_subset_BandK (r₀ r₁ η : ℝ) : s08Band (d := d) (r₀ - η) (r₁ + η) ⊆ s08BandK r₀ r₁ η := by
  rintro x ⟨hx1, i, hi⟩
  refine ⟨fun l => by simpa using (hx1 l).le, fun h => ?_⟩
  have := h i
  simp only [PiLp.zero_apply, sub_zero] at this
  linarith

/-- **Proposition 8.2 as S15's core excess, actual fields.** For the closed enlarged band
`s08BandK r₀ r₁ η` (hole `cbox 0 r₀`, outer `obox 0 r₁`) and the prelimit metric `D_N(ω)`, the core
excess at slope `ε` is at most `B_N Y_{N,L}(ω)` whenever `2 C R_N 2^{-cL} ≤ ε`; `Y` is measurable with
all moments `≤ e^{C_q L}`. The hypotheses are those of `proposition_8_2_actual`. -/
theorem s08_bandCoreExcess_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) {ε : ℝ} :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (N L : ℕ) (ω : Ω), L₀ ≤ L →
        2 * (C * recordRatio (s08SrcA P ξ p ρ Fd)
          (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
            Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric ξ ρ Fd N ω) (s08BandK r₀ r₁ η))
            (s08BandK r₀ r₁ η) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) ε 1 ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ :=
    proposition_8_2_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, fun N L ω hL hcoef => ?_⟩
  obtain ⟨hcc, hcband, hcm, -, harm⟩ := hω N L ω hL
  set D := s08PrelimitMetric ξ ρ Fd N ω with hDdef
  set φ : C(Space d, ℝ) := sourceStationary ρ Fd (N : ℝ≥0) ω with hφdef
  have hD := s08PrelimitMetric_le_lfppDistOn ξ ρ Fd N ω
  have hbandK := s08Band_subset_BandK (d := d) r₀ r₁ η
  set Kmass := ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω with hKmass
  refine s08_coreExcess_le_of_attach D (G := (core N L ω).trace) (Kmass := Kmass) ?_ ?_
  · -- two core points are joined inside the core at cost at most its mass
    intro x hx y hy
    obtain ⟨γ, hγ, hγP, hγm⟩ := (core N L ω).exists_lfppPath_le_mass hcc.isPreconnected ξ
      φ.continuous hx hy
    obtain ⟨hcurve, hlen⟩ := len_le_lfppLength_of_le D φ.continuous hD hγ
    have hlen' : D.len γ 0 1 ≤ (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
      refine hlen.trans (le_of_eq_of_le ?_ hγm)
      exact (HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous hγ).symm
    have hconn := s08_connection_of_curve D hcurve (fun t ht => hbandK (hcband (hγP ht)))
    rw [hγ.source, hγ.target] at hconn
    exact s08_connection_mono hconn subset_rfl (hlen'.trans hcm)
  · -- every arm code is attached to the core
    intro Pc M hPc hlip
    obtain ⟨Parm, hcurve, hlen, hcont, hband, hstart, hend, hpts, hlenle⟩ :=
      s08_trim_code D hr hPc.2.1 hPc.2.2 hlip
    have hb := harm Parm hcurve hlen hcont hband hstart hend
    set Cb : ℝ := C * recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
        Real.exp (-(c * Real.log 2) * L) with hCb
    have hCb0 : 0 < Cb := by
      have := recordRatio_pos (s08SrcA P ξ p ρ Fd)
        (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N
      positivity
    -- the arm's length is positive
    have hne : Parm 0 ≠ Parm 1 := by
      intro h
      obtain ⟨i, hi⟩ := hend
      have := hstart i
      rw [h] at this
      linarith
    have hLpos : 0 < D.len Parm 0 1 := by
      have hDpos : 0 < D (Parm 0, Parm 1) := by
        rw [pos_iff_ne_zero]
        intro h0
        exact hne ((D.eq_zero_iff _ _).mp h0)
      exact lt_of_lt_of_le hDpos (D.le_len Parm zero_le_one)
    have hlt : D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ (core N L ω).trace} <
          ENNReal.ofReal ε * codeLen (localRho D (s08BandK r₀ r₁ η)) Pc := by
      have hbL : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlen
      have hbL0 : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hCb0).ne' hLpos.ne'
      calc _ ≤ ENNReal.ofReal Cb * D.len Parm 0 1 := hb
        _ < ENNReal.ofReal Cb * D.len Parm 0 1 + ENNReal.ofReal Cb * D.len Parm 0 1 :=
          ENNReal.lt_add_right hbL hbL0
        _ = ENNReal.ofReal (2 * Cb) * D.len Parm 0 1 := by
          rw [two_mul, ENNReal.ofReal_add hCb0.le hCb0.le, add_mul]
        _ ≤ ENNReal.ofReal ε * codeLen (localRho D (s08BandK r₀ r₁ η)) Pc :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hlenle
    obtain ⟨x, ⟨s, hs, hxs⟩, y, hy, hxy⟩ := s08_connection_of_internalSetDist D hlt
    obtain ⟨t, ht⟩ := hpts s hs
    refine ⟨t, y, hy, ?_⟩
    rw [← ht, ← hxs]
    exact s08_connection_mono hxy hbandK le_rfl

/-- **Uniform moments under a bounded record ratio.** If `R_N ≤ K_R` for every `N` (the output of
§10's Theorem 10.3), one depth `L` serves every cutoff: the core excess of the enlarged band, divided
by `B_N`, is dominated by measurable variables with every moment bounded uniformly in `N`. -/
theorem s08_bandCoreExcess_moments_of_bounded [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) {ε : ℝ}
    (hε : 0 < ε) {KR : ℝ}
    (hRR : ∀ N, recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N ≤ KR) :
    ∃ Y : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Y N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ, ∀ N, ∫⁻ ω, Y N ω ^ q ∂P ≤ ENNReal.ofReal Mq) ∧
      ∀ (N : ℕ) (ω : Ω),
        localCoreExcess (localRho (s08PrelimitMetric ξ ρ Fd N ω) (s08BandK r₀ r₁ η))
            (s08BandK r₀ r₁ η) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) ε 1 ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hY⟩ :=
    s08_bandCoreExcess_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall hr₀ hr hη hηr (ε := ε)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- one depth for every cutoff
  have hKR0 : 0 ≤ KR := le_trans zero_le_one ((one_le_recordRatio _ _ 0).trans (hRR 0))
  have htend : Tendsto (fun L : ℕ => 2 * (C * KR * Real.exp (-(c * Real.log 2) * L))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => Real.exp (-(c * Real.log 2) * L)) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℕ => -(c * Real.log 2) * (L : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith)
      exact Real.tendsto_exp_atBot.comp this
    have h2 := (h1.const_mul (C * KR)).const_mul 2
    simpa using h2
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  set Lst := max L₀ L₁ with hLst
  refine ⟨fun N => Y N Lst, fun N => hYm N Lst, fun q hq => ?_, fun N ω => ?_⟩
  · obtain ⟨Cq, -, hCq⟩ := hmom q hq
    exact ⟨Real.exp (Cq * Lst), fun N => hCq N Lst (le_max_left _ _)⟩
  · refine hY N Lst ω (le_max_left _ _) ?_
    have h := (hL₁ Lst (le_max_right _ _)).le
    have hR0 := (recordRatio_pos (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N).le
    have hmono : C * recordRatio (s08SrcA P ξ p ρ Fd)
        (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
          Real.exp (-(c * Real.log 2) * Lst) ≤ C * KR * Real.exp (-(c * Real.log 2) * Lst) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRR N) hC.le) (Real.exp_pos _).le
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.s08_coreExcess_le_of_attach
#print axioms PositiveQMetric.s08_trim_code
#print axioms PositiveQMetric.s08_bandCoreExcess_actual
#print axioms PositiveQMetric.s08_bandCoreExcess_moments_of_bounded
