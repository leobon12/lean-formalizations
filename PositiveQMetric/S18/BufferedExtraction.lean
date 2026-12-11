import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.OptimalConstants

/-!
# SV-18.2: a strict optimality failure gives a positive-probability buffered witness

Lemma 13.29, preceding paragraph and proof, paper text lines 4166–4182 and
4225–4228 (PDF pp. 78–80): "Optimality supplies a buffered witness at some
macroscopic scale: take a strict finite-pair discrepancy, a geodesic witnessing
its length, and a compact annular constraint containing that path with
clearance. Countably many rational choices preserve positive probability."

* `exists_rational_buffered` (deterministic): if `v D(x,y) < E(x,y)` with
  `v > 0`, the unit-speed `D`-geodesic from `x` to `y` (Prop. 12.7) is a
  buffered witness at threshold `v` in a rational annulus `K_{z,R}` with
  rational length bounds, clearance and central separation. The centre is
  pushed out by `3M+4` in every coordinate, `M` a bound for the image, so the
  annulus `{R/4 ≤ ρ ≤ 4R}`, `R = 2M+2`, contains the image with cubical
  clearance `2`; injectivity of the geodesic and compactness give the
  central separation. No uniform probability is inferred from compactness.
* `optimal_buffered_witness`: for every `v < C` (the optimal upper constant
  of SV-18.13) one rational parameter choice has positive probability; by the
  translation law it is moved to centre `0`. The conclusion is literally the
  backward prover's `S18OptimalBufferedWitnessInput`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- A unit-speed curve is `1`-Lipschitz, hence continuous. -/
theorem continuousOn_of_hasUnitSpeedOn {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {L : ℝ}
    (h : HasUnitSpeedOn f (Icc 0 L)) : ContinuousOn f (Icc 0 L) := by
  have hlip : LipschitzOnWith 1 f (Icc 0 L) := by
    have key : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b → edist (f a) (f b) ≤ ENNReal.ofReal (b - a) := by
      intro a ha b hb hab
      have h1 : edist (f a) (f b) ≤ eVariationOn f (Icc 0 L ∩ Icc a b) :=
        eVariationOn.edist_le f ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
      rw [h ha hb] at h1
      simpa using h1
    intro a ha b hb
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (by linarith), neg_sub]; exact key a ha b hb hab
    · rw [abs_of_nonneg (by linarith), edist_comm]; exact key b hb a ha hba
  exact hlip.continuousOn

/-- Sub-distances along a unit-speed geodesic. -/
theorem edist_eq_of_unitSpeed_geodesic {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {L : ℝ}
    (h : HasUnitSpeedOn f (Icc 0 L)) (hL : 0 ≤ L) (hgeo : edist (f 0) (f L) = ENNReal.ofReal L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    edist (f a) (f b) = ENNReal.ofReal (b - a) := by
  have hwhole : curveLength f 0 L = edist (f 0) (f L) := by
    rw [hgeo, curveLength_of_hasUnitSpeedOn h ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩, sub_zero]
  have := curveLength_eq_edist_of_subinterval hwhole (by rw [hgeo]; exact ENNReal.ofReal_ne_top)
    ha hab hb
  rw [← this, curveLength_of_hasUnitSpeedOn h ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩]

/-- SV-18.2, deterministic extraction of a rational buffered witness. -/
theorem exists_rational_buffered {d : ℕ} (D E : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (hs : ∀ R z, 0 < R → 0 < s R z) (hgeoI : S18UnitSpeedGeodesicInput D) {v : ℝ}
    (hv : 0 < v) {x y : Space d} (hxy : ENNReal.ofReal v * D (x, y) < E (x, y)) :
    ∃ (r : Fin d → ℚ) (R aBuf ABuf ρBuf ρEnd : ℚ), 0 < R ∧ 0 < aBuf ∧ 0 < ABuf ∧
      0 < ρBuf ∧ 0 < ρEnd ∧
      BufferedWitness D E (cappedConstraint (HigherDimLFPP.ratPt r) R) v
        (s R (HigherDimLFPP.ratPt r)) aBuf ABuf (ρBuf * R) (ρEnd * R) := by
  obtain ⟨hval, hgeo⟩ := hgeoI
  have hfin : D (x, y) < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.mul_top (by simpa using hv)] at hxy
    exact not_top_lt hxy
  have hne : x ≠ y := by
    rintro rfl
    simp at hxy
  set L : ℝ := (D (x, y)).toReal with hLdef
  have hDL : D (x, y) = ENNReal.ofReal L := (ENNReal.ofReal_toReal hfin.ne).symm
  have hLpos : 0 < L := by
    have h0 : D (x, y) ≠ 0 := fun h => hne ((D.eq_zero_iff x y).mp h)
    exact ENNReal.toReal_pos h0 hfin.ne
  obtain ⟨P, hP0, hPL, hunit⟩ := hgeo x y hfin
  rw [← hLdef] at hPL hunit
  -- continuity and the geodesic identity
  have hDcont : ContinuousOn (D.pt ∘ P) (Icc 0 L) := continuousOn_of_hasUnitSpeedOn hunit
  have hcont : ContinuousOn P (Icc 0 L) := hval.comp_continuousOn hDcont
  have hgeoL : edist ((D.pt ∘ P) 0) ((D.pt ∘ P) L) = ENNReal.ofReal L := by
    simp only [Function.comp_apply, ExtMetric.edist_pt, hP0, hPL, hDL]
  have hsubdist : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → D (P a, P b) = ENNReal.ofReal (b - a) :=
    fun a b ha hab hb => edist_eq_of_unitSpeed_geodesic hunit hLpos.le hgeoL ha hab hb
  -- d ≥ 1
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exact absurd (Subsingleton.elim x y) hne
    · exact h
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  -- a natural bound for the image
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (hcont.sub continuousOn_const)
  set M : ℕ := ⌈max C 0⌉₊ with hMdef
  have hM : ∀ t ∈ Icc 0 L, cubicalRadius (P t - x) ≤ M := by
    intro t ht
    have h1 := hC t ht
    have h2 : C ≤ (M : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
    exact (cubicalRadius_le_norm _).trans (h1.trans h2)
  -- the rational centre
  set r : Fin d → ℚ := fun i => (⌊x i⌋ : ℚ) + (3 * M + 4 : ℚ) with hrdef
  set z : Space d := HigherDimLFPP.ratPt r with hzdef
  have hzcoord : ∀ i, (z - x) i = ((⌊x i⌋ : ℝ) - x i) + (3 * M + 4) := by
    intro i
    simp only [hzdef, hrdef, HigherDimLFPP.ratPt, PiLp.sub_apply]
    push_cast
    ring
  have hzx_lo : (3 * M + 3 : ℝ) ≤ cubicalRadius (z - x) := by
    have i : Fin d := ⟨0, hd⟩
    have h1 : |(z - x) i| ≤ cubicalRadius (z - x) := by
      have := norm_le_pi_norm (fun j : Fin d => (z - x) j) i
      rw [Real.norm_eq_abs] at this
      exact this
    rw [hzcoord] at h1
    have h2 := Int.floor_le (x i)
    have h3 := Int.lt_floor_add_one (x i)
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  have hzx_hi : cubicalRadius (z - x) ≤ (3 * M + 4 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs, hzcoord]
    have h2 := Int.floor_le (x i)
    have h3 := Int.lt_floor_add_one (x i)
    rw [abs_le]
    constructor <;> linarith
  have hPz_lo : ∀ t ∈ Icc 0 L, (2 * M + 3 : ℝ) ≤ cubicalRadius (P t - z) := by
    intro t ht
    have h1 := cubicalRadius_sub_le z (P t) x
    have h2 := cubicalRadius_sub_comm z (P t)
    linarith [hM t ht]
  have hPz_hi : ∀ t ∈ Icc 0 L, cubicalRadius (P t - z) ≤ (4 * M + 4 : ℝ) := by
    intro t ht
    have h1 := cubicalRadius_sub_le (P t) x z
    have h2 := cubicalRadius_sub_comm x z
    linarith [hM t ht]
  -- the annulus
  set R : ℚ := 2 * M + 2 with hRdef
  have hRpos : (0 : ℚ) < R := by positivity
  have hRR : ((R : ℚ) : ℝ) = 2 * M + 2 := by rw [hRdef]; push_cast; ring
  have hinK : ∀ t ∈ Icc 0 L, P t ∈ cappedConstraint z (R : ℝ) := by
    intro t ht
    refine ⟨?_, ?_⟩ <;> rw [hRR]
    · linarith [hPz_lo t ht]
    · linarith [hPz_hi t ht]
  have hclear : ∀ t ∈ Icc 0 L, ∀ w ∉ cappedConstraint z (R : ℝ), (2 : ℝ) ≤ dist (P t) w := by
    intro t ht w hw
    have hw' : ¬ ((R : ℝ) / 4 ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 4 * (R : ℝ)) := hw
    rw [hRR] at hw'
    have hd1 : cubicalRadius (P t - w) ≤ dist (P t) w := by
      rw [dist_eq_norm]; exact cubicalRadius_le_norm _
    have t1 := cubicalRadius_sub_le (P t) w z
    have t2 := cubicalRadius_sub_le w (P t) z
    have hsym := cubicalRadius_sub_comm (P t) w
    have hlo := hPz_lo t ht
    have hhi := hPz_hi t ht
    by_cases hsmall : cubicalRadius (w - z) < (2 * M + 2 : ℝ) / 4
    · linarith
    · have hbig : 4 * (2 * M + 2 : ℝ) < cubicalRadius (w - z) := by
        by_contra hc
        exact hw' ⟨not_lt.mp hsmall, not_lt.mp hc⟩
      linarith
  -- central separation
  have hcompact : IsCompact (Icc (L / 4) (3 * L / 4)) := isCompact_Icc
  have hne_c : (Icc (L / 4) (3 * L / 4)).Nonempty := ⟨L / 4, ⟨le_rfl, by linarith⟩⟩
  have hsubc : Icc (L / 4) (3 * L / 4) ⊆ Icc 0 L :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hcontc : ContinuousOn P (Icc (L / 4) (3 * L / 4)) := hcont.mono hsubc
  obtain ⟨t₀, ht₀, hmin₀⟩ := hcompact.exists_isMinOn hne_c
    (continuous_dist.comp_continuousOn (hcontc.prodMk continuousOn_const) :
      ContinuousOn (fun t => dist (P t) (P 0)) _)
  obtain ⟨t₁, ht₁, hmin₁⟩ := hcompact.exists_isMinOn hne_c
    (continuous_dist.comp_continuousOn (hcontc.prodMk continuousOn_const) :
      ContinuousOn (fun t => dist (P t) (P L)) _)
  have hsep₀ : 0 < dist (P t₀) (P 0) := by
    apply dist_pos.mpr
    intro h
    have := hsubdist 0 t₀ le_rfl (by linarith [ht₀.1]) (by linarith [ht₀.2])
    rw [h, D.self] at this
    have h2 : (0 : ℝ) < t₀ - 0 := by linarith [ht₀.1]
    exact absurd this.symm (ENNReal.ofReal_pos.mpr h2).ne'
  have hsep₁ : 0 < dist (P t₁) (P L) := by
    apply dist_pos.mpr
    intro h
    have := hsubdist t₁ L (by linarith [ht₁.1]) (by linarith [ht₁.2]) le_rfl
    rw [h, D.self] at this
    have h2 : (0 : ℝ) < L - t₁ := by linarith [ht₁.2]
    exact absurd this.symm (ENNReal.ofReal_pos.mpr h2).ne'
  have hRpos' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
  obtain ⟨ρE, hρE0, hρE⟩ := exists_rat_btwn
    (div_pos (lt_min hsep₀ hsep₁) hRpos')
  -- unit and length bounds
  have hsR : 0 < s (R : ℝ) z := hs _ _ hRpos'
  obtain ⟨aB, haB0, haB⟩ := exists_rat_btwn (div_pos hLpos hsR)
  obtain ⟨AB, hAB, -⟩ := exists_rat_btwn (lt_add_one (L / s (R : ℝ) z))
  have hAB0 : (0 : ℝ) < AB := lt_trans (div_pos hLpos hsR) hAB
  -- the clamped constrained path
  let Q : ℝ → cappedConstraint z (R : ℝ) := fun t =>
    ⟨P (clampTime 0 L t), hinK _ (clampTime_mem hLpos.le t)⟩
  have hQ : ∀ t ∈ Icc 0 L, (Q t : Space d) = P t := fun t ht => by
    simp only [Q, clampTime_eq ht]
  have hQunit : HasUnitSpeedOn (D.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) :=
    hasUnitSpeedOn_restrict hunit subset_rfl (fun t ht => by
      simp only [Function.comp_apply, hQ t ht])
  have hQDcont : ContinuousOn (D.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) :=
    continuousOn_of_hasUnitSpeedOn hQunit
  have hQ0 : (Q 0 : Space d) = x := by rw [hQ 0 ⟨le_rfl, hLpos.le⟩, hP0]
  have hQL : (Q L : Space d) = y := by rw [hQ L ⟨hLpos.le, le_rfl⟩, hPL]
  have hQlen : D.len (fun t => (Q t : Space d)) 0 L = ENNReal.ofReal L := by
    rw [ExtMetric.len, curveLength_of_hasUnitSpeedOn hQunit ⟨le_rfl, hLpos.le⟩
      ⟨hLpos.le, le_rfl⟩, sub_zero]
  have hQcurve : D.IsCurve (fun t => (Q t : Space d)) 0 L := ⟨hLpos.le, hQDcont⟩
  have hint : D.internal (cappedConstraint z (R : ℝ)) (Q 0, Q L) = ENNReal.ofReal L := by
    apply le_antisymm
    · rw [← hQlen]
      exact D.internal_le_len _ hQcurve (fun t _ => (Q t).2)
    · have := D.le_internal (cappedConstraint z (R : ℝ)) (Q 0, Q L)
      rw [hQ0, hQL, hDL] at this
      exact this
  refine ⟨r, R, aB, AB, 2 / R, ρE, hRpos, by exact_mod_cast haB0,
    by exact_mod_cast hAB0, by positivity, by exact_mod_cast hρE0, ?_⟩
  have hρBR : ((2 / R : ℚ) : ℝ) * (R : ℝ) = 2 := by
    push_cast; field_simp
  refine ⟨by rw [hρBR]; norm_num, mul_pos (by exact_mod_cast hρE0) hRpos', L, Q,
    mul_pos (by exact_mod_cast haB0) hsR, ?_, ?_, ⟨hQcurve, hQlen.trans hint.symm⟩, hQunit,
    hcont.congr (fun t ht => hQ t ht), ?_, ?_, ?_⟩
  · have := (lt_div_iff₀ hsR).mp haB
    exact this.le
  · have := (div_lt_iff₀ hsR).mp hAB
    exact this.le
  · calc ENNReal.ofReal v * ENNReal.ofReal L = ENNReal.ofReal v * D (x, y) := by rw [hDL]
      _ < E (x, y) := hxy
      _ ≤ E.internal (cappedConstraint z (R : ℝ)) (Q 0, Q L) := by
          have := E.le_internal (cappedConstraint z (R : ℝ)) (Q 0, Q L)
          rwa [hQ0, hQL] at this
  · intro t ht w hw
    rw [hρBR, hQ t ht]
    exact hclear t ht w hw
  · intro t ht
    have htI := hsubc ht
    rw [hQ t htI, hQ 0 ⟨le_rfl, hLpos.le⟩, hQ L ⟨hLpos.le, le_rfl⟩]
    have hρER : (ρE : ℝ) * (R : ℝ) < min (dist (P t₀) (P 0)) (dist (P t₁) (P L)) :=
      (lt_div_iff₀ hRpos').mp hρE
    constructor
    · have h0 : dist (P t₀) (P 0) ≤ dist (P t) (P 0) := hmin₀ ht
      linarith [min_le_left (dist (P t₀) (P 0)) (dist (P t₁) (P L))]
    · have h1 : dist (P t₁) (P L) ≤ dist (P t) (P L) := hmin₁ ht
      linarith [min_le_right (dist (P t₀) (P 0)) (dist (P t₁) (P L))]

/-- SV-18.2 with SV-18.13: below the optimal upper constant there is a
buffered witness of positive probability at centre `0`, with rational
deterministic data. This is literally `S18OptimalBufferedWitnessInput`. -/
theorem optimal_buffered_witness {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) (hs : ∀ R z ω, 0 < R → 0 < s R z ω)
    (hgeo : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (D ω))
    (htrans : S18BufferedTranslationInput P D E s) :
    S18OptimalBufferedWitnessInput P D E (fun R ω => s R 0 ω) (optUpper P D E) := by
  intro v hv hvC
  have hbdd : BddBelow {K | UpperConst P D E K} := ⟨0, fun K hK => hK.1⟩
  have hnotU : ¬ UpperConst P D E v := fun hU =>
    absurd (csInf_le hbdd (show v ∈ {K | UpperConst P D E K} from hU)) (not_le.mpr hvC)
  have hbad : P {ω | ¬ ∀ x y, E ω (x, y) ≤ ENNReal.ofReal v * D ω (x, y)} ≠ 0 := by
    intro h0
    exact hnotU ⟨hv.le, ae_iff.mpr h0⟩
  let ι := (Fin d → ℚ) × ℚ × ℚ × ℚ × ℚ × ℚ
  let S : ι → Set Ω := fun i => {ω | 0 < i.2.1 ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2.1 ∧
    0 < i.2.2.2.2.1 ∧ 0 < i.2.2.2.2.2 ∧
    BufferedWitness (D ω) (E ω) (cappedConstraint (HigherDimLFPP.ratPt i.1) i.2.1) v
      (s i.2.1 (HigherDimLFPP.ratPt i.1) ω) i.2.2.1 i.2.2.2.1
      (i.2.2.2.2.1 * i.2.1) (i.2.2.2.2.2 * i.2.1)}
  have hincl : {ω | ¬ ∀ x y, E ω (x, y) ≤ ENNReal.ofReal v * D ω (x, y)} ⊆
      {ω | ¬ S18UnitSpeedGeodesicInput (D ω)} ∪ ⋃ i, S i := by
    intro ω hω
    by_cases hg : S18UnitSpeedGeodesicInput (D ω)
    · right
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, y, hxy⟩ := hω
      obtain ⟨r, R, aB, AB, ρB, ρE, hR, haB, hAB, hρB, hρE, hbw⟩ :=
        exists_rational_buffered (D ω) (E ω) (fun R z => s R z ω)
          (fun R z hR => hs R z ω hR) hg hv hxy
      exact mem_iUnion.mpr ⟨(r, R, aB, AB, ρB, ρE), hR, haB, hAB, hρB, hρE, hbw⟩
    · left; exact hg
  have hnull : P {ω | ¬ S18UnitSpeedGeodesicInput (D ω)} = 0 := ae_iff.mp hgeo
  have hunion : P (⋃ i, S i) ≠ 0 := by
    intro h0
    apply hbad
    apply le_antisymm _ bot_le
    calc _ ≤ P ({ω | ¬ S18UnitSpeedGeodesicInput (D ω)} ∪ ⋃ i, S i) := measure_mono hincl
      _ ≤ P {ω | ¬ S18UnitSpeedGeodesicInput (D ω)} + P (⋃ i, S i) := measure_union_le _ _
      _ = 0 := by rw [hnull, h0, add_zero]
  obtain ⟨i, hi⟩ : ∃ i, P (S i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hunion (measure_iUnion_null hall)
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hi
  obtain ⟨hR, haB, hAB, hρB, hρE, -⟩ := hω₀
  have hSeq : S i = {ω | BufferedWitness (D ω) (E ω)
      (cappedConstraint (HigherDimLFPP.ratPt i.1) i.2.1) v (s i.2.1 (HigherDimLFPP.ratPt i.1) ω)
      i.2.2.1 i.2.2.2.1 (i.2.2.2.2.1 * i.2.1) (i.2.2.2.2.2 * i.2.1)} := by
    ext ω
    simp only [S, mem_ofPred_eq]
    exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hR, haB, hAB, hρB, hρE, h⟩⟩
  have htr := htrans i.1 i.2.1 v i.2.2.1 i.2.2.2.1 (i.2.2.2.2.1 * i.2.1) (i.2.2.2.2.2 * i.2.1)
  have hq0 : P {ω | BufferedWitness (D ω) (E ω) (cappedConstraint (0 : Space d) (i.2.1 : ℝ)) v
      (s i.2.1 0 ω) i.2.2.1 i.2.2.2.1 (i.2.2.2.2.1 * i.2.1) (i.2.2.2.2.2 * i.2.1)} ≠ 0 := by
    rw [← htr, ← hSeq]; exact hi
  have hqtop : P {ω | BufferedWitness (D ω) (E ω) (cappedConstraint (0 : Space d) (i.2.1 : ℝ)) v
      (s i.2.1 0 ω) i.2.2.1 i.2.2.2.1 (i.2.2.2.2.1 * i.2.1) (i.2.2.2.2.2 * i.2.1)} ≠ ∞ :=
    measure_ne_top P _
  refine ⟨i.2.1, (P {ω | BufferedWitness (D ω) (E ω) (cappedConstraint (0 : Space d)
      (i.2.1 : ℝ)) v (s i.2.1 0 ω) i.2.2.1 i.2.2.2.1 (i.2.2.2.2.1 * i.2.1)
      (i.2.2.2.2.2 * i.2.1)}).toReal, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2,
    by exact_mod_cast hR, ENNReal.toReal_pos hq0 hqtop, by exact_mod_cast haB,
    by exact_mod_cast hAB, by exact_mod_cast hρB, by exact_mod_cast hρE, ?_⟩
  rw [ENNReal.ofReal_toReal hqtop]
  exact le_rfl

end PositiveQMetric

#print axioms PositiveQMetric.continuousOn_of_hasUnitSpeedOn
#print axioms PositiveQMetric.exists_rational_buffered
#print axioms PositiveQMetric.optimal_buffered_witness
