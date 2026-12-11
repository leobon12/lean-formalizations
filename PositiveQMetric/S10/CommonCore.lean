import PositiveQMetric.S10.CoreRoutes
import PositiveQMetric.S10.FractionalBridge
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The capped common core: SV-10.14 and SV-10.15

Paper Proposition 11.2 and its proof, text lines 2125–2147 (PDF pp. 39–40);
blueprint steps SV-10.14 (cap the good depth, deterministic menu) and SV-10.15
(the two-arm estimate (11.3) on that event).

`S10Core D U` is the geometric data of a finite connected core of the proof of
Proposition 8.2 inside the buffer `U`: a finite connected graph, vertex
locations in `U`, an edge budget dominating the actual internal distance of
each edge's endpoints, and the eligible (attachment) vertices. Its `budget` is
the sum of the presented edge lengths (each abstract edge once), which is the
quantity the proof of Proposition 8.2 controls; this is **not** identified with
the weighted Hausdorff union mass of (6.2) (XR-1 finding XR-F11).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- A finite connected core in `U` for the extended metric `D` (geometric data
only; no probability estimate is a field). -/
structure S10Core {E : Type*} (D : ExtMetric E) (U : Set E) where
  k : ℕ
  G : SimpleGraph (Fin k)
  conn : G.Connected
  loc : Fin k → U
  w : Sym2 (Fin k) → ℝ≥0∞
  hedge : ∀ u v, G.Adj u v → D.internal U (loc u, loc v) ≤ w s(u, v)
  eligible : Finset (Fin k)

/-- The presented edge budget of a core (each abstract edge once). -/
def S10Core.budget {E : Type*} {D : ExtMetric E} {U : Set E} (K : S10Core D U) : ℝ≥0∞ := by
  classical
  exact ∑ e ∈ K.G.edgeFinset, K.w e

/-- **SV-10.15** for a core: (11.3) simultaneously for every pair of finite-length
arms, with constant `ε + T/(2a)`. -/
theorem s10_core_two_arm {E Arm : Type*} {D : ExtMetric E} {U : Set E} (K : S10Core D U)
    (armRange : Arm → Set U) (ell : Arm → ℝ≥0∞)
    {eps T a b : ℝ} (heps : 0 ≤ eps) (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b)
    (hcore : K.budget ≤ ENNReal.ofReal (T * b))
    (hlower : ∀ P, ell P < ⊤ → ENNReal.ofReal (a * b) ≤ ell P)
    (hattach : ∀ P, ell P < ⊤ → ∃ v ∈ K.eligible,
      D.internalSetDist U (armRange P) {K.loc v} ≤ ENNReal.ofReal eps * ell P) :
    ∀ P₁ P₂, ell P₁ < ⊤ → ell P₂ < ⊤ →
      D.internalSetDist U (armRange P₁) (armRange P₂) ≤
        ENNReal.ofReal (eps + T / (2 * a)) * (ell P₁ + ell P₂) := by
  classical
  exact s10_two_arm_estimate D U K.G K.conn K.loc K.w K.eligible K.hedge armRange ell
    heps hT ha hb (by simpa [S10Core.budget] using hcore) hlower hattach

/-- A finite lintegral bound gives a uniform Markov cutoff. -/
theorem s10_markov_cutoff {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ι → Ω → ℝ≥0∞) (hY : ∀ i, AEMeasurable (Y i) μ) {K : ℝ} (hK : 0 ≤ K)
    (hmom : ∀ i, (∫⁻ ω, Y i ω ∂μ) ≤ ENNReal.ofReal K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ i, μ {ω | ENNReal.ofReal T < Y i ω} ≤ ENNReal.ofReal ε := by
  refine ⟨K / ε + 1, by positivity, fun i => ?_⟩
  have hT : (0 : ℝ) < K / ε + 1 := by positivity
  calc μ {ω | ENNReal.ofReal (K / ε + 1) < Y i ω}
      ≤ μ {ω | ENNReal.ofReal (K / ε + 1) ≤ Y i ω} :=
        measure_mono (ofPred_subset_ofPred.mpr fun ω h => h.le)
    _ ≤ (∫⁻ ω, Y i ω ∂μ) / ENNReal.ofReal (K / ε + 1) :=
        meas_ge_le_lintegral_div (hY i) (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K / ENNReal.ofReal (K / ε + 1) := by gcongr; exact hmom i
    _ = ENNReal.ofReal (K / (K / ε + 1)) := (ENNReal.ofReal_div_of_pos hT).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hT]
        have : K = K / ε * ε := by field_simp
        nlinarith

/-- The relative coefficient `C 2^{-cL}` is eventually below any `ε>0`. -/
theorem s10_pow2_coeff_small {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → C * (2 : ℝ) ^ (-c * L) ≤ ε := by
  have h1 : Tendsto (fun L : ℕ => C * Real.exp (-(c * Real.log 2) * L)) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℕ => Real.exp (-(c * Real.log 2) * L)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop
          (show 0 < c * Real.log 2 from mul_pos hc (Real.log_pos (by norm_num))))
      simpa only [Function.comp_def, neg_mul] using h
    simpa using this.const_mul C
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (h1.eventually (ge_mem_nhds hε))
  refine ⟨L₁, fun L hL => ?_⟩
  have e : (2 : ℝ) ^ (-c * L) = Real.exp (-(c * Real.log 2) * L) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [e]; exact hL₁ L hL

/-- The (8.3) stretched-exponential depth tail is eventually below any level
along the natural numbers. -/
theorem s10_nat_stretched_small {Cm cm q : ℝ} (hCm : 0 < Cm) (hcm : 0 < cm) (hq : 0 < q) :
    ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m → Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)) ≤ q := by
  obtain ⟨t, -, ht2, -⟩ := s10_stretched_tail_small (tA := 0) hCm hcm hq
  have hexp : Tendsto (fun m : ℕ => Cm * Real.exp (-(cm / 2) * m)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < cm / 2 by positivity))
    simpa [Function.comp_def, neg_mul] using h.const_mul Cm
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hexp.eventually (ge_mem_nhds hq))
  refine ⟨max M₁ 2, fun m hm => ?_⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  refine le_trans ?_ (hM₁ m ((le_max_left _ _).trans hm))
  apply mul_le_mul_of_nonneg_left _ hCm.le
  apply Real.exp_le_exp.mpr
  have hlog : Real.log ((m : ℝ) + 2) ≤ 2 * m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + 2 by linarith); linarith
  have hlogpos : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
  have hfrac : (m : ℝ) / 2 ≤ (m : ℝ) ^ 2 / Real.log (m + 2) := by
    rw [le_div_iff₀ hlogpos]; nlinarith
  have e : -cm * (m : ℝ) ^ 2 / Real.log (m + 2) = -(cm * ((m : ℝ) ^ 2 / Real.log (m + 2))) := by
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hfrac hcm.le]

/-- **SV-10.14** (Proposition 11.2, capped deterministic menu). Fix
`ε>0` and `0<p_*<1`. From the uncapped real-cutoff core of SV-10.13 (`hcore`:
for every `L ≥ L₀`, every real `t ≥ 0` and every outcome, a core with budget at
most `b_t Y_{t,L}` and attachment coefficient `C 2^{-cL}`, whose eligible
vertices lie in the finite grid union `S L M` as soon as the first good depth
is at most `M < t`), its uniform core moment (`hYmom`), the first-good-depth
tail (8.3) (`hMtail`) and the inverse crossing tail SV-10.11 (`hcross`), there
are `L₀ ≤ L ≤ M₀`, `t₀ > M₀`, a deterministic finite menu `S` and `T,a>0` such
that for every `t ≥ t₀` an event of probability at least `1 - 3p_*/4` carries a
connected core with eligible vertices in `S`, budget at most `T b_t`, crossing
at least `a b_t`, and every arm attaching at cost at most `ε len_t(P)`. -/
theorem s10_capped_core
    {Ω E Arm : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℝ → Ω → ExtMetric E) (U : Set E) (armRange : Arm → Set U)
    (len : ℝ → Ω → Arm → ℝ≥0∞) (cross : ℝ → Ω → ℝ) (hcrossm : ∀ t, Measurable (cross t))
    (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    {L₀ : ℕ} {C c : ℝ} (hc : 0 < c)
    (Y : ℝ → ℕ → Ω → ℝ≥0∞) (hYm : ∀ t L, Measurable (Y t L))
    (hYmom : ∀ L : ℕ, L₀ ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      (∫⁻ ω, Y t L ω ∂μ) ≤ ENNReal.ofReal K)
    (Mdep : ℝ → ℕ → Ω → ℕ) (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → μ.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (S : ℕ → ℕ → Set E) (hS : ∀ L M, (S L M).Finite)
    (hcore : ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 ≤ t → ∀ ω, ∃ K : S10Core (D t ω) U,
      K.budget ≤ ENNReal.ofReal (b t) * Y t L ω ∧
      (∀ M : ℕ, Mdep t L ω ≤ M → (M : ℝ) < t → ∀ v ∈ K.eligible, (K.loc v : E) ∈ S L M) ∧
      ∀ P, len t ω P < ⊤ → ∃ v ∈ K.eligible,
        (D t ω).internalSetDist U (armRange P) {K.loc v} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-c * L)) * len t ω P)
    (hcross : ∀ ε' : ℝ, 0 < ε' → ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t →
      μ {ω | cross t ω < a * b t} ≤ ENNReal.ofReal ε')
    {ε pStar : ℝ} (hε : 0 < ε) (hp0 : 0 < pStar) :
    ∃ (L M₀ : ℕ) (t₀ T a : ℝ) (Sm : Set E), L₀ ≤ L ∧ L ≤ M₀ ∧ (M₀ : ℝ) < t₀ ∧
      Sm.Finite ∧ 0 < T ∧ 0 < a ∧ ∀ t : ℝ, t₀ ≤ t →
        ∃ Gt : Set Ω, MeasurableSet Gt ∧ ENNReal.ofReal (1 - 3 * pStar / 4) ≤ μ Gt ∧
          ∀ ω ∈ Gt, ∃ K : S10Core (D t ω) U,
            (∀ v ∈ K.eligible, (K.loc v : E) ∈ Sm) ∧
            K.budget ≤ ENNReal.ofReal (T * b t) ∧
            a * b t ≤ cross t ω ∧
            ∀ P, len t ω P < ⊤ → ∃ v ∈ K.eligible,
              (D t ω).internalSetDist U (armRange P) {K.loc v} ≤
                ENNReal.ofReal ε * len t ω P := by
  classical
  set q := pStar / 4 with hq
  have hqpos : 0 < q := by positivity
  -- the fixed mesh depth `L` with `C 2^{-cL} ≤ ε`
  obtain ⟨L₁, hL₁⟩ := s10_pow2_coeff_small (C := C) hc hε
  set L := max L₀ L₁ with hLdef
  have hL₀L : L₀ ≤ L := le_max_left _ _
  -- the cap of the first good depth, (8.3)
  obtain ⟨Cm, cm, hCm, hcm, hMt⟩ := hMtail L hL₀L
  obtain ⟨M₁, hM₁⟩ := s10_nat_stretched_small hCm hcm hqpos
  set M₀ := max L M₁ with hM₀def
  have hLM₀ : L ≤ M₀ := le_max_left _ _
  -- the core-mass threshold, by Markov
  obtain ⟨K, hK, hYK⟩ := hYmom L hL₀L
  obtain ⟨T, hT, hYT⟩ := s10_markov_cutoff (ι := {t : ℝ // 0 ≤ t}) (μ := μ)
    (fun t => Y t.1 L) (fun t => (hYm t.1 L).aemeasurable) hK (fun t => hYK t.1 t.2) hqpos
  -- the crossing threshold, SV-10.11
  obtain ⟨a, ha, hcr⟩ := hcross q hqpos
  refine ⟨L, M₀, (M₀ : ℝ) + 1, T, a, S L M₀, hL₀L, hLM₀, by linarith, hS L M₀, hT, ha,
    fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  set Gt := {ω | Y t L ω ≤ ENNReal.ofReal T} ∩ {ω | Mdep t L ω ≤ M₀} ∩
    {ω | a * b t ≤ cross t ω} with hGt
  have hGm : MeasurableSet Gt :=
    ((measurableSet_le (hYm t L) measurable_const).inter
      (measurableSet_le (hMm t L) measurable_const)).inter
      (measurableSet_le measurable_const (hcrossm t))
  have hcompl : Gtᶜ ⊆ {ω | ENNReal.ofReal T < Y t L ω} ∪ {ω | M₀ < Mdep t L ω} ∪
      {ω | cross t ω < a * b t} := by
    intro ω hω
    simp only [hGt, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or, not_le] at hω
    simp only [mem_union, mem_ofPred_eq]
    tauto
  have hMprob : μ {ω | M₀ < Mdep t L ω} ≤ ENNReal.ofReal q := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hMt t ht0 M₀ hLM₀).trans (hM₁ M₀ (le_max_right _ _)))
  have hbad : μ Gtᶜ ≤ ENNReal.ofReal (3 * pStar / 4) := by
    calc μ Gtᶜ ≤ μ ({ω | ENNReal.ofReal T < Y t L ω} ∪ {ω | M₀ < Mdep t L ω} ∪
          {ω | cross t ω < a * b t}) := measure_mono hcompl
      _ ≤ μ {ω | ENNReal.ofReal T < Y t L ω} + μ {ω | M₀ < Mdep t L ω} +
          μ {ω | cross t ω < a * b t} :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q :=
          add_le_add (add_le_add (hYT ⟨t, ht0⟩) hMprob) (hcr t ht0)
      _ = ENNReal.ofReal (3 * pStar / 4) := by
          rw [← ENNReal.ofReal_add hqpos.le hqpos.le,
            ← ENNReal.ofReal_add (by positivity) hqpos.le, hq]
          ring_nf
  refine ⟨Gt, hGm, ?_, fun ω hω => ?_⟩
  · have h1 : μ Gt = 1 - μ Gtᶜ := by
      rw [prob_compl_eq_one_sub hGm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h1]
    calc ENNReal.ofReal (1 - 3 * pStar / 4) = 1 - ENNReal.ofReal (3 * pStar / 4) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
      _ ≤ 1 - μ Gtᶜ := tsub_le_tsub_left hbad 1
  obtain ⟨⟨hYω, hMω⟩, hcω⟩ := hω
  simp only [mem_ofPred_eq] at hYω hMω hcω
  obtain ⟨Kc, hbud, hvert, hatt⟩ := hcore L hL₀L t ht0 ω
  refine ⟨Kc, fun v hv => hvert M₀ hMω (by linarith) v hv, ?_, hcω, fun P hP => ?_⟩
  · calc Kc.budget ≤ ENNReal.ofReal (b t) * Y t L ω := hbud
      _ ≤ ENNReal.ofReal (b t) * ENNReal.ofReal T := by gcongr
      _ = ENNReal.ofReal (T * b t) := by
          rw [← ENNReal.ofReal_mul (hb t ht0).le, mul_comm]
  · obtain ⟨v, hv, hd⟩ := hatt P hP
    refine ⟨v, hv, hd.trans ?_⟩
    gcongr
    exact hL₁ L (le_max_right _ _)

/-- **SV-10.15** on the capped event of SV-10.14: for **all** pairs of
finite-length crossing arms simultaneously (arms may be chosen after the
field), `D_t(P₁,P₂;V) ≤ (ε + T/(2a))(len_t P₁ + len_t P₂)`. Every crossing arm
is at least as long as the crossing distance (`hlen`), hence at least `a b_t`. -/
theorem s10_capped_two_arm {E Arm : Type*} {D : ExtMetric E} {U : Set E}
    (K : S10Core D U) (armRange : Arm → Set U) (ell : Arm → ℝ≥0∞) {cr : ℝ}
    (hlen : ∀ P, ell P < ⊤ → ENNReal.ofReal cr ≤ ell P)
    {eps T a b : ℝ} (heps : 0 ≤ eps) (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b)
    (hbud : K.budget ≤ ENNReal.ofReal (T * b)) (hcr : a * b ≤ cr)
    (hattach : ∀ P, ell P < ⊤ → ∃ v ∈ K.eligible,
      D.internalSetDist U (armRange P) {K.loc v} ≤ ENNReal.ofReal eps * ell P) :
    ∀ P₁ P₂, ell P₁ < ⊤ → ell P₂ < ⊤ →
      D.internalSetDist U (armRange P₁) (armRange P₂) ≤
        ENNReal.ofReal (eps + T / (2 * a)) * (ell P₁ + ell P₂) :=
  s10_core_two_arm K armRange ell heps hT ha hb hbud
    (fun P hP => (ENNReal.ofReal_le_ofReal hcr).trans (hlen P hP)) hattach

end PositiveQMetric

#print axioms PositiveQMetric.s10_core_two_arm
#print axioms PositiveQMetric.s10_markov_cutoff
#print axioms PositiveQMetric.s10_pow2_coeff_small
#print axioms PositiveQMetric.s10_nat_stretched_small
#print axioms PositiveQMetric.s10_capped_core
#print axioms PositiveQMetric.s10_capped_two_arm
