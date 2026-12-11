import PositiveQMetric.S10.LimitStdFine
import PositiveQMetric.Interfaces.I08Separation

/-!
# PR-SV-10 round 7: the remaining input without its crossing clause

SV-10.14's crossing clause ("every arm costs at least `a b_N`") is not part of §8's core
construction. For the pinned field it follows from Theorem 11.1(2) in `UniformEstimates`
(`i07c_crossing_lower_tail`, `i07c_crossing_le_arm`). So the remaining input of field 2 is only
the **core** part of SV-10.14 at integer cutoffs: a connected core with eligible vertices in a
deterministic finite set, mass `≤ T b_N`, and every arm attached to an eligible vertex at cost
`≤ ε len(P)`. It is stated for the pinned field (`S10IntPinnedCore`) and, as §8's own object, for
the source model's fine field (`S10IntFineCore`, transferred by test events).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

variable (p : Parameters)

/-- **SV-10.14's core part for the pinned field at integer cutoffs** on the annulus `A`
(deterministic finite eligible set, mass in units `a_{2^{-N}}`, arm attachments), with no
crossing clause. -/
def S10IntPinnedCore (A : Annulus p.d) : Prop :=
  ∀ ε pStar : ℝ, 0 < ε → 0 < pStar → pStar < 1 →
    ∃ (S : Finset (Space p.d)) (N₀ : ℕ) (T : ℝ), (↑S : Set (Space p.d)) ⊆ annularBuffer A ∧
      0 < T ∧ ∀ N : ℕ, N₀ ≤ N → ∃ G : Set (Distribution p.d), MeasurableSet G ∧
        ENNReal.ofReal (1 - 3 * pStar / 4) ≤ HigherDimLQGMetric.normLGFLaw p.d G ∧
        ∀ h ∈ G, ∃ Gc : S10BFieldCore p.ξ.1 (i07cField p N h) (annularBuffer A),
          (∀ v ∈ Gc.eligible, Gc.vertex v ∈ S) ∧
          Gc.mass ≤ ENNReal.ofReal (T * i07cNormalizer p N) ∧
          ∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ∃ v ∈ Gc.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p N h) (annularBuffer A) (P s) (Gc.vertex v) ≤
                ENNReal.ofReal ε * weightedLength p.ξ.1 (i07cField p N h) P

/-- **SV-10.14's core part for the source model's fine field below `1` at integer cutoffs** on
`A`, in pinned units: §8's Proposition 8.2 for `X_N = mollify ρ 2^{-N} F` with vertex witnesses
in a deterministic finite set (capped), with no crossing clause. -/
def S10IntFineCore (A : Annulus p.d) : Prop :=
  ∀ ε pStar : ℝ, 0 < ε → 0 < pStar → pStar < 1 →
    ∃ (S : Finset (Space p.d)) (N₀ : ℕ) (T : ℝ), (↑S : Set (Space p.d)) ⊆ annularBuffer A ∧
      0 < T ∧ ∀ N : ℕ, N₀ ≤ N → ∃ G : Set SrcΩ, MeasurableSet G ∧
        ENNReal.ofReal (1 - 3 * pStar / 4) ≤ srcP G ∧
        ∀ ω ∈ G, ∃ Gc : S10BFieldCore p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω))
            (annularBuffer A),
          (∀ v ∈ Gc.eligible, Gc.vertex v ∈ S) ∧
          Gc.mass ≤ ENNReal.ofReal (T * i07cNormalizer p N) ∧
          ∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ∃ v ∈ Gc.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω))
                  (annularBuffer A) (P s) (Gc.vertex v) ≤
                ENNReal.ofReal ε * weightedLength p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω)) P

/-- **The crossing clause from `UniformEstimates`**: the core part gives the full integer menu. -/
theorem s10f_intMenu_of_core (est : UniformEstimates p) (A : Annulus p.d)
    (hcore : S10IntPinnedCore p A) : S10IntPinnedMenu p A := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  have := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd).1
  intro ε pStar hε hp0 hp1
  obtain ⟨S, N₀, T, hSV, hT, hG⟩ := hcore ε (pStar / 2) hε (by positivity) (by linarith)
  obtain ⟨lower, hlower, htail⟩ :=
    i07c_crossing_lower_tail p est A (η := pStar / 8) (by positivity)
  refine ⟨S, N₀, T, lower, hSV, hT, hlower, fun N hN => ?_⟩
  obtain ⟨G, hGm, hGP, hGc⟩ := hG N hN
  set μ := HigherDimLQGMetric.normLGFLaw p.d with hμ
  set Cr : Set (Distribution p.d) := {h | crossing p (i07cScale N) A h <
    ENNReal.ofReal (lower * i07cNormalizer p N)} with hCr
  have hCrm : MeasurableSet Cr :=
    measurableSet_lt (i08_measurable_crossing p _ A) measurable_const
  have hscale : (i07cScale (N : ℝ)).1 ≤ 1 := by
    show (2 : ℝ) ^ (-((Real.toNNReal (N : ℝ) : ℝ))) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hCrP : μ Cr ≤ ENNReal.ofReal (pStar / 8) := htail _ hscale
  refine ⟨G \ Cr, hGm.diff hCrm, ?_, fun h hh => ?_⟩
  · have hsplit : μ G ≤ μ (G \ Cr) + μ Cr :=
      (measure_mono (Set.subset_sdiff_union G Cr)).trans (measure_union_le _ _)
    calc ENNReal.ofReal (1 - 3 * pStar / 4)
        ≤ ENNReal.ofReal (1 - 3 * (pStar / 2) / 4) - ENNReal.ofReal (pStar / 8) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ μ G - μ Cr := tsub_le_tsub hGP hCrP
      _ ≤ μ (G \ Cr) := tsub_le_iff_right.mpr hsplit
  · obtain ⟨hhG, hhCr⟩ := hh
    obtain ⟨Gc, hS, hmass, hatt⟩ := hGc h hhG
    refine ⟨Gc, hS, hmass, fun P hP => ?_, hatt⟩
    have hlow : ENNReal.ofReal (lower * i07cNormalizer p N) ≤ crossing p (i07cScale N) A h :=
      not_lt.mp hhCr
    exact hlow.trans (i07c_crossing_le_arm p _ A h hP)

/-- The core part moves from the fine field to the pinned field (centred annuli), by test events
with a zero crossing level. -/
theorem s10f_intPinnedCore_of_intFineCore (A : Annulus p.d) (hc : A.center = 0)
    (hfine : S10IntFineCore p A) : S10IntPinnedCore p A := by
  classical
  have hlaw : srcP.map (srcField p.d) = HigherDimLQGMetric.normLGFLaw p.d := srcField_law p
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  obtain ⟨Rρ, hRρ0, hRρ⟩ := s10br_mollifier_support p.ρ
  set R : ℝ := 2 * A.outer.1 with hR
  have hV : IsOpen (annularBuffer A) := i07c_isOpen_annularBuffer A
  have hdisj : Disjoint (i07cInner A) (i07cOuter A) :=
    Set.disjoint_left.mpr fun x hx hx' => i07c_arm_ends_ne A hx hx' rfl
  have hcorr : ∀ (N : ℕ) (ω : SrcΩ), ∀ x ∈ annularBuffer A,
      |i07cField p N (srcField p.d ω) x - i07cField p N (srcFineAt p.d stdUnit ω) x| ≤
        s10mZR p R Rρ ω := by
    intro N ω x hx
    rw [abs_sub_comm]
    refine s10m_fine_pinned_closeR p hRρ0.le hRρ _ ω x fun i => ?_
    exact (s10f_abs_le_cR x i).trans (s10f_cR_of_mem_buffer hc hx).2.le
  intro ε pStar hε hp0 hp1
  obtain ⟨M, hM0, hMP⟩ := i07c_exists_level (P := srcP) (s10m_measurable_ZR p R Rρ)
    (q := pStar / 4) (by positivity)
  set c : ℝ := Real.exp (p.ξ.1 * M) with hc'
  have hcpos : 0 < c := Real.exp_pos _
  obtain ⟨S, N₀, T, hSV, hT, hG⟩ :=
    hfine (ε / (4 * c ^ 2)) (pStar / 2) (by positivity) (by positivity) (by linarith)
  obtain ⟨Din, hDinc, hDinB, hDin⟩ := s10b_exists_countable_dense (i07cInner A)
  obtain ⟨Dout, hDoutc, hDoutB, hDout⟩ := s10b_exists_countable_dense (i07cOuter A)
  set T₁ : ℝ := c * T with hT₁
  refine ⟨S, N₀, ((S.card : ℝ) ^ 2 + 1) * (2 * T₁), hSV, by positivity, fun N hN => ?_⟩
  set at' : ℝ := i07cNormalizer p N with hat'
  have hat'pos : 0 < at' := (i01_holds p).1 _
  -- the pinned test event
  set B : Set (Distribution p.d) :=
    {g | S10BTestEvent p.ξ.1 (i07cField p N g) (annularBuffer A) Din Dout S (T₁ * at')
      0 (ε / 2)} with hBdef
  have hBm : MeasurableSet B :=
    s10b_measurableSet_testEvent _ p.ξ.1 (fun g => i07cField p N g)
      (fun g => continuous_mollify p.ρ (i07cScale N) g) hV
      (fun z _ => (measurable_mollify p.ρ (i07cScale N)).comp
        (measurable_id.prodMk measurable_const)) hDinc hDoutc S _ _ _
  obtain ⟨Gt, hGtm, hGtP, hGt⟩ := hG N hN
  have hsub : Gt ∩ {ω | s10mZR p R Rρ ω ≤ M} ⊆ srcField p.d ⁻¹' B := by
    rintro ω ⟨hωG, hωZ⟩
    simp only [mem_ofPred_eq] at hωZ
    obtain ⟨Gc, hGS, hmass, hatt⟩ := hGt ω hωG
    have hφ : ∀ x ∈ annularBuffer A,
        |i07cField p N (srcField p.d ω) x - i07cField p N (srcFineAt p.d stdUnit ω) x| ≤ M :=
      fun x hx => (hcorr N ω x hx).trans hωZ
    have hφ' : ∀ x ∈ annularBuffer A,
        |i07cField p N (srcFineAt p.d stdUnit ω) x - i07cField p N (srcField p.d ω) x| ≤ M :=
      fun x hx => by rw [abs_sub_comm]; exact hφ x hx
    have hle := fun γ (hγ : MapsTo γ (Icc 0 1) (annularBuffer A)) =>
      i07c_weightedLength_le_of_abs_le hξ hφ hγ
    have hle' := fun γ (hγ : MapsTo γ (Icc 0 1) (annularBuffer A)) =>
      i07c_weightedLength_le_of_abs_le hξ hφ' hγ
    show S10BTestEvent p.ξ.1 (i07cField p N (srcField p.d ω)) (annularBuffer A) Din Dout S
      (T₁ * at') 0 (ε / 2)
    refine s10b_testEvent_of_core (continuous_mollify p.ρ (i07cScale N) (srcField p.d ω)) hV
      hDinB hDoutB hdisj (ε₁ := ε / 4) (by positivity) (by linarith)
      (i07cCoreTransfer Gc _ hle) hGS ?_ ?_ ?_
    · -- mass
      refine (le_of_eq (i07cCoreTransfer_mass _ _ _)).trans ?_
      refine (by gcongr : _ ≤ ENNReal.ofReal c * ENNReal.ofReal (T * at')).trans ?_
      rw [← ENNReal.ofReal_mul hcpos.le, hT₁, mul_assoc]
    · -- crossing: nothing to check
      intro Q _
      simp
    · -- attachment
      intro Q hQ
      obtain ⟨v, hv, s, hs, hd⟩ := hatt Q hQ
      refine ⟨v, hv, s, hs, ?_⟩
      have hd1 := i07c_weightedDistanceIn_le_of_abs_le hξ hφ (Q s) (Gc.vertex v)
      have e : ∀ X : ℝ≥0∞, ENNReal.ofReal c * (ENNReal.ofReal (ε / (4 * c ^ 2)) *
          (ENNReal.ofReal c * X)) = ENNReal.ofReal (ε / 4) * X := by
        intro X
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hcpos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
      calc weightedDistanceIn p.ξ.1 (i07cField p N (srcField p.d ω)) (annularBuffer A) (Q s)
            (Gc.vertex v)
          ≤ ENNReal.ofReal c * weightedDistanceIn p.ξ.1
              (i07cField p N (srcFineAt p.d stdUnit ω)) (annularBuffer A) (Q s) (Gc.vertex v) :=
            hd1
        _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (ε / (4 * c ^ 2)) *
              (ENNReal.ofReal c * weightedLength p.ξ.1 (i07cField p N (srcField p.d ω)) Q)) := by
            gcongr
            exact hd.trans (by gcongr; exact hle' Q hQ.2.1)
        _ = ENNReal.ofReal (ε / 4) * weightedLength p.ξ.1 (i07cField p N (srcField p.d ω)) Q :=
            e _
  refine ⟨B, hBm, ?_, fun g hg => ?_⟩
  · -- probability
    rw [← hlaw, Measure.map_apply (srcField_measurable p.d) hBm]
    have hsplit : srcP Gt ≤ srcP (Gt ∩ {ω | s10mZR p R Rρ ω ≤ M}) +
        srcP {ω | M < s10mZR p R Rρ ω} :=
      calc srcP Gt ≤ srcP ((Gt ∩ {ω | s10mZR p R Rρ ω ≤ M}) ∪ {ω | M < s10mZR p R Rρ ω}) := by
            refine measure_mono fun ω hω => ?_
            by_cases hz : s10mZR p R Rρ ω ≤ M
            · exact Or.inl ⟨hω, hz⟩
            · exact Or.inr (not_le.mp hz)
        _ ≤ _ := measure_union_le _ _
    calc ENNReal.ofReal (1 - 3 * pStar / 4)
        ≤ ENNReal.ofReal (1 - 3 * (pStar / 2) / 4) - ENNReal.ofReal (pStar / 4) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ srcP Gt - srcP {ω | M < s10mZR p R Rρ ω} := tsub_le_tsub hGtP hMP
      _ ≤ srcP (Gt ∩ {ω | s10mZR p R Rρ ω ≤ M}) := tsub_le_iff_right.mpr hsplit
      _ ≤ srcP (srcField p.d ⁻¹' B) := measure_mono hsub
  · -- reconstruction on the pinned test event
    have hψ := continuous_mollify p.ρ (i07cScale N) g
    obtain ⟨S', hS'mem, hne, hpair, hcrossA, hattA⟩ := s10b_arms_of_testEvent hψ hV hDin
      hDout hdisj (ε₂ := ε / 2) (ε := ε) (by positivity) (by linarith) hg
    have hS'S : S' ⊆ S := Finset.mem_powerset.mp hS'mem
    obtain ⟨Gc, hGcS', hall, hmassc⟩ := s10b_exists_core_of_pairwise hψ S'
      (fun x hx => hSV (hS'S hx)) hne (Tb := T₁ * at') (by positivity) hpair
    refine ⟨Gc, fun v hv => hS'S (hGcS' v hv), ?_, ?_⟩
    · refine hmassc.trans (ENNReal.ofReal_le_ofReal ?_)
      have hcard : (S'.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hS'S
      have hcard2 : (S'.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 + 1 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        linarith
      have hTb : 0 ≤ 2 * (T₁ * at') := by positivity
      calc (S'.card : ℝ) ^ 2 * (2 * (T₁ * at')) ≤ ((S.card : ℝ) ^ 2 + 1) * (2 * (T₁ * at')) :=
            mul_le_mul_of_nonneg_right hcard2 hTb
        _ = ((S.card : ℝ) ^ 2 + 1) * (2 * T₁) * at' := by ring
    · intro Q hQ
      obtain ⟨v, hv, s, hs, hd⟩ := hattA Q hQ
      obtain ⟨u, hu, hu'⟩ := hall v hv
      exact ⟨u, hu, s, hs, hu' ▸ hd⟩

/-- **`S11StdCappedInput p` from the pinned core part at integer cutoffs** on the two fixed
annuli. -/
theorem s10f_stdCappedInput_of_pinnedCore (est : UniformEstimates p)
    (hcore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b)) : S11StdCappedInput p :=
  s10f_stdCappedInput_of_int p est fun b => s10f_intMenu_of_core p est _ (hcore b)

/-- **`S11StdCappedInput p` from §8's object**: the core part of SV-10.14 for the source model's
fine field at integer cutoffs on the two fixed annuli `(71/25, 3)` and `(4, 17/4)`. -/
theorem s10f_stdCappedInput_of_fineCore (est : UniformEstimates p)
    (hcore : ∀ b : Bool, S10IntFineCore p (s10fA p.d b)) : S11StdCappedInput p :=
  s10f_stdCappedInput_of_pinnedCore p est fun b =>
    s10f_intPinnedCore_of_intFineCore p _ rfl (hcore b)

/-- The pinned core part follows from I07's input (it is never stronger). -/
theorem s10f_pinnedCore_of_i07c (hQ : 0 < Q p) (est : UniformEstimates p)
    (hMenu : I07cCappedMenuInput p) (b : Bool) : S10IntPinnedCore p (s10fA p.d b) := by
  intro ε pStar hε hp0 hp1
  obtain ⟨S, N₀, T, a, hSV, hT, -, hG⟩ :=
    s10f_intMenu_of_i07c p hQ est hMenu b ε pStar hε hp0 hp1
  refine ⟨S, N₀, T, hSV, hT, fun N hN => ?_⟩
  obtain ⟨G, hGm, hGP, hGc⟩ := hG N hN
  refine ⟨G, hGm, hGP, fun h hh => ?_⟩
  obtain ⟨Gc, hS, hmass, -, hatt⟩ := hGc h hh
  exact ⟨Gc, hS, hmass, hatt⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s10f_intMenu_of_core
#print axioms PositiveQMetric.S11.s10f_intPinnedCore_of_intFineCore
#print axioms PositiveQMetric.S11.s10f_stdCappedInput_of_pinnedCore
#print axioms PositiveQMetric.S11.s10f_stdCappedInput_of_fineCore
#print axioms PositiveQMetric.S11.s10f_pinnedCore_of_i07c
