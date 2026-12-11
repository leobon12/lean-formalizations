import PositiveQMetric.S10.LimitStdReal

/-!
# PR-SV-10 round 7: the integer-cutoff input on the source model's fine field

`s10f_stdCappedInput_of_int` reduces `S11StdCappedInput p` to SV-10.14 for the pinned field at
integer cutoffs on two fixed annuli (`S10IntPinnedMenu`). This file moves that input to §8's own
object, the source model's fine field below `1` at integer cutoffs, in the pinned units `a_{2^{-N}}`
(`S10IntFineMenu`).

The source model couples the pinned field (law `normLGFLaw`) and the fine field. Their
mollifications differ on `|·|_∞ ≤ R` by at most one cutoff-free random variable `Z_R`
(`s10m_fine_pinned_closeR`). The fine-to-pinned direction needs events that are measurable sets of
distributions. These are SV-10.14's test events (`S10BTestEvent`, rational polygons). The fine core
certifies the pinned test event (`s10b_testEvent_of_core`), and the test event rebuilds a pinned
core (`s10b_arms_of_testEvent`, `s10b_exists_core_of_pairwise`), as in `i07c_cappedMenu_transfer`,
here with integer cutoffs and the same normalizer on both sides.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

variable (p : Parameters)

/-- The correction level on the box `|·|_∞ ≤ R + R_ρ`. -/
def s10mZR (R Rρ : ℝ) (ω : SrcΩ) : ℝ :=
  ConformalDimension.Field.supAbs (HigherDimLFPP.DGZ.cbox 0 (R + Rρ)) (srcCorrAt p.d stdUnit ω)

theorem s10m_measurable_ZR (R Rρ : ℝ) : Measurable (s10mZR p R Rρ) :=
  (ConformalDimension.Field.measurable_supAbs (HigherDimLQGMetric.DGZ.isCompact_cbox _ _)).comp
    (s10m_measurable_corr p)

/-- The fine field is uniformly close to the pinned field on `|·|_∞ ≤ R`, at every real cutoff. -/
theorem s10m_fine_pinned_closeR {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0)
    (t : ℝ) (ω : SrcΩ) {R : ℝ} (x : Space p.d) (hx : ∀ i, |x i| ≤ R) :
    |i07cField p t (srcFineAt p.d stdUnit ω) x - i07cField p t (srcField p.d ω) x| ≤
      s10mZR p R Rρ ω := by
  have hε : (i07cScale t).1 ≤ 1 := by
    show (dyadicScale (Real.toNNReal t)).1 ≤ 1
    simp only [dyadicScale]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hdec : i07cField p t (srcFineAt p.d stdUnit ω) x =
      i07cField p t (srcField p.d ω) x +
        mollify p.ρ (i07cScale t) (HigherDimLQGMetric.ofCont (-srcCorrAt p.d stdUnit ω)) x := by
    unfold i07cField
    rw [srcFineAt_eq_addFun p.d stdUnit ω, mollify_addFun]
  rw [hdec, add_sub_cancel_left]
  refine s10m_abs_mollify_ofCont_le p.ρ hRρ (i07cScale t) _ x fun y hy => ?_
  have hyK : y ∈ HigherDimLFPP.DGZ.cbox (0 : Space p.d) (R + Rρ) := by
    intro i
    have hxi := hx i
    have hyx : ‖y - x‖ ≤ Rρ := by
      rw [← dist_eq_norm]
      exact (mem_closedBall.mp hy).trans (mul_le_of_le_one_right hRρ0 hε)
    have hci : |y i - x i| ≤ ‖y - x‖ := by
      have := PiLp.norm_apply_le (p := 2) (y - x) i
      simpa using this
    show |y i - (0 : Space p.d) i| ≤ R + Rρ
    simp only [PiLp.zero_apply, sub_zero]
    calc |y i| = |(y i - x i) + x i| := by ring_nf
      _ ≤ |y i - x i| + |x i| := abs_add_le _ _
      _ ≤ R + Rρ := by linarith
  rw [ContinuousMap.neg_apply, abs_neg]
  exact ConformalDimension.Field.abs_le_supAbs (HigherDimLQGMetric.DGZ.isCompact_cbox _ _) _ hyK

/-- **SV-10.14 for the source model's fine field below `1` at integer cutoffs** on the annulus
`A`, in the pinned units `a_{2^{-N}}`. This is the form of §8's Proposition 8.2 (for
`X_N = mollify ρ 2^{-N} F`) with vertex witnesses, capped. -/
def S10IntFineMenu (A : Annulus p.d) : Prop :=
  ∀ ε pStar : ℝ, 0 < ε → 0 < pStar → pStar < 1 →
    ∃ (S : Finset (Space p.d)) (N₀ : ℕ) (T a : ℝ), (↑S : Set (Space p.d)) ⊆ annularBuffer A ∧
      0 < T ∧ 0 < a ∧ ∀ N : ℕ, N₀ ≤ N → ∃ G : Set SrcΩ, MeasurableSet G ∧
        ENNReal.ofReal (1 - 3 * pStar / 4) ≤ srcP G ∧
        ∀ ω ∈ G, ∃ Gc : S10BFieldCore p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω))
            (annularBuffer A),
          (∀ v ∈ Gc.eligible, Gc.vertex v ∈ S) ∧
          Gc.mass ≤ ENNReal.ofReal (T * i07cNormalizer p N) ∧
          (∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ENNReal.ofReal (a * i07cNormalizer p N) ≤
              weightedLength p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω)) P) ∧
          ∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ∃ v ∈ Gc.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω))
                  (annularBuffer A) (P s) (Gc.vertex v) ≤
                ENNReal.ofReal ε * weightedLength p.ξ.1 (i07cField p N (srcFineAt p.d stdUnit ω)) P

/-- **The integer-cutoff menu moves from the fine field to the pinned field** (centred annuli). -/
theorem s10f_intPinned_of_intFine (A : Annulus p.d) (hc : A.center = 0)
    (hfine : S10IntFineMenu p A) : S10IntPinnedMenu p A := by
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
  obtain ⟨S, N₀, T, a₀, hSV, hT, ha₀, hG⟩ :=
    hfine (ε / (4 * c ^ 2)) (pStar / 2) (by positivity) (by positivity) (by linarith)
  obtain ⟨Din, hDinc, hDinB, hDin⟩ := s10b_exists_countable_dense (i07cInner A)
  obtain ⟨Dout, hDoutc, hDoutB, hDout⟩ := s10b_exists_countable_dense (i07cOuter A)
  set T₁ : ℝ := c * T with hT₁
  set a₁ : ℝ := a₀ / c with ha₁
  refine ⟨S, N₀, ((S.card : ℝ) ^ 2 + 1) * (2 * T₁), a₁, hSV, by positivity, by positivity,
    fun N hN => ?_⟩
  set at' : ℝ := i07cNormalizer p N with hat'
  have hat'pos : 0 < at' := (i01_holds p).1 _
  -- the pinned test event
  set B : Set (Distribution p.d) :=
    {g | S10BTestEvent p.ξ.1 (i07cField p N g) (annularBuffer A) Din Dout S (T₁ * at')
      (a₁ * at') (ε / 2)} with hBdef
  have hBm : MeasurableSet B :=
    s10b_measurableSet_testEvent _ p.ξ.1 (fun g => i07cField p N g)
      (fun g => continuous_mollify p.ρ (i07cScale N) g) hV
      (fun z _ => (measurable_mollify p.ρ (i07cScale N)).comp
        (measurable_id.prodMk measurable_const)) hDinc hDoutc S _ _ _
  obtain ⟨Gt, hGtm, hGtP, hGt⟩ := hG N hN
  have hsub : Gt ∩ {ω | s10mZR p R Rρ ω ≤ M} ⊆ srcField p.d ⁻¹' B := by
    rintro ω ⟨hωG, hωZ⟩
    simp only [mem_ofPred_eq] at hωZ
    obtain ⟨Gc, hGS, hmass, hcross, hatt⟩ := hGt ω hωG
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
      (T₁ * at') (a₁ * at') (ε / 2)
    refine s10b_testEvent_of_core (continuous_mollify p.ρ (i07cScale N) (srcField p.d ω)) hV
      hDinB hDoutB hdisj (ε₁ := ε / 4) (by positivity) (by linarith)
      (i07cCoreTransfer Gc _ hle) hGS ?_ ?_ ?_
    · -- mass
      refine (le_of_eq (i07cCoreTransfer_mass _ _ _)).trans ?_
      refine (by gcongr : _ ≤ ENNReal.ofReal c * ENNReal.ofReal (T * at')).trans ?_
      rw [← ENNReal.ofReal_mul hcpos.le, hT₁, mul_assoc]
    · -- crossing
      intro Q hQ
      have h1 := (hcross Q hQ).trans (hle' Q hQ.2.1)
      have h2 : ENNReal.ofReal (a₀ * at') / ENNReal.ofReal c ≤
          weightedLength p.ξ.1 (i07cField p N (srcField p.d ω)) Q :=
        ENNReal.div_le_of_le_mul' h1
      refine le_trans (le_of_eq ?_) h2
      rw [← ENNReal.ofReal_div_of_pos hcpos, ha₁]
      congr 1
      ring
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
    refine ⟨Gc, fun v hv => hS'S (hGcS' v hv), ?_, hcrossA, ?_⟩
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

/-- **`S11StdCappedInput p` from SV-10.14 for the source model's fine field at integer
cutoffs** on the two fixed annuli `(71/25, 3)` and `(4, 17/4)`, in pinned units. -/
theorem s10f_stdCappedInput_of_intFine (est : UniformEstimates p)
    (hfine : ∀ b : Bool, S10IntFineMenu p (s10fA p.d b)) : S11StdCappedInput p :=
  s10f_stdCappedInput_of_int p est fun b => s10f_intPinned_of_intFine p _ rfl (hfine b)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s10m_fine_pinned_closeR
#print axioms PositiveQMetric.S11.s10f_intPinned_of_intFine
#print axioms PositiveQMetric.S11.s10f_stdCappedInput_of_intFine
