import PositiveQMetric.S18.T18PDc3aShell
import PositiveQMetric.S18.T18SpanDiscountedArm
import PositiveQMetric.S12.T12LSMain

/-!
# O10-ShellLoc: good-shell density at radius `R` with local-buffer shells (field 4, QAUDIT-9 §I10 O10)

Target `t18pdc3a_shellDensityL_R` (QAUDIT-9 §I10, obligation O10, exact statement): D3a-Shell's
`t18pdc3a_shellDensity_R` (`S18/T18PDc3aShell.lean`) for the **local-buffer** shell event
`t18sdShellGood` (`S18/T18SpanDiscountedArm.lean`) that §I6's `t18ExShellL` uses: every pair of
crossing arms of the nested shell `cbox w (r₀ b^{-k}) ⊂ obox w (b r₀ b^{-k})` has a connector in
`K_{0,R}` **and** in the buffer `r₀ b^{-k}/λ ≤ |· − w|_∞ ≤ λ b r₀ b^{-k}`. Proved from `0 < Q p`
alone, with `λ = 1` (and hence every `λ ≥ 1`, `t18o10_shellDensityL_R_lam`).

Route: D3a-Shell's three steps, each re-run keeping the connector's location.
1. **Producer with the local connector** (`T12LS.t18o10_allArm_of_codeGoodL`):
   `T12LS.t12ls_allArm_of_codeGood` with its last line kept — the connector it builds lies in the
   working set `W = stdWork q m` (`exists_constrained_curve_lt D W`); the landed theorem forgets this
   (`⟨mem_univ _, hWK (hγW hx)⟩`). At a site `(z, 64^j)`, `W ⊆ {7/4·64^j ≤ |· − z|_∞ ≤ 49/4·64^j}`
   (`T12LS.t18o10_work_buffer`), so Lemma 12.9's local form holds with that buffer
   (`T12LS.t18o10_localShellL_holds`; the failure event, its locality and its probability are those
   of `T12LS.t12ls_localShell_of_std`, unchanged).
2. **All points at radius one** (`S15.t18o10_uniformShellDensityL_of_local`): the proof of
   `S15.i11UniformShellDensity_of_local` (E-24's Lemma 2.9), with the recentring
   `z → x`, `|x − z|_∞ < 64^j/2`, also moving the buffer:
   `{7/4 r ≤ |· − z| ≤ 49/4 r} ⊆ {r ≤ |· − x| ≤ 64 r}` (`S15.t18o10_buffer_near`) — `λ = 1`.
3. **Radius `R`** (`t18o10_shellDensityL_R_strong`): D3a-Shell's Proposition 13.11 step verbatim;
   the buffer is carried by the dilation (`t18o10_allArmL_of_unit`, via D3a-Shell's
   `t18pdc3aSh_allArm_transport`), exactly as the hole and the outer box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

/-! ## 1. Lemma 12.9's producer, keeping its local connector -/

namespace PositiveQMetric.T12LS

open Assembly Interfaces S11 HigherDimLQGMetric

/-- **`CodeGood` gives the all-arm property with the connector in the working set `W`**
(`t12ls_allArm_of_codeGood` with buffer `W` in place of `univ`; same proof, last line kept). -/
theorem t18o10_allArm_of_codeGoodL {d : ℕ} (D : ExtMetric (Space d))
    {W hole outer K : Set (Space d)} {I O : RationalCube d} {C : ℝ≥0} (hC : 0 < C)
    (hIO : closure I.openSet ⊆ O.openSet) (hband : S11.B_band I O ⊆ W) (hWK : W ⊆ K)
    (hhole : hole ⊆ I.openSet) (houter : O.openSet ⊆ outer)
    (hG : CodeGood (fun u v => D (u, v)) W W I O C) :
    S15.AllArmAnnulus D hole outer W K (2 * (C : ℝ)) := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf _ _ hPa hPb hQa hQb
  obtain ⟨s, t, has, hst, htb, hParm⟩ := S11.B_extract_arm D hP hPc hPf I O hIO
    (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1) (hhole hPa) (fun h => hPb (houter h))
  obtain ⟨s', t', hcs, hst', hte, hQarm⟩ := S11.B_extract_arm D hQ hQc hQf I O hIO
    (left_mem_Icc.2 hQ.1) (right_mem_Icc.2 hQ.1) (hhole hQa) (fun h => hQb (houter h))
  have hPc' : ContinuousOn P (Icc s t) := hPc.mono (Icc_subset_Icc has htb)
  have hQc' : ContinuousOn Q (Icc s' t') := hQc.mono (Icc_subset_Icc hcs hte)
  obtain ⟨hPcode, hPlen⟩ := t12ls_codeArm_affCode D hband hPc' hst hParm
  obtain ⟨hQcode, hQlen⟩ := t12ls_codeArm_affCode D hband hQc' hst' hQarm
  have hpos : 0 < D.len P a b := by
    refine lt_of_lt_of_le ?_ (D.le_len P hP.1)
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [D.eq_zero_iff] at h0
    exact hPb (houter (h0 ▸ hIO (subset_closure (hhole hPa))))
  set S := D.len P a b + D.len Q c e with hS
  have hS0 : S ≠ 0 := (pos_iff_ne_zero.1 (lt_of_lt_of_le hpos le_self_add))
  have hStop : S ≠ ∞ := (ENNReal.add_lt_top.2 ⟨hPf, hQf⟩).ne
  have hcode_le : lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hPc' hst) +
      lenC (gIn (fun u v => D (u, v)) W) (affCode Q s' t' hQc' hst') ≤ S :=
    add_le_add (hPlen.trans (curveLength_mono _ has htb))
      (hQlen.trans (curveLength_mono _ hcs hte))
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCS : (C : ℝ≥0∞) * S < 2 * (C : ℝ≥0∞) * S := by
    rw [two_mul, add_mul]
    exact ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.coe_ne_top hStop)
      (mul_ne_zero hC0 hS0)
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between
    ((by gcongr : (C : ℝ≥0∞) * (lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hPc' hst) +
      lenC (gIn (fun u v => D (u, v)) W) (affCode Q s' t' hQc' hst')) ≤ (C : ℝ≥0∞) * S).trans_lt
        hCS)
  have hnot : ¬ ∀ u v : Icc (0 : ℝ) 1, t₀ < gIn (fun u v => D (u, v)) W
      (affCode P s t hPc' hst u) (affCode Q s' t' hQc' hst' v) := fun hall =>
    hG _ _ ⟨hPcode, hQcode, t₀, ht₀, hall⟩
  simp only [not_forall, not_lt] at hnot
  obtain ⟨u, v, huv⟩ := hnot
  have hσ := t12ls_aff_mem hst u
  have hσ' := t12ls_aff_mem hst' v
  have hPW : P (s + (t - s) * (u : ℝ)) ∈ W := hband (hParm.2.2.1 hσ)
  have hQW : Q (s' + (t' - s') * (v : ℝ)) ∈ W := hband (hQarm.2.2.1 hσ')
  have hB : D.internal W (⟨_, hPW⟩, ⟨_, hQW⟩) < ENNReal.ofReal (2 * (C : ℝ)) * S := by
    have e : ENNReal.ofReal (2 * (C : ℝ)) = 2 * (C : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    rw [e]
    refine lt_of_le_of_lt ?_ ht₀'
    refine le_trans (le_of_eq ?_) huv
    rw [affCode_apply, affCode_apply, t12ls_gIn_eq]
    rfl
  obtain ⟨γ, e₁, f₁, hγ, hγW, hγ1, hγ2, hγlen⟩ := exists_constrained_curve_lt D W _ hB
  exact ⟨_, Icc_subset_Icc has htb hσ, _, Icc_subset_Icc hcs hte hσ', γ, e₁, f₁, hγ,
    fun x hx => ⟨hγW hx, hWK (hγW hx)⟩, hγ1, hγ2, hγlen.le⟩

/-- The working set of a site lies in the cubical band `7/4 r ≤ |· − z|_∞ ≤ 49/4 r`. -/
theorem t18o10_work_buffer {d : ℕ} {z : Space d} {r : ℝ} {q : Fin d → ℚ} {m : ℕ} (hr : 0 < r)
    (hq : ∀ i, |ratPt q i - z i| < r / 4) (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    stdWork q m ⊆ {v | 7 / 4 * r ≤ cubicalRadius (v - z) ∧ cubicalRadius (v - z) ≤ 49 / 4 * r} := by
  rw [stdWork_eq, hm]
  rintro x ⟨hx, hx'⟩
  refine ⟨?_, ?_⟩
  · simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hx'
    obtain ⟨i, hi⟩ := hx'
    have h2 := hq i
    have h3 := abs_sub_le (x i) (z i) (ratPt q i)
    have h4 : |z i - ratPt q i| = |ratPt q i - z i| := abs_sub_comm _ _
    have h5 := abs_apply_le_cubicalRadius (x - z) i
    simp only [PiLp.sub_apply] at h5
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 := hx i
    have h2 := hq i
    have h3 := abs_sub_le (x i) (ratPt q i) (z i)
    rw [Real.norm_eq_abs]
    simp only [PiLp.sub_apply]
    linarith

/-- The local site shell of Lemma 12.9 with its buffer: the all-arm property of
`cbox z (2·64^j) ⊂ obox z (32·64^j)` with connectors in `K_{0,1}` **and** in the band
`7/4·64^j ≤ |· − z|_∞ ≤ 49/4·64^j` (`S15.zShell` with buffer `univ` is the landed form). -/
def t18o10ZShellL {d : ℕ} (A : ExtMetric (Space d)) (C : ℝ) (z : Space d) (j : ℤ) : Prop :=
  S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox z (2 * (64 : ℝ) ^ j))
    (HigherDimLFPP.DGZ.obox z (32 * (64 : ℝ) ^ j))
    {v | 7 / 4 * (64 : ℝ) ^ j ≤ cubicalRadius (v - z) ∧
      cubicalRadius (v - z) ≤ 49 / 4 * (64 : ℝ) ^ j}
    (cappedConstraint (0 : Space d) 1) C

/-- **Lemma 12.9, local form, with the local buffer** (`S15.I11LocalShellInput` with
`t18o10ZShellL` in place of `S15.zShell`, and `0 < C`). -/
def T18O10LocalShellInputL (p : Parameters) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
    ∀ (z : Space p.d) (j : ℤ), S15.shellSite z j →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → t18o10ZShellL (i11Metric E' h) C z j

/-- `t12ls_localShell_of_std` with the local connector: same failure event, same locality, same
probability; only the last step keeps the buffer. -/
theorem t18o10_localShellL_of_std (p : Parameters) (H : XferS11InputsA p) {γ : Scale}
    (hstd : S11StdProp112Fine p γ) : T18O10LocalShellInputL p := by
  intro qq hqq
  obtain ⟨C₀, s₁, hs₁, hsmall⟩ := t12ls_std_actual_small p hstd qq hqq
  set C : ℝ≥0 := max C₀ 1 with hCdef
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * (C : ℝ), by positivity, fun E hcan hPS z j hsite => ?_⟩
  obtain ⟨hz1, hz2, hj⟩ := hsite
  set r : ℝ := (64 : ℝ) ^ j with hrdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨m, hm⟩ := t12ls_exists_level (t12ls_j_le j hj)
  obtain ⟨q, hq⟩ := t12ls_exists_rat z hr
  set J : TopologicalSpace.Opens (Space p.d) :=
    ⟨ann z ((1 : ℝ) * r) ((64 * (Real.sqrt p.d + 1)) * r), isOpen_ann _ _ _⟩ with hJ
  have hWJ : stdWork q m ⊆ (J : Set (Space p.d)) := t12ls_work_ann hr hq hm
  obtain ⟨F, hFm, hFeq⟩ := t12ls_local p E hPS J z (ρ := 3 / 2 * r) (by positivity)
    (t12ls_sphere_ann hr) (stdWork_compact q m) hWJ (dcube q m aI) (dcube q m aO) C
  refine ⟨Fᶜ, hFm.compl, ?_, ?_⟩
  · rw [← measure_congr hFeq.compl]
    exact t12ls_prob p H hcan q m hs₁ hqq.le (fun ε hε => hsmall ε m q hε) (dcube q m aI)
      (dcube q m aO) (dcube_closure_subset q m (by norm_num [aI, stdA0]))
      (dcube_closure_subset q m (by norm_num [aO, stdB0])) (le_max_left _ _)
  · filter_upwards [hFeq] with h hh hnot
    have hgood : CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        (dcube q m aI) (dcube q m aO) C := by
      have : h ∈ F := not_not.1 hnot
      rw [← hh] at this
      exact this
    have hA := t18o10_allArm_of_codeGoodL _ hC0
      (dcube_closure_subset q m (by norm_num [aI, aO])) (t12ls_band_subset_work q m)
      (t12ls_work_capped hr (hrdef ▸ hj) hz1 hz2 hq hm) (t12ls_hole hr hq hm)
      (t12ls_outer hr hq hm) hgood
    exact S15.AllArmAnnulus.mono hA subset_rfl subset_rfl (t18o10_work_buffer hr hq hm)

/-- **Lemma 12.9, local form with the local buffer, from `0 < Q p` alone** (the inputs of
D3a-Shell's `t18pdc3aSh_unitShellDensity`: `s09_xferS11InputsA_holds`, `t08vu_stdCappedInput`,
`s09_uniformEstimates_holds`). -/
theorem t18o10_localShellL_holds (p : Parameters) (hQ : 0 < Q p) : T18O10LocalShellInputL p := by
  have hs : S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  obtain ⟨γ, hγ⟩ := hs.stdT
  exact t18o10_localShellL_of_std p (S01.s09_xferS11InputsA_holds p hQ hs) hγ.toStd

end PositiveQMetric.T12LS

/-! ## 2. All points at radius one, with the local buffer -/

namespace PositiveQMetric.S15

open Assembly Interfaces

variable {d : ℕ}

/-- Recentring the buffer: for `|x − z|_∞ < r/2`, the site band `7/4 r ≤ |· − z| ≤ 49/4 r` lies in
the band `r ≤ |· − x| ≤ 64 r` of the shell `cbox x r ⊂ obox x (64 r)` (written with `λ = 1`). -/
theorem t18o10_buffer_near {x z : Space d} {r : ℝ} (hr : 0 < r)
    (hxz : cubicalRadius (x - z) < r / 2) :
    {v | 7 / 4 * r ≤ cubicalRadius (v - z) ∧ cubicalRadius (v - z) ≤ 49 / 4 * r} ⊆
      {v | r / 1 ≤ cubicalRadius (v - x) ∧ cubicalRadius (v - x) ≤ 1 * (64 * r)} := by
  rintro v ⟨h1, h2⟩
  have t1 := cubicalRadius_sub_le v x z
  have t2 := cubicalRadius_sub_le v z x
  have t3 := cubicalRadius_sub_comm z x
  refine ⟨?_, ?_⟩ <;> linarith

open Classical in
/-- **The all-point local-buffer shell density at radius one**: `S15.I11UniformShellDensityInput`
with `t18sdShellGood … (cappedConstraint 0 1) C b R₀ 1` in place of `shellGood` (buffer `univ`),
and `0 < C`. -/
def T18O10UniformShellDensityInputL (p : Parameters) : Prop :=
  ∃ C b R₀ θ : ℝ, 0 < C ∧ 1 < b ∧ 0 < R₀ ∧ b * R₀ ≤ 1 / 2 ∧ 0 < θ ∧
    ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ E' : Rule p, Canonical p E' →
      PreStrong p E' →
        i11Law p {h | ¬ ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) →
          cubicalRadius (x - 0) ≤ 2 →
            θ * N ≤ ((Finset.range N).filter fun k =>
              t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) 1) C b R₀ 1 x
                k).card} ≤ ENNReal.ofReal (q / 8)

open Classical in
/-- **The all-point local-buffer shell density from the local Lemma 12.9 with buffer** (the proof
of `i11UniformShellDensity_of_local`, E-24's Lemma 2.9, with the buffer recentred by
`t18o10_buffer_near`). -/
theorem t18o10_uniformShellDensityL_of_local {p : Parameters}
    (hL : T12LS.T18O10LocalShellInputL p) : T18O10UniformShellDensityInputL p := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hd : 1 ≤ p.d := by omega
  have hs0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have hab : (1 : ℝ) < 64 * (Real.sqrt p.d + 1) := by nlinarith
  obtain ⟨q₀, hq₀, -, Cc, hCc, hconc⟩ := e24_dense_label_concentration hd one_pos hab
  obtain ⟨C, hC, hloc⟩ := hL q₀ hq₀
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  refine ⟨C, 64, 1 / 4096, 1 / 8, hC, by norm_num, by norm_num, by norm_num, by norm_num,
    fun q hq => ?_⟩
  refine ⟨max 4 ⌈2 * Real.log (8 * Cc / q)⌉₊, fun N hN E' hE' hE'pre => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNlog : 2 * Real.log (8 * Cc / q) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  set m : ℕ := (N + 1) / 2 with hm
  have hm2 : 2 ≤ m := by omega
  have h2m : 2 * m ≤ N + 1 := by omega
  have hNm : N ≤ 2 * m := by omega
  have h64 : (1 : ℝ) < 64 := by norm_num
  set ε : ℝ := (64 : ℝ) ^ (-(m : ℤ)) with hε
  have hεpos : 0 < ε := zpow_pos (by norm_num) _
  have hε64 : ε < 1 / 64 := by
    rw [hε, show (1 / 64 : ℝ) = (64 : ℝ) ^ (-(1 : ℤ)) by rw [zpow_neg, zpow_one]; norm_num]
    exact zpow_lt_zpow_right₀ h64 (by omega)
  have hWeq : HigherDimLQGMetric.scaleWin ε 1 = Icc (-(2 * (m : ℤ))) (-(m : ℤ)) := by
    ext j
    simp only [HigherDimLQGMetric.scaleWin, mem_Icc, mul_one, mem_ofPred_eq]
    have hε2 : ε ^ 2 = (64 : ℝ) ^ (-(2 * (m : ℤ))) := by
      rw [hε, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [hε2, hε, zpow_le_zpow_iff_right₀ h64, zpow_le_zpow_iff_right₀ h64]
  have hWcard : ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) = m + 1 := by
    rw [hWeq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    have : (-(m : ℤ) + 1 - -(2 * (m : ℤ))).toNat = m + 1 := by omega
    rw [this]
    push_cast
    ring
  -- the local failure events
  have hex : ∀ z j, shellSite z j → ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
      i11Law p F ≤ ENNReal.ofReal q₀ ∧
      ∀ᵐ h ∂(i11Law p), h ∉ F → T12LS.t18o10ZShellL (i11Metric E' h) C z j :=
    fun z j hg => hloc E' hE' hE'pre z j hg
  choose! F hFm hFP hFae using hex
  set bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {h | shellSite z j ∧ (h ∈ F z j ∨ ¬ T12LS.t18o10ZShellL (i11Metric E' h) C z j)} with hbad
  have hbadloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z (1 * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] E ∧ bad z j =ᵐ[i11Law p] E := by
    intro z j
    by_cases hg : shellSite z j
    · refine ⟨F z j, hFm z j hg, ?_⟩
      filter_upwards [hFae z j hg] with h hh
      show (h ∈ bad z j) = (h ∈ F z j)
      apply propext
      constructor
      · rintro ⟨-, hF | hns⟩
        · exact hF
        · by_contra hnF
          exact hns (hh hnF)
      · intro hF
        exact ⟨hg, Or.inl hF⟩
    · refine ⟨∅, MeasurableSpace.measurableSet_empty _, Filter.Eventually.of_forall fun h => ?_⟩
      show (h ∈ bad z j) = (h ∈ (∅ : Set (Distribution p.d)))
      apply propext
      exact ⟨fun hb => (hg hb.1).elim, fun hb => hb.elim⟩
  have hmarg : ∀ z, ∀ j ∈ HigherDimLQGMetric.scaleWin ε 1,
      i11Law p (bad z j) ≤ ENNReal.ofReal q₀ := by
    intro z j _
    by_cases hg : shellSite z j
    · have hnull : i11Law p {h | ¬ (h ∉ F z j → T12LS.t18o10ZShellL (i11Metric E' h) C z j)} =
          0 := ae_iff.mp (hFae z j hg)
      calc i11Law p (bad z j)
          ≤ i11Law p (F z j ∪
              {h | ¬ (h ∉ F z j → T12LS.t18o10ZShellL (i11Metric E' h) C z j)}) := by
            refine measure_mono fun h hb => ?_
            rcases hb.2 with hF | hns
            · exact Or.inl hF
            · by_cases hF : h ∈ F z j
              · exact Or.inl hF
              · exact Or.inr fun himp => hns (himp hF)
        _ ≤ _ := measure_union_le _ _
        _ = i11Law p (F z j) := by rw [hnull, add_zero]
        _ ≤ _ := hFP z j hg
    · calc i11Law p (bad z j) ≤ i11Law p ∅ := measure_mono fun h hb => (hg hb.1).elim
        _ = 0 := measure_empty
        _ ≤ _ := bot_le
  have hJ4 : (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) <
      ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) := by
    rw [hWcard]; have : (0 : ℝ) < m + 1 := by positivity
    linarith
  have hmain := hconc (i11Law p) id hh bad hbadloc 1 one_pos ε hεpos hε64
    (HigherDimLQGMetric.scaleWin ε 1) subset_rfl hJ4 hmarg
  refine (measure_mono ?_).trans (hmain.trans ?_)
  · intro h hT
    show ¬ _
    intro hall
    apply hT
    intro x hx1 hx2
    have hxK : x ∈ cappedConstraint (0 : Space p.d) 1 := ⟨by linarith, by linarith⟩
    have hJ := hall x hxK
    have hinj : {j ∈ HigherDimLQGMetric.scaleWin ε 1 | ∃ z : Space p.d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ h ∉ bad z j}.ncard ≤
        ((Finset.range N).filter fun k => t18sdShellGood (i11Metric E' h)
          (cappedConstraint (0 : Space p.d) 1) C 64 (1 / 4096) 1 x k).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun j => (-j - 2).toNat) ?_ ?_ (Finset.finite_toSet _)
      · intro j hj
        obtain ⟨hjW, z, hz, hzb⟩ := hj
        rw [hWeq] at hjW
        obtain ⟨hj1, hj2⟩ := hjW
        have hj2' : j ≤ -2 := by omega
        have h64j : (64 : ℝ) ^ j ≤ 1 / 4096 := by
          calc (64 : ℝ) ^ j ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj2'
            _ = 1 / 4096 := by norm_num
        have hz0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
        have hzsite : shellSite z j := by
          have t1 := cubicalRadius_sub_le x z 0
          have t2 := cubicalRadius_sub_le z x 0
          have t3 := cubicalRadius_sub_comm z x
          refine ⟨by linarith, by linarith, by linarith⟩
        have hAz : T12LS.t18o10ZShellL (i11Metric E' h) C z j := by
          by_contra hns
          exact hzb ⟨hzsite, Or.inr hns⟩
        simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
        refine ⟨by omega, ?_⟩
        unfold t18sdShellGood
        rw [sixtyfour_zpow_toNat hj2']
        exact decide_eq_true (AllArmAnnulus.mono hAz (cbox_subset_cbox_of_near hz)
          (obox_subset_obox_of_near hz) (t18o10_buffer_near hz0 hz))
      · intro j₁ hj₁ j₂ hj₂ heq
        have hw1 := hj₁.1
        have hw2 := hj₂.1
        rw [hWeq] at hw1 hw2
        obtain ⟨-, b1⟩ := hw1
        obtain ⟨-, b2⟩ := hw2
        have e1 : (((-j₁ - 2).toNat : ℕ) : ℤ) = -j₁ - 2 := Int.toNat_of_nonneg (by omega)
        have e2 : (((-j₂ - 2).toNat : ℕ) : ℤ) = -j₂ - 2 := Int.toNat_of_nonneg (by omega)
        simp only at heq
        rw [heq] at e1
        omega
    have hJr : ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) ≤
        2 * ({j ∈ HigherDimLQGMetric.scaleWin ε 1 | ∃ z : Space p.d,
          cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ h ∉ bad z j}.ncard : ℝ) := by
      exact_mod_cast hJ
    have hinjr : ({j ∈ HigherDimLQGMetric.scaleWin ε 1 | ∃ z : Space p.d,
          cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ h ∉ bad z j}.ncard : ℝ) ≤
        (((Finset.range N).filter fun k => t18sdShellGood (i11Metric E' h)
          (cappedConstraint (0 : Space p.d) 1) C 64 (1 / 4096) 1 x k).card : ℝ) := by
      exact_mod_cast hinj
    rw [hWcard] at hJr
    have hNr : (N : ℝ) ≤ 2 * m := by exact_mod_cast hNm
    linarith
  · apply ENNReal.ofReal_le_ofReal
    rw [hWcard]
    have hNr : (N : ℝ) ≤ 2 * m := by exact_mod_cast hNm
    have hlogle : Real.log (8 * Cc / q) ≤ (m : ℝ) + 1 := by linarith
    have hpos : 0 < 8 * Cc / q := by positivity
    calc Cc * Real.exp (-((m : ℝ) + 1)) ≤ Cc * Real.exp (-Real.log (8 * Cc / q)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCc.le
      _ = q / 8 := by
          rw [Real.exp_neg, Real.exp_log hpos]
          field_simp

/-- **The all-point local-buffer shell density at radius one from `0 < Q p` alone.** -/
theorem t18o10_unitShellDensityL (p : Parameters) (hQ : 0 < Q p) :
    T18O10UniformShellDensityInputL p :=
  t18o10_uniformShellDensityL_of_local (T12LS.t18o10_localShellL_holds p hQ)

end PositiveQMetric.S15

/-! ## 3. Radius `R`: D3a-Shell's Proposition 13.11 step, carrying the buffer -/

namespace PositiveQMetric

open Assembly Interfaces

/-- **A local good radius-one shell gives a local good radius-`R` shell.** If
`A(x, y) = κ · B(x/R, y/R)` (`κ > 0`), the all-arm property of `cbox (w/R) ρ ⊂ obox (w/R) (bρ)`
with connectors in `K_{0,1}` and in the buffer `ρ/λ ≤ |· − w/R|_∞ ≤ λ b ρ` gives the all-arm
property of `cbox w (ρR) ⊂ obox w (bρR)` for `A` with connectors in `K_{0,R}` and in the buffer
`ρR/λ ≤ |· − w|_∞ ≤ λ b ρ R` (`t18pdc3aSh_allArm_of_unit` with the buffer). -/
theorem t18o10_allArmL_of_unit {d : ℕ} (A B : ExtMetric (Space d)) (r : Scale)
    {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (r.1⁻¹ • x, r.1⁻¹ • y))
    {C b ρ lam : ℝ} (w : Space d)
    (h : S15.AllArmAnnulus B (HigherDimLFPP.DGZ.cbox (r.1⁻¹ • w) ρ)
      (HigherDimLFPP.DGZ.obox (r.1⁻¹ • w) (b * ρ))
      {v | ρ / lam ≤ cubicalRadius (v - r.1⁻¹ • w) ∧
        cubicalRadius (v - r.1⁻¹ • w) ≤ lam * (b * ρ)}
      (cappedConstraint (0 : Space d) 1) C) :
    S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox w (ρ * r.1))
      (HigherDimLFPP.DGZ.obox w (b * (ρ * r.1)))
      {v | ρ * r.1 / lam ≤ cubicalRadius (v - w) ∧
        cubicalRadius (v - w) ≤ lam * (b * (ρ * r.1))}
      (cappedConstraint (0 : Space d) r.1) C := by
  set ψ := (t21r4Dil r (0 : Space d)).symm with hψ
  have hψa : ∀ x, ψ x = r.1⁻¹ • x := t18pdc3aSh_dil_symm_apply r
  have hr := r.2
  have hri : 0 < r.1⁻¹ := inv_pos.mpr hr
  have hcoord : ∀ x y : Space d, ∀ i, (ψ x) i - (ψ y) i = r.1⁻¹ * (x i - y i) := by
    intro x y i
    rw [hψa, hψa]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  refine t18pdc3aSh_allArm_transport A B ψ hκ (fun x y => by rw [hAB, hψa, hψa]) ?_ ?_ ?_ ?_ h
  · intro x hx i
    rw [← hψa w, hcoord, abs_mul, abs_of_pos hri]
    have := hx i
    calc r.1⁻¹ * |x i - w i| ≤ r.1⁻¹ * (ρ * r.1) := mul_le_mul_of_nonneg_left this hri.le
      _ = ρ := by field_simp
  · intro x hx i
    have h1 := hx i
    rw [← hψa w, hcoord, abs_mul, abs_of_pos hri] at h1
    have h2 : |x i - w i| < r.1 * (b * ρ) := by
      have := mul_lt_mul_of_pos_left h1 hr
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    calc |x i - w i| < r.1 * (b * ρ) := h2
      _ = b * (ρ * r.1) := by ring
  · intro x hx
    have e : cubicalRadius (ψ x - r.1⁻¹ • w) = cubicalRadius (x - w) / r.1 := by
      rw [hψa, ← smul_sub, t18pdc3aSh_cubicalRadius_smul, abs_of_pos hri, inv_mul_eq_div]
    obtain ⟨h1, h2⟩ := hx
    rw [e, le_div_iff₀ hr] at h1
    rw [e, div_le_iff₀ hr] at h2
    constructor
    · calc ρ * r.1 / lam = ρ / lam * r.1 := by ring
        _ ≤ cubicalRadius (x - w) := h1
    · calc cubicalRadius (x - w) ≤ lam * (b * ρ) * r.1 := h2
        _ = lam * (b * (ρ * r.1)) := by ring
  · intro x
    have e : cubicalRadius (ψ x - 0) = cubicalRadius (x - 0) / r.1 := by
      rw [sub_zero, sub_zero, hψa, t18pdc3aSh_cubicalRadius_smul, abs_of_pos hri, inv_mul_eq_div]
    show (1 / 4 ≤ cubicalRadius (ψ x - 0) ∧ cubicalRadius (ψ x - 0) ≤ 4 * 1) ↔
      (r.1 / 4 ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ 4 * r.1)
    rw [e, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith

open Classical in
/-- The local shell indicator form: the `(k + k₀)`-th local radius-one shell about `w/R`
(radii `R₀ b^{-k-k₀}`) gives the `k`-th local radius-`R` shell with `r₀ = (R₀ / b^{k₀}) R`, same `λ`. -/
theorem t18o10_shellGoodL_of_unit {d : ℕ} (A B : ExtMetric (Space d)) (r : Scale)
    {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (r.1⁻¹ • x, r.1⁻¹ • y))
    {C b R₀ lam : ℝ} (hb : 0 < b) (k₀ : ℕ) (w : Space d) (k : ℕ)
    (h : t18sdShellGood B (cappedConstraint (0 : Space d) 1) C b R₀ lam (r.1⁻¹ • w) (k + k₀) =
      true) :
    t18sdShellGood A (cappedConstraint (0 : Space d) r.1) C b (R₀ / b ^ k₀ * r.1) lam w k =
      true := by
  have hrad : R₀ / b ^ k₀ * r.1 / b ^ k = R₀ / b ^ (k + k₀) * r.1 := by
    rw [pow_add]
    have h1 : b ^ k ≠ 0 := (pow_pos hb k).ne'
    have h2 : b ^ k₀ ≠ 0 := (pow_pos hb k₀).ne'
    field_simp
  unfold t18sdShellGood at h ⊢
  rw [hrad]
  exact decide_eq_true (t18o10_allArmL_of_unit A B r hκ hAB w (of_decide_eq_true h))

open Classical in
/-- A local good shell with buffer `λ` is a local good shell with any larger buffer `λ' ≥ λ > 0`. -/
theorem t18o10_shellGoodL_mono_lam {d : ℕ} {A : ExtMetric (Space d)} {K : Set (Space d)}
    {C b r₀ lam lam' : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀) (hlam : 0 < lam) (hll : lam ≤ lam')
    {w : Space d} {k : ℕ} (h : t18sdShellGood A K C b r₀ lam w k = true) :
    t18sdShellGood A K C b r₀ lam' w k = true := by
  unfold t18sdShellGood at h ⊢
  have hrk : 0 < r₀ / b ^ k := div_pos hr₀ (pow_pos hb k)
  refine decide_eq_true ((of_decide_eq_true h).mono subset_rfl subset_rfl ?_)
  rintro v ⟨h1, h2⟩
  refine ⟨le_trans ?_ h1, h2.trans ?_⟩
  · exact div_le_div_of_nonneg_left hrk.le hlam hll
  · have : 0 ≤ b * (r₀ / b ^ k) := by positivity
    exact mul_le_mul_of_nonneg_right hll this

open Classical in
/-- **O10, strong form** (`λ = 1`, `0 < C`, `k₀ = ⌈log_b 8⌉`, measure form): under `0 < Q p` there are
`C > 0`, `b > 1`, `r₁ > 0` with `b r₁ ≤ 1/16`, `θ > 0`, `k₀ = ⌈log_b 8⌉` such that for every `q > 0`
there is `N₀` with: for every depth `N ≥ N₀`, every canonical `PreStrong` rule `E'` and every
radius `R > 0`, the probability that some `w` with `R ≤ |w|_∞ ≤ 2R` has fewer than `⌈θ N⌉ − k₀`
local good shells among the first `N` nested shells
`t18sdShellGood (i11Metric E' h) K_{0,R} C b (r₁ R) 1 w` is at most `q`. -/
theorem t18o10_shellDensityL_R_strong (p : Parameters) (hQ : 0 < Q p) :
    ∃ C b r₁ θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 0 < θ ∧
      k₀ = ⌈Real.logb b 8⌉₊ ∧
      ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R : ℝ, 0 < R →
          i11Law p {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
              t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) 1 w k).card} ≤ ENNReal.ofReal q := by
  obtain ⟨C, b, R₀, θ, hC, hb, hR₀, hbR₀, hθ, hdens⟩ := S15.t18o10_unitShellDensityL p hQ
  have hb0 : 0 < b := by linarith
  set k₀ : ℕ := ⌈Real.logb b 8⌉₊ with hk₀
  have h8 : (8 : ℝ) ≤ b ^ k₀ := t18pdc3aSh_eight_le_pow hb
  have hbk : 0 < b ^ k₀ := pow_pos hb0 k₀
  refine ⟨C, b, R₀ / b ^ k₀, θ, k₀, hC, hb, div_pos hR₀ hbk, ?_, hθ, rfl, fun q hq => ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hbk]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hdens q hq
  refine ⟨N₀, fun N hN E' hE' hE'pre R hR => ?_⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  set r : Scale := ⟨R, hR⟩ with hr
  obtain ⟨hB, ε, Cpl, hCpl, hae⟩ := hE'
  -- Proposition 13.11's rescaled rule at scale `R`: canonical and `PreStrong`
  obtain ⟨φ₀, bR, hφ₀, hlim⟩ := S15.t13acm_exists_ratio_lim p est r hCpl.1
  set cR : Scale := ⟨bR.1⁻¹, inv_pos.mpr bR.2⟩ with hcR
  set F : Rule p := i12cAffineRule p E' r 0 cR with hF
  have hFcan : Canonical p F :=
    S15.t13acm_canonical_affine_lim p E' hB hE'pre hCpl hae r hφ₀ bR hlim 0
  have hFpre : PreStrong p F := i12c_preStrong_affine p E' hE'pre r 0 cR
  set T := i12cNormAffine (d := p.d) r 0 with hT
  -- the radius-one failure event of `F`
  set S : Set (Distribution p.d) := {g | ¬ ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) →
      cubicalRadius (x - 0) ≤ 2 → θ * N ≤ ((Finset.range N).filter fun k =>
        t18sdShellGood (i11Metric F g) (cappedConstraint (0 : Space p.d) 1) C b R₀ 1 x k).card}
    with hS
  have hSbound : i11Law p S ≤ ENNReal.ofReal (q / 8) := hN₀ N hN F hFcan hFpre
  -- the affine identity, almost surely
  set Gd : Set (Distribution p.d) := {h | ∀ u v : Space p.d,
      E' h (t21r4Dil r 0 u, t21r4Dil r 0 v) =
        ENNReal.ofReal (cR.1⁻¹ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) *
          F (T h) (u, v)} with hGd
  have hGdae : ∀ᵐ h ∂i11Law p, h ∈ Gd := S15.t13acm_affineRule_ae p E' hE'pre r 0 cR
  have hnull : i11Law p Gdᶜ = 0 := ae_iff.mp hGdae
  have hsub : {h : Distribution p.d | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w →
      cubicalRadius w ≤ 2 * R →
        ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
          t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
            (R₀ / b ^ k₀ * R) 1 w k).card} ⊆ T ⁻¹' S ∪ Gdᶜ := by
    intro h hh
    by_contra hcon
    rw [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hcon
    obtain ⟨hTS, hGh⟩ := hcon
    have hall : ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ 2 →
        θ * N ≤ ((Finset.range N).filter fun k =>
          t18sdShellGood (i11Metric F (T h)) (cappedConstraint (0 : Space p.d) 1) C b R₀ 1 x
            k).card := not_not.mp hTS
    apply hh
    intro w hw1 hw2
    set κ := cR.1⁻¹ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0) with hκdef
    have hκ : 0 < κ := mul_pos (inv_pos.mpr cR.2) (Real.exp_pos _)
    have hAB : ∀ x y : Space p.d, (i11Metric E' h) (x, y) =
        ENNReal.ofReal κ * (i11Metric F (T h)) (r.1⁻¹ • x, r.1⁻¹ • y) := by
      intro x y
      have := hGh (r.1⁻¹ • x) (r.1⁻¹ • y)
      simp only [t21r4Dil_apply, zero_add, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul] at this
      exact this
    have hcr : cubicalRadius (r.1⁻¹ • w - 0) = cubicalRadius w / R := by
      rw [sub_zero, t18pdc3aSh_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    have hx1 : 1 ≤ cubicalRadius (r.1⁻¹ • w - 0) := by
      rw [hcr, le_div_iff₀ hR]
      linarith
    have hx2 : cubicalRadius (r.1⁻¹ • w - 0) ≤ 2 := by
      rw [hcr, div_le_iff₀ hR]
      linarith
    have hcnt := hall (r.1⁻¹ • w) hx1 hx2
    have h1 : ⌈θ * N⌉₊ ≤ ((Finset.range N).filter fun k =>
        t18sdShellGood (i11Metric F (T h)) (cappedConstraint (0 : Space p.d) 1) C b R₀ 1
          (r.1⁻¹ • w) k).card := Nat.ceil_le.mpr hcnt
    have h2 := t18pdc3aSh_card_filter_shift
      (fun k => t18sdShellGood (i11Metric F (T h)) (cappedConstraint (0 : Space p.d) 1) C b R₀ 1
        (r.1⁻¹ • w) k) N k₀
    have h3 : ((Finset.range N).filter fun k =>
        t18sdShellGood (i11Metric F (T h)) (cappedConstraint (0 : Space p.d) 1) C b R₀ 1
          (r.1⁻¹ • w) (k + k₀)).card ≤
        ((Finset.range N).filter fun k =>
          t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
            (R₀ / b ^ k₀ * R) 1 w k).card := by
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, t18o10_shellGoodL_of_unit (i11Metric E' h) (i11Metric F (T h)) r hκ hAB
        hb0 k₀ w k hk.2⟩
    omega
  calc i11Law p {h : Distribution p.d | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w →
        cubicalRadius w ≤ 2 * R →
          ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
            t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
              (R₀ / b ^ k₀ * R) 1 w k).card}
      ≤ i11Law p (T ⁻¹' S ∪ Gdᶜ) := measure_mono hsub
    _ ≤ i11Law p (T ⁻¹' S) + i11Law p Gdᶜ := measure_union_le _ _
    _ = i11Law p (T ⁻¹' S) := by rw [hnull, add_zero]
    _ ≤ (i11Law p).map T S :=
        Measure.le_map_apply (i12c_measurable_normAffine r 0).aemeasurable S
    _ = i11Law p S := by rw [show (i11Law p).map T = i11Law p from i12c_map_normAffine p r 0]
    _ ≤ ENNReal.ofReal (q / 8) := hSbound
    _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (by linarith)

open Classical in
/-- **O10 for every buffer `λ ≥ 1`** (one `N₀` for all `λ`): a local good shell with `λ = 1` is one
with every `λ ≥ 1` (`t18o10_shellGoodL_mono_lam`), so the failure event only shrinks. -/
theorem t18o10_shellDensityL_R_lam (p : Parameters) (hQ : 0 < Q p) :
    ∃ C b r₁ θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 0 < θ ∧
      k₀ = ⌈Real.logb b 8⌉₊ ∧
      ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R : ℝ, 0 < R →
          ∀ lam : ℝ, 1 ≤ lam →
          i11Law p {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter fun k =>
              t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) lam w k).card} ≤ ENNReal.ofReal q := by
  obtain ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, hk₀, hmain⟩ := t18o10_shellDensityL_R_strong p hQ
  refine ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, hk₀, fun q hq => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain q hq
  refine ⟨N₀, fun N hN E' hE' hE'pre R hR lam hlam => ?_⟩
  have hb0 : 0 < b := by linarith
  have hr₀ : 0 < r₁ * R := mul_pos hr₁ hR
  refine (measure_mono fun h hh => ?_).trans (hN₀ N hN E' hE' hE'pre R hR)
  intro hall
  apply hh
  intro w hw1 hw2
  refine (hall w hw1 hw2).trans (Finset.card_le_card fun k hk => ?_)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, t18o10_shellGoodL_mono_lam hb0 hr₀ one_pos hlam hk.2⟩

open Classical in
/-- **O10 (QAUDIT-9 §I10, exact statement): good-shell density at radius `R` with local-buffer
shells.** Under `0 < Q p` there are `C > 0`, `b > 1`, `r₁ > 0` with `b r₁ ≤ 1/16`, `λ ≥ 1`,
`θ > 0` and `k₀` such that for every `q > 0` there is `N₀` with: for every depth `N ≥ N₀`, every
canonical `PreStrong` rule `E'` and every `R > 0`, the probability that some `w` with
`R ≤ |w|_∞ ≤ 2R` has fewer than `⌈θ N⌉ − k₀` local good shells
`t18sdShellGood (i11Metric E' h) K_{0,R} C b (r₁ R) λ w` among the first `N` is at most `q`.
Witnesses: `λ = 1`, `b = 64`, `r₁ = 64^{-2}/64^{k₀}`, `θ = 1/8`, `k₀ = ⌈log_64 8⌉ = 1`. -/
theorem t18pdc3a_shellDensityL_R (p : Parameters) (hQ : 0 < Q p) :
    ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 1 ≤ lam ∧ 0 < θ ∧
      ∀ q > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R > 0,
        (i11Law p).real {h | ¬ ∀ w, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
          ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter
            (fun k => t18sdShellGood (i11Metric E' h) (cappedConstraint 0 R) C b (r₁ * R) lam w
              k)).card} ≤ q := by
  obtain ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, -, hmain⟩ := t18o10_shellDensityL_R_strong p hQ
  refine ⟨C, b, r₁, 1, θ, k₀, hC, hb, hr₁, hbr₁, le_rfl, hθ, fun q hq => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain q hq
  refine ⟨N₀, fun N hN E' hE' hE'pre R hR => ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hq.le (hN₀ N hN E' hE' hE'pre R hR)

open Classical in
/-- **Both depths at once** (§I6's `t18ExShellL` body with `nᵢ = ⌈θ Nᵢ⌉ − k₀`, `λ = 1`): for
`N₁, N₂ ≥ N₀(q)` the probability that some `w` with `R ≤ |w|_∞ ≤ 2R` fails either local shell
count is at most `q`, uniformly in `R > 0` and over canonical `PreStrong` rules. -/
theorem t18o10_shellDensityL_R_two (p : Parameters) (hQ : 0 < Q p) :
    ∃ C b r₁ θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 0 < θ ∧
      k₀ = ⌈Real.logb b 8⌉₊ ∧
      ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₀ ≤ N₂ →
        ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R : ℝ, 0 < R →
          i11Law p {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N₁⌉₊ - k₀ ≤ ((Finset.range N₁).filter
              (fun k => t18sdShellGood (E' h).toExtMetric (cappedConstraint 0 R) C b (r₁ * R) 1 w
                k)).card ∧
            ⌈θ * N₂⌉₊ - k₀ ≤ ((Finset.range N₂).filter
              (fun k => t18sdShellGood (E' h).toExtMetric (cappedConstraint 0 R) C b (r₁ * R) 1 w
                k)).card} ≤ ENNReal.ofReal q := by
  obtain ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, hk₀, hmain⟩ := t18o10_shellDensityL_R_strong p hQ
  refine ⟨C, b, r₁, θ, k₀, hC, hb, hr₁, hbr₁, hθ, hk₀, fun q hq => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hmain (q / 2) (by linarith)
  refine ⟨N₀, fun N₁ N₂ hN₁ hN₂ E' hE' hE'pre R hR => ?_⟩
  calc _ ≤ i11Law p ({h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N₁⌉₊ - k₀ ≤ ((Finset.range N₁).filter fun k =>
              t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) 1 w k).card} ∪
          {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
            ⌈θ * N₂⌉₊ - k₀ ≤ ((Finset.range N₂).filter fun k =>
              t18sdShellGood (i11Metric E' h) (cappedConstraint (0 : Space p.d) R) C b
                (r₁ * R) 1 w k).card}) := by
        refine measure_mono fun h hh => ?_
        by_contra hcon
        rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_not, not_not] at hcon
        exact hh fun w hw1 hw2 => ⟨hcon.1 w hw1 hw2, hcon.2 w hw1 hw2⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (q / 2) + ENNReal.ofReal (q / 2) :=
        add_le_add (hN₀ N₁ hN₁ E' hE' hE'pre R hR) (hN₀ N₂ hN₂ E' hE' hE'pre R hR)
    _ = ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

end PositiveQMetric

#print axioms PositiveQMetric.T12LS.t18o10_allArm_of_codeGoodL
#print axioms PositiveQMetric.T12LS.t18o10_work_buffer
#print axioms PositiveQMetric.T12LS.t18o10_localShellL_of_std
#print axioms PositiveQMetric.T12LS.t18o10_localShellL_holds
#print axioms PositiveQMetric.S15.t18o10_buffer_near
#print axioms PositiveQMetric.S15.t18o10_uniformShellDensityL_of_local
#print axioms PositiveQMetric.S15.t18o10_unitShellDensityL
#print axioms PositiveQMetric.t18o10_allArmL_of_unit
#print axioms PositiveQMetric.t18o10_shellGoodL_of_unit
#print axioms PositiveQMetric.t18o10_shellGoodL_mono_lam
#print axioms PositiveQMetric.t18o10_shellDensityL_R_strong
#print axioms PositiveQMetric.t18o10_shellDensityL_R_lam
#print axioms PositiveQMetric.t18pdc3a_shellDensityL_R
#print axioms PositiveQMetric.t18o10_shellDensityL_R_two
