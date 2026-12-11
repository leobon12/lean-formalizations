import LBMHigherDim.TimeChange.Markov2.Basic

/-!
# The window functional of Proposition L2.17 (blueprint L2): measurability, stop invariance, time reversal

For a Brownian time `T`, an LBM time lag `t` and Borel `g, f ≥ 0`, the window functional is
`W_T(g,f)(ω) = ∫_0^∞ 1{a + t < F_T} g(B_{C_a}) f(B_{C_{a+t}}) da` (`winFun`), with `C = invClock (pcafClock ν)`. It only sees
`ω` on `[0,T]` (`winFun_stopPath`), and on `Λ*`, when `F(ω̂^T)_s = F_T − F_{T−s}` for `s ≤ T` (Theorem L2.10(h)), the reversed
path gives `W_T(g,f)(ω̂^T) = W_T(f,g)(ω)` (`winFun_revPath`): the LBM path of `ω̂^T` on `[0, F_T]` is `a ↦ X_{F_T − a}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- `(ω, a) ↦ C_{a⁺}(ω)` is jointly measurable for a monotone adapted clock. -/
theorem measurable_invClock_uncurry {A : BrownianPath d → ℝ≥0 → ℝ≥0∞} (hA : ∀ ω, Monotone (A ω))
    (hAm : ∀ s, Measurable[pathSigma d s] fun ω => A ω s) :
    Measurable fun p : BrownianPath d × ℝ => invClock A p.1 p.2.toNNReal := by
  refine measurable_of_Iio fun u => ?_
  have e : (fun p : BrownianPath d × ℝ => invClock A p.1 p.2.toNNReal) ⁻¹' Iio u =
      ⋃ q : ℚ, {ω | invClock A ω (q : ℝ).toNNReal < u} ×ˢ Iio (q : ℝ) := by
    ext ⟨ω, a⟩
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨s, hs1, hs2⟩ := (invClock_lt_iff A ω _ u).1 h
      obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hs1
      refine ⟨q, lt_of_le_of_lt (invClock_le_of_lt A hq2) hs2, ?_⟩
      have h1 : a.toNNReal < (q : ℝ).toNNReal := ENNReal.coe_lt_coe.1 hq1
      rcases le_or_gt a 0 with ha | ha
      · have : (0 : ℝ) < q := Real.toNNReal_pos.mp (by rwa [Real.toNNReal_of_nonpos ha] at h1)
        linarith
      · exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg ha.le).1 h1
    · rintro ⟨q, hq, haq⟩
      exact lt_of_le_of_lt (monotone_invClock A ω (Real.toNNReal_mono haq.le)) hq
  rw [e]
  exact MeasurableSet.iUnion fun q => (measurable_invClock hA hAm _ measurableSet_Iio).prod measurableSet_Iio

variable (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]

/-- `C_{a⁺}(ω)` as an `ℝ≥0`-time (junk `0` when infinite). -/
noncomputable def icl (ω : BrownianPath d) (a : ℝ) : ℝ≥0 := (invClock (pcafClock ν) ω a.toNNReal).toNNReal

theorem measurable_icl_uncurry : Measurable fun p : BrownianPath d × ℝ => icl ν p.1 p.2 :=
  ENNReal.measurable_toNNReal.comp (measurable_invClock_uncurry PCAF.monotone_pcafClock
    PCAF.measurable_pcafClock_pathSigma)

theorem measurable_pos_icl_uncurry : Measurable fun p : BrownianPath d × ℝ => p.1 (icl ν p.1 p.2) := by
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  exact heval.comp (measurable_fst.prodMk (measurable_icl_uncurry ν))

/-- **The window functional** `W_T(g,f)(ω) = ∫_0^∞ 1{a + t < F_T} g(B_{C_a}) f(B_{C_{a+t}}) da`. -/
noncomputable def winFun (T t : ℝ≥0) (g f : Euc d → ℝ≥0∞) (ω : BrownianPath d) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0 : ℝ), {a : ℝ | ENNReal.ofReal (a + t) < pcafClock ν ω T}.indicator 1 a *
    (g (ω (icl ν ω a)) * f (ω (icl ν ω (a + t))))

theorem measurable_winFun (T t : ℝ≥0) {g f : Euc d → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    Measurable (winFun ν T t g f) := by
  have hS : MeasurableSet {p : BrownianPath d × ℝ | ENNReal.ofReal (p.2 + t) < pcafClock ν p.1 T} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.add_const _))
      ((PCAF.measurable_pcafClock T).comp measurable_fst)
  have h2 : Measurable fun p : BrownianPath d × ℝ => p.1 (icl ν p.1 (p.2 + t)) :=
    (measurable_pos_icl_uncurry ν).comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have hm : Measurable fun p : BrownianPath d × ℝ =>
      {a : ℝ | ENNReal.ofReal (a + t) < pcafClock ν p.1 T}.indicator 1 p.2 *
        (g (p.1 (icl ν p.1 p.2)) * f (p.1 (icl ν p.1 (p.2 + t)))) := by
    have hi : Measurable fun p : BrownianPath d × ℝ =>
        {a : ℝ | ENNReal.ofReal (a + t) < pcafClock ν p.1 T}.indicator (1 : ℝ → ℝ≥0∞) p.2 := by
      have : (fun p : BrownianPath d × ℝ =>
          {a : ℝ | ENNReal.ofReal (a + t) < pcafClock ν p.1 T}.indicator (1 : ℝ → ℝ≥0∞) p.2) =
          {p : BrownianPath d × ℝ | ENNReal.ofReal (p.2 + t) < pcafClock ν p.1 T}.indicator 1 := by
        funext p; by_cases h : ENNReal.ofReal (p.2 + t) < pcafClock ν p.1 T <;> simp [Set.indicator, h]
      rw [this]; exact measurable_one.indicator hS
    exact hi.mul ((hg.comp (measurable_pos_icl_uncurry ν)).mul (hf.comp h2))
  exact hm.lintegral_prod_right'

/-! ### Stop invariance -/

theorem pcafClock_stopPath_of_le {s T : ℝ≥0} (hsT : s ≤ T) (ω : BrownianPath d) :
    pcafClock ν (PCAF.stopPath T ω) s = pcafClock ν ω s := by
  have e : PCAF.stopPath s (PCAF.stopPath T ω) = PCAF.stopPath s ω := by
    ext1 r; simp only [PCAF.stopPath_apply, min_eq_left (min_le_right r s |>.trans hsT)]
  rw [← PCAF.pcafClock_stopPath ν s (PCAF.stopPath T ω), e, PCAF.pcafClock_stopPath]

theorem invClock_stopPath_of_lt {T b : ℝ≥0} {ω : BrownianPath d} (hb : (b : ℝ≥0∞) < pcafClock ν ω T) :
    invClock (pcafClock ν) (PCAF.stopPath T ω) b = invClock (pcafClock ν) ω b := by
  unfold invClock
  refine iInf_congr fun s => iInf_congr_Prop ?_ fun _ => rfl
  rcases le_total s T with hs | hs
  · rw [pcafClock_stopPath_of_le ν hs]
  · have h1 : pcafClock ν (PCAF.stopPath T ω) T ≤ pcafClock ν (PCAF.stopPath T ω) s := PCAF.monotone_pcafClock _ hs
    have h2 : pcafClock ν ω T ≤ pcafClock ν ω s := PCAF.monotone_pcafClock _ hs
    rw [pcafClock_stopPath_of_le ν le_rfl] at h1
    exact ⟨fun _ => hb.trans_le h2, fun _ => hb.trans_le h1⟩

theorem stopPath_icl_of_lt {T : ℝ≥0} {ω : BrownianPath d} {a : ℝ}
    (ha : ENNReal.ofReal a < pcafClock ν ω T) :
    PCAF.stopPath T ω (icl ν (PCAF.stopPath T ω) a) = ω (icl ν ω a) := by
  have hb : ((a.toNNReal : ℝ≥0) : ℝ≥0∞) < pcafClock ν ω T := ha
  unfold icl
  rw [invClock_stopPath_of_lt ν hb, PCAF.stopPath_apply]
  congr 1
  refine min_eq_left ?_
  have hle := invClock_le_of_lt (pcafClock ν) hb
  have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
  simpa using this

/-- `W_T` only sees the path on `[0, T]`. -/
theorem winFun_stopPath (T t : ℝ≥0) (g f : Euc d → ℝ≥0∞) (ω : BrownianPath d) :
    winFun ν T t g f (PCAF.stopPath T ω) = winFun ν T t g f ω := by
  unfold winFun
  rw [pcafClock_stopPath_of_le ν le_rfl]
  refine lintegral_congr fun a => ?_
  by_cases h : ENNReal.ofReal (a + t) < pcafClock ν ω T
  · have h1 : ENNReal.ofReal a < pcafClock ν ω T :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [t.coe_nonneg])) h
    rw [stopPath_icl_of_lt ν h1, stopPath_icl_of_lt ν h]
  · simp [Set.indicator, h]

/-! ### Time reversal -/

section Reversal

variable {ν} {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν)

theorem pcafClock_eq_inv (s : ℝ≥0) : pcafClock ν ω s = ((isFullClock_clock_of_mem h).inv s : ℝ≥0∞) := by
  rw [pcafClock_eq_coe_clock h.1]; rfl

theorem icl_eq_inv_symm (a : ℝ) : icl ν ω a = (isFullClock_clock_of_mem h).inv.symm a.toNNReal := by
  unfold icl; rw [invClock_eq_of_mem h, ENNReal.toNNReal_coe]

/-- The inverse clock of the reversed path: `Ĉ_b = T − C_{F_T − b}` for `b < F_T`. -/
theorem invClock_revPath {T b : ℝ≥0}
    (hrev : ∀ s ≤ T, pcafClock ν ω T - pcafClock ν ω (T - s) = pcafClock ν (PCAF.revPath T ω) s)
    (hb : b < (isFullClock_clock_of_mem h).inv T) :
    invClock (pcafClock ν) (PCAF.revPath T ω) b =
      ((T - (isFullClock_clock_of_mem h).inv.symm ((isFullClock_clock_of_mem h).inv T - b) : ℝ≥0) : ℝ≥0∞) := by
  set e := (isFullClock_clock_of_mem h).inv with he
  set FT := e T with hFT
  set c := e.symm (FT - b) with hc
  have hcT : c ≤ T := by
    have : e.symm (FT - b) ≤ e.symm FT := e.symm.monotone tsub_le_self
    rwa [hFT, OrderIso.symm_apply_apply] at this
  have hc0 : 0 < c := by
    have h1 : (0 : ℝ≥0) < FT - b := tsub_pos_of_lt hb
    have h2 := e.symm.strictMono h1
    rwa [show e.symm 0 = 0 from e.symm.map_bot] at h2
  have hF : ∀ s ≤ T, pcafClock ν (PCAF.revPath T ω) s = ((FT - e (T - s) : ℝ≥0) : ℝ≥0∞) := fun s hs => by
    rw [← hrev s hs, pcafClock_eq_inv h, pcafClock_eq_inv h, ENNReal.coe_sub]
  unfold invClock
  refine le_antisymm ?_ (le_iInf₂ fun s hs => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set ε' := min ε c with hε'
    have hε'0 : 0 < ε' := lt_min hε hc0
    set s := T - c + ε' with hs
    have hsT : s ≤ T := by
      calc s ≤ T - c + c := add_le_add le_rfl (min_le_right ε c)
        _ = T := tsub_add_cancel_of_le hcT
    have hTs : T - s = c - ε' := by rw [hs, tsub_add_eq_tsub_tsub, tsub_tsub_cancel_of_le hcT]
    have hlt : b < pcafClock ν (PCAF.revPath T ω) s := by
      rw [hF s hsT, ENNReal.coe_lt_coe, lt_tsub_iff_right, hTs]
      have h1 : c - ε' < c := tsub_lt_self hc0 hε'0
      have h2 : e (c - ε') < e c := e.strictMono h1
      rw [hc, OrderIso.apply_symm_apply] at h2
      exact lt_tsub_iff_left.1 h2
    refine (iInf₂_le s hlt).trans ?_
    rw [hs, ENNReal.coe_add]
    exact add_le_add le_rfl (ENNReal.coe_le_coe.2 (min_le_left ε c))
  · rw [ENNReal.coe_le_coe]
    rcases le_or_gt T s with hTs | hsT
    · exact tsub_le_self.trans hTs
    · rw [hF s hsT.le, ENNReal.coe_lt_coe, lt_tsub_iff_right] at hs
      have h1 : e (T - s) < e c := by
        rw [hc, OrderIso.apply_symm_apply]
        exact lt_tsub_iff_left.2 hs
      have h2 : T - s < c := e.strictMono.lt_iff_lt.1 h1
      rw [tsub_lt_iff_left hsT.le] at h2
      rw [add_comm] at h2
      exact ((tsub_lt_iff_left hcT).2 h2).le

/-- Positions of the reversed path at its inverse clock: `ω̂(Ĉ_r) = ω(C_{F_T − r})` for `0 ≤ r < F_T`. -/
theorem revPath_icl {T : ℝ≥0}
    (hrev : ∀ s ≤ T, pcafClock ν ω T - pcafClock ν ω (T - s) = pcafClock ν (PCAF.revPath T ω) s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < (isFullClock_clock_of_mem h).inv T) :
    PCAF.revPath T ω (icl ν (PCAF.revPath T ω) r) = ω (icl ν ω ((isFullClock_clock_of_mem h).inv T - r)) := by
  set e := (isFullClock_clock_of_mem h).inv with he
  have hb : r.toNNReal < e T := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact hr
  have hcT : e.symm (e T - r.toNNReal) ≤ T := by
    have : e.symm (e T - r.toNNReal) ≤ e.symm (e T) := e.symm.monotone tsub_le_self
    rwa [OrderIso.symm_apply_apply] at this
  have hsub : ((e T : ℝ) - r).toNNReal = e T - r.toNNReal := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by linarith), NNReal.coe_sub hb.le, Real.coe_toNNReal _ hr0]
  unfold icl
  rw [invClock_revPath h hrev hb, ENNReal.toNNReal_coe, PCAF.revPath_apply, tsub_tsub_cancel_of_le hcT,
    invClock_eq_of_mem h, ENNReal.toNNReal_coe, hsub]

include h in
/-- **Reversal of the window functional**: `W_T(g,f)(ω̂^T) = W_T(f,g)(ω)` on `Λ*` under the clock reversal identity. -/
theorem winFun_revPath {T t : ℝ≥0} (g f : Euc d → ℝ≥0∞)
    (hrev : ∀ s ≤ T, pcafClock ν ω T - pcafClock ν ω (T - s) = pcafClock ν (PCAF.revPath T ω) s) :
    winFun ν T t g f (PCAF.revPath T ω) = winFun ν T t f g ω := by
  set e := (isFullClock_clock_of_mem h).inv with he
  set FT : ℝ := (e T : ℝ) with hFTdef
  have hFT0 : 0 ≤ FT := NNReal.coe_nonneg _
  have hFTω : pcafClock ν ω T = ENNReal.ofReal FT := by
    rw [pcafClock_eq_inv h, hFTdef, ENNReal.ofReal_coe_nnreal]
  have hFT : pcafClock ν (PCAF.revPath T ω) T = ENNReal.ofReal FT := by
    rw [← hrev T le_rfl, tsub_self, PCAF.pcafClock_zero, tsub_zero, hFTω]
  set X : ℝ → Euc d := fun r => ω (icl ν ω r) with hX
  have hlt : ∀ r : ℝ, 0 ≤ r → (ENNReal.ofReal r < ENNReal.ofReal FT ↔ r < FT) := fun r hr =>
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr
  set Φ₁ : ℝ → ℝ≥0∞ := fun a => (Ioi (0 : ℝ)).indicator 1 a *
    ({a : ℝ | a + t < FT}.indicator 1 a * (g (X (FT - a)) * f (X (FT - a - t)))) with hΦ₁
  set Φ₂ : ℝ → ℝ≥0∞ := fun b => (Ioi (0 : ℝ)).indicator 1 b *
    ({b : ℝ | b + t < FT}.indicator 1 b * (f (X b) * g (X (b + t)))) with hΦ₂
  have hL : winFun ν T t g f (PCAF.revPath T ω) = ∫⁻ a, Φ₁ a := by
    unfold winFun
    rw [hFT, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun a => ?_
    by_cases ha : 0 < a
    · have ht0 : 0 ≤ a + t := by positivity
      rw [Set.indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha), hΦ₁]
      simp only [Set.indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha), Pi.one_apply, one_mul]
      by_cases hat : a + t < FT
      · have h1 : ENNReal.ofReal (a + t) < ENNReal.ofReal FT := (hlt _ ht0).2 hat
        rw [Set.indicator_of_mem (show a ∈ {a : ℝ | ENNReal.ofReal (a + t) < ENNReal.ofReal FT} from h1),
          Set.indicator_of_mem (show a ∈ {a : ℝ | a + t < FT} from hat),
          revPath_icl h hrev ha.le (by linarith [t.coe_nonneg]), revPath_icl h hrev ht0 hat, sub_sub]
      · have h1 : ¬ ENNReal.ofReal (a + t) < ENNReal.ofReal FT := fun h' => hat ((hlt _ ht0).1 h')
        rw [Set.indicator_of_notMem (show a ∉ {a : ℝ | ENNReal.ofReal (a + t) < ENNReal.ofReal FT} from h1),
          Set.indicator_of_notMem (show a ∉ {a : ℝ | a + t < FT} from hat)]
        simp
    · rw [Set.indicator_of_notMem (show a ∉ Ioi (0 : ℝ) from ha), hΦ₁]
      simp only [Set.indicator_of_notMem (show a ∉ Ioi (0 : ℝ) from ha), zero_mul]
  have hR : winFun ν T t f g ω = ∫⁻ b, Φ₂ b := by
    unfold winFun
    rw [hFTω, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun b => ?_
    by_cases hb : 0 < b
    · have ht0 : 0 ≤ b + t := by positivity
      rw [Set.indicator_of_mem (show b ∈ Ioi (0 : ℝ) from hb), hΦ₂]
      simp only [Set.indicator_of_mem (show b ∈ Ioi (0 : ℝ) from hb), Pi.one_apply, one_mul]
      by_cases hbt : b + t < FT
      · have h1 : ENNReal.ofReal (b + t) < ENNReal.ofReal FT := (hlt _ ht0).2 hbt
        rw [Set.indicator_of_mem (show b ∈ {a : ℝ | ENNReal.ofReal (a + t) < ENNReal.ofReal FT} from h1),
          Set.indicator_of_mem (show b ∈ {b : ℝ | b + t < FT} from hbt)]
      · have h1 : ¬ ENNReal.ofReal (b + t) < ENNReal.ofReal FT := fun h' => hbt ((hlt _ ht0).1 h')
        rw [Set.indicator_of_notMem (show b ∉ {a : ℝ | ENNReal.ofReal (a + t) < ENNReal.ofReal FT} from h1),
          Set.indicator_of_notMem (show b ∉ {b : ℝ | b + t < FT} from hbt)]
    · rw [Set.indicator_of_notMem (show b ∉ Ioi (0 : ℝ) from hb), hΦ₂]
      simp only [Set.indicator_of_notMem (show b ∉ Ioi (0 : ℝ) from hb), zero_mul]
  have hsub : ∀ b, Φ₁ ((FT - t) - b) = Φ₂ b := by
    intro b
    simp only [hΦ₁, hΦ₂]
    have e1 : FT - (FT - t - b) = b + t := by ring
    rw [e1, add_sub_cancel_right]
    by_cases h1 : b + t < FT <;> by_cases h2 : 0 < b <;>
      simp [Set.indicator, h1, h2, show (0 < FT - t - b ↔ b + t < FT) from by constructor <;> intro <;> linarith,
        show (FT - t - b + t < FT ↔ 0 < b) from by constructor <;> intro <;> linarith, mul_comm]
  rw [hL, hR, ← lintegral_sub_left_eq_self Φ₁ (FT - t)]
  exact lintegral_congr hsub

end Reversal

end LBMHigherDim
