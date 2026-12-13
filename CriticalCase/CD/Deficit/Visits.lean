import CriticalCase.CD.Deficit.Tilt
import CriticalCase.Prob.BarrierVisits
import CriticalCase.Chaos.BarrierPlug
import ConformalDimension.Chaos.Deficit

/-!
# Packet VIS: visit counting (6.7) (CD l. 925–944; blueprint `CD-C.md` §3.5)

Notation: `H_t(x) = bandField P W t x`, `γ = √(2d)`, `V_t(x) = γ t − H_t(x)` (`Deficit.defV`), `ℓ = log N`.

* `Deficit.walk_bandField`: at a fixed point `z`, `k ↦ H_k(z)` (integer times) is a Gaussian random walk
  (`S 0 = 0`, i.i.d. `N(0,1)` increments), from MK's `Filtration.isPreBrownianReal_incrPath`.
* `Deficit.measure_visitsPt_le`: the one-point tilt T1 at `(n, z)` turns
  `{H_k(z) ≤ A + γk ∀ k : ℕ, k ≤ n → V_n(z) ≤ b, #{k ≤ n : V_k(z) ≤ b} ≥ m}` into the walk event of RW, with the weight
  `e^{−dn} e^{γ b}`.
* `Deficit.ae_eventually_notMem_visBad`: with RW's node theorem (`Prob.bridgeVisits_contract`), the union over
  `n ∈ [N, 2N]` and the scale-`n` grid has probability `≤ K'/N²`; Borel–Cantelli.
* Deterministic step (in `Deficit.ae_eventually_card_visits_box_le_of`): at the last visit `n` of `x` and its nearest
  scale-`n` grid point `z`, OSC (`ε = 1/2`, `C₀ = 1`) turns every visit of `x` (level `B`) into a visit of `z` at level
  `B' = 2B + 2`, and the barrier (BAR) gives the upper constraint `H_k(z) − γk ≤ A`.
* **Headline (conditional on OSC, plan rule D-6)** `Deficit.ae_eventually_card_visits_le_of`; node theorem of
  `cd.lem.6.1#eq6.7` (conditional) `Deficit.eq67_of`.

Universe: BAR's landed `ae_forall_compact_barrier` is stated for `Ω : Type`, so the theorems that use it are stated for
`Ω : Type` (GCR-VIS-1 in the report; same as CH-GRID's GCR-GRID-1 and CH-CD's GCR-CHCD-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

open ConformalDimension.Chaos (bandField bandG bandG_self isBandField_bandField gridN card_gridN_le exists_gridN
  mesh_pos bandField_of_nonpos)

variable {d : ℕ}

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ### The band field at a point is a Gaussian random walk -/

/-- At a fixed point `z`, `k ↦ H_k(z)` is a Gaussian random walk: `H_0(z) = 0`, measurable, independent increments,
each increment `N(0, 1)` (CD (6.1) at integer times; MK `Filtration.isPreBrownianReal_incrPath` with `s = 0`). -/
theorem Deficit.walk_bandField (hW : IsWhiteNoise P W) (z : Rd d) :
    (∀ ω, bandField P W ((0 : ℕ) : ℝ) z ω = 0) ∧ (∀ k : ℕ, Measurable (bandField P W (k : ℝ) z)) ∧
      iIndepFun (fun (k : ℕ) ω => bandField P W ((k + 1 : ℕ) : ℝ) z ω - bandField P W (k : ℝ) z ω) P ∧
      ∀ k : ℕ, P.map (fun ω => bandField P W ((k + 1 : ℕ) : ℝ) z ω - bandField P W (k : ℝ) z ω) =
        gaussianReal 0 1 := by
  set B : ℝ≥0 → Ω → ℝ := fun u ω => MinkowskiContent.Filtration.incrPath P W 0 z ω u with hBdef
  have hB : IsPreBrownianReal B P := MinkowskiContent.Filtration.isPreBrownianReal_incrPath hW le_rfl z
  have hBapp : ∀ (u : ℝ≥0) ω, B u ω = bandField P W u z ω := fun u ω => by
    simp only [hBdef, MinkowskiContent.Filtration.incrPath_apply, zero_add, bandField_of_nonpos le_rfl, sub_zero]
  have hinc := hB.hasIndepIncrements.nat (t := fun k : ℕ => (k : ℝ≥0)) Nat.mono_cast
  refine ⟨fun ω => bandField_of_nonpos (by simp) z ω, fun k => (isBandField_bandField hW).measurable _ _, ?_,
    fun k => ?_⟩
  · have e : (fun (k : ℕ) ω => bandField P W ((k + 1 : ℕ) : ℝ) z ω - bandField P W (k : ℝ) z ω) =
        fun (i : ℕ) ω => B (((i + 1 : ℕ) : ℝ≥0)) ω - B ((i : ℕ) : ℝ≥0) ω := by
      funext i ω; simp only [hBapp, NNReal.coe_natCast]
    rw [e]; exact hinc
  · have h := (hB.hasLaw_sub (((k + 1 : ℕ) : ℝ≥0)) ((k : ℕ) : ℝ≥0)).map_eq
    have e : (B (((k + 1 : ℕ) : ℝ≥0)) - B ((k : ℕ) : ℝ≥0)) =
        fun ω => bandField P W ((k + 1 : ℕ) : ℝ) z ω - bandField P W (k : ℝ) z ω := by
      funext ω; simp only [Pi.sub_apply, hBapp, NNReal.coe_natCast]
    rw [e] at h
    refine h.trans ?_
    congr 1
    ext
    simp [coe_nndist]

/-! ### One grid point: tilt to the walk below a barrier -/

/-- **One-point tilt for the visit event** (CD l. 929–943; blueprint `CD-C.md` §3.5): T1 at `(n, z)` turns the event
`{H_k(z) ≤ A + γk ∀ k : ℕ, k ≤ n → V_n(z) ≤ b, m ≤ #{k ≤ n : V_k(z) ≤ b}}` into the walk event
`{H_k(z) ≤ A ∀ k : ℕ, k ≤ n → m ≤ #{k ≤ n : H_k(z) ≥ −b}}`, at the cost `e^{−dn} e^{γ b}`. -/
theorem Deficit.measure_visitsPt_le [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (A b : ℝ) (n m : ℕ) (z : Rd d) :
    P {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A + Real.sqrt (2 * d) * k) ∧ Deficit.defV P W n z ω ≤ b ∧
        m ≤ ((Finset.range (n + 1)).filter fun k : ℕ => Deficit.defV P W k z ω ≤ b).card} ≤
      ENNReal.ofReal (Real.exp (-(d * n))) * ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * b)) *
        P {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A) ∧
          m ≤ ((Finset.range (n + 1)).filter fun k : ℕ => -b ≤ bandField P W k z ω).card} := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  set Sf : Set (ℝ × Rd d → ℝ) := {f | (∀ k : ℕ, k ≤ n → f ((k : ℝ), z) ≤ A + γ * k) ∧ γ * n - f ((n : ℝ), z) ≤ b ∧
      m ≤ ((Finset.range (n + 1)).filter fun k : ℕ => γ * k - f ((k : ℝ), z) ≤ b).card} with hSf
  have hev : ∀ q : ℝ × Rd d, Measurable fun f : ℝ × Rd d → ℝ => f q := fun q =>
    measurable_pi_apply (X := fun _ : ℝ × Rd d => ℝ) q
  have hcard : Measurable fun f : ℝ × Rd d → ℝ =>
      ((Finset.range (n + 1)).filter fun k : ℕ => γ * k - f ((k : ℝ), z) ≤ b).card := by
    simp_rw [Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (measurable_const.sub (hev _)) measurable_const
  have hSm : MeasurableSet Sf := by
    refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
    · refine Measurable.forall fun k => Measurable.imp measurable_const ?_
      exact measurableSet_setOfPred.1 (measurableSet_le (hev _) measurable_const)
    · exact measurableSet_setOfPred.1 (measurableSet_le (measurable_const.sub (hev _)) measurable_const)
    · exact measurableSet_setOfPred.1 (hcard MeasurableSet.of_discrete)
  set path : Ω → ℝ × Rd d → ℝ := fun ω p => bandField P W p.1 p.2 ω with hpath
  have hpathm : Measurable path :=
    measurable_pi_iff.2 fun p => (isBandField_bandField hW).measurable p.1 p.2
  set T : Set Ω := {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A) ∧
      m ≤ ((Finset.range (n + 1)).filter fun k : ℕ => -b ≤ bandField P W k z ω).card} with hT
  have hF : Measurable (Sf.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞)) := measurable_one.indicator hSm
  have hLHS : {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A + γ * k) ∧ Deficit.defV P W n z ω ≤ b ∧
      m ≤ ((Finset.range (n + 1)).filter fun k : ℕ => Deficit.defV P W k z ω ≤ b).card} = path ⁻¹' Sf := rfl
  rw [hLHS, ← lintegral_indicator_one (hpathm hSm)]
  have e1 : (fun ω => (path ⁻¹' Sf).indicator (1 : Ω → ℝ≥0∞) ω) =
      fun ω => Sf.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) (fun p => bandField P W p.1 p.2 ω) := by
    funext ω; simp only [indicator, mem_preimage, Pi.one_apply, hpath]
  rw [e1, Deficit.lintegral_tilt_band_point hd hW (Nat.cast_nonneg n) z hF, mul_assoc]
  gcongr
  -- pointwise: on the tilted event, `e^{−γ H_n(z)} ≤ e^{γ b}` and the walk event holds
  calc ∫⁻ ω, Sf.indicator 1 (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) *
          ENNReal.ofReal (Real.exp (-(γ * bandField P W n z ω))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * b)) * T.indicator 1 ω ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) ∈ Sf
        · obtain ⟨h1, h2, h3⟩ := hω
          have hsh : ∀ k : ℕ, k ≤ n → γ * bandG (min (k : ℝ) n) (z - z) = γ * k := fun k hk => by
            rw [min_eq_left (by exact_mod_cast hk), sub_self, bandG_self (Nat.cast_nonneg k)]
          have hTω : ω ∈ T := by
            refine ⟨fun k hk => ?_, ?_⟩
            · have := h1 k hk
              simp only [hsh k hk] at this
              linarith
            · refine h3.trans (Finset.card_le_card fun k hk => ?_)
              rw [Finset.mem_filter] at hk ⊢
              refine ⟨hk.1, ?_⟩
              have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk.1)
              have := hk.2
              simp only [hsh k hkn] at this
              linarith
          have hn' : -b ≤ bandField P W n z ω := by
            have := h2
            simp only [hsh n le_rfl] at this
            linarith
          rw [indicator_of_mem (show _ ∈ Sf from ⟨h1, h2, h3⟩), indicator_of_mem hTω, Pi.one_apply, Pi.one_apply,
            one_mul, mul_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
        · rw [indicator_of_notMem hω, zero_mul]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp (γ * b)) * ∫⁻ ω, T.indicator 1 ω ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (γ * b)) * P T := by gcongr; exact lintegral_indicator_one_le T

/-! ### The bad event and Borel–Cantelli -/

/-- The bad event at `N` and barrier level `A`: some `n ∈ [N, 2N]` and some scale-`n` grid point `z` with
`H_k(z) ≤ A + γk` for `k ≤ n`, `V_n(z) ≤ B' log N` and at least `⌈(log N)⁴⌉` times `k ≤ n` with `V_k(z) ≤ B' log N`. -/
def Deficit.visBad (P : Measure Ω) (W : WN d → Ω → ℝ) (R B' A : ℝ) (N : ℕ) : Set Ω :=
  ⋃ n ∈ Finset.Icc N (2 * N), ⋃ z ∈ gridN d R n,
    {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A + Real.sqrt (2 * d) * k) ∧
      Deficit.defV P W n z ω ≤ B' * Real.log N ∧
      ⌈Real.log N ^ 4⌉₊ ≤ ((Finset.range (n + 1)).filter fun k : ℕ => Deficit.defV P W k z ω ≤ B' * Real.log N).card}

/-- `q ℓ − c ℓ² ≤ q²/(4c)` for `c > 0`. -/
theorem Deficit.mul_sub_sq_le {q c ℓ : ℝ} (hc : 0 < c) : q * ℓ - c * ℓ ^ 2 ≤ q ^ 2 / (4 * c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (q - 2 * c * ℓ)]

/-- **Borel–Cantelli for the visit bad event** (CD l. 941–944; blueprint `CD-C.md` §3.5): for fixed `R, B', A ≥ 0`,
`P(visBad N) ≤ K'/N²` for `N ≥ 3`, hence almost surely `ω ∉ visBad N` for all large `N`. -/
theorem Deficit.ae_eventually_notMem_visBad [NeZero d] [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hW : IsWhiteNoise P W) {R B' A : ℝ} (hR : 0 ≤ R) (hB' : 0 ≤ B') (hA : 0 ≤ A) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ω ∉ Deficit.visBad P W R B' A N := by
  obtain ⟨c, hc, C, hC, hRW⟩ := CriticalCase.Prob.bridgeVisits_contract hA hB'
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  set K : ℝ := (2 * R * √(d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  set q : ℝ := γ * B' + 3 with hq
  set K' : ℝ := 2 * K * C * Real.exp (q ^ 2 / (4 * c)) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hwalk := Deficit.walk_bandField (P := P) hW
  -- one grid point
  have hone : ∀ N : ℕ, 3 ≤ N → ∀ n : ℕ, ∀ z : Rd d,
      P {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A + γ * k) ∧ Deficit.defV P W n z ω ≤ B' * Real.log N ∧
        ⌈Real.log N ^ 4⌉₊ ≤ ((Finset.range (n + 1)).filter fun k : ℕ =>
          Deficit.defV P W k z ω ≤ B' * Real.log N).card} ≤
      ENNReal.ofReal (Real.exp (-(d * n)) *
        (Real.exp (γ * (B' * Real.log N)) * (C * Real.exp (-(c * Real.log N ^ 2))))) := by
    intro N hN n z
    obtain ⟨h0, hm, hi, hl⟩ := hwalk z
    have hT := hRW P (fun k ω => bandField P W (k : ℝ) z ω) h0 hm hi hl N n ⌈Real.log N ^ 4⌉₊ hN
    have hℓ : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.exp_one_lt_three]
    have hexp : Real.exp (-(c * (⌈Real.log N ^ 4⌉₊ : ℝ) / Real.log N ^ 2)) ≤
        Real.exp (-(c * Real.log N ^ 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [le_div_iff₀ (by positivity)]
      have := Nat.le_ceil (Real.log N ^ 4)
      nlinarith
    calc _ ≤ ENNReal.ofReal (Real.exp (-(d * n))) * ENNReal.ofReal (Real.exp (γ * (B' * Real.log N))) *
          P {ω | (∀ k : ℕ, k ≤ n → bandField P W k z ω ≤ A) ∧ ⌈Real.log N ^ 4⌉₊ ≤
            ((Finset.range (n + 1)).filter fun k : ℕ => -(B' * Real.log N) ≤ bandField P W k z ω).card} :=
          Deficit.measure_visitsPt_le hd hW A (B' * Real.log N) n _ z
      _ ≤ ENNReal.ofReal (Real.exp (-(d * n))) * ENNReal.ofReal (Real.exp (γ * (B' * Real.log N))) *
          ENNReal.ofReal (C * Real.exp (-(c * Real.log N ^ 2))) := by
          gcongr
          exact hT.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hC.le))
      _ = ENNReal.ofReal (Real.exp (-(d * n)) *
            (Real.exp (γ * (B' * Real.log N)) * (C * Real.exp (-(c * Real.log N ^ 2))))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.exp (-(d * n)) * Real.exp (γ * (B' * Real.log N))),
            mul_assoc]
  -- the union over `n ∈ [N, 2N]` and the grid
  have hBle : ∀ N : ℕ, 3 ≤ N → P (Deficit.visBad P W R B' A N) ≤ ENNReal.ofReal (K' * (1 / (N : ℝ) ^ 2)) := by
    intro N hN
    set ℓ := Real.log N with hℓdef
    have hNpos : (0 : ℝ) < N := by have : (3 : ℝ) ≤ N := by exact_mod_cast hN
                                   linarith
    set X : ℝ := Real.exp (γ * (B' * ℓ)) * (C * Real.exp (-(c * ℓ ^ 2))) with hX
    have hX0 : 0 ≤ X := by positivity
    have hgrid : ∀ n : ℕ, (∑ z ∈ gridN d R n, ENNReal.ofReal (Real.exp (-(d * n)) * X)) ≤ ENNReal.ofReal (K * X) := by
      intro n
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc := card_gridN_le (d := d) hR n
      have hED : Real.exp (d * n) * Real.exp (-(d * n)) = 1 := by rw [← Real.exp_add]; simp
      calc ((gridN d R n).card : ℝ) * (Real.exp (-(d * n)) * X)
          ≤ (K * Real.exp (d * n)) * (Real.exp (-(d * n)) * X) := by gcongr
        _ = K * X * (Real.exp (d * n) * Real.exp (-(d * n))) := by ring
        _ = K * X := by rw [hED, mul_one]
    calc P (Deficit.visBad P W R B' A N)
        ≤ ∑ n ∈ Finset.Icc N (2 * N), ∑ z ∈ gridN d R n, ENNReal.ofReal (Real.exp (-(d * n)) * X) := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          exact hone N hN n z
      _ ≤ ∑ n ∈ Finset.Icc N (2 * N), ENNReal.ofReal (K * X) := Finset.sum_le_sum fun n _ => hgrid n
      _ = ENNReal.ofReal (((N : ℝ) + 1) * (K * X)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 2
          rw [show 2 * N + 1 - N = N + 1 by omega]; push_cast; ring
      _ ≤ ENNReal.ofReal (K' * (1 / (N : ℝ) ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hN1 : (N : ℝ) + 1 ≤ 2 * Real.exp ℓ := by
            rw [hℓdef, Real.exp_log hNpos]; have : (3 : ℝ) ≤ N := by exact_mod_cast hN
            linarith
          have hinv : 1 / (N : ℝ) ^ 2 = Real.exp (-(2 * ℓ)) := by
            rw [Real.exp_neg, show 2 * ℓ = ℓ + ℓ by ring, Real.exp_add, hℓdef, Real.exp_log hNpos]; ring
          have hkey : ℓ + γ * (B' * ℓ) - c * ℓ ^ 2 ≤ q ^ 2 / (4 * c) - 2 * ℓ := by
            have := Deficit.mul_sub_sq_le (q := q) (ℓ := ℓ) hc
            rw [hq] at this ⊢; nlinarith
          calc ((N : ℝ) + 1) * (K * X) ≤ (2 * Real.exp ℓ) * (K * X) := by gcongr
            _ = 2 * K * C * Real.exp (ℓ + γ * (B' * ℓ) - c * ℓ ^ 2) := by
                rw [hX, Real.exp_sub, Real.exp_add, Real.exp_neg]; field_simp
            _ ≤ 2 * K * C * Real.exp (q ^ 2 / (4 * c) - 2 * ℓ) := by gcongr
            _ = K' * (1 / (N : ℝ) ^ 2) := by
                rw [hinv, hK', sub_eq_add_neg, Real.exp_add]; ring
  set Bad : ℕ → Set Ω := fun N => if 3 ≤ N then Deficit.visBad P W R B' A N else ∅ with hBad
  have hBadle : ∀ N : ℕ, P (Bad N) ≤ ENNReal.ofReal (K' * (1 / (N : ℝ) ^ 2)) := by
    intro N
    by_cases hN : 3 ≤ N
    · simp only [hBad, hN, ↓reduceIte]; exact hBle N hN
    · simp only [hBad, hN, ↓reduceIte, measure_empty]; exact zero_le
  have hsum : Summable fun N : ℕ => K' * (1 / (N : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left K'
  have hae : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ Bad N := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBadle))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop 3] with N hN hN3
  simpa only [hBad, hN3, ↓reduceIte] using hN

/-- Points of the closed ball `B̄(0, R)` lie in the box `[−R, R]^d`. -/
theorem Deficit.mem_box_of_mem_closedBall {R : ℝ} {x : Rd d} (hx : x ∈ closedBall (0 : Rd d) R) :
    x ∈ HigherDimLFPP.Osc.box 0 R := fun i => by
  have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  simp only [PiLp.zero_apply, sub_zero]
  exact h2.trans h1

end General

/-! ### The visit count, conditional on OSC (plan rule D-6) -/

section Headline

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

set_option linter.unusedVariables false in
/-- **(6.7) on the box, conditional on OSC's headline `hOSC`** (CD l. 925–944; blueprint `CD-C.md` §3.5). For `R ≥ 0`
and `B > 0`: almost surely, for all large `N` (every `N`, not only dyadic), every `x` in the box `[−R, R]^d` has at
most `(log N)⁴` times `k ∈ [N, 2N]` with `V_k(x) ≤ B log N`. The hypothesis `hOSC` is OSC's plan headline
`Deficit.ae_eventually_oscCol_le` (PACKETS-CD.md, packet OSC), copied verbatim as a `Prop`-valued binder (universally
quantified over the white-noise space, `Ω : Type`). -/
theorem Deficit.ae_eventually_card_visits_box_le_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ HigherDimLFPP.Osc.box 0 R,
      (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
        Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4 := by
  set γ := Real.sqrt (2 * d) with hγ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγd : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  set B' : ℝ := 2 * B + 2 with hB'
  obtain ⟨c₀, hosc⟩ := hOSC (P := P) (W := W) hd hW hR one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set c : ℝ := max c₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcc : c₀ ≤ c := le_max_left _ _
  have hbad : ∀ᵐ ω ∂P, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ω ∉ Deficit.visBad P W R B' A N :=
    ae_all_iff.2 fun A => Deficit.ae_eventually_notMem_visBad hd hW hR (by positivity) (Nat.cast_nonneg A)
  filter_upwards [hosc, hbad, CriticalCase.Chaos.ae_forall_compact_barrier hγ0 hγd hW] with ω hω1 hω2 hω3
  obtain ⟨A, hA⟩ := hω3 (HigherDimLFPP.Osc.box 0 R) (HigherDimLFPP.Osc.isCompact_box 0 R)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω1
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * c)
  filter_upwards [eventually_ge_atTop n₀, hω2 A, hlog, eventually_ge_atTop 3] with N hN1 hN2 hN3 hN4 x hx
  simp only [Function.comp_apply] at hN3
  set ℓ := Real.log N with hℓdef
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN4
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  by_contra hcon
  replace hcon := not_le.1 hcon
  set Sx := (Finset.Icc N (2 * N)).filter fun k : ℕ => Deficit.defV P W k x ω ≤ B * ℓ with hSx
  have hne : Sx.Nonempty := by
    refine Finset.card_pos.1 ?_
    have : (0 : ℝ) < Sx.card := lt_of_le_of_lt (by positivity) hcon
    exact_mod_cast this
  set n := Sx.max' hne with hn
  obtain ⟨hnI, hnV⟩ := Finset.mem_filter.1 (Sx.max'_mem hne)
  obtain ⟨hNn, hn2N⟩ := Finset.mem_Icc.1 hnI
  obtain ⟨z, hz, hxz⟩ := exists_gridN (R := R) n hx
  have hzbox : z ∈ HigherDimLFPP.Osc.box 0 R :=
    HigherDimLFPP.Osc.grid_subset_box 0 hR (mesh_pos n) hz
  have hxball : x ∈ closedBall z (1 * Real.exp (-(n : ℝ))) := by
    rw [mem_closedBall, dist_eq_norm, one_mul]; exact hxz
  set M := max (Real.log n) (Deficit.defV P W n z ω) with hM
  have hO : ∀ k : ℕ, k ≤ n → |bandField P W k x ω - bandField P W k z ω| ≤ 1 / 2 * M + c₀ := fun k hk =>
    hn₀ n (hN1.trans hNn) z hz k hk k ⟨le_rfl, by linarith⟩ x hxball
  -- `V_k(z) ≤ V_k(x) + M/2 + c` for `k ≤ n`
  have hVk : ∀ k : ℕ, k ≤ n → Deficit.defV P W k z ω ≤ Deficit.defV P W k x ω + 1 / 2 * M + c := by
    intro k hk
    have := (abs_le.1 (hO k hk)).2
    simp only [Deficit.defV]
    linarith
  have hlogn : Real.log n ≤ 2 * ℓ := by
    have hnpos : (0 : ℝ) < n := by have : (N : ℝ) ≤ n := by exact_mod_cast hNn
                                   linarith
    have hnN : (n : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2N
      nlinarith
    calc Real.log n ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hnpos hnN
      _ = 2 * ℓ := by rw [Real.log_pow, hℓdef]; push_cast; ring
  have hBℓ : 0 ≤ B * ℓ := by positivity
  have hMle : M ≤ 2 * ℓ + 2 * (B * ℓ) + 2 * c := by
    rcases le_total (Real.log n) (Deficit.defV P W n z ω) with h | h
    · rw [hM, max_eq_right h]
      have := hVk n le_rfl
      rw [hM, max_eq_right h] at this
      linarith
    · rw [hM, max_eq_left h]; linarith
  have hvis : ∀ k ∈ Sx, k ≤ n ∧ Deficit.defV P W k z ω ≤ B' * ℓ := by
    intro k hk
    have hkn : k ≤ n := Sx.le_max' k hk
    refine ⟨hkn, ?_⟩
    have h1 := hVk k hkn
    have h2 := (Finset.mem_filter.1 hk).2
    rw [hB']
    nlinarith
  apply hN2
  refine mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨hNn, hn2N⟩, mem_iUnion₂.2 ⟨z, hz, ⟨fun k _ => ?_, ?_, ?_⟩⟩⟩
  · have h := hA z hzbox k (Nat.cast_nonneg k)
    simp only [MinkowskiContent.Filtration.height] at h
    linarith
  · exact (hvis n (Sx.max'_mem hne)).2
  · refine (Nat.ceil_le.2 hcon.le).trans (Finset.card_le_card fun k hk => ?_)
    obtain ⟨hkn, hkV⟩ := hvis k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hkn), hkV⟩

set_option linter.unusedVariables false in
/-- **VIS headline, conditional on OSC (plan rule D-6)** (CD (6.7), l. 925–944; blueprint `CD-C.md` §3.5): the plan
headline `Deficit.ae_eventually_card_visits_le` (PACKETS-CD.md, packet VIS) for `Ω : Type` (GCR-VIS-1), under OSC's
plan headline `hOSC` copied verbatim as a `Prop`-valued binder. For `R ≥ 0` and `B > 0`: almost surely, for all large
`N`, every `x ∈ B̄(0, R)` has at most `(log N)⁴` times `k ∈ [N, 2N]` with `V_k(x) ≤ B log N`. -/
theorem Deficit.ae_eventually_card_visits_le_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
      (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
        Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4 := by
  filter_upwards [Deficit.ae_eventually_card_visits_box_le_of hOSC hd hW hR hB] with ω hω
  filter_upwards [hω] with N hN x hx
  exact hN x (Deficit.mem_box_of_mem_closedBall hx)

set_option linter.unusedVariables false in
/-- **Node `cd.lem.6.1#eq6.7`** (contract `cd.lem.6.1#eq6.7@crit-1`; CD l. 925–927, proof l. 929–944), conditional on
OSC's plan headline `hOSC` (plan rule D-6; closes nothing until OSC lands). For each fixed `B > 0` and the compact box
`J = [−R, R]^d`: almost surely, for all sufficiently large dyadic `N = 2^j`,
`sup_{x ∈ J} #{k ∈ [N, 2N] ∩ ℤ : V_k(x) ≤ B log N} ≤ (log N)⁴`. (The box form for every large `N` is
`Deficit.ae_eventually_card_visits_box_le_of`.) -/
theorem Deficit.eq67_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ∀ x ∈ HigherDimLFPP.Osc.box 0 R,
      (((Finset.Icc (2 ^ j) (2 ^ (j + 1))).filter fun k : ℕ =>
        Deficit.defV P W k x ω ≤ B * Real.log ((2 : ℝ) ^ j)).card : ℝ) ≤ Real.log ((2 : ℝ) ^ j) ^ 4 := by
  filter_upwards [Deficit.ae_eventually_card_visits_box_le_of hOSC hd hW hR hB] with ω hω
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)).eventually hω] with j hj x hx
  have h := hj x hx
  rw [show 2 * 2 ^ j = 2 ^ (j + 1) by ring] at h
  push_cast at h
  exact h

end Headline

end CriticalCase.CD
