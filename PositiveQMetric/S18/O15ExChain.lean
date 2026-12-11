import PositiveQMetric.S18.O15Ex
import PositiveQMetric.S18.O15ExCore
import PositiveQMetric.S01.T15ConvA15
import PositiveQMetric.S18.T18PDbCloseQ
import PositiveQMetric.S08.Prop82CubeExtMargin0Field2

/-!
# O15-Ex, part 2: the chain member's bound (O9 in a corrected form)

* `o15ex_denseData`: S15's chain data `S15.AnnularDenseDataInput 1` for a canonical `PreStrong` rule
  `D` in the raw unit of the nonnegative part of a rescaling profile of `D`, from `0 < Q p` alone
  (field 2 closed: `s01_prelimitCoreMomentsQ_of_Q_margin0` → `t18pdbc_coreField_of_field2Q`; the
  rest as in `S15.i11_cappedSpanEnvelope_of_denseField_cmpA15`).
* `o15ex_env_sum_le`: the discounted sum of the envelope `t18ChainEnv` is below `v_n A_n` (S15's
  envelope recurrence), deterministic.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The nonnegative part of a profile. -/
def o15exPos (c : ℝ → ℝ) : ℝ → ℝ := fun r => max (c r) 0

theorem o15exPos_nonneg (c : ℝ → ℝ) (r : ℝ) : 0 ≤ o15exPos c r := le_max_right _ _

theorem o15exPos_eq {p : Parameters} {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    {r : ℝ} (hr : 0 < r) : o15exPos c r = c r :=
  max_eq_left (hc r hr).1.le

theorem o15exPos_profile {p : Parameters} {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) : I11RescalingProfile p E (o15exPos c) := by
  intro R hR
  obtain ⟨h1, h2⟩ := hc R hR
  rw [o15exPos_eq hc hR]
  exact ⟨h1, h2⟩

/-- **S15's chain data for a canonical rule from `0 < Q p` alone** (cell factor `γ = 1`). -/
theorem o15ex_denseData (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) :
    S15.AnnularDenseDataInput 1 (i11Law p) id (i11Metric D) (i11RawUnit p (o15exPos c))
      (S := S21LscCode) (fun s x y => s21LscEval s (x, y)) := by
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have := s19_normLGFLaw_prob p
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  have H := s21sq_xferA_of_pos p hQ
  have hc' := o15exPos_profile hc
  have hcore : S01.T15ConvCoreMomentsField p :=
    t18pdbc_coreField_of_field2Q p hQ (s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ)
  obtain ⟨κ, hκ, hm⟩ := hcore D D hD hDpre hD hDpre (o15exPos c) (o15exPos_nonneg c) hc'
  have hcmp := S15.profileComparable_of_rescaling_xferA15 H hc'
  have hc0 : ∀ r, 0 < r → 0 ≤ o15exPos c r := fun r _ => o15exPos_nonneg c r
  have hsub := t21r2_localSublevel_of_preStrong p D hDpre
  have hci := S15.coreInputs_of_annulusMoments hκ hm
  have hunit := S15.centreUnitData_of_centreCore (i11Law p) h2 id hh _ _ _ p.ξ.1 (o15exPos c)
    (S15.centreCoreData_of_centreField (i11Law p) h2 id hh _ _ p.ξ.1 (o15exPos c) hc0
      (S15.centreFieldData_of_comparable (i11Law p) id (i11Metric D) _
        p.ξ.1 (o15exPos c) hcmp
        (S15.centreProfileData_of_localRule (i11Law p) id (i11Metric D) _
          p.ξ.1 (o15exPos c) _ hci.1 (S15.centreLocalRule_of_sublevel hsub hci.2))))
  exact S15.annularDenseData_of_centreUnit (i11Law p) id (i11Metric D) _ hc0
    (S15.t13cdf_centreDenseField le_rfl) hunit

/-- **The discounted envelope sum** (deterministic): with `q ≤ e^{-a}`, `u_k ≤ v_{k+1}`,
`v_k ≤ v_{k+1} R_{k+1}` and S15's envelope `A_{k+1} = Y_{k+1} + e^{-a} R_{k+1} A_k`, the sum
`Σ_{k<n} q^{n-1-k} u_k Y_{k+1}` is at most `v_n A_n`. -/
theorem o15ex_env_sum_le {q a : ℝ} (hq0 : 0 ≤ q) (hqa : q ≤ Real.exp (-a))
    (u v R Y A : ℕ → ℝ) (hu : ∀ k, u k ≤ v (k + 1)) (hv0 : ∀ k, 0 ≤ v k) (hY0 : ∀ k, 0 ≤ Y k)
    (hA0 : ∀ k, 0 ≤ A k) (hvR : ∀ k, v k ≤ v (k + 1) * R (k + 1))
    (hAs : ∀ k, A (k + 1) = Y (k + 1) + Real.exp (-a) * R (k + 1) * A k) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ (n - 1 - k) * (u k * Y (k + 1)) ≤ v n * A n := by
  intro n
  induction n with
  | zero => simpa using mul_nonneg (hv0 0) (hA0 0)
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ k ∈ Finset.range n, q ^ (n - k) * (u k * Y (k + 1)) =
        q * ∑ k ∈ Finset.range n, q ^ (n - 1 - k) * (u k * Y (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have hnk : n - k = (n - 1 - k) + 1 := by omega
      rw [hnk, pow_succ]
      ring
    rw [hsplit, hAs]
    have h1 : q * ∑ k ∈ Finset.range n, q ^ (n - 1 - k) * (u k * Y (k + 1)) ≤
        Real.exp (-a) * (v n * A n) := by
      calc q * ∑ k ∈ Finset.range n, q ^ (n - 1 - k) * (u k * Y (k + 1))
          ≤ q * (v n * A n) := mul_le_mul_of_nonneg_left ih hq0
        _ ≤ Real.exp (-a) * (v n * A n) :=
            mul_le_mul_of_nonneg_right hqa (mul_nonneg (hv0 n) (hA0 n))
    have h2 : Real.exp (-a) * (v n * A n) ≤ Real.exp (-a) * (v (n + 1) * R (n + 1) * A n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hvR n) (hA0 n)) (Real.exp_pos _).le
    have h3 : u n * Y (n + 1) ≤ v (n + 1) * Y (n + 1) :=
      mul_le_mul_of_nonneg_right (hu n) (hY0 _)
    nlinarith


/-! ## Geometry of the window level and the chain -/

/-- The window level `j₀ = ⌊log₆₄ R⌋ − N`: `R/64^{N+1} < 64^{j₀} ≤ R/64^N`. -/
theorem o15ex_j0_bounds {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (64 : ℝ) ^ t18MesoLevel R N ≤ R / 64 ^ N ∧ R / 64 ^ (N + 1) < (64 : ℝ) ^ t18MesoLevel R N := by
  set m : ℤ := ⌊Real.logb 64 R⌋ with hm
  have h64 : (1 : ℝ) < 64 := by norm_num
  have hle : (64 : ℝ) ^ m ≤ R := by
    have h1 : (64 : ℝ) ^ (m : ℝ) ≤ (64 : ℝ) ^ (Real.logb 64 R) :=
      Real.rpow_le_rpow_of_exponent_le h64.le (Int.floor_le _)
    rwa [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hR] at h1
  have hlt : R < (64 : ℝ) ^ (m + 1) := by
    have h1 : (64 : ℝ) ^ (Real.logb 64 R) < (64 : ℝ) ^ ((m + 1 : ℤ) : ℝ) := by
      apply Real.rpow_lt_rpow_of_exponent_lt h64
      push_cast
      exact Int.lt_floor_add_one _
    rwa [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hR] at h1
  have heq : (64 : ℝ) ^ t18MesoLevel R N = (64 : ℝ) ^ m / 64 ^ N := by
    unfold t18MesoLevel
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
  have h64N : (0 : ℝ) < 64 ^ N := by positivity
  refine ⟨?_, ?_⟩
  · rw [heq]; exact div_le_div_of_nonneg_right hle h64N.le
  · rw [zpow_add_one₀ (by norm_num)] at hlt
    rw [heq, pow_succ, div_lt_div_iff₀ (by positivity) h64N]
    have := mul_lt_mul_of_pos_right hlt h64N
    nlinarith

/-- `64^N ≥ 32 (√d + 1)` for `N ≥ d + 1`. -/
theorem o15ex_pow_ge {d N : ℕ} (hN : d + 1 ≤ N) : 32 * (Real.sqrt d + 1) ≤ (64 : ℝ) ^ N := by
  have hd : (d : ℝ) + 1 ≤ (64 : ℝ) ^ d := by
    have : d < 64 ^ d := Nat.lt_pow_self (by norm_num)
    exact_mod_cast this
  have hs : Real.sqrt d ≤ d + 1 := by
    have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc Real.sqrt d ≤ Real.sqrt (((d : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = d + 1 := Real.sqrt_sq (by linarith)
  have h1 : (64 : ℝ) ^ (d + 1) ≤ (64 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  rw [pow_succ] at h1
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- **Clearance of a middle-band centre.** If `R ≤ |x'|_∞ ≤ 2R`, every point outside `K_{0,R}`
is at Euclidean distance at least `3R/4` from `x'`. -/
theorem o15ex_band_clearance {d : ℕ} {R : ℝ} {x' : Space d} (hx1 : R ≤ cubicalRadius x')
    (hx2 : cubicalRadius x' ≤ 2 * R) (y : Space d) (hy : y ∉ cappedConstraint (0 : Space d) R) :
    3 * R / 4 ≤ dist x' y := by
  have h1 := cubicalRadius_sub_le x' y 0
  have h2 := cubicalRadius_sub_le y x' 0
  rw [cubicalRadius_sub_comm y x'] at h2
  simp only [sub_zero] at h1 h2
  have hd : cubicalRadius (x' - y) ≤ dist x' y := by
    rw [dist_eq_norm]; exact cubicalRadius_le_norm _
  simp only [cappedConstraint, sub_zero, Set.mem_ofPred_eq, not_and_or, not_le] at hy
  rcases hy with h | h <;> linarith

/-- With clearance `ρm R/2` and `(√d + 1) ρ₀ ≤ ρm R/2`, the boxes of the chain lie in `K_{0,R}`. -/
theorem o15ex_annulus_subset {d : ℕ} {R ρm : ℝ} {x' : Space d} {ρ : ℕ → ℝ}
    (hρpos : ∀ k, 0 < ρ k) (hρle : ∀ k, ρ k ≤ ρ 0)
    (hmarg : Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * R / 2)
    (hcl : ∀ y ∉ cappedConstraint (0 : Space d) R, ρm * R / 2 ≤ dist x' y) (k : ℕ) :
    S15.annulusBox x' (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) R =
      S15.annulusBox x' (ρ (k + 1)) (ρ k) := by
  refine inter_eq_left.mpr fun y hy => ?_
  by_contra hyK
  have h1 := hcl y hyK
  have h2 := S15.dist_le_of_mem_cbox (hρpos k).le hy.1
  rw [dist_comm] at h2
  have h4 : Real.sqrt d * ρ k ≤ Real.sqrt d * ρ 0 :=
    mul_le_mul_of_nonneg_left (hρle k) (Real.sqrt_nonneg _)
  have h5 := hρpos 0
  linarith

/-- **One term of the chain envelope** (deterministic): the term of `t18ChainEnv` at a shell whose
annulus lies in the constraint is below `q^e w Y` once the buffered core at `ε₁ ≤ εc`, normalized by
`w > 0`, equals `Y`. -/
theorem o15ex_term_le {d : ℕ} (A : ExtMetric (Space d)) {Ab Kc U hole outer : Set (Space d)}
    (hAK : Ab ∩ Kc = Ab) (hAU : Ab ⊆ U) {εc ε₁ : ℝ} (hε : ε₁ ≤ εc) {q u w Y : ℝ} (e : ℕ)
    (hq : 0 ≤ q) (hu : 0 < u) (hw : 0 < w)
    (hY : ENNReal.ofReal Y = S15.localCoreExcess (S15.localRho A U) Ab hole outer ε₁ w) :
    ENNReal.ofReal (q ^ e * u) *
        S15.localCoreExcess (S15.localRho A Ab) (Ab ∩ Kc) hole outer εc u ≤
      ENNReal.ofReal (q ^ e * (w * Y)) := by
  rw [hAK, ENNReal.ofReal_mul (pow_nonneg hq e), mul_assoc, S15.o15ex_core_unit _ _ _ _ _ hu,
    ENNReal.ofReal_mul (pow_nonneg hq e), ENNReal.ofReal_mul hw.le, hY,
    S15.o15ex_core_unit _ _ _ _ _ hw]
  gcongr
  exact S15.o15ex_core_le A hAU hole outer hε 1


/-! ## The per-centre window bound -/

open Classical in
/-- Splitting a failure count: more than `2δn` failures of `f ≤ t ∧ Q` give more than `δn` failures
of one of them. -/
theorem o15ex_split_count (n : ℕ) (f : ℕ → ℝ) (t : ℝ) (Q : ℕ → Prop) {δ δ' : ℝ}
    (hδ : δ' = 2 * δ)
    (h : δ' * n < (((Finset.range n).filter (fun k => ¬ (f k ≤ t ∧ Q k))).card : ℝ)) :
    δ * n < (((Finset.range n).filter (fun k => t < f k)).card : ℝ) ∨
      δ * n < (((Finset.range n).filter (fun k => ¬ Q k)).card : ℝ) := by
  have hcard : (((Finset.range n).filter (fun k => ¬ (f k ≤ t ∧ Q k))).card : ℝ) ≤
      (((Finset.range n).filter (fun k => t < f k)).card : ℝ) +
        (((Finset.range n).filter (fun k => ¬ Q k)).card : ℝ) := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    obtain ⟨hkn, hk⟩ := hk
    by_cases h1 : f k ≤ t
    · exact Or.inr ⟨hkn, fun h2 => hk ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hkn, lt_of_not_ge h1⟩
  subst hδ
  by_contra hno
  rw [not_or, not_lt, not_lt] at hno
  linarith [hno.1, hno.2]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The chain envelope at one middle-band centre** (O9's per-centre statement in density form).
From S15's chain data for `D` (any profile `cd` agreeing with `c` at positive radii): there is
`εc₀ > 0` such that for every `εc ∈ (0, εc₀]` there is an envelope constant `AHc` such that for
every window depth `N ≥ d + 1` there is `Cc` with: at every radius `R`, every `ε ∈ (0, 1/64)` and
every centre `R ≤ |x'|_∞ ≤ 2R`, more than a sixteenth of the window levels fail the envelope
`t18ChainEnv` with probability `≤ Cc e^{-(2d log 64 + 1)|Win(ε,R)|}`. -/
theorem o15ex_perCentre {p : Parameters} (D : Rule p) (c cd : ℝ → ℝ)
    (hcpos : ∀ r, 0 < r → 0 < c r) (hcd : ∀ r, 0 < r → cd r = c r)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : S15.AnnularDenseDataInput 1 (i11Law p) id (i11Metric D) (i11RawUnit p cd) ev) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ N : ℕ, p.d + 1 ≤ N → ∃ Cc : ℝ, ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        ∀ x' : Space p.d, R ≤ cubicalRadius x' → cubicalRadius x' ≤ 2 * R →
        i11Law p {ω | ¬ 16 * {j ∈ scaleWin ε R |
            ¬ t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R N) j}.ncard ≤
              (scaleWin ε R).ncard} ≤
          ENNReal.ofReal (Cc * Real.exp (-(2 * p.d * Real.log 64 + 1) * (scaleWin ε R).ncard)) := by
  have hprob := s19_normLGFLaw_prob p
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  obtain ⟨Ku, Cu, hKu, hCu, hdata⟩ := hdata
  have hinner : (0 : ℝ) < 1 / 128 := by norm_num
  have hs0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have houter : (1 / 128 : ℝ) < 2 * (Real.sqrt p.d + 1) := by linarith
  obtain ⟨κc, hκc, Lb, hblk⟩ := S15.annular_residue_block (d := p.d) (by omega) hinner houter
    (by norm_num : (1 : ℝ) < 2)
  set ℓ : ℕ := Lb + 1 with hℓdef
  have hℓ : 0 < ℓ := Nat.succ_pos _
  obtain ⟨κV, hdata⟩ := hdata ℓ hℓ
  set B₀ : ℝ := 2 * p.d * Real.log 64 + 1 with hB₀
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hB₀pos : 0 < B₀ := by positivity
  set amin : ℝ := max 1 (128 * (B₀ + (κV + 1) / 3)) with hamin
  refine ⟨Real.exp (-amin) / 2, by positivity, fun εc hεc hεc0 => ?_⟩
  set a : ℝ := Real.log ((1 + εc) / εc) with ha_def
  have hqa : εc / (1 + εc) = Real.exp (-a) := by
    rw [ha_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have ha_ge : amin ≤ a := by
    have h1 : Real.exp (-a) ≤ Real.exp (-amin) := by
      rw [← hqa]
      calc εc / (1 + εc) ≤ εc := div_le_self hεc.le (by linarith)
        _ ≤ Real.exp (-amin) := hεc0.trans (by linarith [Real.exp_pos (-amin)])
    have := Real.exp_le_exp.mp h1
    linarith
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ha_ge)
  have hrate : B₀ ≤ a * (1 / 128) - (κV + 1) / 3 := by
    have := le_max_right 1 (128 * (B₀ + (κV + 1) / 3))
    rw [← hamin] at this
    linarith
  obtain ⟨ε₁, hε₁0, hε₁q, M₁, Mt, hM₁, hMt, hdata⟩ := hdata a ha
  have hε₁c : ε₁ ≤ εc := by
    rw [← hqa, div_le_div_iff₀ (by linarith) (by linarith)] at hε₁q
    nlinarith
  obtain ⟨b₀, hb₀, hcapb⟩ := S15.exists_uniform_log_core_cap (t := 2 * (ℓ : ℝ) * 3)
    (K := 2 * (ℓ : ℝ)) (by positivity) (by positivity) hMt
  set cap : ℝ := Real.exp (b₀ + a) - 1 with hcapdef
  have hcap0 : 0 ≤ cap := by
    have := Real.add_one_le_exp (b₀ + a); rw [hcapdef]; linarith
  have hbcap : ∀ Z : Distribution p.d → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂(i11Law p) ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((2 : ℝ) * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b₀) 0)) ∂(i11Law p) ≤
          ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ))) :=
    fun Z hZ hZ0 hZM => hcapb (i11Law p) Z hZ hZ0 hZM
  refine ⟨Ku * cap, mul_nonneg hKu.le hcap0, fun N hN => ?_⟩
  set ρm : ℝ := 8 * (Real.sqrt p.d + 1) / 64 ^ N with hρmdef
  have hρm : 0 < ρm := by positivity
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata 0 ρm hρm
  have hCfin : Cinit ^ ((1 : ℝ) / 3) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCinit.ne).ne
  set Cg : ℝ := (Cinit ^ ((1 : ℝ) / 3)).toReal * Real.exp a with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set ε₂ : ℝ := 1 / 64 ^ (N + 3) with hε₂
  have hε₂pos : 0 < ε₂ := by positivity
  set N₀ : ℝ := (N : ℝ) + 4 with hN₀
  refine ⟨max (Cg + Cu) (Real.exp (B₀ * N₀)), fun R hR ε hε hε64 x' hx'1 hx'2 => ?_⟩
  set W := scaleWin ε R with hW
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε hR
  have hWcount := HigherDimLQGMetric.s4c_scaleWin_count hε hε64 hR
  by_cases hsmall : ε < ε₂
  · -- small `ε`: the chain from the window level `j₀` down past the bottom of the window
    set j₀ : ℤ := t18MesoLevel R N with hj₀
    set ρc : ℕ → ℝ := fun k => 4 * (64 : ℝ) ^ (j₀ - (k : ℤ)) with hρcdef
    have hρc : ∀ k : ℕ, ρc k = 4 * (64 : ℝ) ^ (j₀ - (k : ℤ)) := fun k => rfl
    have hρpos : ∀ k, 0 < ρc k := fun k => by rw [hρc]; positivity
    have hρle : ∀ k, ρc k ≤ ρc 0 := fun k => by
      rw [hρc k, hρc 0]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega))
        (by norm_num)
    obtain ⟨hj₀le, hj₀lt⟩ := o15ex_j0_bounds hR N
    have hpowN := o15ex_pow_ge (d := p.d) hN
    have h64N : (0 : ℝ) < 64 ^ N := by positivity
    have hρ0 : ρc 0 = 4 * (64 : ℝ) ^ j₀ := by rw [hρc]; simp
    have hs1 : 0 < Real.sqrt p.d + 1 := by linarith
    have hmarg : Real.sqrt p.d * ρc 0 + ρc 0 ≤ ρm * R / 2 := by
      rw [hρ0, hρmdef]
      have h1 : (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) ≤
          (Real.sqrt p.d + 1) * (4 * (R / 64 ^ N)) := by gcongr
      calc Real.sqrt p.d * (4 * (64 : ℝ) ^ j₀) + 4 * (64 : ℝ) ^ j₀
          = (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) := by ring
        _ ≤ (Real.sqrt p.d + 1) * (4 * (R / 64 ^ N)) := h1
        _ = 8 * (Real.sqrt p.d + 1) / 64 ^ N * R / 2 := by field_simp; ring
    have hlow : ρm * R / 128 < Real.sqrt p.d * ρc 0 + ρc 0 := by
      rw [hρ0, hρmdef]
      have h1 : (Real.sqrt p.d + 1) * (4 * (R / 64 ^ (N + 1))) <
          (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) := by gcongr
      calc 8 * (Real.sqrt p.d + 1) / 64 ^ N * R / 128
          = (Real.sqrt p.d + 1) * (4 * (R / 64 ^ (N + 1))) := by rw [pow_succ]; field_simp; ring
        _ < (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) := h1
        _ = _ := by ring
    have hρmR : ρm * R / 2 ≤ 3 * R / 4 := by
      rw [hρmdef]
      have h1 : 8 * (Real.sqrt p.d + 1) / 64 ^ N ≤ 1 / 4 := by
        rw [div_le_iff₀ h64N]; linarith
      nlinarith
    have hcl : ∀ y ∉ cappedConstraint (0 : Space p.d) R, ρm * R / 2 ≤ dist x' y :=
      fun y hy => hρmR.trans (o15ex_band_clearance hx'1 hx'2 y hy)
    obtain ⟨ξ, avg, c', U, Wb, F, Yret, Rr, A₀, v, hUK, hKU, hWann, hF, hloc, hc', hYretm, hdom,
      hret1, hretM, hRm, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA₀, hA₀0, hinit, htop, hunit⟩ :=
      hdata R hR x' ρc j₀ hρc hmarg hlow hcl
    -- Lemma 2.3 on the annular σ-field buffers, colours `k mod ℓ`
    let color : ℕ → Fin ℓ := fun i => ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
    have hblock : ∀ (I : Finset ℕ) (cc : Fin ℓ) (G : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cc), Measurable[restrictionSigma id (Wb i)] (G i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cc), G i ω ∂(i11Law p)) ≤
          ∏ i ∈ I.filter (fun i => color i = cc),
            (∫⁻ ω, (G i ω) ^ (2 : ℝ) ∂(i11Law p)) ^ (1 / (2 : ℝ)) := by
      intro I cc G hG
      have hfeq : I.filter (fun i => color i = cc) = I.filter (fun i => i % ℓ = (cc : ℕ)) :=
        Finset.filter_congr (fun i _ => by simp [color, Fin.ext_iff])
      rw [hfeq] at hG ⊢
      exact hblk (i11Law p) id hh x' (fun _ => x') ρc hρpos ℓ hℓ
        (fun cc i => S15.chain64_sep hρc (Nat.le_succ Lb) cc i)
        (fun i => by rw [sub_self, norm_zero]; exact mul_nonneg hκc.le (hρpos i).le) Wb hWann I cc
        G hG
    obtain ⟨Y, A, hY0, hA0, -, hYeq, -, hAs, hbound⟩ :=
      S15.capped_envelope_chain_density_intrinsic_of_cap (μ := i11Law p) (p := 2) (a := a)
        (δ := 1 / 128) (κV := κV) (Mt := Mt) (b := b₀) (Cinit := Cinit)
        (fun k => restrictionSigma id (Wb k))
        (fun k => restrictionSigma_le_ambient hh.measurable (Wb k)) hℓ color (by norm_num) ha
        hblock ev hev (i11Metric D) ξ ε₁ avg c' hc'
        (fun k => S15.annulusBox x' (ρc (k + 1)) (ρc k)) U
        (fun k => HigherDimLFPP.DGZ.cbox x' (ρc (k + 1)))
        (fun k => HigherDimLFPP.DGZ.obox x' (ρc k))
        (fun k => S15.isCompact_annulusBox x' (ρc (k + 1)) (ρc k))
        (fun k => HigherDimLFPP.DGZ.isClosed_cbox x' (ρc (k + 1)))
        (fun k => HigherDimLFPP.DGZ.isOpen_obox x' (ρc k)) F hF hloc Yret hdom hretM hb₀ hbcap
        Rr hRm hR0 hVlocal hgauss A₀ hA₀ hA₀0 hinit
    -- the retained cores are a.s. finite, so the cores are a.s. the `ofReal` of `Y`
    have hfin : ∀ k, ∀ᵐ ω ∂(i11Law p), Yret k ω < ∞ := by
      intro k
      refine ae_lt_top' (hYretm k) (ne_top_of_le_ne_top hM₁.ne ?_)
      simpa using hret1 k
    have hall : ∀ᵐ ω ∂(i11Law p), ∀ k, ENNReal.ofReal (Y (k + 1) ω) =
        S15.localCoreExcess (S15.localRho (i11Metric D ω) (U k))
          (S15.annulusBox x' (ρc (k + 1)) (ρc k))
          (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) (HigherDimLFPP.DGZ.obox x' (ρc k)) ε₁
          (c' k * Real.exp (ξ * avg k ω)) := by
      rw [ae_all_iff]
      intro k
      filter_upwards [hYeq k, hfin k] with ω h1 h2
      exact h1.resolve_right h2.ne
    -- the window lies below the window level, and the chain reaches its bottom
    set m : ℤ := ⌈Real.logb 64 (ε ^ 2 * R)⌉ with hm
    have hWIcc := HigherDimLQGMetric.s4c_scaleWin_eq_Icc hε hR
    have hWlt : ∀ j ∈ W, j < j₀ := by
      intro j hj
      have h1 : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have h2 : ε * R < (64 : ℝ) ^ j₀ := by
        calc ε * R < ε₂ * R := mul_lt_mul_of_pos_right hsmall hR
          _ ≤ R / 64 ^ (N + 1) := by
              rw [hε₂, one_div_mul_eq_div]
              exact div_le_div_of_nonneg_left hR.le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega))
          _ < _ := hj₀lt
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mp (h1.trans_lt h2)
    have hWge : ∀ j ∈ W, m ≤ j := by
      intro j hj
      have hj' : j ∈ scaleWin ε R := hj
      rw [hWIcc] at hj'
      exact hj'.1
    set n₂ : ℕ := (j₀ - m).toNat with hn₂
    set kOf : ℤ → ℕ := fun j => (j₀ - 1 - j).toNat with hkOf
    have hinj : Set.InjOn kOf W := by
      intro j hj j' hj' hjj
      have h1 := hWlt j hj
      have h2 := hWlt j' hj'
      simp only [kOf] at hjj
      omega
    have hkn : ∀ j ∈ W, kOf j < n₂ := by
      intro j hj
      have h1 := hWlt j hj
      have h2 := hWge j hj
      simp only [kOf, n₂]
      omega
    -- counting: `|W| ≤ n₂ ≤ 4 |W|`
    have hWn₂ : W.ncard ≤ n₂ := by
      have hss : W ⊆ Set.Icc m (j₀ - 1) := fun j hj => ⟨hWge j hj, by have := hWlt j hj; omega⟩
      refine (Set.ncard_le_ncard hss (Set.finite_Icc _ _)).trans ?_
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      simp only [n₂]
      omega
    set L : ℝ := Real.logb 64 ε⁻¹ with hL
    have hL3 : 3 < L := by
      have hi : (64 : ℝ) ^ 3 < ε⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hε]
        calc ε < ε₂ := hsmall
          _ ≤ 1 / 64 ^ 3 := by
              rw [hε₂]
              exact one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega))
          _ = ((64 : ℝ) ^ 3)⁻¹ := one_div _
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 64) (by positivity) hi
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
      rw [hL]; push_cast at this; linarith
    have hn₂L : (n₂ : ℝ) ≤ 2 * L := by
      have hj₀r : (j₀ : ℝ) ≤ Real.logb 64 R - N := by
        rw [hj₀]; unfold t18MesoLevel; push_cast
        linarith [Int.floor_le (Real.logb 64 R)]
      have hmr : Real.logb 64 R - 2 * L ≤ (m : ℝ) := by
        have h1 : Real.logb 64 (ε ^ 2 * R) = Real.logb 64 R - 2 * L := by
          rw [Real.logb_mul (by positivity) hR.ne', Real.logb_pow, hL, Real.logb_inv]
          push_cast; ring
        rw [← h1, hm]
        exact Int.le_ceil _
      rcases le_or_gt (j₀ - m) 0 with h | h
      · have h0 : n₂ = 0 := by simp only [n₂]; omega
        rw [h0]; push_cast; linarith
      · have h1 : ((n₂ : ℤ) : ℝ) = ((j₀ - m : ℤ) : ℝ) := by
          rw [hn₂, Int.toNat_of_nonneg h.le]
        push_cast at h1
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
    have hn : 16 * (1 / 64 : ℝ) * n₂ ≤ (W.ncard : ℝ) := by
      have := hWcount
      linarith
    -- the envelope at a window level from the chain at its index
    have hq0 : 0 ≤ εc / (1 + εc) := by positivity
    have hrad : ∀ k : ℕ, (4 : ℝ) * 64 ^ (j₀ - (k : ℤ) - 1) = ρc (k + 1) := fun k => by
      rw [hρc]; congr 2; push_cast; ring
    have hupos : ∀ (ω : Distribution p.d) (r : ℝ), 0 < r → 0 < i11RawUnit p c r x' ω :=
      fun ω r hr => mul_pos (hcpos r hr) (Real.exp_pos _)
    have hwpos : ∀ k ω, 0 < c' k * Real.exp (ξ * avg k ω) :=
      fun k ω => mul_pos (hc' k) (Real.exp_pos _)
    have himp : ∀ (ω : Distribution p.d) (j : ℤ), j ∈ W →
        (A (kOf j + 1) ω ≤ Real.exp (b₀ + a) - 1 ∧ ∀ z : Space p.d,
          cubicalRadius (z - x') < 1 * (ρc (kOf j + 1) / 4) →
            v (kOf j + 1) ω ≤ Ku * i11RawUnit p cd (ρc (kOf j + 1) / 4) z ω) →
        ((∀ k, ENNReal.ofReal (Y (k + 1) ω) =
          S15.localCoreExcess (S15.localRho (i11Metric D ω) (U k))
            (S15.annulusBox x' (ρc (k + 1)) (ρc k))
            (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) (HigherDimLFPP.DGZ.obox x' (ρc k)) ε₁
            (c' k * Real.exp (ξ * avg k ω))) →
          t18ChainEnv p D c εc (Ku * cap) R ω x' j₀ j) := by
      intro ω j hjW hcg hωG
      obtain ⟨hAcap, hug⟩ := hcg
      have hjlt := hWlt j hjW
      have hnk : (j₀ - j).toNat = kOf j + 1 := by simp only [kOf]; omega
      unfold t18ChainEnv
      rw [hnk]
      refine le_trans (Finset.sum_le_sum (g := fun k => ENNReal.ofReal ((εc / (1 + εc)) ^
        (kOf j + 1 - 1 - k) * ((c' k * Real.exp (ξ * avg k ω)) * Y (k + 1) ω))) fun k _ => ?_) ?_
      · rw [hrad k, ← hρc k]
        exact o15ex_term_le (i11Metric D ω) (o15ex_annulus_subset hρpos hρle hmarg hcl k) (hKU k)
          hε₁c _ hq0 (hupos ω _ (by positivity)) (hwpos k ω) (hωG k)
      have hsum := ENNReal.ofReal_sum_of_nonneg (s := Finset.range (kOf j + 1))
        (f := fun k => (εc / (1 + εc)) ^ (kOf j + 1 - 1 - k) *
          ((c' k * Real.exp (ξ * avg k ω)) * Y (k + 1) ω))
        (fun k _ => mul_nonneg (pow_nonneg hq0 _) (mul_nonneg (hwpos k ω).le (hY0 _ _)))
      rw [← hsum]
      refine ENNReal.ofReal_le_ofReal ((o15ex_env_sum_le hq0 hqa.le
        (fun k => c' k * Real.exp (ξ * avg k ω)) (fun k => v k ω) (fun k => Rr k ω)
        (fun k => Y k ω) (fun k => A k ω) (fun k => hvu k ω) (fun k => hv0 k ω) (fun k => hY0 k ω)
        (fun k => hA0 k ω) (fun k => hvR k ω) (fun k => hAs ω k) (kOf j + 1)).trans ?_)
      have hρn : ρc (kOf j + 1) / 4 = (64 : ℝ) ^ j := by
        rw [hρc]
        have : j₀ - ((kOf j + 1 : ℕ) : ℤ) = j := by simp only [kOf]; omega
        rw [this]; ring
      have hv := hug x' (by
        rw [sub_self]; simp only [cubicalRadius, PiLp.zero_apply]
        rw [show (fun _ : Fin p.d => (0 : ℝ)) = 0 from rfl, norm_zero]
        exact mul_pos one_pos (div_pos (hρpos _) (by norm_num)))
      rw [hρn] at hv
      have hsu : i11RawUnit p cd ((64 : ℝ) ^ j) x' ω = i11RawUnit p c ((64 : ℝ) ^ j) x' ω := by
        simp only [i11RawUnit]; rw [hcd _ (zpow_pos (by norm_num) _)]
      rw [hsu] at hv
      have hs0 : 0 ≤ i11RawUnit p c ((64 : ℝ) ^ j) x' ω :=
        (hupos ω _ (zpow_pos (by norm_num) _)).le
      calc v (kOf j + 1) ω * A (kOf j + 1) ω
          ≤ (Ku * i11RawUnit p c ((64 : ℝ) ^ j) x' ω) * cap :=
            mul_le_mul hv hAcap (hA0 _ _) (mul_nonneg hKu.le hs0)
        _ = Ku * cap * i11RawUnit p c ((64 : ℝ) ^ j) x' ω := by ring
    -- window failures → chain failures → envelope or unit failures
    have hsub2 := S15.window_bad_subset_chain_bad
      (good := fun ω j => (∀ k, ENNReal.ofReal (Y (k + 1) ω) =
          S15.localCoreExcess (S15.localRho (i11Metric D ω) (U k))
            (S15.annulusBox x' (ρc (k + 1)) (ρc k))
            (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) (HigherDimLFPP.DGZ.obox x' (ρc k)) ε₁
            (c' k * Real.exp (ξ * avg k ω))) →
          t18ChainEnv p D c εc (Ku * cap) R ω x' j₀ j)
      (chainGood := fun ω k => A (k + 1) ω ≤ Real.exp (b₀ + a) - 1 ∧ ∀ z : Space p.d,
          cubicalRadius (z - x') < 1 * (ρc (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * i11RawUnit p cd (ρc (k + 1) / 4) z ω)
      (W := W) kOf hinj n₂ hkn himp hn
    set S1 : Set (Distribution p.d) := {ω | (1 / 128 : ℝ) * n₂ < (((Finset.range n₂).filter
      (fun k => Real.exp (b₀ + a) - 1 < A (k + 1) ω)).card : ℝ)} with hS1
    set S2 : Set (Distribution p.d) := {ω | (1 / 128 : ℝ) * n₂ < (((Finset.range n₂).filter
      (fun k => ¬ ∀ z : Space p.d, cubicalRadius (z - x') < 1 * (ρc (k + 1) / 4) →
        v (k + 1) ω ≤ Ku * i11RawUnit p cd (ρc (k + 1) / 4) z ω)).card : ℝ)} with hS2
    refine le_trans (measure_mono_ae ?_) (le_trans (measure_mono
      ((hsub2.trans ?_ : _ ⊆ S1 ∪ S2))) ?_)
    · filter_upwards [hall] with ω hωG hω
      refine fun hle => hω (le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_ ?_)) hle)
      · intro j hj
        exact ⟨hj.1, fun h => hj.2 (h hωG)⟩
      · exact hWfin.subset fun j hj => hj.1
    · intro ω hω
      simp only [mem_ofPred_eq] at hω
      rcases o15ex_split_count n₂ (fun k => A (k + 1) ω) _ _ (δ := 1 / 128) (by norm_num) hω
        with h | h
      · exact Or.inl h
      · exact Or.inr h
    · calc i11Law p (S1 ∪ S2) ≤ i11Law p S1 + i11Law p S2 := measure_union_le _ _
        _ ≤ ENNReal.ofReal (Cg * Real.exp (-B₀ * n₂)) +
            ENNReal.ofReal (Cu * Real.exp (-B₀ * n₂)) := by
          refine add_le_add ((hbound n₂).trans ?_) (hunit n₂)
          rw [hCg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hCfin]
          have hle : -(a * (1 / 128) - (κV + 1) / 3) * (n₂ : ℝ) ≤ -B₀ * n₂ := by
            have := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂)
            linarith
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle))
            bot_le
        _ = ENNReal.ofReal ((Cg + Cu) * Real.exp (-B₀ * n₂)) := by
          rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCu (Real.exp_pos _).le), add_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hWr : (W.ncard : ℝ) ≤ n₂ := by exact_mod_cast hWn₂
          have h1 : Real.exp (-B₀ * n₂) ≤ Real.exp (-B₀ * W.ncard) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul (le_max_left _ _) h1 (Real.exp_pos _).le
            ((add_nonneg hCg0 hCu).trans (le_max_left _ _))
  · -- large `ε`: the window is short and the bound is trivial
    push Not at hsmall
    have hWle : (W.ncard : ℝ) ≤ N₀ := by
      have h1 := S15.ncard_scaleWin_le hε (by linarith) hR
      have h2 : Real.logb 64 ε⁻¹ ≤ N + 3 := by
        have hi : ε⁻¹ ≤ (64 : ℝ) ^ (N + 3) := by
          rw [inv_le_comm₀ hε (by positivity)]
          simpa [hε₂, one_div] using hsmall
        calc Real.logb 64 ε⁻¹ ≤ Real.logb 64 ((64 : ℝ) ^ (N + 3)) :=
              Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hε) hi
          _ = N + 3 := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
      rw [hN₀]; linarith
    calc i11Law p _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) *
            Real.exp (B₀ * (W.ncard - N₀))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
          simp
      _ ≤ ENNReal.ofReal (max (Cg + Cu) (Real.exp (B₀ * N₀)) * Real.exp (-B₀ * W.ncard)) := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : Real.exp (B₀ * (W.ncard - N₀)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hB₀pos.le (by linarith))
          have h4 : 0 ≤ Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) := by positivity
          calc Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) * Real.exp (B₀ * (W.ncard - N₀))
              ≤ Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) * 1 :=
                mul_le_mul_of_nonneg_left h3 h4
            _ ≤ _ := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ## The union over the grid of centres, and the chain member's bound -/

/-- A grid point of mesh `u` with `|·|_∞ ≤ B` has index in `{-⌈B/u⌉,…,⌈B/u⌉}^d`. -/
theorem o15ex_gridIndex_mem {d : ℕ} {u B : ℝ} (hu : 0 < u) {k : Fin d → ℤ}
    (hk : cubicalRadius (gridPoint u k) ≤ B) : k ∈ gridIndex d ⌈B / u⌉₊ := by
  rw [gridIndex, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 := norm_le_pi_norm (fun j : Fin d => (gridPoint u k) j) i
  rw [Real.norm_eq_abs] at h1
  have h2 : (gridPoint u k) i = (k i : ℝ) * u := rfl
  rw [h2] at h1
  have h3 : |(k i : ℝ)| ≤ B / u := by
    rw [le_div_iff₀ hu]
    calc |(k i : ℝ)| * u = |(k i : ℝ) * u| := by rw [abs_mul, abs_of_pos hu]
      _ ≤ B := h1.trans hk
  have h5 := abs_le.mp (h3.trans (Nat.le_ceil (B / u)))
  constructor
  · have : ((-(⌈B / u⌉₊ : ℤ) : ℤ) : ℝ) ≤ ((k i : ℤ) : ℝ) := by push_cast; linarith [h5.1]
    exact_mod_cast this
  · have : ((k i : ℤ) : ℝ) ≤ (((⌈B / u⌉₊ : ℕ) : ℤ) : ℝ) := by push_cast; linarith [h5.2]
    exact_mod_cast this

open Classical in
/-- **The chain member's bound from the per-centre bound** (the union over the `(8/ε²+3)^d` grid
centres, as in `s18CappedSpanEnvelope_of_chainDensity`): a per-centre bound at rate
`2d log 64 + 1` gives `O15ExChainBound`. -/
theorem o15ex_chainBound_of_perCentre {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ)
    (N : ℕ) (Cc : ℝ)
    (hpc : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
      ∀ x' : Space p.d, R ≤ cubicalRadius x' → cubicalRadius x' ≤ 2 * R →
      i11Law p {ω | ¬ 16 * {j ∈ scaleWin ε R |
          ¬ t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R N) j}.ncard ≤
            (scaleWin ε R).ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(2 * p.d * Real.log 64 + 1) * (scaleWin ε R).ncard))) :
    O15ExChainBound p D c εc AHc N := by
  have hprob := s19_normLGFLaw_prob p
  intro pUp hpUp
  set B : ℝ := 2 * p.d * Real.log 64 + 1 with hB
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  set K : ℝ := 11 ^ p.d * Real.exp (2 * p.d * Real.log 64) * max Cc 0 with hK
  have hK0 : 0 ≤ K := by positivity
  have h192 : 0 ≤ 192 * K / pUp := by positivity
  set T : ℝ := Real.log (192 * K / pUp + 1) with hT
  have hT0 : 0 ≤ T := Real.log_nonneg (by linarith)
  have hKT : K * Real.exp (-T) ≤ pUp / 192 := by
    rw [Real.exp_neg, hT, Real.exp_log (by linarith), ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (192 * K / pUp + 1) * pUp = 192 * K + pUp := by field_simp
    nlinarith
  refine ⟨Real.exp (-(T + 1) * Real.log 64), Real.exp_pos _, fun ε hε R hR => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have hε64 : ε < 1 / 64 := by
    calc ε < Real.exp (-(T + 1) * Real.log 64) := hεlt
      _ ≤ Real.exp (-Real.log 64) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / 64 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  set W := scaleWin ε R with hW
  have hWT : T ≤ W.ncard := by
    have hcount := HigherDimLQGMetric.s4c_scaleWin_count hε0 hε64 hR
    have : T + 1 < Real.logb 64 ε⁻¹ := by
      rw [Real.logb, Real.log_inv, lt_div_iff₀ hlog64]
      have := Real.log_lt_log hε0 hεlt
      rw [Real.log_exp] at this
      linarith
    linarith
  -- the grid of centres in the middle band
  set u : ℝ := ε ^ 2 * R / 2 with hu
  have hu0 : 0 < u := by positivity
  set M : ℕ := ⌈2 * R / u⌉₊ with hM
  set G := (gridIndex p.d M).filter (fun k => R ≤ cubicalRadius (gridPoint u k) ∧
    cubicalRadius (gridPoint u k) ≤ 2 * R) with hG
  have hsub : t18ExChainD p D c εc AHc N ε R ⊆ ⋃ k ∈ G, {ω | ¬ 16 * {j ∈ W |
      ¬ t18ChainEnv p D c εc AHc R ω (gridPoint u k) (t18MesoLevel R N) j}.ncard ≤ W.ncard} := by
    intro ω hω
    simp only [t18ExChainD, mem_ofPred_eq, not_forall] at hω
    obtain ⟨x', hx', hbad⟩ := hω
    obtain ⟨⟨k, rfl⟩, h1, h2⟩ := hx'
    simp only [mem_iUnion]
    refine ⟨k, ?_, hbad⟩
    rw [hG, Finset.mem_filter]
    exact ⟨o15ex_gridIndex_mem hu0 h2, h1, h2⟩
  -- the number of centres
  have hcard : (G.card : ℝ) ≤ 11 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
    have hGc : (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ p.d := by
      rw [← gridIndex_card]
      exact_mod_cast Finset.card_filter_le _ _
    have hε1' : 1 ≤ (ε⁻¹) ^ 2 := by
      have : 1 ≤ ε⁻¹ := by rw [one_le_inv₀ hε0]; linarith
      nlinarith
    have h2M : 2 * (M : ℝ) + 1 ≤ 11 * (ε⁻¹) ^ 2 := by
      have hM2 : (M : ℝ) ≤ 2 * R / u + 1 := by
        rw [hM]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * R / u by positivity)]
      have hRu : 2 * R / u = 4 * (ε⁻¹) ^ 2 := by
        rw [hu]; field_simp; ring
      rw [hRu] at hM2
      linarith
    have hinv := inv_le_exp_scaleWin hε0 hε64 hR
    have hpow : ((ε⁻¹) ^ 2) ^ p.d ≤ Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
      have h1 : (ε⁻¹) ^ 2 ≤ Real.exp ((W.ncard + 1) * Real.log 64) ^ 2 :=
        pow_le_pow_left₀ (inv_pos.mpr hε0).le hinv 2
      have h2 := pow_le_pow_left₀ (by positivity) h1 p.d
      calc ((ε⁻¹) ^ 2) ^ p.d ≤ (Real.exp ((W.ncard + 1) * Real.log 64) ^ 2) ^ p.d := h2
        _ = Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
            rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ p.d := hGc
      _ ≤ (11 * (ε⁻¹) ^ 2) ^ p.d := pow_le_pow_left₀ (by positivity) h2M p.d
      _ = 11 ^ p.d * ((ε⁻¹) ^ 2) ^ p.d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmeas : i11Law p (t18ExChainD p D c εc AHc N ε R) ≤
      ENNReal.ofReal (K * Real.exp (-(W.ncard : ℝ))) := by
    calc i11Law p (t18ExChainD p D c εc AHc N ε R) ≤ i11Law p (⋃ k ∈ G, _) := measure_mono hsub
      _ ≤ ∑ k ∈ G, i11Law p _ := measure_biUnion_finset_le G _
      _ ≤ ∑ k ∈ G, ENNReal.ofReal (max Cc 0 * Real.exp (-B * W.ncard)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [hG, Finset.mem_filter] at hk
          refine (hpc R hR ε hε0 hε64 (gridPoint u k) hk.2.1 hk.2.2).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_pos _).le)
      _ = ENNReal.ofReal (G.card * (max Cc 0 * Real.exp (-B * W.ncard))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hX : 0 ≤ max Cc 0 * Real.exp (-B * W.ncard) :=
            mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
          calc (G.card : ℝ) * (max Cc 0 * Real.exp (-B * W.ncard))
              ≤ 11 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                  (max Cc 0 * Real.exp (-B * W.ncard)) := mul_le_mul_of_nonneg_right hcard hX
            _ = K * Real.exp (-(W.ncard : ℝ)) := by
                have : Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                    Real.exp (-B * W.ncard) =
                    Real.exp (2 * p.d * Real.log 64) * Real.exp (-(W.ncard : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add, hB]; congr 1; ring
                calc 11 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                      (max Cc 0 * Real.exp (-B * W.ncard))
                    = 11 ^ p.d * max Cc 0 * (Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                      Real.exp (-B * W.ncard)) := by ring
                  _ = _ := by rw [this, hK]; ring
  have hfin : K * Real.exp (-(W.ncard : ℝ)) ≤ pUp / 192 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK0).trans hKT
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hmeas.trans (ENNReal.ofReal_le_ofReal hfin))

/-- **The chain member's bound (O9 in its corrected form), from `0 < Q p` alone.** For a canonical
`PreStrong` rule `D` and a rescaling profile `c` of `D`: there is `εc₀ > 0` such that for every
`εc ∈ (0, εc₀]` there is an envelope constant `AHc ≥ 0` with `O15ExChainBound p D c εc AHc N` at
every window depth `N ≥ d + 1`. -/
theorem o15ex_chainBound (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ N : ℕ, p.d + 1 ≤ N → O15ExChainBound p D c εc AHc N := by
  obtain ⟨εc₀, hεc₀, H⟩ := o15ex_perCentre D c (o15exPos c) (fun r hr => (hc r hr).1)
    (fun r hr => o15exPos_eq hc hr) _ (s21_lscCode_ev_lsc p.d) (o15ex_denseData p hQ hD hDpre hc)
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨AHc, hAHc, fun N hN => ?_⟩
  obtain ⟨Cc, hCc⟩ := H N hN
  exact o15ex_chainBound_of_perCentre D c εc AHc N Cc hCc

/-- **The common event's bound `hEx` with no open input** (O15-Ex's assembly): for a canonical
`PreStrong` rule `D` and a rescaling profile `c` of `D`, from `0 < Q p` alone — the macro member
(O15), the local-buffer shell (O10 at `r₀ = r₁ R`), the lower unit range (D3c-hlo) and the chain
member in density form (`o15ex_chainBound`, for `εc ≤ εc₀` and window depth `Nc ≥ d + 1`) give
`(i11Law p).real (t18ExR5 …) ≤ pUp/48`. -/
theorem o15ex_hEx_final (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hprof : I11RescalingProfile p D c) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
    ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 1 ≤ lam ∧ 0 < θ ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Nc : ℕ, p.d + 1 ≤ Nc →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18ExR5 p D c ℓ C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀) (⌈θ * N⌉₊ - k₀) N N
            εc AHc Nc (t18pdc3cB0 p) ε R) ≤ pUp / 48 := by
  obtain ⟨εc₀, hεc₀, hch⟩ := o15ex_chainBound p hQ hD hDpre hprof
  obtain ⟨C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, H⟩ :=
    o15ex_hEx_self p hQ hD hDpre hprof
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, hch⟩ := hch εc hεc hεc₀'
  refine ⟨AHc, hAHc, C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, fun pUp hpUp => ?_⟩
  obtain ⟨ℓ, hℓ, N₀, HN⟩ := H pUp hpUp
  exact ⟨ℓ, hℓ, N₀, fun N hN Nc hNc => HN N hN εc AHc Nc (hch Nc hNc)⟩

end PositiveQMetric

end

#print axioms PositiveQMetric.o15ex_denseData
#print axioms PositiveQMetric.o15ex_env_sum_le
#print axioms PositiveQMetric.o15ex_j0_bounds
#print axioms PositiveQMetric.o15ex_pow_ge
#print axioms PositiveQMetric.o15ex_band_clearance
#print axioms PositiveQMetric.o15ex_annulus_subset
#print axioms PositiveQMetric.o15ex_term_le
#print axioms PositiveQMetric.o15ex_split_count
#print axioms PositiveQMetric.o15ex_perCentre
#print axioms PositiveQMetric.o15ex_gridIndex_mem
#print axioms PositiveQMetric.o15ex_chainBound_of_perCentre
#print axioms PositiveQMetric.o15ex_chainBound
#print axioms PositiveQMetric.o15ex_hEx_final
