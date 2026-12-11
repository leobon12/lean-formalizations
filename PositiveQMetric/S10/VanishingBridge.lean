import PositiveQMetric.S10.LowEvent
import PositiveQMetric.S10.Parameters
import PositiveQMetric.S10.MomentConvergence
import PositiveQMetric.S10.BoundedComparison
import PositiveQMetric.S06.ExponentGap

/-!
# SV-10.6: the hypothetical record sequence produces a vanishing bridge

Paper, proof of Theorem 10.3, text lines 2027–2064 (PDF pp. 37–38), equations
(10.4)–(10.6). The structure is the §6 network collapse
(`s06_no_exponent_gap`), with the cutoff `n` replaced by the record size
`s = 1 + log R_n` and with a convergence-in-probability conclusion instead of a
contradiction.

Parameters are fixed in the source order: first `τ, ε₁, ε` (hypotheses
`hτs, hε₁s, hετ`), then the record sequence `N`, the sizes `s`, the objective
`F` and all constants of the low event (`L, c₀`, SV-10.4) and of the
concentration (9.8) (`Cc, bc, κ₀`); **only then**, inside the proof, the fixed
penalty `λ` and `m_j = ⌊s_j/λ⌋`. The targets are chosen by SV-10.4 for the pair
sequence `(N_j, m_j)` and do not depend on `λ`.

Hypotheses are exactly earlier outputs:
* `hFm, hF2, hFi` — SV-06.7 (measurability, `F ≥ 2C_n`, integrable `log F`);
* `hconc` — (9.8), SV-09.23, valid for `m ≤ κ₀ s`;
* `hlow` — SV-10.4 / (10.2) (this packet, `S10/LocalizedLowEvent.lean`);
* `hext` — the deterministic extraction of SV-06.15 (section point with barrier
  `≤ 2τm` in each marked target, and a network path of length `≤ F + C_n`);
* `hattach` — Lemma 5.5 in §7 units at a deterministic center (SV-07.8), used
  only for the two selected centers.
The penalty bound uses the floor inequality `s/λ < m+1` explicitly; vanishing
graph mass alone is not used to bound the barriers.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- Mean bookkeeping in SV-10.6: with `m ≤ s/λ`, `2C₁/√λ ≤ g/4`,
`C₁/λ ≤ g/4` and `s ≥ max(λ², λ, 4C₁/g)`, the right side of (10.5) is at most
`(ε + 3g/4) s`. -/
theorem s10_aux_mean {s m lam ε g C₁ : ℝ} (hg : 0 < g) (hC₁ : 0 < C₁)
    (hlam1 : 1 ≤ lam) (hlamsq : (8 * C₁ / g) ^ 2 ≤ lam) (hlamlin : 4 * C₁ / g ≤ lam)
    (hε : 0 ≤ ε) (hm0 : 0 ≤ m) (hm : m ≤ s / lam)
    (hs1 : lam ^ 2 ≤ s) (hs2 : lam ≤ s) (hs3 : 4 * C₁ / g ≤ s) :
    lam * ε * m + C₁ * Real.sqrt ((s + lam ^ 2) * (m + 1)) + C₁ * m + C₁ ≤
      (ε + 3 * g / 4) * s := by
  have hlam : 0 < lam := by linarith
  have hspos : 0 < s := by linarith
  have hms : lam * m ≤ s := by rw [le_div_iff₀ hlam] at hm; linarith
  have h1 : lam * ε * m ≤ ε * s := by
    have : lam * ε * m = ε * (lam * m) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hms hε
  have hsl : 1 ≤ s / lam := by rw [le_div_iff₀ hlam]; linarith
  have hprod : (s + lam ^ 2) * (m + 1) ≤ 4 * s ^ 2 / lam := by
    have ha : s + lam ^ 2 ≤ 2 * s := by linarith
    have hb : m + 1 ≤ 2 * (s / lam) := by linarith
    calc (s + lam ^ 2) * (m + 1) ≤ (2 * s) * (2 * (s / lam)) :=
          mul_le_mul ha hb (by linarith) (by linarith)
      _ = 4 * s ^ 2 / lam := by field_simp; ring
  have hsqrtlam : 8 * C₁ / g ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hlamsq
  have hsl' : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq : Real.sqrt ((s + lam ^ 2) * (m + 1)) ≤ 2 * s / Real.sqrt lam := by
    calc Real.sqrt ((s + lam ^ 2) * (m + 1)) ≤ Real.sqrt (4 * s ^ 2 / lam) :=
          Real.sqrt_le_sqrt hprod
      _ = 2 * s / Real.sqrt lam := by
        rw [Real.sqrt_div' _ hlam.le, show 4 * s ^ 2 = (2 * s) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
  have h2 : C₁ * Real.sqrt ((s + lam ^ 2) * (m + 1)) ≤ g / 4 * s := by
    have hk : C₁ * (2 * s / Real.sqrt lam) ≤ g / 4 * s := by
      rw [show C₁ * (2 * s / Real.sqrt lam) = 2 * C₁ * s / Real.sqrt lam by ring,
        div_le_iff₀ hsl']
      have := (div_le_iff₀ hg).mp hsqrtlam
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsq hC₁.le).trans hk
  have h3 : C₁ * m ≤ g / 4 * s := by
    have : C₁ * m ≤ C₁ * (s / lam) := mul_le_mul_of_nonneg_left hm hC₁.le
    have hc : C₁ * (s / lam) ≤ g / 4 * s := by
      rw [show C₁ * (s / lam) = C₁ * s / lam by ring, div_le_iff₀ hlam]
      have := (div_le_iff₀ hg).mp hlamlin
      nlinarith
    linarith
  have h4 : C₁ ≤ g / 4 * s := by
    have := (div_le_iff₀ hg).mp hs3; linarith
  nlinarith

/-- Concentration bookkeeping: for `s ≥ λ²` and `τ<1`, the (9.8) tail at
`u = τs/4` is at most `Cc exp(-(bc τ²/48) s)`. -/
theorem s10_aux_tail {s lam τ Cc bc : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hCc : 0 ≤ Cc)
    (hbc : 0 < bc) (hs : lam ^ 2 ≤ s) (hspos : 0 < s) :
    Cc * Real.exp (-bc * (τ * s / 4) ^ 2 / (s + lam ^ 2 + τ * s / 4)) ≤
      Cc * Real.exp (-(bc * τ ^ 2 / 48) * s) := by
  apply mul_le_mul_of_nonneg_left _ hCc
  apply Real.exp_le_exp.mpr
  have hden : 0 < s + lam ^ 2 + τ * s / 4 := by positivity
  have hden3 : s + lam ^ 2 + τ * s / 4 ≤ 3 * s := by nlinarith
  rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden]
  have : bc * τ ^ 2 / 48 * s * (s + lam ^ 2 + τ * s / 4) ≤ bc * τ ^ 2 / 48 * s * (3 * s) :=
    mul_le_mul_of_nonneg_left hden3 (by positivity)
  nlinarith

/-- Exponential decay along `s → ∞`. -/
theorem s10_eventually_exp_small {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l atTop) {c K a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ j in l, K * Real.exp (-c * s j) ≤ a := by
  have h : Tendsto (fun j => K * Real.exp (-c * s j)) l (𝓝 0) := by
    have h1 : Tendsto (fun j => Real.exp (-c * s j)) l (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop hc)
      simpa only [Function.comp_def, neg_mul] using this
    simpa using h1.const_mul K
  exact h.eventually (ge_mem_nhds ha)

set_option maxHeartbeats 1000000 in
/-- **SV-10.6, the vanishing bridge in probability.** Along the record
sequence, for a fixed penalty `λ` (chosen after all other constants) and
`m_j = ⌊s_j/λ⌋`, there are deterministic targets `t j` from SV-10.4 such that
`D_{N_j}(z_{0,j}, z_{1,j})/B_{N_j} → 0` in probability, where `z_{i,j}` are
the target centers. The parameter constraints are the paper's:
`0<τ<min(1/16, Q log 2/32)`, `ε₁ < ξQ log 2/4`, `ε < τ/4`. -/
theorem s10_vanishing_bridge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ X : Type*} [Nonempty Θ]
    {ξ Q τ ε₁ ε : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ1 : τ < 1 / 16)
    (hτQ : τ < Q * Real.log 2 / 32) (hε₁s : ε₁ < ξ * Q * Real.log 2 / 4)
    (hε : 0 < ε) (hετ : ε < τ / 4)
    (Cn B : ℕ → ℝ) (hC : ∀ n, 0 < Cn n)
    (N : ℕ → ℕ) (hN : StrictMono N) (s : ℕ → ℝ)
    (hsB : ∀ j, B (N j) = Real.exp (s j - 1) * Cn (N j))
    (hs : Tendsto s atTop atTop) (hsn : Tendsto (fun j => s j / N j) atTop (𝓝 0))
    (adm : ℕ → Θ → Prop) (F : Θ → ℕ → ℕ → ℝ → Ω → ℝ)
    (hFm : ∀ t n m lam, Measurable (F t n m lam))
    (hF2 : ∀ t n m lam ω, 2 * Cn n ≤ F t n m lam ω)
    (hFi : ∀ t n m lam, adm m t → Integrable (fun ω => Real.log (F t n m lam ω / Cn n)) P)
    {Cc bc κ₀ : ℝ} (hCc : 1 ≤ Cc) (hbc : 0 < bc) (hκ₀ : 0 < κ₀)
    (hconc : ∀ (j : ℕ) (t : Θ) (m : ℕ) (lam : ℝ), adm m t → (m : ℝ) ≤ κ₀ * s j → 1 ≤ lam →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < |Real.log (F t (N j) m lam ω / Cn (N j)) -
          ∫ ω', Real.log (F t (N j) m lam ω' / Cn (N j)) ∂P|} ≤
          ENNReal.ofReal (Cc * Real.exp (-bc * u ^ 2 / (s j + lam ^ 2 + u))))
    {L c₀ : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c₀)
    (hlow : ∀ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop →
      Tendsto (fun j => (mSeq j : ℝ) / N j) atTop (𝓝 0) →
      ∀ᶠ j in atTop, ∃ t : Θ, adm (mSeq j) t ∧ ∀ lam : ℝ, 1 ≤ lam →
        ENNReal.ofReal (Real.exp (-c₀ * mSeq j)) ≤
          P {ω | F t (N j) (mSeq j) lam ω ≤
            Cn (N j) * (L + 2 * Real.exp (lam * ε * mSeq j))})
    (center : Θ → Fin 2 → X) (target : Θ → Fin 2 → Set X)
    (Dist : ℕ → X → X → Ω → ℝ≥0∞) (Zb : ℕ → ℕ → X → X → Ω → ℝ)
    (htri : ∀ n x y w ω, Dist n x w ω ≤ Dist n x y ω + Dist n y w ω)
    (hsymm : ∀ n x y ω, Dist n x y ω = Dist n y x ω)
    (hext : ∀ (t : Θ) (n m : ℕ) (lam : ℝ) (ω : Ω), 1 ≤ lam → 0 < τ * m →
      lam⁻¹ * Real.log ((F t n m lam ω + Cn n) / Cn n) ≤ τ * m →
      ∃ x : Fin 2 → X, (∀ i, x i ∈ target t i ∧ Zb m n (center t i) (x i) ω ≤ 2 * τ * m) ∧
        Dist n (x 0) (x 1) ω ≤ ENNReal.ofReal (F t n m lam ω + Cn n))
    (hattach : ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ t, adm m t → ∀ i,
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - a ≤ P.real E ∧ ∀ ω ∈ E, ∀ x ∈ target t i,
        ∀ u : ℝ, 0 ≤ u → Zb m n (center t i) x ω ≤ u →
          Dist n x (center t i) ω ≤
            ENNReal.ofReal (B n * Real.exp (-(ξ * Q * Real.log 2 - ε₁) * m + ξ * u))) :
    ∃ (lam : ℝ) (t : ℕ → Θ), 1 ≤ lam ∧
      (∀ᶠ j in atTop, adm ⌊s j / lam⌋₊ (t j)) ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun j => P {ω | ENNReal.ofReal (η * B (N j)) <
        Dist (N j) (center (t j) 0) (center (t j) 1) ω}) atTop (𝓝 0) := by
  classical
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set g := τ / 4 - ε with hgdef
  have hg : 0 < g := by rw [hgdef]; linarith
  have hg1 : g < 1 := by rw [hgdef]; linarith
  -- SV-10.5: one mean constant for every `λ, s, m`
  obtain ⟨C₁, hC₁, hmean⟩ := s10_bernstein_mean_bound_uniform (Ω := Ω) (μ := P)
    hL hc₀ hCc hbc
  -- the fixed penalty, chosen only now
  set lam : ℝ := max (max 1 (2 / κ₀)) (max ((8 * C₁ / g) ^ 2) (4 * C₁ / g)) with hlamdef
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans (le_max_left _ _)
  have hlamκ : 2 / κ₀ ≤ lam := (le_max_right _ _).trans (le_max_left _ _)
  have hlamsq : (8 * C₁ / g) ^ 2 ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlamlin : 4 * C₁ / g ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  have hlam : 0 < lam := by linarith
  set m : ℕ → ℕ := fun j => ⌊s j / lam⌋₊ with hmdef
  have hmle : ∀ j, 0 ≤ s j → (m j : ℝ) ≤ s j / lam := fun j hj => Nat.floor_le (by positivity)
  have hmge : ∀ j, s j / lam - 1 ≤ (m j : ℝ) := fun j => by
    have := Nat.lt_floor_add_one (s j / lam); simp only [hmdef]; linarith
  have hslam : Tendsto (fun j => s j / lam) atTop atTop := hs.atTop_div_const hlam
  have hmtend : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp hslam) ((b : ℝ) + 1)
    refine ⟨J, fun j hj => ?_⟩
    have := hmge j; have := hJ j hj
    exact_mod_cast (show (b : ℝ) ≤ m j by linarith)
  have hNpos : ∀ᶠ j in atTop, (0 : ℝ) < N j :=
    (tendsto_natCast_atTop_atTop.comp hN.tendsto_atTop).eventually_gt_atTop (0 : ℝ)
  have hmN : Tendsto (fun j => (m j : ℝ) / N j) atTop (𝓝 0) := by
    have hupper : ∀ᶠ j in atTop, (m j : ℝ) / N j ≤ (s j / N j) / lam := by
      filter_upwards [hNpos, hs.eventually_ge_atTop 0] with j hj hsj
      have e : (s j / N j) / lam = (s j / lam) / N j := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (hmle j hsj) hj.le
    have hlim : Tendsto (fun j => (s j / N j) / lam) atTop (𝓝 0) := by
      simpa using hsn.div_const lam
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun j => by positivity) hupper
  -- the targets of SV-10.4 for the pair sequence `(N j, m j)`, chosen before λ is used
  have hlowj := hlow m hmtend hmN
  let Good : ℕ → Θ → Prop := fun j t => adm (m j) t ∧ ∀ lam' : ℝ, 1 ≤ lam' →
    ENNReal.ofReal (Real.exp (-c₀ * m j)) ≤
      P {ω | F t (N j) (m j) lam' ω ≤ Cn (N j) * (L + 2 * Real.exp (lam' * ε * m j))}
  let t : ℕ → Θ := fun j => if h : ∃ t, Good j t then h.choose else Classical.arbitrary Θ
  have ht : ∀ᶠ j in atTop, Good j (t j) := by
    filter_upwards [hlowj] with j hj
    have hj' : ∃ t, Good j t := hj
    simp only [t]
    rw [dif_pos hj']
    exact hj'.choose_spec
  refine ⟨lam, t, hlam1, ht.mono fun j hj => hj.1, fun η hη => ?_⟩
  -- the attachment exponent
  set a' := ξ * Q * Real.log 2 - ε₁ - 2 * ξ * τ with ha'def
  have ha' : 0 < a' := by
    have h1 : 2 * ξ * τ < ξ * Q * Real.log 2 / 16 := by
      have := mul_lt_mul_of_pos_left hτQ (show 0 < 2 * ξ by positivity)
      nlinarith
    have : 0 < ξ * Q * Real.log 2 := by positivity
    rw [ha'def]; linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨a, ha, haδ⟩ : ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal (3 * a) ≤ δ := by
    by_cases htop : δ = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · refine ⟨δ.toReal / 3, by
        have := ENNReal.toReal_pos hδ.ne' htop; positivity, ?_⟩
      rw [show 3 * (δ.toReal / 3) = δ.toReal by ring, ENNReal.ofReal_toReal htop]
  obtain ⟨Matt, hMatt⟩ := hattach a ha
  set S₀ := max (max (max (lam ^ 2) lam) (4 * C₁ / g)) (max (4 / τ) 0) with hS₀
  have hmNlt : ∀ᶠ j in atTop, (m j : ℝ) / N j < 1 := hmN.eventually (gt_mem_nhds one_pos)
  filter_upwards [ht, hs.eventually_ge_atTop S₀, hmtend.eventually_ge_atTop (max Matt 1),
    hNpos, hmNlt,
    s10_eventually_exp_small (K := Cc) hs (show 0 < bc * g ^ 2 / 48 by positivity) ha,
    s10_eventually_exp_small (K := 2 * Real.exp a') hs (show 0 < a' / lam by positivity)
      (show 0 < η / 2 by positivity),
    s10_eventually_exp_small (K := 3 / 2 * Real.exp 1) hs (show (0 : ℝ) < 1 / 2 by norm_num)
      (show 0 < η / 2 by positivity)] with j hgood hsS hmM0 hNj hmNj hconcS hdist1 hdist2
  obtain ⟨hadm, hlowt⟩ := hgood
  set tj := t j
  set n := N j with hn
  set mj := m j with hmj
  set sj := s j with hsj
  have hs0 : 0 ≤ sj := (le_max_right _ _).trans ((le_max_right _ _).trans hsS)
  have hslam2 : lam ^ 2 ≤ sj :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hsS))
  have hslam : lam ≤ sj :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hsS))
  have hsC : 4 * C₁ / g ≤ sj := (le_max_right _ _).trans ((le_max_left _ _).trans hsS)
  have hsτ : 4 / τ ≤ sj := (le_max_left _ _).trans ((le_max_right _ _).trans hsS)
  have hspos : 0 < sj := by linarith
  have hmMatt : Matt ≤ mj := (le_max_left _ _).trans hmM0
  have hm1 : 1 ≤ mj := (le_max_right _ _).trans hmM0
  have hm1r : (1 : ℝ) ≤ mj := by exact_mod_cast hm1
  have hmle' : (mj : ℝ) ≤ sj / lam := hmle j hs0
  have hmge' : sj / lam - 1 ≤ mj := hmge j
  have hfloor : sj / lam < (mj : ℝ) + 1 := Nat.lt_floor_add_one (sj / lam)
  have hmn : mj ≤ n := by
    have : (mj : ℝ) < n := by rw [div_lt_one hNj] at hmNj; exact hmNj
    exact_mod_cast this.le
  have hmκ : (mj : ℝ) ≤ κ₀ * sj := by
    have h2 : 2 ≤ lam * κ₀ := (div_le_iff₀ hκ₀).mp hlamκ
    have : sj / lam ≤ κ₀ * sj := by
      rw [div_le_iff₀ hlam]; nlinarith
    linarith
  have hCn := hC n
  have hBn : B n = Real.exp (sj - 1) * Cn n := hsB j
  have hBpos : 0 < B n := by rw [hBn]; positivity
  have hFpos : ∀ ω, 0 < F tj n mj lam ω := fun ω => by linarith [hF2 tj n mj lam ω]
  set Y : Ω → ℝ := fun ω => Real.log (F tj n mj lam ω / Cn n) with hY
  have hYm : Measurable Y := Real.measurable_log.comp ((hFm tj n mj lam).div_const _)
  have hYi : Integrable Y P := hFi tj n mj lam hadm
  have htail : ∀ u : ℝ, 0 ≤ u → P {ω | u < |Y ω - ∫ v, Y v ∂P|} ≤
      ENNReal.ofReal (Cc * Real.exp (-bc * u ^ 2 / (sj + lam ^ 2 + u))) :=
    fun u hu => hconc j tj mj lam hadm hmκ hlam1 u hu
  have hlowY : ENNReal.ofReal (Real.exp (-c₀ * mj)) ≤
      P {ω | Y ω ≤ lam * ε * mj + Real.log (L + 2)} := by
    refine (hlowt lam hlam1).trans (measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    have hx : 0 ≤ lam * ε * mj := by positivity
    calc Y ω = Real.log (F tj n mj lam ω / Cn n) := rfl
      _ ≤ Real.log (L + 2 * Real.exp (lam * ε * mj)) := by
        apply Real.log_le_log (div_pos (hFpos ω) hCn)
        rw [div_le_iff₀ hCn]; linarith [hω]
      _ ≤ _ := s10_log_low_threshold hL hx
  have hEY := hmean Y sj mj lam ε hYi (by positivity) (Nat.cast_nonneg _) htail hlowY
  have hEYb : ∫ v, Y v ∂P ≤ (ε + 3 * g / 4) * sj :=
    hEY.trans (s10_aux_mean hg hC₁ hlam1 hlamsq hlamlin hε.le (Nat.cast_nonneg _) hmle'
      hslam2 hslam hsC)
  -- the high-probability upper bound for `log (F/C)`
  set G := {ω | Y ω ≤ τ * sj / 4} with hG
  have hGc : P Gᶜ ≤ ENNReal.ofReal a := by
    have hsub : Gᶜ ⊆ {ω | g * sj / 4 < |Y ω - ∫ v, Y v ∂P|} := by
      intro ω hω
      simp only [hG, mem_compl_iff, mem_ofPred_eq, not_le] at hω
      simp only [mem_ofPred_eq]
      have e : τ * sj / 4 = (ε + 3 * g / 4) * sj + g * sj / 4 := by rw [hgdef]; ring
      have := le_abs_self (Y ω - ∫ v, Y v ∂P)
      linarith
    refine (measure_mono hsub).trans ((htail _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    exact (s10_aux_tail (τ := g) hg hg1 (by linarith : (0 : ℝ) ≤ Cc) hbc hslam2 hspos).trans
      hconcS
  -- the two deterministic-center attachment events (Lemma 5.5)
  obtain ⟨E0, hE0m, hE0p, hE0⟩ := hMatt mj n hmMatt hmn tj hadm 0
  obtain ⟨E1, hE1m, hE1p, hE1⟩ := hMatt mj n hmMatt hmn tj hadm 1
  have hE0c : P E0ᶜ ≤ ENNReal.ofReal a := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (s06_measureReal_compl_le hE0m hE0p)
  have hE1c : P E1ᶜ ≤ ENNReal.ofReal a := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (s06_measureReal_compl_le hE1m hE1p)
  -- on the good event the two centers are close in `B` units
  have hsub : {ω | ENNReal.ofReal (η * B n) < Dist n (center tj 0) (center tj 1) ω} ⊆
      Gᶜ ∪ E0ᶜ ∪ E1ᶜ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    obtain ⟨⟨hωG, hω0⟩, hω1⟩ := hnot
    simp only [mem_ofPred_eq] at hω
    apply (not_lt.mpr _) hω
    have hYω : Y ω ≤ τ * sj / 4 := hωG
    have hFC : F tj n mj lam ω / Cn n ≤ Real.exp (τ * sj / 4) := by
      have := Real.exp_le_exp.mpr hYω
      rwa [Real.exp_log (div_pos (hFpos ω) hCn)] at this
    have hF2' := hF2 tj n mj lam ω
    have hF2C : 2 ≤ F tj n mj lam ω / Cn n := by rw [le_div_iff₀ hCn]; linarith
    have h32 : (F tj n mj lam ω + Cn n) / Cn n ≤ 3 / 2 * (F tj n mj lam ω / Cn n) := by
      rw [add_div, div_self hCn.ne']; linarith
    have hlogF : Real.log ((F tj n mj lam ω + Cn n) / Cn n) ≤ τ / 2 * sj := by
      have hpos : 0 < (F tj n mj lam ω + Cn n) / Cn n := by
        have := hFpos ω; positivity
      have hl32 : Real.log (3 / 2) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num); linarith
      have hτs4 : 1 ≤ τ * sj / 4 := by
        have := (div_le_iff₀ hτ).mp hsτ; linarith
      calc Real.log ((F tj n mj lam ω + Cn n) / Cn n)
          ≤ Real.log (3 / 2 * Real.exp (τ * sj / 4)) :=
            Real.log_le_log hpos (h32.trans (mul_le_mul_of_nonneg_left hFC (by norm_num)))
        _ = Real.log (3 / 2) + τ * sj / 4 := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ τ / 2 * sj := by linarith
    have hpen : lam⁻¹ * Real.log ((F tj n mj lam ω + Cn n) / Cn n) ≤ τ * mj := by
      apply s10_penalty_le_of_floor hlam hτ.le hm1 hfloor
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]; exact hlogF
    obtain ⟨x, hx, hD01⟩ := hext tj n mj lam ω hlam1 (by positivity) hpen
    have hatt : ∀ i : Fin 2, (∀ y ∈ target tj i, ∀ u : ℝ, 0 ≤ u →
        Zb mj n (center tj i) y ω ≤ u → Dist n y (center tj i) ω ≤
          ENNReal.ofReal (B n * Real.exp (-(ξ * Q * Real.log 2 - ε₁) * mj + ξ * u))) →
        Dist n (x i) (center tj i) ω ≤
          ENNReal.ofReal (B n * (Real.exp a' * Real.exp (-(a' / lam) * sj))) := by
      intro i hEi
      refine (hEi (x i) (hx i).1 (2 * τ * mj) (by positivity) (hx i).2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hBpos.le
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e : -(ξ * Q * Real.log 2 - ε₁) * mj + ξ * (2 * τ * mj) = -a' * mj := by
        rw [ha'def]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hmge' ha'.le
      have e2 : a' * (sj / lam - 1) = a' / lam * sj - a' := by ring
      linarith
    have hA0 := hatt 0 (hE0 ω hω0)
    have hA1 := hatt 1 (hE1 ω hω1)
    have hFle : F tj n mj lam ω + Cn n ≤ B n * (3 / 2 * Real.exp 1 * Real.exp (-(1 / 2) * sj)) := by
      have hF32 : F tj n mj lam ω + Cn n ≤ 3 / 2 * F tj n mj lam ω := by linarith
      have hFle' : F tj n mj lam ω ≤ Cn n * Real.exp (τ * sj / 4) := by
        rw [div_le_iff₀ hCn] at hFC; linarith
      have hCB : Cn n = B n * Real.exp (1 - sj) := by
        rw [hBn, show Real.exp (sj - 1) * Cn n * Real.exp (1 - sj) =
          Cn n * (Real.exp (sj - 1) * Real.exp (1 - sj)) by ring, ← Real.exp_add,
          show sj - 1 + (1 - sj) = 0 by ring, Real.exp_zero, mul_one]
      have hexp : Real.exp (1 - sj) * Real.exp (τ * sj / 4) ≤
          Real.exp 1 * Real.exp (-(1 / 2) * sj) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (show τ ≤ 1 by linarith) hs0
        linarith
      calc F tj n mj lam ω + Cn n ≤ 3 / 2 * (Cn n * Real.exp (τ * sj / 4)) := by linarith
        _ = 3 / 2 * B n * (Real.exp (1 - sj) * Real.exp (τ * sj / 4)) := by rw [hCB]; ring
        _ ≤ 3 / 2 * B n * (Real.exp 1 * Real.exp (-(1 / 2) * sj)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    have hsum : Dist n (center tj 0) (center tj 1) ω ≤
        Dist n (x 0) (center tj 0) ω + Dist n (x 0) (x 1) ω +
          Dist n (x 1) (center tj 1) ω := by
      calc Dist n (center tj 0) (center tj 1) ω
          ≤ Dist n (center tj 0) (x 0) ω + Dist n (x 0) (center tj 1) ω := htri _ _ _ _ _
        _ ≤ Dist n (center tj 0) (x 0) ω +
            (Dist n (x 0) (x 1) ω + Dist n (x 1) (center tj 1) ω) :=
            add_le_add le_rfl (htri _ _ _ _ _)
        _ = _ := by rw [hsymm n (center tj 0) (x 0), add_assoc]
    refine hsum.trans ?_
    have hnn1 : 0 ≤ B n * (Real.exp a' * Real.exp (-(a' / lam) * sj)) :=
      mul_nonneg hBpos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hnn2 : 0 ≤ F tj n mj lam ω + Cn n := by have := hFpos ω; linarith
    calc Dist n (x 0) (center tj 0) ω + Dist n (x 0) (x 1) ω + Dist n (x 1) (center tj 1) ω
        ≤ ENNReal.ofReal (B n * (Real.exp a' * Real.exp (-(a' / lam) * sj))) +
            ENNReal.ofReal (F tj n mj lam ω + Cn n) +
            ENNReal.ofReal (B n * (Real.exp a' * Real.exp (-(a' / lam) * sj))) :=
          add_le_add (add_le_add hA0 hD01) hA1
      _ = ENNReal.ofReal (B n * (Real.exp a' * Real.exp (-(a' / lam) * sj)) +
            (F tj n mj lam ω + Cn n) +
            B n * (Real.exp a' * Real.exp (-(a' / lam) * sj))) := by
          rw [ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn1, ENNReal.ofReal_add hnn1 hnn2]
      _ ≤ ENNReal.ofReal (η * B n) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 := mul_le_mul_of_nonneg_left hdist1 hBpos.le
          have h2 := mul_le_mul_of_nonneg_left hdist2 hBpos.le
          have e1 : B n * (2 * Real.exp a' * Real.exp (-(a' / lam) * sj)) =
              2 * (B n * (Real.exp a' * Real.exp (-(a' / lam) * sj))) := by ring
          have e2 : B n * (η / 2) + B n * (η / 2) = η * B n := by ring
          linarith
  calc P {ω | ENNReal.ofReal (η * B n) < Dist n (center tj 0) (center tj 1) ω}
      ≤ P (Gᶜ ∪ E0ᶜ ∪ E1ᶜ) := measure_mono hsub
    _ ≤ P Gᶜ + P E0ᶜ + P E1ᶜ :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a :=
        add_le_add (add_le_add hGc hE0c) hE1c
    _ = ENNReal.ofReal (3 * a) := by
        rw [← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_add (by positivity) ha.le]
        ring_nf
    _ ≤ δ := haδ

/-- Convergence in probability from vanishing exceedance probabilities. -/
theorem s10_tendstoInMeasure_of_exceed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY0 : ∀ j ω, 0 ≤ Y j ω)
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun j => μ {ω | η < Y j ω}) atTop (𝓝 0)) :
    TendstoInMeasure μ Y atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have h2 := h (ε / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun j => bot_le) (fun j => measure_mono fun ω hω => ?_)
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hY0 j ω)] at hω ⊢
  linarith

/-- A `2p` moment bound gives integrability of the `p`-th power on a
probability space. -/
theorem s10_integrable_rpow_of_double {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {p : ℝ} (hp : 0 < p) (h2 : Integrable (fun ω => Y ω ^ (2 * p)) μ) :
    Integrable (fun ω => Y ω ^ p) μ := by
  refine Integrable.mono' ((integrable_const 1).add h2)
    (hY.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY0 ω) p)]
  rcases le_or_gt (Y ω ^ p) 1 with h | h
  · have := Real.rpow_nonneg (hY0 ω) (2 * p); simp only [Pi.add_apply]; linarith
  · have h2p : Y ω ^ (2 * p) = (Y ω ^ p) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (hY0 ω), Real.rpow_two]
    simp only [Pi.add_apply]
    rw [h2p]; nlinarith

/-- **SV-10.6, full conclusion** (the form consumed by SV-10.7). With the
actual finite-cutoff distances `D` (`Dist = ofReal ∘ D`), the target centers
within `δ` of the reference endpoints, and the uniform `2p` moment over the
compact family of target pairs ((7.4) in `B_n` units, SV-07.7), the bridge
`Y_j = D_{N_j}(z_{0,j},z_{1,j})/B_{N_j}` satisfies `E Y_j^p → 0`. -/
theorem s10_vanishing_bridge_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ E : Type*} [Nonempty Θ] [NormedAddCommGroup E]
    {ξ Q τ ε₁ ε : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ1 : τ < 1 / 16)
    (hτQ : τ < Q * Real.log 2 / 32) (hε₁s : ε₁ < ξ * Q * Real.log 2 / 4)
    (hε : 0 < ε) (hετ : ε < τ / 4)
    (Cn B : ℕ → ℝ) (hC : ∀ n, 0 < Cn n)
    (N : ℕ → ℕ) (hN : StrictMono N) (s : ℕ → ℝ)
    (hsB : ∀ j, B (N j) = Real.exp (s j - 1) * Cn (N j))
    (hs : Tendsto s atTop atTop) (hsn : Tendsto (fun j => s j / N j) atTop (𝓝 0))
    (adm : ℕ → Θ → Prop) (F : Θ → ℕ → ℕ → ℝ → Ω → ℝ)
    (hFm : ∀ t n m lam, Measurable (F t n m lam))
    (hF2 : ∀ t n m lam ω, 2 * Cn n ≤ F t n m lam ω)
    (hFi : ∀ t n m lam, adm m t → Integrable (fun ω => Real.log (F t n m lam ω / Cn n)) P)
    {Cc bc κ₀ : ℝ} (hCc : 1 ≤ Cc) (hbc : 0 < bc) (hκ₀ : 0 < κ₀)
    (hconc : ∀ (j : ℕ) (t : Θ) (m : ℕ) (lam : ℝ), adm m t → (m : ℝ) ≤ κ₀ * s j → 1 ≤ lam →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < |Real.log (F t (N j) m lam ω / Cn (N j)) -
          ∫ ω', Real.log (F t (N j) m lam ω' / Cn (N j)) ∂P|} ≤
          ENNReal.ofReal (Cc * Real.exp (-bc * u ^ 2 / (s j + lam ^ 2 + u))))
    {L c₀ : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c₀)
    (hlow : ∀ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop →
      Tendsto (fun j => (mSeq j : ℝ) / N j) atTop (𝓝 0) →
      ∀ᶠ j in atTop, ∃ t : Θ, adm (mSeq j) t ∧ ∀ lam : ℝ, 1 ≤ lam →
        ENNReal.ofReal (Real.exp (-c₀ * mSeq j)) ≤
          P {ω | F t (N j) (mSeq j) lam ω ≤
            Cn (N j) * (L + 2 * Real.exp (lam * ε * mSeq j))})
    (center : Θ → Fin 2 → E) (target : Θ → Fin 2 → Set E)
    (D : ℕ → Ω → E → E → ℝ) (hD0 : ∀ n ω x y, 0 ≤ D n ω x y)
    (hDm : ∀ n x y, Measurable fun ω => D n ω x y)
    (htri : ∀ n ω x y w, D n ω x w ≤ D n ω x y + D n ω y w)
    (hsymm : ∀ n ω x y, D n ω x y = D n ω y x)
    (Zb : ℕ → ℕ → E → E → Ω → ℝ)
    (hext : ∀ (t : Θ) (n m : ℕ) (lam : ℝ) (ω : Ω), 1 ≤ lam → 0 < τ * m →
      lam⁻¹ * Real.log ((F t n m lam ω + Cn n) / Cn n) ≤ τ * m →
      ∃ x : Fin 2 → E, (∀ i, x i ∈ target t i ∧ Zb m n (center t i) (x i) ω ≤ 2 * τ * m) ∧
        D n ω (x 0) (x 1) ≤ F t n m lam ω + Cn n)
    (hattach : ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ t, adm m t → ∀ i,
      ∃ E' : Set Ω, MeasurableSet E' ∧ 1 - a ≤ P.real E' ∧ ∀ ω ∈ E', ∀ x ∈ target t i,
        ∀ u : ℝ, 0 ≤ u → Zb m n (center t i) x ω ≤ u →
          D n ω x (center t i) ≤
            B n * Real.exp (-(ξ * Q * Real.log 2 - ε₁) * m + ξ * u))
    {p K : ℝ} (hp : 0 < p)
    (hmom : ∀ (n : ℕ) (t : Θ),
      Integrable (fun ω => (D n ω (center t 0) (center t 1) / B n) ^ (2 * p)) P ∧
      (∫ ω, (D n ω (center t 0) (center t 1) / B n) ^ (2 * p) ∂P) ≤ K) :
    ∃ t : ℕ → Θ,
      (∀ j, Integrable (fun ω => (D (N j) ω (center (t j) 0) (center (t j) 1) / B (N j)) ^ p) P) ∧
      Tendsto (fun j => ∫ ω, (D (N j) ω (center (t j) 0) (center (t j) 1) / B (N j)) ^ p ∂P)
        atTop (𝓝 0) := by
  have hBpos : ∀ j, 0 < B (N j) := fun j => by rw [hsB j]; have := hC (N j); positivity
  obtain ⟨lam, t, -, -, hprob⟩ := s10_vanishing_bridge P hξ hQ hτ hτ1 hτQ hε₁s hε hετ
    Cn B hC N hN s hsB hs hsn adm F hFm hF2 hFi hCc hbc hκ₀ hconc hL hc₀ hlow center target
    (fun n x y ω => ENNReal.ofReal (D n ω x y)) (fun n ω => Zb n ω)
    (fun n x y w ω => by
      rw [← ENNReal.ofReal_add (hD0 _ _ _ _) (hD0 _ _ _ _)]
      exact ENNReal.ofReal_le_ofReal (htri n ω x y w))
    (fun n x y ω => by rw [hsymm])
    (fun t n m lam ω h1 h2 h3 => by
      obtain ⟨x, hx, hD⟩ := hext t n m lam ω h1 h2 h3
      exact ⟨x, hx, ENNReal.ofReal_le_ofReal hD⟩)
    (fun a ha => by
      obtain ⟨M, hM⟩ := hattach a ha
      refine ⟨M, fun m n hm hmn t ht i => ?_⟩
      obtain ⟨E', hE'm, hE'p, hE'⟩ := hM m n hm hmn t ht i
      exact ⟨E', hE'm, hE'p, fun ω hω x hx u hu hz =>
        ENNReal.ofReal_le_ofReal (hE' ω hω x hx u hu hz)⟩)
  set Y : ℕ → Ω → ℝ := fun j ω => D (N j) ω (center (t j) 0) (center (t j) 1) / B (N j)
  have hY0 : ∀ j ω, 0 ≤ Y j ω := fun j ω => div_nonneg (hD0 _ _ _ _) (hBpos j).le
  have hYm : ∀ j, Measurable (Y j) := fun j => (hDm _ _ _).div_const _
  have hconv : TendstoInMeasure P Y atTop (fun _ => 0) := by
    apply s10_tendstoInMeasure_of_exceed hY0
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprob η hη)
      (fun j => bot_le) (fun j => measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    rw [lt_div_iff₀ (hBpos j)] at hω
    have hηB : 0 < η * B (N j) := mul_pos hη (hBpos j)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hω
  refine ⟨t, fun j => s10_integrable_rpow_of_double (hYm j) (hY0 j) hp (hmom (N j) (t j)).1,
    s10_power_moments_tendsto_zero hYm hY0 hp (fun j => (hmom (N j) (t j)).1)
      (fun j => (hmom (N j) (t j)).2) hconv⟩

/-- **SV-10.6 → SV-10.7 bridge.** If, for every admissible radius `δ`, the
SV-10.6 data along the record sequence `ns` produce targets whose centers lie
within `δ` of the reference endpoints and whose normalized `p`-th moments
vanish (the conclusion of `s10_vanishing_bridge_moments`), then
`S10VanishingBridge` holds — exactly the `vanish` premise of
`s10_recordRatio_bounded` / `s10_theorem_10_3`. -/
theorem s10_vanishingBridge_of_targets {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] (D : ℕ → Ω → E → E → ℝ) (B : ℕ → ℝ)
    (x₀ x₁ : E) (p δ₀ : ℝ) (ns : ℕ → ℕ)
    (h : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ (Θ : Type) (center : Θ → Fin 2 → E) (t : ℕ → Θ),
      (∀ j, ‖center (t j) 0 - x₀‖ ≤ δ ∧ ‖center (t j) 1 - x₁‖ ≤ δ) ∧
      (∀ j, Integrable (fun ω => (D (ns j) ω (center (t j) 0) (center (t j) 1) /
        B (ns j)) ^ p) μ) ∧
      Tendsto (fun j => ∫ ω, (D (ns j) ω (center (t j) 0) (center (t j) 1) / B (ns j)) ^ p ∂μ)
        atTop (𝓝 0)) :
    S10VanishingBridge μ D B x₀ x₁ p δ₀ ns := by
  intro δ hδ hδ₀
  obtain ⟨Θ, center, t, hc, hi, ht⟩ := h δ hδ hδ₀
  exact ⟨fun j => center (t j) 0, fun j => center (t j) 1, hc, hi, ht⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10_aux_mean
#print axioms PositiveQMetric.s10_aux_tail
#print axioms PositiveQMetric.s10_vanishing_bridge
#print axioms PositiveQMetric.s10_vanishing_bridge_moments
#print axioms PositiveQMetric.s10_vanishingBridge_of_targets
