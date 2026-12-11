import MinkowskiContent.Prop92.Moments

/-!
# Proposition 9.2′ (packet MB-4): the integrable local toll

Blueprint B §5.4, **Proposition 5.4 (Proposition 9.2′)**, for the smoothed toll `χ̄_ε = χ̄_ε([0,1]^d; D_{X+g})` of a
radius density `ρ` supported in `[vl, vu] ⊂ (0, ∞)`, every white noise, every deterministic continuous `g` with
`|g| ≤ L` on `3A`, and every `R ∈ [1, P]`:

`E|χ̄_ε|^R ≤ C e^{C L} ε^{−Δ} min{ε^κ, ε^{−κ}}`  (`Δ = γ/ξ`; `budget Δ κ ε = ε^{−Δ} min{ε^κ, ε^{−κ}}`).

**Route [CHANGED w.r.t. blueprint B §5.4].** In the subcritical case single covering excesses have `R`-th moments with
small-radius exponent `p₁ ∈ (Δ, Δ + s/4]` (MB-2) and large-radius exponent `p₁ > Δ`, so:

* *large radii* `ε ≥ 1`: the trivial bound `|χ̄_ε| ≤ U(vl ε)` (`Prop92/Smooth.lean`) and `E U(r)^R ≤ C r^{-p₁}` give
  `ε^{−p₁} ≤ ε^{−Δ−κ}` (`κ ≤ p₁ − Δ`); neither (9.5), the event `𝔅`, nor `J_ε` is needed;
* *small radii* `ε ≤ 1`: the dyadic splitting `|χ̄_ε| ≤ ‖ρ‖_∞ Σ_j vl 2^j A_{vl 2^j ε}` and (9.3) with
  `min{J, ηU} ≤ ηU` (the MB-3 input `TollBoundAt`), `η = ε^s/8`, give
  `E A^R ≲ E B^R + η^R E U^R + E Z_{ηε}^R ≲ 1 + ε^{s − p₁} + ε^{−Rα(1+s)} ≤ 3 ε^{−(Δ−κ)}`; the interpolation (9.6)
  with `J` is not needed (it is used only for the Weyl continuity, `Prop92/Lip.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Cube (tcount scount vbar chiBar IsRadDensity)
open MinkowskiContent.Scale (cubeExcess)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-! ## The budget `ε^{−Δ} min{ε^κ, ε^{−κ}}` -/

/-- `budget Δ κ ε = ε^{−Δ} min{ε^κ, ε^{−κ}}` (`= ε^{−Δ+κ}` for `ε ≤ 1`, `= ε^{−Δ−κ}` for `ε ≥ 1`). -/
def budget (Δ κ ε : ℝ) : ℝ := ε ^ (-Δ) * min (ε ^ κ) (ε ^ (-κ))

theorem budget_nonneg {Δ κ ε : ℝ} (hε : 0 < ε) : 0 ≤ budget Δ κ ε := by
  unfold budget
  exact mul_nonneg (Real.rpow_nonneg hε.le _) (le_min (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hε.le _))

theorem budget_of_le_one {Δ κ ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hκ : 0 ≤ κ) :
    budget Δ κ ε = ε ^ (-(Δ - κ)) := by
  unfold budget
  have h : ε ^ κ ≤ ε ^ (-κ) := Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith)
  rw [min_eq_left h, ← Real.rpow_add hε]
  ring_nf

theorem budget_of_one_le {Δ κ ε : ℝ} (h1 : 1 ≤ ε) (hκ : 0 ≤ κ) : budget Δ κ ε = ε ^ (-(Δ + κ)) := by
  unfold budget
  have hε : 0 < ε := by linarith
  have h : ε ^ (-κ) ≤ ε ^ κ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  rw [min_eq_right h, ← Real.rpow_add hε]
  ring_nf

theorem budget_anti {Δ κ κ' ε : ℝ} (hε : 0 < ε) (hκ' : 0 ≤ κ') (hκκ' : κ' ≤ κ) :
    budget Δ κ ε ≤ budget Δ κ' ε := by
  rcases le_total ε 1 with h1 | h1
  · rw [budget_of_le_one hε h1 (hκ'.trans hκκ'), budget_of_le_one hε h1 hκ']
    exact Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith)
  · rw [budget_of_one_le h1 (hκ'.trans hκκ'), budget_of_one_le h1 hκ']
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-! ## Real-number bookkeeping -/

theorem one_le_rpow_neg_of_le_one {ε e : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (he : 0 ≤ e) : 1 ≤ ε ^ (-e) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε h1 (by linarith)

/-- The `ηU` term: `(ε^s/8)^R (a ε/4)^{−p} ≤ (a/4)^{−p} ε^{−(Δ−κ)}` (`ε ≤ 1`, `R ≥ 1`, `κ ≤ Δ + s − p`). -/
theorem eta_term_le {ε s R p Δ κ a : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 < s) (hR : 1 ≤ R) (ha : 0 < a)
    (hκ : κ ≤ Δ + s - p) : (ε ^ s / 8) ^ R * (a * ε / 4) ^ (-p) ≤ (a / 4) ^ (-p) * ε ^ (-(Δ - κ)) := by
  have hes : 0 < ε ^ s := Real.rpow_pos_of_pos hε s
  have hes1 : ε ^ s ≤ 1 := Real.rpow_le_one hε.le hε1 hs.le
  have h1 : (ε ^ s / 8) ^ R ≤ ε ^ s := by
    calc (ε ^ s / 8) ^ R ≤ (ε ^ s / 8) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hR
      _ = ε ^ s / 8 := Real.rpow_one _
      _ ≤ ε ^ s := by linarith
  have h2 : (a * ε / 4) ^ (-p) = (a / 4) ^ (-p) * ε ^ (-p) := by
    rw [show a * ε / 4 = a / 4 * ε by ring, Real.mul_rpow (by positivity) hε.le]
  have h3 : ε ^ s * ε ^ (-p) ≤ ε ^ (-(Δ - κ)) := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  rw [h2]
  have ha4 : 0 ≤ (a / 4) ^ (-p) := Real.rpow_nonneg (by positivity) _
  have hep : 0 ≤ ε ^ (-p) := Real.rpow_nonneg hε.le _
  calc (ε ^ s / 8) ^ R * ((a / 4) ^ (-p) * ε ^ (-p)) ≤ ε ^ s * ((a / 4) ^ (-p) * ε ^ (-p)) := by gcongr
    _ = (a / 4) ^ (-p) * (ε ^ s * ε ^ (-p)) := by ring
    _ ≤ (a / 4) ^ (-p) * ε ^ (-(Δ - κ)) := by gcongr

/-- The `Z_{ηε}` term: `(ε^s/8 · a ε)^{−t} ≤ (a/8)^{−t} ε^{−(Δ−κ)}` (`ε ≤ 1`, `t(1+s) ≤ Δ − κ`). -/
theorem zeta_term_le {ε s t Δ κ a : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 < a)
    (h : t * (1 + s) ≤ Δ - κ) : (ε ^ s / 8 * (a * ε)) ^ (-t) ≤ (a / 8) ^ (-t) * ε ^ (-(Δ - κ)) := by
  have e1 : ε ^ s / 8 * (a * ε) = a / 8 * ε ^ (1 + s) := by
    rw [Real.rpow_add hε, Real.rpow_one]; ring
  rw [e1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by nlinarith))
    (Real.rpow_nonneg (by positivity) _)

/-- `K * ofReal x = ofReal (K.toReal * x)` for finite `K`. -/
theorem mul_ofReal_eq {K : ℝ≥0∞} (hK : K ≠ ⊤) (x : ℝ) :
    K * ENNReal.ofReal x = ENNReal.ofReal (K.toReal * x) := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]

/-! ## The chain of pathwise bounds -/

/-- `(Σ_{j<N} a_j (B + c U_j + Z_j))^R ≤ N^{R−1} 4^{R−1} Σ_j a_j^R (B^R + c^R U_j^R + Z_j^R)` (`R ≥ 1`). -/
theorem rpow_sum_chain_le (N : ℕ) (a : ℕ → ℝ≥0∞) (B c : ℝ≥0∞) (U Z : ℕ → ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    (∑ j ∈ Finset.range N, a j * (B + c * U j + Z j)) ^ R ≤
      (N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1) * ∑ j ∈ Finset.range N, a j ^ R * (B ^ R + c ^ R * U j ^ R + Z j ^ R) := by
  have hR0 : 0 ≤ R := by linarith
  calc (∑ j ∈ Finset.range N, a j * (B + c * U j + Z j)) ^ R
      ≤ ((Finset.range N).card : ℝ≥0∞) ^ (R - 1) * ∑ j ∈ Finset.range N, (a j * (B + c * U j + Z j)) ^ R :=
        ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hR
    _ ≤ (N : ℝ≥0∞) ^ (R - 1) * ∑ j ∈ Finset.range N, a j ^ R * (4 ^ (R - 1) * (B ^ R + c ^ R * U j ^ R + Z j ^ R)) := by
        rw [Finset.card_range]
        gcongr with j hj
        rw [ENNReal.mul_rpow_of_nonneg _ _ hR0]
        gcongr
        refine (add_add_rpow_le _ _ _ hR).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hR0]
    _ = _ := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

section Field

variable [NeZero d] {γ ξ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Large radii**: `E|χ̄_ε|^R ≤ C e^{p₁ ξ L} ε^{−p₁}` for every `ε > 0` (trivial bound + single-cube moments). -/
theorem large_bound (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    {R p : ℝ} (hR : 1 ≤ R) (hp : 0 < p) (hχ : (d : ℝ) * R < chi ξ ((d : ℝ) / γ + γ / 2) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ ε : ℝ, 0 < ε → ∫⁻ ω, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R ∂P ≤
        ENNReal.ofReal (C * Real.exp (p * ξ * L) * ε ^ (-p)) := by
  obtain ⟨C, hC0, hC⟩ := lintegral_uSum_rpow_le hd hξ hD hW hm hR hp hχ
  refine ⟨C * vl ^ (-p), by have := hρ.pos; positivity, fun g L hL hg ε hε => ?_⟩
  have hvl := hρ.pos
  calc ∫⁻ ω, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R ∂P
      ≤ ∫⁻ ω, uSum m (D (addFun (fieldX P W ω) g)) (vl * ε) ^ R ∂P := by
        refine lintegral_mono_ae ((ae_isLength_addFun hD hW).mono fun ω hω => ?_)
        exact ENNReal.rpow_le_rpow (ofReal_abs_chiBar_le_uSum hρ hm (hω g) hε) (by linarith)
    _ ≤ ENNReal.ofReal (C * Real.exp (p * ξ * L) * (vl * ε) ^ (-p)) := hC g L hL hg _ (mul_pos hvl hε)
    _ = _ := by
        rw [Real.mul_rpow hvl.le hε.le]
        congr 1
        ring

/-- **Small radii** (`0 < ε ≤ 1`): `E|χ̄_ε|^R ≤ C e^{C* L} ε^{−(Δ−κ)}` with `C* = C_T + p₁ξ + Pαξ`, from the MB-3 input
(9.3) + Lemma 9.1 (b) (`TollBoundAt`), the dyadic splitting, and the moments of `U` and `Z`. -/
theorem small_bound (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {Pc CT : ℝ} (hCT : 0 ≤ CT) (hT : TollBoundAt P W D m Pc CT)
    (pa : Params d γ ξ Pc) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {R : ℝ} (hR : 1 ≤ R)
    (hRP : R ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∫⁻ ω, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R ∂P ≤
        ENNReal.ofReal (C * Real.exp ((CT + pa.p₁ * ξ + pa.P * pa.α * ξ) * L) * ε ^ (-(γ / ξ - pa.κ))) := by
  have hPr := hW.isProbabilityMeasure
  have hR0 : 0 ≤ R := by linarith
  have hα0 := pa.hα0
  have hp₁0 := pa.p₁_pos hγ hξ
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_rho_le hρ
  obtain ⟨N, hN1, hN⟩ := exists_dyadic_cover (vu := vu) hρ.pos
  have hχ₁R : (d : ℝ) * R < chi ξ ((d : ℝ) / γ + γ / 2) pa.p₁ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRP (Nat.cast_nonneg d)) pa.hχ₁
  obtain ⟨CU, hCU0, hCU⟩ := lintegral_uSum_rpow_le hd hξ hD hW hm hR hp₁0 hχ₁R
  have hRα : R * pa.α ≤ pa.q := (mul_le_mul_of_nonneg_right hRP hα0.le).trans pa.hPα
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hRq : ((d : ℝ) - 1) * R < chi ξ ((d : ℝ) / γ + γ / 2) pa.q :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRP hd1) pa.hPq
  obtain ⟨CZ, hCZ0, hCZ⟩ := lintegral_bdryZ_rpow_le hd hξ hD hW hm pa.hq0 pa.hq hR hα0 hRα pa.hαq hRq
  set Cst : ℝ := CT + pa.p₁ * ξ + pa.P * pa.α * ξ with hCst
  have hp₁ξ : 0 ≤ pa.p₁ * ξ := by positivity
  have hPαξ : 0 ≤ pa.P * pa.α * ξ := by have := pa.P_pos; positivity
  set Δ : ℝ := γ / ξ with hΔ
  have hΔκ : 0 ≤ Δ - pa.κ := by have := pa.hκΔ; linarith
  -- per-scale constants
  have ha0 : ∀ j : ℕ, 0 < vl * 2 ^ j := fun j => by have := hρ.pos; positivity
  set k : ℕ → ℝ := fun j => (1 + CT) + CU * (vl * 2 ^ j / 4) ^ (-pa.p₁) +
    CZ * (vl * 2 ^ j / 8) ^ (-(R * pa.α)) with hk
  have hk0 : ∀ j, 0 ≤ k j := fun j => by
    have := ha0 j
    simp only [hk]
    positivity
  set Kenn : ℝ≥0∞ := (N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1) *
    ∑ j ∈ Finset.range N, ENNReal.ofReal (Mρ * (vl * 2 ^ j) * CT) ^ R * ENNReal.ofReal (k j) with hKenn
  have hKfin : Kenn ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
    · refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hR0 ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top
  refine ⟨Kenn.toReal, ENNReal.toReal_nonneg, fun g L hL hg ε hε hε1 => ?_⟩
  obtain ⟨B, hBm, hB, hTb⟩ := hT g L hL hg
  set η : ℝ := ε ^ pa.s / 8 with hη
  have hes : 0 < ε ^ pa.s := Real.rpow_pos_of_pos hε _
  have hes1 : ε ^ pa.s ≤ 1 := Real.rpow_le_one hε.le hε1 pa.hs0.le
  have hη0 : 0 < η := by positivity
  have hη14 : η < 1 / 4 := by rw [hη]; linarith
  set Φ : ℝ := Real.exp (Cst * L) * ε ^ (-(Δ - pa.κ)) with hΦ
  have hΦ1 : Real.exp (Cst * L) ≤ Φ := by
    rw [hΦ]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_rpow_neg_of_le_one hε hε1 hΔκ)
  have hΦ0 : 0 ≤ Φ := by positivity
  -- the pathwise chain
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R ≤
      (N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1) * ∑ j ∈ Finset.range N, ENNReal.ofReal (Mρ * (vl * 2 ^ j) * CT) ^ R *
        (B ω ^ R + ENNReal.ofReal η ^ R * excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R +
          bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R) := by
    have hall := ae_all_iff.2 fun j : ℕ => hTb (vl * 2 ^ j * ε) (mul_pos (ha0 j) hε) η hη0 hη14
    filter_upwards [ae_isLength_addFun hD hW, hall] with ω hω hTω
    refine le_trans (ENNReal.rpow_le_rpow ?_ hR0) (rpow_sum_chain_le N _ _ _ _ _ hR)
    refine (ofReal_abs_chiBar_le_sum_tollA hρ hMρ hm (hω g) hε hN1 hN).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hMρ0 (ha0 j).le), ENNReal.ofReal_mul hMρ0]
    calc ENNReal.ofReal Mρ * (ENNReal.ofReal (vl * 2 ^ j) * tollA m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε))
        ≤ ENNReal.ofReal Mρ * (ENNReal.ofReal (vl * 2 ^ j) * (ENNReal.ofReal CT *
            (B ω + ENNReal.ofReal η * excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) +
              bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε))))) := by
          gcongr
          exact hTω j
      _ = _ := by ring
  -- measurability
  have hmU : ∀ j : ℕ, AEMeasurable (fun ω => excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R) P :=
    fun j => (aemeasurable_uSum hD hW hm g _).pow_const R
  have hmZ : ∀ j : ℕ, AEMeasurable
      (fun ω => bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R) P :=
    fun j => (aemeasurable_bdryZ hD hW hm g _).pow_const R
  have hmB : AEMeasurable (fun ω => B ω ^ R) P := hBm.pow_const R
  -- the three moment bounds
  have hIB : ∫⁻ ω, B ω ^ R ∂P ≤ ENNReal.ofReal ((1 + CT) * Φ) := by
    calc ∫⁻ ω, B ω ^ R ∂P ≤ ∫⁻ ω, (1 + B ω ^ Pc) ∂P :=
          lintegral_mono fun ω => rpow_le_one_add_rpow _ hR0 (hRP.trans pa.hPc)
      _ = 1 + ∫⁻ ω, B ω ^ Pc ∂P := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ 1 + ENNReal.ofReal (CT * Real.exp (CT * L)) := by gcongr
      _ = ENNReal.ofReal (1 + CT * Real.exp (CT * L)) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((1 + CT) * Φ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp (CT * L) ≤ Real.exp (Cst * L) := Real.exp_le_exp.2 (by nlinarith)
          have h2 : 1 ≤ Real.exp (Cst * L) := Real.one_le_exp (by nlinarith)
          nlinarith
  have hIU : ∀ j : ℕ, ENNReal.ofReal η ^ R * ∫⁻ ω, excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R ∂P ≤
      ENNReal.ofReal (CU * (vl * 2 ^ j / 4) ^ (-pa.p₁) * Φ) := by
    intro j
    have h1 := hCU g L hL hg (vl * 2 ^ j * ε / 4) (by have := ha0 j; positivity)
    simp only [excessU_eq_uSum]
    calc ENNReal.ofReal η ^ R * ∫⁻ ω, uSum m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε / 4) ^ R ∂P
        ≤ ENNReal.ofReal η ^ R * ENNReal.ofReal (CU * Real.exp (pa.p₁ * ξ * L) * (vl * 2 ^ j * ε / 4) ^ (-pa.p₁)) := by
          gcongr
      _ = ENNReal.ofReal (CU * Real.exp (pa.p₁ * ξ * L) * (η ^ R * (vl * 2 ^ j * ε / 4) ^ (-pa.p₁))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hη0.le hR0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (CU * Real.exp (Cst * L) * ((vl * 2 ^ j / 4) ^ (-pa.p₁) * ε ^ (-(Δ - pa.κ)))) := by
          have hj := ha0 j
          refine ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith)) hCU0) (eta_term_le hε hε1 pa.hs0 hR (ha0 j) pa.hκ₂)
            (mul_nonneg (Real.rpow_nonneg hη0.le _) (Real.rpow_nonneg (by positivity) _)) (by positivity))
      _ = _ := by rw [hΦ]; congr 1; ring
  have hIZ : ∀ j : ℕ, ∫⁻ ω, bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R ∂P ≤
      ENNReal.ofReal (CZ * (vl * 2 ^ j / 8) ^ (-(R * pa.α)) * Φ) := by
    intro j
    have hηa : 0 < η * (vl * 2 ^ j * ε) := by have := ha0 j; positivity
    refine (hCZ g L hL hg _ hηa).trans (ENNReal.ofReal_le_ofReal ?_)
    have hRα1 : R * pa.α * (1 + pa.s) ≤ Δ - pa.κ := by
      have : R * pa.α * (1 + pa.s) ≤ pa.P * pa.α * (1 + pa.s) := by
        have := pa.hs0
        gcongr
      exact this.trans pa.hPZ
    have hz := zeta_term_le (t := R * pa.α) hε hε1 (ha0 j) hRα1
    rw [show ε ^ pa.s / 8 * (vl * 2 ^ j * ε) = η * (vl * 2 ^ j * ε) by rw [hη]] at hz
    have he : Real.exp (R * pa.α * ξ * L) ≤ Real.exp (Cst * L) := by
      refine Real.exp_le_exp.2 ?_
      have : R * pa.α * ξ ≤ pa.P * pa.α * ξ := by gcongr
      nlinarith
    calc CZ * Real.exp (R * pa.α * ξ * L) * (η * (vl * 2 ^ j * ε)) ^ (-(R * pa.α))
        ≤ CZ * Real.exp (Cst * L) * ((vl * 2 ^ j / 8) ^ (-(R * pa.α)) * ε ^ (-(Δ - pa.κ))) := by
          gcongr
      _ = _ := by rw [hΦ]; ring
  -- integrate the chain
  have hfin4 : (4 : ℝ≥0∞) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hfinN : (N : ℝ≥0∞) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  calc ∫⁻ ω, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R ∂P
      ≤ ∫⁻ ω, (N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1) * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (Mρ * (vl * 2 ^ j) * CT) ^ R *
          (B ω ^ R + ENNReal.ofReal η ^ R * excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R +
            bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R) ∂P := lintegral_mono_ae hae
    _ = (N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1) * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (Mρ * (vl * 2 ^ j) * CT) ^ R *
          (∫⁻ ω, B ω ^ R ∂P + ENNReal.ofReal η ^ R *
            ∫⁻ ω, excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R ∂P +
            ∫⁻ ω, bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hfinN hfin4)]
        congr 1
        have hmS : ∀ j ∈ Finset.range N, AEMeasurable (fun ω => ENNReal.ofReal (Mρ * (vl * 2 ^ j) * CT) ^ R *
            (B ω ^ R + ENNReal.ofReal η ^ R * excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R +
              bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R)) P :=
          fun j _ => ((hmB.add ((hmU j).const_mul _)).add (hmZ j)).const_mul _
        rw [lintegral_finsetSum' _ hmS]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : AEMeasurable (fun ω => B ω ^ R + ENNReal.ofReal η ^ R *
            excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R) P := hmB.add ((hmU j).const_mul _)
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hR0 ENNReal.ofReal_ne_top),
          lintegral_add_left' h1, lintegral_add_left' hmB,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hR0 ENNReal.ofReal_ne_top)]
    _ ≤ (N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1) * ∑ j ∈ Finset.range N,
          ENNReal.ofReal (Mρ * (vl * 2 ^ j) * CT) ^ R * (ENNReal.ofReal (k j) * ENNReal.ofReal Φ) := by
        gcongr with j hj
        rw [← ENNReal.ofReal_mul (hk0 j)]
        calc ∫⁻ ω, B ω ^ R ∂P + ENNReal.ofReal η ^ R *
              ∫⁻ ω, excessU m (D (addFun (fieldX P W ω) g)) (vl * 2 ^ j * ε) ^ R ∂P +
              ∫⁻ ω, bdryZ m (D (addFun (fieldX P W ω) g)) (η * (vl * 2 ^ j * ε)) ^ R ∂P
            ≤ ENNReal.ofReal ((1 + CT) * Φ) + ENNReal.ofReal (CU * (vl * 2 ^ j / 4) ^ (-pa.p₁) * Φ) +
                ENNReal.ofReal (CZ * (vl * 2 ^ j / 8) ^ (-(R * pa.α)) * Φ) := add_le_add (add_le_add hIB (hIU j)) (hIZ j)
          _ = ENNReal.ofReal (k j * Φ) := by
              have := ha0 j
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              simp only [hk]
              ring
    _ = Kenn * ENNReal.ofReal Φ := by
        rw [hKenn, mul_assoc ((N : ℝ≥0∞) ^ (R - 1) * 4 ^ (R - 1)), Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)
    _ = ENNReal.ofReal (Kenn.toReal * Φ) := mul_ofReal_eq hKfin Φ
    _ = _ := by rw [hΦ, mul_assoc]

/-- **Proposition 9.2′** (blueprint B §5.4, Proposition 5.4, for the smoothed toll and every `R ∈ [1, P]`): for every
white noise satisfying the MB-3 input, every deterministic continuous `g` with `|g| ≤ L` on `3A = (-1, 2)^d` and every
`ε > 0`, `E|χ̄_ε([0,1]^d; D_{X+g})|^R ≤ C e^{C L} ε^{−Δ} min{ε^κ, ε^{−κ}}` (`Δ = γ/ξ`). -/
theorem prop92_rpow (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {Pc CT : ℝ} (hCT : 0 ≤ CT) (hT : TollBoundAt P W D m Pc CT)
    (pa : Params d γ ξ Pc) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {R : ℝ} (hR : 1 ≤ R)
    (hRP : R ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
      ∀ ε : ℝ, 0 < ε → ∫⁻ ω, ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R) ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * L) * budget (γ / ξ) pa.κ ε) := by
  have hR0 : 0 ≤ R := by linarith
  have hp₁0 := pa.p₁_pos hγ hξ
  have hχ₁R : (d : ℝ) * R < chi ξ ((d : ℝ) / γ + γ / 2) pa.p₁ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRP (Nat.cast_nonneg d)) pa.hχ₁
  obtain ⟨C₁, hC₁, h₁⟩ := small_bound hd hγ hξ hD hW hm hCT hT pa hρ hR hRP
  obtain ⟨C₂, hC₂, h₂⟩ := large_bound hd hξ hD hW hm hρ hR hp₁0 hχ₁R
  set Cst : ℝ := CT + pa.p₁ * ξ + pa.P * pa.α * ξ with hCst
  have hCst0 : 0 ≤ Cst := by have := pa.P_pos; have := pa.hα0; positivity
  have hκ0 := pa.hκ0.le
  refine ⟨C₁ + C₂ + Cst + pa.p₁ * ξ, by positivity, fun g L hL hg ε hε => ?_⟩
  set Cb : ℝ := C₁ + C₂ + Cst + pa.p₁ * ξ with hCb
  have hp₁ξ : 0 ≤ pa.p₁ * ξ := by positivity
  have hCstb : Cst ≤ Cb := by rw [hCb]; linarith
  have hpξb : pa.p₁ * ξ ≤ Cb := by rw [hCb]; linarith
  have hC₁b : C₁ ≤ Cb := by rw [hCb]; linarith
  have hC₂b : C₂ ≤ Cb := by rw [hCb]; linarith
  have hconv : ∀ ω, ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R) =
      ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ R :=
    fun ω => (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hR0).symm
  simp only [hconv]
  rcases le_total ε 1 with hε1 | hε1
  · refine (h₁ g L hL hg ε hε hε1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [budget_of_le_one hε hε1 hκ0]
    have he : Real.exp (Cst * L) ≤ Real.exp (Cb * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCstb hL)
    have hpos : 0 ≤ ε ^ (-(γ / ξ - pa.κ)) := Real.rpow_nonneg hε.le _
    gcongr
  · refine (h₂ g L hL hg ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [budget_of_one_le hε1 hκ0]
    have he : Real.exp (pa.p₁ * ξ * L) ≤ Real.exp (Cb * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hpξb hL)
    have hεp : ε ^ (-pa.p₁) ≤ ε ^ (-(γ / ξ + pa.κ)) :=
      Real.rpow_le_rpow_of_exponent_le hε1 (by linarith [pa.hκ₁])
    gcongr

end Field

end MinkowskiContent.Prop92
