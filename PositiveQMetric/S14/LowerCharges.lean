import PositiveQMetric.S14.FineMoments
import PositiveQMetric.S14.ChargeRatios
import PositiveQMetric.Field.KernelSplit
import PositiveQMetric.Prelim.E21TailMoment
import HigherDimLQGMetric.KernelIndep.GenericSup
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Simultaneous lower shell charges

SV-14.12: paper Lemma 13.7, (13.9), text lines 3089–3104. The
inverse-crossing Markov estimate uses the actual deleted metric from
SV-14.10. A finite-cell and countable-scale union bound needs no label
independence. The Weyl restoration compares actual constrained distances,
and consequently every own-metric shell-crossing path.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S14

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- Inverse moments control the probability of an actual crossing being
smaller than its deterministic threshold, including zero or infinite
crossings. No measurability of the crossing itself is needed beyond the
normalized inverse power. -/
theorem inverse_crossing_small_probability (μ : Measure Ω)
    (Y : Ω → ℝ≥0∞) (c q : ℝ≥0∞) (a : ℝ)
    (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    (ha : 0 < a) (C : ℝ≥0∞)
    (hY : AEMeasurable (fun ω => (c / Y ω) ^ a) μ)
    (hmom : (∫⁻ ω, (c / Y ω) ^ a ∂μ) ≤ C) :
    μ {ω | q * c > Y ω} ≤ C * q ^ a := by
  have hqpow0 : (q⁻¹) ^ a ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hqt))
      (by simpa using hq0)).ne'
  have hqpowt : (q⁻¹) ^ a ≠ ⊤ := by
    exact (ENNReal.rpow_lt_top_of_nonneg ha.le (by simpa using hq0)).ne
  have hsub : {ω | q * c > Y ω} ⊆ {ω | (q⁻¹) ^ a ≤ (c / Y ω) ^ a} := by
    intro ω hω
    apply ENNReal.rpow_le_rpow _ ha.le
    apply (ENNReal.le_div_iff_mul_le (.inr hc0) (.inr hct)).2
    calc q⁻¹ * Y ω ≤ q⁻¹ * (q * c) := mul_le_mul_right hω.le _
      _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, one_mul]
  calc
    μ {ω | q * c > Y ω} ≤ μ {ω | (q⁻¹) ^ a ≤ (c / Y ω) ^ a} := measure_mono hsub
    _ ≤ (∫⁻ ω, (c / Y ω) ^ a ∂μ) / ((q⁻¹) ^ a) :=
      meas_ge_le_lintegral_div hY hqpow0 hqpowt
    _ ≤ C / ((q⁻¹) ^ a) := ENNReal.div_le_div hmom le_rfl
    _ = C * q ^ a := by rw [ENNReal.inv_rpow, div_eq_mul_inv, inv_inv]

/-- The one-shell probability with exactly the dyadic loss of SV-14.12. -/
theorem inverse_crossing_dyadic_probability (μ : Measure Ω)
    (Y : Ω → ℝ≥0∞) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (a τ : ℝ) (ha : 0 < a) (ℓ : ℕ) (C : ℝ≥0∞)
    (hY : AEMeasurable (fun ω => (c / Y ω) ^ a) μ)
    (hmom : (∫⁻ ω, (c / Y ω) ^ a ∂μ) ≤ C) :
    μ {ω | ENNReal.ofReal ((2 : ℝ) ^ (-τ * ℓ)) * c > Y ω} ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (-a * τ * ℓ)) := by
  have hq : 0 < (2 : ℝ) ^ (-τ * ℓ) := Real.rpow_pos_of_pos (by norm_num) _
  convert inverse_crossing_small_probability μ Y c _ a hc0 hct
    ((ENNReal.ofReal_pos.mpr hq).ne') ENNReal.ofReal_ne_top ha C hY hmom using 1
  rw [ENNReal.ofReal_rpow_of_nonneg hq.le ha.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 3
  ring

/-- SV-14.10 feeds SV-14.12 for the actual fine weighted metric. The
probability prefactor is precisely the proved Cauchy–Schwarz transfer
constant; the full-field input uses order `2*a`. -/
theorem fine_weighted_crossing_dyadic_probability (μ : Measure Ω)
    (D : Ω → ExtMetric X) {ξ a : ℝ} (hξ : 0 ≤ ξ) (ha : 0 < a)
    (G : Ω → X → ℝ)
    (hcont : ∀ ω, Continuous ((fun x => Real.exp (-(ξ*G ω x))) ∘ (D ω).val))
    (U : Set X) (A B : Set U) (g O h : Ω → ℝ) (c : ℝ≥0∞)
    (hc0 : c ≠ 0) (hct : c ≠ ⊤) (Cfull Cgauss : ℝ≥0)
    (hG : ∀ᵐ ω ∂μ, ∀ x ∈ U, |G ω x-g ω| ≤ O ω)
    (hF : AEMeasurable (fun ω =>
      (c*ENNReal.ofReal (Real.exp (ξ*h ω)))/(D ω).internalSetDist U A B) μ)
    (hB : AEMeasurable (fun ω => ξ*(g ω-h ω+O ω)) μ)
    (hfull : (∫⁻ ω, ((c*ENNReal.ofReal (Real.exp (ξ*h ω)))/
      (D ω).internalSetDist U A B)^(2*a) ∂μ) ≤ Cfull)
    (hgauss : (∫⁻ ω, ENNReal.ofReal (Real.exp ((2*a)*(ξ*(g ω-h ω+O ω)))) ∂μ) ≤ Cgauss)
    (hfine : AEMeasurable (fun ω => (c/((D ω).weighted
      (fun x => Real.exp (-(ξ*G ω x))) (hcont ω)
      (fun _x => Real.exp_pos _)).internalSetDist U A B)^a) μ)
    (τ : ℝ) (ℓ : ℕ) :
    μ {ω | ((D ω).weighted (fun x => Real.exp (-(ξ*G ω x))) (hcont ω)
      (fun _x => Real.exp_pos _)).internalSetDist U A B <
        ENNReal.ofReal ((2 : ℝ)^(-τ*ℓ))*c} ≤
      ((Cfull : ℝ≥0∞)^(1/(2 : ℝ))*(Cgauss : ℝ≥0∞)^(1/(2 : ℝ)))*
        ENNReal.ofReal ((2 : ℝ)^(-a*τ*ℓ)) := by
  exact inverse_crossing_dyadic_probability μ _ c hc0 hct a τ ha ℓ _ hfine
    (fine_inverse_crossing_moment_bound μ D hξ ha.le G hcont U A B g O h c
      Cfull Cgauss hG hF hB hfull hgauss)

/-- Simultaneous finite-cell control for both metrics. The index `m : Bool`
merely selects D or E; no joint distribution or independence is imposed. -/
theorem lower_shell_finite_union_probability {V : Type*}
    (μ : Measure Ω) (cells : Finset V) (Y : Bool → V → Ω → ℝ≥0∞)
    (c : Bool → ℝ≥0∞) (q C : ℝ≥0∞)
    (hsmall : ∀ m, ∀ v ∈ cells, μ {ω | Y m v ω < q * c m} ≤ C) :
    μ {ω | ∃ m, ∃ v ∈ cells, Y m v ω < q * c m} ≤
      2 * cells.card * C := by
  classical
  calc
    _ = μ (⋃ m : Bool, ⋃ v ∈ cells, {ω | Y m v ω < q * c m}) := by
      congr 1
      ext ω
      simp
    _ ≤ ∑ m : Bool, ∑ v ∈ cells, μ {ω | Y m v ω < q * c m} :=
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun m _ =>
        measure_biUnion_finset_le _ _)
    _ ≤ ∑ _m : Bool, ∑ _v ∈ cells, C := by
      exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun v hv => hsmall m v hv
    _ = _ := by simp [mul_assoc]

/-- Union over all mesh levels, retaining the exact series appearing in
SV-14.12. Cells may depend on the level. -/
theorem lower_shell_all_levels_probability {V : Type*}
    (μ : Measure Ω) (cells : ℕ → Finset V)
    (Y : Bool → ℕ → V → Ω → ℝ≥0∞) (c : Bool → ℕ → ℝ≥0∞)
    (q C : ℕ → ℝ≥0∞) (L : ℕ)
    (hsmall : ∀ ℓ ≥ L, ∀ m, ∀ v ∈ cells ℓ,
      μ {ω | Y m ℓ v ω < q ℓ * c m ℓ} ≤ C ℓ) :
    μ {ω | ∃ ℓ ≥ L, ∃ m, ∃ v ∈ cells ℓ, Y m ℓ v ω < q ℓ * c m ℓ} ≤
      ∑' k : ℕ, 2 * (cells (L+k)).card * C (L+k) := by
  have he : {ω | ∃ ℓ ≥ L, ∃ m, ∃ v ∈ cells ℓ, Y m ℓ v ω < q ℓ * c m ℓ} =
      ⋃ k, {ω | ∃ m, ∃ v ∈ cells (L+k), Y m (L+k) v ω < q (L+k) * c m (L+k)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨ℓ, hℓ, hω⟩
      exact ⟨ℓ-L, by simpa [Nat.add_sub_of_le hℓ] using hω⟩
    · rintro ⟨k, hω⟩
      exact ⟨L+k, Nat.le_add_right _ _, hω⟩
  rw [he]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k =>
    lower_shell_finite_union_probability μ (cells (L+k)) (fun m => Y m (L+k))
      (fun m => c m (L+k)) (q (L+k)) (C (L+k))
      (hsmall (L+k) (Nat.le_add_right _ _)))

/-- The exact lower-shell failure tail `Σ C_a 2^((d-aτ)ℓ)`. The factor
two for D and E and the fixed cell-count constant are absorbed only into
the displayed deterministic prefactor. -/
theorem lower_shell_dyadic_union_probability {V : Type*}
    (μ : Measure Ω) (cells : ℕ → Finset V)
    (Y : Bool → ℕ → V → Ω → ℝ≥0∞) (c : Bool → ℕ → ℝ≥0∞)
    (d : ℕ) (a τ : ℝ) (ha : 0 < a) (Cmesh Cinv : ℝ≥0∞) (L : ℕ)
    (hc0 : ∀ m ℓ, c m ℓ ≠ 0) (hct : ∀ m ℓ, c m ℓ ≠ ⊤)
    (hcount : ∀ ℓ, (cells ℓ).card ≤ Cmesh * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ)*ℓ)))
    (hY : ∀ m ℓ v, AEMeasurable (fun ω => (c m ℓ / Y m ℓ v ω)^a) μ)
    (hmom : ∀ ℓ ≥ L, ∀ m, ∀ v ∈ cells ℓ,
      (∫⁻ ω, (c m ℓ / Y m ℓ v ω)^a ∂μ) ≤ Cinv) :
    μ {ω | ∃ ℓ ≥ L, ∃ m, ∃ v ∈ cells ℓ,
      Y m ℓ v ω < ENNReal.ofReal ((2 : ℝ)^(-τ*ℓ))*c m ℓ} ≤
      ∑' k : ℕ, (2*Cmesh*Cinv)*ENNReal.ofReal ((2 : ℝ)^(((d : ℝ)-a*τ)*(L+k))) := by
  apply (lower_shell_all_levels_probability μ cells Y c
    (fun ℓ => ENNReal.ofReal ((2 : ℝ)^(-τ*ℓ)))
    (fun ℓ => Cinv*ENNReal.ofReal ((2 : ℝ)^(-a*τ*ℓ))) L ?_).trans
  · apply ENNReal.tsum_le_tsum
    intro k
    calc
      _ ≤ 2*(Cmesh*ENNReal.ofReal ((2 : ℝ)^((d : ℝ)*(L+k))))*
          (Cinv*ENNReal.ofReal ((2 : ℝ)^(-a*τ*(L+k)))) := by
        exact mul_le_mul' (mul_le_mul' le_rfl
          (by simpa only [Nat.cast_add] using hcount (L+k)))
          (by simp only [Nat.cast_add]; exact le_rfl)
      _ = _ := by
        rw [show 2*(Cmesh*ENNReal.ofReal ((2 : ℝ)^((d : ℝ)*(L+k))))*
            (Cinv*ENNReal.ofReal ((2 : ℝ)^(-a*τ*(L+k)))) =
            (2*Cmesh*Cinv)*(ENNReal.ofReal ((2 : ℝ)^((d : ℝ)*(L+k)))*
              ENNReal.ofReal ((2 : ℝ)^(-a*τ*(L+k)))) by ring]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 3
        ring
  · intro ℓ hℓ m v hv
    exact inverse_crossing_dyadic_probability μ (Y m ℓ v) (c m ℓ)
      (hc0 m ℓ) (hct m ℓ) a τ ha ℓ Cinv (hY m ℓ v) (hmom ℓ hℓ m v hv)

/-- The geometric lower-shell tail tends to zero exactly when `aτ>d`.
In particular it is uniform in every geometric parameter omitted from its
fixed constants. -/
theorem lower_shell_failure_tail_tendsto_zero (d : ℕ) (a τ : ℝ)
    (hdecay : (d : ℝ)-a*τ < 0) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    Tendsto (fun L : ℕ => ∑' k : ℕ,
      C*ENNReal.ofReal ((2 : ℝ)^(((d : ℝ)-a*τ)*(L+k)))) atTop (𝓝 0) := by
  have hbase0 : 0 ≤ (2 : ℝ)^((d : ℝ)-a*τ) := Real.rpow_nonneg (by norm_num) _
  have hbase1 : (2 : ℝ)^((d : ℝ)-a*τ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hdecay
  have hs : Summable (fun n : ℕ => (2 : ℝ)^(((d : ℝ)-a*τ)*n)) := by
    simpa only [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] using
      summable_geometric_of_lt_one hbase0 hbase1
  have ht : (∑' n : ℕ, C*ENNReal.ofReal ((2 : ℝ)^(((d : ℝ)-a*τ)*n))) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC hs.tsum_ofReal_ne_top
  simpa only [Nat.add_comm, Nat.cast_add] using ENNReal.tendsto_sum_nat_add
    (fun n => C*ENNReal.ofReal ((2 : ℝ)^(((d : ℝ)-a*τ)*n))) ht

/-- Upper Weyl comparison for the actual constrained crossing. This is the
inequality which restores the minimum original Weyl weight after fine
deletion; the comparison includes every admissible path before the infimum. -/
theorem fine_crossing_upper_bound (D : ExtMetric X) (ξ : ℝ) (G : X → ℝ)
    (hcont : Continuous ((fun x => Real.exp (-(ξ * G x))) ∘ D.val))
    (U : Set X) (A B : Set U) (b : ℝ)
    (hG : ∀ x ∈ U, -(ξ * G x) ≤ b) :
    (D.weighted (fun x => Real.exp (-(ξ * G x))) hcont
      (fun _x => Real.exp_pos _)).internalSetDist U A B ≤
      ENNReal.ofReal (Real.exp b) * D.internalSetDist U A B := by
  have hb0 : ENNReal.ofReal (Real.exp b) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos b)).ne'
  simp only [ExtMetric.internalSetDist,
    ENNReal.mul_iInf_of_ne hb0 ENNReal.ofReal_ne_top]
  apply iInf_mono
  intro x
  apply iInf_mono
  intro hx
  apply iInf_mono
  intro y
  apply iInf_mono
  intro hy
  rw [D.internal_weighted]
  rw [← D.weightedDistOn_const U (Real.exp_pos b) x y]
  exact D.weightedDistOn_mono_weight U
    (fun z hz => Real.exp_le_exp.mpr (hG z hz)) _

/-- Formula (13.9) bounds the actual full-field constrained crossing. The
only threshold hypothesis concerns the already constructed fine metric. -/
theorem lower_shell_charge_le_crossing (D : ExtMetric X) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (G : X → ℝ)
    (hcont : Continuous ((fun x => Real.exp (-(ξ * G x))) ∘ D.val))
    (U : Set X) (A B : Set U) (g O τ c : ℝ) (ℓ : ℕ) (_hc : 0 ≤ c)
    (hG : ∀ x ∈ U, |G x - g| ≤ O)
    (hsmall : ENNReal.ofReal ((2 : ℝ) ^ (-τ * ℓ) * c) ≤
      (D.weighted (fun x => Real.exp (-(ξ * G x))) hcont
        (fun _x => Real.exp_pos _)).internalSetDist U A B) :
    ENNReal.ofReal (lowerShellCharge ℓ τ c ξ g O) ≤ D.internalSetDist U A B := by
  have hbound := fine_crossing_upper_bound D ξ G hcont U A B
    (-(ξ*g-ξ*O)) (fun x hx => by
      have hlo := (abs_le.mp (hG x hx)).1
      nlinarith [mul_nonneg hξ (show 0 ≤ G x-g+O by linarith)])
  have hexp : ENNReal.ofReal (Real.exp (ξ*g-ξ*O)) *
      ENNReal.ofReal (Real.exp (-(ξ*g-ξ*O))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  calc
    _ = ENNReal.ofReal (Real.exp (ξ*g-ξ*O)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-τ * ℓ) * c) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp [lowerShellCharge]
      ring
    _ ≤ ENNReal.ofReal (Real.exp (ξ*g-ξ*O)) *
        (ENNReal.ofReal (Real.exp (-(ξ*g-ξ*O))) * D.internalSetDist U A B) :=
      mul_le_mul_right (hsmall.trans hbound) _
    _ = _ := by rw [← mul_assoc, hexp, one_mul]

/-- Every own-metric shell-crossing path pays the restored charge. `A` and
`B` are the actual inner and outer boundary subsets of the closed shell `U`.
They can equally be any specified constrained crossing geometry. -/
theorem lower_shell_charge_le_path (D : ExtMetric X) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (G : X → ℝ)
    (hcont : Continuous ((fun x => Real.exp (-(ξ * G x))) ∘ D.val))
    (U : Set X) (A B : Set U) (g O τ c : ℝ) (ℓ : ℕ) (hc : 0 ≤ c)
    (hG : ∀ x ∈ U, |G x-g| ≤ O)
    (hsmall : ENNReal.ofReal ((2 : ℝ) ^ (-τ * ℓ) * c) ≤
      (D.weighted (fun x => Real.exp (-(ξ * G x))) hcont
        (fun _x => Real.exp_pos _)).internalSetDist U A B)
    (P : ℝ → X) (s t : ℝ) (hP : D.IsCurve P s t)
    (hU : MapsTo P (Icc s t) U)
    (hA : (⟨P s, hU (left_mem_Icc.mpr hP.1)⟩ : U) ∈ A)
    (hB : (⟨P t, hU (right_mem_Icc.mpr hP.1)⟩ : U) ∈ B) :
    ENNReal.ofReal (lowerShellCharge ℓ τ c ξ g O) ≤ D.len P s t := by
  exact (lower_shell_charge_le_crossing D hξ G hcont U A B g O τ c ℓ hc hG hsmall).trans
    ((D.internalSetDist_le U hA hB).trans (D.internal_le_len U hP hU))

/-- The all-scales-above-cutoff increment bound, with its actual pinning
scalar. The scalar cancels in the vector identity, so this uses the entire
coarse field rather than an independently recentered surrogate. Its
constants are uniform in the cutoff, center, and probability realization.
In particular `b=r` gives the missing above-`r` part of the proof of (2.14)
used in SV-14.12. -/
theorem full_coarse_above_cutoff_oscillation_tail {d : ℕ}
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ L : ℝ, 0 < L ∧ ∀ (b : Scale) (Y : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => Y x ω) →
      (∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K b.1 x)) →
      ∀ (z : Space d) (R t : ℝ), 0 ≤ R → 0 ≤ t →
        P {ω | ∃ x ∈ Metric.closedBall z (R*b.1),
          HigherDimLFPP.Osc.blockConst d L R+t < |Y x ω-Y z ω|} ≤
          ENNReal.ofReal (2*Real.exp (-t^2/(2*(R^2*L)))) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  refine ⟨L+1, by linarith, fun b Y hYc hYW z R t hR ht => ?_⟩
  apply HigherDimLQGMetric.wns_block_tail hW hYc hYW b.2
    (show 0 ≤ L+1 by linarith) _ z hR ht
  intro x y
  have he : KernelBand.wnsPt K b.1 x-KernelBand.wnsPt K b.1 y =
      coarseVector K b x-coarseVector K b y := by
    rw [← KernelBand.wnsPt_sub_origin K b x, ← KernelBand.wnsPt_sub_origin K b y]
    abel
  rw [he]
  exact (hL b x y).trans (by gcongr; linarith)

/-- Literal splitting of the anchored coarse vector at an intermediate
scale. It is valid for the paper's arbitrary compact smooth kernel; the
only discarded scale slice has Lebesgue measure zero. -/
theorem coarse_vector_band_split {d : ℕ} (K : NoiseKernel d)
    (a b : Scale) (hab : a.1 ≤ b.1) (x : Space d) :
    coarseVector K a x =
      (HigherDimLFPP.bandVec K.1 a.1 b.1 x-
        HigherDimLFPP.bandVec K.1 a.1 b.1 0)+coarseVector K b x := by
  apply Lp.ext
  filter_upwards [coeFn_coarseVector K a x, coeFn_coarseVector K b x,
    HigherDimLFPP.coeFn_bandVec K.2 a.2 b.1 x,
    HigherDimLFPP.coeFn_bandVec K.2 a.2 b.1 0,
    Lp.coeFn_sub (HigherDimLFPP.bandVec K.1 a.1 b.1 x)
      (HigherDimLFPP.bandVec K.1 a.1 b.1 0),
    Lp.coeFn_add (HigherDimLFPP.bandVec K.1 a.1 b.1 x-
      HigherDimLFPP.bandVec K.1 a.1 b.1 0) (coarseVector K b x),
    HigherDimLFPP.ae_fst_ne (d := d) a.1] with p ha hb hx h0 hs hp hne
  rw [ha, hp]
  simp only [Pi.add_apply]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hb, hx, h0]
  simp only [coarseRepresentative,
    HigherDimLFPP.bandKernel]
  rcases lt_or_gt_of_ne hne with hpa | hap
  · have hnot : p.1 ∉ Ici a.1 := not_le.mpr hpa
    have hnotb : p.1 ∉ Ici b.1 := not_le.mpr (hpa.trans_le hab)
    have hnotab : p.1 ∉ Ioo a.1 b.1 := fun h => (hpa.not_gt h.1)
    simp only [indicator_of_notMem hnot, indicator_of_notMem hnotb,
      indicator_of_notMem hnotab]
    ring
  · rcases lt_or_ge p.1 b.1 with hpb | hbp
    · simp only [indicator_of_mem (show p.1 ∈ Ici a.1 from hap.le),
        indicator_of_mem (show p.1 ∈ Ioo a.1 b.1 from ⟨hap, hpb⟩),
        indicator_of_notMem (show p.1 ∉ Ici b.1 from not_le.mpr hpb)]
      simp only [zero_sub]
      ring

    · simp only [indicator_of_mem (show p.1 ∈ Ici a.1 from hap.le),
        indicator_of_mem (show p.1 ∈ Ici b.1 from hbp),
        indicator_of_notMem (show p.1 ∉ Ioo a.1 b.1 from fun h => h.2.not_ge hbp)]
      ring

/-- Same-noise decomposition of every full coarse increment, simultaneously
at all points on one event. Continuity upgrades the countable dense-point
identity; no assumption concerning the pinning scalar's independence is
present. -/
theorem full_coarse_band_split_ae {d : ℕ}
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (a b : Scale) (hab : a.1 ≤ b.1)
    (G H B : Space d → Ω → ℝ)
    (hGc : ∀ ω, Continuous fun x => G x ω)
    (hHc : ∀ ω, Continuous fun x => H x ω)
    (hBc : ∀ ω, Continuous fun x => B x ω)
    (hGa : ∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K a.1 x))
    (hHa : ∀ x, H x =ᵐ[P] W (HigherDimLFPP.bandVec K.1 a.1 b.1 x))
    (hBa : ∀ x, B x =ᵐ[P] W (KernelBand.wnsPt K b.1 x))
    (z : Space d) :
    ∀ᵐ ω ∂P, ∀ x, G x ω-G z ω = H x ω-H z ω+(B x ω-B z ω) := by
  have he (x : Space d) :
      KernelBand.wnsPt K a.1 x-KernelBand.wnsPt K a.1 z =
        (HigherDimLFPP.bandVec K.1 a.1 b.1 x-HigherDimLFPP.bandVec K.1 a.1 b.1 z)+
          (KernelBand.wnsPt K b.1 x-KernelBand.wnsPt K b.1 z) := by
    have hsx := coarse_vector_band_split K a b hab x
    have hsz := coarse_vector_band_split K a b hab z
    rw [← KernelBand.wnsPt_sub_origin K a x] at hsx
    rw [← KernelBand.wnsPt_sub_origin K a z] at hsz
    rw [← KernelBand.wnsPt_sub_origin K b x] at hsx
    rw [← KernelBand.wnsPt_sub_origin K b z] at hsz
    calc _ = (KernelBand.wnsPt K a.1 x-KernelBand.wnsPt K a.1 0)-
          (KernelBand.wnsPt K a.1 z-KernelBand.wnsPt K a.1 0) := by abel
      _ = _ := by rw [hsx, hsz]; abel
  have hpoint (x : Space d) :
      (fun ω => G x ω-G z ω) =ᵐ[P]
        (fun ω => H x ω-H z ω+(B x ω-B z ω)) := by
    filter_upwards [HigherDimLQGMetric.wns_ae_sub hW hGa x z,
      HigherDimLQGMetric.wns_ae_sub hW hHa x z,
      HigherDimLQGMetric.wns_ae_sub hW hBa x z,
      hW.add_ae (HigherDimLFPP.bandVec K.1 a.1 b.1 x-
        HigherDimLFPP.bandVec K.1 a.1 b.1 z)
        (KernelBand.wnsPt K b.1 x-KernelBand.wnsPt K b.1 z)] with ω hG hH hB hsum
    rw [hG, he x, hsum, ← hH, ← hB]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  have : Countable D := hDc.to_subtype
  have hD : ∀ᵐ ω ∂P, ∀ x : D,
      G x ω-G z ω = H x ω-H z ω+(B x ω-B z ω) :=
    ae_all_iff.mpr fun x => hpoint x
  filter_upwards [hD] with ω hω
  have heq := Continuous.ext_on hDd ((hGc ω).sub continuous_const)
    (((hHc ω).sub continuous_const).add ((hBc ω).sub continuous_const))
    (fun x hx => hω ⟨x, hx⟩)
  exact congrFun heq

/-- Uniform full-coarse oscillation tail on a normalized buffer. Splitting
at its own diameter makes the above-buffer contribution independent of
the ratio `b/a`; the remaining variance is only `log(b/a)`. This sharper
split includes all scales above the reference radius, as required by
SV-14.12, and works for the polynomially enlarged mesh neighborhoods.
-/
theorem full_coarse_oscillation_tail {d : ℕ} [NeZero d]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ Lc Lb : ℝ, 0 < Lc ∧ 0 < Lb ∧
      ∀ (a b : Scale), a.1 ≤ b.1 →
      ∀ (G B H : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) →
      (∀ ω, Continuous fun x => B x ω) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K a.1 x)) →
      (∀ x, B x =ᵐ[P] W (KernelBand.wnsPt K b.1 x)) →
      HigherDimLFPP.IsBandVersion P W K.1 a.1 b.1 H →
      ∀ (z : Space d) (V t : ℝ), 0 < V → Real.log (b.1/a.1) ≤ V → 0 ≤ t →
        P {ω | ∃ x ∈ Metric.closedBall z b.1,
          2*HigherDimLFPP.SupB.supMean d Lb V (d*Real.log (2*b.1/a.1+1))+
            HigherDimLFPP.Osc.blockConst d Lc 1+3*t < |G x ω-G z ω|} ≤
          ENNReal.ofReal (2*Real.exp (-t^2/(2*V)))+
            ENNReal.ofReal (2*Real.exp (-t^2/(2*Lc))) := by
  obtain ⟨Lc, hLc, hcoarse⟩ := full_coarse_above_cutoff_oscillation_tail hW K
  obtain ⟨Lb, hLb, hband⟩ := HigherDimLFPP.exists_bandSup_bounds K.2
  refine ⟨Lc, Lb, hLc, hLb, fun a b hab G B H hGc hBc hGa hBa hH z V t hV hbV ht => ?_⟩
  let M := HigherDimLFPP.SupB.supMean d Lb V (d*Real.log (2*b.1/a.1+1))
  let C := HigherDimLFPP.Osc.blockConst d Lc 1
  let Eband := {ω | ∃ x ∈ HigherDimLFPP.Osc.box z b.1, M+t < |H x ω|}
  let Ecoarse := {ω | ∃ x ∈ Metric.closedBall z b.1, C+t < |B x ω-B z ω|}
  have hsplit := full_coarse_band_split_ae hW K a b hab G H B hGc hH.continuous hBc
    hGa hH.ae_eq hBa z
  have hballbox : Metric.closedBall z b.1 ⊆ HigherDimLFPP.Osc.box z b.1 := by
    intro x hx i
    have hcoord : |(x-z) i| ≤ ‖x-z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-z) i
    exact hcoord.trans (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx)
  have hsub : {ω | ∃ x ∈ Metric.closedBall z b.1, 2*M+C+3*t < |G x ω-G z ω|} ≤ᵐ[P]
      Eband ∪ Ecoarse := by
    filter_upwards [hsplit] with ω hω
    intro hbad
    by_contra hout
    have hn : ω ∉ Eband ∧ ω ∉ Ecoarse := not_or.mp hout
    obtain ⟨x, hx, hgt⟩ := hbad
    have hHx : |H x ω| ≤ M+t := le_of_not_gt fun h => hn.1 ⟨x, hballbox hx, h⟩
    have hHz : |H z ω| ≤ M+t := le_of_not_gt fun h =>
      hn.1 ⟨z, fun i => by simpa using b.2.le, h⟩
    have hBx : |B x ω-B z ω| ≤ C+t := le_of_not_gt fun h => hn.2 ⟨x, hx, h⟩
    have hinc : |G x ω-G z ω| ≤ |H x ω|+|H z ω|+|B x ω-B z ω| := by
      rw [hω x]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (hband hW a.2 hab hH hV hbV z b.2.le).2.2.2 ht
  · simpa only [one_mul, one_pow, mul_one] using
      hcoarse b B hBc hBa z 1 t zero_le_one ht

/-- The explicit Gaussian chaining mean is at most linear in any common
upper envelope for the point variance and logarithmic covering number. -/
theorem sup_mean_le_envelope (d : ℕ) (L A B t V q : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 1 ≤ t)
    (hV : V ≤ A*t) (hq : q ≤ B*t) :
    HigherDimLFPP.SupB.supMean d L V q ≤
      (2*Real.sqrt (1+B)*Real.sqrt (A/2)+
        HigherDimLFPP.Osc.blockConst d L (Real.sqrt d)+
        2*Real.sqrt (1+B)*Real.sqrt (Real.pi^2*((Real.sqrt d)^2*L)/8))*t := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hs : Real.sqrt (1+q) ≤ Real.sqrt (1+B)*Real.sqrt t := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1+B)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hv : Real.sqrt (V/2) ≤ Real.sqrt (A/2)*Real.sqrt t := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ A/2)]
    apply Real.sqrt_le_sqrt
    linarith
  have htS : Real.sqrt t ≤ t := Real.sqrt_le_self_iff.mpr (.inr ht)
  have hC := HigherDimLFPP.Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
  have hfirst : 2*Real.sqrt (1+q)*Real.sqrt (V/2) ≤
      (2*Real.sqrt (1+B)*Real.sqrt (A/2))*t := by
    calc _ ≤ 2*(Real.sqrt (1+B)*Real.sqrt t)*(Real.sqrt (A/2)*Real.sqrt t) := by
            gcongr
      _ = (2*Real.sqrt (1+B)*Real.sqrt (A/2))*(Real.sqrt t)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht0]
  have hthird : 2*Real.sqrt (1+q)*Real.sqrt (Real.pi^2*((Real.sqrt d)^2*L)/8) ≤
      (2*Real.sqrt (1+B)*Real.sqrt (Real.pi^2*((Real.sqrt d)^2*L)/8))*t := by
    calc _ ≤ 2*(Real.sqrt (1+B)*Real.sqrt t)*
          Real.sqrt (Real.pi^2*((Real.sqrt d)^2*L)/8) := by gcongr
      _ = (2*Real.sqrt (1+B)*Real.sqrt (Real.pi^2*((Real.sqrt d)^2*L)/8))*Real.sqrt t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htS (by positivity)
  dsimp [HigherDimLFPP.SupB.supMean]
  nlinarith [le_mul_of_one_le_right hC ht]

/-- The variance and logarithmic covering number of the polynomially
enlarged buffer share a logarithmic envelope, uniformly in its scale. -/
theorem polynomial_buffer_log_bounds (d k : ℕ) (A : ℝ) (hA : 1 ≤ A) (n : ℕ) :
    0 < 1+Real.log (A*(1+(n : ℝ))^k) ∧
    1+Real.log (A*(1+(n : ℝ))^k) ≤
      (1+Real.log A+k)*(1+Real.log (1+(n : ℝ))) ∧
    (d : ℝ)*Real.log (2*(A*(1+(n : ℝ))^k)+1) ≤
      ((d : ℝ)*(Real.log (2*A+1)+k))*(1+Real.log (1+(n : ℝ))) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hn1 : 1 ≤ 1+(n : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnp : 1 ≤ (1+(n : ℝ))^k := one_le_pow₀ hn1
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hln : 0 ≤ Real.log (1+(n : ℝ)) := Real.log_nonneg hn1
  have hl2A : 0 ≤ Real.log (2*A+1) := Real.log_nonneg (by linarith)
  have hlog : Real.log (A*(1+(n : ℝ))^k) =
      Real.log A+(k : ℝ)*Real.log (1+(n : ℝ)) := by
    rw [Real.log_mul hA0.ne' (by positivity), Real.log_pow]
  refine ⟨by rw [hlog]; positivity, ?_, ?_⟩
  · rw [hlog]
    nlinarith [mul_nonneg hlA hln, mul_nonneg (Nat.cast_nonneg k) hln]
  · have hlogle : Real.log (2*(A*(1+(n : ℝ))^k)+1) ≤
        Real.log (2*A+1)+(k : ℝ)*Real.log (1+(n : ℝ)) := by
      rw [← Real.log_pow, ← Real.log_mul (by positivity : 2*A+1 ≠ 0) (by positivity)]
      apply Real.log_le_log (by positivity)
      nlinarith
    have hlin : Real.log (2*A+1)+(k : ℝ)*Real.log (1+(n : ℝ)) ≤
        (Real.log (2*A+1)+k)*(1+Real.log (1+(n : ℝ))) := by
      nlinarith [mul_nonneg hl2A hln]
    exact (mul_le_mul_of_nonneg_left (hlogle.trans hlin) (Nat.cast_nonneg d)).trans_eq (by ring)

/-- The common logarithmic buffer envelope is sublinear in the mesh level. -/
theorem logarithmic_buffer_envelope_sublinear :
    Tendsto (fun n : ℕ => (1+Real.log (1+(n : ℝ)))/(n : ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => 1+(n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  have hi : Tendsto (fun n : ℕ => (1 : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl' : Tendsto (fun n : ℕ => Real.log (1+(n : ℝ))/(n : ℝ)) atTop (𝓝 0) := by
    convert hl using 1
    funext n
    simp only [Function.comp_apply, pow_one, one_mul]
    congr 1
    ring
  simpa only [← add_div, zero_add] using hi.add hl' 

/-- A Gaussian tail with sublinear variance beats every fixed exponential
at a positive linear threshold. This is purely the final numerical step
after the field estimates; it does not assume any random-field bound. -/
theorem gaussian_tail_sublinear_variance {V : ℕ → ℝ}
    (hV : ∀ n, 0 < V n)
    (hsub : Tendsto (fun n : ℕ => V n/(n : ℝ)) atTop (𝓝 0))
    (α β : ℝ) (hα : 0 < α) (_hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((α*n)^2)/(2*V n)) ≤ Real.exp (-β*n) := by
  have ht : Tendsto (fun n : ℕ => (2*β)*V n/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hsub.const_mul (2*β)
  filter_upwards [ht.eventually (Iio_mem_nhds (show 0 < α^2 by positivity)),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hvar : (2*β)*V n < α^2*n := (div_lt_iff₀ hn0).mp hn
  have hmul := mul_le_mul_of_nonneg_right hvar.le hn0.le
  have hquot : β*n ≤ ((α*n)^2)/(2*V n) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (hV n))).mpr
    nlinarith
  apply Real.exp_le_exp.mpr
  simpa only [neg_div, neg_mul] using neg_le_neg hquot

/-- Continuous full-coarse versions exist at every positive cutoff, using
the already constructed pinned point vectors. This is a theorem about the
shared white-noise field, and introduces no replacement field definition. -/
theorem exists_full_coarse_version {d : ℕ}
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (b : Scale) :
    ∃ B : Space d → Ω → ℝ, (∀ ω, Continuous fun x => B x ω) ∧
      (∀ x, Measurable (B x)) ∧
      ∀ x, B x =ᵐ[P] W (KernelBand.wnsPt K b.1 x) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  apply HigherDimLQGMetric.wns_exists_version hW (div_nonneg hL0 (sq_nonneg b.1))
  intro x y
  have he : KernelBand.wnsPt K b.1 x-KernelBand.wnsPt K b.1 y =
      coarseVector K b x-coarseVector K b y := by
    rw [← KernelBand.wnsPt_sub_origin K b x, ← KernelBand.wnsPt_sub_origin K b y]
    abel
  rw [he]
  exact (hL b x y).trans_eq (by ring)

/-- On every polynomially enlarged routing buffer, the full-coarse
oscillation at a positive linear threshold has an arbitrarily fast
exponential tail. The starting level is independent of the center and
cutoff. Taking `α=τ*log 2/(2*ξ)` gives precisely the oscillation bound in
SV-14.12, and `β>d*log 2` permits union over all relevant cells.

The continuous intermediate coarse and band versions are constructed
inside the proof. Only the shared full-coarse white-noise representation
is a hypothesis; an oscillation conclusion is never an input. -/
theorem polynomial_full_coarse_oscillation_probability {d : ℕ} [NeZero d]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (k : ℕ) (A α β : ℝ) (hA : 1 ≤ A) (hα : 0 < α) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (a : Scale) (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K a.1 x)) →
      P {ω | ∃ x ∈ Metric.closedBall z (a.1*(A*(1+(n : ℝ))^k)),
        α*n < |G x ω-G z ω|} ≤ ENNReal.ofReal (4*Real.exp (-β*n)) := by
  obtain ⟨Lc, Lb, hLc, hLb, htail⟩ := full_coarse_oscillation_tail hW K
  let e : ℕ → ℝ := fun n => 1+Real.log (1+(n : ℝ))
  let V : ℕ → ℝ := fun n => 1+Real.log (A*(1+(n : ℝ))^k)
  let q : ℕ → ℝ := fun n => (d : ℝ)*Real.log (2*(A*(1+(n : ℝ))^k)+1)
  let Av := 1+Real.log A+(k : ℝ)
  let Bv := (d : ℝ)*(Real.log (2*A+1)+(k : ℝ))
  let Kmean := 2*Real.sqrt (1+Bv)*Real.sqrt (Av/2)+
    HigherDimLFPP.Osc.blockConst d Lb (Real.sqrt d)+
    2*Real.sqrt (1+Bv)*Real.sqrt (Real.pi^2*((Real.sqrt d)^2*Lb)/8)
  let C := HigherDimLFPP.Osc.blockConst d Lc 1
  have hAv : 0 ≤ Av := by
    dsimp [Av]
    linarith [Real.log_nonneg hA, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hBv : 0 ≤ Bv := by
    dsimp [Bv]
    have : 0 ≤ Real.log (2*A+1) := Real.log_nonneg (by linarith)
    positivity
  have he (n : ℕ) : 1 ≤ e n := by
    dsimp [e]
    linarith [Real.log_nonneg (show 1 ≤ 1+(n : ℝ) by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
  have hV (n : ℕ) : 0 < V n := (polynomial_buffer_log_bounds d k A hA n).1
  have hVle (n : ℕ) : V n ≤ Av*e n := (polynomial_buffer_log_bounds d k A hA n).2.1
  have hqle (n : ℕ) : q n ≤ Bv*e n := (polynomial_buffer_log_bounds d k A hA n).2.2
  have hmean (n : ℕ) : HigherDimLFPP.SupB.supMean d Lb (V n) (q n) ≤ Kmean*e n :=
    sup_mean_le_envelope d Lb Av Bv (e n) (V n) (q n) hAv hBv (he n) (hVle n) (hqle n)
  have hVsub : Tendsto (fun n : ℕ => V n/(n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (hV n).le (Nat.cast_nonneg n))
      (fun n => div_le_div_of_nonneg_right (hVle n) (Nat.cast_nonneg n))
    simpa only [mul_div_assoc, mul_zero] using
      logarithmic_buffer_envelope_sublinear.const_mul Av
  have hCsub : Tendsto (fun n : ℕ => C/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmeansub : Tendsto (fun n : ℕ => (2*Kmean*e n+C)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [e, mul_div_assoc, add_div, zero_add, mul_zero] using
      (logarithmic_buffer_envelope_sublinear.const_mul (2*Kmean)).add hCsub
  have hLsub : Tendsto (fun n : ℕ => Lc/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hmeansub.eventually (Iio_mem_nhds (show 0 < α/2 by positivity))).and
      ((gaussian_tail_sublinear_variance hV hVsub (α/6) β (by positivity) hβ).and
        ((gaussian_tail_sublinear_variance (fun _ => hLc) hLsub (α/6) β (by positivity) hβ).and
          (eventually_ge_atTop (1 : ℕ)))))
  refine ⟨N, fun n hn a z G hGc hGa => ?_⟩
  obtain ⟨hMn, hVn, hLn, hn1⟩ := hN n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hM : 2*HigherDimLFPP.SupB.supMean d Lb (V n) (q n)+C+3*((α/6)*n) ≤ α*n := by
    have hM' := (div_lt_iff₀ hn0).mp hMn
    linarith [hmean n]
  let b : Scale := ⟨a.1*(A*(1+(n : ℝ))^k), by
    exact mul_pos a.2 (mul_pos (by linarith) (by positivity))⟩
  have hab : a.1 ≤ b.1 := by
    have hp : 1 ≤ (1+(n : ℝ))^k := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hpA : 1 ≤ A*(1+(n : ℝ))^k := one_le_mul_of_one_le_of_one_le hA hp
    exact le_mul_of_one_le_right a.2.le hpA
  have hratio : b.1/a.1 = A*(1+(n : ℝ))^k := by dsimp [b]; field_simp [a.2.ne']
  have hcover : (d : ℝ)*Real.log (2*b.1/a.1+1) = q n := by
    rw [show 2*b.1/a.1 = 2*(b.1/a.1) by ring, hratio]
  obtain ⟨B, hBc, -, hBa⟩ := exists_full_coarse_version hW K b
  obtain ⟨H, hH⟩ := HigherDimLFPP.exists_isBandVersion K.2 hW a.2 b.1
  have ht := htail a b hab G B H hGc hBc hGa hBa hH z (V n) ((α/6)*n)
    (hV n) (by rw [hratio]; dsimp [V]; linarith) (by positivity)
  rw [hcover] at ht
  refine (measure_mono ?_).trans (ht.trans ?_)
  · rintro ω ⟨x, hx, hgt⟩
    exact ⟨x, hx, hM.trans_lt hgt⟩
  · calc
      _ ≤ ENNReal.ofReal (2*Real.exp (-β*n))+ENNReal.ofReal (2*Real.exp (-β*n)) := by
        apply add_le_add <;> apply ENNReal.ofReal_le_ofReal
        · exact mul_le_mul_of_nonneg_left hVn (by norm_num)
        · exact mul_le_mul_of_nonneg_left hLn (by norm_num)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Union of the full-coarse oscillation failures over every relevant cell
and every mesh level. The arbitrary fast exponent from the preceding
theorem absorbs the exponential number of cells; independence is unused. -/
theorem polynomial_full_coarse_all_cells_probability {d : ℕ} [NeZero d]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (k : ℕ) (A α β : ℝ) (hA : 1 ≤ A) (hα : 0 < α) (hβ : 0 < β)
    (cells : ℕ → Finset (Space d)) (σ : ℕ → Scale)
    (G : ℕ → Space d → Ω → ℝ)
    (hGc : ∀ n ω, Continuous fun x => G n x ω)
    (hGa : ∀ n x, G n x =ᵐ[P] W (KernelBand.wnsPt K (σ n).1 x))
    (Cmesh : ℝ≥0∞)
    (hcount : ∀ n, (cells n).card ≤ Cmesh*ENNReal.ofReal ((2 : ℝ)^((d : ℝ)*n))) :
    ∃ N : ℕ, ∀ L ≥ N,
      P {ω | ∃ n ≥ L, ∃ v ∈ cells n,
        ∃ x ∈ Metric.closedBall v ((σ n).1*(A*(1+(n : ℝ))^k)),
          α*n < |G n x ω-G n v ω|} ≤
        ∑' j : ℕ, Cmesh*ENNReal.ofReal
          (4*Real.exp (((d : ℝ)*Real.log 2-β)*(L+j))) := by
  classical
  obtain ⟨N, hN⟩ := polynomial_full_coarse_oscillation_probability hW K k A α β hA hα hβ
  refine ⟨N, fun L hL => ?_⟩
  let bad (n : ℕ) (v : Space d) : Set Ω := {ω |
    ∃ x ∈ Metric.closedBall v ((σ n).1*(A*(1+(n : ℝ))^k)),
      α*n < |G n x ω-G n v ω|}
  have he : {ω | ∃ n ≥ L, ∃ v ∈ cells n, ω ∈ bad n v} =
      ⋃ j : ℕ, ⋃ v ∈ cells (L+j), bad (L+j) v := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hn, v, hv, hω⟩
      exact ⟨n-L, v, by simpa only [Nat.add_sub_of_le hn] using hv,
        by simpa only [Nat.add_sub_of_le hn] using hω⟩
    · rintro ⟨j, v, hv, hω⟩
      exact ⟨L+j, Nat.le_add_right _ _, v, hv, hω⟩
  change P {ω | ∃ n ≥ L, ∃ v ∈ cells n, ω ∈ bad n v} ≤ _
  rw [he]
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_tsum
  intro j
  have hnj : N ≤ L+j := hL.trans (Nat.le_add_right _ _)
  have hcard : P (⋃ v ∈ cells (L+j), bad (L+j) v) ≤
      (cells (L+j)).card*ENNReal.ofReal (4*Real.exp (-β*(L+j))) := by
    calc
      _ ≤ ∑ v ∈ cells (L+j), P (bad (L+j) v) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ cells (L+j), ENNReal.ofReal (4*Real.exp (-β*(L+j))) := by
        apply Finset.sum_le_sum
        intro v hv
        simpa only [bad, Nat.cast_add] using
          hN (L+j) hnj (σ (L+j)) v (G (L+j)) (hGc (L+j)) (hGa (L+j))
      _ = _ := by simp
  refine hcard.trans ?_
  calc
    _ ≤ (Cmesh*ENNReal.ofReal ((2 : ℝ)^((d : ℝ)*(L+j))))*
        ENNReal.ofReal (4*Real.exp (-β*(L+j))) := by
      apply mul_le_mul' _ le_rfl
      simpa only [Nat.cast_add] using hcount (L+j)
    _ = _ := by
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 2
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- The oscillation failure series tends to zero when its freely chosen
exponent beats the cell-count exponent. -/
theorem oscillation_failure_tail_tendsto_zero (γ : ℝ) (hγ : γ < 0)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    Tendsto (fun L : ℕ => ∑' j : ℕ,
      C*ENNReal.ofReal (4*Real.exp (γ*(L+j)))) atTop (𝓝 0) := by
  have hs : Summable (fun n : ℕ => 4*Real.exp (γ*n)) := by
    have h := (Real.summable_exp_nat_mul_iff.mpr hγ).mul_left 4
    simpa only [mul_comm] using h
  have hsum : (∑' n : ℕ, C*ENNReal.ofReal (4*Real.exp (γ*n))) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC hs.tsum_ofReal_ne_top
  simpa only [Nat.add_comm, Nat.cast_add] using ENNReal.tendsto_sum_nat_add
    (fun n => C*ENNReal.ofReal (4*Real.exp (γ*n))) hsum

/-- A four-prefactor Gaussian tail is a two-prefactor tail after a linear
shift of its mean. This adapter reuses the proved exponential-tail moment
conversion, without any new Gaussian concentration input. -/
theorem exp_moment_of_four_gaussian_tail
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS0 : ∀ ω, 0 ≤ S ω) (hSm : AEMeasurable S P)
    (M V u : ℝ) (hM : 0 ≤ M) (hV : 0 < V) (hu : 0 < u)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | M+t ≤ S ω} ≤ 4*Real.exp (-t^2/(2*V))) :
    Integrable (fun ω => Real.exp (u*S ω)) P ∧
      ∫ ω, Real.exp (u*S ω) ∂P ≤
        (1+2*u)*Real.exp (u*(M+2*V+1)+V*(u+1)^2/2) := by
  apply exp_moment_of_gaussian_upper_tail hS0 hSm (by positivity) hV hu
  intro t ht
  have hs : 0 ≤ t+2*V+1 := by positivity
  have hbound := htail (t+2*V+1) hs
  have hE : -((t+2*V+1)^2)/(2*V) ≤ -t^2/(2*V)-1 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hV)).mpr
    field_simp
    nlinarith [sq_nonneg V]
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfactor : 4*Real.exp (-1) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have htail' : 4*Real.exp (-((t+2*V+1)^2)/(2*V)) ≤ 2*Real.exp (-t^2/(2*V)) := by
    calc
      _ ≤ 4*Real.exp (-t^2/(2*V)-1) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num)
      _ = (4*Real.exp (-1))*Real.exp (-t^2/(2*V)) := by rw [Real.exp_sub, Real.exp_neg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
  simpa only [show M+2*V+1+t = M+(t+2*V+1) by ring] using hbound.trans htail' 

/-- Exponential moments of the actual full-coarse increment supremum on a
ball, uniformly in its center and scale. The right side is explicit in
`log(b/a)` and its logarithmic covering number. For `a=r*2^(-L)` and
`b=C*r`, both are `O(L+1)`, so this is the Gaussian moment envelope used in
SV-14.13 / (13.7), with no supremum-moment-shaped hypothesis. -/
theorem full_coarse_increment_sup_exp_moment {d : ℕ} [NeZero d]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ Lc Lb : ℝ, 0 < Lc ∧ 0 < Lb ∧
      ∀ (a b : Scale), a.1 ≤ b.1 → ∀ (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) →
      (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K a.1 x)) →
      ∀ (u V : ℝ), 0 < u → 0 < V → Real.log (b.1/a.1) ≤ V →
      let S : Ω → ℝ := fun ω => ⨆ x : Metric.closedBall z b.1, |G x ω-G z ω|
      let M := 2*HigherDimLFPP.SupB.supMean d Lb V (d*Real.log (2*b.1/a.1+1))+
        HigherDimLFPP.Osc.blockConst d Lc 1+1
      let T := 9*(V+Lc)
      Integrable (fun ω => Real.exp (u*S ω)) P ∧
        ∫ ω, Real.exp (u*S ω) ∂P ≤
          (1+2*u)*Real.exp (u*(M+2*T+1)+T*(u+1)^2/2) := by
  obtain ⟨Lc, Lb, hLc, hLb, htail⟩ := full_coarse_oscillation_tail hW K
  refine ⟨Lc, Lb, hLc, hLb, fun a b hab z G hGc hGm hGa u V hu hV hbV => ?_⟩
  have := hW.isProbabilityMeasure
  let C : Set (Space d) := Metric.closedBall z b.1
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall z b.1)
  have : Nonempty C := ⟨⟨z, Metric.mem_closedBall_self b.2.le⟩⟩
  let S : Ω → ℝ := fun ω => ⨆ x : C, |G x ω-G z ω|
  let M := 2*HigherDimLFPP.SupB.supMean d Lb V (d*Real.log (2*b.1/a.1+1))+
    HigherDimLFPP.Osc.blockConst d Lc 1+1
  let T := 9*(V+Lc)
  have hc : ∀ ω, Continuous fun x : C => |G x ω-G z ω| := fun ω =>
    (((hGc ω).comp continuous_subtype_val).sub continuous_const).abs
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq C
  have hseq : S = fun ω => ⨆ n : ℕ, |G (s n) ω-G z ω| := by
    funext ω
    exact LQGMetric.SupTail.iSup_eq_iSup_seq hc hs ω
  have hSm : Measurable S := by
    rw [hseq]
    exact Measurable.iSup fun n => continuous_abs.measurable.comp ((hGm (s n)).sub (hGm z))
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hM0 : 0 ≤ M := by
    dsimp [M, HigherDimLFPP.SupB.supMean]
    have hC := HigherDimLFPP.Osc.blockConst_nonneg d (L := Lc) zero_le_one
    have hB := HigherDimLFPP.Osc.blockConst_nonneg d (L := Lb) (Real.sqrt_nonneg (d : ℝ))
    positivity
  apply exp_moment_of_four_gaussian_tail hS0 hSm.aemeasurable M T u hM0 (by dsimp [T]; positivity) hu
  intro t ht
  obtain ⟨B, hBc, -, hBa⟩ := exists_full_coarse_version hW K b
  obtain ⟨H, hH⟩ := HigherDimLFPP.exists_isBandVersion K.2 hW a.2 b.1
  have hb := htail a b hab G B H hGc hBc hGa hBa hH z V (t/3) hV hbV (by positivity)
  have hsub : {ω | M+t ≤ S ω} ⊆ {ω | ∃ x ∈ Metric.closedBall z b.1,
      2*HigherDimLFPP.SupB.supMean d Lb V (d*Real.log (2*b.1/a.1+1))+
        HigherDimLFPP.Osc.blockConst d Lc 1+3*(t/3) < |G x ω-G z ω|} := by
    intro ω hω
    change M+t ≤ S ω at hω
    have hlt : M-1+t < S ω := by linarith
    have hbdd : BddAbove (range fun x : C => |G x ω-G z ω|) := (isCompact_range (hc ω)).bddAbove
    obtain ⟨x, hx⟩ := (lt_ciSup_iff hbdd).mp hlt
    exact ⟨x, x.2, by dsimp [M] at hx; linarith⟩
  have hreal := ENNReal.toReal_le_of_le_ofReal (show 0 ≤
      2*Real.exp (-(t/3)^2/(2*V))+2*Real.exp (-(t/3)^2/(2*Lc)) by positivity)
    ((measure_mono hsub).trans (hb.trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)])))
  apply hreal.trans
  have hVt : -(t/3)^2/(2*V) ≤ -t^2/(2*T) := by
    dsimp [T]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg t) hLc.le]
  have hLt : -(t/3)^2/(2*Lc) ≤ -t^2/(2*T) := by
    dsimp [T]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg t) hV.le]
  nlinarith [Real.exp_le_exp.mpr hVt, Real.exp_le_exp.mpr hLt]

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.inverse_crossing_dyadic_probability
#print axioms PositiveQMetric.S14.lower_shell_all_levels_probability
#print axioms PositiveQMetric.S14.lower_shell_charge_le_path
#print axioms PositiveQMetric.S14.lower_shell_dyadic_union_probability
#print axioms PositiveQMetric.S14.lower_shell_failure_tail_tendsto_zero
#print axioms PositiveQMetric.S14.polynomial_full_coarse_oscillation_probability
#print axioms PositiveQMetric.S14.polynomial_full_coarse_all_cells_probability
#print axioms PositiveQMetric.S14.oscillation_failure_tail_tendsto_zero

#print axioms PositiveQMetric.S14.fine_weighted_crossing_dyadic_probability
#print axioms PositiveQMetric.S14.full_coarse_above_cutoff_oscillation_tail
#print axioms PositiveQMetric.S14.full_coarse_band_split_ae
#print axioms PositiveQMetric.S14.full_coarse_oscillation_tail

#print axioms PositiveQMetric.S14.full_coarse_increment_sup_exp_moment
