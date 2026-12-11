import PositiveQMetric.S14.LowerCharges

/-!
# SV-14.12 assembled: lower shells, full-coarse oscillations and ratios

Lemma 13.7, (13.6) and (13.9), paper text lines 3076–3106 (PDF pp. 57–58).
One event, with failure at most the lower-shell tail plus the full-coarse
oscillation tail (both tending to zero uniformly as `L → ∞`), on which for all
levels `ℓ ≥ L` and all relevant cells `v`:

* the full coarse field oscillates by at most `O_ℓ = τ ℓ log 2 /(2ξ)` on the
  polynomially enlarged neighbourhood of `v` (so `2ξ O_ℓ = τ ℓ log 2`);
* for both metrics `M ∈ {D, E}` (indexed by `Bool`), every own-metric
  crossing of the shell buffer has length at least the literal lower charge
  (13.9) `Lᴹ_ℓ(v) = 2^{-τℓ} cᴹ_(σ_ℓ) exp(ξ G_(σ_ℓ)(v) - ξ O_ℓ)`;
* the upper charge (13.8) and the lower charges satisfy (13.6) with a
  deterministic `C_τ`.

Assembled from `lower_shell_dyadic_union_probability` (inverse moments of the
actual fine crossings, Markov and a cell/scale union bound; no label
independence), `polynomial_full_coarse_all_cells_probability` (Lemma 2.5 /
(2.14) for the full coarse field), `lower_shell_charge_le_path` (minimum Weyl
weight) and `upper_lower_charge_ratios`. The fine inverse moments are the
SV-14.10 output (hypothesis `hmom`), the profile loss the (13.2) consequence
`hprof`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S14

/-- The cell/scale union of full-coarse oscillation failures with the level
threshold chosen before the cells, scales and field (uniform in the annulus). -/
theorem polynomial_full_coarse_all_cells_probability_uniform {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (k : ℕ) (A α β : ℝ) (hA : 1 ≤ A) (hα : 0 < α) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ (cells : ℕ → Finset (Space d)) (σ : ℕ → Scale)
      (G : ℕ → Space d → Ω → ℝ),
      (∀ n ω, Continuous fun x => G n x ω) →
      (∀ n x, G n x =ᵐ[P] W (KernelBand.wnsPt K (σ n).1 x)) →
      ∀ (Cmesh : ℝ≥0∞),
      (∀ n, (cells n).card ≤ Cmesh*ENNReal.ofReal ((2 : ℝ)^((d : ℝ)*n))) →
      ∀ L ≥ N,
      P {ω | ∃ n ≥ L, ∃ v ∈ cells n,
        ∃ x ∈ Metric.closedBall v ((σ n).1*(A*(1+(n : ℝ))^k)),
          α*n < |G n x ω-G n v ω|} ≤
        ∑' j : ℕ, Cmesh*ENNReal.ofReal
          (4*Real.exp (((d : ℝ)*Real.log 2-β)*(L+j))) := by
  classical
  obtain ⟨N, hN⟩ := polynomial_full_coarse_oscillation_probability hW K k A α β hA hα hβ
  refine ⟨N, fun cells σ G hGc hGa Cmesh hcount L hL => ?_⟩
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

/-- SV-14.12 (`lower_mesh_charges` and `upper_lower_charge_ratios`, assembled).
The constant `C_τ`, the failure tail and the level threshold `N` are chosen
before all annulus data, so the statement is uniform in `z, r`. -/
theorem lower_mesh_charges {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ξ τ a : ℝ} (hξ : 0 < ξ) (hτ : 0 < τ) (ha : 0 < a) (hdecay : (d : ℝ) - a * τ < 0)
    (k : ℕ) (A : ℝ) (hA : 1 ≤ A) (Cmesh : ℝ≥0∞) (hCmesh : Cmesh ≠ ⊤)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤)
    (Cup Cprof : ℝ) (hCup : 0 ≤ Cup) (hCprof : 1 ≤ Cprof) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ ∃ tail : ℕ → ℝ≥0∞, Tendsto tail atTop (𝓝 0) ∧ ∃ N : ℕ,
    ∀ (M : Bool → Ω → ExtMetric (Space d))
      (cells : ℕ → Finset (Space d))
      (_hcount : ∀ n, (cells n).card ≤ Cmesh * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * n)))
      (σ : ℕ → Scale) (G : ℕ → Space d → Ω → ℝ)
      (_hGc : ∀ n ω, Continuous fun x => G n x ω)
      (_hGa : ∀ n x, G n x =ᵐ[P] W (KernelBand.wnsPt K (σ n).1 x))
      (hcont : ∀ m n ω, Continuous ((fun x => Real.exp (-(ξ * G n x ω))) ∘ (M m ω).val))
      (U : ℕ → Space d → Set (Space d)) (Ain Bout : ∀ ℓ v, Set (U ℓ v))
      (_hU : ∀ ℓ v, U ℓ v ⊆ Metric.closedBall v ((σ ℓ).1 * (A * (1 + (ℓ : ℝ)) ^ k)))
      (c : Bool → ℕ → ℝ) (_hc : ∀ m ℓ, 0 < c m ℓ) (L₀ : ℕ)
      (_hY : ∀ m ℓ v, AEMeasurable (fun ω => (ENNReal.ofReal (c m ℓ) /
        ((M m ω).weighted (fun x => Real.exp (-(ξ * G ℓ x ω))) (hcont m ℓ ω)
          (fun _ => Real.exp_pos _)).internalSetDist (U ℓ v) (Ain ℓ v) (Bout ℓ v)) ^ a) P)
      (_hmom : ∀ ℓ ≥ L₀, ∀ m, ∀ v ∈ cells ℓ,
        (∫⁻ ω, (ENNReal.ofReal (c m ℓ) /
          ((M m ω).weighted (fun x => Real.exp (-(ξ * G ℓ x ω))) (hcont m ℓ ω)
            (fun _ => Real.exp_pos _)).internalSetDist (U ℓ v) (Ain ℓ v) (Bout ℓ v)) ^ a ∂P) ≤
          Cinv)
      (R : ℝ) (_hR : 0 < R)
      (_hprof : ∀ ℓ, c true ℓ / c false ℓ ≤ Cprof * R * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1))),
      ∀ L, max N L₀ ≤ L → ∃ event : Set Ω, P eventᶜ ≤ tail L ∧
        ∀ ω ∈ event, ∀ ℓ, L ≤ ℓ → ∀ v ∈ cells ℓ,
          (∀ x ∈ Metric.closedBall v ((σ ℓ).1 * (A * (1 + (ℓ : ℝ)) ^ k)),
            |G ℓ x ω - G ℓ v ω| ≤ τ * Real.log 2 / (2 * ξ) * ℓ) ∧
          (∀ (m : Bool) (Pc : ℝ → Space d) (s t : ℝ) (hP : (M m ω).IsCurve Pc s t)
            (hPU : MapsTo Pc (Icc s t) (U ℓ v)),
            (⟨Pc s, hPU (left_mem_Icc.mpr hP.1)⟩ : U ℓ v) ∈ Ain ℓ v →
            (⟨Pc t, hPU (right_mem_Icc.mpr hP.1)⟩ : U ℓ v) ∈ Bout ℓ v →
            ENNReal.ofReal (lowerShellCharge ℓ τ (c m ℓ) ξ (G ℓ v ω)
              (τ * Real.log 2 / (2 * ξ) * ℓ)) ≤ (M m ω).len Pc s t) ∧
          (upperLinkCharge d ℓ Cup (c true ℓ) ξ (G ℓ v ω) (τ * Real.log 2 / (2 * ξ) * ℓ) ≤
              Cτ * R * (2 : ℝ) ^ (5 * τ * ℓ) *
                lowerShellCharge ℓ τ (c false ℓ) ξ (G ℓ v ω) (τ * Real.log 2 / (2 * ξ) * ℓ) ∧
            upperLinkCharge d ℓ Cup (c true ℓ) ξ (G ℓ v ω) (τ * Real.log 2 / (2 * ξ) * ℓ) ≤
              Cτ * (2 : ℝ) ^ (5 * τ * ℓ) *
                lowerShellCharge ℓ τ (c true ℓ) ξ (G ℓ v ω) (τ * Real.log 2 / (2 * ξ) * ℓ)) := by
  classical
  obtain ⟨Cτ, hCτ, hratio⟩ := upper_lower_charge_ratios d Cup Cprof hCup hCprof hτ
  set α : ℝ := τ * Real.log 2 / (2 * ξ) with hα
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαpos : 0 < α := by positivity
  set β : ℝ := (d : ℝ) * Real.log 2 + 1 with hβ
  have hβpos : 0 < β := by positivity
  obtain ⟨N₁, hosc⟩ := polynomial_full_coarse_all_cells_probability_uniform hW K k A α β hA
    hαpos hβpos
  let lowerTail : ℕ → ℝ≥0∞ := fun L => ∑' j : ℕ,
    (2 * Cmesh * Cinv) * ENNReal.ofReal ((2 : ℝ) ^ (((d : ℝ) - a * τ) * (L + j)))
  let oscTail : ℕ → ℝ≥0∞ := fun L => ∑' j : ℕ,
    Cmesh * ENNReal.ofReal (4 * Real.exp (((d : ℝ) * Real.log 2 - β) * (L + j)))
  have hlow := lower_shell_failure_tail_tendsto_zero d a τ hdecay (2 * Cmesh * Cinv)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hCmesh) hCinv)
  have hoscT := oscillation_failure_tail_tendsto_zero ((d : ℝ) * Real.log 2 - β)
    (by rw [hβ]; linarith) Cmesh hCmesh
  refine ⟨Cτ, hCτ, fun L => lowerTail L + oscTail L, by
    simpa only [add_zero] using hlow.add hoscT, N₁,
    fun M cells hcount σ G hGc hGa hcont U Ain Bout hU c hc L₀ hY hmom R hR hprof L hL => ?_⟩
  let Y : Bool → ℕ → Space d → Ω → ℝ≥0∞ := fun m ℓ v ω =>
    ((M m ω).weighted (fun x => Real.exp (-(ξ * G ℓ x ω))) (hcont m ℓ ω)
      (fun _ => Real.exp_pos _)).internalSetDist (U ℓ v) (Ain ℓ v) (Bout ℓ v)
  let F₁ : Set Ω := {ω | ∃ ℓ ≥ L, ∃ m, ∃ v ∈ cells ℓ,
    Y m ℓ v ω < ENNReal.ofReal ((2 : ℝ) ^ (-τ * ℓ)) * ENNReal.ofReal (c m ℓ)}
  let F₂ : Set Ω := {ω | ∃ n ≥ L, ∃ v ∈ cells n,
    ∃ x ∈ Metric.closedBall v ((σ n).1 * (A * (1 + (n : ℝ)) ^ k)),
      α * n < |G n x ω - G n v ω|}
  have hF₁ : P F₁ ≤ lowerTail L :=
    lower_shell_dyadic_union_probability P cells Y (fun m ℓ => ENNReal.ofReal (c m ℓ))
      d a τ ha Cmesh Cinv L (fun m ℓ => (ENNReal.ofReal_pos.mpr (hc m ℓ)).ne')
      (fun m ℓ => ENNReal.ofReal_ne_top) hcount hY
      (fun ℓ hℓ m v hv => hmom ℓ ((le_max_right _ _).trans (hL.trans hℓ)) m v hv)
  have hF₂ : P F₂ ≤ oscTail L := hosc cells σ G hGc hGa Cmesh hcount L
    ((le_max_left _ _).trans hL)
  refine ⟨(F₁ ∪ F₂)ᶜ, ?_, ?_⟩
  · rw [compl_compl]
    exact (measure_union_le _ _).trans (add_le_add hF₁ hF₂)
  · intro ω hω ℓ hℓ v hv
    rw [mem_compl_iff, mem_union, not_or] at hω
    obtain ⟨h₁, h₂⟩ := hω
    have hG : ∀ x ∈ Metric.closedBall v ((σ ℓ).1 * (A * (1 + (ℓ : ℝ)) ^ k)),
        |G ℓ x ω - G ℓ v ω| ≤ α * ℓ := by
      intro x hx
      by_contra hlt
      exact h₂ ⟨ℓ, hℓ, v, hv, x, hx, lt_of_not_ge hlt⟩
    refine ⟨hG, fun m Pc s t hP hPU hA' hB' => ?_, ?_⟩
    · have hsmall : ENNReal.ofReal ((2 : ℝ) ^ (-τ * ℓ) * c m ℓ) ≤ Y m ℓ v ω := by
        by_contra hlt
        apply h₁
        refine ⟨ℓ, hℓ, m, v, hv, ?_⟩
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        exact lt_of_not_ge hlt
      exact lower_shell_charge_le_path (M m ω) hξ.le (fun x => G ℓ x ω) (hcont m ℓ ω)
        (U ℓ v) (Ain ℓ v) (Bout ℓ v) (G ℓ v ω) (α * ℓ) τ (c m ℓ) ℓ (hc m ℓ).le
        (fun x hx => hG x (hU ℓ v hx)) hsmall Pc s t hP hPU hA' hB'
    · have hosc2 : 2 * ξ * (α * ℓ) ≤ τ * ℓ * Real.log 2 := by
        rw [hα]
        field_simp
        rfl
      exact hratio ℓ (c false ℓ) (c true ℓ) R ξ (G ℓ v ω) (α * ℓ) (hc false ℓ) (hc true ℓ) hR
        (hprof ℓ) hosc2

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.polynomial_full_coarse_all_cells_probability_uniform
#print axioms PositiveQMetric.S14.lower_mesh_charges
