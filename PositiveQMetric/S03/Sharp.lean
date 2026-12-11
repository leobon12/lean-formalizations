import PositiveQMetric.S03.Unconditional
import PositiveQMetric.Bridges.F0.S05
import PositiveQMetric.S04.B_Inputs

/-!
# §3 for the sharp field `X_n = H_n`

Paper §3, text lines 662–853 (PDF pp. 13–16), in the sharp cutoff model used by §5 (SV-05.15)
and §7: the terminal field is the continuous sharp field `H_n` (band `(2^{-n},1)`), the coarse
field at level `m` is `H_m` itself (no mollifier), and the fine field is the band
`H_{m,n} = H_n − H_m` (`(2^{-n},2^{-m})`).

* (3.1): `sharp_split` (exact, every outcome), `sharp_fine_scaling` (the whole process
  `x ↦ H_{m,n}(z + 2^{-m}x)` has the law of `H_{n-m}`), `sharp_fine_independent`,
  `sharp_rigid_invariance` (translations and every orthogonal map).
* (3.3): `meshGood_failure_sharp`, `meshGood_noise_local_sharp` (finite range `2 + R_K`).
* (3.4): `good_mesh_event_sharp`, from the general `good_mesh_event_of` (any probability-one
  regular event; the sharp split needs none).

The raw chaining (3.5), Proposition 3.3, (3.2) for the sharp quantile and the named input
`SV03RawSuccessiveMeshInput` of §§4/5/7 follow below.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox nbr)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped NNReal ENNReal

namespace PositiveQMetric

/-! ### The sharp fine field and (3.1) -/

section Fields

variable {d : ℕ} {Ω : Type*}

/-- The sharp fine field `H_{k,t} = H_t − H_k` on the source domain `k ≤ t`. -/
def sharpFine (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (p : CutoffPair) (ω : Ω) : C(Space d, ℝ) :=
  sourceSharp Hs hc p.1.2 ω - sourceSharp Hs hc p.1.1 ω

theorem sharpFine_natCutoffs (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) {m n : ℕ} (hmn : m ≤ n) :
    sharpFine Hs hc (natCutoffs m n hmn) = Bridges.natSharpFine Hs hc m n := rfl

/-- (3.1), sharp model: `H_n = H_m + H_{m,n}` exactly, for every outcome and point. -/
theorem sharp_split (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (ω : Ω) (m n : ℕ) (hmn : m ≤ n) (x : Space d) :
    sourceSharp Hs hc n ω x =
      sourceSharp Hs hc m ω x + sharpFine Hs hc (natCutoffs m n hmn) ω x := by
  simp only [sharpFine, natCutoffs, ContinuousMap.sub_apply]
  ring

end Fields

section Laws

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

theorem measurable_sharpFine_nat {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x))
    {m n : ℕ} (hmn : m ≤ n) : Measurable (sharpFine Hs hc (natCutoffs m n hmn)) :=
  Bridges.measurable_natSharpFine hc hm m n

/-- (3.1), sharp model: the whole fine process at `z + 2^{-m}·` has the law of `H_{n-m}`. -/
theorem sharp_fine_scaling (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {m n : ℕ} (hmn : m ≤ n) (z : Space d) :
    IdentDistrib (fun ω => fieldPullback (rscale m) z
        (sharpFine Hs (fun k => (hH k).continuous) (natCutoffs m n hmn) ω))
      (sourceSharp Hs (fun k => (hH k).continuous) ((n - m : ℕ) : ℝ≥0)) P P := by
  have hc : ∀ k, ∀ ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  have hm : ∀ k x, Measurable (Hs k x) := fun k => (hH k).measurable
  refine ⟨?_, (Bridges.measurable_sourceSharp hc hm _).aemeasurable, ?_⟩
  · exact ((ContinuousMap.continuous_precomp
      (⟨fun x => z + rscale m • x, by fun_prop⟩ : C(Space d, Space d))).measurable.comp
      (Bridges.measurable_natSharpFine hc hm m n)).aemeasurable
  · exact HigherDimLFPP.map_contField_eq_of_map_eq
      (fun ω => ((hc n ω).sub (hc m ω)).comp (by fun_prop :
        Continuous fun x : Space d => z + rscale m • x))
      (fun x => (hm n _).sub (hm m _)) (hc _) (fun x => hm _ x)
      (Bridges.map_sharpBand_scaled hW K hH hmn z)

/-- (3.1), sharp model: the coarse field `H_m` and the fine field `H_{m,n}` are independent. -/
theorem sharp_fine_independent (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {m n : ℕ} (hmn : m ≤ n) :
    IndepFun (sourceSharp Hs (fun k => (hH k).continuous) m)
      (sharpFine Hs (fun k => (hH k).continuous) (natCutoffs m n hmn)) P := by
  rw [indepFun_continuousMap_iff]
  have hle : (dyadicScale (n : ℝ≥0)).1 ≤ (dyadicScale (m : ℝ≥0)).1 := by
    change (2 : ℝ) ^ (-((n : ℝ≥0) : ℝ)) ≤ 2 ^ (-((m : ℝ≥0) : ℝ))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (by exact_mod_cast hmn))
  have hm1 : (dyadicScale (m : ℝ≥0)).1 ≤ 1 := dyadicScale_le_one _
  refine hW.indepFun_of_ae_eq
    (fun x => HigherDimLFPP.bandVec K.1 (dyadicScale (m : ℝ≥0)).1 1 x)
    (fun x => HigherDimLFPP.bandVec K.1 (dyadicScale (n : ℝ≥0)).1 (dyadicScale (m : ℝ≥0)).1 x)
    (fun x y => HigherDimLFPP.inner_bandVec_eq_zero_of_le K.2 (dyadicScale _).2 (dyadicScale _).2
      ((min_le_right _ _).trans (le_max_left _ _)) x y)
    (fun x => (hH (m : ℝ≥0)).ae_eq x) (fun x => ?_)
  have hs := sharpIntegral_split hW K (m : ℝ≥0) (n : ℝ≥0) (by exact_mod_cast hmn) x
  filter_upwards [(hH (n : ℝ≥0)).ae_eq x, (hH (m : ℝ≥0)).ae_eq x, hs] with ω h1 h2 h3
  simp only [sharpIntegral, bandIntegral, bandVector_eq_bandVec] at h3
  change Hs n x ω - Hs m x ω = W (HigherDimLFPP.bandVec K.1 (dyadicScale (n : ℝ≥0)).1
    (dyadicScale (m : ℝ≥0)).1 x) ω
  rw [h1, h2, h3]
  ring

/-- SV-03.1, sharp model: the law of the continuous sharp field `H_t` is invariant under every
rigid motion `x ↦ z + O x` (translations and orthogonal maps, by radiality of `K`). -/
theorem sharp_rigid_invariance (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (t : ℝ≥0)
    (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IdentDistrib (fun ω => (sourceSharp Hs (fun k => (hH k).continuous) t ω).comp
        ⟨fun x => z + O x, continuous_const.add O.continuous⟩)
      (sourceSharp Hs (fun k => (hH k).continuous) t) P P := by
  have := hW.isProbabilityMeasure
  have hc : ∀ k, ∀ ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  have hmeas := Bridges.measurable_sourceSharp hc (fun k => (hH k).measurable) t
  let T : C(Space d, Space d) := ⟨fun x => z + O x, continuous_const.add O.continuous⟩
  refine ⟨((ContinuousMap.continuous_precomp T).measurable.comp hmeas).aemeasurable,
    hmeas.aemeasurable, ?_⟩
  have h1 : P.map (fun ω (x : Space d) => Hs t (z + O x) ω) =
      P.map (fun ω (x : Space d) =>
        W (HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 (z + O x)) ω) :=
    HigherDimLQGMetric.map_eq_of_forall_ae_eq
      (measurable_pi_iff.mpr fun x => (hH t).measurable _)
      (measurable_pi_iff.mpr fun x => hW.measurable _) (fun x => (hH t).ae_eq (z + O x))
  have h2 := hW.map_bandVec_sim_mul_eq hW K.2 O z one_pos
    (a := fun _ : Space d => (dyadicScale t).1) (b := fun _ => 1)
    (fun _ => (dyadicScale t).2) id
  simp only [one_mul, one_smul, id] at h2
  have h3 : P.map (fun ω (x : Space d) =>
        W (HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 x) ω) =
      P.map (fun ω (x : Space d) => Hs t x ω) :=
    HigherDimLQGMetric.map_eq_of_forall_ae_eq
      (measurable_pi_iff.mpr fun x => hW.measurable _)
      (measurable_pi_iff.mpr fun x => (hH t).measurable x) (fun x => ((hH t).ae_eq x).symm)
  exact HigherDimLFPP.map_contField_eq_of_map_eq
    (H := fun x ω => Hs t (z + O x) ω) (H' := fun x ω => Hs t x ω)
    (fun ω => (hc t ω).comp T.continuous) (fun x => (hH t).measurable _) (hc t)
    (fun x => (hH t).measurable x) (h1.trans (h2.trans h3))

end Laws

/-! ### Label laws and the event (3.4), for any field with the label facts -/

section Labels

/-- The neighbour-distance law of a fine label from a process scaling law and the orthogonal
invariance of the target field (the argument of `fine_neighbor_distance_law`, with the two
facts as hypotheses). -/
theorem fine_neighbor_distance_law_of {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Fm Y : Ω → C(Space d, ℝ)} {s : ℝ} (hs : 0 < s) (ξ : ℝ) (v : Zd d)
    (hscale : IdentDistrib (fun ω => fieldPullback s (latPt s v) (Fm ω)) Y P P)
    (hrot : ∀ O : Space d ≃ₗᵢ[ℝ] Space d,
      IdentDistrib (fun ω => (Y ω).comp ⟨O, O.continuous⟩) Y P P)
    (i : Fin d) (neg : Bool) :
    IdentDistrib (fun ω => lfppDistOn ξ (Fm ω) (obox (latPt s v) (2 * s))
        (latPt s v) (latPt s (nbr v i neg)))
      (fun ω => s * lfppDistOn ξ (Y ω) (HigherDimLFPP.cube d) 0 (HigherDimLFPP.e₁ d)) P P := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let O := DGZ.signedSwap i₀ i neg
  let T : C(Space d, Space d) := ⟨O, O.continuous⟩
  have hrot' : IdentDistrib (fun ω => (fieldPullback s (latPt s v) (Fm ω)).comp T)
      (fun ω => (Y ω).comp T) P P :=
    hscale.comp (ContinuousMap.continuous_precomp T).measurable
  have hdist := (hrot'.trans (hrot O)).comp
    ((HigherDimLFPP.measurable_lfppDistOn_continuousMap
      (HigherDimLFPP.isOpen_cube d) ξ 0 (HigherDimLFPP.e₁ d)).const_mul s)
  convert hdist using 1
  · funext ω
    have h := lfppDistOn_sim O (latPt s v) hs ξ (Fm ω) (obox (latPt s v) (2 * s))
      0 (HigherDimLFPP.e₁ d)
    rw [map_zero, smul_zero, add_zero,
      DGZ.latPt_add_smul_signedSwap_e₁ v i₀ i rfl neg,
      DGZ.preimage_obox_signedSwap hs v i₀ i neg] at h
    exact h
  · rfl

private theorem rscale_succ_half (m : ℕ) : rscale (m + 1) = rscale m / 2 := by
  simp only [rscale, pow_succ, div_eq_mul_inv]

/-- `fine_mesh_label_properties` from the two label facts alone: the one-site failure bound
(3.3) and the finite noise footprint `R_g` of a good label. -/
theorem fine_mesh_label_properties_of {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)} (z : Space d) (R : ℝ) {Rg : ℝ}
    (hfail : ∀ ξ q : ℝ, 0 < q → q < 1 → ∀ (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      P (meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
        (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R) v)ᶜ ≤
        2 * d * (1 - ENNReal.ofReal q))
    (hloc : ∀ (ξ b : ℝ) (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      MeasurableSet[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt (rscale m) v) (Rg * rscale m)) (rscale m)]
        (meshGood ξ (F (natCutoffs m n hmn)) (rscale m) b (cbox z R) v)) :
    ∃ Rstar N : ℕ, ∀ ξ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
      let Good : (m : ℕ) → m ≤ n → Zd d → Set Ω := fun m hmn =>
        meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
          (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R)
      let pbad : ℝ≥0∞ := (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q))
      (∀ (m : ℕ) (hmn : m ≤ n), (∀ v, MeasurableSet (Good m hmn v)) ∧
        (∀ v, P (Good m hmn v)ᶜ ≤ pbad) ∧
        ProductBound P (fun v => (Good m hmn v)ᶜ) (Rstar : ℤ) ∧
        ∀ ω, {v | ω ∉ Good m hmn v} ⊆
          (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))) ∧
      (∀ (m : ℕ) (hmn : m < n),
        let Nice := meshNice (Good m hmn.le) (Good (m + 1) hmn)
        (∀ v, MeasurableSet (Nice v)) ∧ (∀ v, P (Nice v)ᶜ ≤ pbad) ∧
        ProductBound P (fun v => (Nice v)ᶜ) (Rstar : ℤ) ∧
        ∀ ω, {v | ω ∉ Nice v} ⊆
          (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))) := by
  let Rn := max Rg (3 + Rg / 2)
  let Rstar : ℕ := ⌈2 * Rn⌉₊ + 2
  let N₀ : ℕ := ⌈‖z‖ + R⌉₊ + 1
  let N : ℕ := 2 * N₀ + 6
  have hstar : 2 * Rn ≤ ((Rstar : ℤ) : ℝ) := by
    have h := Nat.le_ceil (2 * Rn)
    dsimp only [Rstar]
    push_cast
    linarith
  have hstarg : 2 * Rg ≤ ((Rstar : ℤ) : ℝ) :=
    (by linarith [le_max_left Rg (3 + Rg / 2)] : 2 * Rg ≤ 2 * Rn).trans hstar
  have hN₀ : ‖z‖ + R ≤ (N₀ : ℝ) := by
    have h := Nat.le_ceil (‖z‖ + R)
    dsimp only [N₀]
    push_cast
    linarith
  have hN : ‖z‖ + R ≤ (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ (N₀ : ℝ))]
  have hpb : ∀ q : ℝ, 2 * (d : ℝ≥0∞) * (1 - ENNReal.ofReal q) ≤
      (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) := fun q => by
    calc 2 * (d : ℝ≥0∞) * (1 - ENNReal.ofReal q) =
        1 * (2 * d * (1 - ENNReal.ofReal q)) := by simp
      _ ≤ (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0∞) ≤ (13 : ℝ≥0∞) ^ d))
          (by positivity)
  refine ⟨Rstar, N, ?_⟩
  intro ξ q hq0 hq1 n
  dsimp only
  constructor
  · intro m hmn
    have hlocal := hloc ξ (pointQuantile P (fun k => X k) ξ q (n - m)) m n hmn
    refine ⟨(fun v => (hlocal v).1), fun v => (hfail ξ q hq0 hq1 m n hmn v).trans (hpb q), ?_, ?_⟩
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstarg
        (fun v => (hlocal v).compl)
    · exact meshGood_bad_dyadic_boxF ξ _ m _ (Subset.refl _) hN
  · intro m hmn
    have hlocal : ∀ v, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt (rscale m) v) (Rn * rscale m)) (rscale m)]
        (meshNice (meshGood ξ (F (natCutoffs m n hmn.le)) (rscale m)
          (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R))
          (meshGood ξ (F (natCutoffs (m + 1) n hmn)) (rscale (m + 1))
          (pointQuantile P (fun k => X k) ξ q (n - (m + 1))) (cbox z R)) v) := by
      apply meshNice_noise_local_of_local P W _ _ (rscale_pos m)
        (le_max_left _ _) (le_max_right _ _)
        (hloc ξ (pointQuantile P (fun k => X k) ξ q (n - m)) m n hmn.le)
      intro w
      have h := hloc ξ (pointQuantile P (fun k => X k) ξ q (n - (m + 1))) (m + 1) n hmn w
      rw [rscale_succ_half] at h
      exact h
    refine ⟨(fun v => (hlocal v).1), ?_, ?_, ?_⟩
    · exact meshNice_failure P _ _ (hfail ξ q hq0 hq1 m n hmn.le)
        (hfail ξ q hq0 hq1 (m + 1) n hmn)
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstar
        (fun v => (hlocal v).compl)
    · exact meshNice_bad_dyadic_boxF ξ _ _ m _ _ (Subset.refl _) hN₀

private theorem peierls_properties_univ' {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R N m : ℕ) (ε : ℝ≥0∞) :
    (∀ _v : Zd d, MeasurableSet (univ : Set Ω)) ∧
      (∀ _v : Zd d, P (univ : Set Ω)ᶜ ≤ ε) ∧
      ProductBound P (fun _ : Zd d => (univ : Set Ω)ᶜ) R ∧
      ∀ ω, {_v : Zd d | ω ∉ (univ : Set Ω)} ⊆
        (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d)) := by
  refine ⟨fun _ => MeasurableSet.univ, fun _ => by simp, ?_,
    fun _ _ h => False.elim (h (mem_univ _))⟩
  intro S _
  by_cases hS : S = ∅
  · subst S
    simp
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have he : (⋂ a ∈ S, (univ : Set Ω)ᶜ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (mem_iInter.mp (mem_iInter.mp hω v) hv) (mem_univ ω)
    rw [he, measure_empty]
    exact bot_le

/-- (3.4) for any field whose labels satisfy (3.3) and have a finite noise footprint, with any
measurable probability-one regular event `Reg`. -/
theorem good_mesh_event_of {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)} (Reg : Set Ω) (hReg : MeasurableSet Reg)
    (hReg0 : P Regᶜ = 0) (z : Space d) (R : ℝ) {Rg : ℝ}
    (hfail : ∀ ξ q : ℝ, 0 < q → q < 1 → ∀ (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      P (meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
        (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R) v)ᶜ ≤
        2 * d * (1 - ENNReal.ofReal q))
    (hloc : ∀ (ξ b : ℝ) (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      MeasurableSet[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt (rscale m) v) (Rg * rscale m)) (rscale m)]
        (meshGood ξ (F (natCutoffs m n hmn)) (rscale m) b (cbox z R) v)) :
    ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
          (cutoffNiceLabels P X F ξ q (cbox z R) n) M n) ∧
        (P (goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
          (cutoffNiceLabels P X F ξ q (cbox z R) n) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
          (cutoffNiceLabels P X F ξ q (cbox z R) n) M n,
          ω ∈ Reg ∧ ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P X F ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P X F ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  obtain ⟨Rstar, N, hprops⟩ := fine_mesh_label_properties_of P hW z R hfail hloc
  obtain ⟨q₀, hq₀pos, hq₀one, ε, θ, hθ, hεθ, h3, hqε⟩ :=
    high_quantile_peierls_constants d Rstar
  refine ⟨q₀, Real.log 2, 2 * (2 * (N : ℝ) + 1) ^ d, 2,
    hq₀pos, hq₀one, Real.log_pos (by norm_num), by positivity, by omega, ?_⟩
  intro ξ q hq hq1 M n _hMn
  have hq0 : 0 < q := hq₀pos.trans hq
  have hpbad := hqε q hq hq1
  obtain ⟨hg, hn⟩ := hprops ξ q hq0 hq1 n
  let Good : ℕ → Zd d → Set Ω := fun m v =>
    if m < n then cutoffGoodLabels P X F ξ q (cbox z R) n m v else univ
  let Nice : ℕ → Zd d → Set Ω := fun m v =>
    if m < n then cutoffNiceLabels P X F ξ q (cbox z R) n m v else univ
  let Props := fun (Label : Zd d → Set Ω) (m : ℕ) =>
    (∀ v, MeasurableSet (Label v)) ∧ (∀ v, P (Label v)ᶜ ≤ ε) ∧
      ProductBound P (fun v => (Label v)ᶜ) Rstar ∧
      ∀ ω, {v | ω ∉ Label v} ⊆ (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))
  have hG : ∀ m, Props (Good m) m := by
    intro m
    by_cases hm : m < n
    · have hgm := hg m hm.le
      have hge : Good m = fineGoodLabel P X F ξ q (cbox z R) m n hm.le := by
        funext v
        simp only [Good, if_pos hm, cutoffGoodLabels_eq P X F ξ q (cbox z R) hm.le]
      rw [hge]
      exact ⟨hgm.1, fun v => (hgm.2.1 v).trans hpbad, hgm.2.2.1, hgm.2.2.2⟩
    · simpa only [Props, Good, if_neg hm] using peierls_properties_univ' P Rstar N m ε
  have hN : ∀ m, Props (Nice m) m := by
    intro m
    by_cases hm : m < n
    · have hnm := hn m hm
      have hne : Nice m = fineNiceLabel P X F ξ q (cbox z R) m n hm := by
        funext v
        simp only [Nice, if_pos hm, cutoffNiceLabels_eq P X F ξ q (cbox z R) hm]
      rw [hne]
      exact ⟨hnm.1, fun v => (hnm.2.1 v).trans hpbad, hnm.2.2.1, hnm.2.2.2⟩
    · simpa only [Props, Nice, if_neg hm] using peierls_properties_univ' P Rstar N m ε
  have hprob := good_mesh_event_of_peierls P Reg hReg hReg0
    Good Nice (fun m => (hG m).1) (fun m => (hN m).1) Rstar N ε θ hθ hεθ h3
    (fun m => (hG m).2.1) (fun m => (hN m).2.1)
    (fun m => (hG m).2.2.1) (fun m => (hN m).2.2.1)
    (fun m v ω hv => mem_boxF.mp ((hG m).2.2.2 ω hv))
    (fun m v ω hv => mem_boxF.mp ((hN m).2.2.2 ω hv)) M n
  have hevent : goodMeshEvent Reg Good Nice M n =
      goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
        (cutoffNiceLabels P X F ξ q (cbox z R) n) M n := by
    ext ω
    simp only [goodMeshEvent, mem_inter_iff, mem_setOf_eq]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro m
    apply forall_congr'
    intro hm
    have hmn := (Finset.mem_Ico.mp hm).2
    simp only [Good, Nice, if_pos hmn]
  rw [hevent] at hprob
  refine ⟨hprob.1, ?_, ?_⟩
  · simpa only [meshTailWeight] using hprob.2
  · intro ω hω
    exact hω

end Labels

/-! ### (3.3)–(3.4) for the sharp field -/

section SharpLabels

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- (3.3), sharp model: a level-`m` site is bad with probability at most `2d(1-q)`. -/
theorem meshGood_failure_sharp (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {m n : ℕ} (hmn : m ≤ n)
    (Wplus : Set (Space d)) (v : Zd d) :
    P (fineGoodLabel P (sourceSharp Hs fun k => (hH k).continuous)
      (sharpFine Hs fun k => (hH k).continuous) ξ q Wplus m n hmn v)ᶜ ≤
      2 * d * (1 - ENNReal.ofReal q) := by
  have := hW.isProbabilityMeasure
  have hc : ∀ k, ∀ ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  have hX : ∀ t, Measurable (sourceSharp Hs hc t) := fun t =>
    Bridges.measurable_sourceSharp hc (fun k => (hH k).measurable) t
  have hrot : ∀ O : Space d ≃ₗᵢ[ℝ] Space d, IdentDistrib
      (fun ω => (sourceSharp Hs hc ((n - m : ℕ) : ℝ≥0) ω).comp ⟨O, O.continuous⟩)
      (sourceSharp Hs hc ((n - m : ℕ) : ℝ≥0)) P P := by
    intro O
    have h := sharp_rigid_invariance hW K hH ((n - m : ℕ) : ℝ≥0) 0 O
    have he : (⟨fun x => 0 + O x, continuous_const.add O.continuous⟩ : C(Space d, Space d)) =
        ⟨O, O.continuous⟩ := by
      ext x : 1
      simp only [ContinuousMap.coe_mk, zero_add]
    rw [he] at h
    exact h
  exact meshGood_failure_of_distance_law P ξ _ (rscale_pos m) _ Wplus _
    (measurable_pointDistance ξ (fun k => sourceSharp Hs hc k) (fun k => hX k) (n - m))
    (point_quantile_cdf P (fun k => sourceSharp Hs hc k) (fun k => hX k) ξ q hq0 hq1 (n - m))
    (fun v i neg => fine_neighbor_distance_law_of hd (rscale_pos m) ξ v
      (sharp_fine_scaling hW K hH hmn (latPt (rscale m) v)) hrot i neg) v

/-- SV-03.6, sharp model: a good label uses only the noise in its `2 + R_K` footprint. -/
theorem meshGood_noise_local_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) {m n : ℕ} (hmn : m ≤ n)
    (ξ b : ℝ) (Wplus : Set (Space d)) (v : Zd d) :
    MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (rscale m) v) ((2 + R_K) * rscale m)) (rscale m)]
      (meshGood ξ (sharpFine Hs (fun k => (hH k).continuous) (natCutoffs m n hmn)) (rscale m)
        b Wplus v) := by
  have hloc' := ((Bridges.FineSplitInput_holds_sharp hW K hH hK) m n hmn).2.2.2
    (latPt (rscale m) v) (2 * rscale m) (mul_nonneg (by norm_num) (rscale_pos m).le)
  have hc : ∀ k ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  let mb := HigherDimLQGMetric.wnsSigma P W
    (cbox (latPt (rscale m) v) ((2 + R_K) * rscale m)) (rscale m)
  have hm : Measurable[mb]
      (fun ω (x : cbox (latPt (rscale m) v) (2 * rscale m)) =>
        sharpFine Hs hc (natCutoffs m n hmn) ω x) := by
    let _ : MeasurableSpace Ω := mb
    apply measurable_pi_iff.mpr
    intro x
    have h := hloc' x x.2
    have hr : 2 * rscale m + R_K * rscale m = (2 + R_K) * rscale m := by ring
    rw [hr] at h
    exact h
  exact hm.comap_le _ (meshGood_local ξ _ (rscale_pos m) b Wplus v)

/-- The good-mesh event of the sharp model: no regular event is needed, because the sharp
split `H_n = H_m + H_{m,n}` is an identity. -/
def sharpGoodMeshEvent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (ξ q : ℝ) (Wplus : Set (Space d)) (M n : ℕ) : Set Ω :=
  goodMeshEvent univ (cutoffGoodLabels P (sourceSharp Hs hc) (sharpFine Hs hc) ξ q Wplus n)
    (cutoffNiceLabels P (sourceSharp Hs hc) (sharpFine Hs hc) ξ q Wplus n) M n

/-- (3.4), sharp model: one measurable event per terminal cutoff with the summable tail, on which
the modified good and nice configurations have small clusters. -/
theorem good_mesh_event_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n) ∧
        (P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n,
          ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P (sourceSharp Hs fun k => (hH k).continuous)
              (sharpFine Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P (sourceSharp Hs fun k => (hH k).continuous)
              (sharpFine Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  have := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, B, h1, h2, h3, h4, h5, h⟩ := good_mesh_event_of P hW univ MeasurableSet.univ
    (by simp) z R (X := sourceSharp Hs fun k => (hH k).continuous)
    (F := sharpFine Hs fun k => (hH k).continuous) (Rg := 2 + R_K)
    (fun ξ q hq0 hq1 m n hmn v => meshGood_failure_sharp hd hW K hH ξ q hq0 hq1 hmn _ v)
    (fun ξ b m n hmn v => meshGood_noise_local_sharp hW K hH hK hmn ξ b _ v)
  refine ⟨q₀, c, C, B, h1, h2, h3, h4, h5, fun ξ q hq hq1 M n hMn => ?_⟩
  obtain ⟨hm, hp, hω⟩ := h ξ q hq hq1 M n hMn
  exact ⟨hm, hp, fun ω hmem => (hω ω hmem).2⟩

end SharpLabels

/-! ### The raw chaining (3.5) and Proposition 3.3 for the sharp field -/

section SharpRaw

variable {d : ℕ}

private theorem sharp_distance_le_tube_sup (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
    {A : ℝ} {m : ℕ} {S U V : Set (Space d)} (hS : Bornology.IsBounded S)
    (hVc : Convex ℝ V) (hVT : V ⊆ tube A m S) (hVU : V ⊆ U)
    {x y : Space d} (hx : x ∈ V) (hy : y ∈ V) :
    weightedDistanceIn ξ φ U x y ≤
      ENNReal.ofReal (Real.exp (ξ * tubeSup φ A m S) * ‖y - x‖) := by
  calc weightedDistanceIn ξ φ U x y ≤ weightedDistanceIn ξ φ V x y :=
        weightedDistanceIn_anti ξ φ hVU x y
    _ = ENNReal.ofReal (lfppDistOn ξ φ V x y) :=
      weightedDistanceIn_eq_ofReal ξ φ.continuous (PcwJoined.of_convex hVc hx hy)
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex φ.continuous hVc hx hy
        (fun z hz => mul_le_mul_of_nonneg_left (le_tubeSup φ A m hS (hVT hz)) hξ))

private lemma sharp_polynomial_square_le (hd : 1 ≤ d) (n : ℕ) :
    (1 + (n : ℝ)) ^ 2 ≤ (1 + (n : ℝ)) ^ (2 * d) := by
  exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)

/-- An edge cube of a paid level-`j` site near a point of `S` lies in the sharp tube
`T_j^{17}(S)`; no mollifier buffer is needed in the sharp model. -/
private theorem sharp_edge_mem_tube {j : ℕ} {S : Set (Space d)} {x a z : Space d}
    (hx : x ∈ S) (ha : a ∈ cbox x (15 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hz : z ∈ obox a (2 * rscale j)) :
    z ∈ tube (rawTubeConstant 0) j S := by
  have hp : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  apply cbox_subset_tube (by unfold rawTubeConstant; linarith) hx le_rfl
  intro i
  have h₂ := hz i
  have h₃ := ha i
  have htri : |z i - x i| ≤ |z i - a i| + |a i - x i| := abs_sub_le _ _ _
  have htwo : 2 * rscale j ≤ 2 * (1 + (j : ℝ)) ^ 2 * rscale j := by
    nlinarith [rscale_pos j]
  unfold rawTubeConstant
  nlinarith

/-- SV-03.9, sharp model: a genuine good edge costs at most `r_j b exp(ξ sup_{T_j} H_j)`,
because `H_n = H_j + H_{j,n}` and `H_j ≤ sup_{T_j} H_j` on the edge cube. -/
private theorem sharp_paid_edge_cost {j : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ) (φ f G : C(Space d, ℝ))
    {b : ℝ} {S U Wplus : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (rawTubeConstant 0) j S ⊆ U ∩ Wplus)
    {x : Space d} (hx : x ∈ S) {a v : Zd d}
    (ha : latPt (rscale j) a ∈ cbox x (15 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hgood : latPt (rscale j) a ∉ Wplus ∨ ∀ v, LAdj a v →
      lfppDistOn ξ f (obox (latPt (rscale j) a) (2 * rscale j))
        (latPt (rscale j) a) (latPt (rscale j) v) ≤ rscale j * b)
    (hav : LAdj a v) (hsplit : ∀ w, φ w = G w + f w) :
    weightedDistanceIn ξ φ U (latPt (rscale j) a) (latPt (rscale j) v) ≤
      ENNReal.ofReal (rscale j * b * Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S)) := by
  have hedge : obox (latPt (rscale j) a) (2 * rscale j) ⊆ tube (rawTubeConstant 0) j S :=
    fun z hz => sharp_edge_mem_tube hx ha hz
  have haT : latPt (rscale j) a ∈ tube (rawTubeConstant 0) j S :=
    hedge (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
  have hactual := hgood.resolve_left (not_not.mpr (hfit haT).2)
  refine (weightedDistanceIn_anti ξ φ (fun z hz => (hfit (hedge hz)).1) _ _).trans ?_
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous (edge_pcwJoined (rscale_pos j) hav)]
  apply ENNReal.ofReal_le_ofReal
  have he : ∀ z ∈ obox (latPt (rscale j) a) (2 * rscale j),
      Real.exp (ξ * φ z) ≤
        Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S) * Real.exp (ξ * f z) := by
    intro z hz
    rw [hsplit z, mul_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_tubeSup G _ j hS (hedge hz)) hξ)) (Real.exp_pos _).le
  calc lfppDistOn ξ φ _ _ _ ≤
        Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S) * lfppDistOn ξ f _ _ _ :=
      lfppDistOn_le_mul_of_exp_le φ.continuous f.continuous (Real.exp_pos _).le he
    _ ≤ Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S) * (rscale j * b) :=
      mul_le_mul_of_nonneg_left (hactual v hav) (Real.exp_pos _).le
    _ = _ := by ring

private theorem sharp_terminal_cost (hd : 1 ≤ d) (ξ : ℝ) (hξ : 0 ≤ ξ) (φ : C(Space d, ℝ))
    {n : ℕ} {S U : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (rawTubeConstant 0) n S ⊆ U) {x y : Space d} (hx : x ∈ S)
    (hy : y ∈ cbox x (15 * (1 + (n : ℝ)) ^ 2 * rscale n))
    (hlen : ‖y - x‖ ≤ Real.sqrt d * (15 * (1 + (n : ℝ)) ^ 2 * rscale n)) :
    weightedDistanceIn ξ φ U x y ≤ ENNReal.ofReal
      (15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup φ (rawTubeConstant 0) n S)) := by
  have hr := rscale_pos n
  have hVT : cbox x (15 * (1 + (n : ℝ)) ^ 2 * rscale n) ⊆
      tube (rawTubeConstant 0) n S := by
    apply cbox_subset_tube (by unfold rawTubeConstant; linarith) hx
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold rawTubeConstant; linarith) (sq_nonneg _)) hr.le
  have hxbox : x ∈ cbox x (15 * (1 + (n : ℝ)) ^ 2 * rscale n) := by
    intro i
    simp only [sub_self, abs_zero]
    positivity
  have hh := sharp_distance_le_tube_sup ξ hξ φ hS
    (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _) hVT (fun z hz => hfit (hVT hz)) hxbox hy
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpoly := sharp_polynomial_square_le hd n
  calc Real.exp (ξ * tubeSup φ (rawTubeConstant 0) n S) * ‖y - x‖
      ≤ Real.exp (ξ * tubeSup φ (rawTubeConstant 0) n S) *
        (Real.sqrt d * (15 * (1 + (n : ℝ)) ^ 2 * rscale n)) :=
      mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le
    _ = (15 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ (rawTubeConstant 0) n S)) *
        (1 + (n : ℝ)) ^ 2 := by ring
    _ ≤ (15 * Real.sqrt d * rscale n * Real.exp (ξ * tubeSup φ (rawTubeConstant 0) n S)) *
        (1 + (n : ℝ)) ^ (2 * d) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

/-- SV-03.11, sharp model, Proposition 3.3 / (3.5): on the sharp good-mesh event, the raw
finite-cutoff bound holds simultaneously in all endpoints and all bounded sets whose tubes
`T_j^{17}(S)` fit in the working region. Coarse costs use `sup_{T_j} H_j`, terminal costs
`sup_{T_n} H_n`. -/
theorem raw_successive_mesh_bound_sharp (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x))
    (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} (_hMn : M ≤ n) {ω : Ω}
    (hω : ω ∈ sharpGoodMeshEvent P Hs hc ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r) (hrn : r ≤ n) {S U W : Set (Space d)}
    (_hU : IsOpen U) (_hSn : S.Nonempty) (hS : Bornology.IsBounded S) (hW : W ⊆ Wplus)
    (hfit : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j S ⊆ U ∩ W)
    {x y : Space d} (hx : x ∈ S) (hy : y ∈ S) (hxy : maxDistance x y ≤ rscale r) :
    weightedDistanceIn ξ (sourceSharp Hs hc n ω) U x y ≤ ENNReal.ofReal
      (rawChainConstant d * rawChainBudget ξ (fun j => sourceSharp Hs hc j ω)
        (fun j => sourceSharp Hs hc j ω)
        (pointQuantile P (fun k => sourceSharp Hs hc k) ξ q) (rawTubeConstant 0) S r n) := by
  let X := sourceSharp Hs hc
  let F := sharpFine Hs hc
  have hX : ∀ t, Measurable (X t) := fun t => Bridges.measurable_sourceSharp hc hm t
  let A := rawTubeConstant 0
  let b := pointQuantile P (fun k => X k) ξ q
  let φ := X n ω
  have hA : 0 ≤ A := by dsimp [A, rawTubeConstant]; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hfit' : ∀ j ∈ Finset.Icc r n, tube A j S ⊆ U ∩ Wplus := by
    intro j hj z hz
    exact ⟨(hfit j hj hz).1, hW (hfit j hj hz).2⟩
  have hxU : x ∈ U := (hfit r (by simp [hrn]) (subset_tube A hA r S hx)).1
  have hcoords := (maxDistance_le_iff (rscale_pos r).le).mp hxy
  rcases lt_or_eq_of_le hrn with hrn | heq
  · let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
    have hf : ∀ j, (Good j)ᶜ.Finite :=
      fun j => cutoffGoodLabels_bad_finite P X F ξ q hWplus n j ω
    have hgood : ∀ j, r ≤ j → j < n → SmallClusters (Good j) (2 * (1 + j) ^ 2) := by
      intro j hj hjn
      exact (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).1
    have hnice : ∀ j, r ≤ j → j < n →
        SmallClusters (NiceSitesOf (Good j) (Good (j + 1))) (2 * (1 + j) ^ 2) := by
      intro j hj hjn
      have hh := (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).2
      change SmallClusters {v | ω ∈ meshNice
        (cutoffGoodLabels P X F ξ q Wplus n j)
        (cutoffGoodLabels P X F ξ q Wplus n (j + 1)) v} _ at hh
      rw [meshNice_sites] at hh
      exact hh
    obtain ⟨sk⟩ := finite_mesh_skeleton hd 2 Good hf hrn hgood hnice hcoords
    let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
    let E : ℕ → ℝ := fun j => rscale j * b (n - j) * Real.exp (ξ * tubeSup (X j ω) A j S)
    let T : ℝ := 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      Real.exp (ξ * tubeSup φ A n S)
    have hE : ∀ j ∈ Finset.Ico r n, 0 ≤ E j := by
      intro j _
      exact mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
    have hT : 0 ≤ T := by dsimp [T]; have := rscale_pos n; positivity
    have hedge : ∀ j ∈ Finset.Ico r n, ∀ z ∈ ({x, y} : Set (Rd d)),
        ∀ a ∈ Good j, latPt (rscale j) a ∈ cbox z
          (((3 * 2 + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
        ∀ v, LAdj a v → D (latPt (rscale j) a) (latPt (rscale j) v) ≤ ENNReal.ofReal (E j) := by
      intro j hj z hz a hagood hanear v hav
      have hjn : j ≤ n := (Finset.mem_Ico.mp hj).2.le
      have hzS : z ∈ S := by
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hag := hagood
      change ω ∈ cutoffGoodLabels P X F ξ q Wplus n j a at hag
      rw [cutoffGoodLabels_eq P X F ξ q Wplus hjn] at hag
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (sharp_paid_edge_cost ξ hξ.le φ (F (natCutoffs j n hjn) ω) (X j ω) hS
          (hfit' j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, hjn⟩)) hzS
          (by simpa using hanear) hag hav (fun w => sharp_split Hs hc ω j n hjn w))
    have hxterm : D x (latPt (rscale (n - 1)) (sk.sx (n - 1))) ≤ ENNReal.ofReal T := by
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (sharp_terminal_cost (by omega) ξ hξ.le φ hS
          (fun z hz => (hfit n (by simp [hrn.le]) hz).1) hx
          (by simpa using sk.terminal_x) (by simpa using sk.terminal_x_length))
    have hyterm : D y (latPt (rscale (n - 1)) (sk.sy (n - 1))) ≤ ENNReal.ofReal T := by
      exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
        (sharp_terminal_cost (by omega) ξ hξ.le φ hS
          (fun z hz => (hfit n (by simp [hrn.le]) hz).1) hy
          (by simpa using sk.terminal_y) (by simpa using sk.terminal_y_length))
    have hraw := finite_mesh_raw_bound sk hrn D (HigherDimLQGMetric.diagPatch_self _)
      (diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U))
      (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
      E hE hT hedge hxterm hyterm
    have hrecovery : weightedDistanceIn ξ φ U x y ≤ D x y :=
      HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
    refine (hrecovery.trans hraw).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) (hE j hj)
    have hterminal : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup φ A n S) := by have := rscale_pos n; positivity
    have hCr : 2 * (47 : ℝ) ^ d ≤ rawChainConstant d := by
      unfold rawChainConstant
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hCt : 30 * Real.sqrt d ≤ rawChainConstant d := by
      unfold rawChainConstant
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 47) d]
    have hsumEq : (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) =
        ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          Real.exp (ξ * tubeSup (X j ω) A j S) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [E]
      ring
    change 2 * (47 : ℝ) ^ d * _ + 2 * T ≤ _
    calc 2 * (47 : ℝ) ^ d * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) + 2 * T
        = 2 * (47 : ℝ) ^ d * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) +
          30 * Real.sqrt d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup φ A n S)) := by dsimp [T]; ring
      _ ≤ rawChainConstant d * (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) +
          rawChainConstant d * ((1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup φ A n S)) :=
        add_le_add (mul_le_mul_of_nonneg_right hCr hsum) (mul_le_mul_of_nonneg_right hCt hterminal)
      _ = _ := by rw [hsumEq]; unfold rawChainBudget; dsimp [A, b, φ, X]; ring
  · subst r
    have hVT : cbox x (rscale n) ⊆ tube A n S := by
      apply cbox_subset_tube hA hx
      have hp : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hA1 : 1 ≤ A := by dsimp [A, rawTubeConstant]; linarith
      have hprod : 1 ≤ A * (1 + (n : ℝ)) ^ 2 := one_le_mul_of_one_le_of_one_le hA1 hp
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (rscale_pos n).le
    have hxbox : x ∈ cbox x (rscale n) := fun i => by simpa using (rscale_pos n).le
    have hybox : y ∈ cbox x (rscale n) := fun i => by simpa only [abs_sub_comm] using hcoords i
    have hh := sharp_distance_le_tube_sup ξ hξ.le φ hS
      (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _)
      hVT (fun z hz => (hfit n (by simp) (hVT hz)).1) hxbox hybox
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm : ‖y - x‖ ≤ Real.sqrt d * rscale n :=
      HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hybox
    have hCp : Real.sqrt d ≤ rawChainConstant d * (1 + (n : ℝ)) ^ (2 * d) := by
      have hC : Real.sqrt d ≤ rawChainConstant d := by
        unfold rawChainConstant
        nlinarith [Real.sqrt_nonneg (d : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 47) d]
      exact hC.trans (le_mul_of_one_le_right (rawChainConstant_pos d).le
        (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)))
    calc Real.exp (ξ * tubeSup φ A n S) * ‖y - x‖
        ≤ Real.exp (ξ * tubeSup φ A n S) * (Real.sqrt d * rscale n) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ ≤ Real.exp (ξ * tubeSup φ A n S) *
          (rawChainConstant d * (1 + (n : ℝ)) ^ (2 * d) * rscale n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCp (rscale_pos n).le)
          (Real.exp_pos _).le
      _ = _ := by
        unfold rawChainBudget
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        dsimp [φ, A, X]
        ring

/-- SV-03.12, sharp model: the cube-boundary diameter clause on the same event. -/
theorem raw_cube_boundary_bound_sharp (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x))
    (ξ q : ℝ) (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {M n : ℕ} (hMn : M ≤ n) {ω : Ω}
    (hω : ω ∈ sharpGoodMeshEvent P Hs hc ξ q Wplus M n)
    {r : ℕ} (hMr : M ≤ r) (hrn : r ≤ n) {c : Space d} {a C₀ : ℝ}
    (ha : 0 ≤ a) (hC₀ : 0 < C₀) (hsize : 2 * a ≤ C₀ * rscale r)
    {U W : Set (Space d)} (hU : IsOpen U) (hW : W ⊆ Wplus)
    (hfit : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j (lsph c a) ⊆ U ∩ W) :
    (⨆ x : lsph c a, ⨆ y : lsph c a, weightedDistanceIn ξ (sourceSharp Hs hc n ω) U x y) ≤
      ENNReal.ofReal (rawBoundaryConstant d C₀ *
        rawChainBudget ξ (fun j => sourceSharp Hs hc j ω) (fun j => sourceSharp Hs hc j ω)
          (pointQuantile P (fun k => sourceSharp Hs hc k) ξ q) (rawTubeConstant 0)
          (lsph c a) r n) := by
  let S := lsph c a
  let φ := sourceSharp Hs hc n ω
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  let B := rawChainConstant d * rawChainBudget ξ (fun j => sourceSharp Hs hc j ω)
    (fun j => sourceSharp Hs hc j ω)
    (pointQuantile P (fun k => sourceSharp Hs hc k) ξ q) (rawTubeConstant 0) S r n
  have hSb : Bornology.IsBounded S :=
    (HigherDimLQGMetric.DGZ.isCompact_cbox c a).isBounded.subset
      (HigherDimLQGMetric.DGZ.lsph_subset_cbox c a)
  have hSn : S.Nonempty := HigherDimLQGMetric.DGZ.lsph_nonempty (by omega) c ha
  have hSU : S ⊆ U := fun x hx =>
    (hfit r (Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩)
      (subset_tube (rawTubeConstant 0) (by unfold rawTubeConstant; linarith) r S hx)).1
  have hlocal : ∀ x ∈ S, ∀ y ∈ S, (∀ i, |x i - y i| ≤ rscale r) →
      D x y ≤ ENNReal.ofReal B := by
    intro x hx y hy hxy
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (raw_successive_mesh_bound_sharp hd P Hs hc hm ξ q hξ hq0 hq1 hWplus hMn hω
        hMr hrn hU hSn hSb hW hfit hx hy ((maxDistance_le_iff (rscale_pos r).le).mpr hxy))
  have hh := cube_boundary_diameter_bound (by omega) D (HigherDimLQGMetric.diagPatch_self _)
    (HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U))
    ha (rscale_pos r) hC₀ hsize hlocal
  calc (⨆ x : S, ⨆ y : S, weightedDistanceIn ξ φ U x y)
      ≤ ⨆ x : S, ⨆ y : S, D x y := by
        apply iSup_mono
        intro x
        apply iSup_mono
        intro y
        exact HigherDimLQGMetric.le_diagPatch
          (fun _ => weightedDistanceIn_self ξ φ (hSU x.2))
    _ ≤ (2 * d * max 1 ⌈C₀⌉₊) • ENNReal.ofReal B := hh
    _ = _ := by
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [B, S, rawBoundaryConstant]
      ring

end SharpRaw

section SharpProposition

variable {d : ℕ}

/-- **Proposition 3.3 for the sharp field**: (3.4), and on the same event the raw bound (3.5)
simultaneously for every `r ∈ [M,n]`, bounded nonempty `S`, open `U`, working set `W' ⊆ W⁺`
whose tubes `T_j^{17}(S)` fit, and every endpoint pair, with the cube-boundary clause. -/
theorem proposition_3_3_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ ξ q : ℝ, 0 < ξ → q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n) ∧
        (P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n,
          (∀ r : ℕ, M ≤ r → r ≤ n → ∀ S U W' : Set (Space d), IsOpen U → S.Nonempty →
            Bornology.IsBounded S → W' ⊆ cbox z R →
            (∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j S ⊆ U ∩ W') →
            ∀ x ∈ S, ∀ y ∈ S, maxDistance x y ≤ rscale r →
              weightedDistanceIn ξ (sourceSharp Hs (fun k => (hH k).continuous) n ω) U x y ≤
                ENNReal.ofReal (rawChainConstant d * rawChainBudget ξ
                  (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                  (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                  (pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q)
                  (rawTubeConstant 0) S r n)) ∧
          (∀ r : ℕ, M ≤ r → r ≤ n → ∀ (c' : Space d) (a C₀ : ℝ), 0 ≤ a → 0 < C₀ →
            2 * a ≤ C₀ * rscale r → ∀ U W' : Set (Space d), IsOpen U → W' ⊆ cbox z R →
            (∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j (lsph c' a) ⊆ U ∩ W') →
              (⨆ x : lsph c' a, ⨆ y : lsph c' a,
                weightedDistanceIn ξ (sourceSharp Hs (fun k => (hH k).continuous) n ω) U x y) ≤
              ENNReal.ofReal (rawBoundaryConstant d C₀ * rawChainBudget ξ
                (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                (pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q)
                (rawTubeConstant 0) (lsph c' a) r n)) := by
  have := hW.isProbabilityMeasure
  have hc : ∀ k ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  have hm : ∀ k x, Measurable (Hs k x) := fun k => (hH k).measurable
  obtain ⟨q₀, c, C, B, hq₀, hq₀1, hcpos, hC, _hB, hev⟩ := good_mesh_event_sharp hd hW K hH hK z R
  refine ⟨q₀, c, C, hq₀, hq₀1, hcpos, hC, ?_⟩
  intro ξ q hξ hq hq1 M n hMn
  obtain ⟨hmeas, hprob, _⟩ := hev ξ q hq hq1 M n hMn
  have hq0 : 0 < q := hq₀.trans hq
  refine ⟨hmeas, hprob, fun ω hω => ⟨?_, ?_⟩⟩
  · intro r hMr hrn S U W' hU hSn hSb hW' hfit x hx y hy hxy
    exact raw_successive_mesh_bound_sharp hd P Hs hc hm ξ q hξ hq0 hq1
      (subset_refl (cbox z R)) hMn hω hMr hrn hU hSn hSb hW' hfit hx hy hxy
  · intro r hMr hrn c' a C₀ ha hC₀ hsize U W' hU hW' hfit
    exact raw_cube_boundary_bound_sharp hd P Hs hc hm ξ q hξ hq0 hq1
      (subset_refl (cbox z R)) hMn hω hMr hrn ha hC₀ hsize hU hW' hfit

private theorem sharp_summable_mesh_failure (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => (2 : ℝ) ^ (d * k) *
      Real.exp (-c * (1 + (k : ℝ)) ^ 2)) := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  have hlarge : ∀ᶠ k : ℕ in Filter.atTop,
      ((d : ℝ) * Real.log 2 + 1) / c ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hlarge] with k hk
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hck : (d : ℝ) * Real.log 2 + 1 ≤ c * (k : ℝ) := by
    have := (div_le_iff₀ hc).mp hk
    linarith
  have hmul := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  push_cast
  nlinarith [show (0 : ℝ) ≤ k by positivity]

/-- **`SV03RawSuccessiveMeshInput` for the sharp field** (`H = Y = H_n`), on every bounded
working set `W ⊆ B̄_R(z)`, for every proximity constant `C₀ ≤ 1`. The fields are
`fun n => sourceSharp Hs hc n`, which is by definition §7's `srcH Hs hc` and §5's `sharpX hH`
(`Bridges.natSharp`). -/
theorem sv03RawSuccessiveMeshInput_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) {z : Space d} {R : ℝ} {Wk : Set (Space d)}
    (hWk : Wk ⊆ cbox z R) {ξ : ℝ} (hξ : 0 < ξ) {C₀ : ℝ} (hC₀ : C₀ ≤ 1) :
    SV03RawSuccessiveMeshInput P ξ
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n)
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) n) Wk C₀ := by
  have := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, hq₀, hq₀1, hc, hC, h⟩ := proposition_3_3_sharp hd hW K hH hK z R
  have hCr := rawChainConstant_pos d
  refine ⟨q₀, max C (rawChainConstant d), c, rawTubeConstant 0, hq₀, hq₀1,
    lt_max_of_lt_left hC, hc, by unfold rawTubeConstant; linarith, fun q hq hq1 => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  let E : ℕ → ℕ → Set Ω := fun m n =>
    if m ≤ n then sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) m n
    else univ
  refine ⟨E, fun m n => ?_, fun m n hmn => ?_,
    fun m n hmn ω hω r hmr hrn S U hU hS hSb hfit x hx y hy hxy => ?_⟩
  · by_cases hmn : m ≤ n
    · simp only [E, hmn, if_true]; exact (h ξ q hξ hq hq1 m n hmn).1
    · simp only [E, hmn, if_false]; exact MeasurableSet.univ
  · simp only [E, hmn, if_true]
    have h2 := (h ξ q hξ hq hq1 m n hmn).2.1
    let f : ℕ → ℝ := fun j => (2 : ℝ) ^ (d * j) * Real.exp (-c * (1 + (j : ℝ)) ^ 2)
    have hf : Summable f := sharp_summable_mesh_failure d hc
    have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
    have hg : Summable (fun j : ℕ => if m - 1 ≤ j then f j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hf
      · split_ifs
        · exact hf0 j
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hf0 j
    have hshift : (∑' j : ℕ, if m - 1 ≤ j then f j else 0) = ∑' k : ℕ, f (k + (m - 1)) := by
      rw [← hg.sum_add_tsum_nat_add (m - 1)]
      have h0 : ∑ i ∈ Finset.range (m - 1), (if m - 1 ≤ i then f i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by simp only [Finset.mem_range] at hi; omega)
      rw [h0, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    have hsN : Summable fun k => f (k + (m - 1)) := (summable_nat_add_iff (m - 1)).mpr hf
    have hT0 : 0 ≤ ∑' k : ℕ, f (k + (m - 1)) := tsum_nonneg fun k => hf0 _
    calc P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) m n)ᶜ
        = ENNReal.ofReal (P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q
            (cbox z R) m n)ᶜ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C * ∑' k : ℕ, f (k + (m - 1))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hshift]
          exact h2
      _ ≤ ENNReal.ofReal (max C (rawChainConstant d) * ∑' k : ℕ, f (k + (m - 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)
      _ = ENNReal.ofReal (max C (rawChainConstant d)) *
            ∑' k : ℕ, ENNReal.ofReal (f (k + (m - 1))) := by
          rw [ENNReal.ofReal_mul (le_max_of_le_left hC.le),
            ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 _) hsN]
  · simp only [E, hmn, if_true] at hω
    have hxy' : maxDistance x y ≤ rscale r :=
      hxy.trans (mul_le_of_le_one_left (rscale_pos r).le hC₀)
    have hfit' : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j S ⊆ U ∩ Wk :=
      fun j hj w hw => hfit j hj hw
    have h3 := ((h ξ q hξ hq hq1 m n hmn).2.2 ω hω).1 r hmr hrn S U Wk hU hS hSb
      hWk hfit' x hx y hy hxy'
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold rawChainBudget
    have hSum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
        pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q (n - j) *
        Real.exp (ξ * tubeSup (sourceSharp Hs (fun k => (hH k).continuous) j ω)
          (rawTubeConstant 0) j S) := by
      apply Finset.sum_nonneg
      intro j _
      have hb := point_quantile_pos hd P
        (fun k : ℕ => sourceSharp Hs (fun k => (hH k).continuous) k)
        (fun k => Bridges.measurable_sourceSharp (fun k => (hH k).continuous)
          (fun k => (hH k).measurable) _) ξ q hq0 hq1 (n - j)
      have := rscale_pos j
      positivity
    have hT : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        Real.exp (ξ * tubeSup (sourceSharp Hs (fun k => (hH k).continuous) n ω)
          (rawTubeConstant 0) n S) := by
      have := rscale_pos n
      positivity
    have h1 := mul_le_mul_of_nonneg_right (le_max_right C (rawChainConstant d)) hSum
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C (rawChainConstant d)) hT
    simp only [Finset.mul_sum] at h1 ⊢
    rw [mul_add]
    simp only [Finset.mul_sum]
    linarith

end SharpProposition

/-! ### (3.2) and the quantile facts for the sharp field -/

section SharpExponent

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

omit [NeZero d] in
/-- The sharp reference quantile `b^H_n(q)` in the form of E-21/E-22 (`lfppDistance`). -/
theorem pointQuantile_sharp_eq {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (ξ q : ℝ) (n : ℕ) :
    pointQuantile P (fun k => sourceSharp Hs hc k) ξ q n =
      LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
        (fun z => Hs (n : ℝ≥0) z ω)) (ENNReal.ofReal q) := by
  unfold pointQuantile
  congr 2
  funext ω
  exact (HigherDimLFPP.lfppDistance_eq_lfppDistOn d ξ _).symm

omit [NeZero d] in
/-- SV-03.2, sharp model: `b^H_n(q)` is positive and `P[D_n(0,e₁;B₂) ≤ b^H_n(q)] ≥ q`. -/
theorem point_quantile_sharp (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ξ q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q n ∧
      ENNReal.ofReal q ≤ P {ω | pointDistance ξ
        (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) n ω ≤
        pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q n} := by
  have := hW.isProbabilityMeasure
  have hX : ∀ k : ℕ, Measurable (sourceSharp Hs (fun k => (hH k).continuous) k) := fun k =>
    Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable) _
  exact ⟨point_quantile_pos hd P _ hX ξ q hq0 hq1 n, point_quantile_cdf P _ hX ξ q hq0 hq1 n⟩

/-- **Lemma 2.7 / (2.16) for the sharp quantile**: `|log b^H_n(q) − log a_{2^{-t}}| ≤ C(√n+1)`
uniformly for `t ∈ [n,n+1)`. -/
theorem bufferedPointComparisonInput_sharp (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    BufferedPointComparisonInput
      (pointQuantile P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q)
      (internalPointMedian ⟨d, hd⟩ ξ ρ) := by
  have := hW.isProbabilityMeasure
  let p : Assembly.Parameters := ⟨d, hd, ⟨ξ, hξ⟩, ρ⟩
  obtain ⟨C₁, hC₁, h₁⟩ := Interfaces.i02_reference_bound_on p K hW Hs hH
  obtain ⟨F, g, hF', -, hg, hpre, hh⟩ := exists_source_field (by omega) hW K
  have hmeas : Measurable (spherePinnedField F g) := hh.1.measurable
  obtain ⟨C₂, hC₂, h₂⟩ := point_quantiles_sharp_stationary_pinned hd K ρ hW hF' hg hpre hmeas
    (H := fun n : ℕ => Hs (n : ℝ≥0)) (fun n => hH _) hξ (p := ENNReal.ofReal q) (q := 2⁻¹)
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := point_quantiles_sharp_stationary_pinned hd K ρ hW hF' hg hpre hmeas
    (H := fun n : ℕ => Hs (n : ℝ≥0)) (fun n => hH _) hξ (p := 2⁻¹) (q := 2⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₂ + C₃ + 2 * C₁, by positivity, fun n t hnt htn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set m := Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
    (fun z => mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z)) 2⁻¹) with hm
  set s := Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
    (fun z => Hs (n : ℝ≥0) z ω)) 2⁻¹) with hs
  have hA : |Real.log (pointQuantile P
      (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q n) - m| ≤
      C₂ * Real.sqrt ((n : ℝ) + 1) := by
    rw [pointQuantile_sharp_eq]
    exact (h₂ n).1
  have hB : |s - m| ≤ C₃ * Real.sqrt ((n : ℝ) + 1) := (h₃ n).1
  have ht0 : (0 : ℝ) ≤ t := hn0.trans hnt
  have hv : |(n : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have htv : (0 : ℝ) ≤ ((⟨t, ht0⟩ : ℝ≥0) : ℝ) + ((n : ℝ) - t) := by
    change 0 ≤ t + ((n : ℝ) - t); linarith
  have hC := h₁ ⟨t, ht0⟩ ((n : ℝ) - t) hv htv
  have key : ∀ T : ℝ≥0, (T : ℝ) = n →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
          (fun z => Hs T z ω)) 2⁻¹) - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
          ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤ C₁ * Real.sqrt (t + 1) →
      |s - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
          ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤ C₁ * Real.sqrt (t + 1) := by
    intro T hT hb
    have hTn : T = (n : ℝ≥0) := NNReal.eq (by rw [hT]; rfl)
    subst hTn
    exact hb
  have hC' : |s - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
      ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤
      C₁ * Real.sqrt (t + 1) := by
    refine key _ ?_ hC
    show t + ((n : ℝ) - t) = n
    ring
  have hr1 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hn0, Real.sqrt_nonneg (n : ℝ)]
  have hr2 : Real.sqrt (t + 1) ≤ 2 * (Real.sqrt (n : ℝ) + 1) := by
    refine (Real.sqrt_le_sqrt (by linarith : t + 1 ≤ (n : ℝ) + 2)).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hn0, Real.sqrt_nonneg (n : ℝ)]
  have e1 := mul_le_mul_of_nonneg_left hr1 hC₂.le
  have e2 := mul_le_mul_of_nonneg_left hr1 hC₃.le
  have e3 := mul_le_mul_of_nonneg_left hr2 hC₁.le
  have t1 := abs_sub_le (Real.log (pointQuantile P
      (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q n)) m
    (Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
      ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩))
  have t2 := abs_sub_le m s (Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
      ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩))
  rw [abs_sub_comm m s] at t2
  calc _ ≤ C₂ * (Real.sqrt (n : ℝ) + 1) + C₃ * (Real.sqrt (n : ℝ) + 1) +
        C₁ * (2 * (Real.sqrt (n : ℝ) + 1)) := by linarith
    _ = (C₂ + C₃ + 2 * C₁) * (Real.sqrt (n : ℝ) + 1) := by ring

/-- **(3.2) for the sharp field**: `(1 + limsup log₂ b^H_n(q)/n)/ξ = Q(ξ)`. -/
theorem point_exponent_eq_sharp (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + upperPointExponent P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k) ξ q) / ξ =
      upperExponent ⟨d, hd⟩ ⟨ξ, hξ⟩ ρ :=
  point_exponent_eq_shared ⟨d, hd⟩ ξ ρ P _ q
    (bufferedPointComparisonInput_sharp hd hW K hH ρ hξ hq0 hq1)

/-- **(3.2) for the sharp field, frozen-surface vocabulary**: `… = Assembly.Q pp`. -/
theorem point_exponent_Q_sharp (pp : Assembly.Parameters) [NeZero pp.d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pp.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel pp.d) {Hs : ℝ≥0 → Space pp.d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + upperPointExponent P (fun k => sourceSharp Hs (fun k => (hH k).continuous) k)
      pp.ξ.1 q) / pp.ξ.1 = Assembly.Q pp :=
  point_exponent_Q_eq pp P _ q
    (bufferedPointComparisonInput_sharp pp.dimension hW K hH pp.ρ pp.ξ.2 hq0 hq1)
    (elementaryPointGrowth_sharedMedian ⟨pp.d, pp.dimension⟩ pp.ξ.1 pp.ρ)

end SharpExponent

end PositiveQMetric

#print axioms PositiveQMetric.sharp_split
#print axioms PositiveQMetric.sharp_fine_scaling
#print axioms PositiveQMetric.sharp_fine_independent
#print axioms PositiveQMetric.sharp_rigid_invariance
#print axioms PositiveQMetric.fine_neighbor_distance_law_of
#print axioms PositiveQMetric.fine_mesh_label_properties_of
#print axioms PositiveQMetric.good_mesh_event_of
#print axioms PositiveQMetric.meshGood_failure_sharp
#print axioms PositiveQMetric.meshGood_noise_local_sharp
#print axioms PositiveQMetric.good_mesh_event_sharp
#print axioms PositiveQMetric.raw_successive_mesh_bound_sharp
#print axioms PositiveQMetric.raw_cube_boundary_bound_sharp
#print axioms PositiveQMetric.proposition_3_3_sharp
#print axioms PositiveQMetric.sv03RawSuccessiveMeshInput_sharp
#print axioms PositiveQMetric.pointQuantile_sharp_eq
#print axioms PositiveQMetric.point_quantile_sharp
#print axioms PositiveQMetric.bufferedPointComparisonInput_sharp
#print axioms PositiveQMetric.point_exponent_eq_sharp
#print axioms PositiveQMetric.point_exponent_Q_sharp
