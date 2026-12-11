import PositiveQMetric.S14.DenseBlocks
import PositiveQMetric.S14.Inputs
import PositiveQMetric.S14.ProfileDichotomy
import Mathlib.Combinatorics.Pigeonhole

/-!
# SV-14.18: uniform all-point density on prescribed scale subsets

Corollary 13.9's density step, paper text lines 3224–3240 (PDF p. 60).
The probabilistic input is the every-point annular density of Lemma 2.9 with
a prescribed success fraction (E-24, `e24_many_good_annuli_every_point_prescribed`)
applied to the SV-14.17 local mixed success labels; it is stated as
`AnnularMixedDensityInput`, whose success predicate is the literal
single-annulus (13.3)/(13.10) conclusion `MixedSuccess` with coefficient
`K·R_r`, `R_r = cE_r/cD_r` at the candidate radius.

The proof keeps the blueprint's order of constants: the geometry `L, a` first,
then `δ`, the density target `κ_δ = δ/(2L)`, the balance constant
`θ_E(κ_δ)` of SV-14.3, the mixed coefficient `ε = θ_E/2 < θ_E`, the failure
fraction `q = δ/4`, and only then `K`. `R_*` enters only as the final factor.
For each large block `[n,2n]` with `δn` levels of ratio `≤ R_*`, a residue
class mod `L` keeps `≥ δn/L` of them; they are candidates of the stage
`s = n+t`, and at most `q(s/L+1)` candidates fail. SV-14.5
(`prefix_metric_comparison`) then compares the metrics at all pairs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical

namespace PositiveQMetric.S14

/-- The counting step at one block: a residue class of the prescribed levels
gives at least `δn/(2L)` successful exponents of one stage. -/
theorem stage_selection {d : ℕ} (D E : ExtMetric (Fin d → ℝ)) (cD cE : ℝ → ℝ)
    {L : ℕ} (hL : 1 ≤ L) {a δ ε K C Rstar : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (x : Fin d → ℝ) (n : ℕ) (hn : 2 * L ≤ n)
    (hT : δ * n ≤ ((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
      dyadicProfileRatio cD cE m ≤ Rstar)).card)
    (hstage : ∀ s, n ≤ s → ∃ z : Fin d → ℝ,
      (∀ i : Fin (s / L + 1), ‖x - z‖ < a * (2⁻¹ : ℝ) ^ (s + L * i.val)) ∧
      (1 - δ / 4) * ((s / L + 1 : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin (s / L + 1) =>
          MixedSuccess D E ε (K * dyadicProfileRatio cD cE (s + L * i.val)) C z
            ((2⁻¹ : ℝ) ^ (s + L * i.val)))).card : ℝ)) :
    ∃ (z : Fin d → ℝ) (S : Finset ℕ),
      δ / (2 * L) * n ≤ S.card ∧ ∀ m ∈ S, n ≤ m ∧ m ≤ 2 * n + L ∧
        ‖x - z‖ < a * (2⁻¹ : ℝ) ^ m ∧
        MixedSuccess D E ε (K * Rstar) C z ((2⁻¹ : ℝ) ^ m) := by
  classical
  have hL0 : 0 < L := hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  set T := (Finset.Icc n (2 * n)).filter (fun m : ℕ => dyadicProfileRatio cD cE m ≤ Rstar)
    with hTdef
  -- pigeonhole over residues mod L
  obtain ⟨t, ht, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := T) (t := Finset.range L) (f := fun m => (m - n) % L) (b := (T.card : ℝ) / L)
    (fun m _ => Finset.mem_range.mpr (Nat.mod_lt _ hL0)) ⟨0, Finset.mem_range.mpr hL0⟩
    (by rw [Finset.card_range, nsmul_eq_mul]; field_simp; exact le_rfl)
  have htL : t < L := Finset.mem_range.mp ht
  set Tt := T.filter (fun m => (m - n) % L = t) with hTt
  set s := n + t with hs
  obtain ⟨z, hz, hcount⟩ := hstage s (by omega)
  set F := Finset.univ.filter (fun i : Fin (s / L + 1) =>
    MixedSuccess D E ε (K * dyadicProfileRatio cD cE (s + L * i.val)) C z
      ((2⁻¹ : ℝ) ^ (s + L * i.val))) with hF
  -- structure of the residue class
  have hTtmem : ∀ m ∈ Tt, n ≤ m ∧ m ≤ 2 * n ∧ dyadicProfileRatio cD cE m ≤ Rstar ∧
      m = s + L * ((m - s) / L) ∧ (m - s) / L ≤ s / L := by
    intro m hm
    obtain ⟨hmT, hmt⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmI, hmR⟩ := Finset.mem_filter.mp hmT
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
    have hdiv := Nat.div_add_mod (m - n) L
    rw [hmt] at hdiv
    have hms : m - s = L * ((m - n) / L) := by omega
    have hq : (m - s) / L = (m - n) / L := by
      rw [hms, Nat.mul_div_cancel_left _ hL0]
    refine ⟨h1, h2, hmR, by rw [hq]; omega, ?_⟩
    rw [hq]
    apply Nat.le_div_iff_mul_le hL0 |>.mpr
    have := Nat.mul_comm L ((m - n) / L)
    omega
  let idx : ℕ → Fin (s / L + 1) := fun m => ⟨min ((m - s) / L) (s / L), by omega⟩
  let S := Tt.filter (fun m => idx m ∈ F)
  have hidx : ∀ m ∈ Tt, s + L * (idx m).val = m := by
    intro m hm
    obtain ⟨_, _, _, heq, hle⟩ := hTtmem m hm
    change s + L * min ((m - s) / L) (s / L) = m
    rw [min_eq_left hle]
    exact heq.symm
  refine ⟨z, S, ?_, ?_⟩
  · -- counting
    have hsplit := Finset.card_filter_add_card_filter_not (s := Tt) (fun m => idx m ∈ F)
    have hbad : (Tt.filter (fun m => ¬ idx m ∈ F)).card ≤ Fᶜ.card := by
      apply Finset.card_le_card_of_injOn idx
      · intro m hm
        exact Finset.mem_compl.mpr (Finset.mem_filter.mp hm).2
      · intro m hm m' hm' he
        have h1 := hidx m (Finset.mem_filter.mp hm).1
        have h2 := hidx m' (Finset.mem_filter.mp hm').1
        rw [← h1, ← h2, he]
    have hcompl : (Fᶜ.card : ℝ) ≤ δ / 4 * ((s / L + 1 : ℕ) : ℝ) := by
      have hc := Finset.card_compl F
      rw [Fintype.card_fin] at hc
      have hFle : F.card ≤ s / L + 1 := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ F
      have : (Fᶜ.card : ℝ) = ((s / L + 1 : ℕ) : ℝ) - F.card := by
        rw [hc, Nat.cast_sub hFle]
      rw [this]
      linarith
    have hTtcard : (T.card : ℝ) / L ≤ Tt.card := hfib
    have hsL : ((s / L + 1 : ℕ) : ℝ) ≤ (n : ℝ) / L + 2 := by
      have h1 : ((s / L : ℕ) : ℝ) ≤ (s : ℝ) / L := Nat.cast_div_le
      have h2 : (s : ℝ) ≤ n + L := by
        have : s ≤ n + L := by omega
        exact_mod_cast this
      have h3 : (s : ℝ) / L ≤ (n : ℝ) / L + 1 := by
        rw [div_le_iff₀ hLr]; rw [add_mul, div_mul_cancel₀ _ hLr.ne']; linarith
      push_cast
      linarith
    have hsplitR : (S.card : ℝ) + (Tt.filter (fun m => ¬ idx m ∈ F)).card = Tt.card := by
      exact_mod_cast hsplit
    have hbadR : ((Tt.filter (fun m => ¬ idx m ∈ F)).card : ℝ) ≤ Fᶜ.card := by
      exact_mod_cast hbad
    have hnL : (2 * L : ℝ) ≤ n := by exact_mod_cast hn
    have hTL : δ * n / L ≤ (T.card : ℝ) / L := div_le_div_of_nonneg_right hT hLr.le
    -- final arithmetic: δn/L - δ/4 (n/L + 2) ≥ δn/(2L) since n ≥ 2L
    have hkey : δ / (2 * L) * n ≤ δ * n / L - δ / 4 * ((n : ℝ) / L + 2) := by
      have e1 : δ / (2 * L) * n = δ * (n / L) / 2 := by field_simp
      have e2 : δ * n / L = δ * (n / L) := by ring
      rw [e1, e2]
      have hnl : 2 ≤ (n : ℝ) / L := by rw [le_div_iff₀ hLr]; linarith
      nlinarith
    have hq4 : δ / 4 * ((s / L + 1 : ℕ) : ℝ) ≤ δ / 4 * ((n : ℝ) / L + 2) :=
      mul_le_mul_of_nonneg_left hsL (by positivity)
    linarith
  · intro m hm
    obtain ⟨hmTt, hmF⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2, hR, _, _⟩ := hTtmem m hmTt
    have he := hidx m hmTt
    refine ⟨h1, by omega, ?_, ?_⟩
    · have := hz (idx m)
      rwa [he] at this
    · have hsucc := (Finset.mem_filter.mp hmF).2
      rw [he] at hsucc
      exact hsucc.mono (mul_le_mul_of_nonneg_left hR hK)

/-- SV-14.18, probabilistic part: on one probability-one event, every point
has dense shrinking nested blocks of mixed-successful annuli with the common
coefficient `K·R_*`, on the prescribed scale subsets. -/
theorem successfulBlocks_ae_of_density {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (D E : Ω → ExtMetric (Fin d → ℝ)) (cD cE : ℝ → ℝ)
    (hdens : AnnularMixedDensityInput μ D E cD cE) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
      ∀ Rstar : ℝ,
        (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          δ * (n : ℝ) ≤ ((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
            dyadicProfileRatio cD cE m ≤ Rstar)).card) →
        ∀ᵐ ω ∂μ, ∀ x : Fin d → ℝ, Nonempty (SuccessfulAnnularBlocks
          (fun z r => MixedSuccess (D ω) (E ω) ε (K * Rstar) C z r) (δ / (2 * L)) x) := by
  obtain ⟨L, a, hL, ha, ha1, hd⟩ := hdens
  refine ⟨L, hL, fun δ hδ ε hε => ?_⟩
  obtain ⟨K, C, hK, hC, hae⟩ := hd ε hε (δ / 4) (by positivity)
  refine ⟨K, C, hK, hC, fun Rstar hS => ?_⟩
  filter_upwards [hae] with ω hω x
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hω ⌈‖x‖⌉₊)
  have hxR : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
  apply successfulAnnularBlocks_of_stages _ (δ / (2 * L)) a ha ha1 L x
    (fun n => s₀ ≤ n ∧ 2 * L ≤ n ∧ δ * (n : ℝ) ≤ ((Finset.Icc n (2 * n)).filter
      (fun m : ℕ => dyadicProfileRatio cD cE m ≤ Rstar)).card)
  · rintro n ⟨hn₀, hnL, hT⟩
    exact stage_selection (D ω) (E ω) cD cE hL hδ hK.le x n hnL hT
      (fun s hs => hs₀ s (hn₀.trans hs) x hxR)
  · intro N
    obtain ⟨n, hn, hT⟩ := hS (max N (max s₀ (2 * L)))
    exact ⟨n, (le_max_left _ _).trans hn,
      (le_max_left _ _).trans ((le_max_right _ _).trans hn),
      (le_max_right _ _).trans ((le_max_right _ _).trans hn), hT⟩

/-- SV-14.18 (`comparison_of_profile_small_on_dense_blocks`): for every
`0 < δ ≤ 1` a deterministic `Cδ > 0`, chosen before `R_*` and the scale
subsets, gives `E ≤ Cδ R_* D` simultaneously at all pairs on one
probability-one event, whenever arbitrarily large blocks `[n,2n]` have at
least `δn` levels with `R_(2^-m) ≤ R_*`. The metric hypotheses are the
almost-sure finite-component geodesics (12.7/13.1), lower semicontinuity of
`E`, and the deterministic inverse-Hölder exponents of SV-14.2/13.2. -/
theorem comparison_of_profile_small_on_dense_blocks {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 ≤ d) (μ : Measure Ω) (D E : Ω → ExtMetric (Fin d → ℝ))
    (cD cE : ℝ → ℝ) {αD αE : ℝ} (hαD : 0 < αD) (hαE : 0 < αE)
    (hgeom : ∀ᵐ ω ∂μ, LowerSemicontinuous (E ω).dist ∧ FiniteGeodesics (D ω) ∧
      FiniteGeodesics (E ω) ∧ GermInverseHolder (D ω) αD ∧ GermInverseHolder (E ω) αE)
    (hdens : AnnularMixedDensityInput μ D E cD cE) :
    ProfileDenseComparisonInput μ D E cD cE := by
  obtain ⟨L, hL, hblocks⟩ := successfulBlocks_ae_of_density μ D E cD cE hdens
  intro δ hδ _hδ1
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set κ : ℝ := δ / (2 * L) with hκdef
  have hκ : 0 < κ := by positivity
  have hθE := (balanceTheta_mem_Ioo hκ hαE).1
  have hθD := (balanceTheta_mem_Ioo hκ hαD).1
  set ε : ℝ := balanceTheta κ αE / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεθ : ε < balanceTheta κ αE := by linarith
  obtain ⟨K, C, hK, hC, hcomp⟩ := hblocks δ hδ ε hε
  refine ⟨K / balanceTheta κ αD, div_pos hK hθD, fun Rstar hR hS => ?_⟩
  filter_upwards [hcomp Rstar (fun N => hS N), hgeom] with ω hB hg x y
  obtain ⟨hlsc, hgD, hgE, hhD, hhE⟩ := hg
  have h := prefix_metric_comparison hd (D ω) (E ω)
    (fun z r => MixedSuccess (D ω) (E ω) ε (K * Rstar) C z r) κ αD αE (K * Rstar) ε C
    hκ hαD hαE (mul_pos hK hR) hε.le hC hεθ hlsc hgD hgE hhD hhE hB
    (mixedArmConnectors_of_mixedSuccess _ _ _ _ _) (armSeeds_of_mixedSuccess _ _ _ _ _) x y
  have heq : K * Rstar / balanceTheta κ αD = K / balanceTheta κ αD * Rstar := by ring
  rwa [heq] at h

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.stage_selection
#print axioms PositiveQMetric.S14.successfulBlocks_ae_of_density
#print axioms PositiveQMetric.S14.comparison_of_profile_small_on_dense_blocks
