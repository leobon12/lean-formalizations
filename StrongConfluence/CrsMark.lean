import StrongConfluence.CrsDet
import StrongConfluence.ScaCross

/-!
# The lower bound for crossings, part 2: the bad sites

The site `z ∈ ℤ^d` is bad at level `r` if the crossing cost of `rz + r·A(1,2)` in `𝓛_r` is below `b`.

* `exists_small`: the probability of a bad site is small for small `b`, uniformly in the site, the level and the setup; from the exit cost at scale one.
* **`cluster_tail`**: for one fixed `b`, the probability of a `∗`-component of bad sites with diameter at least `L` which meets a finite set `A` is at most `|A| 2^{-⌊L/4⌋}`.
  The library's `PositiveQMetric.finite_range_cluster_tail` asks for `3 ≤ d`; its core `measure_largeBadComponent_le_peierls` does not.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs Relation
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open StrongConfluence.Tkt StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open scoped ENNReal

namespace StrongConfluence.Crs
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- the bad sites of level `r` -/
def bad (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (b r : ℝ) (ω : Ω) : Set (Zd d) :=
  {z | shCross (strip ξ q ρ D S r ω) (latPt r z) r 1 2 < ENNReal.ofReal b}

variable (K) in
theorem exists_small (hD : IsExponentialMetric ξ q ρ D) {p₀ : ℝ≥0∞} (hp : 0 < p₀) : ∃ b : ℝ, 0 < b ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (r : ℝ), 0 < r →
    P {ω | shCross (strip ξ q ρ D S r ω) z r 1 2 < ENNReal.ofReal b} ≤ p₀ := by
  have hprob := isProb (canon K)
  let X : Ω₀ → ℝ≥0∞ := fun ω => shCross (strip ξ q ρ D (canon K) 1 ω) 0 1 1 2
  have hX : AEMeasurable X (P₀ d) := Sca.Crs.aemeasurable_cross hD (canon K) 0 one_pos one_pos one_le_two
  have hpos : ∀ᵐ ω ∂P₀ d, 0 < X ω := (strip_reg hD (canon K) one_pos).mono fun ω h => shCross_pos h 0 one_pos one_lt_two
  have hanti : Antitone fun n : ℕ => {ω | X ω < ENNReal.ofReal (1 / (n + 1))} := fun m n hmn ω hω =>
    lt_of_lt_of_le hω (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))
  have hlim := tendsto_measure_iInter_atTop (μ := P₀ d) (fun n : ℕ => hX.nullMeasurableSet_preimage (measurableSet_Iio (a := ENNReal.ofReal (1 / ((n : ℝ) + 1))))) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : P₀ d (⋂ n : ℕ, X ⁻¹' Iio (ENNReal.ofReal (1 / ((n : ℝ) + 1)))) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hpos)
    refine fun hlt : 0 < X ω => ?_
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hlt)).exists
    exact lt_asymm hn (mem_iInter.1 hω n)
  rw [h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hp)).exists
  refine ⟨1 / (n + 1), by positivity, fun {Ω _ P} S z r hr => ?_⟩
  exact (Sca.Crs.prob_cross hD S (canon K) z hr one_le_two measurableSet_Iio).trans_le hn.le

/-- the marks have finite range in lattice units -/
theorem exists_local_marks (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ B : Zd d → Set Ω, (∀ᵐ ω ∂P, ∀ z, ω ∈ B z ↔ z ∈ bad ξ q ρ D S b r ω) ∧ ProductBound P B (⌈4 + 2 * c⌉₊ : ℤ) := by
  choose G hG h using fun z : Zd d => Sca.Crs.cross_local hd hD hc S (latPt r z) hr hr (one_le_two (α := ℝ))
  refine ⟨fun z => {ω | G z ω < ENNReal.ofReal b}, ?_, fun A hA => ?_⟩
  · filter_upwards [ae_all_iff.2 h] with ω hω z
    change G z ω < _ ↔ shCross _ _ _ _ _ < _
    rw [hω z]
  · have hdis : Pairwise fun i j : A => Disjoint (region c (cshl (latPt r (i : Zd d)) r 1 2) r) (region c (cshl (latPt r (j : Zd d)) r 1 2) r) := fun i j hij => by
      have h1 : ¬ ∀ k, |(i : Zd d) k - (j : Zd d) k| ≤ (⌈4 + 2 * c⌉₊ : ℤ) := hA i i.2 j j.2 fun h => hij (Subtype.ext h)
      push Not at h1
      obtain ⟨k, hk⟩ := h1
      have hk' : (⌈4 + 2 * c⌉₊ : ℝ) < |((i : Zd d) k : ℝ) - ((j : Zd d) k : ℝ)| := by exact_mod_cast hk
      have hk2 : 4 + 2 * c < |((i : Zd d) k : ℝ) - ((j : Zd d) k : ℝ)| := (Nat.le_ceil _).trans_lt hk'
      refine disjoint_region (zero_lt_one.trans_le hc.1) fun x hx x' hx' => ?_
      have h2 := hx.1 k; have h3 := hx'.1 k
      have h4 : |(x - x') k| ≤ ‖x - x'‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ k
      have h5 : r * |((i : Zd d) k : ℝ) - ((j : Zd d) k : ℝ)| = |latPt r (i : Zd d) k - latPt r (j : Zd d) k| := by
        change _ = |r * _ - r * _|; rw [← mul_sub, abs_mul, abs_of_pos hr]
      have h6 := mul_lt_mul_of_pos_left hk2 hr
      rw [h5] at h6
      have h7 := abs_sub_le (latPt r (i : Zd d) k) (x k) (latPt r (j : Zd d) k)
      have h8 := abs_sub_le (x k) (x' k) (latPt r (j : Zd d) k)
      rw [abs_sub_comm (latPt r (i : Zd d) k) (x k)] at h7
      have h9 : (x - x') k = x k - x' k := rfl
      rw [h9] at h4
      linarith
    have hi := (iIndep_noise S (fun i : A => region c (cshl (latPt r (i : Zd d)) r 1 2) r) hdis).meas_iInter (s := fun i : A => {ω | G i ω < ENNReal.ofReal b}) fun i => hG i measurableSet_Iio
    rw [show (⋂ x ∈ A, {ω | G x ω < ENNReal.ofReal b}) = ⋂ i : A, {ω | G i ω < ENNReal.ofReal b} from by ext; simp, hi]
    exact (Finset.prod_coe_sort A fun x => P {ω | G x ω < ENNReal.ofReal b}).le

variable (K) in
theorem cluster_tail (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) : ∃ b : ℝ, 0 < b ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r : ℝ) (A : Finset (Zd d)) (L : ℝ), 0 < r → 0 < L →
    P {ω | ∃ u ∈ A, ∃ v, u ∈ bad ξ q ρ D S b r ω ∧ ReflTransGen (StepIn (bad ξ q ρ D S b r ω) SAdj) u v ∧ ∃ i, L ≤ |(u i : ℝ) - (v i : ℝ)|} ≤ A.card * (2⁻¹ : ℝ≥0∞) ^ ⌊L / 4⌋₊ := by
  obtain ⟨c, hc⟩ := exists_kernelRadius K
  set θ : ℝ≥0∞ := ((2 : ℝ≥0∞) * 3 ^ d)⁻¹ with hθ
  have h3 : (3 : ℝ≥0∞) ^ d ≠ 0 := by positivity
  have h3' : (3 : ℝ≥0∞) ^ d ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hθ0 : 0 < θ := ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by norm_num) h3')
  have hθ1 : θ ≤ 1 := ENNReal.inv_le_one.2 (by
    calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ 2 * 3 ^ d := mul_le_mul' one_le_two (one_le_pow₀ (by norm_num)))
  have hθ2 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθ, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_left_comm, ENNReal.mul_inv_cancel h3 h3', mul_one]
  obtain ⟨b, hb, h⟩ := exists_small K hD (p₀ := θ ^ ((⌈4 + 2 * c⌉₊ + 1) ^ d)) (ENNReal.pow_pos hθ0 _)
  refine ⟨b, hb, fun {Ω _ P} S r A L hr hL => ?_⟩
  have := isProb S
  obtain ⟨B, hB, hind⟩ := exists_local_marks hd hD hc S b hr
  have hε : ∀ z, P (B z) ≤ θ ^ ((⌈4 + 2 * c⌉₊ + 1) ^ d) := fun z => (measure_congr (hB.mono fun ω hω => propext (hω z))).trans_le (h S (latPt r z) r hr)
  refine (measure_mono_ae ?_).trans (measure_largeBadComponent_le_peierls hε hind hθ1 le_rfl hθ2 A hL)
  filter_upwards [hB] with ω hω
  rintro ⟨u, hu, v, hub, huv, i, hi⟩
  have e : ({w | ω ∉ B w} : Set (Zd d))ᶜ = bad ξ q ρ D S b r ω := by ext w; simp [hω w]
  refine mem_largeBadComponent_iff.2 ⟨closedComp {w | ω ∉ B w} u, isClosedCluster_closedComp ?_, ⟨u, hu, mem_closedComp_self _ _⟩, u, mem_closedComp_self _ _, v, ?_, i, hi⟩
  · exact fun h1 => h1 ((hω u).2 hub)
  · change ReflTransGen _ _ _
    rw [e]; exact huv

end StrongConfluence.Crs
