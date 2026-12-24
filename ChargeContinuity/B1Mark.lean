import ChargeContinuity.B1Det
import ChargeContinuity.SkelB
import StrongConfluence.CrsTail

/-!
# `StB1`, part 3: the bad sites, for all `t ∈ T` at once

`bad` at the level `k`: for some `t ∈ T` the shell `z + r·A(1,2)`, `r = 2^{-k}`, costs less than `r^{χ(t)}θ` in `D_t^{X_k}`.
* `off_bad`: the probability is at most the allowance in (low): scaling of Definition 1.1 and the zoomed noise `A2.exists_zoom`.
* `cross_loc`, `exists_marks`: finite range, from clauses 0 and (a) of `StA4`.
* `cluster_tail`: no large `∗`-component of bad sites, for `pm = pmin c`, which depends on `d` and the kernel radius only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence Relation
open NonposCharge (Setup intDist IsKernelRadius)
open NonposCharge.Proofs.S05Mta (bigBox)
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open StrongConfluence.Tkt (shCross)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B1
open Skel (IsFam Low TX Xk msh msh_pos nearSigma LocF Off StA4)
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {T : Set ℝ} {θ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the bad sites of the level `k`: too cheap at some `t ∈ T` -/
def bad (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ) (S : Setup K P) (k : ℕ) (ω : Ω) : Set (Zd d) :=
  {z | ∃ t ∈ T, shCross (D t (Xk S k ω)).toExtMetric (latPt (msh k) z) (msh k) 1 2 < ENNReal.ofReal (msh k ^ χ t * θ)}

/-! ### One site -/

/-- one shell in its own unit, for all `t ∈ T` at once: the noise in the coordinates `z + 2^{-k}·` -/
theorem ae_zoom (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (S : Setup K P) (k : ℕ) (z : Space d) :
    ∃ S' : Setup K P, ∀ᵐ ω ∂P, ∀ t ∈ T, shCross (D t (Xk S k ω)).toExtMetric z (msh k) 1 2 = ENNReal.ofReal (msh k ^ χ t) * TX (D t (S'.Hfine ω)).toExtMetric := by
  have := Lem.isProb S
  obtain ⟨S', h1, -⟩ := A2.exists_zoom S k z
  refine ⟨S', (ae_ball_iff hT).2 fun t ht => ?_⟩
  filter_upwards [(hD t (h0 t ht)).similarity P _ (A2.isAdmissible_Xk S k) z (msh k) (msh_pos k) (LinearIsometryEquiv.refl ℝ _)] with ω h
  refine (Tkt.shell_scaling (r := ⟨msh k, msh_pos k⟩) (σ := ⟨msh k ^ χ t, Real.rpow_pos_of_pos (msh_pos k) _⟩) (E := (D t (S'.Hfine ω)).toExtMetric) (fun x y => ?_) 1 2 1).2
  have h2 := h x y
  rw [A2.similarO_refl] at h2
  rw [h1 ω]; exact h2

theorem off_bad (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) {pm : ℝ} (hlow : Low K D T θ pm) (S : Setup K P) (k : ℕ) (z : Zd d) :
    P {ω | z ∈ bad χ D T θ S k ω} ≤ ENNReal.ofReal pm := by
  obtain ⟨S', h⟩ := ae_zoom hD hT h0 S k (latPt (msh k) z)
  refine (measure_mono_ae (h.mono fun ω hω => ?_)).trans (hlow S')
  rintro ⟨t, ht, hlt⟩ hall
  rw [hω t ht, ENNReal.ofReal_mul (Real.rpow_nonneg (msh_pos k).le _)] at hlt
  exact hlt.not_ge (mul_le_mul_right (hall t ht) _)

/-! ### Finite range -/

/-- the crossing cost of a shell is a function of the noise near an open neighbourhood -/
theorem cross_loc (hd : 2 ≤ d) (hA4 : StA4 d K) {t X : ℝ} {D : Distr d → LSCMetric (Space d)} (ht : 0 < t) (hD : IsMetricAssignment K t X D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (k : ℕ) (z : Space d)
    (U : Opens (Space d)) (hU : Nrm.cshl z (msh k) 1 2 ⊆ U) : LocF P (nearSigma S c U (msh k)) fun ω => shCross (D (Xk S k ω)).toExtMetric z (msh k) 1 2 := by
  have := Lem.isProb S
  have hF := Nrm.isCompact_cshl z (msh k) 1 2
  obtain ⟨h0, ha, -⟩ := hA4 hd t X D ht hD
  obtain ⟨f, hf, he⟩ := ha S c hc k (Sca.Crs.csh z (msh k) 1 2) U hF hU
  refine ⟨_, (Sca.Crs.measurable_crossOf z (msh k) 1 2).comp hf, ?_⟩
  filter_upwards [he, h0 P (Xk S k) (A2.isAdmissible_Xk S k) (Sca.Crs.csh z (msh k) 1 2) hF] with ω h1 h2
  change _ = Sca.Crs.crossOf z (msh k) 1 2 (f ω)
  rw [← h1]
  exact (Sca.Crs.setInf_eq (Nrm.cshl_mono z (msh_pos k).le le_rfl one_le_two) (Nrm.cshl_mono z (msh_pos k).le one_le_two le_rfl) fun x => h2 x.1 x.2).symm

/-- the range in lattice units -/
def rng (c : ℝ) : ℕ := ⌈6 + 2 * c⌉₊

theorem exists_marks (hd : 2 ≤ d) (hA4 : StA4 d K) (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (k : ℕ) :
    ∃ B : Zd d → Set Ω, (∀ᵐ ω ∂P, ∀ z, ω ∈ B z ↔ z ∈ bad χ D T θ S k ω) ∧ ProductBound P B (rng c : ℤ) := by
  have hr := msh_pos k
  have hTc : Countable T := hT.to_subtype
  let U : Zd d → Opens (Space d) := fun z => ⟨obox (latPt (msh k) z) (msh k * 3), Nrm.isOpen_obox _ _⟩
  have hU : ∀ z, Nrm.cshl (latPt (msh k) z) (msh k) 1 2 ⊆ U z := fun z x hx => Nrm.cbox_subset_obox _ (by linarith) hx.1
  choose G hG h using fun (z : Zd d) (t : T) => cross_loc hd hA4 (h0 t t.2) (hD t (h0 t t.2)) hc S k (latPt (msh k) z) (U z) (hU z)
  let B : Zd d → Set Ω := fun z => ⋃ t : T, {ω | G z t ω < ENNReal.ofReal (msh k ^ χ t * θ)}
  have hB : ∀ z, MeasurableSet[nearSigma S c (U z) (msh k)] (B z) := fun z =>
    @MeasurableSet.iUnion _ _ (nearSigma S c (U z) (msh k)) _ _ fun t => hG z t measurableSet_Iio
  refine ⟨B, ?_, fun A hA => ?_⟩
  · filter_upwards [ae_all_iff.2 fun z => ae_all_iff.2 (h z)] with ω hω z
    simp only [B, mem_iUnion, mem_ofPred_eq, bad, ← hω z, Subtype.exists, exists_prop]
  · have hi := (A2.iIndep_region S (zero_lt_one.trans_le hc.1) k (fun i : A => (U i : Set (Space d))) fun i j hij x hx y hy => ?_).meas_iInter (s := fun i : A => B i) fun i => hB i
    · rw [show (⋂ x ∈ A, B x) = ⋂ i : A, B i from by ext; simp, hi]
      exact (Finset.prod_coe_sort A fun x => P (B x)).le
    · have h1 : ¬ ∀ l, |(i : Zd d) l - (j : Zd d) l| ≤ (rng c : ℤ) := hA i i.2 j j.2 fun h => hij (Subtype.ext h)
      push Not at h1
      obtain ⟨l, hl⟩ := h1
      have hl' : (rng c : ℝ) < |((i : Zd d) l : ℝ) - ((j : Zd d) l : ℝ)| := by exact_mod_cast hl
      have hl2 : 6 + 2 * c < |((i : Zd d) l : ℝ) - ((j : Zd d) l : ℝ)| := (Nat.le_ceil _).trans_lt hl'
      have h2 : |x l - latPt (msh k) (i : Zd d) l| < msh k * 3 := hx l
      have h3 : |y l - latPt (msh k) (j : Zd d) l| < msh k * 3 := hy l
      have h4 : |(x - y) l| ≤ ‖x - y‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ l
      have h5 : msh k * |((i : Zd d) l : ℝ) - ((j : Zd d) l : ℝ)| = |latPt (msh k) (i : Zd d) l - latPt (msh k) (j : Zd d) l| := by
        change _ = |msh k * _ - msh k * _|; rw [← mul_sub, abs_mul, abs_of_pos hr]
      have h6 := mul_lt_mul_of_pos_left hl2 hr
      rw [h5] at h6
      have h7 := abs_sub_le (latPt (msh k) (i : Zd d) l) (x l) (latPt (msh k) (j : Zd d) l)
      have h8 := abs_sub_le (x l) (y l) (latPt (msh k) (j : Zd d) l)
      rw [abs_sub_comm (latPt (msh k) (i : Zd d) l) (x l)] at h7
      have h9 : (x - y) l = x l - y l := rfl
      rw [h9] at h4
      change 2 * c * msh k ≤ _
      linarith

/-! ### Clusters -/

/-- the allowance: it depends on `d` and the kernel radius `c` only -/
def pmin (d : ℕ) (c : ℝ) : ℝ := ((2 * 3 ^ d : ℝ)⁻¹) ^ ((rng c + 1) ^ d)

theorem pmin_pos (d : ℕ) (c : ℝ) : 0 < pmin d c := by unfold pmin; positivity

theorem cluster_tail (hd : 2 ≤ d) (hA4 : StA4 d K) {c : ℝ} (hc : IsKernelRadius K c) (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (hlow : Low K D T θ (pmin d c)) (S : Setup K P) (k : ℕ)
    (A : Finset (Zd d)) {L : ℝ} (hL : 0 < L) :
    P {ω | ∃ u ∈ A, ∃ v, u ∈ bad χ D T θ S k ω ∧ ReflTransGen (StepIn (bad χ D T θ S k ω) SAdj) u v ∧ ∃ i, L ≤ |(u i : ℝ) - (v i : ℝ)|} ≤ A.card * (2⁻¹ : ℝ≥0∞) ^ ⌊L / 4⌋₊ := by
  have := Lem.isProb S
  set φ : ℝ≥0∞ := ((2 : ℝ≥0∞) * 3 ^ d)⁻¹ with hφ
  have h3 : (3 : ℝ≥0∞) ^ d ≠ 0 := by positivity
  have h3' : (3 : ℝ≥0∞) ^ d ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hφ1 : φ ≤ 1 := ENNReal.inv_le_one.2 (by
    calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ 2 * 3 ^ d := mul_le_mul' one_le_two (one_le_pow₀ (by norm_num)))
  have hφ2 : (3 : ℝ≥0∞) ^ d * φ ≤ 2⁻¹ := by
    rw [hφ, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_left_comm, ENNReal.mul_inv_cancel h3 h3', mul_one]
  have hpm : ENNReal.ofReal (pmin d c) = φ ^ ((rng c + 1) ^ d) := by
    rw [pmin, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  obtain ⟨B, hB, hind⟩ := exists_marks (θ := θ) hd hA4 hD hT h0 hc S k
  have hε : ∀ z, P (B z) ≤ φ ^ ((rng c + 1) ^ d) := fun z => (measure_congr (hB.mono fun ω hω => propext (hω z))).trans_le ((off_bad hD hT h0 hlow S k z).trans hpm.le)
  refine (measure_mono_ae ?_).trans (measure_largeBadComponent_le_peierls hε hind hφ1 le_rfl hφ2 A hL)
  filter_upwards [hB] with ω hω
  rintro ⟨u, hu, v, hub, huv, i, hi⟩
  have e : ({w | ω ∉ B w} : Set (Zd d))ᶜ = bad χ D T θ S k ω := by ext w; simp [hω w]
  refine mem_largeBadComponent_iff.2 ⟨closedComp {w | ω ∉ B w} u, isClosedCluster_closedComp ?_, ⟨u, hu, mem_closedComp_self _ _⟩, u, mem_closedComp_self _ _, v, ?_, i, hi⟩
  · exact fun h1 => h1 ((hω u).2 hub)
  · change ReflTransGen _ _ _
    rw [e]; exact huv

/-- with the box of the lattice of level `k` over the cube of radius `N` -/
theorem box_tail (hd : 2 ≤ d) (hA4 : StA4 d K) {c : ℝ} (hc : IsKernelRadius K c) (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (hlow : Low K D T θ (pmin d c)) (S : Setup K P) (k N : ℕ) {L : ℝ} (hL : 0 < L) :
    P {ω | ∃ u ∈ bigBox d N k, ∃ v, u ∈ bad χ D T θ S k ω ∧ ReflTransGen (StepIn (bad χ D T θ S k ω) SAdj) u v ∧ ∃ i, L ≤ |(u i : ℝ) - (v i : ℝ)|} ≤
      ENNReal.ofReal ((2 * N + 5) ^ d * 2 * Real.exp (d * Real.log 2 * k) * Real.exp (-(Real.log 2 / 4) * L)) := by
  refine (cluster_tail hd hA4 hc hD hT h0 hlow S k _ hL).trans ?_
  have e : (2⁻¹ : ℝ≥0∞) ^ ⌊L / 4⌋₊ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ ⌊L / 4⌋₊) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul (NonposCharge.Proofs.S05Mta.card_bigBox d N k) (Crs.half_pow_le L) (by positivity) (by positivity)).trans (le_of_eq ?_))
  ring

end ChargeContinuity.B1
