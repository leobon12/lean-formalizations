import NonposCharge.Defs.S04
import NonposCharge.Proofs.S02Path
import NonposCharge.Proofs.S02Lip
import NonposCharge.Proofs.S02BandCov
import PositiveQMetric.S04.SimilarityGeneral
import PositiveQMetric.S01.StationarySplit

/-!
# Lemma 4.2 (`lem:Acomp`), first part: the inserted band distance and its scaling

`insDist S ξ s t U x y ω` is `D_f(x,y;U)` for `f = H_{s,t} - β C_{s,t}(·,x) - β C_{s,t}(·,y)`; for `s = 0` this is the inserted distance of the text, and
`A_t` is its `p`-norm. All `s ≤ t` are allowed, also `s = t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The distance between two points is the distance between singletons. -/
theorem weightedSetDistanceIn_singleton (ξ : ℝ) (f : Space d → ℝ) (U : Set (Space d)) (x y : Space d) :
    weightedSetDistanceIn ξ f U {x} {y} = weightedDistanceIn ξ f U x y := by
  unfold weightedSetDistanceIn
  refine le_antisymm (iInf_le_of_le (⟨x, rfl⟩, ⟨y, rfl⟩) le_rfl) (le_iInf ?_)
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [mem_singleton_iff] at ha hb
  subst ha; exact (congrArg (weightedDistanceIn ξ f U a) hb).ge

/-- `D_f(S x, S y; S(V)) = r D_{f ∘ S}(x,y;V)` for `S(u) = z + r O u`. -/
theorem weightedDistanceIn_sim (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (z : Space d) {r : ℝ} (hr : 0 < r) (V : Set (Space d)) (x y : Space d) :
    weightedDistanceIn ξ φ ((fun u => z + r • O u) '' V) (z + r • O x) (z + r • O y) =
      ENNReal.ofReal r * weightedDistanceIn ξ (fun u => φ (z + r • O u)) V x y := by
  let T : Space d → Space d := fun u => z + r • O u
  let Tinv : Space d → Space d := fun w => O.symm (r⁻¹ • (w - z))
  have hT : ContDiff ℝ 1 T := contDiff_const.add (O.contDiff.const_smul r)
  have hTinv : ContDiff ℝ 1 Tinv := O.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hTT : ∀ w, T (Tinv w) = w := fun w => by
    simp only [T, Tinv, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hTT' : ∀ u, Tinv (T u) = u := fun u => by
    simp only [T, Tinv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, LinearIsometryEquiv.symm_apply_apply]
  have hpre : T ⁻¹' (T '' V) = V := preimage_image_eq V fun a b h => by rw [← hTT' a, h, hTT' b]
  have hφT : Continuous fun u => φ (z + r • O u) := hφ.comp hT.continuous
  by_cases hj : HigherDimLFPP.PcwJoined V x y
  · have hj' : HigherDimLFPP.PcwJoined (T '' V) (T x) (T y) := by
      obtain ⟨γ, hγ, hγV⟩ := hj
      exact ⟨fun u => T (γ u), hγ.comp_contDiff hT, fun u hu => ⟨γ u, hγV hu, rfl⟩⟩
    rw [weightedDistanceIn_eq_ofReal ξ hφ hj', weightedDistanceIn_eq_ofReal ξ hφT hj, ← ENNReal.ofReal_mul hr.le]
    congr 1
    exact HigherDimLFPP.lfppDistOn_sim_image O z hr ξ φ V x y
  · have hj' : ¬ HigherDimLFPP.PcwJoined (T '' V) (T x) (T y) := by
      rintro ⟨γ, hγ, hγV⟩
      apply hj
      have hp := hγ.comp_contDiff hTinv
      rw [hTT', hTT'] at hp
      refine ⟨fun u => Tinv (γ u), hp, fun u hu => ?_⟩
      have hmem : T (Tinv (γ u)) ∈ T '' V := by rw [hTT]; exact hγV hu
      rw [← hpre]
      exact hmem
    rw [weightedDistanceIn_eq_top ξ _ hj', weightedDistanceIn_eq_top ξ _ hj, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne']

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The insertion `β C_{s,t}(z,x) + β C_{s,t}(z,y)`. -/
def insertion (S : Setup K P) (ξ s t : ℝ) (x y z : Space d) : ℝ :=
  betaPar d ξ * S.bandCov s t z x + betaPar d ξ * S.bandCov s t z y

/-- `D_f(x,y;U)` for `f = H_{s,t} - β C_{s,t}(·,x) - β C_{s,t}(·,y)`. -/
def insDist (S : Setup K P) (ξ s t : ℝ) (U : Set (Space d)) (x y : Space d) (ω : Ω) : ℝ≥0∞ :=
  weightedDistanceIn ξ (fun z => S.H s t z ω - insertion S ξ s t x y z) U x y

theorem inserted_eq (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (U : Set (Space d)) (x y : Space d) :
    (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) U x y) = insDist S ξ 0 t U x y := by
  funext ω
  simp only [insDist, insertion, Setup.inserted, sub_sub]

theorem A_eq_momNorm (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) :
    S.A ξ t = momNorm P (pPar ξ) (insDist S ξ 0 t (cbox 0 (rZero d)) 0 (ellZero d • e₁ d)) := by
  rw [Setup.A, inserted_eq]

theorem continuous_insertion (S : Setup K P) (ξ : ℝ) {s t : ℝ} (hst : s ≤ t) (x y : Space d) :
    Continuous (insertion S ξ s t x y) := by
  have hc : ∀ x : Space d, Continuous fun z => S.bandCov s t z x := fun x => by
    have : (fun z => S.bandCov s t z x) = fun z => inner ℝ (bandKer K s t z) (bandKer K s t x) :=
      funext fun z => S.bandCov_eq_inner hst z x
    rw [this]
    exact (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos (by norm_num) _) _).inner continuous_const
  exact (continuous_const.mul (hc _)).add (continuous_const.mul (hc _))

theorem insertion_nonneg (S : Setup K P) {ξ : ℝ} (hβ : 0 ≤ betaPar d ξ) {s t : ℝ} (hst : s ≤ t) (x y z : Space d) :
    0 ≤ insertion S ξ s t x y z := by
  have h : ∀ w, 0 ≤ S.bandCov s t z w := fun w => by
    rw [bandCov_eq_covInt S hst]; exact covInt_nonneg K _ (scale_pos _) (scale_le hst)
  exact add_nonneg (mul_nonneg hβ (h _)) (mul_nonneg hβ (h _))

theorem insertion_le (S : Setup K P) {ξ : ℝ} (hβ : 0 ≤ betaPar d ξ) {s t : ℝ} (hst : s ≤ t) (x y z : Space d) :
    insertion S ξ s t x y z ≤ 2 * betaPar d ξ * ((t - s) * Real.log 2) := by
  have h : ∀ w, S.bandCov s t z w ≤ (t - s) * Real.log 2 := fun w => by
    rw [bandCov_eq_covInt S hst, ← log_scale_div]; exact covInt_le K _ (scale_pos _) (scale_le hst)
  have h1 := mul_le_mul_of_nonneg_left (h x) hβ
  have h2 := mul_le_mul_of_nonneg_left (h y) hβ
  unfold insertion; linarith

theorem insertion_add (S : Setup K P) (ξ : ℝ) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) (x y z : Space d) :
    insertion S ξ r t x y z = insertion S ξ r s x y z + insertion S ξ s t x y z := by
  have h : ∀ w, S.bandCov r t z w = S.bandCov r s z w + S.bandCov s t z w := fun w => by
    rw [bandCov_eq_covInt S (hrs.trans hst), bandCov_eq_covInt S hrs, bandCov_eq_covInt S hst, add_comm,
      covInt_add K _ (scale_pos _) (scale_le hst) (scale_le hrs)]
  simp only [insertion, h]; ring

theorem insertion_self (S : Setup K P) (ξ s : ℝ) (x y z : Space d) : insertion S ξ s s x y z = 0 := by
  have h := insertion_add S ξ (le_refl s) (le_refl s) x y z
  linarith

/-- For `s = t` the distance is Euclidean and deterministic. -/
theorem insDist_self (S : Setup K P) (ξ s : ℝ) (U : Set (Space d)) (x y : Space d) (ω : Ω) :
    insDist S ξ s s U x y ω = weightedDistanceIn ξ (fun _ => 0) U x y := by
  simp only [insDist, insertion_self, S.band_self, sub_zero]

omit [NeZero d] in
/-- The inserted distance is a Borel function of the field. -/
theorem measurable_dist_sub (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {U : Set (Space d)} (hU : OpenOrConvex U) {m : Space d → ℝ}
    (hm : Continuous m) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    Measurable fun f : C(Space d, ℝ) => weightedDistanceIn ξ (fun z => f z - m z) U x y := by
  obtain ⟨_, _, _, _, h⟩ := (polygonal_paths_suffice hd hξ hU).2.2 {x} {y} (by simpa using hx) (by simpa using hy)
  have h1 := (h (fun (f : C(Space d, ℝ)) z => f z - m z) (fun f => (f.continuous.sub hm).continuousOn)
    (fun z _ => ((ContinuousMap.measurable_iff_eval.1 measurable_id z).sub_const _))).1
  simp only [weightedSetDistanceIn_singleton] at h1
  exact h1

/-- Covariances under the similarity `S(u) = z₀ + 2^{-c} O u`. -/
theorem bandCov_sim (S : Setup K P) (c : ℝ) (z₀ : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) {s t : ℝ} (hst : s ≤ t) (a b : Space d) :
    S.bandCov s t (z₀ + (2 : ℝ) ^ (-c) • O a) (z₀ + (2 : ℝ) ^ (-c) • O b) = S.bandCov (s - c) (t - c) a b := by
  have e : ∀ q : ℝ, (2 : ℝ) ^ (-(q - c)) = (2 : ℝ) ^ (-q) / (2 : ℝ) ^ (-c) := fun q => by
    rw [← Real.rpow_sub two_pos]; congr 1; ring
  have h := (S.band_le hst).comp_sim K.2 O z₀ (scale_pos (-c)) (scale_pos _)
  have hW := S.whiteNoise.comp_simL2 O z₀ (scale_pos (-c))
  rw [Setup.bandCov, HigherDimLFPP.covariance_congr_ae (h.ae_eq a) (h.ae_eq b), hW.cov_eq,
    S.bandCov_eq_inner (sub_le_sub_right hst c), bandKer, bandKer, e, e]

/-- **Similarity**: `E[D^p]` for the pair `S a, S b` and the band `(s,t)` is `2^{-cp}` times the one for `a, b` and the band `(s-c,t-c)`. -/
theorem momNorm_sim (hd : 3 ≤ d) (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (c : ℝ) (z₀ : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d)
    {s t : ℝ} (hst : s ≤ t) {V : Set (Space d)} (hV : OpenOrConvex V) {a b : Space d} (ha : a ∈ V) (hb : b ∈ V) :
    momNorm P (pPar ξ) (insDist S ξ s t ((fun u => z₀ + (2 : ℝ) ^ (-c) • O u) '' V)
        (z₀ + (2 : ℝ) ^ (-c) • O a) (z₀ + (2 : ℝ) ^ (-c) • O b)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-c)) * momNorm P (pPar ξ) (insDist S ξ (s - c) (t - c) V a b) := by
  have hp := pPar_pos hξ
  have hst' : s - c ≤ t - c := sub_le_sub_right hst c
  have e : ∀ q : ℝ, (2 : ℝ) ^ (-(q - c)) = (2 : ℝ) ^ (-q) / (2 : ℝ) ^ (-c) := fun q => by
    rw [← Real.rpow_sub two_pos]; congr 1; ring
  set m := insertion S ξ (s - c) (t - c) a b with hm
  let G : (Space d → ℝ) → ℝ≥0∞ := fun f => weightedDistanceIn ξ (fun z => f z - m z) V a b
  have hG : Measurable fun f : C(Space d, ℝ) => G f := measurable_dist_sub hd hξ hV (continuous_insertion S ξ hst' a b) ha hb
  have h1 := (S.band_le hst).comp_sim K.2 O z₀ (scale_pos (-c)) (scale_pos _)
  have h2 := S.band_le hst'
  rw [e, e] at h2
  have hW := S.whiteNoise.comp_simL2 O z₀ (scale_pos (-c))
  have hlaw := h1.map_comp_eq_of_measurable h2 hW S.whiteNoise (G := G) hG
  have hm1 := h1.measurable_comp hG
  have hm2 := h2.measurable_comp hG
  have hD : insDist S ξ s t ((fun u => z₀ + (2 : ℝ) ^ (-c) • O u) '' V) (z₀ + (2 : ℝ) ^ (-c) • O a) (z₀ + (2 : ℝ) ^ (-c) • O b) =
      fun ω => ENNReal.ofReal ((2 : ℝ) ^ (-c)) * G (fun z => S.H s t (z₀ + (2 : ℝ) ^ (-c) • O z) ω) := funext fun ω => by
    unfold insDist
    have hc : Continuous fun z => S.H s t z ω -
        insertion S ξ s t (z₀ + (2 : ℝ) ^ (-c) • O a) (z₀ + (2 : ℝ) ^ (-c) • O b) z :=
      (S.continuous_H hst ω).sub (continuous_insertion S ξ hst _ _)
    rw [weightedDistanceIn_sim ξ hc O z₀ (scale_pos (-c))]
    simp only [G, hm, insertion, bandCov_sim S c z₀ O hst]
  have hpw : Measurable fun x : ℝ≥0∞ => x ^ pPar ξ := measurable_id.pow_const _
  have hint : ∫⁻ ω, G (fun z => S.H s t (z₀ + (2 : ℝ) ^ (-c) • O z) ω) ^ pPar ξ ∂P =
      ∫⁻ ω, insDist S ξ (s - c) (t - c) V a b ω ^ pPar ξ ∂P := by
    change _ = ∫⁻ ω, G (fun z => S.H (s - c) (t - c) z ω) ^ pPar ξ ∂P
    rw [← lintegral_map hpw hm1, ← lintegral_map hpw hm2, hlaw]
  rw [hD]
  simp only [momNorm, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hm3 : Measurable fun ω => G (fun z => S.H s t (z₀ + (2 : ℝ) ^ (-c) • O z) ω) ^ pPar ξ := hpw.comp hm1
  rw [lintegral_const_mul _ hm3, hint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end

end NonposCharge.Proofs
