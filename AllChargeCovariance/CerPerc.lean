import AllChargeCovariance.CerMesh
import NonposCharge.Proofs.S05MtaTR
import NonposCharge.Proofs.S16ShaPiece

/-!
# The certificate for `q > 0`, part 3a: the labels are bad with small probability and have a finite range
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal Pointwise

namespace AllChargeCovariance.Cer
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl S05Mta

variable {d : ℕ}

/-- An almost surely finite measurable variable is bounded with large probability. -/
theorem exists_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) (hf : ∀ᵐ ω ∂P, Y ω < ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → P {ω | ¬ Y ω ≤ ENNReal.ofReal T} ≤ ENNReal.ofReal ε := by
  have h1 : Tendsto (fun n : ℕ => P {ω | (n : ℝ≥0∞) < Y ω}) atTop (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < Y ω}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const hY).nullMeasurableSet)
      (fun n m hnm ω (hω : (m : ℝ≥0∞) < Y ω) => (show (n : ℝ≥0∞) < Y ω from lt_of_le_of_lt (Nat.cast_le.2 hnm) hω)) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < Y ω}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hf)
    intro hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact absurd (mem_iInter.1 hω n) (not_lt.2 hn.le)
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n + 1, by positivity, fun T hT => (measure_mono fun ω hω => ?_).trans hn.le⟩
  refine lt_of_le_of_lt ?_ (not_le.1 hω)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem mem_edge_box (hd : 3 ≤ d) {c : ℝ} (hc : |c| ≤ meshL d) {e : Zd d} (he : ∀ i, |e i| ≤ 1) : latPt c e ∈ obox (0 : Space d) (rOne d) := fun i => by
  have h1 := meshL_large hd
  have h2 : meshL d < rOne d := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by linarith)
    unfold meshL ellZero rOne rZero
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 5 * (512 * (d : ℝ) ^ 2))]
  have h3 : |(e i : ℝ)| ≤ 1 := by exact_mod_cast he i
  rw [PiLp.zero_apply, sub_zero]
  change |c * (e i : ℝ)| < _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans_lt (hc.trans_lt h2)

theorem levVec_mem (hd : 3 ≤ d) {n n' : Zd d} (h : LAdj n n') : levVec n n' ∈ obox (0 : Space d) (rOne d) :=
  mem_edge_box hd (abs_of_pos (zero_lt_one.trans_le (meshL_large hd))).le fun i => abs_le_one_of_lAdj h i

theorem intVec_mem (hd : 3 ≤ d) : intVec d ∈ obox (0 : Space d) (rOne d) := by
  have h1 := meshL_large hd
  refine mem_edge_box hd (by rw [abs_of_pos (by linarith)]; linarith) fun i => ?_
  simpa using child_near (0 : Zd d) i

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- An edge is large with small probability, uniformly in the setup, the level and the vertex. -/
theorem edge_prob (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (h1 : EdgeFinite K X) {u : Space d} (hu : u ∈ obox (0 : Space d) (rOne d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (z : Space d),
      P {ω | ¬ edgeCost ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) k z u ≤ ENNReal.ofReal T} ≤ ENNReal.ofReal ε := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨B, hB⟩ := exists_bar hd hξ hX S₀
  have := (setup₀ S₀).isProbabilityMeasure
  have hr1 : (0 : ℝ) < rOne d := zero_lt_one.trans_le (Sha.one_le_rOne d)
  have h0 : (0 : Space d) ∈ obox (0 : Space d) (rOne d) := HigherDimLFPP.DGZ.mem_obox_self _ hr1
  let Uo : Opens (Space d) := ⟨obox 0 (rOne d), HigherDimLFPP.DGZ.isOpen_obox _ _⟩
  obtain ⟨F, hF, hFe⟩ := hX.locality _ _ (isLGFPlusCont_Hfine hd (setup₀ S₀)) Uo
  let Y : Noise d → ℝ≥0∞ := fun w => F (restrictTo Uo ((setup₀ S₀).Hfine w)) (⟨0, h0⟩, ⟨u, hu⟩)
  have hY : Measurable Y := (measurable_pi_apply ((⟨0, h0⟩, ⟨u, hu⟩) : Uo × Uo)).comp (hF.comp ((measurable_restrictTo Uo).comp (setup₀ S₀).fine.measurable))
  have hYe : ∀ᵐ w ∂noiseLaw S₀, NonposCharge.intDist (B w) (obox 0 (rOne d)) 0 u = Y w := by
    filter_upwards [hFe, hB.ae_eq] with w e1 e2
    rw [e2]; exact e1 (⟨0, h0⟩, ⟨u, hu⟩)
  have hYf : ∀ᵐ w ∂noiseLaw S₀, Y w < ∞ := by
    filter_upwards [hYe, h1 u hu (setup₀ S₀), hB.ae_eq] with w e1 e2 e3
    rw [← e1, e3]; exact e2
  obtain ⟨T₀, hT₀, hT⟩ := exists_bound hY hYf hε
  refine ⟨T₀, hT₀, fun T hTT {Ω _ P} S k z => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨S', hW, -⟩ := Occ.exists_scaled S k z
  have hFi : IsFineVersion P (fun v ω => S.W (noiseSim (k : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ S'.Hfine := by
    have h := S'.fine; rw [hW] at h; exact h
  have h2 : noiseLaw S₀ {w | ¬ NonposCharge.intDist (B w) (obox 0 (rOne d)) 0 u ≤ ENNReal.ofReal T} ≤ ENNReal.ofReal ε := by
    refine (measure_mono_ae ?_).trans (hT T hTT)
    filter_upwards [hYe] with w e h h'
    exact h (by rw [e]; exact h')
  refine (measure_mono_ae ?_).trans (prob_le_noise hB S' (fun _ D => NonposCharge.intDist D (obox 0 (rOne d)) 0 u ≤ ENNReal.ofReal T) h2)
  filter_upwards [(axioms_structure hd K hξ hX S).2.1 z k _ hFi] with ω e h h'
  refine h ?_
  have e' : zoomMet ξ (kapX K ξ k) (S.levels ω k) z k (S.barMet X ω) = S'.barMet X ω := e
  rw [edgeCost, e']; exact h'

/-- The radius of the noise of an edge. -/
def qEdge (d : ℕ) (R : ℝ) : ℝ := Real.sqrt d * rOne d + R

/-- The radius of the noise of a label, in units of `2^{-k}`. -/
def qLabel (d : ℕ) (R : ℝ) : ℝ := qEdge d R + Real.sqrt d * meshL d + 2 * ellZero d

/-- The noise which determines the labels of level `k` at `z`. -/
def labReg (R : ℝ) (k : ℕ) (z : Zd d) : Set (ℝ × Space d) := noiseBox {vtx k z} (qLabel d R * (2 : ℝ) ^ (-(k : ℝ))) 0 ((2 : ℝ) ^ (-(k : ℝ)))

omit [NeZero d] in
theorem qEdge_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ qEdge d R :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (Sha.one_le_rOne d))) hR

omit [NeZero d] in
/-- The region of an edge. -/
theorem edgeReg_sub {R : ℝ} {k k' : ℕ} (hk : k ≤ k') {n : Zd d} {z : Space d} {q a : ℝ} (ha : ‖vtx k' n - z‖ ≤ a)
    (hq : a + qEdge d R * (2 : ℝ) ^ (-(k' : ℝ)) ≤ q) :
    noiseBox (obox (vtx k' n) (rOne d * (2 : ℝ) ^ (-(k' : ℝ)))) (R * (2 : ℝ) ^ (-(k' : ℝ))) 0 ((2 : ℝ) ^ (-(k' : ℝ))) ⊆ noiseBox {z} q 0 ((2 : ℝ) ^ (-(k : ℝ))) := by
  refine noiseBox_sub (fun u hu => ⟨z, rfl, ?_⟩) le_rfl (scale_le (by exact_mod_cast hk))
  have h1 : ‖u - vtx k' n‖ ≤ Real.sqrt d * (rOne d * (2 : ℝ) ^ (-(k' : ℝ))) := norm_le_of_mem_cbox_S04Aco fun i => (hu i).le
  have h3 := norm_sub_le_norm_sub_add_norm_sub u (vtx k' n) z
  unfold qEdge at hq
  linarith

omit [NeZero d] in
theorem disjoint_labReg (hd : 3 ≤ d) (R : ℝ) (k : ℕ) (x y : Zd d) (h : ∃ i, (2 * qLabel d R + 4) < |(x i : ℝ) - y i|) :
    Disjoint (labReg R k x) (labReg R k y) := by
  obtain ⟨i, hi⟩ := h
  refine disjoint_left.2 fun p h1 h2 => ?_
  have hs := scale_pos (-(k : ℝ))
  have key : ∀ z : Zd d, p ∈ labReg R k z → |p.2 i - vtx k z i| ≤ qLabel d R * (2 : ℝ) ^ (-(k : ℝ)) := by
    rintro z ⟨-, u, hu, b, hb, hub⟩
    rw [mem_singleton_iff] at hu
    subst hu
    rw [mem_closedBall_zero_iff] at hb
    rw [← hub]
    refine le_trans (le_of_eq ?_) ((HigherDimLFPP.DGZ.abs_apply_le_norm b i).trans hb)
    change |vtx k z i + b i - vtx k z i| = _
    rw [add_sub_cancel_left]
  have h3 := key x h1
  have h4 := key y h2
  have h5 : |vtx k x i - vtx k y i| ≤ 2 * (qLabel d R * (2 : ℝ) ^ (-(k : ℝ))) := by
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hL := meshL_large hd
  rw [vtx_sub_apply, abs_mul, abs_of_pos (by positivity)] at h5
  have h6 := mul_le_mul_of_nonneg_right hL (mul_nonneg hs.le (abs_nonneg ((x i : ℝ) - y i)))
  have h7 := mul_lt_mul_of_pos_left hi hs
  nlinarith

/-- Labels which are functions of the noise in disjoint regions have a finite range. -/
theorem finiteRange_reg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {E : Zd d → Set (ℝ × Space d)} {R₀ : ℝ}
    (hE : ∀ x y : Zd d, (∃ i, R₀ < |(x i : ℝ) - y i|) → Disjoint (E x) (E y)) {B : Zd d → Set Ω} (hB : ∀ z, MeasurableSet[noiseBlockSigma P S.W (E z)] (B z)) :
    FiniteRangeLabels P B R₀ := by
  have := S.isProbabilityMeasure
  intro A C hAC
  have hle : ∀ A : Set (Zd d), labelSigma B A ≤ noiseBlockSigma P S.W (⋃ z ∈ A, E z) := fun A => by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨z, hz, rfl⟩
    exact noiseBlockSigma_mono (subset_biUnion_of_mem (u := E) hz) _ (hB z)
  have hdE : Disjoint (⋃ z ∈ A, E z) (⋃ z ∈ C, E z) := by
    simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun x hx y hy => hE _ _ (hAC _ (by assumption) _ (by assumption))
  let F : Bool → Set (ℝ × Space d) := fun b => cond b (⋃ z ∈ A, E z) (⋃ z ∈ C, E z)
  have hF : Pairwise fun i j => Disjoint (F i) (F j) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hdE.symm
    · exact hdE
    · exact absurd rfl h
  have hi := (iIndep_noiseBlockSigma S.whiteNoise F hF).indep (i := true) (j := false) (by simp)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hi (hle C)) (hle A)

end AllChargeCovariance.Cer
