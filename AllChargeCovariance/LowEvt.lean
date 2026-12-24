import AllChargeCovariance.CoaLoc
import AllChargeCovariance.SkeLow
import NonposCharge.Proofs.S09Den
import NonposCharge.Proofs.S10SysF

/-!
# The event at one label

`LowAt` is (C2) of the certificate with free constants. `low_weyl`: it is stable under bounded changes of the levels and under bounded weights. `exists_event`: for the label `(z, j)` there is an event which is determined by the noise in the
label region and by the fields `H_{j-b, ·}` near the label, has probability close to `1`, and implies `Ske.LabelLower` for `M` if the coarse increment is at most `ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Low

variable {d : ℕ}

/-- (C2) for the levels `η` and the distances `I`, with the constant `c`, from the level `L` on. -/
def LowAt (ξ q c : ℝ) (L : ℕ) (η : ℕ → Space d → ℝ) (I : Space d → Space d → ℝ≥0∞) : Prop :=
  ∀ l : ℕ, L ≤ l → ∀ x ∈ annA, ∀ y ∈ annA, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) → ENNReal.ofReal (c * uFun ξ q η l x) ≤ I x y

theorem LowAt.mono {ξ q c c' : ℝ} {L L' : ℕ} {η : ℕ → Space d → ℝ} {I : Space d → Space d → ℝ≥0∞} (h : LowAt ξ q c L η I) (hc : c' ≤ c) (hL : L ≤ L') :
    LowAt ξ q c' L' η I := fun l hl x hx y hy hxy =>
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)).le)).trans (h l (hL.trans hl) x hx y hy hxy)

theorem low_weyl {ξ q c m m' : ℝ} {L : ℕ} (hξ : 0 < ξ) (hc : 0 ≤ c) {η η' : ℕ → Space d → ℝ} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {g : Space d → ℝ}
    (hgc : Continuous g) (hg : ∀ x ∈ annA, |g x| ≤ m) (hη : ∀ l : ℕ, ∀ x ∈ annA, |η' l x - η l x| ≤ m') (h : LowAt ξ q c L η (NonposCharge.intDist D annA)) :
    LowAt ξ q (c * Real.exp (-(ξ * (m + m')))) L η' (NonposCharge.intDist (weylMet D fun x => Real.exp (ξ * g x)) annA) := by
  intro l hl x hx y hy hxy
  have h1 := mul_le_intDist_weylMet hD (Sys.continuous_expf ξ hgc) (fun _ => Real.exp_pos _) (U := annA) (m := Real.exp (ξ * -m))
    (fun u hu => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hg u hu)).1 hξ.le)) x y
  refine le_trans ?_ ((mul_le_mul' le_rfl (h l hl x hx y hy hxy)).trans h1)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (ξ * η' l x) ≤ Real.exp (ξ * m') * Real.exp (ξ * η l x) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hη l x hx)).2
    nlinarith
  have h3 : Real.exp (-(ξ * (m + m'))) * Real.exp (ξ * m') = Real.exp (ξ * -m) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) := Real.rpow_pos_of_pos two_pos _
  unfold uFun
  calc _ ≤ c * Real.exp (-(ξ * (m + m'))) * ((2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) * (Real.exp (ξ * m') * Real.exp (ξ * η l x))) := by gcongr
    _ = (Real.exp (-(ξ * (m + m'))) * Real.exp (ξ * m')) * (c * ((2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) * Real.exp (ξ * η l x))) := by ring
    _ = _ := by rw [h3]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

section One
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem zoom_eq_label (S : Setup K P) (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j b₁ : ℕ) (ω : Ω) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    zoomMet ξ (κ j) (fun x => S.H 0 ((j + b₁ : ℕ) : ℝ) x ω) z j D = weylMet (labelMet ξ κ (S.levels ω) D z j) fun x => Real.exp (ξ * -labelEta (S.levels ω) z j b₁ x) := by
  have hc : Continuous fun x => S.H 0 ((j + b₁ : ℕ) : ℝ) x ω := S.continuous_H (Nat.cast_nonneg _) ω
  have hr := Nor.zoomMet_isLocallyRegular ξ (κ j) hc z j hD
  have he := Sys.continuous_labelEta S ω z j b₁
  rw [Sys.label_eq_zoom S ξ κ z j b₁ ω hD, Sys.weyl_add hr ξ he (g := fun x => -labelEta (S.levels ω) z j b₁ x) he.neg]
  simp only [add_neg_cancel]
  exact (Sys.weyl_zero hr ξ).symm

theorem star_le (S : Setup K P) {b j : ℕ} {z : Space d} {ω : Ω} {ε : ℝ} (hε : 0 ≤ ε) (h : starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal ε) {x : Space d}
    (hx : x ∈ (annA : Set (Space d))) : |S.coarseIncr b z j ω x| ≤ ε :=
  (ENNReal.ofReal_le_ofReal_iff hε).1 (((le_max_left _ _).trans (le_iSup₂ (f := fun x (_ : x ∈ cbox (0 : Space d) 17) =>
    max (ENNReal.ofReal |S.coarseIncr b z j ω x|) (ENNReal.ofReal ‖fderiv ℝ (S.coarseIncr b z j ω) x‖)) x (annA_subset hx))).trans h)

/-- The data of the event. -/
def dat (S : Setup K P) (b : ℕ) (z : Space d) (j : ℕ) (Dh : Ω → ExtMetric (Space d)) (ω : Ω) : Sys.Dat d :=
  (fun i => Cor.bfA S (Nat.sub_le j b) z (i : ℝ≥0) ω, Sys.famU (Dh ω), Sys.famU (Dh ω))

/-- The event for one label. -/
def ev (S : Setup K P) (ξ q : ℝ) (b b₁ : ℕ) (z : Space d) (j : ℕ) (Dh : Ω → ExtMetric (Space d)) (L : ℕ) (m : ℝ) : Set Ω :=
  {ω | dat S b z j Dh ω ∈ ⋂ (l : ℕ) (_ : L ≤ l), Sys.G2 ξ q L l} ∩ {ω | Cor.bfA S (Nat.sub_le j b) z (b₁ : ℝ≥0) ω ∈ Metric.closedBall 0 m}

theorem mem_ev (hd : 3 ≤ d) (S : Setup K P) (ξ q : ℝ) (b b₁ : ℕ) (z : Space d) (j : ℕ) {Dh : Ω → ExtMetric (Space d)} (hD : ∀ ω, IsLocallyRegular (Dh ω)) (L : ℕ) {m : ℝ} (hm : 0 ≤ m) (ω : Ω) :
    ω ∈ ev S ξ q b b₁ z j Dh L m ↔ LowAt ξ q (L : ℝ)⁻¹ L (fun (i : ℕ) x => Cor.bf S (j - b) j z i x ω) (NonposCharge.intDist (Dh ω) annA) ∧
      ∀ x ∈ (annA : Set (Space d)), |Cor.bf S (j - b) j z b₁ x ω| ≤ m := by
  refine and_congr ?_ (Sys.mem_ball_iff S (Nat.sub_le j b) z b₁ hm ω)
  have hu : ∀ (l : ℕ) (x : Sys.TA d), uFun ξ q (Sys.lv fun i => Cor.bfA S (Nat.sub_le j b) z (i : ℝ≥0) ω) l x = uFun ξ q (fun (i : ℕ) x => Cor.bf S (j - b) j z i x ω) l x :=
    fun l x => by rw [uFun, uFun, Sys.lv_coe]; rfl
  have ho := Sys.outD_famU (hD ω) Cor.isCompact_annA (Sys.isConnected_annA (by omega)) Sys.annA_sub_annU
  simp only [mem_ofPred_eq, mem_iInter, Sys.G2, dat, ho, hu, and_self]
  exact ⟨fun h l hl x hx y hy hxy => h l hl (⟨x, hx⟩, ⟨y, hy⟩) hxy, fun h l hl t ht => h l hl _ t.1.2 _ t.2.2 ht⟩

theorem ev_determined (S : Setup K P) (ξ q : ℝ) (b b₀ b₁ : ℕ) (z : Space d) (j : ℕ) {Dh : Ω → ExtMetric (Space d)}
    (hD : Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j)] fun ω => Sys.famU (Dh ω)) (L : ℕ) (m : ℝ) :
    DeterminedBy P (noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z) (ev S ξ q b b₁ z j Dh L m) := by
  have := S.isProbabilityMeasure
  have hcb := Nat.sub_le j b
  have hbf : ∀ i : ℕ, Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z] (Cor.bfA S hcb z (i : ℝ≥0)) := fun i =>
    (Cor.measurable_bfA S hcb z (i : ℝ≥0)).mono le_sup_right le_rfl
  have hT : Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z] (dat S b z j Dh) :=
    Measurable.prodMk (@measurable_pi_iff _ _ _ (noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z) _ _ |>.2 hbf)
      ((hD.mono le_sup_left le_rfl).prodMk (hD.mono le_sup_left le_rfl))
  have hT' : Measurable (dat S b z j Dh) := hT.mono (sup_le (wnsComplete_le _ _) (Sys.sig_le S hcb z)) le_rfl
  have hn : NullMeasurableSet (⋂ (l : ℕ) (_ : L ≤ l), Sys.G2 ξ q L l : Set (Sys.Dat d)) (P.map (dat S b z j Dh)) :=
    NullMeasurableSet.iInter fun l => Sys.null_imp _ fun _ => Sys.null_G2 ξ q L l _
  obtain ⟨G, -, hG, hGe⟩ := hn.exists_measurable_superset_ae_eq
  refine ⟨dat S b z j Dh ⁻¹' G ∩ Cor.bfA S hcb z (b₁ : ℝ≥0) ⁻¹' Metric.closedBall 0 m,
    @MeasurableSet.inter _ (noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z) _ _ (hT hG) (hbf b₁ Metric.isClosed_closedBall.measurableSet), ?_⟩
  have h1 := Measure.QuasiMeasurePreserving.preimage_ae_eq ⟨hT', Measure.AbsolutelyContinuous.rfl⟩ hGe
  exact h1.symm.inter EventuallyEq.rfl

end One

/-- The coarse increment is bounded with probability close to `1`. -/
theorem coarse_tail (K : NoiseKernel d) (b : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (j : ℕ), b ≤ j →
    P {ω | ¬ starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal M₁} ≤ ENNReal.ofReal p₀ := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_count_tail.{0} K
  have ht : Tendsto (fun v : ℝ => 2 * Real.exp (-(c * (1 / 2) ^ 2 * (2 : ℝ) ^ (2 * b)) * v ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity : 0 < c * (1 / 2) ^ 2 * (2 : ℝ) ^ (2 * b))) :
      Tendsto (fun v : ℝ => -(c * (1 / 2) ^ 2 * (2 : ℝ) ^ (2 * b)) * v ^ 2) atTop atBot)).const_mul 2
    simpa using h1
  obtain ⟨M₁, hM, hMt⟩ := ((eventually_ge_atTop (2 * C + 1)).and (ht.eventually (eventually_lt_nhds hp₀))).exists
  refine ⟨M₁, by linarith, fun {Ω _ P} S z j hj => ?_⟩
  have h1 := h b 1 j 1 le_rfl hj (fun _ => z) S M₁ (by linarith) (1 / 2) (by norm_num) (by
    have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    nlinarith)
  refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans hMt.le)))
  · have e : {i : Fin 1 | ENNReal.ofReal M₁ < starNorm (S.coarseIncr b z (j + i * 1) ω)} = univ := eq_univ_of_forall fun i => by
      have hi : (i : ℕ) = 0 := by omega
      rw [mem_ofPred_eq, hi, zero_mul, add_zero]; exact not_le.1 hω
    rw [mem_ofPred_eq, e, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  · congr 2; push_cast; ring

theorem exists_two_pow_le {C p : ℝ} (hC : 0 < C) (hp : 0 < p) : ∃ J : ℕ, ∀ L : ℕ, J ≤ L → C * (2 : ℝ) ^ (-(1 * (L : ℝ))) ≤ p := by
  obtain ⟨m, hm⟩ := Ske.exists_two_pow (div_pos hp hC)
  refine ⟨m, fun L hL => ?_⟩
  have h1 : (2 : ℝ) ^ (-(1 * (L : ℝ))) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [one_mul]; exact neg_le_neg (by exact_mod_cast hL))
  calc _ ≤ C * (p / C) := mul_le_mul_of_nonneg_left (h1.trans hm) hC.le
    _ = p := by field_simp

variable {X : Distribution d → LSCMetric (Space d)}

/-- **The event at one label.** -/
theorem exists_event (hd : 3 ≤ d) (hξ : 0 < ξ) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (hR₀ : 4096 * (d : ℝ) ≤ R₀) (hL : Coa.LabelTail K ξ X R₀) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀)
    (b : ℕ) {ε p₀ : ℝ} (hε : 0 < ε) (hp₀ : 0 < p₀) : ∃ Λ : ℕ, 1 ≤ Λ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ → ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M →
        ∀ z ∈ cbox (0 : Space d) 3, ∀ j : ℕ, 8 ≤ j → b ≤ j →
          ∃ Ev : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z) Ev ∧ P Evᶜ ≤ ENNReal.ofReal p₀ ∧
            ∀ᵐ ω ∂P, ω ∈ Ev → starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal ε → Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) Λ z j := by
  have hp3 : 0 < p₀ / 3 := by positivity
  obtain ⟨Cs, hCs, hFR⟩ := Cer.fieldReg_tail hd K hξ
  obtain ⟨C₁, hC₁, h1⟩ := hFR 1 le_rfl
  obtain ⟨C₂, hC₂, h2⟩ := hL 1 zero_le_one
  obtain ⟨M₁, hM₁, h3⟩ := coarse_tail K b hp3
  obtain ⟨J₁, hJ₁⟩ := exists_two_pow_le hC₁ hp3
  obtain ⟨J₂, hJ₂⟩ := exists_two_pow_le hC₂ hp3
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℕ, b₁ = max (max J₁ J₂) (max b₀ 1) := ⟨_, rfl⟩
  have g1 : J₁ ≤ b₁ := by omega
  have g2 : J₂ ≤ b₁ := by omega
  have g3 : b₀ ≤ b₁ := by omega
  have g4 : 1 ≤ b₁ := by omega
  have hb₁0 : (0 : ℝ) < b₁ := by exact_mod_cast g4
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = Cs * √1 * b₁ := ⟨_, rfl⟩
  have hm₀0 : 0 ≤ m₀ := by rw [hm₀]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (b₁ : ℝ)⁻¹ * Real.exp (-(ξ * (m₀ + M₁))) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (max (b₁ : ℝ) c₁⁻¹)
  have k1 : b₁ ≤ L₁ := by exact_mod_cast (le_max_left _ _).trans hL₁
  have hL₁0 : (0 : ℝ) < L₁ := by exact_mod_cast g4.trans k1
  have k2 : (L₁ : ℝ)⁻¹ ≤ c₁ := inv_le_of_inv_le₀ hc₁0 ((le_max_right _ _).trans hL₁)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = (L₁ : ℝ)⁻¹ * Real.exp (-(ξ * (m₀ + M₁ + ε + ε))) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨Λ, hΛ⟩ := exists_nat_ge (max (L₁ : ℝ) c₂⁻¹)
  have k3 : L₁ ≤ Λ := by exact_mod_cast (le_max_left _ _).trans hΛ
  have k4 : (Λ : ℝ)⁻¹ ≤ c₂ := inv_le_of_inv_le₀ hc₂0 ((le_max_right _ _).trans hΛ)
  refine ⟨Λ, g4.trans (k1.trans k3), fun {Ω _ P} S {p} hp hpR M hM z hz j hj hbj => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨Dh, hDr, hDm, hDe⟩ := Coa.exists_local hd T S hp (hR₀.trans hpR) hM hb₀ g3 hz hj
  have hbf := Cor.label_eq_bf hd S b z j (j : ℝ≥0) le_rfl
  have hm : 0 ≤ m₀ + M₁ := by positivity
  refine ⟨ev S ξ (charge K ξ) b b₁ z j Dh L₁ (m₀ + M₁), ev_determined S ξ _ b b₀ b₁ z j hDm L₁ _, ?_, ?_⟩
  · have a1 := (h1 S z j b₁ g4).trans (ENNReal.ofReal_le_ofReal (hJ₁ b₁ g1))
    have a2 := (h2 S hp hpR M hM z j b₁ hj g4).trans (ENNReal.ofReal_le_ofReal (hJ₂ b₁ g2))
    have a3 := h3 S z j hbj
    have a4 := (measure_union_le (μ := P) _ _).trans (add_le_add ((measure_union_le (μ := P) _ _).trans (add_le_add a1 a2)) a3)
    rw [← ENNReal.ofReal_add hp3.le hp3.le, ← ENNReal.ofReal_add (by positivity) hp3.le, show p₀ / 3 + p₀ / 3 + p₀ / 3 = p₀ by ring] at a4
    refine (measure_mono_ae ?_).trans a4
    filter_upwards [hDe, hbf] with ω e1 e2 hω
    by_contra hno
    rw [mem_union, mem_union, not_or, not_or] at hno
    have f1 := (not_not.1 hno.1.1 b₁ le_rfl).1
    have f2 : LowAt ξ (charge K ξ) (b₁ : ℝ)⁻¹ b₁ _ _ := not_not.1 hno.1.2
    have f3 : ∀ x ∈ (annA : Set (Space d)), |S.coarseIncr b z j ω x| ≤ M₁ := fun x hx => star_le S hM₁.le (not_not.1 hno.2) hx
    have f4 : ∀ x ∈ (annA : Set (Space d)), |labelEta (S.levels ω) z j b₁ x| ≤ m₀ := fun x hx => by rw [hm₀]; exact f1 x (annA_subset hx)
    refine hω ((mem_ev hd S ξ _ b b₁ z j hDr L₁ hm ω).2 ⟨?_, fun x hx => ?_⟩)
    · have f5 := low_weyl (η' := fun (i : ℕ) x => Cor.bf S (j - b) j z i x ω) hξ (inv_nonneg.2 hb₁0.le) (affMet_isLocallyRegular e1.1 _ _ _) (Sys.continuous_labelEta S ω z j b₁).neg
        (fun x hx => by rw [Pi.neg_apply, abs_neg]; exact f4 x hx) (fun l x hx => by rw [e2.1 l x, sub_add_cancel_left, abs_neg]; exact f3 x hx) f2
      rw [← hc₁] at f5
      have f6 := f5.mono k2 k1
      intro l hl x hx y hy hxy
      rw [← e1.2 x hx y hy, zoom_eq_label S ξ (Cer.kapX K ξ) z j b₁ ω e1.1]
      exact f6 l hl x hx y hy hxy
    · have f5 := e2.1 b₁ x
      have f6 : Cor.bf S (j - b) j z b₁ x ω = labelEta (S.levels ω) z j b₁ x - S.coarseIncr b z j ω x := by rw [f5]; ring
      rw [f6]
      exact (abs_sub _ _).trans (add_le_add (f4 x hx) (f3 x hx))
  · filter_upwards [hDe, hbf] with ω e1 e2 hω hstar
    obtain ⟨f1, f2⟩ := (mem_ev hd S ξ _ b b₁ z j hDr L₁ hm ω).1 hω
    have f3 : ∀ x ∈ (annA : Set (Space d)), |S.coarseIncr b z j ω x| ≤ ε := fun x hx => star_le S hε.le hstar hx
    have f4 : LowAt ξ (charge K ξ) (L₁ : ℝ)⁻¹ L₁ (fun (i : ℕ) x => Cor.bf S (j - b) j z i x ω)
        (NonposCharge.intDist (zoomMet ξ (Cer.kapX K ξ j) (fun u => S.H 0 ((j + b₁ : ℕ) : ℝ) u ω) z j (M ω)) annA) := fun l hl x hx y hy hxy => by
      rw [e1.2 x hx y hy]; exact f1 l hl x hx y hy hxy
    have hc : Continuous fun x => S.H 0 ((j + b₁ : ℕ) : ℝ) x ω := S.continuous_H (Nat.cast_nonneg _) ω
    have f5 := low_weyl (η' := labelEta (S.levels ω) z j) hξ (inv_nonneg.2 hL₁0.le) (Nor.zoomMet_isLocallyRegular ξ (Cer.kapX K ξ j) hc z j e1.1) (Sys.continuous_labelEta S ω z j b₁)
      (m := m₀ + M₁ + ε) (fun x hx => by rw [e2.1 b₁ x]; exact (abs_add_le _ _).trans (add_le_add (f2 x hx) (f3 x hx)))
      (fun l x hx => by rw [e2.1 l x, add_sub_cancel_left]; exact f3 x hx) f4
    rw [← hc₂, ← Sys.label_eq_zoom S ξ (Cer.kapX K ξ) z j b₁ ω e1.1] at f5
    exact f5.mono k4 k3

end AllChargeCovariance.Low
