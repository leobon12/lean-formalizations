import AllChargeCovariance.SkeDefs
import NonposCharge.Proofs.S11FinD
import NonposCharge.Proofs.S11Dsc
import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S10Sav
import NonposCharge.Proofs.S08OccSca
import NonposCharge.Proofs.S09ApxTail
import NonposCharge.Proofs.S15Sep
import NonposCharge.Checks.S09

/-!
# The crude lower bound `low` from the certificates

`low_of_cert`: if at most half of the labels of every late window are certified and `|f_i| ≤ Cs·i` on compact sets for large `i`, then both metrics are at least `2^{-C k}` at distance `2^{2-k}`, with `C`
depending only on `ξ`, `q`, `Cs`.
`ae_fieldLow`: the bound for the fields `H_{0,i}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt isOpen_obox obox_subset_cbox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Ske

variable {d : ℕ}

theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- The cost of an arm at a certified label, in the unit of the label. -/
def armC (ξ q : ℝ) (L : ℕ) : ℝ := (L : ℝ)⁻¹ * ((2 : ℝ) ^ (-(ξ * q + 1 / 40) * ((L + 2 : ℕ) : ℝ)) * Real.exp (ξ * -(L * ((L + 2 : ℕ) : ℝ))))

theorem armC_pos (ξ q : ℝ) {L : ℕ} (hL : 1 ≤ L) : 0 < armC ξ q L := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  unfold armC; positivity

theorem shell_sub : shell d 2 8 ⊆ annA := fun _ hx =>
  ⟨cbox_mono 0 (by norm_num) hx.1, fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

/-- One label. -/
theorem label_escape (hd : 0 < d) {ξ q : ℝ} (hξ : 0 < ξ) {L : ℕ} (hL : 1 ≤ L) {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {z : Space d} {j : ℕ}
    (hb : ∀ x ∈ annA, |labelEta f z j (L + 2) x| ≤ L * ((L + 2 : ℕ) : ℝ)) (hl : LabelLower ξ q κ f D L z j) {x y : Space d} (hx : x ∈ cbox z (2 * (2 : ℝ) ^ (-(j : ℝ))))
    (hy : y ∉ obox z (8 * (2 : ℝ) ^ (-(j : ℝ)))) : ENNReal.ofReal (unitAt ξ κ f z j * armC ξ q L) ≤ D (x, y) := by
  by_contra hlt
  obtain ⟨P, a, b, hP, hPa, hPb, hlen⟩ := exists_isCurve_len_lt hD.isLength (not_le.1 hlt)
  obtain ⟨a', b', -, hA, hA2⟩ := exists_shellArm hD hP (hlen.trans ENNReal.ofReal_lt_top).ne (unitAt ξ κ f z j)⁻¹ (twoPow (-(j : ℝ))) z
    ⟨a, ⟨le_rfl, hP.1⟩, hPa ▸ hx⟩ ⟨b, ⟨hP.1, le_rfl⟩, hPb ▸ hy⟩
  obtain ⟨t₁, ht₁, h₁⟩ := hA.lo
  obtain ⟨t₂, ht₂, h₂⟩ := hA.hi
  have m₁ := shell_sub (hA.maps ht₁)
  have m₂ := shell_sub (hA.maps ht₂)
  have hsm : (2 : ℝ) ^ (2 - ((L + 2 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by push_cast; linarith)
  have hfar := Dsc.supD_far hd (x := ((affE (twoPow (-(j : ℝ))) z).symm ∘ P) t₁) (y := ((affE (twoPow (-(j : ℝ))) z).symm ∘ P) t₂) one_pos (by
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
  have k1 := hl (L + 2) (by omega) _ m₁ _ m₂ fun hn => hfar fun i => (hn i).trans_le hsm
  have k2 := Bind.intDist_le_len_sub hA.curve (hA.maps.mono_right shell_sub) ht₁ ht₂
  have k3 : ENNReal.ofReal (armC ξ q L) ≤ ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (labelEta f z j) (L + 2) (((affE (twoPow (-(j : ℝ))) z).symm ∘ P) t₁)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (hb _ m₁)).1
    unfold armC uFun
    gcongr
  have k4 := (k3.trans k1).trans (k2.trans hA2)
  have k5 : lenMeasure D P hP (hlen.trans ENNReal.ofReal_lt_top).ne (cbox z (8 * (twoPow (-(j : ℝ)) : ℝ)) \ obox z (2 * (twoPow (-(j : ℝ)) : ℝ))) ≤ D.len P a b :=
    (measure_mono (subset_univ _)).trans (lenMeasure_univ hD _ _).le
  have hu : 0 < (unitAt ξ κ f z j : ℝ) := (unitAt ξ κ f z j).2
  have k6 := (k4.trans (mul_le_mul' le_rfl k5)).trans_lt ((ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (unitAt ξ κ f z j)⁻¹.2).ne' ENNReal.ofReal_ne_top).2 hlen)
  rw [← ENNReal.ofReal_mul (unitAt ξ κ f z j)⁻¹.2.le] at k6
  refine lt_irrefl _ (k6.trans_eq (congrArg _ ?_))
  change (unitAt ξ κ f z j : ℝ)⁻¹ * _ = _
  rw [inv_mul_cancel_left₀ hu.ne']

/-- `|f_i| ≤ C i` on compact sets for large `i`. -/
def FieldLow (Cs : ℝ) (f : ℕ → Space d → ℝ) : Prop := ∀ V : Set (Space d), IsCompact V → ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∀ x ∈ V, |f i x| ≤ Cs * i

/-- A label with property `G` in the window `[J, 2J]` if at most `J/2` labels violate it. -/
theorem exists_good {J : ℕ} {θ : ℝ} (hθ : θ ≤ 1) {G : ℕ → Prop} (h : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ G j} : ℝ) ≤ θ * J) : ∃ j, J ≤ j ∧ j ≤ 2 * J ∧ G j := by
  by_contra hno
  push Not at hno
  have h1 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ G j} = Icc J (2 * J) := by
    ext j; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hno j h.1 h.2⟩⟩
  have h2 : (Icc J (2 * J)).ncard = J + 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [h1, h2] at h
  push_cast at h
  nlinarith [Nat.cast_nonneg (α := ℝ) J]

/-- The exponent in `low`. -/
def lowC (ξ q Cs : ℝ) : ℝ := 3 * (|ξ * q| + 2 * ξ * Cs) + 1

theorem lowC_pos {ξ q Cs : ℝ} (hξ : 0 < ξ) (hCs : 0 < Cs) : 0 < lowC ξ q Cs := by unfold lowC; positivity

/-- The unit of a label, with `κ_j = 2^{(1-ξq)j}`. -/
theorem unitAt_ge {ξ q Cs : ℝ} (hξ : 0 < ξ) {κ : ℕ → PosReal} (hκ : ∀ j, κ j = twoPow ((1 - ξ * q) * j)) {f : ℕ → Space d → ℝ} {z : Space d} {j : ℕ} (hf : |f j z| ≤ Cs * j) :
    (2 : ℝ) ^ (-((|ξ * q| + 2 * ξ * Cs) * j)) ≤ unitAt ξ κ f z j := by
  have hu : (unitAt ξ κ f z j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((1 - ξ * q) * j) * Real.exp (ξ * f j z) := by rw [unitAt, hκ]; rfl
  have hlog := Real.log_two_gt_d9
  have h1 : (2 : ℝ) ^ (-(2 * ξ * Cs * j)) ≤ Real.exp (ξ * f j z) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have h2 : ξ * (-(Cs * j)) ≤ ξ * f j z := mul_le_mul_of_nonneg_left (abs_le.1 hf).1 hξ.le
    have h3 : 0 ≤ ξ * (Cs * j) := mul_nonneg hξ.le ((abs_nonneg _).trans hf)
    nlinarith
  rw [hu, ← Real.rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (tpos _).le)
  rw [← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have := mul_le_mul_of_nonneg_right (le_abs_self (ξ * q)) (Nat.cast_nonneg (α := ℝ) j)
  linarith

/-- The position of a label at `x` in relation to a point `y` at distance `2^{2-k}`. -/
theorem near_label {x y : Space d} {j k : ℕ} (hj : k + 2 ≤ j) (hy : y ∉ obox x ((2 : ℝ) ^ (2 - (k : ℝ)))) :
    x ∈ cbox (centerAt (j : ℤ) x) (2 * (2 : ℝ) ^ (-(j : ℝ))) ∧ y ∉ obox (centerAt (j : ℤ) x) (8 * (2 : ℝ) ^ (-(j : ℝ))) := by
  have hr0 := tpos (-(j : ℝ))
  have hzx : ∀ i, |x i - centerAt (j : ℤ) x i| ≤ 1 / 1024 * (2 : ℝ) ^ (-(j : ℝ)) := centerAt_near' j x
  have hsc : 16 * (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (2 - (k : ℝ)) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((k + 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at this; linarith
  refine ⟨fun i => (hzx i).trans (by linarith), fun hn => hy fun i => ?_⟩
  have h1 := hn i; have h2 := hzx i; have h3 := abs_sub_le (y i) (centerAt (j : ℤ) x i) (x i)
  rw [abs_sub_comm (centerAt (j : ℤ) x i) (x i)] at h3
  exact (h3.trans_lt (add_lt_add_of_lt_of_le h1 h2)).trans_le (by linarith)

theorem center_box {x : Space d} {R : ℝ} (hx : x ∈ cbox (0 : Space d) R) (j : ℕ) : centerAt (j : ℤ) x ∈ cbox (0 : Space d) (R + 1) := fun i => by
  have hr1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  have h1 := hx i; have h2 := centerAt_near' j x i; have h3 := abs_sub_le (centerAt (j : ℤ) x i) (x i) ((0 : Space d) i)
  rw [abs_sub_comm (centerAt (j : ℤ) x i) (x i)] at h3
  exact (h3.trans (add_le_add h2 h1)).trans (by linarith)

theorem low_num {ξ q Cs : ℝ} (hξ : 0 < ξ) (hCs : 0 < Cs) {u a : ℝ} {j k m : ℕ} (hjk : j ≤ 3 * k) (hmk : m ≤ k) (hu : (2 : ℝ) ^ (-((|ξ * q| + 2 * ξ * Cs) * j)) ≤ u)
    (hu0 : 0 ≤ u) (ha : (2 : ℝ) ^ (-(m : ℝ)) ≤ a) : (2 : ℝ) ^ (-(lowC ξ q Cs * k)) ≤ u * a := by
  refine le_trans ?_ (mul_le_mul hu ha (tpos _).le hu0)
  rw [← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : (j : ℝ) ≤ 3 * k := by exact_mod_cast hjk
  have h2 : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have h3 : 0 ≤ |ξ * q| + 2 * ξ * Cs := by positivity
  have := mul_le_mul_of_nonneg_left h1 h3
  unfold lowC; linarith

theorem exists_two_pow {a : ℝ} (ha : 0 < a) : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℝ)) ≤ a := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨m, le_trans (le_of_eq ?_) hm.le⟩
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]

theorem exists_box {V : Set (Space d)} (hV : IsCompact V) : ∃ R : ℕ, V ⊆ cbox 0 R := by
  obtain ⟨r, hr⟩ := hV.isBounded.exists_norm_le
  refine ⟨⌈r⌉₊, fun x hx i => ?_⟩
  simpa using ((PiLp.norm_apply_le x i).trans (hr x hx)).trans (Nat.le_ceil r)

theorem low_of_cert (hd : 0 < d) {ξ q : ℝ} (hξ : 0 < ξ) {L : ℕ} (hL : 1 ≤ L) {Cs : ℝ} (hCs : 0 < Cs) {κ : ℕ → PosReal} (hκ : ∀ j, κ j = twoPow ((1 - ξ * q) * j)) {f : ℕ → Space d → ℝ}
    {D D₁ D₂ : ExtMetric (Space d)} (hDD : D = D₁ ∨ D = D₂) (hD : IsLocallyRegular D) (hf : FieldLow Cs f) {θ : ℝ} (hθ : θ ≤ 1)
    (hcert : ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) J, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ f D₁ D₂ L ⊤ (centerAt j x) j} : ℝ) ≤ θ * J)
    (V : Set (Space d)) (hV : IsCompact V) : ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x ∈ V, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
      ENNReal.ofReal ((2 : ℝ) ^ (-(lowC ξ q Cs * l))) ≤ D (x, y) := by
  obtain ⟨R, hR⟩ := exists_box hV
  obtain ⟨i₀, hi₀⟩ := hf (cbox 0 (R + 1)) (HigherDimLFPP.Osc.isCompact_box _ _)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hcert
  obtain ⟨m, hm⟩ := exists_two_pow (armC_pos ξ q hL)
  refine ⟨i₀ + J₀ + R + m + 4, fun k hk x hx y hy => ?_⟩
  have hRk : (R : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show R ≤ k + 2 by omega)
  obtain ⟨j, hj1, hj2, hj⟩ := exists_good hθ (hJ₀ (k + 2) (by omega) x (cbox_mono 0 hRk (hR hx)))
  obtain ⟨hx2, hy2⟩ := near_label hj1 hy
  have hlow : LabelLower ξ q κ f D L (centerAt (j : ℤ) x) j := fun l hl u hu v hv huv => by
    refine hj.lower l hl le_top (labelMet ξ κ f D (centerAt (j : ℤ) x) j) ?_ u hu v hv huv
    rcases hDD with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hlab := label_escape hd hξ hL hD (hj.bound (L + 2) (by omega)) hlow hx2 hy2
  exact (ENNReal.ofReal_le_ofReal (low_num hξ hCs (by omega) (by omega) (unitAt_ge hξ hκ (hi₀ j (by omega) _ (center_box (hR hx) j))) (unitAt ξ κ f _ j).2.le hm)).trans hlab

/-! ### The fields -/

variable [NeZero d]

/-- One constant for all setups. -/
theorem ae_fieldLow (K : NoiseKernel d) : ∃ Cs : ℝ, 0 < Cs ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, FieldLow Cs (S.levels ω) := by
  obtain ⟨C, hC, h⟩ := Apx.sup_tail K
  refine ⟨C, hC, fun {Ω _ P} S => ?_⟩
  have h1 : ∀ S' : Setup K P, ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ i : ℕ, m ≤ i → ∀ x ∈ cbox (0 : Space d) 18, |S'.H 0 i x ω| ≤ C * i := fun S' => by
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun m : ℕ => ENNReal.ofReal (4 * (2 : ℝ) ^ (-(1 * ((m + 1 : ℕ) : ℝ))))) ?_ fun m => ?_) bot_le
    · have t1 : Tendsto (fun m : ℕ => 4 * ((1 / 2 : ℝ) ^ (m + 1))) atTop (𝓝 (4 * 0)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 4
      rw [mul_zero] at t1
      have t2 := ENNReal.tendsto_ofReal t1
      rw [ENNReal.ofReal_zero] at t2
      refine t2.congr fun m => ?_
      rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    · refine (measure_mono ?_).trans (h 1 le_rfl S' (m + 1) (by omega))
      intro ω (hω : ¬ ∃ _, _) (hn : ∀ _, _)
      exact hω ⟨m + 1, fun i hi x hx => by simpa using hn i hi x hx⟩
  have h2 : ∀ᵐ ω ∂P, ∀ v : Fin d → ℤ, ∃ m : ℕ, ∀ i : ℕ, m ≤ i → ∀ x ∈ cbox (WithLp.toLp 2 fun a => (v a : ℝ) : Space d) 18, |S.H 0 i x ω| ≤ C * i := by
    refine ae_all_iff.2 fun v => ?_
    obtain ⟨S', -, hS'⟩ := Occ.exists_scaled S 0 (WithLp.toLp 2 fun a => (v a : ℝ))
    filter_upwards [h1 S', ae_all_iff.2 fun i : ℕ => hS' 0 i i.cast_nonneg] with ω ⟨m, hm⟩ h4
    refine ⟨m, fun i hi x hx => ?_⟩
    have h5 := h4 i (x - WithLp.toLp 2 fun a => (v a : ℝ))
    have h6 : Occ.aff (WithLp.toLp 2 fun a => (v a : ℝ) : Space d) ((2 : ℝ) ^ (-((0 : ℕ) : ℝ))) (x - WithLp.toLp 2 fun a => (v a : ℝ)) = x := by simp [Occ.aff]
    rw [h6] at h5
    simp only [CharP.cast_eq_zero, zero_add] at h5
    rw [h5]
    exact hm i hi _ fun a => by simpa using hx a
  filter_upwards [h2] with ω hω V hV
  refine hV.induction_on (p := fun V => ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∀ x ∈ V, |S.levels ω i x| ≤ C * i) ⟨0, fun _ _ _ hx => absurd hx (notMem_empty _)⟩
    (fun s t hst ⟨m, hm⟩ => ⟨m, fun i hi x hx => hm i hi x (hst hx)⟩) (fun s t ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, fun i hi x hx => hx.elim (hm i ((le_max_left _ _).trans hi) x) (hn i ((le_max_right _ _).trans hi) x)⟩)
    fun x _ => ?_
  obtain ⟨m, hm⟩ := hω fun a => ⌊x a⌋
  refine ⟨obox x 1, mem_nhdsWithin_of_mem_nhds ((isOpen_obox _ _).mem_nhds fun i => by simp), m, fun i hi y hy => hm i hi y fun a => ?_⟩
  have e1 := hy a
  have e2 : |x a - ⌊x a⌋| ≤ 1 := by rw [abs_of_nonneg (by linarith [Int.floor_le (x a)])]; linarith [Int.lt_floor_add_one (x a)]
  have e3 := abs_sub_le (y a) (x a) (⌊x a⌋ : ℝ)
  change |y a - (⌊x a⌋ : ℝ)| ≤ 18
  linarith

end AllChargeCovariance.Ske
