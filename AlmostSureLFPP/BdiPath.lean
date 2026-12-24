import AlmostSureLFPP.BdiTight
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.NzrMetric
import StrongConfluence.NrmCubes
import NonposCharge.Proofs.S16EscFld

/-!
# B3b, part 3: path metrics of a bounded field in the first shell (deterministic)

`|ψ φ| ≤ B` on `Q_3(0)`.
* `K0 d`: the closed shell and the solid boxes, a compact subset of the buffer.
* `exists_upper`: any two points of `K0 d` have distance `≤ U` in the buffer, `U` depends on `B` only.
* `arm_lower`: every arm has length `≥ e^{-B}`.
* `half_T`: the half package of the path metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open NonposCharge.Proofs (supD)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bdi
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Euclidean connection in a connected open set, with a bound -/

/-- the path distance of the zero field in `U` -/
abbrev W0 (ψ : ℝ) (U : Set (Space d)) (x y : Space d) : ℝ≥0∞ := weightedDistanceIn ψ (fun _ => 0) U x y

theorem W0_convex (ψ : ℝ) {U V : Set (Space d)} (hV : Convex ℝ V) (h : V ⊆ U) {x y : Space d} (hx : x ∈ V) (hy : y ∈ V) : W0 ψ U x y ≤ ENNReal.ofReal ‖x - y‖ := by
  refine (weightedDistanceIn_anti ψ _ h x y).trans ?_
  rw [weightedDistanceIn_eq_ofReal ψ continuous_const (HigherDimLFPP.PcwJoined.of_convex hV hx hy)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex (ξ := ψ) (φ := fun _ : Space d => (0 : ℝ)) continuous_const hV hx hy (M := 0) (fun z _ => by simp)
  rw [Real.exp_zero, one_mul] at h1
  first | exact h1 | (rw [norm_sub_rev]; exact h1)

theorem W0_near (ψ : ℝ) {U : Set (Space d)} (hU : IsOpen U) {x : Space d} (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, W0 ψ U x y ≤ 1 := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
  filter_upwards [Metric.ball_mem_nhds x (lt_min hr one_pos)] with y hy
  refine (W0_convex ψ (convex_ball x r) h (Metric.mem_ball_self hr) (Metric.ball_subset_ball (min_le_left _ _) hy)).trans ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_sub_rev, ← dist_eq_norm]
  exact ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _)).le

theorem W0_bdd (ψ : ℝ) {U K : Set (Space d)} (hU : IsOpen U) (hc : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ L : ℝ, ∀ x ∈ K, ∀ y ∈ K, W0 ψ U x y ≤ ENNReal.ofReal L := by
  have tri : ∀ x y z : Space d, W0 ψ U x z ≤ W0 ψ U x y + W0 ψ U y z := weightedDistanceIn_triangle ψ continuous_const U
  have com : ∀ x y : Space d, W0 ψ U x y = W0 ψ U y x := weightedDistanceIn_comm ψ continuous_const U
  have fin : ∀ x ∈ U, ∀ y ∈ U, W0 ψ U x y < ∞ := fun x hx y hy => by
    refine hc.induction₂ (fun x y => W0 ψ U x y < ∞) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => (tri x y z).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)) (fun x y _ _ h => com x y ▸ h) hx hy
    exact mem_nhdsWithin_of_mem_nhds ((W0_near ψ hU hx).mono fun y h => h.trans_lt ENNReal.one_lt_top)
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ K, W0 ψ U x₀ y ≤ ENNReal.ofReal L := by
    refine hK.induction_on (p := fun s => ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ s, W0 ψ U x₀ y ≤ ENNReal.ofReal L) ⟨0, le_rfl, fun y hy => hy.elim⟩ (fun s t hst ⟨L, h0, h⟩ => ⟨L, h0, fun y hy => h y (hst hy)⟩) ?_ ?_
    · rintro s t ⟨L, h0, h⟩ ⟨L', h0', h'⟩
      refine ⟨max L L', h0.trans (le_max_left _ _), fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact (h y hy).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact (h' y hy).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · intro x hx
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (W0_near ψ hU (hKU hx)), (W0 ψ U x₀ x).toReal + 1, by positivity, fun y hy => (tri x₀ x y).trans ?_⟩
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal (fin _ (hKU hx₀) _ (hKU hx)).ne, ENNReal.ofReal_one]
      exact add_le_add_right hy _
  refine ⟨L + L, fun x hx y hy => (tri x x₀ y).trans ?_⟩
  rw [ENNReal.ofReal_add hL0 hL0, com x x₀]
  exact add_le_add (hL x hx) (hL y hy)

/-- The path metric of a bounded field against the zero field. -/
theorem intDist_T_le {ψ B : ℝ} {φ : C(Space d, ℝ)} {U : Set (Space d)} (h : ∀ x ∈ U, |ψ * φ x| ≤ B) (x y : Space d) : intDist (pathMet ψ φ) U x y ≤ ENNReal.ofReal (Real.exp B) * W0 ψ U x y :=
  (NonposCharge.Proofs.S16Esc.intDist_pathMet_le ψ φ U x y).trans (Nzr.weightedDistanceIn_le_mul (fun z hz => by simpa using (abs_le.1 (h z hz)).2) x y)

/-! ### Geometry of the first shell -/

theorem mem_shl_iff {x : Space d} : x ∈ shl 0 1 ↔ 1 ≤ supD 0 x ∧ supD 0 x ≤ 2 := by
  rw [Skel.shl, Set.mem_sdiff, ← NonposCharge.Proofs.supD_lt_iff one_pos, ← NonposCharge.Proofs.supD_le_iff (by norm_num), not_lt, mul_one]
  exact and_comm

theorem mem_buf_iff {x : Space d} : x ∈ buf 0 1 ↔ 3 / 4 < supD 0 x ∧ supD 0 x < 9 / 4 := by
  rw [buf, Set.mem_sdiff, ← NonposCharge.Proofs.supD_lt_iff (by norm_num), ← NonposCharge.Proofs.supD_le_iff (by norm_num), not_le, mul_one, mul_one]
  exact and_comm

theorem buf_eq : (buf 0 1 : Set (Space d)) = StrongConfluence.Nrm.shl 0 1 (3 / 4) (9 / 4) := by
  rw [buf, StrongConfluence.Nrm.shl, one_mul, one_mul, mul_one, mul_one]

theorem mem_lsph_iff {x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ lsph (0 : Space d) r ↔ supD 0 x = r := StrongConfluence.Nrm.mem_lsph hr

theorem isOpen_buf0 : IsOpen (buf 0 1 : Set (Space d)) := by rw [buf_eq]; exact StrongConfluence.Nrm.isOpen_shl _ _ _ _

theorem isCompact_shl0 : IsCompact (shl 0 1 : Set (Space d)) := by
  have : (shl 0 1 : Set (Space d)) = StrongConfluence.Nrm.cshl 0 1 1 2 := by rw [Skel.shl, StrongConfluence.Nrm.cshl, one_mul, one_mul, mul_one]
  rw [this]; exact StrongConfluence.Nrm.isCompact_cshl _ _ _ _

theorem shl_sub_buf : (shl 0 1 : Set (Space d)) ⊆ buf 0 1 := fun x hx => by
  have := (mem_shl_iff).1 hx
  exact mem_buf_iff.2 ⟨by linarith, by linarith⟩

theorem finite_solidCtr (d : ℕ) : (solidCtr d).Finite := by
  have h1 : (Set.pi univ fun _ : Fin d => Icc (-36 : ℤ) 36).Finite := Set.Finite.pi fun _ => finite_Icc _ _
  refine (h1.image fun k : Fin d → ℤ => (WithLp.toLp 2 fun i => (k i : ℝ) / 16 : Space d)).subset ?_
  rintro w ⟨⟨k, hk⟩, hw⟩
  refine ⟨k, fun i _ => ?_, by ext i; exact (hk i).symm⟩
  have h2 : w ∈ cbox w (1 / 16) := fun i => by simp
  have h3 : supD 0 w ≤ 9 / 4 := (mem_buf_iff.1 (hw h2)).2.le
  have h4 := (NonposCharge.Proofs.supD_le_iff (by norm_num)).1 h3 i
  rw [PiLp.zero_apply, sub_zero, hk i, abs_le] at h4
  constructor
  · have : (-36 : ℝ) ≤ k i := by linarith [h4.1]
    exact_mod_cast this
  · have : (k i : ℝ) ≤ 36 := by linarith [h4.2]
    exact_mod_cast this

/-- the closed shell and the solid boxes -/
def K0 (d : ℕ) : Set (Space d) := shl 0 1 ∪ ⋃ w ∈ solidCtr d, cbox w (1 / 16)

theorem isCompact_K0 : IsCompact (K0 d) := isCompact_shl0.union ((finite_solidCtr d).isCompact_biUnion fun w _ => isCompact_cbox w _)

theorem K0_sub : K0 d ⊆ buf 0 1 := union_subset (shl_sub_buf) (iUnion₂_subset fun _ hw => hw.2)

theorem buf_sub_cbox : (buf 0 1 : Set (Space d)) ⊆ cbox 0 3 := fun x hx =>
  (NonposCharge.Proofs.supD_le_iff (by norm_num)).1 ((mem_buf_iff.1 hx).2.le.trans (by norm_num))

/-! ### Upper bounds -/

/-- distances in the buffer between points of `K0` -/
theorem exists_upper (hd : 2 ≤ d) (ψ : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (B : ℝ) (φ : C(Space d, ℝ)), (∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) → ∀ x ∈ K0 d, ∀ y ∈ K0 d, intDist (pathMet ψ φ) (buf 0 1) x y ≤ ENNReal.ofReal (Real.exp B * L) := by
  have hc : IsPreconnected (buf 0 1 : Set (Space d)) := by rw [buf_eq]; exact (StrongConfluence.Nrm.isConnected_shl hd 0 one_pos (by norm_num) (by norm_num)).isPreconnected
  obtain ⟨L, hL⟩ := W0_bdd ψ isOpen_buf0 hc isCompact_K0 K0_sub
  refine ⟨max L 0, le_max_right _ _, fun B φ h x hx y hy => (intDist_T_le (fun z hz => h z (buf_sub_cbox hz)) x y).trans ?_⟩
  rw [ENNReal.ofReal_mul (Real.exp_pos B).le]
  exact mul_le_mul' le_rfl ((hL x hx y hy).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

theorem intSetDist_le_of {F : ExtMetric (Space d)} {V A B : Set (Space d)} {x y : Space d} (hx : x ∈ A) (hy : y ∈ B) : intSetDist F V A B ≤ intDist F V x y := iInf₂_le_of_le x hx (iInf₂_le y hy)

/-- the vector with all coordinates one -/
def one1 (d : ℕ) : Space d := WithLp.toLp 2 fun _ => 1

theorem supD_one1 (hd : 0 < d) (t : ℝ) : supD 0 (t • one1 d) = |t| := by
  have h1 : supD 0 (one1 d) = 1 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    simp [supD, one1]
  rw [NonposCharge.Proofs.supD_smul, h1, mul_one]

theorem cross_upper_T (hd : 0 < d) {ψ B : ℝ} {φ : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) : intSetDist (pathMet ψ φ) (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal (Real.exp B * ‖one1 d‖) := by
  set V : Set (Space d) := (fun t : ℝ => t • one1 d) '' Icc 1 2
  have hV : Convex ℝ V := (convex_Icc (1 : ℝ) 2).is_linear_image (IsLinearMap.isLinearMap_smul' _)
  have hVs : V ⊆ shl 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    refine (mem_shl_iff).2 ?_
    rw [supD_one1 hd, abs_of_pos (by linarith [ht.1])]; exact ht
  have h1 : (1 : ℝ) • one1 d ∈ lsph (0 : Space d) 1 := (mem_lsph_iff one_pos).2 (by rw [supD_one1 hd, abs_one])
  have h2 : (2 : ℝ) • one1 d ∈ lsph (0 : Space d) 2 := (mem_lsph_iff two_pos).2 (by rw [supD_one1 hd]; norm_num)
  refine (intSetDist_le_of h1 h2).trans ((intDist_T_le (fun z hz => h z (buf_sub_cbox (shl_sub_buf hz))) _ _).trans ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos B).le]
  refine mul_le_mul' le_rfl ((W0_convex ψ hV hVs ⟨1, by norm_num, rfl⟩ ⟨2, by norm_num, rfl⟩).trans (le_of_eq ?_))
  rw [← sub_smul, norm_smul]; norm_num

/-! ### Lower bounds -/

theorem len_lower (hd : 0 < d) {ψ B : ℝ} {φ : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) {P : ℝ → Space d} {a b : ℝ} (hP : (pathMet ψ φ).IsCurve P a b) (hm : MapsTo P (Icc a b) (shl 0 1))
    (h1 : P a ∈ lsph (0 : Space d) 1) (h2 : P b ∈ lsph (0 : Space d) 2) : ENNReal.ofReal (Real.exp (-B)) ≤ (pathMet ψ φ).len P a b := by
  obtain ⟨hab, hc⟩ := (NonposCharge.Proofs.pathMet_isCurve_iff ψ φ P a b).1 hP
  rw [NonposCharge.Proofs.pathMet_len ψ φ hc]
  refine le_trans ?_ (HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength (m := Real.exp (-B)) hab fun s hs => ?_)
  · refine le_mul_of_one_le_right zero_le ?_
    have h3 : edist (P b) (P a) ≤ LQGMetric.MetricGeometry.curveLength P a b := eVariationOn.edist_le _ (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
    refine le_trans ?_ h3
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : P a ∈ cbox (P b) (dist (P b) (P a)) := fun i => by
      have := PiLp.norm_apply_le (P a - P b) i
      rwa [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm, dist_comm] at this
    have h5 := NonposCharge.Proofs.supD_lip hd 0 _ _ _ h4
    rw [(mem_lsph_iff one_pos).1 h1, (mem_lsph_iff two_pos).1 h2] at h5
    norm_num at h5 ⊢; exact h5
  · exact Real.exp_le_exp.2 (abs_le.1 (h _ (buf_sub_cbox (shl_sub_buf (hm hs))))).1

theorem arm_lower (hd : 0 < d) {ψ B : ℝ} {φ : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) {P : ℝ → Space d} {a b : ℝ} (hP : IsArm (pathMet ψ φ) 0 1 P a b) : ENNReal.ofReal (Real.exp (-B)) ≤ (pathMet ψ φ).len P a b :=
  len_lower hd h hP.curve hP.mapsTo hP.left (by have := hP.right; rwa [mul_one] at this)

theorem cross_lower_T (hd : 0 < d) {ψ B : ℝ} {φ : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) : ENNReal.ofReal (Real.exp (-B)) ≤ intSetDist (pathMet ψ φ) (shl 0 1) (lsph 0 1) (lsph 0 2) :=
  le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_of_forall_gt fun c hc => by
    obtain ⟨Q, s, t, hQ, rfl, rfl, hV, hl⟩ := Jon.exists_curve hc
    exact (len_lower hd h hQ (fun u hu => hV (mem_image_of_mem Q hu)) hx hy).trans_lt hl

/-! ### The half package of the path metric, and contact with other arms -/

theorem arm_mem_K0 {F : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : IsArm F 0 1 P a b) : P a ∈ tr P a b ∧ P a ∈ K0 d :=
  ⟨mem_image_of_mem P (left_mem_Icc.2 hP.curve.1), Or.inl (hP.mapsTo (left_mem_Icc.2 hP.curve.1))⟩

theorem le_mul_of_len {U m Λ : ℝ} (hm : 0 < m) (h0 : 0 ≤ U) (h : U / m ≤ Λ) {l : ℝ≥0∞} (hl : ENNReal.ofReal m ≤ l) : ENNReal.ofReal U ≤ ENNReal.ofReal Λ * l := by
  refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal h) hl)
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm.ne']

/-- **The path metric of a bounded field has the half package**, and its arms are near every arm of every other metric. -/
theorem half_T (hd : 2 ≤ d) (ψ B : ℝ) : ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ φ : C(Space d, ℝ), (∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) → ∀ Λ, Λ₀ ≤ Λ →
    Half (pathMet ψ φ) Λ ∧ ∀ (D : ExtMetric (Space d)) (ρ : ℝ), 0 ≤ ρ → MixedContact D (pathMet ψ φ) 1 0 1 Λ ρ := by
  have hd0 : 0 < d := by omega
  obtain ⟨L, hL0, hL⟩ := exists_upper hd ψ
  set U := Real.exp B * (L + ‖one1 d‖)
  have hU : 0 ≤ U := by positivity
  have hU1 : Real.exp B * L ≤ U := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_pos B).le
  have hU2 : Real.exp B * ‖one1 d‖ ≤ U := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL0) (Real.exp_pos B).le
  have hm := Real.exp_pos (-B)
  refine ⟨max 1 (max U (max (U / Real.exp (-B)) (Real.exp B))), le_max_left _ _, fun φ h Λ hΛ => ?_⟩
  obtain ⟨g1, hΛ⟩ := max_le_iff.1 hΛ
  obtain ⟨g2, hΛ⟩ := max_le_iff.1 hΛ
  obtain ⟨g3, g4⟩ := max_le_iff.1 hΛ
  have key : ∀ x ∈ K0 d, ∀ y ∈ K0 d, intDist (pathMet ψ φ) (buf 0 1) x y ≤ ENNReal.ofReal U := fun x hx y hy => (hL B φ h x hx y hy).trans (ENNReal.ofReal_le_ofReal hU1)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (cross_lower_T hd0 h)
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos B) g4
  · exact (cross_upper_T hd0 h).trans (ENNReal.ofReal_le_ofReal (hU2.trans g2))
  · intro w hw w' hw'
    have hs : ∀ w : Space d, w ∈ cbox w (1 / 16) := fun w i => by simp
    exact (intSetDist_le_of (hs w) (hs w')).trans ((key w (Or.inr (mem_biUnion hw (hs w))) w' (Or.inr (mem_biUnion hw' (hs w')))).trans (ENNReal.ofReal_le_ofReal g2))
  · intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
    refine (intSetDist_le_of (arm_mem_K0 h₁).1 (arm_mem_K0 h₂).1).trans ((key _ (arm_mem_K0 h₁).2 _ (arm_mem_K0 h₂).2).trans ?_)
    exact (le_mul_of_len hm hU g3 (arm_lower hd0 h h₁)).trans (mul_le_mul' le_rfl le_self_add)
  · intro D ρ hρ P a b A a' b' hP hA
    have h1 : P a ∈ nb ρ (tr P a b) := ⟨P a, (arm_mem_K0 hP).1, fun i => by simpa using hρ⟩
    refine (intSetDist_le_of (arm_mem_K0 hA).1 h1).trans ((key _ (arm_mem_K0 hA).2 _ (arm_mem_K0 hP).2).trans ?_)
    exact (le_mul_of_len hm hU g3 (arm_lower hd0 h hA)).trans (mul_le_mul' le_rfl le_self_add)

end AlmostSureLFPP.Bdi
