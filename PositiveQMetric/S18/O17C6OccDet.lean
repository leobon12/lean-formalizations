
import PositiveQMetric.S20.S20GeoOcc
import PositiveQMetric.S15.BridgedCappedOccupation

/-!
# O17C6-Occ, deterministic half: the occupation clause at a label from shells at label scale

One realization. Let `t18o17ShellWin A C z r M₀` say: at every point `x` of the inner collar part
`2r ≤ |x - z|_∞ ≤ 5r/2`, every window `M ≥ M₀` has at least `M/2` of its scales `r·64^{-(M+2+i)}`,
`i < M`, carrying an all-arm annulus about `x` (hole `cbox x s`, outer `obox x (64 s)`) with
connectors in the label's capped constraint `K_{z,r}` (T08-GA's window density, at label scale).

Then (`t18o17_occ_of_shellWin`): for every unit-speed constrained geodesic in `K_{0,R}` with the
`4r`-box inside `K_{0,R}`, ends outside the `4r`-box and `4r`-box visit span `≤ S`, every collar
point `x = P τ` with `|x - z|_∞ ≤ 5r/2` and every `δ ∈ (0,1]`: any two times at which `P` lies in
the Euclidean ball `B̄(x, δ r)` differ by at most `S q^{-n₀} δ^β`, with the deterministic
`q = max(1/2, C/(1+C))`, `β = -log q / log 64⁴`, `n₀ = max M₀ 1 + 1`.

Route (paper Lemma 13.13's proof, 3407–3412, at one scale): the label's own visit span bounds the
span of `cbox x r` (`⊆ cbox z (7r/2)`); the constrained contraction (`S15.constrained_shell_contraction`,
started from that span instead of the total length, `t18o17_nested_span_bound`) at the good scales,
counted by S20-GeoOcc's `s20go_count`; then a power law (`t18o17_power`). Shells with connectors in
`K_{z,r}` are admissible for the `K_{0,R}`-geodesic after truncating arms at their first exit
(`t18o17_allArm_widen`, S20-GeoOcc's `s20go_allArm_univ` with the constraint kept).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-! ## Constants -/

/-- The contraction ratio `q = max(1/2, C/(1+C))`. -/
def t18o17q (C : ℝ) : ℝ := max (1 / 2) (C / (1 + C))

/-- The window threshold `n₀ = max M₀ 1 + 1`. -/
def t18o17n₀ (M₀ : ℕ) : ℕ := max M₀ 1 + 1

/-- The exponent `β = -log q / log 64⁴`. -/
def t18o17β (C : ℝ) : ℝ := -Real.log (t18o17q C) / Real.log ((64 : ℝ) ^ 4)

theorem t18o17q_pos (C : ℝ) : 0 < t18o17q C := lt_max_of_lt_left (by norm_num)

theorem t18o17q_lt_one {C : ℝ} (hC : 0 ≤ C) : t18o17q C < 1 :=
  max_lt (by norm_num) ((div_lt_one (by linarith)).mpr (by linarith))

theorem t18o17q_ge {C : ℝ} : C / (1 + C) ≤ t18o17q C := le_max_right _ _

theorem t18o17β_pos {C : ℝ} (hC : 0 ≤ C) : 0 < t18o17β C :=
  div_pos (neg_pos.mpr (Real.log_neg (t18o17q_pos C) (t18o17q_lt_one hC)))
    (Real.log_pos (by norm_num))

theorem t18o17n₀_pos (M₀ : ℕ) : 1 ≤ t18o17n₀ M₀ := by unfold t18o17n₀; omega

/-! ## The shell window at label scale -/

open Classical in
/-- **T08-GA's window density at label scale**, about every point of the inner collar part
`2r ≤ |x - z|_∞ ≤ 5r/2`, with connectors in the label's capped constraint `K_{z,r}`. -/
def t18o17ShellWin (A : ExtMetric (Space d)) (C : ℝ) (z : Space d) (r : ℝ) (M₀ : ℕ) : Prop :=
  ∀ x : Space d, 2 * r ≤ cubicalRadius (x - z) → cubicalRadius (x - z) ≤ 5 * r / 2 →
    ∀ M : ℕ, M₀ ≤ M → M ≤ 2 * ((Finset.range M).filter (fun i =>
      S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (r / 64 ^ (M + 2 + i)))
        (HigherDimLFPP.DGZ.obox x (64 * (r / 64 ^ (M + 2 + i)))) univ (cappedConstraint z r)
          C)).card

/-! ## Generic tools -/

/-- **Widening the constraint of an all-arm annulus**: if the hole and the closure of the open
outer region lie in `K₁ ⊆ K₂`, arms constrained to `K₂` truncated at their first exit from the
outer region are `K₁`-arms, and the connectors stay in `K₁ ⊆ K₂` (S20-GeoOcc's
`s20go_allArm_univ`, with the constraint kept instead of dropped). -/
theorem t18o17_allArm_widen {D : ExtMetric (Space d)} {hole outer buffer K₁ K₂ : Set (Space d)}
    {C : ℝ} (h : S15.AllArmAnnulus D hole outer buffer K₁ C) (hO : IsOpen outer)
    (hholeK : hole ⊆ K₁) (houterK : closure outer ⊆ K₁) (hK : K₁ ⊆ K₂) :
    S15.AllArmAnnulus D hole outer univ K₂ C := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf _ _ hPa hPb hQa hQb
  obtain ⟨b', hb', hPb', hPin⟩ := s20go_first_exit hP.1 hPc hO hPb
  obtain ⟨e', he', hQe', hQin⟩ := s20go_first_exit hQ.1 hQc hO hQb
  have hsubP : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl hb'.2
  have hsubQ : Icc c e' ⊆ Icc c e := Icc_subset_Icc le_rfl he'.2
  have hlenP : D.len P a b' ≤ D.len P a b := eVariationOn.mono _ hsubP
  have hlenQ : D.len Q c e' ≤ D.len Q c e := eVariationOn.mono _ hsubQ
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2, h3⟩ :=
    h P Q a b' c e' ⟨hb'.1, hP.2.mono hsubP⟩ ⟨he'.1, hQ.2.mono hsubQ⟩ (hPc.mono hsubP)
      (hQc.mono hsubQ) (hlenP.trans_lt hPf) (hlenQ.trans_lt hQf)
      (s20go_maps_trunc (hPc.mono hsubP) hholeK houterK hPa hPin)
      (s20go_maps_trunc (hQc.mono hsubQ) hholeK houterK hQa hQin) hPa hPb' hQa hQe'
  refine ⟨u, hsubP hu, v, hsubQ hv, γ, s, t, hγ, fun τ hτ => ⟨mem_univ _, hK (hγK hτ).2⟩, h1, h2,
    h3.trans ?_⟩
  gcongr

/-- A unit-speed constrained geodesic is a constrained geodesic in time form. -/
theorem t18o17_timeGeodesic {A : ExtMetric (Space d)} {K : Set (Space d)} {L : ℝ} {Q : ℝ → K}
    (hgeo : ConstrainedGeodesic A K Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L)) :
    S15.ConstrainedTimeGeodesic A K (fun t => (Q t : Space d)) L := by
  intro u v hu huv hv γ e f hγ hγK hγe hγf
  have hL : 0 ≤ L := hgeo.1.1
  have hfin : A.internal K (Q 0, Q L) ≠ ∞ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL le_rfl]
    exact ENNReal.ofReal_ne_top
  have hsub := constrained_geodesic_subconstraint A (le_refl _) Q hgeo hfin hu huv hv
  have hint := A.internal_le_len K hγ hγK
  have he : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : K) = Q u := Subtype.ext hγe
  have hf : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : K) = Q v := Subtype.ext hγf
  rw [he, hf, ← hsub.2] at hint
  rw [← S15.len_eq_of_hasUnitSpeedOn hunit hu huv hv]
  exact hint

/-- **Nested constrained contraction started from a given span** (`S15.constrained_nested_span_bound`
with its initial bound `L` replaced by any bound `S` on the outermost span). -/
theorem t18o17_nested_span_bound {A : ExtMetric (Space d)} {K : Set (Space d)} {C b S : ℝ}
    (hC : 0 ≤ C) (hb : 1 ≤ b) (x : Space d) (radius : ℕ → ℝ) (hradius : ∀ k, 0 ≤ radius k)
    (hnested : ∀ k, b * radius (k + 1) ≤ radius k) (good : ℕ → Bool)
    (hsuccess : ∀ k, good k → S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (b * radius k)) univ K C)
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hK : MapsTo P (Icc 0 L) K)
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : S15.ConstrainedTimeGeodesic A K P L)
    (hendpoints : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (b * radius k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (b * radius k))
    (hstart : S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (b * radius 0)) ≤ S) (N : ℕ) :
    S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius N)) ≤
      (C / (1 + C)) ^ ((Finset.range N).filter (fun k => good k)).card * S := by
  let T : ℕ → ℝ := fun j => S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (b * radius j))
  have hinside (k : ℕ) : radius k ≤ b * radius k := by nlinarith [hradius k]
  have hq : 0 ≤ C / (1 + C) := div_nonneg hC (by linarith)
  have hstep : ∀ j, T (j + 1) ≤ (if good j then C / (1 + C) else 1) * T j := by
    intro j
    have hmon : T (j + 1) ≤ S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius j)) :=
      S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hnested j))
    by_cases hg : good j
    · rw [ite_eq_left hg]
      exact hmon.trans (S15.constrained_shell_contraction hC x (hinside j) (hsuccess j hg) hP
        hambient hK hspd hgeo (hendpoints j).1 (hendpoints j).2)
    · rw [ite_eq_right hg, one_mul]
      exact hmon.trans (S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside j)))
  have hbound := S15.span_le_pow_successes hq T good hstart hstep N
  exact (S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside N))).trans hbound

/-- A visit span is at most any bound on the differences of visit times (closed set, continuous
path). -/
theorem t18o17_visitSpan_le_of {P : ℝ → Space d} {L B : ℝ} {K : Set (Space d)}
    (hP : ContinuousOn P (Icc 0 L)) (hK : IsClosed K) (hB : 0 ≤ B)
    (h : ∀ s ∈ S15.visitTimes P L K, ∀ t ∈ S15.visitTimes P L K, t - s ≤ B) :
    S15.visitSpan P L K ≤ B := by
  classical
  by_cases hne : (S15.visitTimes P L K).Nonempty
  · obtain ⟨a, b, ha, hb, -, hspan, -⟩ := S15.visitSpan_attained hP hK hne
    rw [hspan]
    exact h a ha b hb
  · simp only [S15.visitSpan, ite_eq_right hne]
    exact hB

/-- **A power law from a geometric bound, with explicit constants**: a monotone `T` with
`T 1 ≤ A` and `T(b^{-n}) ≤ A q^n` for `n ≥ n₀ ≥ 1` satisfies `T δ ≤ (A / q^{n₀}) δ^β` on `(0,1]`,
`β = -log q / log b`. -/
theorem t18o17_power {T : ℝ → ℝ} {b A q : ℝ} (hb : 1 < b) (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 ≤ A) (hmono : ∀ s s', 0 < s → s ≤ s' → T s ≤ T s') (hT1 : T 1 ≤ A) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hgeo : ∀ n : ℕ, n₀ ≤ n → T (1 / b ^ n) ≤ A * q ^ n) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T δ ≤ A / q ^ n₀ * δ ^ (-Real.log q / Real.log b) := by
  intro δ hδ hδ1
  set β := -Real.log q / Real.log b with hβ
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hβpos : 0 < β := div_pos (neg_pos.mpr hlogq) hlogb
  have hkey : ∀ k : ℕ, (1 / b ^ k) ^ β = q ^ k := by
    intro k
    rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv, Real.log_pow, hβ]
    have : -(↑k * Real.log b) * (-Real.log q / Real.log b) = Real.log (q ^ k) := by
      rw [Real.log_pow]; field_simp
    rw [this, Real.exp_log (pow_pos hq0 k)]
  obtain ⟨m, hm1, hm2⟩ := S15.exists_scale_index one_pos hb hδ hδ1
  have hδβ : q ^ (m + 1) ≤ δ ^ β := by
    rw [← hkey]
    exact Real.rpow_le_rpow (by positivity) hm1.le hβpos.le
  have hqn₀ : 0 < q ^ n₀ := pow_pos hq0 n₀
  have hlow : A / q ^ n₀ * q ^ (m + 1) ≤ A / q ^ n₀ * δ ^ β :=
    mul_le_mul_of_nonneg_left hδβ (div_nonneg hA hqn₀.le)
  refine le_trans ?_ hlow
  rcases le_or_gt n₀ m with hmn | hmn
  · have h1 : T δ ≤ A * q ^ m := (hmono _ _ hδ hm2).trans (hgeo m hmn)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hqn₀]
    have h2 : q ^ m * q ^ n₀ ≤ q ^ (m + 1) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h2 hA]
  · have h1 : T δ ≤ A := (hmono _ _ hδ hδ1).trans hT1
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hqn₀]
    have h2 : q ^ n₀ ≤ q ^ (m + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h2 hA]

/-! ## Geometry of the label -/

theorem t18o17_rad_le_of_mem_cbox {x w : Space d} {s : ℝ} (hs : 0 ≤ s)
    (hw : w ∈ HigherDimLFPP.DGZ.cbox x s) : cubicalRadius (w - x) ≤ s := by
  rw [s20go_cubicalRadius_eq]; exact (s20_mem_cbox_iff hs).mp hw

theorem t18o17_mem_cbox_of_norm {x w : Space d} {s : ℝ} (hw : ‖w - x‖ ≤ s) :
    w ∈ HigherDimLFPP.DGZ.cbox x s := by
  intro i
  have h1 : ‖(w - x) i‖ ≤ ‖w - x‖ := PiLp.norm_apply_le _ i
  have h2 : ‖(w - x) i‖ = |w i - x i| := by simp [Real.norm_eq_abs]
  rw [h2] at h1
  exact h1.trans hw

/-- Boxes of radius `≤ r` about a point of the inner collar part lie in `K_{z,r}`. -/
theorem t18o17_cbox_sub_capped {x z : Space d} {r s : ℝ} (hx1 : 2 * r ≤ cubicalRadius (x - z))
    (hx2 : cubicalRadius (x - z) ≤ 5 * r / 2) (hs0 : 0 ≤ s) (hs : s ≤ r) :
    HigherDimLFPP.DGZ.cbox x s ⊆ cappedConstraint z r := by
  intro w hw
  have h1 := t18o17_rad_le_of_mem_cbox hs0 hw
  have h2 := S15.cubicalRadius_sub_le w x z
  have h3 := S15.cubicalRadius_sub_le x w z
  have h4 := S15.cubicalRadius_sub_comm w x
  refine ⟨?_, ?_⟩ <;> linarith

/-! ## The deterministic occupation bound -/

/-- **The occupation bound at one point of the inner collar part, one realization.** -/
theorem t18o17_occ_of_shellWin {A : ExtMetric (Space d)} (hval : Continuous A.val) {C : ℝ}
    (hC : 0 ≤ C) {z : Space d} {r : ℝ} (hr : 0 < r) {M₀ : ℕ} (hwin : t18o17ShellWin A C z r M₀)
    {R L S : ℝ} (hS : 0 ≤ S) {Q : ℝ → cappedConstraint (0 : Space d) R}
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hspan : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space d) - z) ≤ 4 * r →
      cubicalRadius ((Q τ₂ : Space d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ S)
    (h0 : 4 * r < cubicalRadius ((Q 0 : Space d) - z))
    (hL : 4 * r < cubicalRadius ((Q L : Space d) - z))
    (hbox : ∀ w : Space d, cubicalRadius (w - z) ≤ 4 * r → w ∈ cappedConstraint (0 : Space d) R)
    {τ : ℝ} (hx1 : 2 * r ≤ cubicalRadius ((Q τ : Space d) - z))
    (hx2 : cubicalRadius ((Q τ : Space d) - z) ≤ 5 * r / 2) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L,
      ‖(Q t₁ : Space d) - Q τ‖ ≤ δ * r → ‖(Q t₂ : Space d) - Q τ‖ ≤ δ * r →
        t₂ - t₁ ≤ S / t18o17q C ^ t18o17n₀ M₀ * δ ^ t18o17β C := by
  classical
  set P : ℝ → Space d := fun t => (Q t : Space d) with hPdef
  set x : Space d := P τ with hxdef
  have hPx1 : 2 * r ≤ cubicalRadius (x - z) := hx1
  have hPx2 : cubicalRadius (x - z) ≤ 5 * r / 2 := hx2
  have hP : A.IsCurve P 0 L := hgeo.1
  have hamb : ContinuousOn P (Icc 0 L) := hval.comp_continuousOn hgeo.1.2
  have hK : MapsTo P (Icc 0 L) (cappedConstraint (0 : Space d) R) := fun t _ => (Q t).2
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u) :=
    fun u v hu huv hv => S15.len_eq_of_hasUnitSpeedOn hunit hu huv hv
  have htime : S15.ConstrainedTimeGeodesic A (cappedConstraint (0 : Space d) R) P L :=
    t18o17_timeGeodesic hgeo hunit
  -- radii `r / 64^(1+k)` and the good shells
  set radius : ℕ → ℝ := fun k => r / 64 ^ (1 + k) with hraddef
  have hradius : ∀ k, 0 ≤ radius k := fun k => by positivity
  have hrad_le : ∀ k, radius k ≤ r / 64 := fun k => by
    simp only [hraddef]
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  have h64rad : ∀ k, 64 * radius k ≤ r := fun k => by
    have := hrad_le k; linarith
  have hnested : ∀ k, 64 * radius (k + 1) ≤ radius k := fun k => by
    simp only [hraddef]
    rw [show 1 + (k + 1) = (1 + k) + 1 by ring, pow_succ]
    field_simp
    exact le_rfl
  set good' : ℕ → Prop := fun k => S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (r / 64 ^ k))
    (HigherDimLFPP.DGZ.obox x (64 * (r / 64 ^ k))) univ (cappedConstraint z r) C with hgood'
  set good : ℕ → Bool := fun k => decide (good' (1 + k)) with hgooddef
  have hcapK : cappedConstraint z r ⊆ cappedConstraint (0 : Space d) R := fun w hw => hbox w hw.2
  have hsuccess : ∀ k, good k → S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (64 * radius k)) univ (cappedConstraint (0 : Space d) R) C := by
    intro k hk
    have hk' : good' (1 + k) := of_decide_eq_true hk
    refine t18o17_allArm_widen hk' (HigherDimLFPP.DGZ.isOpen_obox x _)
      (t18o17_cbox_sub_capped hPx1 hPx2 (hradius k) ((hrad_le k).trans (by linarith))) ?_ hcapK
    refine (closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x _)
      (HigherDimLFPP.DGZ.isClosed_cbox x _)).trans ?_
    exact t18o17_cbox_sub_capped hPx1 hPx2 (by positivity) (h64rad k)
  -- endpoints outside every outer box
  have hout : ∀ w : Space d, 4 * r < cubicalRadius (w - z) → ∀ k,
      w ∉ HigherDimLFPP.DGZ.obox x (64 * radius k) := by
    intro w hw k hin
    have hpos : 0 < 64 * radius k := by positivity
    have h1 := S15.cubicalRadius_lt_of_mem_obox hpos hin
    have h2 := S15.cubicalRadius_sub_le w x z
    have h3 := h64rad k
    linarith
  have hendpoints : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (64 * radius k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (64 * radius k) := fun k => ⟨hout _ h0 k, hout _ hL k⟩
  -- the outermost span is bounded by the label's span
  have hcbox_r : ∀ w ∈ HigherDimLFPP.DGZ.cbox x r, cubicalRadius (w - z) ≤ 4 * r := by
    intro w hw
    have h1 := t18o17_rad_le_of_mem_cbox hr.le hw
    have h2 := S15.cubicalRadius_sub_le w x z
    linarith
  have hT1 : S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤ S := by
    refine t18o17_visitSpan_le_of hamb (HigherDimLFPP.DGZ.isClosed_cbox x r) hS ?_
    intro s hs t ht
    exact hspan s hs.1 t ht.1 (hcbox_r _ hs.2) (hcbox_r _ ht.2)
  have h64r0 : 64 * radius 0 = r := by simp only [hraddef]; field_simp; norm_num
  have hstart : S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (64 * radius 0)) ≤ S := by
    rw [h64r0]; exact hT1
  have hnest := t18o17_nested_span_bound hC (by norm_num : (1 : ℝ) ≤ 64) x radius hradius hnested
    good hsuccess hP hamb hK hspd htime hendpoints hstart
  -- counting
  set q := t18o17q C with hqdef
  have hq0 : 0 < q := t18o17q_pos C
  have hq1 : q < 1 := t18o17q_lt_one hC
  have hCq : C / (1 + C) ≤ q := t18o17q_ge
  have hCq0 : 0 ≤ C / (1 + C) := div_nonneg hC (by linarith)
  have hgeom : ∀ n : ℕ, t18o17n₀ M₀ ≤ n →
      S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (1 / ((64 : ℝ) ^ 4) ^ n * r)) ≤ S * q ^ n := by
    intro n hn
    have hn' : 2 * max M₀ 1 + 2 ≤ 4 * n := by unfold t18o17n₀ at hn; omega
    have hcount := s20go_count (good := good') (M₀ := M₀) (n₁ := 1) (n := n)
      (fun M hM => by
        have := hwin x hPx1 hPx2 M hM
        convert this using 3) hn'
    have hN := hnest (4 * n - 1)
    have hrad : radius (4 * n - 1) = 1 / ((64 : ℝ) ^ 4) ^ n * r := by
      simp only [hraddef]
      rw [← pow_mul, show 1 + (4 * n - 1) = 4 * n by omega]
      ring
    rw [hrad] at hN
    have hcard : ((Finset.range (4 * n - 1)).filter (fun k => good k = true)).card =
        ((Finset.range (4 * n - 1)).filter (fun k => good' (1 + k))).card := by
      congr 1
      ext k
      simp [hgooddef]
    refine hN.trans ?_
    rw [hcard, mul_comm S]
    refine mul_le_mul_of_nonneg_right ?_ hS
    calc (C / (1 + C)) ^ ((Finset.range (4 * n - 1)).filter (fun k => good' (1 + k))).card
        ≤ (C / (1 + C)) ^ n :=
          pow_le_pow_of_le_one hCq0 ((div_le_one (by linarith)).mpr (by linarith)) hcount
      _ ≤ q ^ n := pow_le_pow_left₀ hCq0 hCq n
  -- the power law
  have hpow := t18o17_power (T := fun s => S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (s * r)))
    (b := (64 : ℝ) ^ 4) (A := S) (q := q) (by norm_num) hq0 hq1 hS
    (fun s s' _ hss' => S15.visitSpan_mono P L
      (HigherDimLQGMetric.DGZ.cbox_mono (mul_le_mul_of_nonneg_right hss' hr.le)))
    (by simp only [one_mul]; exact hT1) (t18o17n₀_pos M₀) hgeom
  intro δ hδ hδ1 t₁ ht₁ t₂ ht₂ hd₁ hd₂
  have hv₁ : t₁ ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox x (δ * r)) :=
    ⟨ht₁, t18o17_mem_cbox_of_norm hd₁⟩
  have hv₂ : t₂ ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox x (δ * r)) :=
    ⟨ht₂, t18o17_mem_cbox_of_norm hd₂⟩
  exact (S15.sub_le_visitSpan hv₁ hv₂).trans (hpow δ hδ hδ1)

end PositiveQMetric

#print axioms PositiveQMetric.t18o17_allArm_widen
#print axioms PositiveQMetric.t18o17_timeGeodesic
#print axioms PositiveQMetric.t18o17_power
#print axioms PositiveQMetric.t18o17_occ_of_shellWin
