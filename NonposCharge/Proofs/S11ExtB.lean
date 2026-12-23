import NonposCharge.Proofs.S11ExtA
import NonposCharge.Proofs.S11FinD
import NonposCharge.Proofs.S09Cert

/-!
# Lemma 11.15 (`lem:extremal`), second part: one scale

`arm_consts`: arms across `{2 ≤ |x|_∞ ≤ 8}` in the coordinates of a certified label have length at least `b`, and two arms are joined at a cost of at most `H + ε (sum of the lengths)`.
`visit_props`: the first and the last time in a cube. `one_scale`: Step 2 of the proof for one scale `j`; `T`, `T'` are the visit spans of the cubes of radius `8r`, `2r`, and `s = c⁻¹` is the unit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox isOpen_obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Ext

variable {d : ℕ}

/-! ### Constants of a certified label -/

theorem exists_shellCover_level (hd : 2 ≤ d) {L l : ℕ} (hl : L + 20 ≤ l) : ∃ T : Set (Space d), IsCubeUnion l T ∧ IsConnected T ∧
    shell d 3 7 ⊆ T ∧ supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ shell d 2 8 := by
  obtain ⟨T, hT, hTc, hKT, h⟩ := exists_cubeCover (isConnected_shell_S11Fin hd (show (0 : ℝ) < 3 by norm_num) (by norm_num : (3 : ℝ) ≤ 7))
    (M := 7) (fun x hx => hx.1) l
  obtain ⟨-, h1, h2⟩ := level_bounds L
  have hl' : ((L + 20 : ℕ) : ℝ) ≤ l := Nat.cast_le.2 hl
  have h1' : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ 1 / 256 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h1
  have h2' : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 256 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h2
  refine ⟨T, hT, hTc, hKT, fun p ⟨t, ht, hp⟩ => ?_⟩
  obtain ⟨k, hk, htk⟩ := h t ht
  have e1 := abs_le.1 (supD_lip (by omega) 0 _ _ _ hp)
  have e2 := abs_le.1 (supD_lip (by omega) 0 _ _ _ htk)
  rw [mem_shell_S11Fin (by norm_num) (by norm_num)] at hk ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hk.1, hk.2]

/-- The conclusions of Lemma 9.7(b), (c) for arms, with constants `H, b` for a given `ε`. -/
structure ArmConsts (H b ε : ℝ) (D E : ExtMetric (Space d)) : Prop where
  low : ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ (P : ℝ → Space d) (u v : ℝ), ShellArm X P u v → ENNReal.ofReal b ≤ X.len P u v
  join : ∀ X X' : ExtMetric (Space d), X = D ∨ X = E → X' = D ∨ X' = E → ∀ (P P' : ℝ → Space d) (u v u' v' : ℝ), ShellArm X P u v →
    ShellArm X' P' u' v' → ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', intDist E (shell d 2 8) (P s) (P' s') ≤
      ENNReal.ofReal H + ENNReal.ofReal ε * (X.len P u v + X'.len P' u' v')

theorem arm_consts (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ H b : ℝ, 1 ≤ H ∧ b ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D → IsLocallyRegular E →
      Certified ξ q L ⊤ η D E → ArmConsts H b ε D E := by
  obtain ⟨C, hC, h⟩ := certificate_consequences hd hξ q
  obtain ⟨l, hl, hl5, hl2, -⟩ := exists_scale (show 0 < min 1 (ε / (C * L ^ 2 + 1)) by positivity) (L + 20)
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover_level (by omega : 2 ≤ d) hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ 7 - 3 := (hl5.trans (min_le_left _ _)).trans (by norm_num)
  have hsmall : C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) ≤ ε := by
    have h1 : (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) ≤ ε / (C * L ^ 2 + 1) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (hl2.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [tpos (-(9 / 10 : ℝ) * l)]
  have hdiv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal (7 - 3) ≤ x := fun x => by
    refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hb1 : (2 : ℝ) ^ (-(C * L * l)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (by positivity))
  refine ⟨(2 : ℝ) ^ ((L : ℝ) * l), (2 : ℝ) ^ (-(C * L * l)) / 2, Real.one_le_rpow (by norm_num) (by positivity),
    ⟨by have := tpos (-(C * L * l)); positivity, by linarith⟩, fun η D E hη hD hE hc => ?_⟩
  have hreg : ∀ X : ExtMetric (Space d), X = D ∨ X = E → IsLocallyRegular X := by rintro X (rfl | rfl) <;> assumption
  have hlev : ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ (P : ℝ → Space d) (u v : ℝ), ShellArm X P u v →
      ∃ x : ℝ → Space d, IsLevelPath X (supD 0) P u v 3 7 x l := fun X hX P u v hP => by
    obtain ⟨t₁, ht₁, h₁⟩ := hP.lo
    obtain ⟨t₂, ht₂, h₂⟩ := hP.hi
    exact exists_isLevelPath (hreg X hX) (supD_lip (by omega) 0) hP.curve (fun t ht => shell_subset_annA (hP.maps ht)) hP.finite hlong ht₁ ht₂
      (h₁.trans (by norm_num)) (le_trans (by norm_num) h₂)
  have hin : ∀ {X : ExtMetric (Space d)} {P : ℝ → Space d} {u v : ℝ} {x : ℝ → Space d}, IsLevelPath X (supD 0) P u v 3 7 x l →
      ∀ τ ∈ Icc (3 : ℝ) 7, x τ ∈ T := fun hx τ hτ => by
    obtain ⟨s, -, hs, hxs, -⟩ := hx.first τ hτ
    refine hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 ?_)
    rw [hxs, hs]; exact hτ
  refine ⟨fun X hX P u v hP => ?_, fun X X' hX hX' P P' u v u' v' hP hP' => ?_⟩
  · obtain ⟨x, hx⟩ := hlev X hX P u v hP
    obtain ⟨-, h1, -⟩ := h L ⊤ η D E hη hD hE hc X hX l (by omega) le_top _ P u v 3 7 x hx
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    linarith [tpos (-(C * L * l))]
  · obtain ⟨x, hx⟩ := hlev X hX P u v hP
    obtain ⟨x', hx'⟩ := hlev X' hX' P' u' v' hP'
    obtain ⟨-, -, h1⟩ := h L ⊤ η D E hη hD hE hc X hX l (by omega) le_top _ P u v 3 7 x hx
    obtain ⟨τ, hτ, τ', hτ', h2⟩ := h1 T hT hTc (hTA.trans shell_subset_annA) X' hX' _ P' u' v' 3 7 x' hx' (hin hx) (hin hx')
    obtain ⟨s, hs, -, e, -⟩ := hx.first τ hτ
    obtain ⟨s', hs', -, e', -⟩ := hx'.first τ' hτ'
    refine ⟨s, hs, s', hs', ?_⟩
    rw [← e, ← e']
    refine (intDist_anti E hTA _ _).trans (h2.trans (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hsmall) (add_le_add (hdiv _) (hdiv _)))))

/-! ### First and last times in a cube -/

/-- The times in `[0,l]` with `Q(s) ∈ C_r(z)`. -/
def visits (Q : ℝ → Space d) (l : ℝ) (z : Space d) (r : ℝ) : Set ℝ := {s | s ∈ Icc 0 l ∧ Q s ∈ cbox z r}

/-- `α`, `β` are the first and the last time of `Q` in `C_r(z)`. -/
structure IsSpan (Q : ℝ → Space d) (l : ℝ) (z : Space d) (r α β : ℝ) : Prop where
  first : IsLeast (visits Q l z r) α
  last : IsGreatest (visits Q l z r) β
  span : visitSpan Q l z r = β - α

theorem exists_span {Q : ℝ → Space d} {l : ℝ} (hQ : ContinuousOn Q (Icc 0 l)) {z : Space d} {r t : ℝ} (ht : t ∈ Icc 0 l) (hz : Q t ∈ cbox z r) :
    ∃ α β : ℝ, IsSpan Q l z r α β := by
  have hK : IsCompact (visits Q l z r) :=
    isCompact_Icc.of_isClosed_subset (hQ.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_cbox z r)) fun _ h => h.1
  obtain ⟨α, hα⟩ := hK.exists_isLeast ⟨t, ht, hz⟩
  obtain ⟨β, hβ⟩ := hK.exists_isGreatest ⟨t, ht, hz⟩
  refine ⟨α, β, hα, hβ, ?_⟩
  change sSup (visits Q l z r) - sInf (visits Q l z r) = _
  rw [hα.csInf_eq, hβ.csSup_eq]

/-- At the first time the path is at the boundary, if it starts outside. -/
theorem IsSpan.first_notMem {Q : ℝ → Space d} {l : ℝ} (hQ : ContinuousOn Q (Icc 0 l)) {z : Space d} {r α β : ℝ} (h : IsSpan Q l z r α β)
    (h0 : Q 0 ∉ cbox z r) : Q α ∉ obox z r := fun hmem => by
  obtain ⟨⟨hα0, hαl⟩, hα⟩ := h.first.1
  have hpos : 0 < α := lt_of_le_of_ne hα0 fun e => h0 (e ▸ hα)
  have h1 : ∀ᶠ s in 𝓝[Icc 0 l] α, Q s ∈ obox z r := (hQ α ⟨hα0, hαl⟩).eventually ((isOpen_obox z r).mem_nhds hmem)
  have h2 : ∀ᶠ s in 𝓝[<] α, s ∈ Ioo 0 α := Ioo_mem_nhdsLT hpos
  have h3 : 𝓝[Ioo 0 α] α ≤ 𝓝[Icc 0 l] α := nhdsWithin_mono _ fun s hs => ⟨hs.1.le, hs.2.le.trans hαl⟩
  rw [nhdsWithin_Ioo_eq_nhdsLT hpos] at h3
  obtain ⟨s, hs1, hs2⟩ := (Filter.Eventually.and (h1.filter_mono h3) h2).exists
  exact absurd (h.first.2 ⟨⟨hs2.1.le, hs2.2.le.trans hαl⟩, fun i => (hs1 i).le⟩) (not_le.2 hs2.2)

theorem IsSpan.last_notMem {Q : ℝ → Space d} {l : ℝ} (hQ : ContinuousOn Q (Icc 0 l)) {z : Space d} {r α β : ℝ} (h : IsSpan Q l z r α β)
    (h0 : Q l ∉ cbox z r) : Q β ∉ obox z r := fun hmem => by
  obtain ⟨⟨hβ0, hβl⟩, hβ⟩ := h.last.1
  have hlt : β < l := lt_of_le_of_ne hβl fun e => h0 (e ▸ hβ)
  have h1 : ∀ᶠ s in 𝓝[Icc 0 l] β, Q s ∈ obox z r := (hQ β ⟨hβ0, hβl⟩).eventually ((isOpen_obox z r).mem_nhds hmem)
  have h2 : ∀ᶠ s in 𝓝[>] β, s ∈ Ioo β l := Ioo_mem_nhdsGT hlt
  have h3 : 𝓝[Ioo β l] β ≤ 𝓝[Icc 0 l] β := nhdsWithin_mono _ fun s hs => ⟨hβ0.trans hs.1.le, hs.2.le⟩
  rw [nhdsWithin_Ioo_eq_nhdsGT hlt] at h3
  obtain ⟨s, hs1, hs2⟩ := (Filter.Eventually.and (h1.filter_mono h3) h2).exists
  exact absurd (h.last.2 ⟨⟨hβ0.trans hs2.1.le, hs2.2.le⟩, fun i => (hs1 i).le⟩) (not_le.2 hs2.1)

/-- Spans of nested cubes. -/
theorem IsSpan.nested {Q : ℝ → Space d} {l : ℝ} {z z' : Space d} {r r' α β α' β' : ℝ} (h : IsSpan Q l z r α β) (h' : IsSpan Q l z' r' α' β')
    (hsub : cbox z' r' ⊆ cbox z r) : α ≤ α' ∧ β' ≤ β :=
  ⟨h.first.2 ⟨h'.first.1.1, hsub h'.first.1.2⟩, h.last.2 ⟨h'.last.1.1, hsub h'.last.1.2⟩⟩

/-! ### Step 2 for one scale -/

/-- The part of `Q` on `[u,v]` contains an arm. -/
theorem arm_piece {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {Q : ℝ → Space d} {l : ℝ} (hQ : IsLengthParam D Q l) (c r : PosReal) (z : Space d)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l) (h₁ : ∃ t ∈ Icc u v, Q t ∈ cbox z (2 * r)) (h₂ : ∃ t ∈ Icc u v, Q t ∉ obox z (8 * r)) :
    ∃ a b : ℝ, u ≤ a ∧ b ≤ v ∧ a ≤ b ∧ ShellArm (affMet c r z D) ((affE r z).symm ∘ Q) a b ∧
      (affMet c r z D).len ((affE r z).symm ∘ Q) a b ≤ ENNReal.ofReal (c * (v - u)) := by
  have hcur : D.IsCurve Q u v := ⟨huv, hQ.1.2.mono (Icc_subset_Icc hu hv)⟩
  have hlen := hQ.2 u v hu huv hv
  obtain ⟨a, b, hsub, harm, -⟩ := exists_shellArm hD hcur (hlen ▸ ENNReal.ofReal_ne_top) c r z h₁ h₂
  have hab := harm.curve.1
  have ha := hsub (left_mem_Icc.2 hab)
  have hb := hsub (right_mem_Icc.2 hab)
  refine ⟨a, b, ha.1, hb.2, hab, harm, ?_⟩
  have hcomp : affE r z ∘ ((affE r z).symm ∘ Q) = Q := funext fun t => (affE r z).apply_symm_apply (Q t)
  rw [affMet_len, hcomp, hQ.2 a b (hu.trans ha.1) hab (hb.2.trans hv), ← ENNReal.ofReal_mul c.2.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) c.2.le)

/-- `E ≤ D`: a `D`-path parametrized by `D`-length costs at most its duration for `E`. -/
theorem intDist_le_time {D E : ExtMetric (Space d)} (hle : ∀ x y, E (x, y) ≤ D (x, y)) {Q : ℝ → Space d} {l : ℝ} (hQ : IsLengthParam D Q l)
    {U : Set (Space d)} (hU : MapsTo Q (Icc 0 l) U) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l) :
    intDist E U (Q u) (Q v) ≤ ENNReal.ofReal (v - u) := by
  have hsub : Icc u v ⊆ Icc 0 l := Icc_subset_Icc hu hv
  have hlip : LipschitzWith 1 (E.pt ∘ D.val : D.Space → E.Space) := fun x y => by
    rw [ENNReal.coe_one, one_mul]; exact hle x y
  have hcur : E.IsCurve Q u v := ⟨huv, hlip.continuous.comp_continuousOn (hQ.1.2.mono hsub)⟩
  refine (intDist_le_len hcur (hU.mono_left hsub)).trans ?_
  rw [← hQ.2 u v hu huv hv]
  have h1 := (hlip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := D.pt ∘ Q) (s := Icc u v) fun _ _ => mem_univ _
  rw [ENNReal.coe_one, one_mul] at h1
  exact h1

theorem one_scale {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hle : ∀ x y, E (x, y) ≤ D (x, y)) {c r : PosReal} {z : Space d}
    {H b θ : ℝ} (hH : 0 ≤ H) (hθ : 0 < θ) (hA : ArmConsts H b (θ / 4) (affMet c r z D) (affMet c r z E)) {Q : ℝ → Space d} {l : ℝ} (hQ : IsLengthParam D Q l)
    (hQU : MapsTo Q (Icc 0 l) ringU) (hzU : cbox z (8 * r) ⊆ ringU) (h0 : Q 0 ∉ cbox z (8 * r)) (hl : Q l ∉ cbox z (8 * r))
    {α β α' β' : ℝ} (hs : IsSpan Q l z (8 * r) α β) (hs' : IsSpan Q l z (2 * r) α' β') {δ : ℝ} (hδ : δ ≤ (β' - α') / 4)
    (hext : ENNReal.ofReal (l - δ) ≤ intDist E ringU (Q 0) (Q l)) :
    b * (c : ℝ)⁻¹ ≤ (β - α) - (β' - α') ∧ (θ * (β - α) ≤ β' - α' → β' - α' ≤ 2 * H * (c : ℝ)⁻¹) := by
  have hc : (0 : ℝ) < c := c.2
  have hr : (0 : ℝ) < r := r.2
  have hQc := continuousOn_of_isCurve hD hQ.1
  obtain ⟨hαα, hββ⟩ := hs.nested hs' (cbox_mono z (by linarith))
  have hα' := hs'.first.1
  have hβ' := hs'.last.1
  have hαβ' : α' ≤ β' := hs'.first.2 hβ'
  have hα := hs.first.1
  have hβ := hs.last.1
  obtain ⟨a₁, b₁, g1, g2, g3, harm₁, hlen₁⟩ := arm_piece hD hQ c r z hα.1.1 hαα hα'.1.2 ⟨α', right_mem_Icc.2 hαα, hα'.2⟩
    ⟨α, left_mem_Icc.2 hαα, hs.first_notMem hQc h0⟩
  obtain ⟨a₂, b₂, g4, g5, g6, harm₂, hlen₂⟩ := arm_piece hD hQ c r z hβ'.1.1 hββ hβ.1.2 ⟨β', left_mem_Icc.2 hββ, hβ'.2⟩
    ⟨β, right_mem_Icc.2 hββ, hs.last_notMem hQc hl⟩
  constructor
  · have h1 := (hA.low _ (Or.inl rfl) _ _ _ harm₁).trans hlen₁
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (by linarith))] at h1
    have h2 : b * (c : ℝ)⁻¹ ≤ α' - α := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc]; linarith
    linarith
  · intro hθT
    obtain ⟨s, hs1, s', hs1', h1⟩ := hA.join _ _ (Or.inl rfl) (Or.inl rfl) _ _ _ _ _ _ harm₁ harm₂
    set T := β - α with hT
    have hT0 : 0 ≤ T := by linarith
    have h2 : ENNReal.ofReal c * intDist E ringU (Q s) (Q s') ≤ ENNReal.ofReal (H + θ / 4 * (c * T)) := by
      have e : affE r z '' shell d 2 8 ⊆ ringU := by
        rintro _ ⟨x, hx, rfl⟩
        exact hzU (affE_mem_cbox.2 hx.1)
      rw [affMet_intDist] at h1
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      refine (mul_le_mul' le_rfl (intDist_anti E e _ _)).trans (h1.trans ?_)
      rw [ENNReal.ofReal_add hH (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ θ / 4)]
      refine add_le_add le_rfl (mul_le_mul' le_rfl ((add_le_add hlen₁ hlen₂).trans ?_))
      rw [← ENNReal.ofReal_add (mul_nonneg hc.le (by linarith)) (mul_nonneg hc.le (by linarith))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    set X := H * (c : ℝ)⁻¹ + θ / 4 * T with hX
    have hX0 : 0 ≤ X := by positivity
    have h3 : intDist E ringU (Q s) (Q s') ≤ ENNReal.ofReal X := by
      have e : H + θ / 4 * (c * T) = c * X := by rw [hX]; field_simp
      rw [e, ENNReal.ofReal_mul hc.le] at h2
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h2
    have k1 : 0 ≤ s := hα.1.1.trans (g1.trans hs1.1)
    have k2 : s ≤ α' := hs1.2.trans g2
    have k3 : β' ≤ s' := g4.trans hs1'.1
    have k4 : s' ≤ l := (hs1'.2.trans g5).trans hβ.1.2
    have h4 : ENNReal.ofReal (l - δ) ≤ ENNReal.ofReal ((s - 0) + X + (l - s')) := by
      rw [ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_add (by linarith) hX0]
      refine hext.trans ((internalEDist_triangle _ _ (E.pt (Q s')) _).trans (add_le_add ((internalEDist_triangle _ _ (E.pt (Q s)) _).trans
        (add_le_add ?_ h3)) ?_))
      · exact intDist_le_time hle hQ hQU le_rfl k1 (by linarith)
      · exact intDist_le_time hle hQ hQU (by linarith) k4 le_rfl
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
    linarith

end NonposCharge.Proofs.Ext
