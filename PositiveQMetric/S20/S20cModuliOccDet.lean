import PositiveQMetric.S20.S20cModuliCross
import PositiveQMetric.S20.S20GeoOcc
import PositiveQMetric.S14.FineRestoration

/-!
# S20c-Moduli (3a/4): clause (iv), the occupation modulus — deterministic half

Clause (iv) of `S20cModuliSample`: for every relevant geodesic piece `J` and times `u, v` with
`J u, J v` in the occupation shell `K = {9/8 ≤ |x|_∞ ≤ 23/8}`,
`E(J u, J v) ≤ M |J u - J v|^β` with deterministic `M, β`.

S20-GeoOcc proved Lemma 13.13 at one point of one geodesic (`s20go_occupation_at`), with constants
depending on the point, the piece's length and its distance to the endpoints. Here:

* `s20mod_power`, `s20mod_occ_at`: the same proof with **explicit** constants: exponent
  `β = -log q / log 64⁴` with `q = max(1/2, shellContraction 1 1 C)`, threshold
  `ρ₀ = 64^{-4(2 max(M₀,2) + 2)}`, and prefactor `L 64^{4β}` where `L` is the length of the piece;
  the endpoints are only required to lie outside `obox x (1/64)` (first shell index `2`);
* `s20mod_occ_clause`: applied to the sub-piece between the first and last visits of `J` to the
  closed box `cbox x (1/16)` about `x = J u`. Its length is `E` between two points of
  `{|x|_∞ ≤ 3}`, so it is at most the span cap `A` of clause (iii); this is what makes the
  constant deterministic. Far pairs (`|J u - J v| ≥ ρ₀/2`) are bounded by the span cap directly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox cbox latPt)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-! ### Explicit constants -/

/-- The contraction factor of a successful all-arm shell with coefficient `C`. -/
def s20modQ (C : ℝ) : ℝ := max (1 / 2) (S15.shellContraction 1 1 C)

/-- The scale ratio `64⁴` of the power law. -/
def s20modBase : ℝ := (64 : ℝ) ^ 4

/-- The occupation exponent `β = -log q / log 64⁴`. -/
def s20modβ (C : ℝ) : ℝ := -Real.log (s20modQ C) / Real.log s20modBase

/-- The occupation threshold `ρ₀ = 64^{-4(2 max(M₀,2) + 2)}`. -/
def s20modρ₀ (M₀ : ℕ) : ℝ := 1 / s20modBase ^ (2 * max M₀ 2 + 2)

/-- The occupation constant from the span cap `A`. -/
def s20modOccM (A C : ℝ) (M₀ : ℕ) : ℝ :=
  max A 0 * (s20modBase ^ s20modβ C * 2 ^ s20modβ C + (2 / s20modρ₀ M₀) ^ s20modβ C)

theorem s20modQ_bounds {C : ℝ} (hC : 0 ≤ C) : 0 < s20modQ C ∧ s20modQ C < 1 := by
  have hsc := S15.shellContraction_bounds (lower := 1) (upper := 1) one_pos zero_le_one hC
  exact ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hsc.2⟩

theorem s20modBase_gt : 1 < s20modBase := by unfold s20modBase; norm_num

theorem s20modβ_pos {C : ℝ} (hC : 0 ≤ C) : 0 < s20modβ C := by
  have hq := s20modQ_bounds hC
  exact div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (Real.log_pos s20modBase_gt)

theorem s20modρ₀_pos (M₀ : ℕ) : 0 < s20modρ₀ M₀ := by
  unfold s20modρ₀ s20modBase; positivity

theorem s20modρ₀_le (M₀ : ℕ) : s20modρ₀ M₀ ≤ 1 / 64 := by
  unfold s20modρ₀ s20modBase
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  calc (64 : ℝ) = (64 ^ 4) ^ 0 * 64 := by norm_num
    _ ≤ ((64 : ℝ) ^ 4) ^ (2 * max M₀ 2 + 2) * 1 := by
        rw [mul_one]
        calc ((64 : ℝ) ^ 4) ^ 0 * 64 ≤ ((64 : ℝ) ^ 4) ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by ring

/-! ### The power law and Lemma 13.13 at a point, with explicit constants -/

/-- `s20go_power` with its explicit witnesses. -/
theorem s20mod_power {T : ℝ → ℝ} {b A q : ℝ} (hb : 1 < b) (hA : 0 ≤ A) (hq0 : 0 < q)
    (hq1 : q < 1) (hmono : ∀ s s', 0 < s → s ≤ s' → T s ≤ T s') {n₀ : ℕ}
    (hgeo : ∀ n : ℕ, n₀ ≤ n → T (1 / b ^ n) ≤ A * q ^ n) :
    ∀ ρ, 0 < ρ → ρ < 1 / b ^ n₀ →
      T ρ ≤ A * b ^ (-Real.log q / Real.log b) * ρ ^ (-Real.log q / Real.log b) := by
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  set β := -Real.log q / Real.log b with hβ
  have hbn : ∀ n : ℕ, 0 < b ^ n := fun n => pow_pos hb0 n
  intro ρ hρ hρρ₀
  have hρ1 : ρ ≤ 1 := hρρ₀.le.trans (div_le_one_of_le₀ (one_le_pow₀ hb.le) (hbn n₀).le)
  obtain ⟨m, hm1, hm2⟩ := S15.exists_scale_index one_pos hb hρ hρ1
  have hmn : n₀ ≤ m := by
    by_contra hlt
    push Not at hlt
    have : 1 / b ^ n₀ ≤ 1 / b ^ (m + 1) :=
      one_div_le_one_div_of_le (hbn _) (pow_le_pow_right₀ hb.le (by omega))
    linarith
  have hq_eq : q ^ m = (1 / b ^ m) ^ β := by
    rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv, Real.log_pow, hβ]
    have : -(↑m * Real.log b) * (-Real.log q / Real.log b) = Real.log (q ^ m) := by
      rw [Real.log_pow]; field_simp
    rw [this, Real.exp_log (pow_pos hq0 m)]
  have hlt : 1 / b ^ m ≤ b * ρ := by
    have e : 1 / b ^ m = b * (1 / b ^ (m + 1)) := by
      rw [pow_succ]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hm1.le hb0.le
  calc T ρ ≤ T (1 / b ^ m) := hmono _ _ hρ hm2
    _ ≤ A * q ^ m := hgeo m hmn
    _ = A * (1 / b ^ m) ^ β := by rw [hq_eq]
    _ ≤ A * (b * ρ) ^ β := by
        have hβ0 : 0 ≤ β := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq0.le hq1.le)) hlogb.le
        gcongr
    _ = A * b ^ β * ρ ^ β := by rw [Real.mul_rpow hb0.le hρ.le, mul_assoc]

open Classical in
/-- The window shell density about `x` (as `S20goShellAt`, with the constants named). -/
def S20modShells (A : ExtMetric (Space d)) (C : ℝ) (M₀ : ℕ) (x : Space d) : Prop :=
  ∀ M : ℕ, M₀ ≤ M →
    M ≤ 2 * ((Finset.range M).filter (fun i =>
      S15.AllArmAnnulus A (cbox x (1 / 64 ^ (M + 2 + i)))
        (obox x (64 * (1 / 64 ^ (M + 2 + i)))) univ univ C)).card

/-- **Lemma 13.13 at one point of one geodesic piece, explicit constants.** The endpoints lie
outside `obox x (1/64)`; `L` is the length of the piece. -/
theorem s20mod_occ_at {A : ExtMetric (Space d)} (hval : Continuous A.val)
    (hlen : A.IsLength) {J : ℝ → Space d} {c e : ℝ} (hJ : S20GeodesicPiece A J c e)
    {x : Space d} (hJce : J c ∉ obox x (1 / 64)) (hJee : J e ∉ obox x (1 / 64))
    {C : ℝ} (hC : 0 ≤ C) {M₀ : ℕ} (hdens : S20modShells A C M₀ x) :
    ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal L = A (J c, J e) ∧ ∀ ρ, 0 < ρ → ρ < s20modρ₀ M₀ →
      ∀ σ ∈ Icc c e, ∀ σ' ∈ Icc c e, J σ ∈ obox x ρ → J σ' ∈ obox x ρ →
        A (J σ, J σ') ≤
          ENNReal.ofReal (L * s20modBase ^ s20modβ C * ρ ^ s20modβ C) := by
  classical
  obtain ⟨hce, hJc, _hJcont, _hinj, hfin, hgeo⟩ := hJ
  obtain ⟨P, L, hL0, hPc, hPcont, hPfin, hspeed, hP0, hPL, hspan⟩ :=
    s20go_geodesic_arclength hval hlen hce hJc hfin hgeo
  have hAw : A.weighted (fun _ => (1 : ℝ)) continuous_const (fun _ => one_pos) = A :=
    S14.weighted_eq_self_of_one A hlen _ _ _ (fun _ => rfl)
  have hLdist : ENNReal.ofReal L = A (J c, J e) := by
    have h := hspeed 0 ⟨le_rfl, hL0⟩ L ⟨hL0, le_rfl⟩
    rw [hAw, hP0, hPL] at h
    rw [h, zero_sub, abs_neg, abs_of_nonneg hL0]
  refine ⟨L, hL0, hLdist, ?_⟩
  set n₁ : ℕ := 2 with hn₁
  have hout : ∀ y : Space d, y ∉ obox x (1 / 64) → ∀ k : ℕ,
      y ∉ obox x (64 * (1 / 64 ^ (n₁ + k))) := by
    intro y hy k hyb
    apply hy
    have hle : (64 : ℝ) * (1 / 64 ^ (n₁ + k)) ≤ 1 / 64 := by
      rw [hn₁, pow_add, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      have : (1 : ℝ) ≤ 64 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have := (s20_mem_obox_iff (by positivity)).mp hyb
    exact (s20_mem_obox_iff (by norm_num)).mpr (this.trans_le hle)
  set q : ℝ := s20modQ C with hqdef
  have hq0 : 0 < q := (s20modQ_bounds hC).1
  have hq1 : q < 1 := (s20modQ_bounds hC).2
  have hcontr : S15.shellContraction 1 1 C ≤ q := le_max_right _ _
  have hgeom : ∀ n : ℕ, 2 * max M₀ n₁ + 2 ≤ n →
      S15.visitSpan P L (cbox x (1 / ((64 : ℝ) ^ 4) ^ n)) ≤ L * q ^ n := by
    intro n hn
    have hn' : 2 * max M₀ n₁ + 2 ≤ 4 * n := by omega
    have hnest := S15.nested_shell_span_bound A (fun _ => (1 : ℝ)) continuous_const
      (fun _ => one_pos) (lower := 1) (upper := 1) (C := C) (L := L) (outerRatio := 64)
      (q := q) one_pos zero_le_one hC (by norm_num) hq0.le hcontr (fun _ => le_rfl)
      (fun _ => le_rfl) x (fun k => 1 / 64 ^ (n₁ + k)) (fun k => by positivity)
      (fun k => by
        rw [show n₁ + (k + 1) = (n₁ + k) + 1 by ring, pow_succ]
        field_simp
        exact le_rfl)
      (fun k => decide (S15.AllArmAnnulus A (cbox x (1 / 64 ^ (n₁ + k)))
        (obox x (64 * (1 / 64 ^ (n₁ + k)))) univ univ C))
      (fun _ => univ) (fun k hk => of_decide_eq_true hk) P hPc hPcont hPfin
      (fun k => ⟨by rw [hP0]; exact hout _ hJce k,
        by rw [hPL]; exact hout _ hJee k⟩) hspeed 0 (4 * n - n₁)
    have hcount := s20go_count (good := fun k => S15.AllArmAnnulus A (cbox x (1 / 64 ^ k))
      (obox x (64 * (1 / 64 ^ k))) univ univ C) (M₀ := M₀) (n₁ := n₁) (n := n)
      (fun M hM => by
        have := hdens M hM
        convert this using 3) hn'
    have hrad : (1 : ℝ) / 64 ^ (n₁ + (0 + (4 * n - n₁))) = 1 / ((64 : ℝ) ^ 4) ^ n := by
      rw [← pow_mul]
      congr 2
      have := le_max_right M₀ n₁
      omega
    rw [hrad] at hnest
    refine hnest.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    refine pow_le_pow_of_le_one hq0.le hq1.le ?_
    refine hcount.trans (le_of_eq ?_)
    congr 1
    ext k
    simp
  have hpow := s20mod_power (T := fun s => S15.visitSpan P L (cbox x s)) (b := (64 : ℝ) ^ 4)
    (A := L) (q := q) (by norm_num) hL0 hq0 hq1
    (fun s s' _ hss' => S15.visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono hss')) hgeom
  intro ρ hρ hρρ₀ σ hσ σ' hσ' hJσ hJσ'
  have hρ' : ρ < 1 / ((64 : ℝ) ^ 4) ^ (2 * max M₀ n₁ + 2) := by
    simpa [s20modρ₀, s20modBase, hn₁] using hρρ₀
  calc A (J σ, J σ') ≤ ENNReal.ofReal (S15.visitSpan P L (cbox x ρ)) :=
        hspan σ hσ σ' hσ' _ (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hJσ)
          (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hJσ')
    _ ≤ ENNReal.ofReal (L * s20modBase ^ s20modβ C * ρ ^ s20modβ C) :=
        ENNReal.ofReal_le_ofReal (hpow ρ hρ hρ')

/-! ### Sub-pieces and the occupation clause -/

theorem s20mod_piece_restrict {A : ExtMetric (Space d)} {J : ℝ → Space d} {c e a b : ℝ}
    (hJ : S20GeodesicPiece A J c e) (hca : c ≤ a) (hab : a < b) (hbe : b ≤ e) :
    S20GeodesicPiece A J a b := by
  obtain ⟨hce, hJc, hJcont, hinj, hfin, hgeo⟩ := hJ
  have hsub : Icc a b ⊆ Icc c e := Icc_subset_Icc hca hbe
  refine ⟨hab, ⟨hab.le, hJc.2.mono hsub⟩, hJcont.mono hsub, hinj.mono hsub, ?_,
    fun u v hau huv hvb => hgeo u v (hca.trans hau) huv (hvb.trans hbe)⟩
  refine ne_top_of_le_ne_top hfin ?_
  rw [← A.len_add J hca (hab.le.trans hbe), ← A.len_add J hab.le hbe]
  exact le_add_left le_self_add

/-- **Clause (iv) on one sample**, from the span cap on `{r ≤ 3}` (clause (iii)) and the window
shell density with constants `C, M₀` at every point of the occupation shell. -/
theorem s20mod_occ_clause {E : ExtMetric (Space d)} (hval : Continuous E.val)
    (hlen : E.IsLength) {A C : ℝ} (hC : 0 ≤ C) {M₀ : ℕ}
    (hsh : ∀ x ∈ s20cKocc d, S20modShells E C M₀ x)
    {J : ℝ → Space d} {c e : ℝ} (hJ : S20GeodesicPiece E J c e)
    (hJc4 : 4 ≤ s20Rad (J c)) (hJe4 : 4 ≤ s20Rad (J e))
    (hcap : ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
      E (J u, J v) ≤ ENNReal.ofReal A) :
    ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, J u ∈ s20cKocc d → J v ∈ s20cKocc d →
      (E (J u, J v)).toReal ≤ s20modOccM A C M₀ * dist (J u) (J v) ^ s20modβ C := by
  intro u hu v hv hJu hJv
  set x := J u with hx
  set β := s20modβ C with hβdef
  have hβ : 0 < β := s20modβ_pos hC
  set A' := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have hcap' : ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
      E (J u, J v) ≤ ENNReal.ofReal A' := fun u hu v hv h1 h2 =>
    (hcap u hu v hv h1 h2).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hxr : s20Rad x ≤ 23 / 8 := hJu.2
  have hyr : s20Rad (J v) ≤ 23 / 8 := hJv.2
  -- the far case and the trivial case
  have hfin : E (J u, J v) ≤ ENNReal.ofReal A' :=
    hcap' u hu v hv (by linarith) (by linarith)
  have hfinr : (E (J u, J v)).toReal ≤ A' := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rwa [ENNReal.toReal_ofReal hA'0] at this
  set δ := dist (J u) (J v) with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  have hρ₀ := s20modρ₀_pos M₀
  have hM : s20modOccM A C M₀ = A' * (s20modBase ^ β * 2 ^ β + (2 / s20modρ₀ M₀) ^ β) := rfl
  have hB0 : 0 ≤ s20modBase ^ β * 2 ^ β := by unfold s20modBase; positivity
  have hF0 : 0 ≤ (2 / s20modρ₀ M₀) ^ β := by positivity
  rcases le_or_gt (s20modρ₀ M₀ / 2) δ with hfar | hnear
  · -- far: the span cap
    rw [hM]
    have hδβ : 1 ≤ (2 / s20modρ₀ M₀) ^ β * δ ^ β := by
      rw [← Real.mul_rpow (by positivity) hδ0]
      apply Real.one_le_rpow _ hβ.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ₀]
      linarith
    calc (E (J u, J v)).toReal ≤ A' := hfinr
      _ ≤ A' * ((2 / s20modρ₀ M₀) ^ β * δ ^ β) := le_mul_of_one_le_right hA'0 hδβ
      _ ≤ A' * (s20modBase ^ β * 2 ^ β + (2 / s20modρ₀ M₀) ^ β) * δ ^ β := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hA'0
          have := Real.rpow_nonneg hδ0 β
          nlinarith
  · -- near: Lemma 13.13 on the sub-piece through the visits to `cbox x (1/16)`
    rcases eq_or_lt_of_le hδ0 with hδz | hδpos
    · have hxy : J u = J v := dist_eq_zero.mp hδz.symm
      rw [← hxy, E.self]
      simp only [ENNReal.toReal_zero]
      rw [← hδz, Real.zero_rpow hβ.ne', mul_zero]
    obtain ⟨hce, hJcurve, hJcont, hinj, hlenfin, hgeo⟩ := hJ
    have hfc : ContinuousOn (fun w => s20Rad (J w - x)) (Icc c e) :=
      (continuous_s20Rad d).comp_continuousOn (hJcont.sub continuousOn_const)
    have hcx : 1 / 16 < s20Rad (J c - x) := by
      have := s20mod_abs_rad_sub_le (J c) x
      rw [abs_le] at this
      linarith [this.2]
    have hex : 1 / 16 < s20Rad (J e - x) := by
      have := s20mod_abs_rad_sub_le (J e) x
      rw [abs_le] at this
      linarith [this.2]
    let S : Set ℝ := Icc c e ∩ (fun w => s20Rad (J w - x)) ⁻¹' Iic (1 / 16)
    have hSc : IsClosed S := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have huS : u ∈ S := ⟨hu, by
      show s20Rad (J u - x) ≤ 1 / 16
      rw [hx, sub_self]; simp [s20Rad]⟩
    have hSbb : BddBelow S := ⟨c, fun w hw => hw.1.1⟩
    have hSba : BddAbove S := ⟨e, fun w hw => hw.1.2⟩
    have hσ₀S : sInf S ∈ S := hSc.csInf_mem ⟨u, huS⟩ hSbb
    have hσ₁S : sSup S ∈ S := hSc.csSup_mem ⟨u, huS⟩ hSba
    set σ₀ := sInf S with hσ₀def
    set σ₁ := sSup S with hσ₁def
    have hσ₀le : ∀ w ∈ S, σ₀ ≤ w := fun w hw => csInf_le hSbb hw
    have hleσ₁ : ∀ w ∈ S, w ≤ σ₁ := fun w hw => le_csSup hSba hw
    have hcσ₀ : c ≤ σ₀ := hσ₀S.1.1
    have hσ₁e : σ₁ ≤ e := hσ₁S.1.2
    have hσ₀r : s20Rad (J σ₀ - x) = 1 / 16 := by
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hcσ₀
        (hfc.mono (Icc_subset_Icc le_rfl hσ₀S.1.2))
        (show (1 / 16 : ℝ) ∈ Icc (s20Rad (J σ₀ - x)) (s20Rad (J c - x)) from
          ⟨hσ₀S.2, hcx.le⟩)
      have hwS : w ∈ S := ⟨⟨hw.1, hw.2.trans hσ₀S.1.2⟩, le_of_eq hfw⟩
      have := le_antisymm hw.2 (hσ₀le w hwS)
      rw [← this]; exact hfw
    have hσ₁r : s20Rad (J σ₁ - x) = 1 / 16 := by
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hσ₁e
        (hfc.mono (Icc_subset_Icc hσ₁S.1.1 le_rfl))
        (show (1 / 16 : ℝ) ∈ Icc (s20Rad (J σ₁ - x)) (s20Rad (J e - x)) from
          ⟨hσ₁S.2, hex.le⟩)
      have hwS : w ∈ S := ⟨⟨hσ₁S.1.1.trans hw.1, hw.2⟩, le_of_eq hfw⟩
      have := le_antisymm (hleσ₁ w hwS) hw.1
      rw [← this]; exact hfw
    -- `v` is in the span, since `J v` is near `x`
    have hsupδ : s20Rad (J v - x) ≤ δ := by
      have h := s20mod_rad_le_norm (J v - x)
      rw [hδ, dist_comm, dist_eq_norm]
      exact h
    have hδsmall : δ < 1 / 16 := by
      have := s20modρ₀_le M₀
      linarith
    have hvS : v ∈ S := ⟨hv, by show s20Rad (J v - x) ≤ 1 / 16; linarith⟩
    have hσ₀u : σ₀ ≤ u := hσ₀le u huS
    have huσ₁ : u ≤ σ₁ := hleσ₁ u huS
    have hσ₀v : σ₀ ≤ v := hσ₀le v hvS
    have hvσ₁ : v ≤ σ₁ := hleσ₁ v hvS
    have hσ₀₁ : σ₀ < σ₁ := by
      rcases eq_or_lt_of_le (hσ₀u.trans huσ₁) with h | h
      · exfalso
        have hσx : J σ₀ = x := by
          rw [hx]; congr 1; linarith [hσ₀u, huσ₁, h]
        rw [hσx, sub_self] at hσ₀r
        simp [s20Rad] at hσ₀r
      · exact h
    have hpiece : S20GeodesicPiece E J σ₀ σ₁ :=
      s20mod_piece_restrict ⟨hce, hJcurve, hJcont, hinj, hlenfin, hgeo⟩ hcσ₀ hσ₀₁ hσ₁e
    have hout0 : J σ₀ ∉ obox x (1 / 64) := fun h => by
      have := (s20_mem_obox_iff (by norm_num)).mp h
      linarith
    have hout1 : J σ₁ ∉ obox x (1 / 64) := fun h => by
      have := (s20_mem_obox_iff (by norm_num)).mp h
      linarith
    have hxK : x ∈ s20cKocc d := hJu
    obtain ⟨L, hL0, hLdist, hocc⟩ := s20mod_occ_at hval hlen hpiece hout0 hout1 hC (hsh x hxK)
    -- the sub-piece length is capped
    have hσ0r3 : s20Rad (J σ₀) ≤ 3 := by
      have := s20mod_abs_rad_sub_le (J σ₀) x
      rw [abs_le] at this
      linarith [this.1]
    have hσ1r3 : s20Rad (J σ₁) ≤ 3 := by
      have := s20mod_abs_rad_sub_le (J σ₁) x
      rw [abs_le] at this
      linarith [this.1]
    have hLA : L ≤ A' := by
      have h1 := hcap' σ₀ ⟨hcσ₀, hσ₀₁.le.trans hσ₁e⟩ σ₁ ⟨hcσ₀.trans hσ₀₁.le, hσ₁e⟩ hσ0r3 hσ1r3
      rw [← hLdist] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hA'0).mp h1
    have h2δ : 2 * δ < s20modρ₀ M₀ := by linarith
    have hJv2 : J v ∈ obox x (2 * δ) := (s20_mem_obox_iff (by positivity)).mpr (by linarith)
    have hJu2 : J u ∈ obox x (2 * δ) := (s20_mem_obox_iff (by positivity)).mpr (by
      rw [← hx, sub_self]; simp [s20Rad]; positivity)
    have hb := hocc (2 * δ) (by positivity) h2δ u ⟨hσ₀u, huσ₁⟩ v ⟨hσ₀v, hvσ₁⟩ hJu2 hJv2
    have hbr : (E (J u, J v)).toReal ≤ L * s20modBase ^ β * (2 * δ) ^ β := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rwa [ENNReal.toReal_ofReal (by unfold s20modBase; positivity)] at this
    rw [hM]
    calc (E (J u, J v)).toReal ≤ L * s20modBase ^ β * (2 * δ) ^ β := hbr
      _ = L * (s20modBase ^ β * 2 ^ β) * δ ^ β := by
          rw [Real.mul_rpow (by norm_num) hδ0]; ring
      _ ≤ A' * (s20modBase ^ β * 2 ^ β + (2 / s20modρ₀ M₀) ^ β) * δ ^ β := by
          have := Real.rpow_nonneg hδ0 β
          gcongr
          linarith

end PositiveQMetric
