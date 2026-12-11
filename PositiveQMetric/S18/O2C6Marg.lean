import PositiveQMetric.S18.T18O2WMarginal

/-!
# O2C6-Marg: field 4's obligation O2C6 — the arm marginal at the C6 collector level `ρc = 2`

QAUDIT-9 §J8 item 2 asks for `t18o2w_marginal` (`S18/T18O2WMarginal.lean`, proved for
`0 < ρc ≤ 1/2`) with `h1 : ρc ≤ 1/2` replaced by `h1 : ρc ≤ 2`, and then for
`T18F4O2C6 := T18F4O2G` at `ρc = 2` with the C6 constants (§J1) and the environment
`T18ArmEnvC6 p D c K := T18O2ArmEnvW p D c (t18c6ToO2 K)` (§J3).

**Typing finding (§1).** `T18O2ArmEnvW` takes its constants as a `T18O2C5Consts`, whose band clause
`a_f < ρc ∧ 2ρc < b_f ∧ b_f < 1` forces `ρc < 1/2` (`o2c6_o2C5_rho_lt`). Hence
* §J8's literal statement (`∀ K : T18O2C5Consts, K.ρc = ρc → …` with `ρc ≤ 2`) holds at every
  `ρc ≥ 1/2`, in particular at `ρc = 2`, with no probability at all (`o2c6_marginal_asTyped_trivial`):
  at the C6 level it is vacuous;
* §J3's bridge `t18c6ToO2 : T18C6Consts → T18O2C5Consts` keeping `ρc` cannot exist
  (`o2c6_no_toO2`), so `T18ArmEnvC6` as written in §J3 does not elaborate.
`T18O2ArmEnvW` reads only five fields of its record (`ρc ℓp Hm αm ℓm`). The repair is to state the
environment on those five reals (`o2c6ArmEnv`; `T18O2ArmEnvW p D c K = o2c6ArmEnv … K.ρc K.ℓp K.Hm
K.αm K.ℓm`, `o2c6_armEnvW_iff`, by `Iff.rfl`) and `T18ArmEnvC6 K := o2c6ArmEnv … K.ρc K.ℓp K.Hm K.αm
K.ℓm` (`o2c6ArmEnvC6`).

**The marginal (§§2–5, PROVED from `0 < Q p`).** `o2c6_marginal`: for `0 < ρc ≤ 2` and `ℓp > 0`,
every failure level `q > 0` has `Hm αm ℓm` with `P(¬ o2c6ArmEnv … ρc ℓp Hm αm ℓm z r) ≤ q` at every
centre `z` and every radius `r > 0`. The proof is O2W-Marginal's; the only change is the scale-one
cube: the collar `{ρc ≤ ρ ≤ 2ρc}` lies in `cbox 0 4` (`o2c6_col_cbox`), whose diameter `8√d` is
still at most `C₀ = 16(√d + 1)` (`o2c6_norm_le_C₀`), so the barrier lemma `t18o2w_barrier_of_grid`
applies unchanged with the grid of radius `4` (failure `κ B 33^d 4/3`) and first moments at centres
of norm `≤ 4√d` (`o2c6_unit_uniform`). Rescaling, translation and recentring are reused verbatim
(`t18o2w_raw_zero`, `t18o2w_raw_translate`); the recentring step is restated on reals
(`o2c6_armEnv_of_raw`).

**The C6 forms (§6).** `T18O2C6Consts` is §J1's `T18C6Consts` verbatim (under O2's name, as
`T18O2C5Consts` copies `T18C5Consts`). `T18F4O2C6Local` is §J8's `T18F4O2C6` with that record and
`o2c6ArmEnvC6`; `o2c6_F4O2C6` proves it. `o2c6_F4O2C6_nondeg` adds what makes it non-vacuous
(`2 < Hm ℓp^αm`, i.e. `h_nondeg`, and an agreeing record exists), and `o2c6_F4O2C6_mono` is the
monotone form the assembly needs (§J8: `Hm` is the max of O2C6's and O17C6's).

Report: `planning/reports/O2C6-Marg.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §0. The C6 constants (QAUDIT-9 §J1, verbatim) -/

/-- **The C6 constants** — QAUDIT-9 §J1's `T18C6Consts` verbatim (field order and clauses), under
O2's name as `T18O2C5Consts` copies `T18C5Consts`: the band inverted (collar outside the bump),
`ρc = 2`, `h_nondeg` (the arm class contains collar crossings), `h_span : Λ' ≤ A'`,
`h_wm : 2ρc ≤ wm`. -/
structure T18O2C6Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af : 0 < a_f
  h_band : a_f < 1 / 2 ∧ ρc = 2 ∧ 2 * ρc < b_f ∧ b_f ≤ wm
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_nondeg : ρc < Hm * ℓp ^ αm
  h_thr : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : Λ' ≤ A'
  h_wm : 2 * ρc ≤ wm

/-- A C6 record with prescribed `Hm αm ℓm ℓp` (any values with `0 < Hm`, `0 < αm ≤ 1`,
`0 < ℓm ≤ ℓp`, `2 < Hm ℓp^αm`); the other fields are fixed admissible values
(`a_f = 1/4`, `b_f = wm = 5`, `βm = 1`, thresholds `1`). -/
def o2c6Consts (Hm αm ℓm ℓp : ℝ) (hH : 0 < Hm) (hα0 : 0 < αm) (hα1 : αm ≤ 1) (hℓm : 0 < ℓm)
    (hℓmp : ℓm ≤ ℓp) (hnd : 2 < Hm * ℓp ^ αm) : T18O2C6Consts where
  a_f := 1 / 4
  b_f := 5
  ρc := 2
  Hm := Hm
  αm := αm
  βm := 1
  ℓm := ℓm
  ℓp := ℓp
  a' := 1
  b' := 1
  A' := 1
  rI := 1
  rG := 1
  Λ' := 1
  wm := 5
  h_af := by norm_num
  h_band := ⟨by norm_num, rfl, by norm_num, le_rfl⟩
  h_mod := ⟨hH, hα0, hα1, one_pos⟩
  h_clk := ⟨hℓm, hℓmp⟩
  h_nondeg := hnd
  h_thr := ⟨one_pos, one_pos, one_pos, one_pos, one_pos⟩
  h_span := le_rfl
  h_wm := by norm_num

/-! ## §1. §J8's literal typing is vacuous at `ρc = 2` -/

/-- **Every record of O2-F4's constant type has `ρc < 1/2`** (its band `2ρc < b_f < 1`). -/
theorem o2c6_o2C5_rho_lt (K : T18O2C5Consts) : K.ρc < 1 / 2 := by
  obtain ⟨-, h2, h3⟩ := K.h_band
  linarith

/-- **§J3's bridge `t18c6ToO2` cannot exist**: no map from the C6 constants to O2-F4's constant type
keeps `ρc` (C6 has `ρc = 2`, O2-F4's type `ρc < 1/2`). So `T18ArmEnvC6 := T18O2ArmEnvW p D c
(t18c6ToO2 K)` does not elaborate; `o2c6ArmEnvC6` is its repair. -/
theorem o2c6_no_toO2 : ¬ ∃ f : T18O2C6Consts → T18O2C5Consts, ∀ K, (f K).ρc = K.ρc := by
  rintro ⟨f, hf⟩
  let K := o2c6Consts 3 1 1 1 (by norm_num) one_pos le_rfl one_pos le_rfl (by norm_num)
  have h := o2c6_o2C5_rho_lt (f K)
  rw [hf] at h
  change (2 : ℝ) < 1 / 2 at h
  norm_num at h

/-- **§J8's literal O2C6 is vacuous at `ρc ≥ 1/2`** (in particular at C6's `ρc = 2`):
`t18o2w_marginal`'s conclusion with `h1 : ρc ≤ 1/2` replaced by `ρc ≤ 2` holds at every
`ρc ≥ 1/2` for every rule `D` and every `c`, with no probabilistic input, because no record of
`T18O2C5Consts` has `K.ρc = ρc`. -/
theorem o2c6_marginal_asTyped_trivial (p : Parameters) (D : Rule p) (c : ℝ → ℝ) {ρc : ℝ}
    (h1 : 1 / 2 ≤ ρc) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ K : T18O2C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ T18O2ArmEnvW p D c K z r h} ≤ ENNReal.ofReal q := by
  intro q _
  refine ⟨1, 1, ℓp, one_pos, one_pos, le_rfl, hℓp, le_rfl, ?_⟩
  intro K hKρ _ _ _ _ _ _ _
  have := o2c6_o2C5_rho_lt K
  exact absurd hKρ (by linarith)

/-! ## §2. The environment on its five reals -/

/-- **O2-F4's weakest-form arm environment with its constants as reals**: `T18O2ArmEnvW`'s body,
reading `ρc ℓp Hm αm ℓm` directly (no constant record, so any collector level is allowed).
(i′) the pairwise lower barrier on the closed collar `t18o2Col ρc z r = {ρc r ≤ ρ ≤ 2ρc r}` and
(ii′) the crossing lower bound from the collector level to the outer level, both in the internal
metric of the collar of the field recentred on `∂B(z, r)`. -/
def o2c6ArmEnv (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ρc ℓp Hm αm ℓm : ℝ) (z : Space p.d)
    (r : ℝ) (h : Distribution p.d) : Prop :=
  (∀ a ∈ t18o2Col ρc z r, ∀ b ∈ t18o2Col ρc z r,
    ENNReal.ofReal (ℓp * c r * (‖a - b‖ / (Hm * r)) ^ (1 / αm)) ≤
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col ρc z r) (a, b)) ∧
  (∀ a b : Space p.d, cubicalRadius (a - z) = ρc * r → cubicalRadius (b - z) = 2 * ρc * r →
    ENNReal.ofReal (ℓm * c r) ≤
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col ρc z r) (a, b))

/-- `T18O2ArmEnvW` is `o2c6ArmEnv` at its record's five fields (definitionally). -/
theorem o2c6_armEnvW_iff {p : Parameters} {D : Rule p} {c : ℝ → ℝ} (K : T18O2C5Consts)
    (z : Space p.d) (r : ℝ) (h : Distribution p.d) :
    T18O2ArmEnvW p D c K z r h ↔ o2c6ArmEnv p D c K.ρc K.ℓp K.Hm K.αm K.ℓm z r h :=
  Iff.rfl

/-- **The C6 arm environment** (the repair of §J3's `T18ArmEnvC6`): `o2c6ArmEnv` at the C6
record's five fields, i.e. on the collar `t18o2Col 2 z r = {2r ≤ ρ ≤ 4r}`. -/
def o2c6ArmEnvC6 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18O2C6Consts) (z : Space p.d)
    (r : ℝ) (h : Distribution p.d) : Prop :=
  o2c6ArmEnv p D c K.ρc K.ℓp K.Hm K.αm K.ℓm z r h

/-! ## §3. The scale-one collar at `ρc ≤ 2` lies in the cube of radius `4` -/

/-- The unit collar lies in the cube of radius `4` when `ρc ≤ 2`. -/
theorem o2c6_col_cbox {d : ℕ} {ρc : ℝ} (h1 : ρc ≤ 2) {a : Space d}
    (ha : a ∈ t18o2Col ρc 0 1) : a ∈ HigherDimLFPP.DGZ.cbox 0 ((4 : ℕ) : ℝ) := by
  intro i
  have h2 := ha.2
  rw [sub_zero, mul_one] at h2
  have := t18o2w_abs_le_cr a i
  simp only [PiLp.zero_apply, sub_zero, Nat.cast_ofNat]
  linarith

/-- Two points of the cube of radius `4` are at Euclidean distance at most `8√d ≤ C₀ = 16(√d + 1)`
(so O2W-Marginal's barrier constant `C₀` needs no change). -/
theorem o2c6_norm_le_C₀ {d : ℕ} {a b : Space d}
    (ha : a ∈ HigherDimLFPP.DGZ.cbox 0 ((4 : ℕ) : ℝ))
    (hb : b ∈ HigherDimLFPP.DGZ.cbox 0 ((4 : ℕ) : ℝ)) : ‖a - b‖ ≤ 16 * (Real.sqrt d + 1) := by
  have h : ‖a - b‖ ≤ Real.sqrt d * 8 := by
    apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
    intro i
    have hai : |a i| ≤ 4 := by
      simpa only [PiLp.zero_apply, sub_zero, Nat.cast_ofNat] using ha i
    have hbi : |b i| ≤ 4 := by
      simpa only [PiLp.zero_apply, sub_zero, Nat.cast_ofNat] using hb i
    have := abs_sub (a i) (b i)
    linarith
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-! ## §4. Scale one, uniformly over canonical rules, at `ρc ≤ 2` -/

/-- **The scale-one environment at `0 < ρc ≤ 2`, uniformly over canonical rules**
(`t18o2w_unit_uniform` with the grid of radius `4` instead of `1`): given the transfer bundle and the
uniform estimates, for a clock ceiling `ℓp > 0` and a failure level `q > 0` there are `Hm > 0`,
`0 < αm ≤ 1` and `0 < ℓm ≤ ℓp` such that for **every** canonical rule `E'`,
`t18o2wRaw (E' g) ρc Hm αm ℓp ℓm 1 1 0` fails with probability `≤ q`. Constants:
`αm = (ξQ + 1 + ξ² + d + 2)⁻¹`, `κ = (q/2)/(B·33^d·4/3 + 1)`, `Hm = 16(√d + 1)(ℓp/κ)^{αm}`,
`ℓm = min ℓ ℓp` with `ℓ` the `(ρc, 2ρc)` annulus quantile at `q/2`. -/
theorem o2c6_unit_uniform {p : Parameters} (H : XferS11InputsA p) (est : UniformEstimates p)
    {ρc : ℝ} (h0 : 0 < ρc) (h1 : ρc ≤ 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ E' : Rule p, Canonical p E' →
        i11Law p {g | ¬ t18o2wRaw (E' g).toExtMetric ρc Hm αm ℓp ℓm 1 1 0} ≤
          ENNReal.ofReal q := by
  intro q hq
  have hd2 := i11_two_le_dim p
  have hξ := p.ξ.2
  have hQ := H.hQ
  set t : ℝ := (p.ξ.1 * Q p + 1) + p.ξ.1 ^ 2 with ht
  have ht0 : 0 < t := by positivity
  set β : ℝ := t + p.d + 2 with hβdef
  have hβ1 : 1 ≤ β := by
    have : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
    linarith
  have hβ : 0 < β := by linarith
  obtain ⟨Mc, hMc, hmom⟩ := i11_canonical_cross_momentA H est
  have hprof : ∀ s r : ℝ, 0 < s → s ≤ r →
      (1 : ℝ)⁻¹ * (s / r) ^ (p.ξ.1 * Q p + 1) ≤ i11PowProfile p s / i11PowProfile p r := by
    intro s r hs hsr
    have hr : 0 < r := hs.trans_le hsr
    simp only [i11PowProfile, inv_one, one_mul]
    rw [Real.div_rpow hs.le hr.le]
  obtain ⟨B, hB, hfirstU⟩ := t18o2w_firstMoment_uniform hd2 (i11Law p) id
    (i11_isNormalizedLGF_id p) p.ξ.1 (Q p) hξ (i11PowProfile p)
    (fun r hr => Real.rpow_pos_of_pos hr _) one_pos hprof hMc (Real.sqrt p.d * 4)
  set X : ℝ := B.toReal * (8 * ((4 : ℕ) : ℝ) + 1) ^ p.d * (4 / 3) with hX
  have hX0 : 0 ≤ X := by positivity
  set κ : ℝ := (q / 2) / (X + 1) with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨ℓ, hℓ, hcr⟩ := s21sq_canonical_annulus_uniformA H h0 (by linarith : ρc < 2 * ρc)
    (q / 2) (half_pos hq)
  set C₀ : ℝ := 16 * (Real.sqrt p.d + 1) with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀ * (ℓp / κ) ^ β⁻¹, β⁻¹, min ℓ ℓp, by positivity, inv_pos.mpr hβ,
    inv_le_one_of_one_le₀ hβ1, lt_min hℓ hℓp, min_le_right _ _, ?_⟩
  intro E' hE'
  have hB' : BorelRule E' := hE'.1
  have hm : ∀ (n : ℕ) (v : Fin p.d → ℤ),
      AEMeasurable (fun g => S13.cross (E' g).toExtMetric
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)) (i11Law p) :=
    fun n v => (i11_measurable_cross hB' _ _ _).aemeasurable
  have hfirst : ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid p.d 4 n,
      ∫⁻ g, (S13.cross (E' g).toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂(i11Law p) ≤
        B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t)) := by
    intro n v hv
    have hnorm := S13.dyadicGrid_norm_le hv
    push_cast at hnorm
    exact hfirstU (fun g => (E' g).toExtMetric)
      (fun r z => (i11_measurable_cross hB' z r.1 (2 * r.1)).aemeasurable)
      (fun r hr z => hmom E' hE' r hr z) ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
      (pow_le_one₀ (by norm_num) (by norm_num)) _ hnorm
  have hgrid := t18o2w_grid_bad_le (i11Law p) (fun g => (E' g).toExtMetric) t hm hfirst hκ
  have hgrid' : i11Law p {g | ¬ ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid p.d 4 n,
      ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ β) ≤
        S13.cross (E' g).toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)} ≤ ENNReal.ofReal (q / 2) := by
    refine hgrid.trans ?_
    rw [← ENNReal.ofReal_toReal hB.ne, ← ENNReal.ofReal_mul hκ.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hXe : κ * B.toReal * (8 * ((4 : ℕ) : ℝ) + 1) ^ p.d * (4 / 3) = κ * X := by
      rw [hX]; ring
    rw [hXe]
    have : κ * (X + 1) = q / 2 := by
      rw [hκdef]; field_simp
    nlinarith
  have hcr' := hcr E' hE'
  have hgeo : ∀ᵐ g ∂i11Law p, (E' g).toExtMetric.IsLength ∧
      ∀ {γ : ℝ → Space p.d}, (E' g).toExtMetric.IsCurve γ 0 1 →
        (E' g).toExtMetric.len γ 0 1 < ⊤ → ContinuousOn γ (Icc 0 1) := by
    filter_upwards [I13CanonicalBoundedBallsInput_holdsA H E' hE', xfer_ae_isLengthA H hE']
      with g hBg hLg
    refine ⟨hLg, fun {γ} hγ _ => ?_⟩
    have hval := (i11_unitSpeedGeodesic_of_balls (E' g) hLg hBg).1
    exact hval.comp_continuousOn hγ.2
  calc i11Law p {g | ¬ t18o2wRaw (E' g).toExtMetric ρc (C₀ * (ℓp / κ) ^ β⁻¹) β⁻¹ ℓp
        (min ℓ ℓp) 1 1 0}
      ≤ i11Law p ({g | ¬ ∀ n : ℕ, ∀ v ∈ S13.dyadicGrid p.d 4 n,
          ENNReal.ofReal (κ * ((2 : ℝ)⁻¹ ^ n) ^ β) ≤
            S13.cross (E' g).toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
              ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)} ∪
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = ρc → cubicalRadius y = 2 * ρc →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)}) := by
        refine measure_mono_ae (hgeo.mono fun g hg hbad => ?_)
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
        obtain ⟨hgood, hcross⟩ := hnot
        apply hbad
        refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
        · have ha' := o2c6_col_cbox h1 ha
          have hb' := o2c6_col_cbox h1 hb
          have hbar := t18o2w_barrier_of_grid (E' g) hg.1 hg.2 hβ hκ.le hgood ha'
            (o2c6_norm_le_C₀ ha' hb')
          refine le_trans (le_of_eq ?_) hbar
          congr 1
          set s := ‖a - b‖ with hs
          have hs0 : 0 ≤ s := norm_nonneg _
          have hk0 : 0 < (ℓp / κ) ^ β⁻¹ := by positivity
          rw [one_div, inv_inv, mul_one, mul_one, ← div_div,
            Real.div_rpow (div_nonneg hs0 hC₀.le) hk0.le,
            Real.rpow_inv_rpow (by positivity) hβ.ne']
          field_simp
          rfl
        · have hx : cubicalRadius a = ρc := by rw [← sub_zero a, ha, mul_one]
          have hy : cubicalRadius b = 2 * ρc := by rw [← sub_zero b, hb, mul_one]
          rw [mul_one]
          exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hcross a b hx hy)
    _ ≤ ENNReal.ofReal (q / 2) + ENNReal.ofReal (q / 2) :=
        (measure_union_le _ _).trans (add_le_add hgrid' hcr')
    _ = ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ## §5. Raw to recentred internal, monotonicity, and the marginal -/

/-- **The raw environment gives the environment on reals** (`t18o2w_armEnvW_of_raw` without the
constant record): on the Weyl-scaling event `D(t18wlRec r z h) = e^{−ξ h_r(z)} D_h` the unit
`c_r e^{ξ h_r(z)}` becomes `c_r`, and `D ≤ D[col]`. -/
theorem o2c6_armEnv_of_raw {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ρc ℓp Hm αm ℓm : ℝ}
    {z : Space p.d} {r : ℝ} {h : Distribution p.d}
    (hscale : (D (t18wlRec r z h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _))
    (hraw : t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm r (i11RawUnit p c r z h) z) :
    o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h := by
  set e := Real.exp (p.ξ.1 * -sphereAvg h r z) with he
  have he0 : 0 < e := Real.exp_pos _
  have hcancel : e * Real.exp (p.ξ.1 * sphereAvg h r z) = 1 := by
    rw [he, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  have hle : ∀ a b : Space p.d, ENNReal.ofReal e * (D h).toExtMetric (a, b) ≤
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col ρc z r) (a, b) := by
    intro a b
    have h1 := t18pdc3bR4_le_weightedDistOn (D (t18wlRec r z h)).toExtMetric (fun _ => (1 : ℝ))
      (t18o2Col ρc z r) (c := 1) (fun _ _ => le_rfl) a b
    have h2 : (D (t18wlRec r z h)).toExtMetric (a, b) =
        ENNReal.ofReal e * (D h).toExtMetric (a, b) := by
      rw [hscale, ExtMetric.scale_apply]
    rw [ENNReal.ofReal_one, one_mul, h2] at h1
    exact h1
  refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
  · refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl (hraw.1 a ha b hb)).trans (hle a b))
    rw [← ENNReal.ofReal_mul he0.le]
    congr 1
    unfold i11RawUnit
    calc ℓp * c r * (‖a - b‖ / (Hm * r)) ^ (1 / αm)
        = ℓp * c r * (‖a - b‖ / (Hm * r)) ^ (1 / αm) *
            (e * Real.exp (p.ξ.1 * sphereAvg h r z)) := by rw [hcancel, mul_one]
      _ = _ := by ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl (hraw.2 a b ha hb)).trans (hle a b))
    rw [← ENNReal.ofReal_mul he0.le]
    congr 1
    unfold i11RawUnit
    calc ℓm * c r = ℓm * c r * (e * Real.exp (p.ξ.1 * sphereAvg h r z)) := by
          rw [hcancel, mul_one]
      _ = _ := by ring

/-- **Larger `Hm` and smaller `ℓm` weaken the environment** (`t18o2w_armEnvW_mono` on reals). -/
theorem o2c6_armEnv_mono {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ρc ℓp Hm Hm' αm ℓm ℓm' : ℝ}
    {z : Space p.d} {r : ℝ} (hr : 0 < r) (hcr : 0 ≤ c r) {h : Distribution p.d}
    (hHpos : 0 < Hm) (hαpos : 0 < αm) (hℓp : 0 ≤ ℓp) (hH : Hm ≤ Hm') (hm : ℓm' ≤ ℓm)
    (henv : o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h) : o2c6ArmEnv p D c ρc ℓp Hm' αm ℓm' z r h := by
  refine ⟨fun a ha b hb => ?_, fun a b ha hb => ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (henv.1 a ha b hb)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (norm_nonneg _) (mul_pos (hHpos.trans_le hH) hr).le) ?_
      (one_div_pos.mpr hαpos).le) (mul_nonneg hℓp hcr)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hH hr.le)
  · exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm hcr))
      (henv.2 a b ha hb)

/-- **O2C6: the arm marginal at every collector level `0 < ρc ≤ 2`** (`t18o2w_marginal` with
`h1 : ρc ≤ 1/2` replaced by `h1 : ρc ≤ 2`, on the environment's five reals): for a canonical
`PreStrong` rule `D` with rescaling profile `c` (`0 < Q p`), a clock ceiling `ℓp > 0` and a failure
level `q > 0`, there are `Hm > 0`, `0 < αm ≤ 1` and `0 < ℓm ≤ ℓp` such that at every radius `r > 0`
and every centre `z`, `P(¬ o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r) ≤ q`. -/
theorem o2c6_marginal (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρc : ℝ}
    (h0 : 0 < ρc) (h1 : ρc ≤ 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p {h | ¬ o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h} ≤ ENNReal.ofReal q := by
  intro q hq
  have H := s21sq_xferA_of_pos p hQ
  have est : UniformEstimates p := _root_.PositiveQMetric.s09_uniformEstimates_holds p hQ
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hunif⟩ :=
    o2c6_unit_uniform H est h0 h1 hℓp q hq
  refine ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, ?_⟩
  intro r hr z
  calc i11Law p {h | ¬ o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h}
      ≤ i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm r
          (i11RawUnit p c r z h) z} := by
        refine measure_mono_ae ((t18wl_rec_eq_scale_ae p D hDpre).mono fun h hs hbad => ?_)
        intro hraw
        exact hbad (o2c6_armEnv_of_raw (hs r z) hraw)
    _ ≤ i11Law p {h | ¬ t18o2wRaw (D h).toExtMetric ρc Hm αm ℓp ℓm r
          (i11RawUnit p c r 0 h) 0} := t18o2w_raw_translate hD c hr z
    _ ≤ ENNReal.ofReal q := t18o2w_raw_zero hc hunif hr

/-- **§J8's literal O2C6** (`t18o2w_marginal` with `h1 : ρc ≤ 2`, the record still O2-F4's
`T18O2C5Consts`): proved, but vacuous for `ρc ≥ 1/2` (`o2c6_marginal_asTyped_trivial`); kept so
the literal text is discharged. -/
theorem o2c6_marginal_asTyped (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρc : ℝ}
    (h0 : 0 < ρc) (h1 : ρc ≤ 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ K : T18O2C5Consts, K.ρc = ρc → K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ T18O2ArmEnvW p D c K z r h} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hK⟩ :=
    o2c6_marginal p hQ hD hDpre hc h0 h1 hℓp q hq
  refine ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, ?_⟩
  intro K hKρ hKℓ hKH hKα hKm r hr z
  have e : {h | ¬ T18O2ArmEnvW p D c K z r h} =
      {h | ¬ o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h} := by
    ext h
    simp only [mem_ofPred_eq, o2c6_armEnvW_iff, hKρ, hKℓ, hKH, hKα, hKm]
  rw [e]
  exact hK r hr z

/-- **The marginal, monotone and non-degenerate form**: with `Hm₀ αm ℓm₀` chosen per `q`, every
`Hm ≥ Hm₀` and every `ℓm ≤ ℓm₀` keep the marginal at every centre and radius, and
`ρc < Hm₀ ℓp^{αm}` (so every `Hm ≥ Hm₀` satisfies C6's `h_nondeg`). -/
theorem o2c6_marginal_mono (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρc : ℝ}
    (h0 : 0 < ρc) (h1 : ρc ≤ 2) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q : ℝ, 0 < q → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
      ρc < Hm₀ * ℓp ^ αm ∧
      ∀ Hm ℓm : ℝ, Hm₀ ≤ Hm → ℓm ≤ ℓm₀ → ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p {h | ¬ o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨Hm₁, αm, ℓm₀, hHm₁, hα0, hα1, hℓm, hℓmp, hK⟩ :=
    o2c6_marginal p hQ hD hDpre hc h0 h1 hℓp q hq
  have hpow : 0 < ℓp ^ αm := Real.rpow_pos_of_pos hℓp _
  refine ⟨max Hm₁ ((ρc + 1) / ℓp ^ αm), αm, ℓm₀, lt_max_of_lt_left hHm₁, hα0, hα1, hℓm, hℓmp,
    ?_, ?_⟩
  · calc ρc < ρc + 1 := by linarith
      _ = (ρc + 1) / ℓp ^ αm * ℓp ^ αm := by field_simp
      _ ≤ max Hm₁ ((ρc + 1) / ℓp ^ αm) * ℓp ^ αm :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpow.le
  · intro Hm ℓm hHm hm r hr z
    have hcr : 0 ≤ c r := ((hc r hr).1).le
    have hsub : {h | ¬ o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h} ⊆
        {h | ¬ o2c6ArmEnv p D c ρc ℓp Hm₁ αm ℓm₀ z r h} :=
      fun h hbad henv => hbad (o2c6_armEnv_mono hr hcr hHm₁ hα0 hℓp.le
        ((le_max_left _ _).trans hHm) hm henv)
    exact (measure_mono hsub).trans (hK r hr z)

/-! ## §6. The C6 statement (§J8's `T18F4O2C6`, on the C6 record) -/

/-- **§J8's `T18F4O2C6`** (`T18F4O2G` at `ρc = 2`), with §J1's record (`T18O2C6Consts`) and the
repaired environment `o2c6ArmEnvC6` (§J3's `T18ArmEnvC6` does not elaborate, `o2c6_no_toO2`).
`K.ρc = 2` is a field of the record, so "agreeing" means in `ℓp Hm αm ℓm`. -/
def T18F4O2C6Local (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
    I11RescalingProfile p D c → ∀ ℓp : ℝ, 0 < ℓp →
    ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
      ∀ K : T18O2C6Consts, K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
        ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃ (fun h z J => o2c6ArmEnvC6 p D c K z ((64 : ℝ) ^ J) h)

/-- **O2C6, monotone and non-degenerate, at the C6 record and every radius**: per `q₃`, constants
`Hm₀ αm ℓm₀` with `2 < Hm₀ ℓp^{αm}` such that every C6 record with the same `ℓp αm`, `Hm ≥ Hm₀`
and `ℓm ≤ ℓm₀` has `P(¬ o2c6ArmEnvC6 … K z r) ≤ q₃` at every centre `z` and radius `r > 0`. -/
theorem o2c6_C6_mono (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ℓp : ℝ}
    (hℓp : 0 < ℓp) :
    ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
      2 < Hm₀ * ℓp ^ αm ∧
      ∀ K : T18O2C6Consts, K.ℓp = ℓp → K.αm = αm → Hm₀ ≤ K.Hm → K.ℓm ≤ ℓm₀ →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ o2c6ArmEnvC6 p D c K z r h} ≤ ENNReal.ofReal q₃ := by
  intro q₃ hq₃
  obtain ⟨Hm₀, αm, ℓm₀, hHm, hα0, hα1, hℓm, hℓmp, hnd, hK⟩ :=
    o2c6_marginal_mono p hQ hD hDpre hc (by norm_num : (0 : ℝ) < 2) le_rfl hℓp q₃ hq₃
  refine ⟨Hm₀, αm, ℓm₀, hHm, hα0, hα1, hℓm, hℓmp, hnd, ?_⟩
  intro K hKℓ hKα hKH hKm r hr z
  have e : {h | ¬ o2c6ArmEnvC6 p D c K z r h} =
      {h | ¬ o2c6ArmEnv p D c 2 ℓp K.Hm αm K.ℓm z r h} := by
    ext h
    simp only [mem_ofPred_eq, o2c6ArmEnvC6, K.h_band.2.1, hKℓ, hKα]
  rw [e]
  exact hK K.Hm K.ℓm hKH hKm r hr z

/-- **O2C6 in §J8's form, with its non-vacuity**: per `q₃`, constants `Hm αm ℓm` such that a C6
record agreeing with them exists (`2 < Hm ℓp^{αm}` gives `h_nondeg`), and every agreeing record has
every level good for the C6 arm environment. -/
theorem o2c6_F4O2C6_nondeg (p : Parameters) :
    0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
      I11RescalingProfile p D c → ∀ ℓp : ℝ, 0 < ℓp →
      ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm αm ℓm : ℝ, 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm ∧ ℓm ≤ ℓp ∧
        2 < Hm * ℓp ^ αm ∧
        (∃ K : T18O2C6Consts, K.ℓp = ℓp ∧ K.Hm = Hm ∧ K.αm = αm ∧ K.ℓm = ℓm) ∧
        ∀ K : T18O2C6Consts, K.ℓp = ℓp → K.Hm = Hm → K.αm = αm → K.ℓm = ℓm →
          ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃
            (fun h z J => o2c6ArmEnvC6 p D c K z ((64 : ℝ) ^ J) h) := by
  intro hQ D hD hDpre c hc ℓp hℓp q₃ hq₃
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hnd, hK⟩ :=
    o2c6_C6_mono p hQ hD hDpre hc hℓp q₃ hq₃
  refine ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hnd,
    ⟨o2c6Consts Hm αm ℓm ℓp hHm hα0 hα1 hℓm hℓmp hnd, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro K hKℓ hKH hKα hKm J z
  exact hK K hKℓ hKα hKH.ge hKm.le _ (zpow_pos (by norm_num) J) z

/-- **O2C6 PROVED in §J8's exact form** (`T18F4O2G` at `ρc = 2`, on the C6 record and the repaired
C6 environment). -/
theorem o2c6_F4O2C6 (p : Parameters) : T18F4O2C6Local p := by
  intro hQ D hD hDpre c hc ℓp hℓp q₃ hq₃
  obtain ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, -, -, hK⟩ :=
    o2c6_F4O2C6_nondeg p hQ hD hDpre c hc ℓp hℓp q₃ hq₃
  exact ⟨Hm, αm, ℓm, hHm, hα0, hα1, hℓm, hℓmp, hK⟩

end PositiveQMetric

end

#print axioms PositiveQMetric.T18O2C6Consts
#print axioms PositiveQMetric.o2c6Consts
#print axioms PositiveQMetric.o2c6_o2C5_rho_lt
#print axioms PositiveQMetric.o2c6_no_toO2
#print axioms PositiveQMetric.o2c6_marginal_asTyped_trivial
#print axioms PositiveQMetric.o2c6ArmEnv
#print axioms PositiveQMetric.o2c6_armEnvW_iff
#print axioms PositiveQMetric.o2c6ArmEnvC6
#print axioms PositiveQMetric.o2c6_col_cbox
#print axioms PositiveQMetric.o2c6_norm_le_C₀
#print axioms PositiveQMetric.o2c6_unit_uniform
#print axioms PositiveQMetric.o2c6_armEnv_of_raw
#print axioms PositiveQMetric.o2c6_armEnv_mono
#print axioms PositiveQMetric.o2c6_marginal
#print axioms PositiveQMetric.o2c6_marginal_asTyped
#print axioms PositiveQMetric.o2c6_marginal_mono
#print axioms PositiveQMetric.T18F4O2C6Local
#print axioms PositiveQMetric.o2c6_C6_mono
#print axioms PositiveQMetric.o2c6_F4O2C6_nondeg
#print axioms PositiveQMetric.o2c6_F4O2C6
