import MinkowskiContent.Boundary.Chain
import MinkowskiContent.Boundary.Series
import MinkowskiContent.Moments.Scale
import MinkowskiContent.Coarse.Joint
import HigherDimLQGMetric.Events.AnnulusDiameter

/-!
# Lemma 5.1 and (5.2): diameters of boxes and of connected unions of boxes (blueprint A §A5.1, §A5.2; packet MA-4)

Source: [MC] §5, Lemma 5.1 (first claim and (5.2)) and its proof; blueprint `blueprint/A.md` §A5.1–A5.2 (generalized to
`k`-rectangles, `k ≤ d`, as part B's I-A5 requests).

For a strong metric `D` at `(ξ, Q)` (`d ≥ 2`, `ξ > 0`), the fine field `X` of a white noise, a side vector `ℓ ≥ 0` with
`k = boxDim ℓ` non-flat directions, a margin `R > 0` and `0 < q < 2Q/ξ` with `χ(q) > k`:

* `lintegral_diamIn_box_rpow_lt_top` (**Lemma 5.1, one face**): `E[diam(box a ℓ; D_X^{nbhd a ℓ R})^q] < ∞`.
  Proof: dyadic ancestor chains (`Boundary/Chain.lean`); the level-`(n+1)` links are controlled by (4.7) with the
  template `obox 0 L` (`L > max ℓ`) at scale `2^{-(n+1)}` for `n ≥ n₀` (`L ≤ R 2^{n₀}`), the `2^{nk} · 2^d` links of a level
  by a union bound, `E Z_n^q ≤ C 2^{-χ(q)} (2^{k - χ(q)})^n`; the coarse level `n₀` by (4.6); the scales are summed with
  geometric weights (`lintegral_tsum_rpow_le`, every `q > 0`).
* `exists_lintegral_diamIn_box_le` (**(5.2), one face**): `E[diam(box a (r ℓ); D_X^{nbhd a (r ℓ) (r R)})^q] ≤ C r^{χ(q)}` for
  every corner `a` and `r ∈ (0, 1]` (MA-2's scaling–tilt lemma with `Φ(D) = diam(box 0 ℓ; D^{nbhd 0 ℓ R})`).
* `exists_lintegral_diamIn_union_le` (**Lemma 5.1 and (5.2) for connected unions**): for finitely many template boxes
  `box (b j) (ℓ j)` with preconnected union and `χ(q) > boxDim (ℓ j)`, uniformly in `z` and `r ∈ (0, 1]` and for every
  domain `U` containing the margin neighbourhoods,
  `E[diam(⋃_j box (z + r b_j) (r ℓ_j); D_X^U)^q] ≤ C r^{χ(q)}` (face chains, `le_sum_diam_of_isPreconnected`).

Also: Borel versions of internal diameters on length metrics (`exists_measurable_diamIn`) and their a.e.-measurability for
`D_X` (`aemeasurable_diamIn_fieldX`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Field (fieldX)

namespace MinkowskiContent.Boundary

variable {d : ℕ}

/-! ## Internal diameters: elementary facts and Borel versions -/

theorem internal_le_diamIn (D₀ : ContMetric d) (V : Set (Rd d)) {K : Set (Rd d)} {u v : Rd d} (hu : u ∈ K)
    (hv : v ∈ K) : D₀.internal V u v ≤ diamIn D₀ V K :=
  le_iSup₂_of_le (f := fun u (_ : u ∈ K) => ⨆ v ∈ K, D₀.internal V u v) u hu
    (le_iSup₂_of_le (f := fun v (_ : v ∈ K) => D₀.internal V u v) v hv le_rfl)

theorem diamIn_anti (D₀ : ContMetric d) {V V' : Set (Rd d)} (hVV' : V ⊆ V') (K : Set (Rd d)) :
    diamIn D₀ V' K ≤ diamIn D₀ V K :=
  iSup₂_le fun _ hu => iSup₂_le fun _ hv =>
    (D₀.internal_anti hVV' _ _).trans (internal_le_diamIn D₀ V hu hv)

theorem diamIn_mono_set (D₀ : ContMetric d) (V : Set (Rd d)) {K K' : Set (Rd d)} (hKK' : K ⊆ K') :
    diamIn D₀ V K ≤ diamIn D₀ V K' :=
  iSup₂_le fun _ hu => iSup₂_le fun _ hv => internal_le_diamIn D₀ V (hKK' hu) (hKK' hv)

/-- On length metrics, `diam(K; D^V)` agrees with a Borel function of `D` (`V` open, `K ⊆ V`). -/
theorem exists_measurable_diamIn {V K : Set (Rd d)} (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ Φ : ContMetric d → ℝ≥0∞, Measurable Φ ∧ ∀ D₀ : ContMetric d, D₀.IsLength → diamIn D₀ V K = Φ D₀ := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine ⟨fun _ => 0, measurable_const, fun D₀ _ => ?_⟩
    simp [diamIn, hK]
  · refine ⟨fun D₀ => ⨆ p : ℕ × ℕ, D₀.chainInf V (MinkowskiContent.Coarse.cseq K p.1)
      (MinkowskiContent.Coarse.cseq K p.2), ?_, fun D₀ hL => ?_⟩
    · exact Measurable.iSup fun p => (HigherDimLQGMetric.ContMetric.measurable_chainInf V).comp
        (f := fun D₀ : ContMetric d => (D₀, MinkowskiContent.Coarse.cseq K p.1, MinkowskiContent.Coarse.cseq K p.2))
        (measurable_id.prodMk measurable_const)
    · rw [diamIn, HigherDimLQGMetric.sphereDiam_eq_iSup_dense D₀ hL hV hKV (MinkowskiContent.Coarse.cseq_mem hK)
        (MinkowskiContent.Coarse.subset_closure_cseq K)]
      exact iSup_congr fun p => D₀.internal_eq_chainInf hL hV _ _

/-! ## Grid links inside the margin neighbourhood -/

/-- The `r`-scaled template `obox 0 L` around a point of the box stays in the margin neighbourhood when `r L ≤ R`. -/
theorem image_obox_subset_nbhd {a ℓ : Fin d → ℝ} {x : Rd d} (hx : x ∈ box a ℓ) {r L R : ℝ} (hr : 0 < r)
    (hrL : r * L ≤ R) : (fun v => r • v + x) '' HigherDimLFPP.DGZ.obox 0 L ⊆ nbhd a ℓ R := by
  rintro _ ⟨v, hv, rfl⟩ i
  have h1 := hv i
  have h2 := hx i
  have h0 : (0 : Rd d) i = 0 := rfl
  rw [h0, sub_zero, abs_lt] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h3 : r * v i < r * L := mul_lt_mul_of_pos_left h1.2 hr
  have h4 : -(r * L) < r * v i := by nlinarith [mul_lt_mul_of_pos_left h1.1 hr]
  constructor <;> linarith [h2.1, h2.2]

/-- The image of a template box under `x ↦ r x + rpt z` is the box with corner `z + r b` and sides `r ℓ`. -/
theorem image_box_affine {r : ℝ} (hr : 0 < r) (z b ℓ : Fin d → ℝ) :
    (fun x => r • x + rpt z) '' box b ℓ = box (z + r • b) (r • ℓ) := by
  rw [image_box hr]
  congr 1
  funext i; simp only [rpt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem aemeasurable_diamIn_fieldX (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {V K : Set (Rd d)}
    (hV : IsOpen V) (hKV : K ⊆ V) : AEMeasurable (fun ω => diamIn (D (fieldX P W ω)) V K) P := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_measurable_diamIn hV hKV
  exact (hΦ.comp (hD.measurable.comp (MinkowskiContent.Field.measurable_fieldX hW))).aemeasurable.congr
    ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => (hΦeq _ hω).symm)

/-- `(⨆ i, f i)^q ≤ Σ_i f i^q` integrated over a finite index type. -/
theorem lintegral_iSup_rpow_le_sum {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) P)
    {q : ℝ} (hq : 0 < q) : ∫⁻ ω, (⨆ i, f i ω) ^ q ∂P ≤ ∑ i, ∫⁻ ω, f i ω ^ q ∂P := by
  calc ∫⁻ ω, (⨆ i, f i ω) ^ q ∂P ≤ ∫⁻ ω, ∑ i, f i ω ^ q ∂P := by
        refine lintegral_mono fun ω => ?_
        exact (MinkowskiContent.Moments.iSup_rpow_le_tsum (fun i => f i ω) hq).trans
          (tsum_fintype (fun i => f i ω ^ q)).le
    _ = ∑ i, ∫⁻ ω, f i ω ^ q ∂P := lintegral_finsetSum' _ fun i _ => (hf i).pow_const q

/-- **Lemma 5.1 for one face** (unit scale): `E[diam(box a ℓ; D_X^{nbhd a ℓ R})^q] < ∞` for `0 < q < 2Q/ξ` with
`χ(q) > boxDim ℓ`. -/
theorem lintegral_diamIn_box_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) (a : Fin d → ℝ) {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {R : ℝ} (hR : 0 < R) {q : ℝ} (hq : 0 < q)
    (hq' : q < 2 * Q / ξ) (hk : (boxDim ℓ : ℝ) < chi ξ Q q) :
    ∫⁻ ω, diamIn (D (fieldX P W ω)) (nbhd a ℓ R) (box a ℓ) ^ q ∂P < ⊤ := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set N := nbhd a ℓ R with hNdef
  set B := box a ℓ with hBdef
  set k := boxDim ℓ with hkdef
  set χ := chi ξ Q q with hχdef
  have hBN : B ⊆ N := box_subset_nbhd a ℓ hR
  have hNo : IsOpen N := isOpen_nbhd a ℓ R
  have hNc : IsConnected N := isConnected_nbhd a hℓ hR
  have haN : rpt a ∈ N := rpt_mem_nbhd a hℓ hR
  -- the template of the links
  set L : ℝ := ∑ i, ℓ i + 1 with hLdef
  have hℓL : ∀ i, ℓ i < L := fun i => by
    have : ℓ i ≤ ∑ j, ℓ j := Finset.single_le_sum (f := ℓ) (fun j _ => hℓ j) (Finset.mem_univ i)
    linarith
  have hL0 : 0 < L := by
    have : 0 ≤ ∑ j, ℓ j := Finset.sum_nonneg fun j _ => hℓ j
    linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, L ≤ R * 2 ^ n₀ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / R) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rw [div_lt_iff₀ hR] at hn; linarith⟩
  set V₀ : Set (Rd d) := HigherDimLFPP.DGZ.obox 0 L with hV₀def
  have hV₀ : IsOpen V₀ := HigherDimLFPP.DGZ.isOpen_obox 0 L
  have h0V₀ : (0 : Rd d) ∈ V₀ := HigherDimLFPP.DGZ.mem_obox_self 0 hL0
  have hV₀c : IsConnected V₀ := ⟨⟨0, h0V₀⟩, (HigherDimLFPP.DGZ.convex_obox 0 L).isPreconnected⟩
  have hV₀b : Bornology.IsBounded V₀ := HigherDimLQGMetric.DGZ.isBounded_obox 0 L
  set v : (Fin d → Fin 2) → Rd d := fun ε => rpt fun i => ℓ i * ((ε i : ℕ) : ℝ) with hvdef
  have hv : ∀ ε, v ε ∈ V₀ := fun ε i => by
    have h0 : (0 : Rd d) i = 0 := rfl
    rw [h0, sub_zero]
    simp only [hvdef, rpt_apply]
    have hε : ((ε i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ε i).isLt
    have hε0 : (0 : ℝ) ≤ ((ε i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (mul_nonneg (hℓ i) hε0)]
    calc ℓ i * ((ε i : ℕ) : ℝ) ≤ ℓ i * 1 := mul_le_mul_of_nonneg_left hε (hℓ i)
      _ < L := by rw [mul_one]; exact hℓL i
  -- (4.7) for every offset
  have h47 : ∀ ε : Fin d → Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : Rd d,
      ∫⁻ ω, (D (fieldX P W ω)).internal ((fun x => r • x + z) '' V₀) (r • (0 : Rd d) + z) (r • v ε + z) ^ q ∂P ≤
        ENNReal.ofReal (C * r ^ χ) := fun ε =>
    MinkowskiContent.Moments.exists_lintegral_internal_scale_le hd hξ hD hW hV₀ hV₀c hV₀b h0V₀ (hv ε) hq hq'
  choose C hC0 hC using h47
  set C' : ℝ := ∑ ε, C ε with hC'def
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun ε _ => hC0 ε
  have hCC' : ∀ ε, C ε ≤ C' := fun ε => Finset.single_le_sum (f := C) (fun ε _ => hC0 ε) (Finset.mem_univ ε)
  -- grid points, radii, links
  set g : ℕ → (Fin d → ℕ) → Rd d := fun n m => rpt (subCorner a ℓ n m) with hgdef
  set r : ℕ → ℝ := fun n => ((2 : ℝ) ^ (n + 1))⁻¹ with hrdef
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hr1 : ∀ n, r n ≤ 1 := fun n => inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → (Fin d → ℕ) → (Fin d → Fin 2) → Ω → ℝ≥0∞, f = fun n m ε ω =>
      (D (fieldX P W ω)).internal ((fun x => r n • x + g n m) '' V₀) (r n • (0 : Rd d) + g n m)
        (r n • v ε + g n m) := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Ω → ℝ≥0∞, Z = fun n ω => ⨆ p : subIdx ℓ n × (Fin d → Fin 2), f n p.1 p.2 ω :=
    ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : Ω → ℝ≥0∞, Y = fun ω => ⨆ m : subIdx ℓ n₀,
      (D (fieldX P W ω)).internal N (g n₀ m) (rpt a) := ⟨_, rfl⟩
  -- measurability
  have hfm : ∀ n m ε, AEMeasurable (f n m ε) P := fun n m ε => by
    rw [hfdef]
    exact MinkowskiContent.Moments.aemeasurable_internal_fieldX hD hW
      (MinkowskiContent.Field.isOpen_image_affine (hr0 n).ne' (g n m) hV₀) _ _
  have hZm : ∀ n, AEMeasurable (Z n) P := fun n => by
    rw [hZdef]; exact AEMeasurable.iSup fun p => hfm n p.1 p.2
  have hYterm : ∀ m : subIdx ℓ n₀, AEMeasurable (fun ω => (D (fieldX P W ω)).internal N (g n₀ m) (rpt a)) P :=
    fun m => MinkowskiContent.Moments.aemeasurable_internal_fieldX hD hW hNo _ _
  have hYm : AEMeasurable Y P := by rw [hYdef]; exact AEMeasurable.iSup hYterm
  -- the deterministic chaining bound
  have hdet : ∀ᵐ ω ∂P, diamIn (D (fieldX P W ω)) N B ≤ 2 * (Y ω + ∑' j, Z (n₀ + j) ω) := by
    filter_upwards [MinkowskiContent.Field.ae_isLength_fieldX hD hW] with ω hω
    set D₀ := D (fieldX P W ω)
    have hY' : ∀ m ∈ subIdx ℓ n₀, D₀.internal N (rpt (subCorner a ℓ n₀ m)) (rpt a) ≤ Y ω := fun m hm => by
      rw [hYdef]
      exact le_iSup (fun m : subIdx ℓ n₀ => D₀.internal N (g n₀ m) (rpt a)) ⟨m, hm⟩
    have hZ' : ∀ n, n₀ ≤ n → ∀ m ∈ subIdx ℓ (n + 1),
        D₀.internal N (rpt (subCorner a ℓ (n + 1) m)) (rpt (subCorner a ℓ n fun i => m i / 2)) ≤ Z n ω := by
      intro n hn m hm
      set m' : Fin d → ℕ := fun i => m i / 2 with hm'def
      have hm' : m' ∈ subIdx ℓ n := div_two_mem_subIdx hm
      set ε : Fin d → Fin 2 := fun i => ⟨m i % 2, Nat.mod_lt _ two_pos⟩ with hεdef
      have hchild : rpt (subCorner a ℓ (n + 1) m) = r n • v ε + g n m' := by
        ext i
        simp only [hgdef, hvdef, hrdef, hεdef, rpt_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          subCorner_succ]
        rw [hm'def]
        ring
      have hzero : r n • (0 : Rd d) + g n m' = g n m' := by rw [smul_zero, zero_add]
      have hdom : (fun x => r n • x + g n m') '' V₀ ⊆ N := by
        refine image_obox_subset_nbhd (rpt_subCorner_mem hℓ hm') (hr0 n) ?_
        have h2 : R * 2 ^ n₀ ≤ R * 2 ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hR.le
        have h3 : (2 : ℝ) ^ (n + 1) * r n = 1 := mul_inv_cancel₀ (by positivity)
        nlinarith [hr0 n]
      calc D₀.internal N (rpt (subCorner a ℓ (n + 1) m)) (rpt (subCorner a ℓ n m'))
          = D₀.internal N (g n m') (r n • v ε + g n m') := by rw [hchild, D₀.internal_comm]
        _ ≤ D₀.internal ((fun x => r n • x + g n m') '' V₀) (g n m') (r n • v ε + g n m') :=
            D₀.internal_anti hdom _ _
        _ = f n m' ε ω := by rw [hfdef]; dsimp only; rw [hzero]
        _ ≤ Z n ω := by
            rw [hZdef]
            exact le_iSup (fun p : subIdx ℓ n × (Fin d → Fin 2) => f n p.1 p.2 ω) (⟨m', hm'⟩, ε)
    have hc : ContinuousOn (fun p => D₀.internal N p (rpt a)) B := by
      have h := D₀.continuousOn_internal hω hNo
      exact (h.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hBN hp, haN⟩)
    exact diam_le_of_grid_chain hℓ (D₀.internal N) (D₀.internal_triangle N) (D₀.internal_comm N) hY' hZ' hc
  -- moments of the coarse level
  have hYfin : ∫⁻ ω, Y ω ^ q ∂P < ⊤ := by
    rw [hYdef]
    refine (lintegral_iSup_rpow_le_sum hYterm hq).trans_lt (ENNReal.sum_lt_top.2 fun m _ => ?_)
    exact MinkowskiContent.Moments.lintegral_internal_fieldX_rpow_lt_top hd hξ hD hW hNo hNc
      (hBN (rpt_subCorner_mem hℓ m.2)) haN hq hq'
  -- moments of the links
  set b : ℝ := ((2 : ℝ) ^ χ)⁻¹ with hbdef
  have hb0 : 0 < b := inv_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)
  set κ : ℝ := (2 : ℝ) ^ k * b with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ < 1 := by
    rw [hκdef, hbdef, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk
  have hrχ : ∀ n, r n ^ χ = b ^ (n + 1) := fun n => by
    rw [hrdef, hbdef, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow]
  set A : ℝ := 2 ^ d * C' * b * κ ^ n₀ with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hZb : ∀ j, ∫⁻ ω, Z (n₀ + j) ω ^ q ∂P ≤ ENNReal.ofReal (A * κ ^ j) := by
    intro j
    obtain ⟨n, hn⟩ : ∃ n, n = n₀ + j := ⟨_, rfl⟩
    rw [← hn]
    calc ∫⁻ ω, Z n ω ^ q ∂P
        ≤ ∑ p : subIdx ℓ n × (Fin d → Fin 2), ∫⁻ ω, f n p.1 p.2 ω ^ q ∂P := by
          rw [hZdef]
          exact lintegral_iSup_rpow_le_sum (fun p : subIdx ℓ n × (Fin d → Fin 2) => hfm n p.1 p.2) hq
      _ ≤ ∑ _p : subIdx ℓ n × (Fin d → Fin 2), ENNReal.ofReal (C' * r n ^ χ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hfdef]
          refine (hC p.2 (r n) (hr0 n) (hr1 n) (g n p.1)).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCC' p.2) (by positivity))
      _ = ENNReal.ofReal (A * κ ^ j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, card_subIdx,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hrχ, hAdef, hκdef, hn]
          push_cast
          ring
  have hSfin : ∫⁻ ω, (∑' j, Z (n₀ + j) ω) ^ q ∂P < ⊤ :=
    (lintegral_tsum_rpow_le P (fun j => hZm (n₀ + j)) hq hκ0 hκ1 hA0 hZb).trans_lt ENNReal.ofReal_lt_top
  -- conclusion
  have hpt : ∀ᵐ ω ∂P, diamIn (D (fieldX P W ω)) N B ^ q ≤
      2 ^ q * (2 ^ q * (Y ω ^ q + (∑' j, Z (n₀ + j) ω) ^ q)) := by
    filter_upwards [hdet] with ω hω
    calc diamIn (D (fieldX P W ω)) N B ^ q ≤ (2 * (Y ω + ∑' j, Z (n₀ + j) ω)) ^ q :=
          ENNReal.rpow_le_rpow hω hq.le
      _ = 2 ^ q * (Y ω + ∑' j, Z (n₀ + j) ω) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ 2 ^ q * (2 ^ q * (Y ω ^ q + (∑' j, Z (n₀ + j) ω) ^ q)) := by
          gcongr
          exact MinkowskiContent.Moments.add_rpow_le_two_rpow_mul _ _ hq.le
  calc ∫⁻ ω, diamIn (D (fieldX P W ω)) N B ^ q ∂P
      ≤ ∫⁻ ω, 2 ^ q * (2 ^ q * (Y ω ^ q + (∑' j, Z (n₀ + j) ω) ^ q)) ∂P := lintegral_mono_ae hpt
    _ = 2 ^ q * (2 ^ q * (∫⁻ ω, Y ω ^ q ∂P + ∫⁻ ω, (∑' j, Z (n₀ + j) ω) ^ q ∂P)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top),
          lintegral_add_left' (hYm.pow_const q)]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
            (ENNReal.add_lt_top.2 ⟨hYfin, hSfin⟩))

/-- **(5.2) for one face**: `E[diam(box a (r ℓ); D_X^{nbhd a (r ℓ) (r R)})^q] ≤ C r^{χ(q)}` for every corner `a` and every
`r ∈ (0, 1]` (`0 < q < 2Q/ξ`, `χ(q) > boxDim ℓ`). -/
theorem exists_lintegral_diamIn_box_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {R : ℝ} (hR : 0 < R) {q : ℝ} (hq : 0 < q)
    (hq' : q < 2 * Q / ξ) (hk : (boxDim ℓ : ℝ) < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) (nbhd a (r • ℓ) (r * R)) (box a (r • ℓ)) ^ q ∂P ≤
        ENNReal.ofReal (C * r ^ chi ξ Q q) := by
  set V := nbhd (0 : Fin d → ℝ) ℓ R with hVdef
  set K := box (0 : Fin d → ℝ) ℓ with hKdef
  have hKV : K ⊆ V := box_subset_nbhd 0 ℓ hR
  obtain ⟨Φ', hΦ'm, hΦ'⟩ := exists_measurable_diamIn (isOpen_nbhd 0 ℓ R) hKV
  have hmono : ∀ D₁ D₂ : ContMetric d, D₁.IsLength → D₂.IsLength → ∀ b : ℝ,
      (∀ u ∈ V, ∀ v ∈ V, D₁.internal V u v ≤ ENNReal.ofReal (Real.exp b) * D₂.internal V u v) →
        diamIn D₁ V K ≤ ENNReal.ofReal (Real.exp b) * diamIn D₂ V K := fun D₁ D₂ _ _ b h =>
    iSup₂_le fun u hu => iSup₂_le fun v hv =>
      (h u (hKV hu) v (hKV hv)).trans (mul_le_mul_right (internal_le_diamIn D₂ V hu hv) _)
  obtain ⟨C, hC0, hC⟩ := MinkowskiContent.Coarse.scaling_tilt (Φ := fun D₀ => diamIn D₀ V K) hD hξ hW
    (isOpen_nbhd 0 ℓ R) (isBounded_nbhd 0 ℓ R) ⟨_, rpt_mem_nbhd 0 hℓ hR⟩ ⟨Φ', hΦ'm, hΦ'⟩ hmono
    (fun D₀ _ c hc => HigherDimLQGMetric.diamIn_smul hc D₀ V K) hq
  set E : ℝ≥0∞ := ∫⁻ ω, diamIn (D (fieldX P W ω)) V K ^ q ∂P with hEdef
  have hE : E ≠ ⊤ := (lintegral_diamIn_box_rpow_lt_top hd hξ hD hW 0 hℓ hR hq hq' hk).ne
  refine ⟨C * E.toReal, mul_nonneg hC0 ENNReal.toReal_nonneg, fun a r hr hr1 => ?_⟩
  have ht0 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  have hexp : Real.exp (-(-Real.log r)) = r := by rw [neg_neg, Real.exp_log hr]
  calc ∫⁻ ω, diamIn (D (fieldX P W ω)) (nbhd a (r • ℓ) (r * R)) (box a (r • ℓ)) ^ q ∂P
      = ∫⁻ ω, diamIn ((D (fieldX P W ω)).affine (Real.exp (-(-Real.log r))) (Real.exp_pos _).ne' (rpt a)) V K ^ q
          ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [HigherDimLQGMetric.diamIn_affine, hexp, hVdef, hKdef, image_nbhd_zero hr, image_box_zero hr]
    _ ≤ ENNReal.ofReal (C * Real.exp (-(-Real.log r * chi ξ Q q))) * E := hC (-Real.log r) ht0 (rpt a)
    _ = ENNReal.ofReal (C * E.toReal * r ^ chi ξ Q q) := by
        rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal
          ENNReal.toReal_nonneg, Real.rpow_def_of_pos hr]
        congr 1
        rw [show -(-Real.log r * chi ξ Q q) = Real.log r * chi ξ Q q by ring]
        ring

/-- **Lemma 5.1 and (5.2) for connected unions of boxes**: for finitely many template boxes `box (b j) (ℓ j)` with a
preconnected union, a margin `R > 0` and `0 < q < 2Q/ξ` with `χ(q) > boxDim (ℓ j)` for all `j`, there is `C` with
`E[diam(⋃_j box (z + r b_j) (r ℓ_j); D_X^U)^q] ≤ C r^{χ(q)}` for every translation `z`, every `r ∈ (0, 1]` and every
`U` containing the margin neighbourhoods `nbhd (z + r b_j) (r ℓ_j) (r R)`. -/
theorem exists_lintegral_diamIn_union_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {ι : Type*} [DecidableEq ι] (J : Finset ι) (b ℓ : ι → Fin d → ℝ)
    (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) {R : ℝ} (hR : 0 < R) (hconn : IsPreconnected (⋃ j ∈ J, box (b j) (ℓ j)))
    {q : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hk : ∀ j ∈ J, (boxDim (ℓ j) : ℝ) < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ U : Set (Rd d),
      (∀ j ∈ J, nbhd (z + r • b j) (r • ℓ j) (r * R) ⊆ U) →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) U (⋃ j ∈ J, box (z + r • b j) (r • ℓ j)) ^ q ∂P ≤
        ENNReal.ofReal (C * r ^ chi ξ Q q) := by
  have hex : ∀ j ∈ J, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) (nbhd a (r • ℓ j) (r * R)) (box a (r • ℓ j)) ^ q ∂P ≤
        ENNReal.ofReal (C * r ^ chi ξ Q q) := fun j hj =>
    exists_lintegral_diamIn_box_le hd hξ hD hW (hℓ j hj) hR hq hq' (hk j hj)
  choose! C hC0 hC using hex
  refine ⟨(J.card : ℝ) ^ q * ∑ j ∈ J, C j, mul_nonneg (by positivity) (Finset.sum_nonneg hC0),
    fun z r hr hr1 U hU => ?_⟩
  set F : ι → Set (Rd d) := fun j => box (z + r • b j) (r • ℓ j) with hFdef
  have hFconn : IsPreconnected (⋃ j ∈ J, F j) := by
    have h := hconn.image (fun x => r • x + rpt z)
      (by fun_prop : Continuous fun x : Rd d => r • x + rpt z).continuousOn
    rw [image_iUnion₂] at h
    simp only [image_box_affine hr] at h
    exact h
  -- the deterministic face-chain bound
  have hdet : ∀ ω, diamIn (D (fieldX P W ω)) U (⋃ j ∈ J, F j) ≤
      ∑ j ∈ J, diamIn (D (fieldX P W ω)) (nbhd (z + r • b j) (r • ℓ j) (r * R)) (F j) := fun ω => by
    set D₀ := D (fieldX P W ω)
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    refine (le_sum_diam_of_isPreconnected J F (fun j _ => isClosed_box _ _) hFconn (D₀.internal U)
      (D₀.internal_triangle U) hx hy).trans (Finset.sum_le_sum fun j hj => ?_)
    exact diamIn_anti D₀ (hU j hj) (F j)
  have hmeas : ∀ j ∈ J, AEMeasurable (fun ω => diamIn (D (fieldX P W ω))
      (nbhd (z + r • b j) (r • ℓ j) (r * R)) (F j) ^ q) P := fun j hj =>
    (aemeasurable_diamIn_fieldX hD hW (isOpen_nbhd _ _ _)
      (box_subset_nbhd _ _ (mul_pos hr hR))).pow_const q
  calc ∫⁻ ω, diamIn (D (fieldX P W ω)) U (⋃ j ∈ J, F j) ^ q ∂P
      ≤ ∫⁻ ω, (J.card : ℝ≥0∞) ^ q * ∑ j ∈ J,
          diamIn (D (fieldX P W ω)) (nbhd (z + r • b j) (r • ℓ j) (r * R)) (F j) ^ q ∂P := by
        refine lintegral_mono fun ω => ?_
        exact (ENNReal.rpow_le_rpow (hdet ω) hq.le).trans (MinkowskiContent.Moments.finset_sum_rpow_le _ _ hq)
    _ = (J.card : ℝ≥0∞) ^ q * ∑ j ∈ J, ∫⁻ ω,
          diamIn (D (fieldX P W ω)) (nbhd (z + r • b j) (r • ℓ j) (r * R)) (F j) ^ q ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum' _ hmeas]
    _ ≤ (J.card : ℝ≥0∞) ^ q * ∑ j ∈ J, ENNReal.ofReal (C j * r ^ chi ξ Q q) := by
        gcongr with j hj
        exact hC j hj (z + r • b j) r hr hr1
    _ = ENNReal.ofReal ((J.card : ℝ) ^ q * ∑ j ∈ J, C j * r ^ chi ξ Q q) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (hC0 j hj) (by positivity)),
          ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hq.le,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((J.card : ℝ) ^ q * (∑ j ∈ J, C j) * r ^ chi ξ Q q) := by
        rw [mul_assoc, Finset.sum_mul]

end Field

end MinkowskiContent.Boundary
