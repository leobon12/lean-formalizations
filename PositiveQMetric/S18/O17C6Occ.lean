import PositiveQMetric.S18.O17C6OccDefs
import PositiveQMetric.S18.O17C6OccDet

/-!
# O17C6-Occ: field 4's obligation O17C6 (the per-label occupation probability), corrected form

**Main result: `t18o17_F4O17C6In_holds : t18o17_T18F4O17C6In p`**, from `0 < Q p` alone, with no
named hypothesis: outside probability `q₅`, uniformly over labels `(z, r)`, every unit-speed
constrained `K_{0,R}`-geodesic with the `4r`-box about `z` inside `K_{0,R}`, `R/16`-far
ends outside the `4r`-box and `4r`-box visit span `≤ AH s_r(z)` satisfies the closed occupation condition
`T(B̄(x, δr)) ≤ Hm s_r(z) δ^βm` (both directions, all `δ ∈ (0,1]`) at every collar point `x` with
`|x - z|_∞ ≤ 5r/2` (the collar's inner part, which contains the contacts and last exits at `2r`).

Route (the S20-GeoOcc proof of Lemma 13.13 made quantitative at one scale, transported by exact
covariance):
* **radius one** (`t18o17_unit_bound`): T08-GA's all-point window density (`t08ga_density`,
  failure `≤ Cc e^{-M}` at window `M`, uniformly over canonical PreStrong rules, `C` fixed first)
  summed over the windows `M ≥ N + 2` gives: outside probability `Cc 2^{-(N+1)}`, every point of
  `2 ≤ |x|_∞ ≤ 5/2` has every window `M ≥ N + 2` half good, with connectors in `K_{0,1}`
  (`t18o17_window_le`: vertex shells about nearby sites, `S15.AllArmAnnulus.mono`);
* **to the label** (`t18o17_shellWin_label`): the canonical translation identity
  (`tl_canonical_shift`) and the rescaling profile (`I11RescalingProfile`) give, almost surely,
  `D_h(x, y) = κ E'_{T h}(r⁻¹(x - z), r⁻¹(y - z))` with `κ > 0`, `T = T_r ∘ T_z` law-preserving;
  the shells move by the homeomorphism (`t18pdc3aSh_allArm_transport`, `t18o17_shellWin_transport`);
* **one realization** (`t18o17_occ_of_shellWin`, `O17C6OccDet.lean`) on the window event and the
  almost-sure Euclidean continuity of the identity.

`Hm = AH / q^{n₀}`, `βm = -log q / log 64⁴`, `q = max(1/2, C/(1+C))`, `n₀ = N + 3` with
`Cc 2^{-N} < q₅`: deterministic, chosen after `q₅`, uniform over `(z, r)` and over `K`.

**The typed form (`t18o17_T18F4O17C6`) is false given one named hypothesis**
(`t18o17_typed_false_of_thickEnd`, from `T18O17ThickEndGeom`: thick geodesic ends inside collars,
expected for `0 < Q < √(2d)`): the typed hypotheses admit ends inside the collar (`R < 64r`), and
there the typed clause is a uniform power law for the distance from the end to Euclidean spheres
(`t18o17_typed_endpoint_forces`), which the paper's Lemma 13.13 gives only near fixed rational
endpoints with a random constant. It also asks the bound at outer-face points, whose balls leave
the span-controlled `4r`-box, and next to the boundary of `K_{0,R}`. Probes: `t18o17_consts_exist`
(the `∀ K` is not vacuous); consumer bridge `t18o17_box_sub_capped_of_label`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric S11

variable {d : ℕ}

/-! ## Radius one: T08-GA's windows give the label-scale shell window -/

open Classical in
/-- **T08-GA's window count bounds the count of annuli about `x`, constraint kept** (S20-GeoOcc's
`s20go_window_le` on `2 ≤ |x|_∞ ≤ 5/2`, without dropping the constraint `K_{0,1}`). -/
theorem t18o17_window_le (A : ExtMetric (Space d)) {C : ℝ} {x : Space d}
    (hx1 : 2 ≤ cubicalRadius (x - 0)) (hx2 : cubicalRadius (x - 0) ≤ 5 / 2) (M : ℕ) :
    {j ∈ s08gaWin 1 M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite 1 z j → S08GAVertexShell A C 1 z j)}.ncard ≤
      ((Finset.range M).filter (fun i =>
        S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (1 / 64 ^ (M + 2 + i)))
          (HigherDimLFPP.DGZ.obox x (64 * (1 / 64 ^ (M + 2 + i)))) univ
            (cappedConstraint (0 : Space d) 1) C)).card := by
  set Pj : ℤ → Prop := fun j => ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
    (s08gaSite 1 z j → S08GAVertexShell A C 1 z j) with hPj
  have hset : {j ∈ s08gaWin 1 M | Pj j} =
      ↑(((Finset.range M).image fun i : ℕ => s08gaTop 1 M - (i : ℤ)).filter Pj) := by
    ext j
    simp only [s08gaWin, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset, Set.ncard_coe_finset, Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  obtain ⟨z, hz, hsh⟩ := hi.2
  have hreq : (64 : ℝ) ^ (s08gaTop 1 M - (i : ℤ)) = 1 / 64 ^ (M + 2 + i) := by
    rw [t08ga_top_one, show -(M : ℤ) - 2 - (i : ℤ) = -((M + 2 + i : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  have hrsmall : (1 : ℝ) / 64 ^ (M + 2 + i) ≤ 1 / 4096 := by
    have : (4096 : ℝ) ≤ 64 ^ (M + 2 + i) := by
      calc (4096 : ℝ) = 64 ^ 2 := by norm_num
        _ ≤ 64 ^ (M + 2 + i) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) this
  rw [hreq] at hz
  have hsite : s08gaSite 1 z (s08gaTop 1 M - (i : ℤ)) := by
    have h1 := S15.cubicalRadius_sub_le x z 0
    have h2 := S15.cubicalRadius_sub_le z x 0
    have h3 := S15.cubicalRadius_sub_comm x z
    unfold s08gaSite
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hreq]
    linarith
  have hshell := (hsh hsite).1
  rw [hreq] at hshell
  exact S15.AllArmAnnulus.mono hshell (S15.cbox_subset_cbox_of_near hz)
    (S15.obox_subset_obox_of_near hz) le_rfl

open Classical in
/-- **The unit window event from T08-GA's counts at every window `≥ N + 2`.** -/
theorem t18o17_shellWin_unit_of_counts (A : ExtMetric (Space d)) {C : ℝ} {N : ℕ}
    (hc : ∀ n : ℕ, ∀ x ∈ cappedConstraint (0 : Space d) 1,
      N + n + 2 ≤ 2 * {j ∈ s08gaWin 1 (N + n + 2) | ∃ z : Space d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell A C 1 z j)}.ncard) :
    t18o17ShellWin A C 0 1 (N + 2) := by
  intro x hx1 hx2 M hM
  obtain ⟨n, rfl⟩ : ∃ n, M = N + n + 2 := ⟨M - N - 2, by omega⟩
  have hx1' : 2 ≤ cubicalRadius (x - 0) := by linarith
  have hx2' : cubicalRadius (x - 0) ≤ 5 / 2 := by linarith
  have hxK : x ∈ cappedConstraint (0 : Space d) 1 := ⟨by linarith, by linarith⟩
  exact (hc n x hxK).trans (Nat.mul_le_mul_left 2 (t18o17_window_le A hx1' hx2' (N + n + 2)))

/-- `e^{-k} ≤ 2^{-k}`. -/
theorem t18o17_exp_neg_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  rw [show -(k : ℝ) = (k : ℝ) * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le t08ga_exp_neg_one_lt.le k

open Classical in
/-- **The radius-one bound**: for every canonical PreStrong rule, the unit window event at
threshold `N + 2` fails with probability `≤ Cc 2^{-(N+1)}` (T08-GA's failure rates summed over
the windows `M ≥ N + 2`; outer measure, no measurability needed). -/
theorem t18o17_unit_bound (p : Parameters) {C Cc : ℝ}
    (hdens : ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
      ∀ M : ℕ, 2 ≤ M → i11Law p {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) 1,
        M ≤ 2 * {j ∈ s08gaWin 1 M | ∃ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell (i11Metric E' h) C 1 z j)}.ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(M : ℝ))))
    (hCc : 0 < Cc) {E' : Rule p} (hE' : Canonical p E') (hE'pre : PreStrong p E') (N : ℕ) :
    i11Law p {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 (N + 2)} ≤
      ENNReal.ofReal (Cc * (1 / 2) ^ (N + 1)) := by
  set s : ℕ → Set (Distribution p.d) := fun n => {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) 1,
      N + n + 2 ≤ 2 * {j ∈ s08gaWin 1 (N + n + 2) | ∃ z : Space p.d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (s08gaSite 1 z j → S08GAVertexShell (i11Metric E' h) C 1 z j)}.ncard} with hs
  have hsub : {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 (N + 2)} ⊆ ⋃ n, s n := by
    intro g hg
    by_contra hnot
    apply hg
    refine t18o17_shellWin_unit_of_counts (i11Metric E' g) (fun n => ?_)
    have : g ∉ s n := fun h => hnot (mem_iUnion.mpr ⟨n, h⟩)
    simpa [hs] using this
  have hterm : ∀ n : ℕ, i11Law p (s n) ≤
      ENNReal.ofReal (Cc * (1 / 2) ^ (N + 2) * (1 / 2) ^ n) := by
    intro n
    refine (hdens E' hE' hE'pre (N + n + 2) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← pow_add, show N + 2 + n = N + n + 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hCc.le
    exact_mod_cast t18o17_exp_neg_le (N + n + 2)
  have hsum : Summable fun n : ℕ => Cc * (1 / 2 : ℝ) ^ (N + 2) * (1 / 2) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc i11Law p {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 (N + 2)}
      ≤ i11Law p (⋃ n, s n) := measure_mono hsub
    _ ≤ ∑' n, i11Law p (s n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (Cc * (1 / 2) ^ (N + 2) * (1 / 2) ^ n) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n, Cc * (1 / 2 : ℝ) ^ (N + 2) * (1 / 2) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
    _ = ENNReal.ofReal (Cc * (1 / 2) ^ (N + 1)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        congr 1
        rw [pow_succ, pow_succ]
        ring

/-! ## Transport to the label -/

theorem t18o17_cubicalRadius_smul {v : Space d} {r : ℝ} (hr : 0 < r) :
    cubicalRadius (r⁻¹ • v) = r⁻¹ * cubicalRadius v := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (r⁻¹ • v) i) = r⁻¹ • (fun i : Fin d => v i) := by
    funext i; simp
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

open Classical in
/-- **The window event moves with the metric**: if `A(x, y) = κ B(r⁻¹(x - z), r⁻¹(y - z))`,
`κ > 0`, then `B`'s unit window event gives `A`'s window event at `(z, r)`. -/
theorem t18o17_shellWin_transport {A B : ExtMetric (Space d)} {κ : ℝ} (hκ : 0 < κ) {z : Space d}
    {r : ℝ} (hr : 0 < r)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (r⁻¹ • (x - z), r⁻¹ • (y - z)))
    {C : ℝ} {M₀ : ℕ} (h : t18o17ShellWin B C 0 1 M₀) : t18o17ShellWin A C z r M₀ := by
  set ψ : Space d ≃ₜ Space d :=
    (Homeomorph.addRight (-z)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')) with hψdef
  have hψ : ∀ w, ψ w = r⁻¹ • (w - z) := fun w => by
    rw [sub_eq_add_neg]; rfl
  have hψi : ∀ w (i : Fin d), ψ w i = r⁻¹ * (w i - z i) := fun w i => by
    rw [hψ]; simp
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  intro x hx1 hx2 M hM
  set x' : Space d := r⁻¹ • (x - z) with hx'def
  have hρx' : cubicalRadius (x' - 0) = r⁻¹ * cubicalRadius (x - z) := by
    rw [sub_zero, hx'def, t18o17_cubicalRadius_smul hr]
  have hx1' : 2 * 1 ≤ cubicalRadius (x' - 0) := by
    rw [hρx', mul_one, le_inv_mul_iff₀ hr]; linarith
  have hx2' : cubicalRadius (x' - 0) ≤ 5 * 1 / 2 := by
    rw [hρx', inv_mul_le_iff₀ hr]; linarith
  refine (h x' hx1' hx2' M hM).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have hx'i : ∀ k : Fin d, x' k = r⁻¹ * (x k - z k) := fun k => by simp [hx'def]
  set s : ℝ := (64 : ℝ) ^ (M + 2 + i) with hsdef
  have hs : 0 < s := by positivity
  refine t18pdc3aSh_allArm_transport A B ψ hκ (fun x y => by rw [hψ, hψ]; exact hAB x y)
    (H' := HigherDimLFPP.DGZ.cbox x' (1 / s)) (O' := HigherDimLFPP.DGZ.obox x' (64 * (1 / s)))
    (U' := univ) (K' := cappedConstraint (0 : Space d) 1) ?_ ?_ (fun _ _ => mem_univ _) ?_ hi.2
  · intro w hw k
    rw [hψi, hx'i, ← mul_sub, show w k - z k - (x k - z k) = w k - x k by ring, abs_mul,
      abs_of_pos hrinv]
    have := hw k
    calc r⁻¹ * |w k - x k| ≤ r⁻¹ * (r / s) := mul_le_mul_of_nonneg_left this hrinv.le
      _ = 1 / s := by field_simp
  · intro w hw k
    have := hw k
    rw [hψi, hx'i, ← mul_sub, show w k - z k - (x k - z k) = w k - x k by ring, abs_mul,
      abs_of_pos hrinv] at this
    have h2 : |w k - x k| < r * (64 * (1 / s)) := (inv_mul_lt_iff₀ hr).mp this
    calc |w k - x k| < r * (64 * (1 / s)) := h2
      _ = 64 * (r / s) := by ring
  · intro w
    have hρ : cubicalRadius (ψ w - 0) = r⁻¹ * cubicalRadius (w - z) := by
      rw [sub_zero, hψ, t18o17_cubicalRadius_smul hr]
    simp only [cappedConstraint, mem_ofPred_eq, hρ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [le_inv_mul_iff₀ hr] at h1; linarith
      · rw [inv_mul_le_iff₀ hr] at h2; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [le_inv_mul_iff₀ hr]; linarith
      · rw [inv_mul_le_iff₀ hr]; linarith

/-- **Exact covariance at a label**: for a canonical rule with a rescaling profile, almost surely
`D_h(x, y) = κ_h E'_{T h}(r⁻¹(x - z), r⁻¹(y - z))` on all pairs, with `κ_h > 0` and
`T = T_r ∘ T_z` (translation identity `tl_canonical_shift`, then the profile's dilation identity at
the shifted field, which is a.e. because `T_z` preserves the law). -/
theorem t18o17_label_covariance (p : Parameters) {D : Rule p} (hD : Canonical p D) {c : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (hcr : 0 < c r) {E' : Rule p}
    (hid : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      D h (r • x, r • y) = ENNReal.ofReal (c r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) *
          E' (s19NormalizedDilation p r h) (x, y)))
    (z : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∃ κ : ℝ, 0 < κ ∧ ∀ x y : Space p.d,
      i11Metric D h (x, y) = ENNReal.ofReal κ *
        i11Metric E' (s19NormalizedDilation p r (tlShift z h)) (r⁻¹ • (x - z), r⁻¹ • (y - z)) := by
  have hid' : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      D (tlShift z h) (r • x, r • y) = ENNReal.ofReal (c r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift z h) r 0)) *
          E' (s19NormalizedDilation p r (tlShift z h)) (x, y)) :=
    ae_of_ae_map (tl_measurable_shift z).aemeasurable (by rw [tl_map_shift p z]; exact hid)
  filter_upwards [tl_canonical_shift p hD z, hid'] with h hsh hdil
  set e1 := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z) with he1
  set e2 := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift z h) r 0) with he2
  refine ⟨e1 * (c r * e2), by positivity, fun x y => ?_⟩
  have hx : x = r • (r⁻¹ • (x - z)) + z := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hy : y = r • (r⁻¹ • (y - z)) + z := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  change D h (x, y) = _ * E' _ _
  conv_lhs => rw [hx, hy]
  rw [hsh, hdil, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul hcr.le]
  ring

/-- **The label window event fails with probability at most the unit one**, for the rule `E'`
of the rescaling profile at radius `r`. -/
theorem t18o17_shellWin_label (p : Parameters) {D : Rule p} (hD : Canonical p D) {c : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (hcr : 0 < c r) {E' : Rule p}
    (hid : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      D h (r • x, r • y) = ENNReal.ofReal (c r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) *
          E' (s19NormalizedDilation p r h) (x, y)))
    (z : Space p.d) (C : ℝ) (M₀ : ℕ) :
    i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) C z r M₀} ≤
      i11Law p {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 M₀} := by
  set T : Distribution p.d → Distribution p.d :=
    fun h => s19NormalizedDilation p r (tlShift z h) with hTdef
  have hTm : Measurable T :=
    (s19_measurable_normalizedDilation p r).comp (tl_measurable_shift z)
  have hTlaw : (i11Law p).map T = i11Law p := by
    rw [show T = s19NormalizedDilation p r ∘ tlShift z from rfl,
      ← Measure.map_map (s19_measurable_normalizedDilation p r) (tl_measurable_shift z),
      tl_map_shift p z, s19_map_normalizedDilation p hr]
  calc i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) C z r M₀}
      ≤ i11Law p (T ⁻¹' {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 M₀}) := by
        refine measure_mono_ae ((t18o17_label_covariance p hD hr hcr hid z).mono fun h hh hbad => ?_)
        obtain ⟨κ, hκ, hAB⟩ := hh
        intro hgood
        exact hbad (t18o17_shellWin_transport hκ hr hAB hgood)
    _ ≤ (i11Law p).map T {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 M₀} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 M₀} := by rw [hTlaw]

/-! ## The obligation, corrected form -/

/-- **O17C6, corrected form, PROVED from `0 < Q p`** (no named hypothesis). -/
theorem t18o17_F4O17C6In_holds (p : Parameters) : t18o17_T18F4O17C6In p := by
  intro hQ D hD hDpre c hc AH hAH q₅ hq₅
  obtain ⟨C, hC, Cc, hCc, hdens⟩ := t08ga_density (t08ga_localVertexShell p hQ)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < q₅ / Cc :=
    exists_pow_lt_of_lt_one (div_pos hq₅ hCc) (by norm_num)
  set M₀ : ℕ := N + 2 with hM₀
  set q := t18o17q C with hqdef
  have hq0 : 0 < q := t18o17q_pos C
  refine ⟨AH / q ^ t18o17n₀ M₀, t18o17β C, by positivity, t18o17β_pos hC, ?_⟩
  intro K hρ hHm hβm r hr z
  obtain ⟨hcr, E', hE'c, hE'p, hid⟩ := hc r hr
  -- almost sure continuity of the identity
  have H := S01.s09_xferS11InputsA_holds p hQ
    (S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ))
  have hcont : ∀ᵐ h ∂(i11Law p), Continuous (i11Metric D h).val := by
    filter_upwards [I13CanonicalBoundedBallsInput_holdsA H D hD] with h hh
    exact t08ga_continuous_val_of_mbb (D h) hh
  have hcont0 : i11Law p {h | ¬ Continuous (i11Metric D h).val} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hcont.mono fun h hh hn => hn hh)
  -- the deterministic implication
  have hsub : {ω : Distribution p.d | ¬ ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
      ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
      (∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * r →
        cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ AH * i11RawUnit p c r z ω) →
      R / 16 < cubicalRadius ((Q 0 : Space p.d) - z) →
      R / 16 < cubicalRadius ((Q L : Space p.d) - z) →
      4 * r < cubicalRadius ((Q 0 : Space p.d) - z) → 4 * r < cubicalRadius ((Q L : Space p.d) - z) →
      (∀ w : Space p.d, cubicalRadius (w - z) ≤ 4 * r → w ∈ cappedConstraint (0 : Space p.d) R) →
      t18o17_T18OccClauseInC6 p c K z r ω (fun τ => (Q τ : Space p.d)) L} ⊆
      {h | ¬ t18o17ShellWin (i11Metric D h) C z r M₀} ∪
        {h | ¬ Continuous (i11Metric D h).val} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨hwin, hval⟩ := hnot
    apply hω
    intro R L Q hgeo hunit hspan _ _ h0' hL' hbox
    have hu : 0 < i11RawUnit p c r z ω := mul_pos hcr (Real.exp_pos _)
    have hS : 0 ≤ AH * i11RawUnit p c r z ω := by positivity
    intro τ hτ hcol hx2 δ hδ hδ1
    have hx1 : 2 * r ≤ cubicalRadius ((Q τ : Space p.d) - z) := by
      have := hcol.1; rw [hρ] at this; exact this
    have hocc := t18o17_occ_of_shellWin hval hC hr hwin hS hgeo hunit hspan h0' hL' hbox hx1 hx2
      δ hδ hδ1
    have hfin : AH * i11RawUnit p c r z ω / q ^ t18o17n₀ M₀ * δ ^ t18o17β C =
        K.Hm * i11RawUnit p c r z ω * δ ^ K.βm := by
      rw [hHm, hβm]; ring
    refine ⟨fun t ht hball => ?_, fun t ht hball => ?_⟩
    · have := hocc τ hτ t ⟨hτ.1.trans ht.1, ht.2⟩ (by simp [hδ.le, hr.le, mul_nonneg])
        (hball t ⟨ht.1, le_rfl⟩)
      rw [← hfin]; exact this
    · have := hocc t ⟨ht.1, ht.2.trans hτ.2⟩ τ hτ (hball t ⟨le_rfl, ht.2⟩)
        (by simp [hδ.le, hr.le, mul_nonneg])
      rw [← hfin]; exact this
  calc _ ≤ i11Law p ({h | ¬ t18o17ShellWin (i11Metric D h) C z r M₀} ∪
          {h | ¬ Continuous (i11Metric D h).val}) := measure_mono hsub
    _ ≤ i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) C z r M₀} +
          i11Law p {h | ¬ Continuous (i11Metric D h).val} := measure_union_le _ _
    _ = i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) C z r M₀} := by rw [hcont0, add_zero]
    _ ≤ i11Law p {g | ¬ t18o17ShellWin (i11Metric E' g) C 0 1 M₀} :=
        t18o17_shellWin_label p hD hr hcr hid z C M₀
    _ ≤ ENNReal.ofReal (Cc * (1 / 2) ^ (N + 1)) :=
        t18o17_unit_bound p hdens hCc hE'c hE'p N
    _ ≤ ENNReal.ofReal q₅ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Cc * (1 / 2 : ℝ) ^ N < q₅ := by
          rw [lt_div_iff₀ hCc] at hN; linarith
        have h2 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        nlinarith [mul_le_mul_of_nonneg_left h2 hCc.le]

/-! ## Probes -/

/-- **Non-vacuity of `∀ K`**: for every `Hm, βm > 0` there is a C6 constant record with `ρc = 2`,
`K.Hm = Hm`, `K.βm = βm` (`h_nondeg` met by `ℓp = 3/Hm`, `αm = 1`). -/
theorem t18o17_consts_exist {Hm βm : ℝ} (hHm : 0 < Hm) (hβm : 0 < βm) :
    ∃ K : t18o17_T18C6Consts, K.ρc = 2 ∧ K.Hm = Hm ∧ K.βm = βm :=
  ⟨{ a_f := 1 / 4, b_f := 5, ρc := 2, Hm := Hm, αm := 1, βm := βm, ℓm := 3 / Hm, ℓp := 3 / Hm,
     a' := 1, b' := 1, A' := 1, rI := 1, rG := 1, Λ' := 1, wm := 5,
     h_af := by norm_num, h_band := by norm_num, h_mod := ⟨hHm, one_pos, le_rfl, hβm⟩,
     h_clk := ⟨by positivity, le_rfl⟩,
     h_nondeg := by rw [Real.rpow_one, mul_div_cancel₀ _ hHm.ne']; norm_num,
     h_thr := by norm_num, h_span := le_rfl, h_wm := by norm_num }, rfl, rfl, rfl⟩

/-- **What the typed clause asks at an end inside the collar** (the typed O17C6 admits such ends
when `R < 64 r`): at an end `P L` in the collar, §J's clause (backward half at `τ = L`) forces,
for every `δ ∈ (0,1]` with the start outside `B̄(P L, δ r)`, a point `y` on the Euclidean sphere
`‖y - P L‖ = δ r` with `A(y, P L) ≤ Hm s_r(z) δ^βm`: a power law with one deterministic constant
for the distance from an arbitrary geodesic end to small spheres. The paper's Lemma 13.13 gives
this only near fixed rational endpoints and with an almost surely finite random constant. -/
theorem t18o17_typed_endpoint_forces {p : Parameters} {c : ℝ → ℝ} {K : t18o17_T18C6Consts}
    {z : Space p.d} {r : ℝ} (hr : 0 < r) {ω : Distribution p.d} {A : ExtMetric (Space p.d)}
    {P : ℝ → Space p.d} {L : ℝ} (hL : 0 ≤ L) (hcont : ContinuousOn P (Icc 0 L))
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc 0 L)) (hocc : t18o17_T18OccClauseC6 p c K z r ω P L)
    (hend : P L ∈ t18o2Col K.ρc z r) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfar : δ * r ≤ ‖P 0 - P L‖) :
    ∃ y : Space p.d, ‖y - P L‖ = δ * r ∧
      A (y, P L) ≤ ENNReal.ofReal (K.Hm * i11RawUnit p c r z ω * δ ^ K.βm) := by
  have hδr : 0 < δ * r := mul_pos hδ hr
  have hfc : Continuous fun w : Space p.d => ‖w - P L‖ := continuous_norm.comp
    (continuous_id.sub continuous_const)
  set S : Set ℝ := Icc 0 L ∩ P ⁻¹' {w | δ * r ≤ ‖w - P L‖} with hSdef
  have hSc : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le continuous_const hfc)
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hL⟩, hfar⟩
  have hSb : BddAbove S := ⟨L, fun t ht => ht.1.2⟩
  set t := sSup S with htdef
  have htS : t ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  have hafter : ∀ s ∈ Ioc t L, ‖P s - P L‖ < δ * r := by
    intro s hs
    by_contra hge
    push Not at hge
    have : s ≤ t := le_csSup hSb ⟨⟨(htS.1.1).trans hs.1.le, hs.2⟩, hge⟩
    linarith [hs.1]
  have htL : t < L := by
    rcases (htS.1.2).lt_or_eq with h | h
    · exact h
    · exfalso
      have := htS.2
      simp only [mem_preimage, Set.mem_ofPred_eq] at this
      rw [h, sub_self, norm_zero] at this
      linarith
  have hT : IsClosed (Icc 0 L ∩ P ⁻¹' {w | ‖w - P L‖ ≤ δ * r}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le hfc continuous_const)
  have hsub : Ioc t L ⊆ Icc 0 L ∩ P ⁻¹' {w | ‖w - P L‖ ≤ δ * r} := fun s hs =>
    ⟨⟨(htS.1.1).trans hs.1.le, hs.2⟩, (hafter s hs).le⟩
  have htcl : t ∈ closure (Ioc t L) := by
    rw [closure_Ioc htL.ne]; exact ⟨le_rfl, htL.le⟩
  have htle : ‖P t - P L‖ ≤ δ * r := (closure_minimal hsub hT htcl).2
  have hball : ∀ s ∈ Icc t L, ‖P s - P L‖ ≤ δ * r := by
    intro s hs
    rcases hs.1.lt_or_eq with h | h
    · exact (hafter s ⟨h, hs.2⟩).le
    · rw [← h]; exact htle
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have htmem : t ∈ Icc 0 L := htS.1
  have hclause := (hocc L hLmem hend δ hδ hδ1).2 t htmem hball
  refine ⟨P t, le_antisymm htle htS.2, ?_⟩
  exact (S15.le_of_hasUnitSpeedOn hunit htmem hLmem htL.le).trans (ENNReal.ofReal_le_ofReal hclause)


/-- **Named hypothesis (thick geodesic ends in a collar; not proved here).** For the rule `D` with
profile `c`: there are `AH > 0` and `p₀ > 0` such that for every constant `H > 0` and exponent
`β > 0` some label `(z, r)` has, with probability `> p₀`, a geodesic admissible for §J8's O17C6
(constrained in some `K_{0,R}`, unit speed, Euclidean-continuous, `4r`-box span `≤ AH s_r(z)`,
`R/16`-far ends) whose end `Q L` lies in the collar `{2r ≤ |· - z|_∞ ≤ 4r}` and is slow at some
scale `δ ∈ (0,1]` with the start outside `B̄(Q L, δr)`: every point of the Euclidean sphere of
radius `δ r` about `Q L` is at `D`-distance `> H s_r(z) δ^β`. Expected for `0 < Q < √(2d)`:
ends at `α`-thick points with `Q - β/ξ < α < Q` (non-singular, exit distances `≈ ε^{ξ(Q-α)}`),
which the typed hypotheses admit since `R < 64 r` puts ends inside the collar. -/
def T18O17ThickEndGeom (p : Parameters) (D : Rule p) (c : ℝ → ℝ) : Prop :=
  ∃ AH : ℝ, 0 < AH ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ H β : ℝ, 0 < H → 0 < β →
    ∃ r : ℝ, 0 < r ∧ ∃ z : Space p.d,
      ENNReal.ofReal p₀ < i11Law p {ω | ∃ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
        ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L ∧
        HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) ∧
        ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L) ∧
        (∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * r →
          cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ AH * i11RawUnit p c r z ω) ∧
        R / 16 < cubicalRadius ((Q 0 : Space p.d) - z) ∧
        R / 16 < cubicalRadius ((Q L : Space p.d) - z) ∧
        2 * r ≤ cubicalRadius ((Q L : Space p.d) - z) ∧
        cubicalRadius ((Q L : Space p.d) - z) ≤ 4 * r ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * r ≤ ‖(Q 0 : Space p.d) - Q L‖ ∧
          ∀ y : Space p.d, ‖y - Q L‖ = δ * r →
            ENNReal.ofReal (H * i11RawUnit p c r z ω * δ ^ β) < (D ω).toExtMetric (y, Q L)}

/-- **The typed O17C6 is false for every canonical rule with thick geodesic ends in collars**
(given the named `T18O17ThickEndGeom`): at such an end the typed clause forces the sphere bound
of `t18o17_typed_endpoint_forces`, which the thick end violates. -/
theorem t18o17_typed_false_of_thickEnd {p : Parameters} (hQ : 0 < Q p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c)
    (hT : T18O17ThickEndGeom p D c) : ¬ t18o17_T18F4O17C6 p := by
  intro hO
  obtain ⟨AH, hAH, p₀, hp₀, hT⟩ := hT
  obtain ⟨Hm, βm, hHm, hβm, hK⟩ := hO hQ hD hDpre c hc AH hAH p₀ hp₀
  obtain ⟨K, hρ, hKH, hKβ⟩ := t18o17_consts_exist hHm hβm
  obtain ⟨r, hr, z, hlt⟩ := hT Hm βm hHm hβm
  have hle := hK K hρ hKH hKβ r hr z
  refine absurd (lt_of_lt_of_le hlt (le_trans (measure_mono ?_) hle)) (lt_irrefl _)
  rintro ω ⟨R, L, Q, hg, hu, hcont, hspan, h0, hL, hc1, hc2, δ, hδ, hδ1, hfar, hslow⟩ hall
  have hocc := hall R L Q hg hu hspan h0 hL
  have hend : (fun τ => (Q τ : Space p.d)) L ∈ t18o2Col K.ρc z r := by
    rw [hρ]
    exact ⟨hc1, by linarith⟩
  obtain ⟨y, hy, hDy⟩ := t18o17_typed_endpoint_forces hr hg.1.1 hcont hu hocc hend hδ hδ1 hfar
  rw [hKH, hKβ] at hDy
  exact absurd (lt_of_lt_of_le (hslow y hy) hDy) (lt_irrefl _)

/-- **Consumer bridge**: a label `z` with `R ≤ |z|_∞ ≤ 2R` (`T18PDc3aLabelAt`) and `16 r ≤ 3R`
(e.g. `r = 64^{j+1} ≤ εR` with `ε ≤ 3/16`) has its `4r`-box inside `K_{0,R}`. -/
theorem t18o17_box_sub_capped_of_label {z : Space d} {r R : ℝ} (hz1 : R ≤ cubicalRadius z)
    (hz2 : cubicalRadius z ≤ 2 * R) (hrR : 16 * r ≤ 3 * R) :
    ∀ w : Space d, cubicalRadius (w - z) ≤ 4 * r → w ∈ cappedConstraint (0 : Space d) R := by
  intro w hw
  have h1 := S15.cubicalRadius_sub_le w z 0
  have h2 := S15.cubicalRadius_sub_le z w 0
  have h3 := S15.cubicalRadius_sub_comm w z
  have hz : cubicalRadius (z - 0) = cubicalRadius z := by rw [sub_zero]
  have h4 : 0 ≤ cubicalRadius z := norm_nonneg _
  refine ⟨?_, ?_⟩ <;> linarith

end PositiveQMetric

#print axioms PositiveQMetric.t18o17_window_le
#print axioms PositiveQMetric.t18o17_unit_bound
#print axioms PositiveQMetric.t18o17_shellWin_transport
#print axioms PositiveQMetric.t18o17_label_covariance
#print axioms PositiveQMetric.t18o17_shellWin_label
#print axioms PositiveQMetric.t18o17_F4O17C6In_holds
#print axioms PositiveQMetric.t18o17_consts_exist
#print axioms PositiveQMetric.t18o17_typed_endpoint_forces
#print axioms PositiveQMetric.t18o17_typed_false_of_thickEnd
#print axioms PositiveQMetric.t18o17_box_sub_capped_of_label
