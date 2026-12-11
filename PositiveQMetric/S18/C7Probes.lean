import PositiveQMetric.S18.C7Toy
import PositiveQMetric.S18.T18F4Gate

/-!
# C7-Design, part 3: the radial order, the core's fields, and none of tonight's refutations applies

* **Radial order** (`c7_support_reachable`): every point of the signed support is joined to the
  contact level `ρ = 2r` by a radial segment inside `{r < ρ ≤ 2r}` — the discount is reachable from
  the contacts without meeting the charged shell `[r/2, r]` (contrast `audj2_shell_dichotomy`).
* **The core's fields** (`c7_core_fields`): C7's clauses give C6's retyped core at `rad = r/2`,
  `gm = 4` (support, contact ball, far ends, untouched inner shell), the ledger's `hposf` at radius
  `4r`, the untouched unit sphere and outer shell; other labels never touch them
  (`c7_other_label_misses`).
* **Refutations** —
  G4-Gate (`t18g_core_heligD_unfed`): entrance contacts lie on `A0` and every far gap crosses the
  collar from `A1` to `A0` inside `K` (`c7_entrance_on_A0`, `c7_far_gap_arm`);
  O1-Deep: the arm class contains radial crossings (`c7_radial_modulus`), and the zero profile
  fails (`c7_toy_zeroProfile_not`);
  O11/O12 `Λ'`: `0 < Λ'` (`c7_span_pos`);
  O17 ends: no occupation ball at the inner collar reaches an end (`c7_occ_ends_outside`);
  O2 singular points: the environment is O2C6's lower-bound pair with a proved marginal
  (`c7_armEnv_marginal`, `C7Defs.lean`);
  O3 domain: both charged shells lie in O3's annulus at `b = 64(√d b_f + 1)` (`c7_shells_in_domain`);
  O5 gaps: `c7_far_gap_arm`.
* **F-hbuff** (O1-Placed; superseded by O1-Box F1 and `T18C7CtrR`, QAUDIT-9 §K′): buffers disjoint
  from `tsupport f` are weight-`1` and every point is a safe endpoint (`c7_buffer_safe`, `c7_buffer_weight_one`); at the toy, the replacement route between the
  two contacts around the discount is admissible with cost `≤ 8` (`c7_toy_replacement`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section Probes

variable {d : ℕ}

/-! ## Cubical radius is a norm -/

theorem c7_cr_smul (c : ℝ) (x : Space d) : cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  rw [show (fun i => (c • x) i) = c • (fun i => x i) by funext i; simp, norm_smul,
    Real.norm_eq_abs]

theorem c7_cr_neg (x : Space d) : cubicalRadius (-x) = cubicalRadius x := by
  have := c7_cr_smul (-1) x
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

theorem c7_cr_tri (a b : Space d) : cubicalRadius a - cubicalRadius b ≤ cubicalRadius (a - b) :=
  c7_cr_sub_ge a b

/-! ## The radial order -/

/-- **The discount is reachable from the contacts without meeting the charged shell.** Under C7's
support clause, every support point `w` is joined to a point `v` of the contact level
`ρ(v − z) = 2r` by the segment `[w, v]`, along which `r < ρ ≤ 2r`. -/
theorem c7_support_reachable {f : Space d → ℝ} {z : Space d} {r : ℝ} (hr : 0 < r)
    (hsuppA : tsupport f ⊆ {w | r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < 2 * r})
    {w : Space d} (hw : w ∈ tsupport f) :
    ∃ v : Space d, cubicalRadius (v - z) = 2 * r ∧
      ∀ t ∈ Icc (0 : ℝ) 1, r < cubicalRadius (t18o11Seg w v t - z) ∧
        cubicalRadius (t18o11Seg w v t - z) ≤ 2 * r := by
  obtain ⟨h1, h2⟩ := hsuppA hw
  set ρw := cubicalRadius (w - z) with hρw
  have hρ0 : 0 < ρw := hr.trans h1
  refine ⟨z + (2 * r / ρw) • (w - z), ?_, fun t ht => ?_⟩
  · rw [add_sub_cancel_left, c7_cr_smul, abs_of_pos (by positivity), ← hρw,
      div_mul_cancel₀ _ hρ0.ne']
  · have heq : t18o11Seg w (z + (2 * r / ρw) • (w - z)) t - z =
        (1 + t * (2 * r / ρw - 1)) • (w - z) := by
      simp only [t18o11Seg]
      module
    have hk : 1 ≤ 2 * r / ρw := by rw [le_div_iff₀ hρ0]; linarith
    have hc0 : 1 ≤ 1 + t * (2 * r / ρw - 1) := by nlinarith [ht.1]
    rw [heq, c7_cr_smul, abs_of_pos (by linarith), ← hρw]
    refine ⟨by nlinarith, ?_⟩
    have : (1 + t * (2 * r / ρw - 1)) * ρw = ρw + t * (2 * r - ρw) := by
      field_simp
    rw [this]
    nlinarith [ht.1, ht.2]

/-! ## The core's fields and the untouched sets -/

/-- **C7's clauses give the retyped core's fields at `rad = r/2`, `gm = 4`, and the ledger's at
`4r`.** -/
theorem c7_core_fields {D : ExtMetric (Space d)} {ξ : ℝ} {f : Space d → ℝ} {z : Space d}
    {r wm m mO aI : ℝ} {P : ℝ → Space d} {L τ₀ : ℝ}
    (H : C7LabelClauses D ξ f z r wm m mO aI P L τ₀) :
    -- core `hsuppf` at `gm·rad = 2r`
    tsupport f ⊆ {x | cubicalRadius (x - z) < 4 * (r / 2)} ∧
    -- ledger `hposf` at radius `4r`
    (∀ w, 0 < f w → cubicalRadius (w - z) < 4 * r / 2) ∧
    -- core `hxfar`/`hyfar` at `gm = 4`, `rad = r/2` (C6's `2·gm·rad` and `max (2·gm·rad) (3·rad)`)
    2 * 4 * (r / 2) < cubicalRadius (P 0 - z) ∧
    max (2 * 4 * (r / 2)) (3 * (r / 2)) < cubicalRadius (P L - z) ∧
    -- untouched: the inner charged shell and the hole, the unit sphere, the outer shell
    (∀ w, cubicalRadius (w - z) ≤ r → f w = 0) ∧
    (∀ w, ‖w - z‖ = r → f w = 0) ∧
    (∀ w, 2 * r ≤ cubicalRadius (w - z) → f w = 0) ∧
    -- the connector ball's factor for C6's `hgw : 2·gm ≤ wm` at `wm := 2·wm`
    2 * 4 ≤ 2 * wm := by
  have hzero : ∀ w, ¬ (r < cubicalRadius (w - z) ∧ cubicalRadius (w - z) < 2 * r) → f w = 0 :=
    fun w hw => by
      by_contra hne
      exact hw (H.hsuppA (subset_tsupport f hne))
  refine ⟨fun x hx => ?_, fun w hw => ?_, ?_, ?_, fun w hw => hzero w (fun h => by linarith [h.1]),
    fun w hw => hzero w (fun h => by linarith [h.1, cubicalRadius_le_norm (w - z)]),
    fun w hw => hzero w (fun h => by linarith [h.2]), by linarith [H.hwm]⟩
  · have := (H.hsuppA hx).2; simp only [Set.mem_ofPred_eq]; linarith
  · have := (H.hsuppA (subset_tsupport f hw.ne')).2; linarith
  · linarith [H.hxfar]
  · exact max_lt (by linarith [H.hyfar]) (by linarith [H.hyfar, H.hr])

/-- **Other labels never touch a label's shells** (`hcolor` at C7's `wm ≥ 8`): with
`wm (r_i + r_j) < ρ(z_i − z_j)` and label `j`'s support inside `ρ(· − z_j) < 2 r_j`, label `j`'s
profile vanishes on label `i`'s ball `ρ(· − z_i) ≤ 8 r_i` (both charged shells, the collar, the unit
sphere). -/
theorem c7_other_label_misses {fj : Space d → ℝ} {zi zj : Space d} {ri rj wm : ℝ}
    (hri : 0 ≤ ri) (hrj : 0 ≤ rj) (hwm : 8 ≤ wm)
    (hcolor : wm * (ri + rj) < cubicalRadius (zi - zj))
    (hsuppj : tsupport fj ⊆ {w | cubicalRadius (w - zj) < 2 * rj}) {w : Space d}
    (hw : cubicalRadius (w - zi) ≤ 8 * ri) : fj w = 0 := by
  by_contra hne
  have h1 := hsuppj (subset_tsupport fj hne)
  simp only [Set.mem_ofPred_eq] at h1
  have h2 := c7_cr_tri (zi - zj) (zi - w)
  rw [show zi - zj - (zi - w) = w - zj by abel] at h2
  have h3 : cubicalRadius (zi - w) = cubicalRadius (w - zi) := by
    rw [← c7_cr_neg, neg_sub]
  nlinarith

/-! ## G4-Gate and O5: entrances are arm contacts, far gaps are arms -/

/-- **G4-Gate does not apply**: under the C7 contract, every entrance into the core's contact ball
`s18CBall z (4·(r/2))` is on the collector level, hence in `θ.A0` (the C5 record's core contact
was never on `A0`: `t18g_core_heligD_unfed`). -/
theorem c7_entrance_on_A0 {ξ : ℝ} {c : ℝ → ℝ} {K : T18C7Consts} {θ : T18PDc3bArmData d}
    {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ : ℝ}
    (hctr : T18C7Ctr ξ c K θ z r fL UL c₁) {P : ℝ → Space d} {σ τ : ℝ} (hστ : σ < τ)
    (hP : ContinuousOn P (Icc σ τ)) (hin : P τ ∈ s18CBall z (4 * (r / 2)))
    (hgap : ∀ s ∈ Ico σ τ, P s ∉ s18CBall z (4 * (r / 2))) : P τ ∈ θ.A0 := by
  have h := t18g_entrance_on_level hστ hP hin hgap
  apply hctr.hA0
  simp only [Set.mem_ofPred_eq, K.ρc_eq]
  rw [h]; ring

/-- **O5's far gaps are arms**: a gap starting at `ρ ≥ 4r` (C6's `2·gm·rad` at `gm = 4`,
`rad = r/2`) and ending in the contact ball contains a crossing of the collar from the outer level
(`⊆ θ.A1`) to the collector level (`⊆ θ.A0`) inside the collar (`⊆ θ.K`). -/
theorem c7_far_gap_arm {ξ : ℝ} {c : ℝ → ℝ} {K : T18C7Consts} {θ : T18PDc3bArmData d}
    {z : Space d} {r : ℝ} (hr : 0 < r) {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ : ℝ}
    (hctr : T18C7Ctr ξ c K θ z r fL UL c₁) {P : ℝ → Space d} {σ τ : ℝ} (hστ : σ ≤ τ)
    (hP : ContinuousOn P (Icc σ τ)) (hfar : 2 * 4 * (r / 2) ≤ cubicalRadius (P σ - z))
    (hin : P τ ∈ s18CBall z (4 * (r / 2))) :
    ∃ t₁ t₂ : ℝ, σ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ τ ∧ P t₁ ∈ θ.A1 ∧ P t₂ ∈ θ.A0 ∧
      ∀ s ∈ Icc t₁ t₂, P s ∈ θ.K := by
  have hg : ContinuousOn (fun s => cubicalRadius (P s - z)) (Icc σ τ) :=
    continuous_cubicalRadius.comp_continuousOn (hP.sub continuousOn_const)
  have hin' : cubicalRadius (P τ - z) ≤ 2 * r := by
    have := hin; simp only [s18CBall, Set.mem_ofPred_eq] at this; linarith
  obtain ⟨t₁, t₂, h1, h12, h2, hg1, hg2, hbetween⟩ :=
    audj2_cross_times_rev (r := 2 * r) (by linarith) hστ hg (by linarith) hin'
  have hρ := K.ρc_eq
  refine ⟨t₁, t₂, h1, h12, h2, hctr.hA1 ?_, hctr.hA0 ?_, fun s hs => hctr.hcollar ?_⟩
  · simp only [Set.mem_ofPred_eq, hρ]; rw [hg1]; ring
  · simp only [Set.mem_ofPred_eq, hρ]; rw [hg2]
  · obtain ⟨hs1, hs2⟩ := hbetween s hs
    simp only [Set.mem_ofPred_eq, hρ]
    exact ⟨hs1, by linarith⟩

/-! ## O1-Deep: the arm class is not empty -/

/-- The radial code `t ↦ ρc (1 + t) e` with clock `ℓ` (a collar crossing at unit scale). -/
def c7Radial (e : Space d) (ρc ℓ : ℝ) : S17.ArmCode (Space d) :=
  (⟨fun t => (ρc * (1 + (t : ℝ))) • e,
    ((continuous_const.mul (continuous_const.add continuous_subtype_val)).smul
      continuous_const)⟩, ℓ)

theorem c7_rpow_ge_self {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    x ≤ x ^ a := by
  rcases hx0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow ha0.ne']
  · have := Real.rpow_le_rpow_of_exponent_ge h hx1 ha1
    rwa [Real.rpow_one] at this

/-- **O1-Deep's empty class does not recur**: under C7's `h_nondeg` (`ρc ≤ H`, `ℓ ≤ H ρc`) and
`0 < α, β ≤ 1`, the radial collar crossing of clock `ℓ` satisfies C7's (13.16). -/
theorem c7_radial_modulus {e : Space d} (he : ‖e‖ = 1) {ρc ℓ H α β : ℝ} (hρc : 0 < ρc)
    (hℓ : 0 ≤ ℓ) (hH : ρc ≤ H) (hℓH : ℓ ≤ H * ρc) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : T18PDc3bModulusC7 H α β (c7Radial e ρc ℓ) := by
  have hnorm : ∀ s t : ℝ, ‖(ρc * (1 + t)) • e - (ρc * (1 + s)) • e‖ = ρc * |t - s| := by
    intro s t
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      show ρc * (1 + t) - ρc * (1 + s) = ρc * (t - s) by ring, abs_mul, abs_of_pos hρc]
  refine ⟨fun s t => ?_, fun δ hδ hδ1 t hball => ?_⟩
  · show ‖(ρc * (1 + (t : ℝ))) • e - (ρc * (1 + (s : ℝ))) • e‖ ≤ H * |(t : ℝ) - s| ^ α
    rw [hnorm]
    have h0 : 0 ≤ |(t : ℝ) - s| := abs_nonneg _
    have h1 : |(t : ℝ) - s| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
    calc ρc * |(t : ℝ) - s| ≤ H * |(t : ℝ) - s| := mul_le_mul_of_nonneg_right hH h0
      _ ≤ H * |(t : ℝ) - s| ^ α :=
          mul_le_mul_of_nonneg_left (c7_rpow_ge_self h0 h1 hα0 hα1) (hρc.le.trans hH)
  · have hb := hball t le_rfl
    change ‖(ρc * (1 + (t : ℝ))) • e - (ρc * (1 + ((0 : unitInterval) : ℝ))) • e‖ ≤ δ at hb
    rw [hnorm, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at hb
    show (t : ℝ) * ℓ ≤ H * δ ^ β
    have hδβ : δ ≤ δ ^ β := c7_rpow_ge_self hδ.le hδ1 hβ0 hβ1
    have ht : (t : ℝ) ≤ δ / ρc := by rw [le_div_iff₀ hρc]; linarith
    calc (t : ℝ) * ℓ ≤ δ / ρc * (H * ρc) :=
          mul_le_mul ht hℓH hℓ (div_nonneg hδ.le hρc.le)
      _ = H * δ := by field_simp
      _ ≤ H * δ ^ β := mul_le_mul_of_nonneg_left hδβ (hρc.le.trans hH)

/-- The C7 constants make the radial crossing at clock `ℓm` an element of the class's modulus. -/
theorem c7_consts_radial (K : T18C7Consts) {e : Space d} (he : ‖e‖ = 1) :
    T18PDc3bModulusC7 K.Hm K.αm K.βm (c7Radial e K.ρc K.ℓm) :=
  c7_radial_modulus he (by rw [K.ρc_eq]; norm_num) K.h_clk.1.le K.h_nondeg.1 K.h_nondeg.2
    K.h_mod.2.1 K.h_mod.2.2.1 K.h_mod.2.2.2.1 K.h_mod.2.2.2.2

/-! ## O11/O12: the span constant -/

/-- **`Λ' = −1` is excluded** (AUD-J-2 F-O11, `t18o11_noVisit`): the span clause's bound `Λ' u` at a
visited window is positive. -/
theorem c7_span_pos (K : T18C7Consts) {u : ℝ} (hu : 0 < u) : 0 < K.Λ' * u :=
  mul_pos K.h_span.1 hu

/-! ## O17: the ends are outside every occupation ball -/

/-- **O17's endpoint issue does not apply**: with the ends outside the `4r`-box (C7's `hxfar`), no
occupation ball `‖· − P τ‖ ≤ δ r` (`δ ≤ 1`) at an inner-collar point (`ρ ≤ 5r/2`) contains an end
— Lemma 13.13 is used away from the endpoints only. -/
theorem c7_occ_ends_outside {P : ℝ → Space d} {z : Space d} {r δ τ e : ℝ} (hr : 0 < r)
    (hδ1 : δ ≤ 1) (hend : 4 * r < cubicalRadius (P e - z))
    (hin : cubicalRadius (P τ - z) ≤ 5 * r / 2) : δ * r < ‖P e - P τ‖ := by
  have h1 := c7_cr_tri (P e - z) (P τ - z)
  rw [show P e - z - (P τ - z) = P e - P τ by abel] at h1
  have h2 := cubicalRadius_le_norm (P e - P τ)
  nlinarith

/-! ## O3: the charged shells lie in the locality domain -/

/-- **O3's domain contains both charged shells**: at the label radius `r = 64^{j+1}`, the cubical
shells from `r/2` to `8r` lie in the Euclidean annulus `[a·64^j, b·64^j]` with O3-F4's
`a = a_f/128` (`a_f < 1/2`) and `b = 64(√d·b_f + 1)` (`8 ≤ b_f`) (the C5 domain missed the outer
level: `t18o3_outerLevel_not_mem_ann`). -/
theorem c7_shells_in_domain (K : T18C7Consts) (z w : Space d) (j : ℤ)
    (h1 : (64 : ℝ) ^ (j + 1) / 2 ≤ cubicalRadius (w - z))
    (h2 : cubicalRadius (w - z) ≤ 8 * (64 : ℝ) ^ (j + 1)) :
    K.a_f / 128 * (64 : ℝ) ^ j ≤ ‖w - z‖ ∧
      ‖w - z‖ ≤ 64 * (Real.sqrt d * K.b_f + 1) * (64 : ℝ) ^ j := by
  have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hn := cubicalRadius_le_norm (w - z)
  have hs := norm_le_sqrt_mul_cubicalRadius (w - z)
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  obtain ⟨haf, -⟩ := K.h_band
  have hb8 := K.h_band.2.2.1
  rw [h64] at h1 h2
  constructor
  · have : K.a_f / 128 * (64 : ℝ) ^ j ≤ 64 * (64 : ℝ) ^ j / 2 := by
      have := K.h_af; nlinarith
    linarith
  · calc ‖w - z‖ ≤ Real.sqrt d * cubicalRadius (w - z) := hs
      _ ≤ Real.sqrt d * (8 * (64 * (64 : ℝ) ^ j)) := mul_le_mul_of_nonneg_left h2 hsq
      _ = (64 * (64 : ℝ) ^ j) * (Real.sqrt d * 8) := by ring
      _ ≤ (64 * (64 : ℝ) ^ j) * (Real.sqrt d * K.b_f + 1) := by
          have k1 : Real.sqrt d * 8 ≤ Real.sqrt d * K.b_f := mul_le_mul_of_nonneg_left hb8 hsq
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 64 * (Real.sqrt d * K.b_f + 1) * (64 : ℝ) ^ j := by ring

/-! ## F-hbuff (O1-Placed): replacement routes in buffers disjoint from the support -/

/-- A buffer disjoint from `tsupport f` carries weight `1`. -/
theorem c7_buffer_weight_one {f : Space d → ℝ} {U : Set (Space d)} (ξ : ℝ)
    (hU : Disjoint U (tsupport f)) : ∀ w ∈ U, Real.exp (-ξ * f w) = 1 := by
  intro w hw
  have : f w = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp hU hw (subset_tsupport f hne)
  rw [this, mul_zero, Real.exp_zero]

/-- **Every point of an open buffer disjoint from `tsupport f` is a safe deletion endpoint**
(`S17.restorationSafe f U = interior (U ∩ {f ≤ 0})`): C7's `hbuff` admits replacement routes and
endpoints anywhere in the buffer (the cost is internal to the buffer). The disjoint form is
STRONGER than C5/C6's `f ≤ 0` on buffers, not weaker; it is superseded by `T18C7CtrR` (O1-Box F1,
QAUDIT-9 §K′). -/
theorem c7_buffer_safe {f : Space d → ℝ} {U : Set (Space d)} (hUo : IsOpen U)
    (hU : Disjoint U (tsupport f)) : U ⊆ S17.restorationSafe f U := by
  intro x hx
  rw [S17.mem_restorationSafe_iff]
  refine ⟨U, hUo, hx, subset_rfl, fun y hy => ?_⟩
  have : f y = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp hU hy (subset_tsupport f hne)
  rw [this]

/-- The toy buffer: the open shell `63/32 < ρ < 8` around the discount. -/
def c7ToyBuffer (d : ℕ) : Set (Space d) :=
  {w | 63 / 32 < cubicalRadius (w - 0) ∧ cubicalRadius (w - 0) < 8}

theorem c7ToyBuffer_open : IsOpen (c7ToyBuffer d) := by
  have hc : Continuous fun w : Space d => cubicalRadius (w - 0) :=
    s18_continuous_cubicalRadius_sub 0
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem c7ToyBuffer_disjoint (ξ : ℝ) : Disjoint (c7ToyBuffer d) (tsupport (c7f (d := d) ξ)) := by
  rw [Set.disjoint_left]
  intro w hw hs
  have := (c7_tsupport ξ hs).2
  linarith [hw.1]

theorem c7_pt_mem_buffer (hd : 2 ≤ d) {a b : ℝ} (h : max |a| |b| = 2) :
    c7Pt hd a b ∈ c7ToyBuffer d := by
  show 63 / 32 < cubicalRadius (c7Pt hd a b - 0) ∧ cubicalRadius (c7Pt hd a b - 0) < 8
  rw [sub_zero, c7Pt_cr, h]
  norm_num

/-- **The paper's replacement routes are admissible under C7's contract (toy).** The two contacts
`∓2e₀` of the toy label lie in the open buffer `c7ToyBuffer`, which is disjoint from the support
(so they are safe endpoints and the route runs at weight `1`), and the replacement route around the
discount `−2e₀ → −2e₀ + 2e₁ → 2e₀ + 2e₁ → 2e₀` inside the buffer gives the restoration cost
`restorationEndpointCost ≤ 8 < ∞`. -/
theorem c7_toy_replacement (hd : 2 ≤ d) (ξ : ℝ) :
    c7Pt hd (-2) 0 ∈ S17.restorationSafe (c7f ξ) (c7ToyBuffer d) ∧
    c7Pt hd 2 0 ∈ S17.restorationSafe (c7f ξ) (c7ToyBuffer d) ∧
    (∀ w ∈ c7ToyBuffer d, Real.exp (-ξ * c7f ξ w) = 1) ∧
    S17.restorationEndpointCost (t18o11M d) (c7ToyBuffer d) (c7Pt hd (-2) 0) (c7Pt hd 2 0) ≤
      ENNReal.ofReal 8 := by
  have hdisj := c7ToyBuffer_disjoint (d := d) ξ
  have hm1 : c7Pt hd (-2) 0 ∈ c7ToyBuffer d := c7_pt_mem_buffer hd (by norm_num)
  have hm2 : c7Pt hd (-2) 2 ∈ c7ToyBuffer d := c7_pt_mem_buffer hd (by norm_num)
  have hm3 : c7Pt hd 2 2 ∈ c7ToyBuffer d := c7_pt_mem_buffer hd (by norm_num)
  have hm4 : c7Pt hd 2 0 ∈ c7ToyBuffer d := c7_pt_mem_buffer hd (by norm_num)
  refine ⟨c7_buffer_safe c7ToyBuffer_open hdisj hm1, c7_buffer_safe c7ToyBuffer_open hdisj hm4,
    c7_buffer_weight_one ξ hdisj, ?_⟩
  -- segments of the route stay at `ρ = 2`
  have hseg : ∀ (a b a' b' : ℝ), (∀ t ∈ Icc (0 : ℝ) 1,
      max |a + t * (a' - a)| |b + t * (b' - b)| = 2) →
      MapsTo (t18o11Seg (c7Pt hd a b) (c7Pt hd a' b')) (Icc 0 1) (c7ToyBuffer d) := by
    intro a b a' b' h t ht
    rw [c7_seg_pt]
    exact c7_pt_mem_buffer hd (h t ht)
  have e1 := t18o11_internal_le_seg (c7ToyBuffer d) ⟨_, hm1⟩ ⟨_, hm2⟩ (hseg _ _ _ _ fun t ht =>
    c7_max_eq_l (by rw [abs_eq (by norm_num)]; right; ring)
      (c7_abs_le (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])))
  have e2 := t18o11_internal_le_seg (c7ToyBuffer d) ⟨_, hm2⟩ ⟨_, hm3⟩ (hseg _ _ _ _ fun t ht =>
    c7_max_eq_r (c7_abs_le (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]))
      (by rw [abs_eq (by norm_num)]; left; ring))
  have e3 := t18o11_internal_le_seg (c7ToyBuffer d) ⟨_, hm3⟩ ⟨_, hm4⟩ (hseg _ _ _ _ fun t ht =>
    c7_max_eq_l (by rw [abs_eq (by norm_num)]; left; ring)
      (c7_abs_le (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])))
  have d1 : edist (c7Pt hd (-2) 0) (c7Pt hd (-2) 2) ≤ ENNReal.ofReal 2 :=
    (c7Pt_edist_le hd _ _ _ _).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have d2 : edist (c7Pt hd (-2) 2) (c7Pt hd 2 2) ≤ ENNReal.ofReal 4 :=
    (c7Pt_edist_le hd _ _ _ _).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have d3 : edist (c7Pt hd 2 2) (c7Pt hd 2 0) ≤ ENNReal.ofReal 2 :=
    (c7Pt_edist_le hd _ _ _ _).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  unfold S17.restorationEndpointCost
  set Y := (t18o11M d).pt '' c7ToyBuffer d
  have t1 := internalEDist_triangle Y ((t18o11M d).pt (c7Pt hd (-2) 0))
    ((t18o11M d).pt (c7Pt hd (-2) 2)) ((t18o11M d).pt (c7Pt hd 2 0))
  have t2 := internalEDist_triangle Y ((t18o11M d).pt (c7Pt hd (-2) 2))
    ((t18o11M d).pt (c7Pt hd 2 2)) ((t18o11M d).pt (c7Pt hd 2 0))
  refine t1.trans ((add_le_add (e1.trans d1) (t2.trans (add_le_add (e2.trans d2)
    (e3.trans d3)))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Probes

end PositiveQMetric

end

#print axioms PositiveQMetric.c7_support_reachable
#print axioms PositiveQMetric.c7_core_fields
#print axioms PositiveQMetric.c7_other_label_misses
#print axioms PositiveQMetric.c7_entrance_on_A0
#print axioms PositiveQMetric.c7_far_gap_arm
#print axioms PositiveQMetric.c7_radial_modulus
#print axioms PositiveQMetric.c7_consts_radial
#print axioms PositiveQMetric.c7_span_pos
#print axioms PositiveQMetric.c7_occ_ends_outside
#print axioms PositiveQMetric.c7_shells_in_domain
#print axioms PositiveQMetric.c7_buffer_weight_one
#print axioms PositiveQMetric.c7_buffer_safe
#print axioms PositiveQMetric.c7_toy_replacement
