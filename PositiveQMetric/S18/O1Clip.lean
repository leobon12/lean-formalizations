import PositiveQMetric.S18.O1ClipLocal
import PositiveQMetric.S18.O1Ann

/-!
# O1-Clip: the clipped annular events of the port menu — `o1clip_holds`

`o1clip_holds (p) (hpend : O1PendantInputAll p) : O1PortsClipInputAll p`.

Clauses (1)–(3) of `O1ClipData` (the clipped all-arm successes, their annular density at every eligible contact,
the fineness of the successful annuli) are **proved** here, uniformly in the placement; clause (4) (Lemma 13.16's
pendants at every contact, and one spare pendant) is the one named hypothesis `O1PendantInputAll`, stated almost
surely at every placement with the binders of `O1PortsClipInputAll`.

Route. The per-annulus event `o1clipEv` (crossing lower bound `a·s` + clipped core `≤ Hc` on the band clipped to
`K_{w, 8r} = {2r ≤ |x − w| ≤ 32r}`) gives Lemma 12.14's clipped all-arm connector deterministically
(`o1clip_allArm`, constant `C0 = 2 + Hc/a`), because on the band near the collector sphere `|x − w| = 2r` the clip
`K_{w,8r}` and the closed exterior `2r ≤ |x − w| < 5r` agree. The tail is uniform (`o1clip_ev_tail`); the constants
of Lemma 2.9 do not depend on the working predicate (`o1clip_denseUnif`), so the predicate may depend on the
placement; it is local (`o1clip_locality`). Density is applied to the shifted field `T_w h` (same law), whose
labels move back to `h` at rational centres (`o1clip_ev_shift`). The menu lists the levels `L − 2n … L − n` and
the grid indices of a box around `w` (`o1clipMenu`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15

/-! ## §1. The named pendant input -/

/-- The pendant clauses of `O1ClipData` at the placement `(w, r)`, tolerance `t·c(r)`. -/
def o1clipPendSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (t : ℝ)
    (w : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {h | (∀ x ∈ o1portsPts (o1pContacts p D c c₁ K₀ w r h), ∀ G : Set (Space p.d), IsOpen G → x ∈ G →
      O1PendantAt (E (t18wlRec r w h)).toExtMetric w r (t * c r) x G) ∧
    ∃ x, O1PendantAt (E (t18wlRec r w h)).toExtMetric w r (t * c r) x univ}

/-- **The named input: Lemma 13.16's pendants** (`O1ClipData.pend`, `O1ClipData.spare`), almost surely at every
placement, with the binders of `O1PortsClipInputAll`. -/
def O1PendantInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ t : ℝ, 0 < t → ∀ (v : ℤ → Space p.d) (σ : ℤ), ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∀ᵐ h ∂i11Law p,
        h ∈ o1clipPendSet p D E c c₁ K₀ t (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))

/-! ## §2. The menu -/

section Menu

variable {d : ℕ}

/-- The clipped annulus at a rational centre `q` and level `j`: hole `|· − q| ≤ 64^j`, outer radius
`64·(2·64^j)`, working set `64^j/2 < |· − q| < 129·64^j`. -/
def o1clipGeom (q : Fin d → ℚ) (j : ℤ) : S16ClippedAnnulusGeometry d where
  center := q
  innerRadius := (64 : ℝ) ^ j
  outerRadius := 64 * (2 * (64 : ℝ) ^ j)
  inner_pos := zpow_pos (by norm_num) j
  inner_lt_outer := by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; linarith
  working := obox (ratPt q) (129 * (64 : ℝ) ^ j) \ cbox (ratPt q) ((64 : ℝ) ^ j / 2)
  working_open := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _)
  band_subset_working := fun z hz => by
    have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have e : HigherDimLQGMetric.DGZ.linfDist (ratPt q) z = cubicalRadius (z - ratPt q) := rfl
    rw [e] at hz
    refine ⟨(o1clip_mem_obox_iff (by positivity)).2 (by linarith [hz.2]), fun hc => ?_⟩
    rw [o1clip_mem_cbox_iff (by positivity)] at hc
    linarith [hz.1]

theorem o1clip_radial (g : S16ClippedAnnulusGeometry d) (x : Space d) :
    g.radial x = cubicalRadius (x - ratPt g.center) := rfl

/-- The grid point of index `g` at level `j` near `w`. -/
def o1clipQ (w : Space d) (j : ℤ) (g : Fin d → ℤ) : Fin d → ℚ :=
  fun i => o1annDelta d j * ((round (w i / (o1annDelta d j : ℝ)) + g i : ℤ) : ℚ)

theorem o1clip_Q_eq (w z : Space d) (j : ℤ) :
    o1clipQ w j (fun i => round ((z + w) i / (o1annDelta d j : ℝ)) - round (w i / (o1annDelta d j : ℝ))) =
      o1annC0 (z + w) j := by
  funext i
  simp only [o1clipQ, o1annC0]
  congr 2
  ring

/-- The grid box bound. -/
def o1clipBd (d n : ℕ) : ℤ := 16 * d * 64 ^ (2 * n) + 4 * d + 1

/-- The menu index set: relative levels `[-2n, -n]`, grid indices in `[-B, B]^d`. -/
def o1clipIdx (d n : ℕ) : Finset (ℤ × (Fin d → ℤ)) :=
  Finset.Icc (-(2 * n : ℤ)) (-(n : ℤ)) ×ˢ
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-o1clipBd d n) (o1clipBd d n)

/-- **The menu** at the placement `(w, 64^L)`. -/
def o1clipMenu (d : ℕ) (w : Space d) (L : ℤ) (n : ℕ) :
    Fin (o1clipIdx d n).card → S16ClippedAnnulusGeometry d :=
  fun i => o1clipGeom (o1clipQ w (L + ((o1clipIdx d n).equivFin.symm i).1.1)
    ((o1clipIdx d n).equivFin.symm i).1.2) (L + ((o1clipIdx d n).equivFin.symm i).1.1)

/-- The closed exterior of the access collar, placed. -/
theorem o1clip_mem_F {w x : Space d} {r : ℝ} (hr : 0 < r) :
    x ∈ t18o1Pt w r '' o1portsExt ↔ 2 * r ≤ cubicalRadius (x - w) ∧ cubicalRadius (x - w) < 5 * r := by
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    have e : t18o1Pt w r u - w = r • u := by unfold t18o1Pt; abel
    rw [e, cubicalRadius_smul, abs_of_pos hr]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨r⁻¹ • (x - w), ⟨?_, ?_⟩, ?_⟩
    · rw [cubicalRadius_smul, abs_of_pos (inv_pos.2 hr), le_inv_mul_iff₀ hr]; linarith
    · rw [cubicalRadius_smul, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr]; linarith
    · simp only [t18o1Pt, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The grid index of a label is in the box. -/
theorem o1clip_round_bound {w z X : Space d} {L u : ℤ} {n : ℕ} (hu : -(2 * n : ℤ) ≤ u)
    (hX : cubicalRadius X = 2 * (64 : ℝ) ^ L) (hXz : cubicalRadius (X - z) < (64 : ℝ) ^ (L + u) / 2)
    (hd : 0 < d) (i : Fin d) :
    |((round ((z + w) i / (o1annDelta d (L + u) : ℝ)) - round (w i / (o1annDelta d (L + u) : ℝ)) : ℤ) : ℝ)|
      ≤ (o1clipBd d n : ℝ) := by
  set δ : ℝ := ((o1annDelta d (L + u) : ℚ) : ℝ) with hδ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpL : 0 < (64 : ℝ) ^ L := zpow_pos (by norm_num) L
  have hpu : 0 < (64 : ℝ) ^ u := zpow_pos (by norm_num) u
  have hδ' : δ = (64 : ℝ) ^ L * (64 : ℝ) ^ u / (8 * d) := by
    rw [hδ, o1ann_delta_cast, zpow_add₀ (by norm_num)]
  have hδ0 : 0 < δ := by rw [hδ']; positivity
  have hpn : 1 ≤ (64 : ℝ) ^ u * (64 : ℝ) ^ (2 * n) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by push_cast; omega)
  -- `|z i| ≤ δ (B − 1)`
  have hz : cubicalRadius z < 2 * (64 : ℝ) ^ L + (64 : ℝ) ^ L * (64 : ℝ) ^ u / 2 := by
    have t1 := cubicalRadius_sub_le z X 0
    rw [sub_zero, sub_zero, cubicalRadius_sub_comm z X] at t1
    rw [zpow_add₀ (by norm_num)] at hXz
    linarith
  have hzi : |z i| ≤ δ * (16 * d * (64 : ℝ) ^ (2 * n) + 4 * d) := by
    have h1 := abs_apply_le_cubicalRadius z i
    have e : δ * (16 * d * (64 : ℝ) ^ (2 * n) + 4 * d) =
        2 * (64 : ℝ) ^ L * ((64 : ℝ) ^ u * (64 : ℝ) ^ (2 * n)) + (64 : ℝ) ^ L * (64 : ℝ) ^ u / 2 := by
      rw [hδ']; field_simp; ring
    rw [e]
    nlinarith
  have hdiv : |z i / δ| ≤ 16 * d * (64 : ℝ) ^ (2 * n) + 4 * d := by
    rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
    linarith
  have ea : (z + w) i / δ - w i / δ = z i / δ := by
    rw [PiLp.add_apply]; ring
  have r1 := abs_sub_round ((z + w) i / δ)
  have r2 := abs_sub_round (w i / δ)
  have key : |(round ((z + w) i / δ) : ℝ) - round (w i / δ)| ≤
      |(z + w) i / δ - round ((z + w) i / δ)| + |(z + w) i / δ - w i / δ| +
        |w i / δ - round (w i / δ)| := by
    have := abs_sub_le (round ((z + w) i / δ) : ℝ) ((z + w) i / δ) (round (w i / δ) : ℝ)
    have h2 := abs_sub_le ((z + w) i / δ) (w i / δ) (round (w i / δ) : ℝ)
    rw [abs_sub_comm (round ((z + w) i / δ) : ℝ) ((z + w) i / δ)] at this
    linarith
  rw [ea] at key
  push_cast
  rw [o1clipBd]
  push_cast
  linarith

end Menu

/-! ## §3. The bound at one placement -/

/-- **The clipped event at one placement**, from the uniform tail, the uniform Lemma 2.9 and the pendants. -/
theorem o1clip_bound (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (c₁ : ℝ) (K₀ : T18C7Consts)
    (t : ℝ) {q₀ Cc a Hc ρ η' : ℝ} (ha : 0 < a) (hHc : 0 < Hc)
    (hconc : ∀ Work : Distribution p.d → Space p.d → ℤ → Prop,
      T18PDbWorkingLocality p (1 / 2) (o1clipB p.d) Work →
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ scaleWin ε R →
      (1 / 4 : ℝ) * ((scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) →
      (∀ z, ∀ j ∈ J, i11Law p {h | ¬ Work h z j} ≤ ENNReal.ofReal q₀) →
      i11Law p {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          Work h z j}.ncard} ≤ ENNReal.ofReal (Cc * Real.exp (-(J.ncard : ℝ))))
    (htail : ∀ (W : Space p.d) (Rc : ℝ), 0 < Rc → ∀ (v : Space p.d) (j : ℤ),
      i11Law p {h | ¬ o1clipEv p E c a Hc W Rc h v j} ≤ ENNReal.ofReal q₀)
    {n : ℕ} (hn2 : 2 ≤ n) (hnρ : 129 * Real.sqrt p.d * (64 : ℝ) ^ (-(n : ℤ)) ≤ ρ)
    (hnη : Cc * Real.exp (-((n : ℝ) + 1)) ≤ η') (w : Space p.d) (L : ℤ)
    (hpendw : ∀ᵐ h ∂i11Law p, h ∈ o1clipPendSet p D E c c₁ K₀ t w ((64 : ℝ) ^ L)) :
    i11Law p (o1portsClipSet p D E c c₁ K₀ t (2 + Hc / a) ρ (o1clipIdx p.d n).card w
      ((64 : ℝ) ^ L))ᶜ ≤ ENNReal.ofReal η' := by
  have hd2 : 2 ≤ p.d := i11_two_le_dim p
  have hd0 : 0 < p.d := by omega
  have hdR : (1 : ℝ) ≤ p.d := by exact_mod_cast hd0
  have hp : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  have hc0 : ∀ s : ℝ, 0 < s → 0 < c s := fun s hs => (hc s hs).1
  have hs' : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs'
  have hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA H E hE
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre hBE
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
      (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hEpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hEpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (E g).toExtMetric) h (fun f x y => hW f x y) hL κ
  set r : ℝ := (64 : ℝ) ^ L with hrdef
  have hr0 : 0 < r := hp L
  have hcr : 0 < c r := hc0 r hr0
  set Work := o1clipWork p E c a Hc 0 (8 * r) w with hWork
  have hloc := o1clip_locality p hE hEpre hBE hc a Hc 0 (8 * r) w
  set ε : ℝ := (64 : ℝ) ^ (-(n : ℤ)) with hε
  have hJset : scaleWin ε r = ↑(Finset.Icc (L - 2 * n) (L - n)) := o1ann_scaleWin L n
  have hcard : (scaleWin ε r).ncard = n + 1 := by rw [hJset]; exact o1ann_ncard_Icc L n
  have hε0 : 0 < ε := hp _
  have hε64 : ε < 1 / 64 := by
    calc ε ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4096 := by norm_num
      _ < 1 / 64 := by norm_num
  have hbound := hconc Work hloc r hr0 ε hε0 hε64 (scaleWin ε r) subset_rfl
    (by rw [hcard]; push_cast; linarith)
    (fun z j _ => htail 0 (8 * r) (by positivity) (o1clipCen w z j) j)
  set DB : Set (Distribution p.d) := {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) r,
      (scaleWin ε r).ncard ≤ 2 * {j ∈ scaleWin ε r | ∃ z : Space p.d,
        cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work h z j}.ncard} with hDB
  set Idx := o1clipIdx p.d n with hIdx
  -- the levels of the menu
  have hlev : ∀ i : Fin Idx.card, -(2 * n : ℤ) ≤ (Idx.equivFin.symm i).1.1 ∧
      (Idx.equivFin.symm i).1.1 ≤ -(n : ℤ) := by
    intro i
    have := (Finset.mem_product.1 (Idx.equivFin.symm i).2).1
    exact Finset.mem_Icc.1 this
  have hsmall : ∀ u : ℤ, u ≤ -(n : ℤ) → (64 : ℝ) ^ (L + u) ≤ r * ε := by
    intro u hu
    rw [zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hu) hr0.le
  have hε2 : ε ≤ 1 / 4096 := by
    calc ε ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4096 := by norm_num
  -- the sub-event
  have hsub : (o1portsClipSet p D E c c₁ K₀ t (2 + Hc / a) ρ Idx.card w r)ᶜ ≤ᵐ[i11Law p]
      tlShift w ⁻¹' DB := by
    filter_upwards [hpendw, o1clip_ev_shift p hE c hc0 a Hc 0 (8 * r) w, hGE, hscale]
      with h hpend hshift hGEh hsc
    intro hbad hgood
    apply hbad
    have hgood' : ∀ X ∈ cappedConstraint (0 : Space p.d) r,
        (scaleWin ε r).ncard ≤ 2 * {j ∈ scaleWin ε r | ∃ z : Space p.d,
          cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work (tlShift w h) z j}.ncard := hgood
    set lam : ℝ := Real.exp (p.ξ.1 * -sphereAvg h r w) with hlam
    have hlam0 : 0 < lam := Real.exp_pos _
    have hEsc : (E (t18wlRec r w h)).toExtMetric = (E h).toExtMetric.scale lam hlam0 :=
      hsc (-sphereAvg h r w)
    have hval : Continuous (E (t18wlRec r w h)).toExtMetric.val := hvE h hGEh r w
    -- the success predicate of an index
    let Pg : ℤ × (Fin p.d → ℤ) → Prop := fun ug =>
      o1clipEv p E c a Hc w (8 * r) h (ratPt (o1clipQ w (L + ug.1) ug.2)) (L + ug.1) ∧
        cubicalRadius (ratPt (o1clipQ w (L + ug.1) ug.2) - w) ≤ 3 * r
    refine ⟨o1clipMenu p.d w L n, {i | Pg (Idx.equivFin.symm i).1}, ⟨?_, ?_, ?_, hpend.1, hpend.2⟩⟩
    · -- (1) the clipped all-arm connectors
      intro l hl
      obtain ⟨hlo, hhi⟩ := hlev l
      set u := (Idx.equivFin.symm l).1.1 with hu
      set g := (Idx.equivFin.symm l).1.2 with hg
      set j := L + u with hj
      set q := o1clipQ w j g with hq
      set c₀ : Space p.d := ratPt q with hc₀
      set s : ℝ := 2 * (64 : ℝ) ^ j with hsdef
      have hs : 0 < s := by have := hp j; positivity
      have hjr := hsmall u hhi
      obtain ⟨hev, hcw⟩ : Pg (u, g) := hl
      have hann : o1clipMenu p.d w L n l = o1clipGeom q j := rfl
      rw [hann]
      have hraw : 0 < i11RawUnit p c s c₀ h := mul_pos (hc0 s hs) (Real.exp_pos _)
      have houter : o1portsOuter (o1clipGeom q j) = obox c₀ (64 * s) := by
        ext x
        rw [o1clip_mem_obox_iff (by positivity)]
        rfl
      rw [houter]
      refine o1clip_allArm (E (t18wlRec r w h)).toExtMetric hval (c₀ := c₀) (s := s)
        (u := lam * i11RawUnit p c s c₀ h) hs (mul_pos hlam0 hraw) ha hHc.le
        (Kc := o1clipK c₀ s w (8 * r)) ?_ ?_ ?_ ?_ ?_ ?_
      · -- the hole
        intro x hx
        have hx' : cubicalRadius (x - c₀) ≤ (64 : ℝ) ^ j := hx
        rw [o1clip_mem_obox_iff hs]
        have := hp j
        linarith
      · -- the exterior inside the band is clipped
        intro x hxF hxc hxo
        rw [o1clip_mem_F hr0] at hxF
        exact ⟨⟨hxc, hxo⟩, by linarith [hxF.1], by linarith [hxF.2]⟩
      · -- the clipped band lies in the working set
        rintro x ⟨⟨hxc, hxo⟩, -⟩
        rw [o1clip_mem_cbox_iff (by positivity)] at hxc
        rw [o1clip_mem_obox_iff hs, not_lt] at hxo
        have := hp j
        refine ⟨(o1clip_mem_obox_iff (by positivity)).2 (by linarith), fun hcb => ?_⟩
        rw [o1clip_mem_cbox_iff (by positivity)] at hcb
        linarith
      · -- the clipped band lies in the exterior
        rintro x ⟨⟨hxc, -⟩, hcap⟩
        rw [o1clip_mem_cbox_iff (by positivity)] at hxc
        rw [o1clip_mem_F hr0]
        have t1 := cubicalRadius_sub_le x c₀ w
        have := hcap.1
        have : ε * r ≤ r / 4096 := by nlinarith
        refine ⟨by linarith, ?_⟩
        nlinarith
      · -- the crossing
        rw [hEsc]
        have := o1clip_mslc_scale (E h).toExtMetric hlam0 c₀ (2 * s) _ hev.1
        rwa [show lam * (a * i11RawUnit p c s c₀ h) = a * (lam * i11RawUnit p c s c₀ h) by ring]
          at this
      · -- the clipped core
        show o1clipCore (E (t18wlRec r w h)).toExtMetric c₀ s w (8 * r)
          (lam * i11RawUnit p c s c₀ h) ≤ ENNReal.ofReal Hc
        rw [hEsc, o1clip_core_scale _ hlam0 _ _ _ _ hraw]
        exact hev.2
    · -- (2) density
      intro x hx
      obtain ⟨A, hA0, -, -, -, -, hstart, -⟩ := o1ports_contact_arm hr0 hcr hx
      have hxw : cubicalRadius (x - w) = 2 * r := hA0 ▸ hstart
      set X := x - w with hXdef
      have hX : X ∈ cappedConstraint (0 : Space p.d) r := by
        refine ⟨?_, ?_⟩ <;> rw [sub_zero] <;> linarith
      have hcnt := hgood' X hX
      rw [hcard] at hcnt
      have hpos : {j ∈ scaleWin ε r | ∃ z : Space p.d,
          cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work (tlShift w h) z j}.ncard ≠ 0 := by omega
      obtain ⟨j, hjW, z, hXz, hWj⟩ := Set.nonempty_of_ncard_ne_zero hpos
      rw [hJset, Finset.coe_Icc, mem_Icc] at hjW
      have hev0 := hshift (o1annC0 (z + w) j) j hWj
      rw [zero_add] at hev0
      set u : ℤ := j - L with hu
      have hLu : L + u = j := by omega
      have hlo : -(2 * n : ℤ) ≤ u := by omega
      have hhi : u ≤ -(n : ℤ) := by omega
      set g : Fin p.d → ℤ := fun i => round ((z + w) i / (o1annDelta p.d j : ℝ)) -
        round (w i / (o1annDelta p.d j : ℝ)) with hg
      have hqe : o1clipQ w (L + u) g = o1annC0 (z + w) j := by rw [hLu]; exact o1clip_Q_eq w z j
      have hmem : (u, g) ∈ Idx := by
        refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hlo, hhi⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
        have hXr : cubicalRadius X = 2 * (64 : ℝ) ^ L := hxw
        have hXz' : cubicalRadius (X - z) < (64 : ℝ) ^ (L + u) / 2 := by rw [hLu]; exact hXz
        have hb := o1clip_round_bound (w := w) hlo hXr hXz' hd0 i
        rw [hLu] at hb
        have hb' := abs_le.1 hb
        exact Finset.mem_Icc.2 ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
      have hjr := hsmall u hhi
      rw [hLu] at hjr
      have hpj := hp j
      have hround := o1clip_cen_round hd0 w z j
      have h16 : (64 : ℝ) ^ j / (16 * p.d) ≤ (64 : ℝ) ^ j / 16 := by
        apply div_le_div_of_nonneg_left hpj.le (by norm_num); nlinarith
      have hcen : o1clipCen w z j = ratPt (o1annC0 (z + w) j) - w := rfl
      refine ⟨Idx.equivFin ⟨(u, g), hmem⟩, ?_, ?_⟩
      · show Pg (Idx.equivFin.symm (Idx.equivFin ⟨(u, g), hmem⟩)).1
        rw [Equiv.symm_apply_apply]
        show o1clipEv p E c a Hc w (8 * r) h (ratPt (o1clipQ w (L + u) g)) (L + u) ∧
          cubicalRadius (ratPt (o1clipQ w (L + u) g) - w) ≤ 3 * r
        rw [hqe, hLu]
        refine ⟨hev0, ?_⟩
        have t1 := cubicalRadius_sub_le (ratPt (o1annC0 (z + w) j) - w) z 0
        rw [sub_zero, sub_zero] at t1
        have t2 := cubicalRadius_sub_le z X 0
        rw [sub_zero, sub_zero, cubicalRadius_sub_comm z X] at t2
        have t3 : cubicalRadius (ratPt (o1annC0 (z + w) j) - w - z) =
            cubicalRadius (z - o1clipCen w z j) := by
          rw [hcen, cubicalRadius_sub_comm]
        rw [t3] at t1
        have : ε * r ≤ r / 4096 := by nlinarith
        nlinarith
      · show cubicalRadius (x - ratPt (o1clipQ w (L + (Idx.equivFin.symm
            (Idx.equivFin ⟨(u, g), hmem⟩)).1.1) (Idx.equivFin.symm (Idx.equivFin ⟨(u, g), hmem⟩)).1.2)) <
          (64 : ℝ) ^ (L + (Idx.equivFin.symm (Idx.equivFin ⟨(u, g), hmem⟩)).1.1)
        rw [Equiv.symm_apply_apply]
        show cubicalRadius (x - ratPt (o1clipQ w (L + u) g)) < (64 : ℝ) ^ (L + u)
        rw [hqe, hLu]
        have e : x - ratPt (o1annC0 (z + w) j) = X - o1clipCen w z j := by
          rw [hcen, hXdef]; abel
        rw [e]
        have t1 := cubicalRadius_sub_le X z (o1clipCen w z j)
        have : (64 : ℝ) ^ j / 16 < (64 : ℝ) ^ j / 2 := by linarith
        linarith
    · -- (3) fineness
      intro l hl x y hx hy
      obtain ⟨hlo, hhi⟩ := hlev l
      set u := (Idx.equivFin.symm l).1.1 with hu
      have hjr := hsmall u hhi
      have hx' : cubicalRadius (x - ratPt (o1clipQ w (L + u) (Idx.equivFin.symm l).1.2)) ≤
          (64 : ℝ) ^ (L + u) := hx
      have hy' : cubicalRadius (y - ratPt (o1clipQ w (L + u) (Idx.equivFin.symm l).1.2)) ≤
          64 * (2 * (64 : ℝ) ^ (L + u)) := hy
      set c₀ := ratPt (o1clipQ w (L + u) (Idx.equivFin.symm l).1.2)
      have t1 := cubicalRadius_sub_le y c₀ x
      rw [cubicalRadius_sub_comm c₀ x] at t1
      have t2 := norm_le_sqrt_mul_cubicalRadius (y - x)
      have hsq := Real.sqrt_nonneg (p.d : ℝ)
      have h3 : cubicalRadius (y - x) ≤ 129 * (r * ε) := by nlinarith
      have h4 : Real.sqrt p.d * cubicalRadius (y - x) ≤ Real.sqrt p.d * (129 * (r * ε)) :=
        mul_le_mul_of_nonneg_left h3 hsq
      have h5 : Real.sqrt p.d * (129 * (r * ε)) = (129 * Real.sqrt p.d * ε) * r := by ring
      have h6 : (129 * Real.sqrt p.d * ε) * r ≤ ρ * r := mul_le_mul_of_nonneg_right hnρ hr0.le
      linarith
  calc i11Law p (o1portsClipSet p D E c c₁ K₀ t (2 + Hc / a) ρ Idx.card w r)ᶜ
      ≤ i11Law p (tlShift w ⁻¹' DB) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift w) DB := Measure.le_map_apply (tl_measurable_shift w).aemeasurable _
    _ = i11Law p DB := by rw [tl_map_shift p w]
    _ ≤ ENNReal.ofReal (Cc * Real.exp (-((scaleWin ε r).ncard : ℝ))) := hbound
    _ ≤ ENNReal.ofReal η' := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hcard]
        push_cast
        exact hnη

/-! ## §4. The theorem -/

/-- **The clipped annular events of the port menu** (`O1PortsClipInputAll`: Lemma 12.14's clipped all-arm
successes, their annular density at every eligible contact and their fineness, uniformly in the placement), from
Lemma 13.16's pendants (`O1PendantInputAll`). -/
theorem o1clip_holds (p : Parameters) (hpend : O1PendantInputAll p) : O1PortsClipInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hpRev hpRev1 b₂ hb₂ c₁ hc₁ K₀ t ht
  have hab : (1 / 2 : ℝ) < o1clipB p.d := by
    unfold o1clipB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  obtain ⟨q₀, Cc, hq₀, hconc⟩ := o1clip_denseUnif p (by norm_num : (0 : ℝ) < 1 / 2) hab
  obtain ⟨a, Hc, ha, hHc, htail⟩ := o1clip_ev_tail p hQ hE hc hq₀
  refine ⟨2 + Hc / a, by positivity, fun ρ hρ η' hη' => ?_⟩
  have hK : 0 < 129 * Real.sqrt p.d + 1 := by positivity
  have hρK : 0 < 2 * ρ / (129 * Real.sqrt p.d + 1) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      2 * (64 : ℝ) ^ ((0 : ℤ) - n) ≤ 2 * ρ / (129 * Real.sqrt p.d + 1) ∧
      Cc * Real.exp (-1 * ((n : ℝ) + 1)) ≤ η' :=
    (eventually_ge_atTop 2).and ((o1ann_eventually_small 0 hρK).and
      (o1ann_eventually_exp (Cw := Cc) one_pos hη'))
  obtain ⟨n, h1, h2, h3⟩ := hev.exists
  have hnρ : 129 * Real.sqrt p.d * (64 : ℝ) ^ (-(n : ℤ)) ≤ ρ := by
    rw [zero_sub] at h2
    have hx : (64 : ℝ) ^ (-(n : ℤ)) ≤ ρ / (129 * Real.sqrt p.d + 1) := by
      have e : 2 * ρ / (129 * Real.sqrt p.d + 1) = 2 * (ρ / (129 * Real.sqrt p.d + 1)) := by ring
      linarith
    have hx' := (le_div_iff₀ hK).1 hx
    have hpos : 0 < (64 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    nlinarith
  have hnη : Cc * Real.exp (-((n : ℝ) + 1)) ≤ η' := by
    rw [neg_one_mul] at h3
    exact h3
  refine ⟨(o1clipIdx p.d n).card, fun v σ j hj z => ?_⟩
  exact o1clip_bound p hQ hE hEpre hc c₁ K₀ t ha hHc hconc htail h1 hnρ hnη _ _
    (hpend hQ hD hDpre hE hEpre c hc ARev pRev hpRev hpRev1 b₂ hb₂ c₁ hc₁ K₀ t ht v σ j hj z)

end PositiveQMetric

#print axioms PositiveQMetric.o1clip_bound
#print axioms PositiveQMetric.o1clip_holds
