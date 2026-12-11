import PositiveQMetric.S18.C7Rev
import PositiveQMetric.S18.O1CertF2
import PositiveQMetric.S18.AssemblyActivityLink
import PositiveQMetric.S18.T18O6F4

/-!
# O1C7-Asm: field 4's O1C7 (Lemma 13.28 at C7 labels) from the restated wall certificate

**Target** `T18F4O1C7` (`S18/C7Rev.lean:725`; QAUDIT-9 §K′ item 2, §K″1 item 7).

**Verdict: CONDITIONAL** on ONE named hypothesis, `O1C7CertSAll`: O1-Cert's restated wall certificate
`O1CertInputC7rS` (`S18/O1CertF2.lean:598`, templates carrying their own records, so `b'` and `rG` come
after the shift `σ`), quantified exactly by `T18F4O1C7`'s binders. It is verbatim the conclusion of
O1-CertS's `o1certs_holds_all`, so that theorem plugs in by `exact`.

**Theorems.** `o1c7_of_certS : O1C7CertSAll p → T18F4O1C7 p`, from the pointwise form
`o1c7_at_of_certS` (one input; the certificate at `η/2` gives `T18F4O1C7`'s conclusion at `η`; it uses
neither `T18PDaRange`, nor `1 < c₁·b₂`, nor more of `I11RescalingProfile` than `0 < c (64^J)`).
Probe `o1c7_at_of_two_le`: the assembled conclusion holds outright at `η ≥ 2` (consistency).

**Route.**
1. The hypothesis at `η/2` gives the geometry `θa r₀ v` and, through Lemma 13.25 at every placed label
   (`o1box_inputG_of_cert`), the box statement `O1BoxInputG` for the per-template contract
   `O1CertOKC7rS K₀` and the placement `o1certPlaceC7S` (each template placed with its OWN record).
2. The placed data are admissible (`o1box_C7r_ctr`), so the working event of the own-record family is
   null-measurable (`t18d1r4_nullMeasurable_work`), and the amplification `o1p_marginal_of_boxRestore`
   turns the box statement into the marginal `P(¬ Work) ≤ η` at every shift `σ ≥ σ₀` (the trial witness
   is not needed: `P(RW ∩ ¬Work) ≤ P(¬Work)`).
3. **One record per shift** (`T18F4O1C7` asks for ONE `K` at the chosen `σ`, while the hypothesis gives
   one record per template). At the chosen `σ` the family `T σ` is finite, so
   `K := K₀` with `b' := min_k b'_k`, `rG := max_k rG_k` (`o1c7Rec`) — the paper's "minimum positive
   threshold … and maximum finite general-restoration bound over this finite prefix" (4164–4166). The
   working event is antitone in the threshold and monotone in the general budget
   (`o1c7_localWorkingEvent_mono`, from `activeInterval_mono_thr`, `t18o6_strictRestoration_mono`), and
   placements whose records agree off `b'`, `rG` differ only there (`o1c7_place_congr`). So every template's
   own working event implies its working event at `K` (`o1c7_event_mono`), and the contract carries over
   (`o1c7_okC7r_congr`; the template contract only reads `a_f`, `b_f`, `ρc`, `wm`).
4. The Cameron–Martin bound: C7 templates are smooth with support in `{1 < ρ < ρc}`, hence compact
   (`o1c7_hasCompactSupport`), and a finite family has one bound for every placement
   (`o1c7_cm_placed`, as O1-Real's `o1real_cm_placed`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The named hypothesis -/

/-- **The named hypothesis: O1-Cert's restated wall certificate for every input of `T18F4O1C7`**
(the binders of `T18F4O1C7`, verbatim; the conclusion of O1-CertS's `o1certs_holds_all`). -/
def O1C7CertSAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀

/-! ## §2. Monotonicity of the working event in the threshold and the general budget -/

/-- **S17's local working event is antitone in the threshold `b` and monotone in the general budget**
(every other datum fixed): lowering `b` keeps activity, raising the budget keeps strict restoration. -/
theorem o1c7_localWorkingEvent_mono {p : Parameters} (D E : Distribution p.d → LSCMetric (Space p.d))
    (w f : Space p.d → ℝ) (B W U Bt Ui : Set (Space p.d)) (A c1 a : ℝ)
    (buffers : ℕ → Set (Space p.d)) (rI : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set (Space p.d))
    (elig : Set (Distribution p.d × (S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d))))
    {b b' : ℝ} (hb : b' ≤ b) {rG rG' : ℝ≥0∞} (hr : rG ≤ rG') :
    S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rI rG other elig ⊆
      S17.localWorkingEvent D E w f B W U Bt Ui A b' c1 a buffers rI rG' other elig := by
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨fun P hP => ?_, fun n cc hc => ?_, h3⟩
  · obtain ⟨hai, hg⟩ := h1 P hP
    exact ⟨hai.imp (activeInterval_mono_thr _ _ _ _ hb _ _) id,
      t18o6_strictRestoration_mono hr hg⟩
  · obtain ⟨hai, hg⟩ := h2 n cc hc
    exact ⟨hai.imp (activeInterval_mono_thr _ _ _ _ hb _ _) id,
      t18o6_strictRestoration_mono hr hg⟩

/-- The C7 placement reads only the record's fields `A' b' a' rI rG ρc Hm αm βm ℓm ℓp`. -/
theorem o1c7_place_congr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) {K₁ K₂ : T18C7Consts}
    (τ : T18O1Template d) (z : Space d) (r : ℝ) (hA : K₁.A' = K₂.A') (hb : K₁.b' = K₂.b')
    (ha : K₁.a' = K₂.a') (hrI : K₁.rI = K₂.rI) (hrG : K₁.rG = K₂.rG) (hρ : K₁.ρc = K₂.ρc)
    (hH : K₁.Hm = K₂.Hm) (hα : K₁.αm = K₂.αm) (hβ : K₁.βm = K₂.βm) (hℓm : K₁.ℓm = K₂.ℓm)
    (hℓp : K₁.ℓp = K₂.ℓp) :
    o1boxPlaceC7 ξ c c₁ K₁ τ z r = o1boxPlaceC7 ξ c c₁ K₂ τ z r := by
  unfold o1boxPlaceC7
  rw [hA, hb, ha, hrI, hrG, hρ, hH, hα, hβ, hℓm, hℓp]

/-- A record with `b'` and `rG` replaced (every other field, and its proofs, from `K`). -/
def o1c7Rec (K : T18C7Consts) (b₀ rG₀ : ℝ) (hb : 0 < b₀) (hr : 0 < rG₀) : T18C7Consts where
  a_f := K.a_f
  b_f := K.b_f
  ρc := K.ρc
  Hm := K.Hm
  αm := K.αm
  βm := K.βm
  ℓm := K.ℓm
  ℓp := K.ℓp
  a' := K.a'
  b' := b₀
  A' := K.A'
  rI := K.rI
  rG := rG₀
  Λ' := K.Λ'
  wm := K.wm
  h_af := K.h_af
  h_band := K.h_band
  h_mod := K.h_mod
  h_clk := K.h_clk
  h_nondeg := K.h_nondeg
  h_thr := ⟨K.h_thr.1, hb, K.h_thr.2.2.1, K.h_thr.2.2.2.1, hr⟩
  h_span := K.h_span
  h_wm := K.h_wm

theorem o1c7Rec_agree (K : T18C7Consts) (b₀ rG₀ : ℝ) (hb : 0 < b₀) (hr : 0 < rG₀) :
    O1BoxAgreeC7 (o1c7Rec K b₀ rG₀ hb hr) K :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The placed working event is antitone in `b'` and monotone in `rG`** across records that agree off
`b'` and `rG` (nonnegative unit `c r`). -/
theorem o1c7_event_mono {p : Parameters} (D E : Rule p) (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ)
    {K₁ K₂ : T18C7Consts} (hag : O1BoxAgreeC7 K₁ K₂) (hb : K₂.b' ≤ K₁.b') (hrG : K₁.rG ≤ K₂.rG)
    (τ : T18O1Template p.d) (z : Space p.d) {r : ℝ} (hcr : 0 ≤ c r) :
    t18pdc3bEvent D E r z (o1boxPlaceC7 ξ c c₁ K₁ τ z r) ⊆
      t18pdc3bEvent D E r z (o1boxPlaceC7 ξ c c₁ K₂ τ z r) := by
  obtain ⟨-, -, hρ, hH, hα, hβ, hℓm, hℓp, ha, hA, hrI, -, -⟩ := hag
  have heq : o1boxPlaceC7 ξ c c₁ K₁ τ z r =
      o1boxPlaceC7 ξ c c₁ (o1c7Rec K₂ K₁.b' K₁.rG K₁.h_thr.2.1 K₁.h_thr.2.2.2.2) τ z r :=
    o1c7_place_congr ξ c c₁ τ z r hA rfl ha hrI rfl hρ hH hα hβ hℓm hℓp
  rw [heq]
  exact o1c7_localWorkingEvent_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (mul_le_mul_of_nonneg_right hb hcr)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrG hcr))

/-! ## §3. The template contract reads only `a_f`, `b_f`, `ρc`, `wm` -/

theorem o1c7_geom_congr {d : ℕ} {K₁ K₂ : T18C7Consts} (h1 : K₁.a_f = K₂.a_f)
    (h2 : K₁.b_f = K₂.b_f) (h3 : K₁.ρc = K₂.ρc) (h4 : K₁.wm = K₂.wm) {τ : T18O1Template d}
    (h : O1BoxGeomC7 K₁ τ) : O1BoxGeomC7 K₂ τ :=
  { h with
    band := by rw [← h1, ← h2]; exact h.band
    hann := by rw [← h3]; exact h.hann
    hWin := by rw [← h3]; exact h.hWin
    hA0 := by rw [← h3]; exact h.hA0
    hA1 := by rw [← h3]; exact h.hA1
    hcollar := by rw [← h3]; exact h.hcollar
    hotherExt := by rw [← h4]; exact h.hotherExt }

theorem o1c7_okC7r_congr {d : ℕ} {K₁ K₂ : T18C7Consts} (h1 : K₁.a_f = K₂.a_f)
    (h2 : K₁.b_f = K₂.b_f) (h3 : K₁.ρc = K₂.ρc) (h4 : K₁.wm = K₂.wm)
    {τD : T18O1Template d × Set (Space d)} (h : O1BoxOKC7r K₁ τD) : O1BoxOKC7r K₂ τD := by
  obtain ⟨⟨hg, hsm⟩, hconv, hin⟩ := h
  refine ⟨⟨o1c7_geom_congr h1 h2 h3 h4 hg, hsm⟩, hconv, ?_⟩
  intro w hw
  have := hin hw
  simp only [mem_ofPred_eq] at this ⊢
  rw [← h3]; exact this

/-! ## §4. Cameron–Martin bound for placed C7 templates -/

/-- A C7 template has a compactly supported profile (support in `{1 < ρ < ρc}`). -/
theorem o1c7_hasCompactSupport {d : ℕ} {K : T18C7Consts} {τ : T18O1Template d}
    (hτ : O1BoxGeomC7 K τ) : HasCompactSupport ⇑τ.f := by
  refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * K.ρc)).of_isClosed_subset
    (isClosed_tsupport _) fun w hw => ?_
  have h := hτ.hann hw
  rw [mem_closedBall_zero_iff]
  exact (norm_le_sqrt_mul_cubicalRadius w).trans
    (mul_le_mul_of_nonneg_left h.2.le (Real.sqrt_nonneg _))

/-- **One Cameron–Martin bound for a finite family of C7 templates, at every placement.** -/
theorem o1c7_cm_placed {d : ℕ} (hd : 1 ≤ d) (Kf : ℕ → T18C7Consts)
    (T : ℕ → T18O1Template d × Set (Space d)) (hfin : (range T).Finite)
    (hT : ∀ k, O1BoxOKC7r (Kf k) (T k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : Space d) (r : ℝ), 0 < r → ∀ k,
      IsCMBounded ⇑(t18o1PlaceF (T k).1 z r) M := by
  classical
  obtain ⟨M, hM0, hM⟩ := o1real_finite_uniform T hfin
    (fun τD C => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ⇑τD.1.f ∧ HasCompactSupport ⇑τD.1.f →
      IsCMBounded ⇑τD.1.f C)
    (fun _ _ _ h hle hh => (h hh).mono hle)
    (fun k => by
      obtain ⟨C, hC0, hC⟩ := exists_isCMBounded hd (hT k).1.2
        (o1c7_hasCompactSupport (hT k).1.1)
      exact ⟨C, hC0, fun _ => hC⟩)
  refine ⟨M, hM0, fun z r hr k => ?_⟩
  exact (hM k ⟨(hT k).1.2, o1c7_hasCompactSupport (hT k).1.1⟩).comp_affine (T k).1.f.continuous hr z

/-! ## §5. The target -/

/-- **O1C7 at one input (the pointwise form, weakest hypothesis).** For canonical pre-strong `D, E`
under `0 < Q p`, a unit `c` positive at every label radius, and any `c₁ ARev pRev b₂ K₀`: the restated
wall certificate at `η/2` gives `T18F4O1C7`'s conclusion at `η`. Neither `T18PDaRange`, nor `1 < c₁·b₂`,
nor the rest of `I11RescalingProfile` is used. -/
theorem o1c7_at_of_certS (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ c₁ : ℝ) (K₀ : T18C7Consts) {η : ℝ} (hη : 0 < η)
    (HC0 : O1CertInputC7rS p D E c c₁ ARev pRev b₂ (η / 2) K₀) :
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨θa, r₀, v, hθa, hlo, hhi, hv, HC⟩ := HC0
  obtain ⟨ρ', T, σR, m, u, θb, hρ0, hρ1, hfin, hok, hθb, hR⟩ :=
    o1box_inputG_of_cert p D E c ARev pRev b₂ (η / 2) _ _ v HC
  have hr : ∀ J : ℤ, (0 : ℝ) < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  have hd : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  -- the own-record working event and its null-measurability
  have hBB := t18pdbc_boundedBalls p hQ
  let WorkO : ℤ → Distribution p.d → Space p.d → ℤ → Prop := fun σ h z J =>
    t18pdc3bWork p D E (fun z' J' k => o1certPlaceC7S p.ξ.1 c c₁ (T σ k) z' ((64 : ℝ) ^ J')) h
      (z + v J) J
  have hW : ∀ σ z J, NullMeasurableSet {h | WorkO σ h z J} (i11Law p) := by
    intro σ z J
    obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
    obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
    exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2)
      (fun z' J' k => o1certPlaceC7S p.ξ.1 c c₁ (T σ k) z' ((64 : ℝ) ^ J'))
      (fun z' J' k => (o1box_C7r_ctr p.ξ.1 c c₁ (T σ k).1 (hok σ k).2 z' (hr J')).1.adm)
      (fun z' J' k => (o1box_C7r_ctr p.ξ.1 c c₁ (T σ k).1 (hok σ k).2 z' (hr J')).1.armAdm)
      (z + v J) J
  obtain ⟨σ₀, hσ₀⟩ := o1p_marginal_of_boxRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hρ0 hρ1 b₂ WorkO hW (o1placedCen v u) hθb hη2 σR hR
  refine ⟨θa, r₀, ρ', v, hθa, hlo, hhi, hv, hρ0, hρ1, fun σ₁ => ?_⟩
  set σ : ℤ := max σ₁ σ₀ with hσdef
  refine ⟨σ, le_max_left _ _, ?_⟩
  -- one record at this shift: the minimum threshold and the maximum general bound
  have hne : (range (T σ)).Nonempty := ⟨T σ 0, mem_range_self 0⟩
  obtain ⟨tb, htbS, htb⟩ := Set.exists_min_image (range (T σ)) (fun t => t.1.b') (hfin σ) hne
  obtain ⟨tr, htrS, htr⟩ := Set.exists_max_image (range (T σ)) (fun t => t.1.rG) (hfin σ) hne
  obtain ⟨kb, rfl⟩ := htbS
  obtain ⟨kr, rfl⟩ := htrS
  set K : T18C7Consts := o1c7Rec K₀ (T σ kb).1.b' (T σ kr).1.rG (T σ kb).1.h_thr.2.1
    (T σ kr).1.h_thr.2.2.2.2 with hKdef
  have hagK : ∀ k, O1BoxAgreeC7 (T σ k).1 K := fun k => (hok σ k).1
  have hokK : ∀ k, O1BoxOKC7r K (T σ k).2 := fun k =>
    o1c7_okC7r_congr (K₂ := K) (hok σ k).1.1 (hok σ k).1.2.1 (hok σ k).1.2.2.1
      (hok σ k).1.2.2.2.2.2.2.2.2.2.2.2.2 (hok σ k).2
  let Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d := fun z J k =>
    o1boxPlaceC7 p.ξ.1 c c₁ K (T σ k).2.1 z ((64 : ℝ) ^ J)
  have hfin2 : (range fun k => (T σ k).2).Finite := by
    have : (range fun k => (T σ k).2) = Prod.snd '' range (T σ) := range_comp Prod.snd (T σ)
    rw [this]; exact (hfin σ).image _
  obtain ⟨M, hM0, hM⟩ := o1c7_cm_placed hd (fun _ => K) (fun k => (T σ k).2) hfin2 hokK
  refine ⟨K, fun z J k => (Θ z J k).base.f, fun z J k => (Θ z J k).base.U, Θ,
    o1c7Rec_agree K₀ _ _ _ _, fun z J k => (o1box_C7r_ctr p.ξ.1 c c₁ K (hokK k) z (hr J)).1,
    ⟨M, hM0, fun z J k => hM z _ (hr J) k⟩, fun j hj z x _ => ?_⟩
  -- the per-trial bound: drop the trial witness, compare with the own-record working event
  have hsub : {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)} ⊆
      {h | ¬ WorkO σ h z (j + σ)} := by
    intro h hn ⟨k, hk⟩
    refine hn ⟨k, ?_⟩
    exact o1c7_event_mono D E p.ξ.1 c c₁ (hagK k) (htb _ (mem_range_self k))
      (htr _ (mem_range_self k)) (T σ k).2.1 _ (hc (j + σ)).le hk
  calc i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
        {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)})
      ≤ i11Law p {h | ¬ WorkO σ h z (j + σ)} :=
        measure_mono (inter_subset_right.trans hsub)
    _ ≤ ENNReal.ofReal (2 * (η / 2)) := hσ₀ σ (le_max_right _ _) j hj z
    _ = ENNReal.ofReal η := by rw [mul_div_cancel₀ η two_ne_zero]

/-- **O1C7 (Lemma 13.28 at C7 labels), CONDITIONAL on the restated wall certificate**
(`O1C7CertSAll`, used at `η/2`). -/
theorem o1c7_of_certS (p : Parameters) (H : O1C7CertSAll p) : T18F4O1C7 p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1c7_at_of_certS p hQ hD hDpre hE hEpre c (fun J => (hc _ (zpow_pos (by norm_num) J)).1)
    ARev pRev hp0 hp1 b₂ c₁ K₀ hη
    (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η / 2) (half_pos hη))

/-! ## §6. Probes -/

/-- **Probe (the assembled conclusion is consistent at every input).** At `η ≥ 2` the restated
certificate holds at `η/2 ≥ 1` (O1-Cert's `o1cert_C7rS_of_one_le`: one zero template carrying `K₀`), so
`T18F4O1C7`'s conclusion holds outright; its content is the bound at small `η`. -/
theorem o1c7_at_of_two_le (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ c₁ : ℝ) (K₀ : T18C7Consts) {η : ℝ} (hη : 2 ≤ η) :
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η :=
  o1c7_at_of_certS p hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ c₁ K₀
    (lt_of_lt_of_le two_pos hη)
    (o1cert_C7rS_of_one_le p D E c c₁ ARev pRev b₂ (by linarith) K₀)

end PositiveQMetric

#print axioms PositiveQMetric.o1c7_at_of_two_le
#print axioms PositiveQMetric.o1c7_localWorkingEvent_mono
#print axioms PositiveQMetric.o1c7_place_congr
#print axioms PositiveQMetric.o1c7Rec_agree
#print axioms PositiveQMetric.o1c7_event_mono
#print axioms PositiveQMetric.o1c7_geom_congr
#print axioms PositiveQMetric.o1c7_okC7r_congr
#print axioms PositiveQMetric.o1c7_hasCompactSupport
#print axioms PositiveQMetric.o1c7_cm_placed
#print axioms PositiveQMetric.o1c7_at_of_certS
#print axioms PositiveQMetric.o1c7_of_certS
