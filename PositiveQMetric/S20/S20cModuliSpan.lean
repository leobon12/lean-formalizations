import PositiveQMetric.S20.S20cModuliOcc
import PositiveQMetric.S20.S20SpanCapR
import PositiveQMetric.S20.S20CoreConnect
import HigherDimLQGMetric.Field.SphereBump

/-!
# S20c-Moduli: the span cap on a local event (clause (iii))

Lemma 13.37 for the canonical metric against itself (`D = E`), at the explicit thin shells
`t4spR (16/5)` inside `{16/5 < |x|_∞ < 15/4}` (`s19_lemma13_37_of_shellMesh`, inputs
`t4sc_inputsAt_holds`), gives an a.e.-finite discounted shell cost `Hs` and, almost surely, the
shell connectors. Three steps turn it into the span cap of `S20cModuliSample` on a local event:

* **deterministic glue** (`s20mod_spanCap_piece`): a relevant geodesic piece, parametrized by
  arclength (`s20go_geodesic_arclength`) and rescaled to `[0,1]` with the arclength measure, has
  no shortcut at ratio `1/2`; S20-SpanCapR's `s20scr_spanCap_det` bounds the span between its
  visits to `{r ≤ 3}` by `1/(1-q) + Hs/(1/2+ε)`;
* **locality** (`s20mod_shellCost_congr`): every shell cost `H_j` is a function of the internal
  metric on the fixed annulus `ann 0 (1/4) (8d)` and of sphere averages of the field on spheres
  inside it (the patch buffers, arms, edge boxes and unit spheres all lie in the shells). Curves
  of finite length in the annulus are curves for both metrics (`s20mod_continuousOn_transfer`);
* **quantile**: `Hs < ∞` a.s., so `P(Hs > n) → 0` (continuity of measure).

Main result: `s20mod_spanCapInput_holds : S20modSpanCapInput p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox cbox)
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ### Transfer of curves, lengths and internal distances -/

section Transfer

variable {α : Type*}

/-- A finite-length curve in `V` for `A` is a curve for every `A'` with the same internal metric
on `V`: `A'(P s, P t)` is at most the `A`-length of `P` on `[s, t]`, which is continuous in the
endpoints (Mathlib's `continuousWithinAt_variationOnFromTo_iff`). -/
theorem s20mod_continuousOn_transfer {A A' : ExtMetric α} {V : Set α}
    (h : E24SameInternal A A' V) {P : ℝ → α} {a b : ℝ}
    (hc : ContinuousOn (A.pt ∘ P) (Icc a b)) (hfin : A.len P a b ≠ ∞)
    (hV : MapsTo P (Icc a b) V) : ContinuousOn (A'.pt ∘ P) (Icc a b) := by
  set g : ℝ → A.Space := A.pt ∘ P with hg
  have hbv : BoundedVariationOn g (Icc a b) := hfin
  have hloc : LocallyBoundedVariationOn g (Icc a b) := hbv.locallyBoundedVariationOn
  intro x hx
  set φ : ℝ → ℝ := variationOnFromTo g (Icc a b) a with hφ
  have haI : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hφc : ContinuousWithinAt φ (Icc a b) x :=
    (hbv.continuousWithinAt_variationOnFromTo_iff haI hx).mpr (hc x hx)
  -- the key bound, for ordered pairs
  have hkey : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y ≤ z →
      A' (P y, P z) ≤ ENNReal.ofReal (φ z - φ y) := by
    intro y hy z hz hyz
    have hsub : Icc y z ⊆ Icc a b := Icc_subset_Icc hy.1 hz.2
    have h1 := e24_dist_le_curveLength h hyz (hc.mono hsub) (hV.mono_left hsub)
    have h2 : φ z - φ y = variationOnFromTo g (Icc a b) y z := by
      rw [hφ, variationOnFromTo.sub_right hloc haI hz hy]
    have h3 : variationOnFromTo g (Icc a b) y z = (eVariationOn g (Icc y z)).toReal := by
      rw [variationOnFromTo.eq_of_le _ _ hyz, inter_eq_right.mpr hsub]
    have hfin' : eVariationOn g (Icc y z) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (eVariationOn.mono _ hsub)
    rw [h2, h3, ENNReal.ofReal_toReal hfin']
    exact h1
  have hbound : ∀ y ∈ Icc a b, edist ((A'.pt ∘ P) y) ((A'.pt ∘ P) x) ≤
      ENNReal.ofReal |φ y - φ x| := by
    intro y hy
    rcases le_total y x with hyx | hxy
    · have := hkey y hy x hx hyx
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      exact (le_abs_self _).trans (by rw [abs_sub_comm])
    · have := hkey x hx y hy hxy
      rw [edist_comm]
      exact this.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [ContinuousWithinAt, EMetric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun y => ENNReal.ofReal |φ y - φ x|) (𝓝[Icc a b] x) (𝓝 0) := by
    have h1 : Tendsto (fun y => |φ y - φ x|) (𝓝[Icc a b] x) (𝓝 0) := by
      have h := (hφc.sub (continuousWithinAt_const (b := φ x))).abs
      have h' : Tendsto (fun y => |φ y - φ x|) (𝓝[Icc a b] x) (𝓝 (|φ x - φ x|)) := h
      rwa [sub_self, abs_zero] at h'
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  filter_upwards [hlim (Iio_mem_nhds hε), self_mem_nhdsWithin] with y hy hyI
  exact lt_of_le_of_lt (hbound y hyI) hy

/-- Internal distances in a subset of `V` agree. -/
theorem s20mod_pairInternal_congr {A A' : ExtMetric α} {V K : Set α}
    (hS : E24SameInternal A A' V) (hKV : K ⊆ V) (x y : α) :
    S19.pairInternal A K x y = S19.pairInternal A' K x y := by
  unfold S19.pairInternal
  split_ifs with hxy
  · simp only [ExtMetric.internal]
    exact (e24_internal_eq_of_sameInternal hKV hS x y).symm
  · rfl

/-- SV-19.14's intrinsic excess is determined by the internal metric on `V` when the buffer and
all tested arms lie in `V`. -/
theorem s20mod_anchoredExcess_congr {A A' : ExtMetric α} {V U : Set α}
    (hS : E24SameInternal A A' V) (hUV : U ⊆ V) {Arms : (ℝ → α) → ℝ → ℝ → Prop}
    (hArms : ∀ P a b, Arms P a b → MapsTo P (Icc a b) V) (u : α) (θ : ℝ) (sl : ℝ≥0∞) :
    S19.anchoredExcess A U Arms u θ sl = S19.anchoredExcess A' U Arms u θ sl := by
  have key : ∀ {B B' : ExtMetric α}, E24SameInternal B B' V →
      S19.anchoredExcess B U Arms u θ sl ≤ S19.anchoredExcess B' U Arms u θ sl := by
    intro B B' hBB
    refine iSup_le fun P => iSup_le fun a => iSup_le fun b => iSup_le fun hArm =>
      iSup_le fun hc => iSup_le fun hl => ?_
    have hV := hArms P a b hArm
    have hc' : B'.IsCurve P a b := ⟨hc.1, s20mod_continuousOn_transfer hBB hc.2 hl.ne hV⟩
    have hlen : B'.len P a b = B.len P a b := e24_curveLength_eq hBB hc.2 hc'.2 hV
    have hcpi : S19.curvePointInternal B' U P a b u = S19.curvePointInternal B U P a b u := by
      simp only [S19.curvePointInternal, s20mod_pairInternal_congr hBB hUV]
    have hl' : B'.len P a b < ∞ := by rw [hlen]; exact hl
    refine le_iSup_of_le P (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hArm
      (le_iSup_of_le hc' (le_iSup_of_le hl' ?_)))))
    rw [hlen, hcpi]
  exact le_antisymm (key hS) (key hS.symm)

end Transfer

variable {d : ℕ}

theorem s20mod_four_le_of_not_mem {x : Space d} (hx : x ∉ obox (0 : Space d) (4 * 1)) :
    4 ≤ s20Rad x := by
  rw [s20_mem_obox_iff (by norm_num), sub_zero] at hx
  linarith [not_lt.mp hx]

/-! ### The deterministic span cap along a relevant geodesic piece -/

/-- **Lemma 13.37 (2) along a relevant geodesic piece**, from the shell connectors of the
metric against itself: the arclength parametrization rescaled to `[0, 1]`, the arclength
measure, ratio `c = 1/2` (no shortcut: a geodesic's internal distance is at least its length). -/
theorem s20mod_spanCap_piece {E : ExtMetric (Space d)} (hval : Continuous E.val)
    (hlen : E.IsLength) {R : ℕ → ℝ} (hR : StrictMono R) (hR0 : 16 / 5 ≤ R 0) {Rb : ℝ}
    (hRb : ∀ j, R j ≤ Rb) (hRb' : Rb < 15 / 4) {ε : ℝ} (hε : 0 < ε) {H : ℕ → ℝ≥0∞}
    (hconn : S19.B2ShellConnectors E E 0 R ε 1 H) {J : ℝ → Space d} {c e t : ℝ}
    (hrel : S20cRelevant E J c e t) :
    ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
      E (J u, J v) ≤ ENNReal.ofReal (1 / (1 - ε / (1 / 2 + ε))) +
        (∑' j, ENNReal.ofReal ((ε / (1 / 2 + ε)) ^ j) * H j) / ENNReal.ofReal (1 / 2 + ε) := by
  intro u hu v hv hJu hJv
  obtain ⟨⟨hce, hJc, _, _, hfin, hgeo⟩, -, -, hJc4, hJe4⟩ := hrel
  obtain ⟨P, L, hL0, -, hPcont, -, hspeed, hP0, hPL, hspan⟩ :=
    s20go_geodesic_arclength hval hlen hce hJc hfin hgeo
  have hAw : E.weighted (fun _ => (1 : ℝ)) continuous_const (fun _ => one_pos) = E :=
    S14.weighted_eq_self_of_one E hlen _ _ _ (fun _ => rfl)
  have hdist : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L, E (P i, P j) = ENNReal.ofReal |i - j| := by
    intro i hi j hj
    have := hspeed i hi j hj
    rwa [hAw] at this
  set Bd : ℝ≥0∞ := ENNReal.ofReal (1 / (1 - ε / (1 / 2 + ε))) +
    (∑' j, ENNReal.ofReal ((ε / (1 / 2 + ε)) ^ j) * H j) / ENNReal.ofReal (1 / 2 + ε) with hBd
  set K : Set (Space d) := s20chColl d with hK
  -- the rescaled path and the arclength measure
  set P' : ℝ → Space d := fun s => P (L * s) with hP'
  set μ : Measure ℝ := (ENNReal.ofReal L) • (volume.restrict (Icc (0 : ℝ) 1)) with hμ
  have hμIcc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      μ (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
    intro a b ha hab hb
    rw [hμ, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_Icc, smul_eq_mul,
      ← ENNReal.ofReal_mul hL0]
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have : NullSingletonClass μ := ⟨fun x => by
    rw [hμ, Measure.smul_apply, smul_eq_mul]
    have : volume.restrict (Icc (0 : ℝ) 1) {x} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le) bot_le
    rw [this, mul_zero]⟩
  have hP'mem : ∀ s ∈ Icc (0 : ℝ) 1, L * s ∈ Icc 0 L := fun s hs =>
    ⟨mul_nonneg hL0 hs.1, by nlinarith [hs.2]⟩
  have hP'dist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      E (P' s, P' s') = ENNReal.ofReal (L * |s - s'|) := by
    intro s hs s' hs'
    rw [hP', hdist _ (hP'mem s hs) _ (hP'mem s' hs'), ← mul_sub, abs_mul, abs_of_nonneg hL0]
  have hPc' : ContinuousOn P' (Icc 0 1) :=
    hPcont.comp (continuousOn_const.mul continuousOn_id) hP'mem
  have hP'0 : P' 0 ∉ s20W d := by
    intro h
    have h4 := s20mod_four_le_of_not_mem hJc4
    have : s20Rad (P (L * 0)) < 4 := h
    rw [mul_zero, hP0] at this
    linarith
  have hP'1 : P' 1 ∉ s20W d := by
    intro h
    have h4 := s20mod_four_le_of_not_mem hJe4
    have : s20Rad (P (L * 1)) < 4 := h
    rw [mul_one, hPL] at this
    linarith
  have hdom : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P' (Icc a b) (s20scrShells d) →
      E.len P' a b ≤ μ (Icc a b) := by
    intro a b ha hab hb _
    rw [hμIcc a b ha hab hb]
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    have hlip : LipschitzOnWith (Real.toNNReal L) (E.pt ∘ P') (Icc a b) := by
      intro s hs s' hs'
      show E (P' s, P' s') ≤ _
      rw [hP'dist s (hsub hs) s' (hsub hs'), edist_dist, Real.dist_eq,
        ENNReal.ofReal_mul hL0, ENNReal.ofReal_coe_nnreal.symm.trans
          (by rw [Real.coe_toNNReal _ hL0])]
    have hv := hlip.comp_eVariationOn_le (g := id) (s := Icc a b) (fun _ h => h)
    have hv' : E.len P' a b ≤ (Real.toNNReal L : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
      simpa only [ExtMetric.len, curveLength, Function.comp_id, eVariationOn_id_Icc] using hv
    refine hv'.trans_eq ?_
    rw [ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hL0]
  have hno : ¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P' a ∈ s20scrShells d ∧
      P' t ∈ s20scrShells d ∧ (∃ u ∈ Icc a t, P' u ∈ s20chColl d) ∧
      ∃ ha : P' a ∈ s20W d, ∃ ht : P' t ∈ s20W d,
      ENNReal.ofReal 1 ≤ μ (Icc a t) ∧
      E.internal (s20W d) (⟨P' a, ha⟩, ⟨P' t, ht⟩) < ENNReal.ofReal (1 / 2) * μ (Icc a t) := by
    rintro ⟨a, t', ha, hat, ht1, -, -, -, haW, htW, -, hlt⟩
    have h1 := E.le_internal (s20W d) (⟨P' a, haW⟩, ⟨P' t', htW⟩)
    have h2 : E (P' a, P' t') = μ (Icc a t') := by
      rw [hP'dist a ⟨ha, by linarith⟩ t' ⟨by linarith, ht1⟩, hμIcc a t' ha hat.le ht1,
        abs_sub_comm, abs_of_nonneg (by linarith)]
    have h3 : ENNReal.ofReal (1 / 2) * μ (Icc a t') ≤ μ (Icc a t') :=
      mul_le_of_le_one_left' (by rw [ENNReal.ofReal_le_one]; norm_num)
    have : μ (Icc a t') < μ (Icc a t') := by
      calc μ (Icc a t') = E (P' a, P' t') := h2.symm
        _ ≤ _ := h1
        _ < _ := hlt
        _ ≤ _ := h3
    exact lt_irrefl _ this
  -- the bound between two visits
  have hpair : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L, P i ∈ K → P j ∈ K → i ≤ j →
      ENNReal.ofReal (j - i) ≤ Bd := by
    intro i hi j hj hPi hPj hij
    rcases eq_or_lt_of_le hij with hEq | hlt
    · rw [hEq, sub_self, ENNReal.ofReal_zero]; exact bot_le
    have hLpos : 0 < L := lt_of_le_of_lt hi.1 (hlt.trans_le hj.2)
    have ht₁ : i / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hi.1 hL0, (div_le_one hLpos).mpr hi.2⟩
    have ht₂ : j / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hj.1 hL0, (div_le_one hLpos).mpr hj.2⟩
    have hP't₁ : P' (i / L) = P i := by
      rw [hP']; field_simp
    have hP't₂ : P' (j / L) = P j := by
      rw [hP']; field_simp
    have hle : i / L ≤ j / L := div_le_div_of_nonneg_right hij hL0
    have hcap := s20scr_spanCap_det hR hR0 hRb hRb' (by norm_num : (0 : ℝ) < 1 / 2) hε hconn
      hPc' hP'0 hP'1 hdom one_pos le_rfl hno ht₁.1 hle ht₂.2
      (by rw [hP't₁]; exact hPi) (by rw [hP't₂]; exact hPj)
    rw [hμIcc _ _ ht₁.1 hle ht₂.2] at hcap
    have heq : L * (j / L - i / L) = j - i := by field_simp
    rw [heq] at hcap
    exact hcap
  -- the visit span
  have hspanB : ENNReal.ofReal (S15.visitSpan P L K) ≤ Bd := by
    unfold S15.visitSpan
    split_ifs with hne
    · have hcl : IsClosed (S15.visitTimes P L K) := by
        have hKc : IsClosed K := isClosed_le (continuous_s20Rad d) continuous_const
        exact hPcont.preimage_isClosed_of_isClosed isClosed_Icc hKc
      have hbdd : Bornology.IsBounded (S15.visitTimes P L K) :=
        (Metric.isBounded_Icc 0 L).subset inter_subset_left
      have hsup := hcl.csSup_mem hne hbdd.bddAbove
      have hinf := hcl.csInf_mem hne hbdd.bddBelow
      exact hpair _ hinf.1 _ hsup.1 hinf.2 hsup.2 (csInf_le hbdd.bddBelow hsup)
    · rw [ENNReal.ofReal_zero]; exact bot_le
  exact (hspan u hu v hv K hJu hJv).trans hspanB

/-! ### Locality of Lemma 13.37's shell costs -/

theorem s20mod_aff_one (y : Space d) : s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' y = y := by
  rw [s19Aff_apply, zero_add, one_smul]

theorem s20mod_rad_eq_linf (c x : Space d) : linfDist c x = s20Rad (x - c) := rfl

/-- Points within `4η` of an anchor of a shell inside `{1/2 ≤ r ≤ 5}` lie in the annulus. -/
theorem s20mod_mesh_mem_V (hd : 1 ≤ d) {M : S19ShellMeshData} (hM1 : 1 / 2 ≤ M.r₁)
    (hM2 : M.r₂ ≤ 5) {n : Fin d → ℤ} (hn : n ∈ s19Layer d M.K) {x : Space d}
    (hx : linfDist (M.anchor n) x ≤ 4 * M.η) : x ∈ (s20modV d : Set (Space d)) := by
  obtain ⟨h1, h2⟩ := M.s19_mesh_clearance hn hx
  have h0 : linfDist 0 x = s20Rad x := by rw [s20mod_rad_eq_linf, sub_zero]
  rw [h0] at h1 h2
  exact s20mod_mem_V hd (by linarith) (by linarith)

/-- Coded patch arms lie in the annulus. -/
theorem s20mod_patchArm_mem_V (hd : 1 ≤ d) {M : ℕ → S19ShellMeshData}
    (hM1 : ∀ j, 1 / 2 ≤ (M j).r₁) (hM2 : ∀ j, (M j).r₂ ≤ 5) {j : ℕ} {n : Fin d → ℤ}
    (hn : n ∈ s19Layer d (M j).K) {A : ℝ → Space d} {a b : ℝ}
    (hA : S19.codeArm (s19PatchCodes 0 one_pos M j n) A a b) :
    MapsTo A (Icc a b) (s20modV d : Set (Space d)) := by
  obtain ⟨hab, hc, hcode⟩ := hA
  intro s hs
  have hba : 0 < b - a := by linarith
  let t : unitInterval := ⟨(s - a) / (b - a),
    ⟨div_nonneg (by linarith [hs.1]) hba.le, (div_le_one hba).mpr (by linarith [hs.2])⟩⟩
  have ht := (hcode.2 t).2
  have hval : (S19.affCode A hab.le hc) t = A s := by
    show A (a + ((s - a) / (b - a)) * (b - a)) = A s
    congr 1
    field_simp
    ring
  rw [hval, s20mod_aff_one] at ht
  have hη := (M j).η_pos
  exact s20mod_mesh_mem_V hd (hM1 j) (hM2 j) hn (by linarith)

/-- Small spheres about an anchor lie in the annulus. -/
theorem s20mod_sphere_vertex_mem_V (hd : 1 ≤ d) {M : S19ShellMeshData} (hM1 : 1 / 2 ≤ M.r₁)
    (hM2 : M.r₂ ≤ 5) {n : Fin d → ℤ} (hn : n ∈ s19Layer d M.K) {r : ℝ}
    (hr : |r| ≤ 2 * (M.η : ℝ)) : sphere (M.anchor n) |r| ⊆ (s20modV d : Set (Space d)) := by
  intro y hy
  rw [mem_sphere, dist_eq_norm] at hy
  have h1 := s20mod_rad_le_norm (y - M.anchor n)
  have hη := M.η_pos
  exact s20mod_mesh_mem_V hd hM1 hM2 hn (by rw [s20mod_rad_eq_linf]; linarith)

/-- Small spheres about the midpoint of a mesh edge lie in the annulus. -/
theorem s20mod_sphere_edge_mem_V (hd : 1 ≤ d) {M : S19ShellMeshData} (hM1 : 1 / 2 ≤ M.r₁)
    (hM2 : M.r₂ ≤ 5) {v w : Fin d → ℤ} (hv : v ∈ s19Layer d M.K)
    (hvw : ∀ i, |v i - w i| ≤ 1) {r : ℝ} (hr : |r| ≤ 2 * (M.η : ℝ)) :
    sphere (s19EdgeMid M s(v, w)) |r| ⊆ (s20modV d : Set (Space d)) := by
  intro y hy
  rw [mem_sphere, dist_eq_norm] at hy
  set c : Space d := s19EdgeMid M s(v, w) with hc
  have hη := M.η_pos
  have h1 := s20mod_rad_le_norm (y - c)
  have hcv : s20Rad (c - M.anchor v) ≤ (M.η : ℝ) / 2 := by
    refine s20mod_cr_le_of (by positivity) fun i => ?_
    have e : (c - M.anchor v) i = (M.η : ℝ) / 2 * ((w i : ℝ) - v i) := by
      show (1 / 2 : ℝ) * (M.anchor v i + M.anchor w i) - M.anchor v i = _
      simp only [S19ShellMeshData.anchor, s19GridPt_apply]
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have : |(w i : ℝ) - v i| ≤ 1 := by
      rw [abs_sub_comm]; exact_mod_cast hvw i
    nlinarith
  have htri := S15.cubicalRadius_sub_le y c (M.anchor v)
  have hle : linfDist (M.anchor v) y ≤ 4 * M.η := by
    rw [s20mod_rad_eq_linf]
    change cubicalRadius (y - M.anchor v) ≤ _
    have e1 : cubicalRadius (y - c) = s20Rad (y - c) := rfl
    have e2 : cubicalRadius (c - M.anchor v) = s20Rad (c - M.anchor v) := rfl
    rw [e1, e2] at htri
    linarith
  exact s20mod_mesh_mem_V hd hM1 hM2 hv hle

/-- **Each shell cost of Lemma 13.37 is local**: two fields with the same restriction to the
annulus whose metrics have the same internal metric on it have the same shell costs. -/
theorem s20mod_shellCost_congr (hd : 1 ≤ d) (E : Distribution d → ExtMetric (Space d))
    (ξ Q : ℝ) (M : ℕ → S19ShellMeshData) (hM1 : ∀ j, 1 / 2 ≤ (M j).r₁)
    (hM2 : ∀ j, (M j).r₂ ≤ 5) (δ : ℕ → (Fin d → ℤ) ⊕ Sym2 (Fin d → ℤ) → ℝ)
    (hδ : ∀ j i, |δ j i| ≤ 2 * ((M j).η : ℝ)) (θ : ℝ) {g g' : Distribution d}
    (hS : E24SameInternal (E g) (E g') (s20modV d))
    (hres : restrictTo (s20modV d) g = restrictTo (s20modV d) g') (j : ℕ) :
    S19.b2ShellCost E id ξ Q 0 1 (s19FamV (d := d) M) (s19FamEd (d := d) M)
        (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' (s19FamU M j v))
        (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' s19FamBuf M j v)
        (s19PatchCodes 0 one_pos M)
        (fun j e => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' s19FamBox M j e) δ
        (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne' M) θ j g =
      S19.b2ShellCost E id ξ Q 0 1 (s19FamV (d := d) M) (s19FamEd (d := d) M)
        (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' (s19FamU M j v))
        (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' s19FamBuf M j v)
        (s19PatchCodes 0 one_pos M)
        (fun j e => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' s19FamBox M j e) δ
        (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne' M) θ j g' := by
  have hunit : ∀ (r : ℝ) (x : Space d), sphere x |r| ⊆ (s20modV d : Set (Space d)) →
      S19.fieldUnit ξ Q (id g) r x = S19.fieldUnit ξ Q (id g') r x := by
    intro r x hsub
    obtain ⟨F, -, hF⟩ := exists_measurable_sphereAvg_eq_restrictTo (U := s20modV d) hsub
    simp only [S19.fieldUnit, id, hF g, hF g', hres]
  have hu0 : S19.fieldUnit ξ Q (id g) 1 0 = S19.fieldUnit ξ Q (id g') 1 0 :=
    hunit 1 0 (by rw [abs_one]; exact s20mod_sphere_sub hd)
  have himg : ∀ S : Set (Space d), s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' S = S := by
    intro S
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [s20mod_aff_one]; exact hx
    · intro hy; exact ⟨y, hy, s20mod_aff_one y⟩
  unfold S19.b2ShellCost S19.shellBudget
  rw [hu0]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases i with v | e
  · have hv : v ∈ s19Layer d (M j).K := Finset.inl_mem_disjSum.mp hi
    have hsph : sphere (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne' M j (Sum.inl v))
        |1 * δ j (Sum.inl v)| ⊆ (s20modV d : Set (Space d)) := by
      show sphere (s19Aff 0 _ ((M j).anchor v)) _ ⊆ _
      rw [s20mod_aff_one, one_mul]
      exact s20mod_sphere_vertex_mem_V hd (hM1 j) (hM2 j) hv (hδ j _)
    have hbuf : s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' s19FamBuf M j v ⊆
        (s20modV d : Set (Space d)) := by
      rw [himg]
      intro x hx
      exact s20mod_mesh_mem_V hd (hM1 j) (hM2 j) hv hx
    simp only [Sum.elim_inl]
    rw [hunit _ _ hsph, s20mod_anchoredExcess_congr hS hbuf
      (fun P a b hP => s20mod_patchArm_mem_V hd hM1 hM2 hv hP)]
  · have he := Finset.inr_mem_disjSum.mp hi
    have he' := he
    unfold s19FamEd at he'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at he'
    obtain ⟨⟨v, w⟩, ⟨⟨hv, hw⟩, hadj⟩, rfl⟩ := he'
    have hvw : ∀ i, |v i - w i| ≤ 1 := hadj.2.2.2
    have hsph : sphere (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne' M j (Sum.inr s(v, w)))
        |1 * δ j (Sum.inr s(v, w))| ⊆ (s20modV d : Set (Space d)) := by
      show sphere (s19Aff 0 _ (s19EdgeMid (M j) s(v, w))) _ ⊆ _
      rw [s20mod_aff_one, one_mul]
      exact s20mod_sphere_edge_mem_V hd (hM1 j) (hM2 j) hv hvw (hδ j _)
    have hbox : s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' '' s19FamBox M j s(v, w) ⊆
        (s20modV d : Set (Space d)) := by
      rw [himg]
      rintro x ⟨n, hn, hx⟩
      have hnl : n ∈ s19Layer d (M j).K := by
        rcases Sym2.mem_iff.mp hn with rfl | rfl
        · exact hv
        · exact hw
      have hη := (M j).η_pos
      exact s20mod_mesh_mem_V hd (hM1 j) (hM2 j) hnl (by linarith)
    simp only [Sum.elim_inr, S19.edgeInternal_mk]
    rw [hunit _ _ hsph, s20mod_pairInternal_congr hS hbox]

/-! ### The span cap on a local event -/

/-- **The local event from an a.e.-finite local shell cost.** -/
theorem s20mod_spanCap_of_cost (p : Parameters) {Ecan : Rule p} (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) {R : ℕ → ℝ} (hR : StrictMono R) (hR0 : 16 / 5 ≤ R 0) {Rb : ℝ}
    (hRb : ∀ j, R j ≤ Rb) (hRb' : Rb < 15 / 4) {ε' : ℝ} (hε' : 0 < ε')
    (Hj : ℕ → Distribution p.d → ℝ≥0∞)
    (hHm : AEMeasurable (S19.b2Discounted (ε' / (1 / 2 + ε')) Hj) (normLGFLaw p.d))
    (hae : ∀ᵐ g ∂normLGFLaw p.d, S19.b2Discounted (ε' / (1 / 2 + ε')) Hj g < ∞ ∧
      S19.B2ShellConnectors (Ecan g).toExtMetric (Ecan g).toExtMetric 0 R ε' 1
        (fun j => Hj j g))
    {Good : Distribution p.d → Prop} (hGood : ∀ᵐ g ∂normLGFLaw p.d, Good g)
    (hloc : ∀ g g', Good g → Good g' →
      e24Recentered (s20modV p.d) 0 1 g = e24Recentered (s20modV p.d) 0 1 g' →
        ∀ j, Hj j g = Hj j g')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∃ G : Set (Distribution p.d), S20cCL p (1 / 4) (8 * p.d) G ∧
      (normLGFLaw p.d).real Gᶜ ≤ ε ∧
      ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → ∀ J c e t, S20cRelevant (Ecan g).toExtMetric J c e t →
        ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
          (Ecan g).toExtMetric (J u, J v) ≤ ENNReal.ofReal A := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set q : ℝ := ε' / (1 / 2 + ε') with hq
  set Hs := S19.b2Discounted q Hj with hHs
  set μ := normLGFLaw p.d with hμ
  -- the quantile
  set s : ℕ → Set (Distribution p.d) := fun n => {g | (n : ℝ≥0∞) < Hs g} with hs
  have hsm : ∀ n, NullMeasurableSet (s n) μ := fun n => hHm.nullMeasurable measurableSet_Ioi
  have hanti : Antitone s := fun m n hmn g (hg : (n : ℝ≥0∞) < Hs g) =>
    show (m : ℝ≥0∞) < Hs g from lt_of_le_of_lt (by exact_mod_cast hmn) hg
  have hlim := tendsto_measure_iInter_atTop hsm hanti ⟨0, measure_ne_top _ _⟩
  have hnull : μ (⋂ n, s n) = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.mp (hae.mono fun g hg => hg.1))
    simp only [mem_iInter] at hg
    intro hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact lt_asymm hn (hg n)
  rw [hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have hn' : μ (s n) < ENNReal.ofReal ε := hn
  set G : Set (Distribution p.d) := (s n)ᶜ with hG
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by linarith)]; linarith
  set A : ℝ := 1 / (1 - q) + (n : ℝ) / (1 / 2 + ε') with hA
  refine ⟨A, G, ?_, ?_, ?_⟩
  · -- completed-local
    refine ⟨s20modV p.d, Good, fun x hx => hx, (hsm n).compl, hGood,
      fun g g' hg hg' hrec => ?_⟩
    have hHs' : Hs g = Hs g' := by
      simp only [hHs, S19.b2Discounted, hloc g g' hg hg' hrec]
    simp only [hG, hs, mem_compl_iff, mem_ofPred_eq, hHs']
  · rw [hG, compl_compl]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hn'.le
  · filter_upwards [hae, s20c_ae_sample p hCan hE, i16_ae_isLength_of_preStrong hE.2.1] with
      g hg hcont hlen hgG J c e t hrel u hu v hv hJu hJv
    have hcap := s20mod_spanCap_piece hcont.1 hlen hR hR0 hRb hRb' hε' hg.2 hrel u hu v hv
      hJu hJv
    have hgn : Hs g ≤ n := by
      have : g ∉ s n := hgG
      simpa [hs] using this
    have hsum : (∑' j, ENNReal.ofReal ((ε' / (1 / 2 + ε')) ^ j) * Hj j g) ≤ n := hgn
    refine hcap.trans ?_
    have hpos : (0 : ℝ) < 1 / 2 + ε' := by linarith
    have h1q : (0 : ℝ) ≤ 1 / (1 - q) := by
      have : 0 < 1 - q := by linarith
      positivity
    calc ENNReal.ofReal (1 / (1 - ε' / (1 / 2 + ε'))) +
          (∑' j, ENNReal.ofReal ((ε' / (1 / 2 + ε')) ^ j) * Hj j g) /
            ENNReal.ofReal (1 / 2 + ε')
        ≤ ENNReal.ofReal (1 / (1 - q)) + (n : ℝ≥0∞) / ENNReal.ofReal (1 / 2 + ε') :=
          add_le_add le_rfl (ENNReal.div_le_div_right hsum _)
      _ = ENNReal.ofReal A := by
          rw [hA, ENNReal.ofReal_add h1q (by positivity),
            ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]

/-- **S20c-Moduli, clause (iii): Lemma 13.37's span cap on a local event, PROVED.** -/
theorem s20mod_spanCapInput_holds (p : Parameters) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∃ G : Set (Distribution p.d),
        S20cCL p (1 / 4) (8 * p.d) G ∧ (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → ∀ J c e t,
          S20cRelevant (Ecan g).toExtMetric J c e t →
          ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
            (Ecan g).toExtMetric (J u, J v) ≤ ENNReal.ofReal A := by
  intro Ecan hCan hE _hNorm ε hε
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd1 : 1 ≤ p.d := by omega
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have h0 : (0 : ℝ) ≤ 16 / 5 := by norm_num
  have h1 : (16 / 5 : ℝ) < 15 / 4 := by norm_num
  obtain ⟨⟨_, _, _, _, _, loc, Rl, hU3⟩, Y, hcore, hpt⟩ :=
    t4sc_inputsAt_holds p Ecan hCan hE (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
      (t4spR_mono h1) (t4spR_gap _) (t4spN_spec h1)
  have hU8 : S19.U8ComparisonInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) 1 :=
    ⟨one_pos, ae_of_all _ fun g x y => by rw [ENNReal.ofReal_one, one_mul]⟩
  obtain ⟨pm, B, ε', hp, hp1, hB, hε', hsmall, -, -, hHm, -, hae⟩ :=
    s19_lemma13_37_of_shellMesh (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
      (t4spR_mono h1) (t4spR_le h1) (t4spR_gap _) (t4spN_spec h1) p.dimension (normLGFLaw p.d)
      hnorm.1 (fun g => (Ecan g).toExtMetric) (fun g => (Ecan g).toExtMetric) hU8 loc Rl
      hU3 p.ξ.2 hE.1 0 one_pos Y hcore hpt (c := 1 / 2) (by norm_num)
  have hsm : StrictMono (t4spR (16 / 5)) := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have h1' := t4spR_gap (16 / 5 : ℝ) j
    have h2 : 0 < t4spA (16 / 5 : ℝ) * (1 / 2 : ℝ) ^ j := mul_pos (t4spA_pos h1) (by positivity)
    linarith
  have hr1 : (fun j => (1 : ℝ) * t4spR (16 / 5) j) = t4spR (16 / 5) := funext fun j => one_mul _
  obtain ⟨FE, hgood⟩ := s20mod_ae_good p hE
  refine s20mod_spanCap_of_cost p hCan hE hsm (t4spR_gt h1 0).le (t4spR_le h1) (t4spRb_lt h1)
    hε' _ hHm ?_ hgood ?_ hε
  · filter_upwards [hae, hnorm.2] with g hg hg0
    refine ⟨hg.1, ?_⟩
    have hunit : S19.fieldUnit p.ξ.1 (Q p) (id g) 1 0 = ENNReal.ofReal 1 := by
      have hg0' : sphereAvg g 1 0 = 0 := hg0
      simp only [S19.fieldUnit, id, hg0', mul_zero, Real.exp_zero, Real.one_rpow, mul_one]
    have h2 := hg.2.1
    rw [hunit, hr1] at h2
    rw [ENNReal.ofReal_one] at h2
    exact h2
  · intro g g' hg hg' hrec j
    have hres : restrictTo (s20modV p.d) g = restrictTo (s20modV p.d) g' := by
      have h0 := hrec
      simp only [e24Recentered, hg.1, hg'.1, neg_zero, addConst_zero] at h0
      exact h0
    refine s20mod_shellCost_congr hd1 (fun g => (Ecan g).toExtMetric) p.ξ.1 (Q p) _
      (fun j => ?_) (fun j => ?_) _ (fun j i => ?_) _ (s20mod_sameInternal hg hg' hrec) hres j
    · have := (t4spR_gt h1 j).le
      show (1 : ℝ) / 2 ≤ t4spR (16 / 5) j
      linarith
    · have := t4spR_le h1 (j + 1)
      have := t4spRb_lt h1
      show t4spR (16 / 5) (j + 1) ≤ 5
      linarith
    · rcases i with v | e
      · show |((s19FamilyMesh _ _ _ _ _ _ j).η : ℝ)| ≤ 2 * _
        have hη := (s19FamilyMesh (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
          (t4spR_mono h1) (t4spR_gap _) (t4spN_spec h1) j).η_pos
        rw [abs_of_pos hη]
        linarith
      · show |2 * ((s19FamilyMesh _ _ _ _ _ _ j).η : ℝ)| ≤ 2 * _
        have hη := (s19FamilyMesh (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
          (t4spR_mono h1) (t4spR_gap _) (t4spN_spec h1) j).η_pos
        rw [abs_of_pos (by linarith)]

end PositiveQMetric
