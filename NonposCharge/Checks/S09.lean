import NonposCharge.Defs.S09Cert
import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.S11.FlatEvents
import LQGMetric.Metric.InternalLimit

/-!
# Checks of the definitions for Section 9

Small proved statements which show that the notions of `Defs/S09.lean` and `Defs/S09Cert.lean` are neither empty nor trivial. Useful for proofs: `IsLocallyRegular.fam_apply` (for locally regular `D` the
function `D(·,·;F)` is lsc on `F × F`, so `D.fam F` is this function), `CertifiedM.certified`, `Certified.mono`, `centerAt_near`, `centerAt_near_centerAt`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-! ### Internal metrics of locally regular metrics are lsc -/

/-- The metric `min(D, r)` on a subset. It has the same paths and the same internal metric as `D`. -/
def cutMet (D : ExtMetric (Space d)) (F : Set (Space d)) (r : ℝ≥0∞) (hr : 0 < r) : ExtMetric F where
  dist p := min (D (p.1, p.2)) r
  isExtMetric := by
    refine ⟨fun x => by simp, fun x y h => ?_, fun x y => congrArg (min · r) (D.comm _ _), fun x y z => ?_⟩
    · rcases min_eq_iff.1 h with h | h
      · exact Subtype.ext ((D.eq_zero_iff _ _).1 h.1)
      · exact absurd h.1 hr.ne'
    · change min (D (x, z)) r ≤ min (D (x, y)) r + min (D (y, z)) r
      rcases le_total (D (x, y)) r with h1 | h1
      · rcases le_total (D (y, z)) r with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans (D.triangle _ _ _)
        · rw [min_eq_right h2]; exact (min_le_right _ _).trans le_add_self
      · rw [min_eq_right h1]; exact (min_le_right _ _).trans le_self_add

theorem lsc_cutMet {D : ExtMetric (Space d)} {F : Set (Space d)} {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ (x y : ℕ → Space d) (x₀ y₀ : Space d), (∀ n, x n ∈ F) → (∀ n, y n ∈ F) → x₀ ∈ F → y₀ ∈ F →
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → liminf (fun n => D (x n, y n)) atTop < r →
        D (x₀, y₀) ≤ liminf (fun n => D (x n, y n)) atTop) :
    LowerSemicontinuous fun p : F × F => cutMet D F r hr p := by
  intro p c hc
  by_contra hcon
  obtain ⟨u, hu, hle⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hc' : c < min (D (p.1, p.2)) r := hc
  have h1 : ∀ n, D ((u n).1, (u n).2) ≤ c := fun n => by
    have h2 : min (D ((u n).1, (u n).2)) r ≤ c := not_lt.1 (hle n)
    rcases min_le_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 (hc'.trans_le (min_le_right _ _)))
  have h2 : liminf (fun n => D (((u n).1 : Space d), ((u n).2 : Space d))) atTop ≤ c :=
    (liminf_le_liminf (Eventually.of_forall h1)).trans (liminf_const c).le
  have h3 := h (fun n => (u n).1) (fun n => (u n).2) p.1 p.2 (fun n => (u n).1.2) (fun n => (u n).2.2) p.1.2 p.2.2
    ((continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hu))
    ((continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto _).comp hu))
    (h2.trans_lt (hc'.trans_le (min_le_right _ _)))
  exact absurd (h3.trans h2) (not_le.2 (hc'.trans_le (min_le_left _ _)))

theorem internal_eq_cutMet (D : ExtMetric (Space d)) (F : Set (Space d)) {r : ℝ≥0∞} (hr : 0 < r) (x y : F) :
    D.internal F (x, y) = internalEDist univ ((cutMet D F r hr).pt x) ((cutMet D F r hr).pt y) := by
  let E := cutMet D F r hr
  have hE : ∀ u v : F, edist (E.pt u) (E.pt v) = min (edist (D.pt u) (D.pt v)) r := fun u v => rfl
  let e : ↥(D.pt '' F) ≃ₜ ↥(univ : Set E.Space) :=
    { toFun := fun u => ⟨E.pt ⟨D.val u, by obtain ⟨z, hz, h⟩ := u.2; rw [← h]; exact hz⟩, mem_univ _⟩
      invFun := fun v => ⟨D.pt (E.val v : F), ⟨_, (E.val v : F).2, rfl⟩⟩
      left_inv := fun u => rfl
      right_inv := fun v => rfl
      continuous_toFun := by
        refine EMetric.continuous_iff.2 fun b ε hε => ⟨ε, hε, fun a ha => ?_⟩
        exact (min_le_left _ _).trans_lt ha
      continuous_invFun := by
        refine EMetric.continuous_iff.2 fun b ε hε => ⟨min ε r, lt_min hε hr, fun a ha => ?_⟩
        have ha' : min (edist (D.pt (E.val a : F)) (D.pt (E.val b : F))) r < min ε r := ha
        exact lt_of_not_ge fun h => absurd ha' (not_lt.2 (min_le_min_right r h)) }
  have he : IsLocalIsometryOn e := by
    intro z
    refine ⟨Metric.eball z (r / 2), Metric.eball_mem_nhds z (ENNReal.half_pos hr.ne'), fun u hu v hv => ?_⟩
    have h1 : edist (D.pt (D.val u)) (D.pt (D.val v)) ≤ r := by
      have h2 : edist u v ≤ r / 2 + r / 2 :=
        (edist_triangle_right u v z).trans (add_le_add (Metric.mem_eball.1 hu).le (Metric.mem_eball.1 hv).le)
      rw [ENNReal.add_halves] at h2; exact h2
    exact min_eq_left h1
  exact (internalEDist_eq_of_isLocalIsometryOn he ⟨D.pt x, ⟨_, x.2, rfl⟩⟩ ⟨D.pt y, ⟨_, y.2, rfl⟩⟩).symm

/-- (r2) for a compact set `F` implies that `D(·,·;F)` is lsc on `F × F`. -/
theorem lsc_internal_of_lsc_below {D : ExtMetric (Space d)} {F : Set (Space d)} (hF : IsCompact F) {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ (x y : ℕ → Space d) (x₀ y₀ : Space d), (∀ n, x n ∈ F) → (∀ n, y n ∈ F) → x₀ ∈ F → y₀ ∈ F →
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → liminf (fun n => D (x n, y n)) atTop < r →
        D (x₀, y₀) ≤ liminf (fun n => D (x n, y n)) atTop) : LowerSemicontinuous (D.internal F) := by
  have hK : CompactSpace F := isCompact_iff_compactSpace.1 hF
  let m : EMetricSpace F := (inferInstance : EMetricSpace (cutMet D F r hr).Space)
  have hm : LowerSemicontinuous fun p : Unit × (F × F) => Appendix.testedDistance m p.2.1 p.2.2 :=
    (lsc_cutMet hr h).comp continuous_snd
  have h1 := Appendix.lemmaA2_compact_internal_lsc (S := Unit) (fun _ => m) hm (K := univ) isCompact_univ
  have h2 : LowerSemicontinuous fun p : F × F => Appendix.testedInternalDistance m univ p.1 p.2 :=
    h1.comp ((continuous_const (y := ())).prodMk continuous_id)
  exact (funext fun p => (internal_eq_cutMet D F hr p.1 p.2).symm : _ = D.internal F) ▸ h2

theorem IsLocallyRegular.lsc_internal {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)}
    (hF : IsCompact F) : LowerSemicontinuous (D.internal F) := by
  obtain ⟨r, hr, h⟩ := hD.lsc_below F hF
  exact lsc_internal_of_lsc_below hF hr h

theorem lsc_internal_of_continuous {D : ExtMetric (Space d)} (hD : Continuous fun p : Space d × Space d => D p)
    {F : Set (Space d)} (hF : IsCompact F) : LowerSemicontinuous (D.internal F) :=
  lsc_internal_of_lsc_below hF ENNReal.zero_lt_top fun _ _ x₀ y₀ _ _ _ _ hx hy _ =>
    ((hD.tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)).liminf_eq.ge

theorem isBounded_gridCube (s : ℝ) (v : Zd d) : Bornology.IsBounded (gridCube s v) := by
  have h : IsCompact (WithLp.toLp 2 '' Icc (fun i : Fin d => (2 : ℝ) ^ (-s) * v i) fun i => (2 : ℝ) ^ (-s) * (v i + 1) :
      Set (Space d)) := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  exact h.isBounded.subset fun x hx => ⟨WithLp.ofLp x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩

theorem Polycube.isCompact (F : Polycube d) : IsCompact (F : Set (Space d)) := by
  obtain ⟨T, hT⟩ := F.2.1
  refine Metric.isCompact_of_isClosed_isBounded F.1.isClosed ?_
  rw [hT]
  exact (Bornology.isBounded_biUnion T.finite_toSet).2 fun q _ => isBounded_gridCube _ _

/-- For a locally regular metric the family `D.fam` consists of the internal metrics themselves (Convention 9.4). -/
theorem IsLocallyRegular.fam_apply {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (F : Polycube d) (p : F.1 × F.1) :
    D.fam F p = intDist D F p.1 p.2 := epiOn_apply (hD.lsc_internal F.isCompact) p

/-! ### Examples -/

/-- The cubes `2^{-k}(v + [0,1]^d)` are polycubes. -/
def cubePoly (k : ℤ) (v : Zd d) : Polycube d :=
  ⟨⟨gridCube (k : ℝ) v, isClosed_gridCube _ _⟩, ⟨{(k, v)}, by simp [cubeUnion]⟩, by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨⟨WithLp.toLp 2 fun i => (2 : ℝ) ^ (-(k : ℝ)) * (v i + 1 / 2), ?_⟩, (convex_gridCube _ _).interior.isPreconnected⟩
    have ho : IsOpen {x : Space d | ∀ i, (2 : ℝ) ^ (-(k : ℝ)) * v i < x i ∧ x i < (2 : ℝ) ^ (-(k : ℝ)) * (v i + 1)} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
        (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)
    refine interior_maximal (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩) ho fun i => ?_
    constructor
    · change _ < (2 : ℝ) ^ (-(k : ℝ)) * (v i + 1 / 2); nlinarith
    · change (2 : ℝ) ^ (-(k : ℝ)) * (v i + 1 / 2) < _; nlinarith⟩

/-- `D_0` is the Euclidean metric. -/
theorem pathMet_zero (ξ : ℝ) (x y : Space d) : pathMet ξ 0 (x, y) = ENNReal.ofReal ‖y - x‖ := by
  rw [← S11.fieldLfpp_zero ξ x y]; rfl

theorem continuous_pathMet (ξ : ℝ) (f : C(Space d, ℝ)) : Continuous fun p : Space d × Space d => pathMet ξ f p := by
  have h := continuous_weightedDistanceIn_univ ξ f.continuous
  exact (funext fun p => (pathMet_apply ξ f p.1 p.2).symm : _ = fun p : Space d × Space d => pathMet ξ f p) ▸ h

/-- The Euclidean metric is locally regular. (For all `D_f` this is Lemma 9.3(a).) -/
theorem isLocallyRegular_euclid (ξ : ℝ) : IsLocallyRegular (pathMet (d := d) ξ 0) where
  isLength := pathMet_isLength ξ 0
  escape_pos V _ ϱ hϱ := by
    refine (ENNReal.ofReal_pos.2 hϱ).trans_le (le_iInf₂ fun x _ => le_iInf₂ fun y hy => ?_)
    rw [pathMet_zero]
    obtain ⟨i, hi⟩ : ∃ i, ϱ ≤ |y i - x i| := by
      by_contra h
      exact hy fun i => not_le.1 fun h' => h ⟨i, h'⟩
    refine ENNReal.ofReal_le_ofReal (hi.trans ?_)
    have h := PiLp.norm_apply_le (y - x) i
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h
  lsc_below V _ := ⟨⊤, ENNReal.zero_lt_top, fun x y x₀ y₀ _ _ _ _ hx hy _ => by
    have h := ((continuous_pathMet (d := d) ξ 0).tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)
    exact h.liminf_eq.ge⟩

/-- Not every extended metric is locally regular: (r1) fails if there are points `y_n` with `D(x, y_n) → 0` and `|x - y_n|_∞ ≥ ϱ`. -/
theorem not_isLocallyRegular {D : ExtMetric (Space d)} {x : Space d} {ϱ : ℝ} (hϱ : 0 < ϱ) {y : ℕ → Space d}
    (hy : ∀ n, y n ∉ obox x ϱ) (h : Tendsto (fun n => D (x, y n)) atTop (𝓝 0)) : ¬ IsLocallyRegular D := fun hD => by
  have h1 := hD.escape_pos {x} isCompact_singleton ϱ hϱ
  refine absurd (ge_of_tendsto' h fun n => ?_) (not_le.2 h1)
  exact (iInf₂_le x (mem_singleton x)).trans (iInf₂_le (y n) (hy n))

/-! ### Certificates -/

theorem intDist_anti (D : ExtMetric (Space d)) {U V : Set (Space d)} (h : U ⊆ V) (x y : Space d) :
    intDist D V x y ≤ intDist D U x y := internalEDist_anti (image_mono h) _ _

theorem le_intDist (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : D (x, y) ≤ intDist D U x y :=
  edist_le_internalEDist (D.pt '' U) (D.pt x) (D.pt y)

theorem cbox_mono (x : Space d) {r s : ℝ} (h : r ≤ s) : cbox x r ⊆ cbox x s := fun _ hy i => (hy i).trans h

theorem supNhd_mono (T : Set (Space d)) {r s : ℝ} (h : r ≤ s) : supNhd T r ⊆ supNhd T s :=
  fun _ ⟨y, hy, hx⟩ => ⟨y, hy, cbox_mono y h hx⟩

theorem subset_supNhd (T : Set (Space d)) {r : ℝ} (h : 0 ≤ r) : T ⊆ supNhd T r :=
  fun x hx => ⟨x, hx, fun i => by simpa using h⟩

theorem annA_subset : (annA : Set (Space d)) ⊆ cbox 0 17 := fun _ hx => cbox_mono 0 (by norm_num) hx.1

private theorem two_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- The certificate with margins implies the certificate. -/
theorem CertifiedM.certified {ξ q : ℝ} {L : ℕ} {n : ℕ∞} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (h : CertifiedM ξ q L n η D E) : Certified ξ q L n η D E where
  one_le := h.one_le
  bound i hi x hx := h.bound i hi x (annA_subset hx)
  lower l hl hn X hX x hx y _ hxy := by
    refine (h.lower l hl hn X hX x (annA_subset hx) y fun hy => hxy fun i => (hy i).trans_le ?_).trans (le_intDist _ _ _ _)
    have h1 : (2 : ℝ) ^ (2 - (l : ℝ)) = 4 * (2 : ℝ) ^ (-(l : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]; norm_num
    rw [h1]; linarith [two_pos (-(l : ℝ))]
  connect l hl hn T hT hc hA x hx y hy := by
    refine (intDist_anti E (supNhd_mono T ?_) x y).trans (h.connect l hl hn T hT hc hA x (subset_supNhd T (two_pos _).le hx) y
      (subset_supNhd T (two_pos _).le hy))
    linarith [two_pos (-(l : ℝ) / 2)]
  cubes l j hl hlj hn r v hr hA x hx y hy := by
    have h2 : ∀ x : Space d, cbox x (1 / 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)) ⊆ cbox x ((2 : ℝ) ^ (-(j : ℝ) / 2)) := fun x =>
      cbox_mono x (by linarith [two_pos (-(j : ℝ) / 2)])
    have hrj : r ≤ r + (2 : ℝ) ^ (-(j : ℝ)) := by linarith [two_pos (-(j : ℝ))]
    obtain ⟨x', hx', y', hy', h3, h4, h5⟩ := h.cubes l j hl hlj hn r v hr hA x (cbox_mono v hrj hx) y (cbox_mono v hrj hy)
    refine ⟨x', hx', y', hy', (intDist_anti E (h2 x) _ _).trans h3, (intDist_anti E (h2 y) _ _).trans h4,
      (intDist_anti E (cbox_mono v ?_) _ _).trans h5⟩
    have : (2 : ℝ) ^ (5 - (j : ℝ)) ≤ (2 : ℝ) ^ (6 - (j : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  coarse l hl hn T hT hc hA x hx y hy := by
    have h1 : 1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) := by linarith [two_pos (-(l : ℝ) / 2)]
    refine le_trans ?_ (h.coarse l hl hn T hT hc hA x (subset_supNhd T (two_pos _).le hx) y (subset_supNhd T (two_pos _).le hy))
    refine le_iInf₂ fun u hu => le_iInf₂ fun w hw => ?_
    exact ((iInf₂_le u (cbox_mono x h1 hu)).trans (iInf₂_le w (cbox_mono y h1 hw))).trans (intDist_anti E (supNhd_mono T h1) u w)

/-- Certificates are monotone in `Λ` (the remark after Definition 9.5). -/
theorem Certified.mono {ξ q : ℝ} {L L' : ℕ} {n : ℕ∞} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (h : Certified ξ q L n η D E) (hL : L ≤ L') : Certified ξ q L' n η D E := by
  have hL1 : (0 : ℝ) < L := by exact_mod_cast h.one_le
  have hc : (L : ℝ) ≤ L' := by exact_mod_cast hL
  have hcE : (L : ℝ≥0∞) ≤ L' := by exact_mod_cast hL
  have h2 : ∀ l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L' : ℝ) * l)) := fun l =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg l)))
  refine ⟨h.one_le.trans hL, fun i hi x hx => (h.bound i (hL.trans hi) x hx).trans
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg i)), fun l hl hn X hX x hx y hy hxy => ?_,
    fun l hl hn T hT hcon hA x hx y hy => (h.connect l (hL.trans hl) hn T hT hcon hA x hx y hy).trans
      (add_le_add (h2 l) (mul_le_mul' hcE le_rfl)), fun l j hl hlj hn r v hr hA x hx y hy => ?_,
    fun l hl hn T hT hcon hA x hx y hy => (h.coarse l (hL.trans hl) hn T hT hcon hA x hx y hy).trans (h2 l)⟩
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (h.lower l (hL.trans hl) hn X hX x hx y hy hxy)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hL1 hc) (mul_pos (two_pos _) (Real.exp_pos _)).le
  · obtain ⟨x', hx', y', hy', h3, h4, h5⟩ := h.cubes l j (hL.trans hl) hlj hn r v hr hA x hx y hy
    exact ⟨x', hx', y', hy', h3.trans (mul_le_mul' hcE le_rfl), h4.trans (mul_le_mul' hcE le_rfl),
      h5.trans (add_le_add (h2 l) (mul_le_mul' hcE le_rfl))⟩

/-- For levels `n < Λ` only (C1) is a condition. -/
theorem certified_of_lt {ξ q : ℝ} {L : ℕ} {n : ℕ∞} (hL : 1 ≤ L) (hn : n < L) (D E : ExtMetric (Space d)) :
    Certified ξ q L n (fun _ _ => 0) D E := by
  have h : ∀ l : ℕ, L ≤ l → ¬ (l : ℕ∞) ≤ n := fun l hl h' =>
    absurd ((Nat.cast_le (α := ℕ∞).2 hl).trans h') (not_le.2 hn)
  exact ⟨hL, fun i _ x _ => by rw [abs_zero]; positivity, fun l hl h' => absurd h' (h l hl), fun l hl h' => absurd h' (h l hl),
    fun l j hl hlj h' => absurd h' (h j (hl.trans hlj)), fun l hl h' => absurd h' (h l hl)⟩

/-- (C2) is a restriction: if two points of `𝐀` at `|·|_∞`-distance at least `2^{2-ℓ}` have distance zero from each other up to every `ε` in `𝐀`, the triple is not certified. -/
theorem not_certified {ξ q : ℝ} {L l : ℕ} {n : ℕ∞} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} {x y : Space d}
    (hL : L ≤ l) (hn : (l : ℕ∞) ≤ n) (hx : x ∈ (annA : Set (Space d))) (hy : y ∈ (annA : Set (Space d)))
    (hxy : y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ)))) (h : intDist D annA x y < ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q η l x)) :
    ¬ Certified ξ q L n η D E := fun hc => absurd (hc.lower l hL hn D (Or.inl rfl) x hx y hy hxy) (not_le.2 h)

/-- The sum which defines `g_ℓ` is positive: each term is. It has the value `∞` for some `η`, so it is a number in `(0,∞]`. -/
theorem gFun_pos (ξ q : ℝ) (η : ℕ → Space d → ℝ) {n : ℕ∞} {l : ℕ} (hl : (l : ℕ∞) ≤ n) (x : Space d) : 0 < gFun ξ q η n l x := by
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum l)
  rw [ite_eq_left ⟨le_rfl, hl⟩]
  exact ENNReal.ofReal_pos.2 (mul_pos (two_pos _) (Real.exp_pos _))

/-! ### Centers -/

theorem centerAt_apply (j : ℤ) (x : Space d) (i : Fin d) :
    centerAt j x i = (2 : ℝ) ^ (-(j : ℝ) - 9) * ⌈(2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2⌉ := by
  rw [centerAt, HigherDimLFPP.DGZ.latPt_apply]

/-- `|z_j(x) - x|_∞ ≤ 2^{-10} 2^{-j}` (Definition 9.11). -/
theorem centerAt_near (j : ℤ) (x : Space d) : x ∈ cbox (centerAt j x) ((2 : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ))) := by
  intro i
  set s : ℝ := (2 : ℝ) ^ (-(j : ℝ) - 9) with hs
  have hs0 : 0 < s := two_pos _
  have hst : s * (2 : ℝ) ^ ((j : ℝ) + 9) = 1 := by
    rw [hs, ← Real.rpow_add (by norm_num)]; norm_num
  have hr : (2 : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) = s * (1 / 2) := by
    rw [hs, ← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num,
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h1 := Int.le_ceil ((2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2)
  have h2 := Int.ceil_lt_add_one ((2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2)
  have h3 : x i - centerAt j x i = s * ((2 : ℝ) ^ ((j : ℝ) + 9) * x i - ⌈(2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2⌉) := by
    rw [centerAt_apply, mul_sub, ← mul_assoc, hst, one_mul]
  rw [hr, h3, abs_mul, abs_of_pos hs0]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hs0.le

/-- `z_j(x)` is a nearest point of `2^{-j-9}ℤ^d`, for `|·|_∞` and in each coordinate; and among the integers `m` with the same distance in the coordinate `i` its coordinate is the
smallest one, so it is the lexicographically smallest nearest point. -/
theorem centerAt_nearest (j : ℤ) (x : Space d) (i : Fin d) (m : ℤ) :
    |(2 : ℝ) ^ ((j : ℝ) + 9) * x i - ⌈(2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2⌉| ≤ |(2 : ℝ) ^ ((j : ℝ) + 9) * x i - m| ∧
      (|(2 : ℝ) ^ ((j : ℝ) + 9) * x i - m| ≤ 1 / 2 → ⌈(2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2⌉ ≤ m) := by
  set y : ℝ := (2 : ℝ) ^ ((j : ℝ) + 9) * x i
  have h1 := Int.le_ceil (y - 1 / 2)
  have h2 := Int.ceil_lt_add_one (y - 1 / 2)
  constructor
  · have h3 : |y - ⌈y - 1 / 2⌉| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rcases eq_or_ne m ⌈y - 1 / 2⌉ with rfl | hm
    · exact le_rfl
    · have h4 : (1 : ℝ) ≤ |(m : ℝ) - ⌈y - 1 / 2⌉| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
      have h5 : |(m : ℝ) - ⌈y - 1 / 2⌉| ≤ |y - m| + |y - ⌈y - 1 / 2⌉| := by
        rw [abs_sub_comm y m]; exact abs_sub_le _ _ _
      linarith
  · intro h
    exact Int.ceil_le.2 (by linarith [(abs_le.1 h).2])

/-- The centers `z_j(x)`, `j ∈ ℤ`, satisfy the assumption on the centers in Lemma 9.10. -/
theorem centerAt_near_centerAt {j j' : ℤ} (h : j < j') (x : Space d) :
    centerAt j' x ∈ cbox (centerAt j x) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ))) := by
  intro i
  have h1 := centerAt_near j x i
  have h2 := centerAt_near j' x i
  have h3 : (2 : ℝ) ^ (-(j' : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have : (j : ℝ) ≤ j' := by exact_mod_cast h.le
                                                       linarith)
  have h4 : (2 : ℝ) ^ (-(8 : ℝ)) = 4 * (2 : ℝ) ^ (-(10 : ℝ)) := by norm_num
  have h5 := abs_sub_le (centerAt j' x i) (x i) (centerAt j x i)
  rw [abs_sub_comm (centerAt j' x i) (x i)] at h5
  have h6 := two_pos (-(j : ℝ)); have h7 := two_pos (-(10 : ℝ))
  rw [h4]; nlinarith

/-- The hypothesis on `b₀` in Section 9.3 can be satisfied for every kernel. -/
theorem exists_isBaseShift (K : NoiseKernel d) {R : ℝ} (hR : IsKernelRadius K R) : ∃ b₀ : ℕ, IsBaseShift K b₀ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R * 2 ^ 9) (one_lt_two (α := ℝ))
  refine ⟨n, R, hR, ?_⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hn.le

end NonposCharge
