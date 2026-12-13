import SmallParameterAllDim.Conformal.SmallScale
import SmallParameterAllDim.Conformal.Cover
import SmallParameterAllDim.Conformal.SphereChain
import HigherDimLQGMetric.Sharp.TightWeak
import HigherDimLQGMetric.Sharp.CountableShell
import HigherDimLQGMetric.Sec10.Lemma101

/-!
# The initial comparison of the conformal input (packet C12; website note [C] Lemma 4.3, p. 12)

Source: `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, Lemma 4.3 (initial comparison), with
(4.7)–(4.10); blueprint `blueprint/C.md` (entry "Lemma 4.3 (initial comparison)"); packet C12 of
`planning/reports/SV-C.md` §3. Planar model: `SmallGammaGeodesics.CC.confBiLipLE_of_smallScale`
(`SmallGammaGeodesics/CC/BiLip.lean:158`), `CC.lemma35` and `CC.confLMGood_of_bounds` (`CC/Lemma35.lean`).

**Statement** (`MobBiLipLE`, proved for every `d ≥ 2` and `ξ ∈ subcritSet d` in `mobBiLipLE_holds`): there is a
deterministic `C > 0` such that for every map of the class `IsMobNbhd ϕ σ W V` and every coupling `(h, h̄, f)` of `ϕ` on
`V` (any probability space), almost surely `E(x, y) ≤ C · D_h(x, y; V)` for all `x, y ∈ V`, where
`E = D^ϕ = mobMetric D ϕ V h̄ f` is the transported metric ([C] (4.1), (4.8)). The constant does not depend on the map.

**Proof** ([C] p. 12). With `A(z, r) = A_{r/4, 4r}(z)` (`shellOpen z (r/4) (4r)`) and `s_r(z) = r^{ξQ} e^{ξ h_r(z)}`:
1. (4.9) by tightness of the scaled metric (`IsWeakExpMetric.scaledAcrossLower`, `scaledSphereDiamUpper`, via
   `HigherDimLQGMetric.lemma101`): with probability close to one, `D_h(∂B_{r/2}(z), ∂B_r(z)) ≥ a s_r(z)` and
   `sup_{u,v ∈ ∂B_r(z)} D_h(u, v; A_{r/2,2r}(z)) ≤ b s_r(z)`, uniformly in `z, r` and in the field;
2. (4.10) by C9 (`mobSmallScaleLE_holds`, the one-sided [C] Cor 3.5) with error `a s_r(z)`;
3. on the intersection, the event (4.7) `MobLMGood` holds with `C = (b + a)/a` (`le_mul_of_bounds`);
4. (4.7) is a.s. determined by `(h − h_r(z))|_{A(z,r)}` (`mobLMGood_aeEventIn`: locality of `D^ϕ` and of `D_h` from
   PR-C5, countable dense subsets of the spheres, [C] (4.3) through `acrossDist_eq_setDistIn`);
5. the covering lemma C10 (`coverLemmaRd`) and the deterministic sphere-chain comparison C11
   (`le_mul_of_sphereChainOn_acrossDist`) give `E ≤ C · D_h(·,·;V)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 1. The statement -/

/-- **[C] Lemma 4.3 (initial comparison), coupled form, uniform constant** (packet C12): one deterministic `C > 0` such
that for every map of the class and every coupling, a.s. `D^ϕ(z, w) ≤ C · D_h(z, w; V)` for all `z, w ∈ V`.
Planar model: `SmallGammaGeodesics.CC.ConfBiLipLE` (there `C` may depend on the map; here it does not). -/
def MobBiLipLE (d : ℕ) (_ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤ ENNReal.ofReal C * (D (h ω)).internal V z w

/-- **The good event (4.7)** at one sample: for all `u, v ∈ ∂B_r(z)`,
`D^ϕ(u, v; A_{r/4,4r}(z)) ≤ C · D_h(∂B_{r/2}(z), ∂B_r(z))` (the whole-space crossing distance; by [C] (4.3) it equals the
crossing distance internal to any neighbourhood of the closed shell, `acrossDist_eq_setDistIn`). -/
def MobLMGood (D : DistRd d → ContMetric d) (ϕ : Rd d → Rd d) (h hbar : DistRd d) (f : C(Rd d, ℝ)) (C : ℝ)
    (z : Rd d) (r : ℝ) : Prop :=
  ∀ u ∈ sphere z r, ∀ v ∈ sphere z r,
    mobMetric D ϕ (shellOpen z (r / 4) (4 * r) : Set (Rd d)) hbar f u v ≤
      ENNReal.ofReal C * acrossDist (D h) z (r / 2) r

/-! ## 2. Shell geometry -/

theorem mem_shellOpen_iff {z x : Rd d} {a b : ℝ} :
    x ∈ (shellOpen z a b : Set (Rd d)) ↔ a < ‖x - z‖ ∧ ‖x - z‖ < b := by
  show x ∈ ball z b \ closedBall z a ↔ _
  rw [Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
  exact and_comm

/-- `z + r · A_{1/4,4}(0) = A_{r/4,4r}(z)` -/
theorem image_affine_ann {r : ℝ} (hr : 0 < r) (z : Rd d) :
    (fun a => z + r • a) '' ann (0 : Rd d) (1 / 4) 4 = (shellOpen z (r / 4) (4 * r) : Set (Rd d)) := by
  ext x
  rw [mem_shellOpen_iff]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    rw [sub_zero] at ha1 ha2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨r⁻¹ • (x - z), ⟨?_, ?_⟩, ?_⟩
    · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), lt_inv_mul_iff₀ hr]
      linarith
    · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr]
      linarith
    · show z + r • r⁻¹ • (x - z) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

theorem sphere_subset_shellOpen {r : ℝ} (z : Rd d) {t : ℝ} (ht1 : r / 4 < t) (ht2 : t < 4 * r) :
    sphere z t ⊆ (shellOpen z (r / 4) (4 * r) : Set (Rd d)) := fun x hx => by
  rw [mem_shellOpen_iff, ← dist_eq_norm, mem_sphere.1 hx]
  exact ⟨ht1, ht2⟩

theorem annCl_subset_shellOpen {r : ℝ} (hr : 0 < r) (z : Rd d) :
    annCl z (r / 2) r ⊆ (shellOpen z (r / 4) (4 * r) : Set (Rd d)) := fun x hx => by
  rw [mem_shellOpen_iff]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem ann_half_subset_shellOpen {r : ℝ} (hr : 0 < r) (z : Rd d) :
    ann z (r / 2) (2 * r) ⊆ (shellOpen z (r / 4) (4 * r) : Set (Rd d)) := fun x hx => by
  rw [mem_shellOpen_iff]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem shellOpen_subset_closedBall (z : Rd d) (a b : ℝ) :
    (shellOpen z a b : Set (Rd d)) ⊆ closedBall z b := fun _ hx => ball_subset_closedBall hx.1

theorem sphere_one_subset_ann : sphere (0 : Rd d) 1 ⊆ ann (0 : Rd d) (1 / 4) 4 := fun u hu => by
  have hn : ‖u - (0 : Rd d)‖ = 1 := by rw [← dist_eq_norm]; exact mem_sphere.1 hu
  show 1 / 4 < ‖u - (0 : Rd d)‖ ∧ ‖u - (0 : Rd d)‖ < 4
  rw [hn]
  norm_num

theorem isBounded_ann_unit : Bornology.IsBounded (ann (0 : Rd d) (1 / 4) 4) :=
  isBounded_closedBall.subset fun u hu => by
    rw [mem_closedBall, dist_eq_norm]
    exact hu.2.le

/-- a point of `∂B_r(z)` is `z + r u'` with `u' ∈ ∂B_1(0)` -/
theorem exists_unit_of_mem_sphere {r : ℝ} (hr : 0 < r) {z u : Rd d} (hu : u ∈ sphere z r) :
    ∃ u' ∈ sphere (0 : Rd d) 1, z + r • u' = u := by
  refine ⟨r⁻¹ • (u - z), ?_, ?_⟩
  · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm,
      mem_sphere.1 hu, inv_mul_cancel₀ hr.ne']
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-! ## 3. The deterministic core of Lemma 4.3 -/

/-- **The constant of Lemma 4.3** (deterministic core of [C] p. 12): if the normalized crossing distance is `≥ a`,
the normalized sphere diameter is `≤ b`, and `M ≤ Y + a s` (the small-scale comparison (4.10) with error `a s`), then
`M ≤ ((b + a)/a) · X`; here `X` is the crossing distance, `Y` the sphere diameter, and `s > 0` the normalization. -/
theorem le_mul_of_bounds {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b) {X Y M : ℝ≥0∞}
    (h1 : ENNReal.ofReal a ≤ ENNReal.ofReal s⁻¹ * X) (h2 : ENNReal.ofReal s⁻¹ * Y ≤ ENNReal.ofReal b)
    (h3 : M ≤ Y + ENNReal.ofReal (a * s)) :
    M ≤ ENNReal.ofReal ((b + a) / a) * X := by
  have hss : ENNReal.ofReal s * ENNReal.ofReal s⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one]
  have hX : ENNReal.ofReal (a * s) ≤ X := by
    calc ENNReal.ofReal (a * s) = ENNReal.ofReal s * ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_mul hs.le, mul_comm]
      _ ≤ ENNReal.ofReal s * (ENNReal.ofReal s⁻¹ * X) := by gcongr
      _ = X := by rw [← mul_assoc, hss, one_mul]
  have hY : Y ≤ ENNReal.ofReal (b * s) := by
    calc Y = ENNReal.ofReal s * (ENNReal.ofReal s⁻¹ * Y) := by rw [← mul_assoc, hss, one_mul]
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal b := by gcongr
      _ = ENNReal.ofReal (b * s) := by rw [← ENNReal.ofReal_mul hs.le, mul_comm]
  calc M ≤ Y + ENNReal.ofReal (a * s) := h3
    _ ≤ ENNReal.ofReal (b * s) + ENNReal.ofReal (a * s) := by gcongr
    _ = ENNReal.ofReal ((b + a) / a) * ENNReal.ofReal (a * s) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal ((b + a) / a) * X := by gcongr

/-- the union bound: three bad events of (outer) probability `≤ (1 - p)/3` (no measurability needed) -/
theorem ofReal_le_measure_of_three {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G B₁ B₂ B₃ : Set Ω} {p : ℝ} (hp : p < 1)
    (h₁ : P B₁ ≤ ENNReal.ofReal ((1 - p) / 3)) (h₂ : P B₂ ≤ ENNReal.ofReal ((1 - p) / 3))
    (h₃ : P B₃ ≤ ENNReal.ofReal ((1 - p) / 3))
    (hsub : ∀ ω, ω ∉ B₁ → ω ∉ B₂ → ω ∉ B₃ → ω ∈ G) :
    ENNReal.ofReal p ≤ P G := by
  have hc : Gᶜ ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    exact hω (hsub ω hcon.1.1 hcon.1.2 hcon.2)
  have hq : 0 ≤ (1 - p) / 3 := by linarith
  have hGc : P Gᶜ ≤ ENNReal.ofReal (1 - p) := by
    calc P Gᶜ ≤ P (B₁ ∪ B₂ ∪ B₃) := measure_mono hc
      _ ≤ P B₁ + P B₂ + P B₃ := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((1 - p) / 3) + ENNReal.ofReal ((1 - p) / 3) + ENNReal.ofReal ((1 - p) / 3) := by
          gcongr
      _ = ENNReal.ofReal (1 - p) := by
          rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by linarith) hq]
          congr 1
          ring
  have h1 : (1 : ℝ≥0∞) ≤ P G + P Gᶜ := by
    rw [← measure_univ (μ := P), ← union_compl_self G]
    exact measure_union_le _ _
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [ENNReal.ofReal_of_nonpos hp0]
    exact bot_le
  have hsplit : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp0.le (by linarith)]
    simp
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1 - p)) ENNReal.ofReal_ne_top ?_
  rw [hsplit]
  exact h1.trans (by gcongr)

/-! ## 4. Locality of the good event ([C] p. 12: "(4.7) is measurable w.r.t. (4.4)") -/

section Locality

variable {Q ξ : ℝ} {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)} {D : DistRd d → ContMetric d}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h hbar : Ω → DistRd d} {f : Ω → C(Rd d, ℝ)}

/-- **The event (4.7) is determined by the field on the shell modulo constants**: for `A(z, r) ⊆ V`, the event
`MobLMGood` is a.s. equal to an event measurable with respect to the mean-zero pairings of `h` in `A_{r/4,4r}(z)`
(`fieldSigma0`, the σ-algebra of the covering lemma). Proof: by locality (PR-C5 `exists_mobMetric_eq_restrict_addConst`,
`exists_internal_eq_restrict_addConst` with the constant `−h_r(z)`) both sides, multiplied by `e^{−ξ h_r(z)}`, are
a.s. measurable functions of `(h − h_r(z))|_{A(z,r)}`; the supremum over `∂B_r(z)` and the crossing infimum are read on
countable dense subsets (continuity on the shell; [C] (4.3) via `acrossDist_eq_setDistIn`); then C10's
`aeEventIn_of_recentredShell`. -/
theorem mobLMGood_aeEventIn (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (hh : IsWholeSpaceLGF h P) (hhb : IsWholeSpaceLGF hbar P) (hf : Measurable f)
    (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) (C : ℝ) (z : Rd d) {r : ℝ} (hr : 0 < r)
    (hJV : (shellOpen z (r / 4) (4 * r) : Set (Rd d)) ⊆ V) :
    AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r)))
      {ω | MobLMGood D ϕ (h ω) (hbar ω) (f ω) C z r} := by
  have : NeZero d := ⟨by omega⟩
  set J : TopologicalSpace.Opens (Rd d) := shellOpen z (r / 4) (4 * r) with hJdef
  set c : Ω → ℝ := fun ω => -sphereAvg (h ω) r z with hcdef
  have hcm : Measurable c := ((measurable_sphereAvg_left r z).comp hh.measurable).neg
  obtain ⟨G₁, hG₁, hG₁ae⟩ := exists_mobMetric_eq_restrict_addConst hD hϕ J hJV hhb.isLGFPlusCont hf hc hcm
  obtain ⟨G₂, hG₂, hG₂ae⟩ := exists_internal_eq_restrict_addConst (ξ := ξ) (Q := Q) hD J hh.isLGFPlusCont hcm
  obtain ⟨q, hqS, hqD⟩ := exists_denseSeq_rd (S := sphere z r) (NormedSpace.sphere_nonempty.2 hr.le)
  obtain ⟨t, htS, htD⟩ := exists_denseSeq_rd (S := sphere z (r / 2))
    (NormedSpace.sphere_nonempty.2 (half_pos hr).le)
  have hSJ : sphere z r ⊆ (J : Set (Rd d)) := sphere_subset_shellOpen z (by linarith) (by linarith)
  have hS2J : sphere z (r / 2) ⊆ (J : Set (Rd d)) := sphere_subset_shellOpen z (by linarith) (by linarith)
  set R : Ω → DistOn J := fun ω => restrictTo J (HigherDimLQGMetric.addConst (h ω) (c ω)) with hRdef
  set S : Set (DistOn J) := {x | ∀ i j : ℕ, G₁ x (q i) (q j) ≤
    ENNReal.ofReal C * ⨅ p : ℕ × ℕ, G₂ x (t p.1) (q p.2)} with hSdef
  have hS : MeasurableSet S := by
    rw [hSdef]
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le ?_ ?_
    · exact (measurable_pi_apply (q j)).comp ((measurable_pi_apply (q i)).comp hG₁)
    · exact measurable_const.mul (Measurable.iInf fun p =>
        (measurable_pi_apply (q p.2)).comp ((measurable_pi_apply (t p.1)).comp hG₂))
  apply aeEventIn_of_recentredShell hd hh z hr
  refine ⟨R ⁻¹' S, ⟨S, hS, rfl⟩, ?_⟩
  filter_upwards [hG₁ae, hG₂ae, hD.length P h hh.isLGFPlusCont,
    ae_isLength_addFun hD hhb.isLGFPlusCont hf] with ω h1 h2 hlen hlenb
  apply propext
  change MobLMGood D ϕ (h ω) (hbar ω) (f ω) C z r ↔ R ω ∈ S
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ξ * c ω)) with hedef
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have het : e ≠ ∞ := ENNReal.ofReal_ne_top
  -- the crossing distance on the dense sequences
  have hX : acrossDist (D (h ω)) z (r / 2) r = ⨅ p : ℕ × ℕ, (D (h ω)).internal J (t p.1) (q p.2) := by
    rw [acrossDist_eq_setDistIn (D (h ω)) hlen J.isOpen (by linarith) (annCl_subset_shellOpen hr z)]
    exact setDistIn_eq_iInf_dense (D (h ω)) hlen J.isOpen hS2J hSJ htS hqS htD hqD
  have hX' : (⨅ p : ℕ × ℕ, G₂ (R ω) (t p.1) (q p.2)) = e * acrossDist (D (h ω)) z (r / 2) r := by
    rw [hX, ENNReal.mul_iInf_of_ne he0 het]
    exact iInf_congr fun p => (h2 _ (hS2J (htS p.1)) _ (hSJ (hqS p.2))).symm
  have hM : ∀ i j : ℕ, G₁ (R ω) (q i) (q j) = e * mobMetric D ϕ J (hbar ω) (f ω) (q i) (q j) := fun i j =>
    (h1 _ (hSJ (hqS i)) _ (hSJ (hqS j))).symm
  have hcont : ContinuousOn (fun p : Rd d × Rd d => mobMetric D ϕ J (hbar ω) (f ω) p.1 p.2)
      ((J : Set (Rd d)) ×ˢ (J : Set (Rd d))) :=
    continuousOn_mobMetric (hϕ.mono J.isOpen hJV) hlenb
  show MobLMGood D ϕ (h ω) (hbar ω) (f ω) C z r ↔ ∀ i j : ℕ, G₁ (R ω) (q i) (q j) ≤
    ENNReal.ofReal C * ⨅ p : ℕ × ℕ, G₂ (R ω) (t p.1) (q p.2)
  simp only [hX', hM]
  constructor
  · intro hg i j
    rw [mul_left_comm (ENNReal.ofReal C) e, ENNReal.mul_le_mul_iff_right he0 het]
    exact hg _ (hqS i) _ (hqS j)
  · intro hg u hu v hv
    have hg' : ∀ i j : ℕ, mobMetric D ϕ J (hbar ω) (f ω) (q i) (q j) ≤
        ENNReal.ofReal C * acrossDist (D (h ω)) z (r / 2) r := fun i j => by
      have := hg i j
      rwa [mul_left_comm (ENNReal.ofReal C) e, ENNReal.mul_le_mul_iff_right he0 het] at this
    exact mem_of_dense_rd (f := fun p : Rd d × Rd d => mobMetric D ϕ J (hbar ω) (f ω) p.1 p.2) hcont
      (fun n => hSJ (hqS n)) (fun n => hSJ (hqS n)) hqD hqD isClosed_Iic hg' hu hv (hSJ hu) (hSJ hv)

end Locality

/-! ## 5. The probability of the good event ([C] (4.9)–(4.10)) -/

/-- **[C] Lemma 4.3, probabilistic part**: for every `p < 1` there is `C > 0` (depending only on `p`, `d`, `ξ`, `Q`, `D`)
such that for every map of the class and every compact `K ⊆ V` there is `r₀ > 0` with: for every coupling, every
`z ∈ K` and `r ∈ (0, r₀]`, the shell `A_{r/4,4r}(z)` has closure in `V` and `P[(4.7)] ≥ p`. Inputs: the tightness of the
scaled metric (crossing lower bound `a`, sphere-diameter upper bound `b`; `IsWeakExpMetric.scaledAcrossLower`,
`scaledSphereDiamUpper`) and the one-sided small-scale comparison `MobSmallScaleLE` (C9) on `z + r A_{1/4,4}(0)` with
error `a s_r(z)`; `C = (b + a)/a`. -/
theorem mobLMGood_prob (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) {p : ℝ} (hp : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ K : Set (Rd d), IsCompact K → K ⊆ V → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ z ∈ K, ∀ r ∈ Ioc (0 : ℝ) r₀,
        closure ((shellOpen z (r / 4) (4 * r) : Set (Rd d))) ⊆ V ∧
        ENNReal.ofReal p ≤ P {ω | MobLMGood D ϕ (h ω) (hbar ω) (f ω) C z r} := by
  have hW : IsWeakExpMetric d ξ D (fun s => s ^ (ξ * Q)) := lemma101 hd hξ hD
  set η : ℝ := (1 - p) / 3 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hεη : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  obtain ⟨a, ha, H1⟩ := IsWeakExpMetric.scaledAcrossLower hW hd hεη
  obtain ⟨b, hb, H2⟩ := IsWeakExpMetric.scaledSphereDiamUpper hW hd hεη
  refine ⟨(b + a) / a, by positivity, ?_⟩
  intro ϕ σ W V hϕ K hK hKV
  obtain ⟨r₀, hr₀, H3⟩ := hS ϕ σ W V hϕ K hK hKV (ann (0 : Rd d) (1 / 4) 4) (isOpen_ann _ _ _)
    isBounded_ann_unit (sphere (0 : Rd d) 1) (isCompact_sphere _ _) sphere_one_subset_ann a ha η hη
  refine ⟨r₀, hr₀, ?_⟩
  intro Ω _ P _ h hbar f hh hhb hf hc z hz r hr
  have hr0 : 0 < r := hr.1
  obtain ⟨hcl, hbad3⟩ := H3 P h hbar f hh hhb hf hc z hz r hr
  rw [image_affine_ann hr0 z] at hcl hbad3
  refine ⟨hcl, ?_⟩
  refine ofReal_le_measure_of_three hp (H1 P h hh r hr0 z).le (H2 P h hh r hr0 z).le hbad3 ?_
  intro ω e1 e2 e3
  simp only [mem_ofPred_eq, not_lt, not_not] at e1 e2 e3
  rw [weakScaledMetric_acrossDist] at e1
  rw [weakScaledMetric_sphereDiam] at e2
  set s : ℝ := r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z) with hsdef
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.exp_pos _)
  have hk : (r ^ (ξ * Q))⁻¹ * Real.exp (-ξ * sphereAvg (h ω) r z) = s⁻¹ := by
    rw [hsdef, mul_inv, ← Real.exp_neg, neg_mul]
  simp only [hk] at e1 e2
  show MobLMGood D ϕ (h ω) (hbar ω) (f ω) ((b + a) / a) z r
  intro u hu v hv
  obtain ⟨u', hu', rfl⟩ := exists_unit_of_mem_sphere hr0 hu
  obtain ⟨v', hv', rfl⟩ := exists_unit_of_mem_sphere hr0 hv
  refine le_mul_of_bounds hs ha hb.le e1 e2 ((e3 u' hu' v' hv').trans ?_)
  gcongr
  calc (D (h ω)).internal (shellOpen z (r / 4) (4 * r) : Set (Rd d)) (z + r • u') (z + r • v')
      ≤ (D (h ω)).internal (ann z (r / 2) (2 * r)) (z + r • u') (z + r • v') :=
        (D (h ω)).internal_anti (ann_half_subset_shellOpen hr0 z) _ _
    _ ≤ sphereDiam (D (h ω)) z r := by
        unfold sphereDiam
        exact le_iSup₂_of_le (z + r • u') hu (le_iSup₂_of_le (z + r • v') hv le_rfl)


/-! ## 6. Lemma 4.3 -/

/-- **[C] Lemma 4.3 from the small-scale comparison** (any `Q`): a strong assignment with `MobSmallScaleLE` (C9)
satisfies `MobBiLipLE`, with the stronger conclusion for **all** `x, y ∈ ℝ^d` (the right side is `∞` unless `x, y` are
joined by a path of finite length in `V`). Port of `SmallGammaGeodesics.CC.confBiLipLE_of_smallScale`, with C10
(`coverLemmaRd`) and C11 (`le_mul_of_sphereChainOn_acrossDist`) in place of the planar covering and chaining. -/
theorem mobBiLipLE_all_of_smallScale (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ᵐ ω ∂P, ∀ z w : Rd d,
        mobMetric D ϕ V (hbar ω) (f ω) z w ≤ ENNReal.ofReal C * (D (h ω)).internal V z w := by
  obtain ⟨p, _, hp1, Hcov⟩ := coverLemmaRd hd
  obtain ⟨C, hC, Hprob⟩ := mobLMGood_prob hd hξ hD hS hp1
  refine ⟨C, hC, ?_⟩
  intro ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc
  set E : Rd d → ℝ → Set Ω := fun z r => {ω | MobLMGood D ϕ (h ω) (hbar ω) (f ω) C z r} with hEdef
  have hE : ∀ K : Set (Rd d), IsCompact K → K ⊆ V → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioc (0 : ℝ) r₀,
      AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r) ∧ ENNReal.ofReal p ≤ P (E z r) := by
    intro K hK hKV
    obtain ⟨r₀, hr₀, H⟩ := Hprob ϕ σ W V hϕ K hK hKV
    refine ⟨r₀, hr₀, fun z hz r hr => ?_⟩
    obtain ⟨hcl, hpr⟩ := H P h hbar f hh hhb hf hc z hz r hr
    exact ⟨mobLMGood_aeEventIn hd hD hϕ hh hhb hf hc C z hr.1 (subset_closure.trans hcl), hpr⟩
  filter_upwards [Hcov P h hh V hϕ.isOpen_V E hE, ae_continuousOn_mobMetric hD hhb.isLGFPlusCont hf]
    with ω hω hcont z w
  refine le_mul_of_sphereChainOn_acrossDist hd (D (h ω)) (fun x y z => mobMetric_triangle x y z)
    (isDiagContOn_of_continuousOn hϕ.isOpen_V (hcont ϕ σ W V hϕ) fun x hx => mobMetric_self hx) hC
    (fun w r => (shellOpen w (r / 4) (4 * r) : Set (Rd d)) ⊆ V ∧ ω ∈ E w r) ?_ ?_ z w
  · rintro w r ⟨hJV, hg⟩ u hu v hv
    exact (mobMetric_anti hJV u v).trans (hg u hu v hv)
  · refine sphereChainCoverOn_of_eventually sharpMesh sharpMesh_pos sharpMesh_tendsto_zero' fun K hK hKV => ?_
    filter_upwards [hω K hK hKV] with n hn x hx
    obtain ⟨w, -, k, h1, h2, h3, hball, hEw⟩ := hn x hx
    exact ⟨w, 1 / 2 ^ k, h1, h2, h3, (shellOpen_subset_closedBall w _ _).trans hball, hEw⟩

/-- `MobBiLipLE` from the small-scale comparison (any `Q`). -/
theorem mobBiLipLE_of_smallScale (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) : MobBiLipLE d ξ Q D := by
  obtain ⟨C, hC, H⟩ := mobBiLipLE_all_of_smallScale hd hξ hD hS
  refine ⟨C, hC, fun ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc => ?_⟩
  filter_upwards [H ϕ σ W V hϕ P h hbar f hh hhb hf hc] with ω hω z _ w _
  exact hω z w

/-- **Packet C12, the named target ([C] Lemma 4.3)**: for every `d ≥ 2`, every `ξ ∈ subcritSet d` and every strong
assignment `D` at `(ξ, distExp d ξ)`, there is a deterministic `C > 0` such that for every map of the class and every
coupling, a.s. `D^ϕ ≤ C · D_h(·,·;V)` on `V × V`. -/
theorem mobBiLipLE_holds (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobBiLipLE d ξ (distExp d ξ) D :=
  mobBiLipLE_of_smallScale hd hξ.1 hD (mobSmallScaleLE_holds hd hξ hD)

/-- the same in the `d ≥ 3` form of the hypotheses (`0 < ξ`, `√(2d) < Q`) -/
theorem mobBiLipLE_holds_of_three (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobBiLipLE d ξ (distExp d ξ) D :=
  mobBiLipLE_of_smallScale (by omega) hξ hD (mobSmallScaleLE_holds_of_three hd hξ hgap hD)

/-- **Per-map form** (the shape of the planar `SmallGammaGeodesics.CC.ConfBiLipLE`, for C14's iteration): for every
map of the class there is `C > 0` such that for every coupling, a.s. `D^ϕ ≤ C · D_h(·,·;V)` on `V × V`. -/
theorem MobBiLipLE.perMap {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hB : MobBiLipLE d ξ Q D)
    (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)) (hϕ : IsMobNbhd ϕ σ W V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
      IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
      (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
      ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
        mobMetric D ϕ V (hbar ω) (f ω) z w ≤ ENNReal.ofReal C * (D (h ω)).internal V z w := by
  obtain ⟨C, hC, H⟩ := hB
  exact ⟨C, hC, fun P _ h hbar f hh hhb hf hc => H ϕ σ W V hϕ P h hbar f hh hhb hf hc⟩

end SmallParameterAllDim.Mob

end
