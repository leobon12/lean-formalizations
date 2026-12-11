import PositiveQMetric.S11.E24SourceTransfer

/-!
# Proposition 11.2 in the allowed-cutoff form on the source model (S11 form)

`S11Prop112A` (the corrected form of `XferS11Inputs.I2`, see `Prop112Allowed.lean`) asks for a
Lemma 2.9 label system on a white-noise realization of the pinned field, with S11's success bits.
This file builds it on F-0's source model (`srcP`, `srcW`, `srcField`) with:

* Lemma 2.9's mollifier at cutoff `ε n`: the law `ρ_{ε n}(v) dv` (`mollLaw`);
* the coarse object: S13's correction above `γ r`, mollified and re-centred
  (`srcE24Coarse`, proved to be `E24IsCoarseIncrement` in `E24SourceCoarse.lean`);
* the labels `θ = (θ₀, M₀)`: a base label and a coarse level; the bad set is the failure of S11's
  events for the **fine** field below `γ r` with constant `e^{2ξM₀} C₀(θ₀)` (at template triples:
  dyadic radius `2^{-m}`, rational centre, allowed cutoff `n ≥ nmin m`; empty elsewhere);
* `full θ M`: the S11 success bit of the actual field with constant `e^{2ξM} e^{2ξM₀} C₀(θ₀)`
  (all of `Ω` away from template triples).

Discharged here: `coarse_version`, `transfer` (for every sample: `src_events_transfer`), the S11
bits' `events` and `full_eq`, the field law and the measurability of the bits and bad sets.
`fine_small` is proved from Proposition 11.2 in either of two forms:
* for the actual field (`S11SrcTemplate.small_of_actual`, through `src_fine_small_of_actual`:
  E-24's uniform coarse mean and Markov, with the coarse level `M₀` in the label);
* for the fine field below `γ 2^{-m}` (`S11SrcTemplate.small_of_fine`, `M₀ = 0`), the form of
  §10's `s10br_proposition_11_2`, which is stated for a fine version.

Named inputs: `S11SrcProp112Data.measurable_events` (S11's event sets are measurable sets of
distributions), `S11SrcProp112Data.permitted` (Lemma 2.9's locality for the fine-failure sets),
and `S11SrcProp112Input.actual_small` or `S11SrcProp112FineInput.fine_small` (Proposition 11.2,
uniform over allowed template triples). Results: `S11SrcProp112Input.toA`,
`S11SrcProp112FineInput.toA : S11Prop112A p ε` and their `block`s.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise ratPt)

namespace PositiveQMetric.S11

open Assembly

/-! ### Geometry and decoding -/

theorem dyScale_injective : Function.Injective dyScale := by
  intro m m' h
  have h1 : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m' := congrArg Subtype.val h
  exact pow_right_injective₀ (by norm_num) (by norm_num) h1

theorem ratPt_injective {d : ℕ} : Function.Injective (ratPt (d := d)) := by
  intro q q' h
  funext i
  have h1 := congrArg (fun x : Rd d => x i) h
  simpa [ratPt] using h1

theorem dyAnnulus_side_cast {d : ℕ} (q : Fin d → ℚ) (m : ℕ) :
    (((s11DyadicAnnulus q m).2.1.1 : ℚ) : ℝ) = (dyScale m).1 := by
  show (((((2 : ℚ) ^ m)⁻¹ : ℚ)) : ℝ) = (1 / 2 : ℝ) ^ m
  push_cast
  rw [one_div, inv_pow]

/-- The template band lies in E-24's box `z + r·[-R, R]^d` (`r = 2^{-m}`, `z` the rational centre). -/
theorem s11_band_subset_box {d : ℕ} (a b : {r : ℚ // 0 < r}) (q : Fin d → ℚ) (m : ℕ) {R : ℝ}
    (hbR : (b.1 : ℝ) ≤ R) :
    B_band (s11AnnularInner a (s11DyadicAnnulus q m)) (s11AnnularOuter b (s11DyadicAnnulus q m)) ⊆
      (fun u => ratPt q + (dyScale m).1 • u) '' HigherDimLFPP.Osc.box (0 : Rd d) R := by
  intro y hy
  have hs := (B_band_shell a b (s11DyadicAnnulus q m) y hy).2
  have hr : (0 : ℝ) < (dyScale m).1 := (dyScale m).2
  refine ⟨((dyScale m).1)⁻¹ • (y - ratPt q), ?_, ?_⟩
  · show ∀ i, |(((dyScale m).1)⁻¹ • (y - ratPt q)) i - (0 : Rd d) i| ≤ R
    intro i
    have hi := hs i
    rw [dyAnnulus_side_cast] at hi
    have e : (((dyScale m).1)⁻¹ • (y - ratPt q)) i - (0 : Rd d) i =
        ((dyScale m).1)⁻¹ * (y i - ratPt q i) := by
      simp
    rw [e, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]
    calc |y i - ratPt q i| ≤ (b.1 : ℝ) * (dyScale m).1 := hi
      _ ≤ R * (dyScale m).1 := mul_le_mul_of_nonneg_right hbR hr.le
      _ = (dyScale m).1 * R := mul_comm _ _
  · show ratPt q + (dyScale m).1 • ((dyScale m).1⁻¹ • (y - ratPt q)) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

open Classical in
/-- Decoding a template pair `(2^{-m}, q)` from `(r, z)`. -/
def srcDecode {d : ℕ} (r : Scale) (z : Rd d) : Option (ℕ × (Fin d → ℚ)) :=
  if h : ∃ mq : ℕ × (Fin d → ℚ), r = dyScale mq.1 ∧ z = ratPt mq.2 then some h.choose else none

theorem srcDecode_template {d : ℕ} (m : ℕ) (q : Fin d → ℚ) :
    srcDecode (dyScale m) (ratPt q) = some (m, q) := by
  have h : ∃ mq : ℕ × (Fin d → ℚ), dyScale m = dyScale mq.1 ∧ ratPt q = ratPt mq.2 :=
    ⟨(m, q), rfl, rfl⟩
  unfold srcDecode
  split_ifs
  obtain ⟨h1, h2⟩ := h.choose_spec
  exact congrArg some (Prod.ext (dyScale_injective h1).symm (ratPt_injective h2).symm)

theorem srcDecode_some {d : ℕ} {r : Scale} {z : Rd d} {m : ℕ} {q : Fin d → ℚ}
    (h : srcDecode r z = some (m, q)) : r = dyScale m ∧ z = ratPt q := by
  unfold srcDecode at h
  split_ifs at h with hex
  have hs := hex.choose_spec
  rw [Option.some_inj] at h
  rw [h] at hs
  exact hs

/-! ### The template and its labels -/

/-- The template data of Proposition 11.2 (radii, menus, base labels, allowed cutoffs, split
factor). -/
structure S11SrcTemplate (p : Parameters) (ε : ℕ → Scale) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  Θ₀ : Type
  C0 : Θ₀ → ℝ≥0
  /-- The first allowed cutoff index at radius `2^{-m}`. -/
  nmin : ℕ → ℕ
  /-- Lemma 2.9's split factor `γ` (split scale `γ r`). -/
  γ : Scale

namespace S11SrcTemplate

variable {p : Parameters} {ε : ℕ → Scale} (T : S11SrcTemplate p ε)

/-- S11's events at the template annulus `(q, m)` and cutoff `ε n`, as a set of distributions. -/
def eventsSet (n m : ℕ) (q : Fin p.d → ℚ) (C : ℝ≥0) : Set (Distribution p.d) :=
  {h | S11EventsAt p (ε n) h (s11AnnularInner T.a0 (s11DyadicAnnulus q m))
    (s11AnnularOuter T.b0 (s11DyadicAnnulus q m))
    (B_band (s11AnnularInner T.a1 (s11DyadicAnnulus q m))
      (s11AnnularOuter T.b1 (s11DyadicAnnulus q m))) (T.menu q m) C}

/-- Failure of S11's events for the fine field below `γ 2^{-m}`. -/
def fineFail (C : ℝ≥0) (m n : ℕ) (q : Fin p.d → ℚ) : Set SrcΩ :=
  {ω | srcFineAt p.d (e24SplitScale T.γ (dyScale m)) ω ∉ T.eventsSet n m q C}

/-- The fine constant of the label `(θ₀, M₀)`: `e^{2ξM₀} C₀(θ₀)`. -/
def fineC0 (θ : T.Θ₀ × ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * T.C0 θ.1

/-- The success constant of the label `(θ₀, M₀)` at coarse level `M`. -/
def succC0 (θ : T.Θ₀ × ℕ) (M : ℝ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (p.ξ.1 * (2 * M))) * T.fineC0 θ

open Classical in
/-- S11's success bit of the actual field. -/
def bit (θ : T.Θ₀ × ℕ) (M : ℝ) (n : ℕ) (q : Fin p.d → ℚ) (m : ℕ) (h : Distribution p.d) :
    Bool :=
  decide (h ∈ T.eventsSet n m q (T.succC0 θ M))

/-- Lemma 2.9's bad sets: fine failures at template triples, empty elsewhere. -/
def bad (θ : T.Θ₀ × ℕ) (r : Scale) (n : ℕ) (z : Rd p.d) : Set SrcΩ :=
  match srcDecode r z with
  | some (m, q) => if T.nmin m ≤ n then T.fineFail (T.fineC0 θ) m n q else ∅
  | none => ∅

/-- Lemma 2.9's full sets: the success bit of the actual field at template triples. -/
def full (θ : T.Θ₀ × ℕ) (M : ℝ) (r : Scale) (n : ℕ) (z : Rd p.d) : Set SrcΩ :=
  match srcDecode r z with
  | some (m, q) => if T.nmin m ≤ n then srcField p.d ⁻¹' {h | T.bit θ M n q m h = true}
      else univ
  | none => univ

theorem band_union_subset (q : Fin p.d → ℚ) (m : ℕ) :
    B_band (s11AnnularInner T.a0 (s11DyadicAnnulus q m))
        (s11AnnularOuter T.b0 (s11DyadicAnnulus q m)) ∪
      B_band (s11AnnularInner T.a1 (s11DyadicAnnulus q m))
        (s11AnnularOuter T.b1 (s11DyadicAnnulus q m)) ⊆
      (fun u => ratPt q + (dyScale m).1 • u) '' HigherDimLFPP.Osc.box (0 : Rd p.d)
        (T.b1.1 : ℝ) :=
  union_subset (s11_band_subset_box T.a0 T.b0 q m (by exact_mod_cast T.lt01.le))
    (s11_band_subset_box T.a1 T.b1 q m le_rfl)

end S11SrcTemplate

namespace S11SrcTemplate

variable {p : Parameters} {ε : ℕ → Scale} (T : S11SrcTemplate p ε)

theorem hR : (0 : ℝ) ≤ (T.b1.1 : ℝ) := by exact_mod_cast T.b1.2.le

/-- **Lemma 2.9's `fine_small` from Proposition 11.2 for the actual field** (uniform over allowed
template triples), via `src_fine_small_of_actual` (E-24's coarse mean and Markov). -/
theorem small_of_actual
    (hact : ∀ q : ℝ, 0 < q → ∃ θ, ∀ m n (z : Fin p.d → ℚ), T.nmin m ≤ n →
      srcP.real {ω | srcField p.d ω ∉ T.eventsSet n m z (T.C0 θ)} ≤ q) :
    ∀ q : ℝ, 0 < q → ∃ θ, ∀ r n z, srcP.real (T.bad θ r n z) ≤ q := by
  intro q hq
  obtain ⟨θ₀, M₀, h⟩ := src_fine_small_of_actual p T.γ T.hR
    (ι := {t : ℕ × ℕ × (Fin p.d → ℚ) // T.nmin t.1 ≤ t.2.1})
    (fun t => dyScale t.1.1) (fun t => ε t.1.2.1) (fun t => ratPt t.1.2.2)
    (fun t => s11AnnularInner T.a0 (s11DyadicAnnulus t.1.2.2 t.1.1))
    (fun t => s11AnnularOuter T.b0 (s11DyadicAnnulus t.1.2.2 t.1.1))
    (fun t => B_band (s11AnnularInner T.a1 (s11DyadicAnnulus t.1.2.2 t.1.1))
      (s11AnnularOuter T.b1 (s11DyadicAnnulus t.1.2.2 t.1.1)))
    (fun t => T.menu t.1.2.2 t.1.1)
    (fun t => T.band_union_subset t.1.2.2 t.1.1) T.C0
    (fun q hq => by
      obtain ⟨θ, hθ⟩ := hact q hq
      exact ⟨θ, fun t => hθ t.1.1 t.1.2.1 t.1.2.2 t.2⟩) q hq
  refine ⟨(θ₀, M₀), fun r n z => ?_⟩
  show srcP.real (T.bad (θ₀, M₀) r n z) ≤ q
  unfold S11SrcTemplate.bad
  rcases hdec : srcDecode r z with _ | ⟨m, qq⟩
  · simp only [measureReal_empty]
    exact hq.le
  · simp only
    split_ifs with hn
    · exact h ⟨(m, n, qq), hn⟩
    · simp only [measureReal_empty]
      exact hq.le

theorem fineC0_zero (θ₀ : T.Θ₀) : T.fineC0 (θ₀, 0) = T.C0 θ₀ := by
  simp [fineC0]

/-- **Lemma 2.9's `fine_small` from Proposition 11.2 for the fine field below `γ 2^{-m}`**
(uniform over allowed template triples): take the coarse level `M₀ = 0`. -/
theorem small_of_fine
    (hfine : ∀ q : ℝ, 0 < q → ∃ θ, ∀ m n (z : Fin p.d → ℚ), T.nmin m ≤ n →
      srcP.real (T.fineFail (T.C0 θ) m n z) ≤ q) :
    ∀ q : ℝ, 0 < q → ∃ θ, ∀ r n z, srcP.real (T.bad θ r n z) ≤ q := by
  intro q hq
  obtain ⟨θ₀, h⟩ := hfine q hq
  refine ⟨(θ₀, 0), fun r n z => ?_⟩
  unfold S11SrcTemplate.bad
  rcases hdec : srcDecode r z with _ | ⟨m, qq⟩
  · simp only [measureReal_empty]
    exact hq.le
  · simp only
    split_ifs with hn
    · rw [T.fineC0_zero θ₀]
      exact h m n qq hn
    · simp only [measureReal_empty]
      exact hq.le

end S11SrcTemplate

/-- The data of Proposition 11.2 (allowed-cutoff form) on the source model other than the
small-failure bound: template, menus, E-24 geometry, and two named inputs. -/
structure S11SrcProp112Data (p : Parameters) (ε : ℕ → Scale) where
  T : S11SrcTemplate p ε
  menuSize : ℕ
  menu_card : ∀ z m, (T.menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ T.menu z m,
    dist (ratPt v) (ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  /-- Named input: S11's event sets are measurable sets of distributions. -/
  measurable_events : ∀ n m z C, MeasurableSet (T.eventsSet n m z C)
  la : ℝ
  lb : ℝ
  δ : ℝ
  hla : 0 < la
  hlab : la < lb
  hδ : 0 ≤ δ
  hδsmall : δ < la / 8
  U : Set (Rd p.d)
  hU : ∀ u ∈ U, la < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < lb
  /-- Named input: Lemma 2.9's locality clause for the fine-failure sets, given their
  measurability (proved below from `measurable_events`): the locality disjunct of
  `E24PermittedLabels`. -/
  permitted : ∀ θ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd p.d) (η : Fin N → ℕ),
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) →
    (∀ i, MeasurableSet (T.bad θ (r i) (η i) (z i))) →
    E24PermittedLabels srcP (srcW p.d) (fun i => e24Footprint U δ (z i) (r i))
      (fun i => e24SplitScale T.γ (r i)) (fun i => T.bad θ (r i) (η i) (z i))

theorem measurable_srcFineAt (d : ℕ) [NeZero d] (c : Scale) : Measurable (srcFineAt d c) :=
  (S13.srcFine_isFineVersion (srcW_spec d) (srcKernel d) (srcH_measurable d) (srcH_pairing d)
    (fun b ω => srcY_continuous d b ω) (srcY_measurable d) (srcY_ae d) c).measurable

namespace S11SrcProp112Data

variable {p : Parameters} {ε : ℕ → Scale} (I : S11SrcProp112Data p ε)

/-- The fine-failure sets are measurable. -/
theorem measurableSet_bad (θ : I.T.Θ₀ × ℕ) (r : Scale) (n : ℕ) (z : Rd p.d) :
    MeasurableSet (I.T.bad θ r n z) := by
  unfold S11SrcTemplate.bad
  rcases srcDecode r z with _ | ⟨m, q⟩
  · exact MeasurableSet.empty
  · simp only
    split_ifs
    · exact measurable_srcFineAt p.d _ (I.measurable_events n m q _).compl
    · exact MeasurableSet.empty

/-- Lemma 2.9's label system on the source model, given the small-failure bound of the bad sets. -/
def labels (hsmall : ∀ q : ℝ, 0 < q → ∃ θ, ∀ r n z, srcP.real (I.T.bad θ r n z) ≤ q) :
    E24LabelSystem (Θ := I.T.Θ₀ × ℕ) srcP (srcW p.d) (srcKernel p.d) I.T.γ
      (I.T.b1.1 : ℝ) I.U I.δ where
  Cutoff := fun _ => ℕ
  mollifier := fun _ n => mollLaw p.ρ (ε n)
  coarse := fun r n z => srcE24Coarse p.d (e24SplitScale I.T.γ r) p.ρ (ε n) z
  coarse_version := fun r n z =>
    srcE24Coarse_isCoarseIncrement p.d (e24SplitScale I.T.γ r) p.ρ (ε n) z
  bad := I.T.bad
  full := I.T.full
  fine_small := hsmall
  transfer := by
    intro θ M r n z ω hω hosc
    show ω ∈ I.T.full θ M r n z
    change ω ∉ I.T.bad θ r n z at hω
    unfold S11SrcTemplate.full
    unfold S11SrcTemplate.bad at hω
    rcases hdec : srcDecode r z with _ | ⟨m, qq⟩
    · exact mem_univ _
    · rw [hdec] at hω
      obtain ⟨rfl, rfl⟩ := srcDecode_some hdec
      simp only at hω ⊢
      split_ifs with hn
      · simp only [hn, ↓reduceIte] at hω
        have hfine : S11EventsAt p (ε n) (srcFineAt p.d (e24SplitScale I.T.γ (dyScale m)) ω)
            (s11AnnularInner I.T.a0 (s11DyadicAnnulus qq m))
            (s11AnnularOuter I.T.b0 (s11DyadicAnnulus qq m))
            (B_band (s11AnnularInner I.T.a1 (s11DyadicAnnulus qq m))
              (s11AnnularOuter I.T.b1 (s11DyadicAnnulus qq m))) (I.T.menu qq m)
            (I.T.fineC0 θ) := by
          by_contra hc
          exact hω hc
        have ht := src_events_transfer p (e24SplitScale I.T.γ (dyScale m)) (ε n) (dyScale m)
          I.T.hR (ratPt qq) ω (I.T.band_union_subset qq m) hosc hfine
        show I.T.bit θ M n qq m (srcField p.d ω) = true
        unfold S11SrcTemplate.bit
        simp only [decide_eq_true_eq]
        exact ht
      · exact mem_univ _
  permitted := fun θ N r z η hdisj =>
    I.permitted θ r z η hdisj fun i => I.measurableSet_bad θ (r i) (η i) (z i)

/-- **Proposition 11.2 in the allowed-cutoff form (`S11Prop112A`) on the source model**, from the
data and the small-failure bound of the bad sets. -/
def toA (hsmall : ∀ q : ℝ, 0 < q → ∃ θ, ∀ r n z, srcP.real (I.T.bad θ r n z) ≤ q) :
    S11Prop112A p ε where
  a1 := I.T.a1
  a0 := I.T.a0
  b0 := I.T.b0
  b1 := I.T.b1
  lt10 := I.T.lt10
  lt00 := I.T.lt00
  lt01 := I.T.lt01
  Θ := I.T.Θ₀ × ℕ
  bit := I.T.bit
  measurable_bit := fun θ M n z m => by
    apply measurable_to_bool
    have e : I.T.bit θ M n z m ⁻¹' {true} = I.T.eventsSet n m z (I.T.succC0 θ M) := by
      ext h
      simp [S11SrcTemplate.bit]
    rw [e]
    exact I.measurable_events n m z _
  menu := I.T.menu
  menuSize := I.menuSize
  menu_card := I.menu_card
  menuRadius := I.menuRadius
  menu_close := I.menu_close
  C0 := I.T.succC0
  events := fun θ M n z m h hb => by
    unfold S11SrcTemplate.bit at hb
    simp only [decide_eq_true_eq] at hb
    exact hb
  ΩW := SrcΩ
  mΩW := inferInstance
  PW := srcP
  probW := inferInstance
  W := srcW p.d
  whiteNoise := srcW_spec p.d
  kernel := srcKernel p.d
  γ := I.T.γ
  R := (I.T.b1.1 : ℝ)
  la := I.la
  lb := I.lb
  δ := I.δ
  hR := I.T.hR
  hla := I.hla
  hlab := I.hlab
  hδ := I.hδ
  hδsmall := I.hδsmall
  U := I.U
  hU := I.hU
  labels := I.labels hsmall
  scale := dyScale
  hscale := fun _ => rfl
  nmin := I.T.nmin
  cut := fun _ n _ => n
  field := srcField p.d
  measurable_field := srcField_measurable p.d
  field_law := srcField_law p
  full_eq := fun θ M m n hn q => by
    show I.T.full θ M (dyScale m) n (ratPt q) = _
    unfold S11SrcTemplate.full
    rw [srcDecode_template]
    simp only [hn, ite_true]

end S11SrcProp112Data

/-- **Named inputs, actual-field form**: the data and Proposition 11.2 for the actual field,
uniformly over allowed template triples. -/
structure S11SrcProp112Input (p : Parameters) (ε : ℕ → Scale) where
  D : S11SrcProp112Data p ε
  /-- Named input: Proposition 11.2 for the actual field. -/
  actual_small : ∀ q : ℝ, 0 < q → ∃ θ, ∀ m n (z : Fin p.d → ℚ), D.T.nmin m ≤ n →
    srcP.real {ω | srcField p.d ω ∉ D.T.eventsSet n m z (D.T.C0 θ)} ≤ q

/-- **Named inputs, fine-field form** (the form of §10's `s10br_proposition_11_2`, which is
stated for a fine version): the data and Proposition 11.2 for the fine field below `γ 2^{-m}`,
uniformly over allowed template triples. -/
structure S11SrcProp112FineInput (p : Parameters) (ε : ℕ → Scale) where
  D : S11SrcProp112Data p ε
  /-- Named input: Proposition 11.2 for the fine field. -/
  fine_small : ∀ q : ℝ, 0 < q → ∃ θ, ∀ m n (z : Fin p.d → ℚ), D.T.nmin m ≤ n →
    srcP.real (D.T.fineFail (D.T.C0 θ) m n z) ≤ q

/-- `S11Prop112A` from the actual-field form. -/
def S11SrcProp112Input.toA {p : Parameters} {ε : ℕ → Scale} (I : S11SrcProp112Input p ε) :
    S11Prop112A p ε :=
  I.D.toA (I.D.T.small_of_actual I.actual_small)

/-- `S11Prop112A` from the fine-field form. -/
def S11SrcProp112FineInput.toA {p : Parameters} {ε : ℕ → Scale}
    (I : S11SrcProp112FineInput p ε) : S11Prop112A p ε :=
  I.D.toA (I.D.T.small_of_fine I.fine_small)

/-- Hence S11's annular block input (the only use S11 makes of Proposition 11.2). -/
theorem S11SrcProp112Input.block {p : Parameters} {ε : ℕ → Scale} (I : S11SrcProp112Input p ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → I.D.T.Θ₀ × ℕ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput (fieldLaw p) L (fun k n z m h => I.D.T.bit (θ k) (M k) n z m h) :=
  prop112A_block I.toA

theorem S11SrcProp112FineInput.block {p : Parameters} {ε : ℕ → Scale}
    (I : S11SrcProp112FineInput p ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → I.D.T.Θ₀ × ℕ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput (fieldLaw p) L (fun k n z m h => I.D.T.bit (θ k) (M k) n z m h) :=
  prop112A_block I.toA

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11_band_subset_box
#print axioms PositiveQMetric.S11.S11SrcTemplate.small_of_actual
#print axioms PositiveQMetric.S11.S11SrcTemplate.small_of_fine
#print axioms PositiveQMetric.S11.S11SrcProp112Data.labels
#print axioms PositiveQMetric.S11.S11SrcProp112Data.toA
#print axioms PositiveQMetric.S11.S11SrcProp112Input.toA
#print axioms PositiveQMetric.S11.S11SrcProp112FineInput.toA
#print axioms PositiveQMetric.S11.S11SrcProp112Input.block
#print axioms PositiveQMetric.S11.S11SrcProp112FineInput.block
