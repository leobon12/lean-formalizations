import PositiveQMetric.S18.O1FrameCore
import PositiveQMetric.S21.LocalTemplates

/-!
# O1-Geo, round 5, part 3: Lemma 13.30's witnesses give the globally protected marks

Piece (i) (`S18/O1FrameCore.lean`) consumes a supply of globally protected marks (`O1MarkSupply`). This file
proves, in configuration form (an arbitrary metric pair `(A, B)` in the roles `(D, E)`), that **Lemma 13.30's
conclusion (13.22) gives such marks**. Lemma 13.30 provides two rational menu points `q₋, q₊` in a compact
region `M`, an `E`-path inside `M` of length `< L`, and a global lower bound `D(q₋, q₊) > a` (4258–4266, 4345–4364).
The steps:
* a simple arc inside `M` (Lemma 12.6, `s21_simple_arc_of_internal`; the paper's "loop erasure", 4358), reparametrized
  to `[0, 1]` (`o1fw_arc`);
* a protected middle `[α, β] ⊂ (0, 1)` that keeps the strict global lower bound (`o1fw_middle`). `D` is lower
  semicontinuous and the arc is Euclidean-continuous. This is the paper's "delete short positive terminal subarcs",
  4359–4362, with lower semicontinuity in place of comparability;
* `N` witnesses in pairwise disjoint regions of the trial shell give the supply (`o1fw_supply`).

At the levels, the named input of piece (i) becomes **Lemma 13.30 amplified** (`O1WitnessInputAll`): outside
probability `η'`, on marks ∩ scale, `N` witnesses (13.22) in disjoint regions of the trial shell, with one ratio
`c₀ < c₁` (4132–4140). It gives `O1MarkSupplyInputAll` (`o1fw_supply_holds`), hence piece (i)
(`o1frame_holds_wit`) and `O1RealDataProbInputAll` with (ii) and (iii) (`o1frame_realData_wit`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Wit

variable {d : ℕ}

/-- **Lemma 13.30's witness (13.22)** in configuration form, for the pair `(A, B)` (roles `(D, E)`), in the compact
region `Mreg`. It consists of two rational menu points of `Mreg`, an internal `B`-distance in `Mreg` below `L`
(the cheap path), and a **global** strict lower bound `A(q₋, q₊) > a`. -/
structure O1Wit (A : LSCMetric (Space d)) (B : ExtMetric (Space d)) (Mreg : Set (Space d)) (a L : ℝ) where
  qm : Fin d → ℚ
  qp : Fin d → ℚ
  hqm : ratPt qm ∈ Mreg
  hqp : ratPt qp ∈ Mreg
  hpath : internalEDist (B.pt '' Mreg) (B.pt (ratPt qm)) (B.pt (ratPt qp)) < ENNReal.ofReal L
  hlow : ENNReal.ofReal a < A (ratPt qm, ratPt qp)

theorem o1fw_ne {A : LSCMetric (Space d)} {B : ExtMetric (Space d)} {Mreg : Set (Space d)} {a L : ℝ}
    (W : O1Wit A B Mreg a L) : ratPt W.qm ≠ ratPt W.qp := by
  intro h
  have h0 : A (ratPt W.qm, ratPt W.qp) = 0 := by
    rw [h]
    exact A.2.1.1 _
  have hl := W.hlow
  rw [h0] at hl
  exact ENNReal.not_lt_zero hl

/-- **A simple joining arc inside the region** (Lemma 12.6), on `[0, 1]`. -/
theorem o1fw_arc (B : ExtMetric (Space d)) {Mreg : Set (Space d)} {x y : Space d} (hx : x ∈ Mreg)
    (hy : y ∈ Mreg) (hne : x ≠ y) {L : ℝ≥0∞}
    (hlt : internalEDist (B.pt '' Mreg) (B.pt x) (B.pt y) < L) :
    ∃ S : S16JoiningArc B, S.curve 0 = x ∧ S.curve 1 = y ∧ S.carrier ⊆ Mreg ∧
      B.len S.curve 0 1 < L := by
  obtain ⟨γ, s, t, hst, hγ, hinj, hmaps, hs, ht, hlen⟩ := s21_simple_arc_of_internal B hx hy hne hlt
  set φ : ℝ → ℝ := fun u => s + u * (t - s) with hφ
  have hφc : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
  have hφm : MonotoneOn φ (Icc 0 1) := fun u _ v _ huv => by
    simp only [φ]
    nlinarith
  have hφmaps : MapsTo φ (Icc 0 1) (Icc s t) := fun u hu => by
    simp only [φ]
    constructor <;> nlinarith [hu.1, hu.2]
  have hlen' : B.len (γ ∘ φ) 0 1 = B.len γ s t := by
    change curveLength ((B.pt ∘ γ) ∘ φ) 0 1 = curveLength (B.pt ∘ γ) s t
    rw [curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one hφc.continuousOn hφm]
    simp [φ]
  let S : S16JoiningArc B :=
    { curve := γ ∘ φ
      isCurve := ⟨zero_le_one, hγ.2.comp hφc.continuousOn hφmaps⟩
      injective := by
        intro u hu v hv huv
        have := hinj (hφmaps hu) (hφmaps hv) huv
        simp only [φ] at this
        have hts : t - s ≠ 0 := by linarith
        exact mul_right_cancel₀ hts (add_left_cancel this)
      finite := by
        rw [hlen']
        exact ne_top_of_lt (lt_of_lt_of_le hlen le_top) }
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · show γ (s + 0 * (t - s)) = x
    rw [zero_mul, add_zero]
    exact hs
  · show γ (s + 1 * (t - s)) = y
    have : s + 1 * (t - s) = t := by ring
    rw [this]
    exact ht
  · rintro _ ⟨u, hu, rfl⟩
    exact hmaps (hφmaps hu)
  · show B.len (γ ∘ φ) 0 1 < L
    rw [hlen']
    exact hlen

/-- **A protected middle keeps a strict global lower bound** (lower semicontinuity of `A`, Euclidean continuity of
the arc). -/
theorem o1fw_middle (A : LSCMetric (Space d)) (B : ExtMetric (Space d)) (hval : Continuous B.val)
    (S : S16JoiningArc B) {a : ℝ} (hlow : ENNReal.ofReal a < A (S.curve 0, S.curve 1)) :
    ∃ α β : ℝ, (0 < α ∧ α < β ∧ β < 1) ∧ ENNReal.ofReal a < A (S.curve α, S.curve β) := by
  have hcont : ContinuousOn S.curve (Icc 0 1) := hval.comp_continuousOn S.isCurve.2
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) * (1 / 3) with hu
  have hu0 : ∀ n, 0 < u n := fun n => by simp only [hu]; positivity
  have hu3 : ∀ n, u n ≤ 1 / 3 := fun n => by
    simp only [hu]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hut : Tendsto u atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (1 / 3 : ℝ)
    simpa [hu] using this
  have hut0 : Tendsto u atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n => ⟨(hu0 n).le, by linarith [hu3 n]⟩⟩
  have hut1 : Tendsto (fun n => 1 - u n) atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨by linarith [hu3 n], by
      linarith [hu0 n]⟩⟩
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hut
    simpa using this
  have hf : Tendsto (fun n => (S.curve (u n), S.curve (1 - u n))) atTop
      (𝓝 (S.curve 0, S.curve 1)) :=
    ((hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hut0).prodMk_nhds
      ((hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hut1)
  obtain ⟨n, hn⟩ := (hf.eventually (A.2.2 (S.curve 0, S.curve 1) _ hlow)).exists
  exact ⟨u n, 1 - u n, ⟨hu0 n, by linarith [hu3 n], by linarith [hu0 n]⟩, hn⟩

/-- **Lemma 13.30's witness gives a globally protected mark** inside its region. -/
theorem o1fw_mark (A : LSCMetric (Space d)) (B : ExtMetric (Space d)) (hval : Continuous B.val)
    {Mreg : Set (Space d)} {a L : ℝ} (W : O1Wit A B Mreg a L) :
    ∃ (S : S16JoiningArc B) (α β : ℝ), (0 < α ∧ α < β ∧ β < 1) ∧ S.curve 1 = ratPt W.qp ∧
      S.carrier ⊆ Mreg ∧ B.len S.curve α β < ENNReal.ofReal L ∧
      ENNReal.ofReal a < A (S.curve α, S.curve β) := by
  obtain ⟨S, h0, h1, hcar, hlen⟩ := o1fw_arc B W.hqm W.hqp (o1fw_ne W) W.hpath
  have hlow : ENNReal.ofReal a < A (S.curve 0, S.curve 1) := by
    rw [h0, h1]
    exact W.hlow
  obtain ⟨α, β, hαβ, hab⟩ := o1fw_middle A B hval S hlow
  exact ⟨S, α, β, hαβ, h1, hcar,
    lt_of_le_of_lt (ExtMetric.len_subinterval_le B S.curve hαβ.1.le hαβ.2.2.le) hlen, hab⟩

/-- **`N` witnesses in disjoint regions of the trial shell give the mark supply.** -/
theorem o1fw_supply (A : LSCMetric (Space d)) (B : ExtMetric (Space d)) (hval : Continuous B.val)
    {w : Space d} {r c₁ : ℝ} {N : ℕ} (Mreg : Fin N → Set (Space d)) (a L : Fin N → ℝ) (c₀ : ℝ)
    (hc₀ : c₀ < c₁) (ha : ∀ i, 0 < a i) (hL : ∀ i, L i ≤ c₀ * a i)
    (hM : ∀ i, Mreg i ⊆ t18o1Pt w r '' o1pShell 1 (7 / 4))
    (hMM : Pairwise fun i j => Disjoint (Mreg i) (Mreg j))
    (W : ∀ i, O1Wit A B (Mreg i) (a i) (L i)) : Nonempty (O1MarkSupply A B w r c₁ N) := by
  choose S α β hαβ hq hcar hlen hlow using fun i => o1fw_mark A B hval (W i)
  exact ⟨O1MarkSupply.mk S α β hαβ (fun i => (W i).qp) hq (fun i => (hcar i).trans (hM i))
    (fun i j hij => (hMM hij).mono (hcar i) (hcar j)) a ha c₀ hc₀
    (fun i => (hlen i).trans_le (ENNReal.ofReal_le_ofReal (hL i))) hlow⟩

end Wit

/-! ## Lemma 13.30 amplified: the named input of piece (i) -/

/-- The witness event at the placement `(w, r)`: `N` Lemma 13.30 witnesses (13.22) for the recentred pair, in
pairwise disjoint regions of the trial shell, with one ratio `c₀ < c₁`. -/
def o1fWitSet (p : Parameters) (D E : Rule p) (c₁ : ℝ) (N : ℕ) (w : Space p.d) (r : ℝ) :
    Set (Distribution p.d) :=
  {h | ∃ (Mreg : Fin N → Set (Space p.d)) (a L : Fin N → ℝ) (c₀ : ℝ), c₀ < c₁ ∧ (∀ i, 0 < a i) ∧
    (∀ i, L i ≤ c₀ * a i) ∧ (∀ i, Mreg i ⊆ t18o1Pt w r '' o1pShell 1 (7 / 4)) ∧
    (Pairwise fun i j => Disjoint (Mreg i) (Mreg j)) ∧
    ∀ i, Nonempty (O1Wit (D (t18wlRec r w h)) (E (t18wlRec r w h)).toExtMetric (Mreg i) (a i) (L i))}

/-- **Lemma 13.30 amplified into the trial shell** (4132–4140 with 4249–4266): for every failure `η' > 0` and
count `N` there is a geometry `G` with `G.v J = 64^J • G.v 0`. On marks ∩ scale, at every `σ ≥ σR`, `β > 0`,
capped level and centre, `N` witnesses (13.22) exist in disjoint regions of the trial shell outside probability
`η'`. -/
def O1WitnessInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η' : ℝ, 0 < η' → ∀ N : ℕ, ∃ G : O1SlackGeom p.d K₀, (∀ J : ℤ, G.v J = (64 : ℝ) ^ J • G.v 0) ∧
      ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        ∀ z : Space p.d,
          i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1fWitSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ≤ ENNReal.ofReal η'

theorem o1fw_mem {p : Parameters} {D E : Rule p} {c₁ : ℝ} {N : ℕ} {w : Space p.d} {r : ℝ}
    {h : Distribution p.d} (hW : h ∈ o1fWitSet p D E c₁ N w r)
    (hval : Continuous (E (t18wlRec r w h)).toExtMetric.val) : h ∈ o1fMarkSet p D E c₁ N w r := by
  obtain ⟨Mreg, a, L, c₀, hc₀, ha, hL, hM, hMM, hW⟩ := hW
  exact o1fw_supply _ _ hval Mreg a L c₀ hc₀ ha hL hM hMM fun i => (hW i).some

/-- **The mark supply from Lemma 13.30 amplified**: `O1WitnessInputAll p → O1MarkSupplyInputAll p`. -/
theorem o1fw_supply_holds (p : Parameters) (H : O1WitnessInputAll p) : O1MarkSupplyInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  obtain ⟨G, hGv, HG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  refine ⟨G, hGv, fun σ hσ β hβ j hj z => ?_⟩
  have hnull : i11Law p {h | ¬ ∀ (r : ℝ) (w : Space p.d),
      O1FrameReg (E (t18wlRec r w h)).toExtMetric} = 0 :=
    ae_iff.mp (o1fs_reg_ae p hQ hE hEpre)
  have hsub : o1slackEvent p D E c ARev b₂ G σ β z j ∩
      (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ⊆
      (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fWitSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ∪
      {h | ¬ ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric} := by
    rintro h ⟨hev, hnm⟩
    by_cases hR : ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric
    · by_cases hw : h ∈ o1fWitSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ))
      · exact absurd (o1fw_mem hw (hR _ _).1) hnm
      · exact Or.inl ⟨hev, hw⟩
    · exact Or.inr hR
  calc i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)
      ≤ i11Law p ((o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fWitSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ∪
        {h | ¬ ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal η' + 0 :=
        (measure_union_le _ _).trans (add_le_add (HG σ hσ β hβ j hj z) hnull.le)
    _ = ENNReal.ofReal η' := add_zero _

/-- **Piece (i) from Lemma 13.30 amplified.** -/
theorem o1frame_holds_wit (p : Parameters) (H : O1WitnessInputAll p) : O1FrameInputAll p :=
  o1frame_holds p (o1fw_supply_holds p H)

/-- **`O1RealDataProbInputAll` from (ii), Lemma 13.30 amplified, and (iii).** -/
theorem o1frame_realData_wit (p : Parameters) (Hii : O1PortsInputAll p) (Hw : O1WitnessInputAll p)
    (Hiii : O1AssemblyInputAll p) : O1RealDataProbInputAll p :=
  o1parts_reduce p Hii (o1frame_holds_wit p Hw) Hiii

end PositiveQMetric

#print axioms PositiveQMetric.o1fw_arc
#print axioms PositiveQMetric.o1fw_middle
#print axioms PositiveQMetric.o1fw_mark
#print axioms PositiveQMetric.o1fw_supply
#print axioms PositiveQMetric.o1fw_supply_holds
#print axioms PositiveQMetric.o1frame_holds_wit
#print axioms PositiveQMetric.o1frame_realData_wit
