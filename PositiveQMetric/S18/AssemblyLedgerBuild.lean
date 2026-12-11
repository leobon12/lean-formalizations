import PositiveQMetric.S18.AssemblyCommonPath
import PositiveQMetric.S18.AssemblyLabels
import PositiveQMetric.S18.AssemblyLedgerSwallow

/-!
# The faithful ledger scene of canonical pairs from the output events

SV-18.20/.21 (Lemma 13.30). `i11_ledgerSceneSw_of_outputEvents` builds
`S18LedgerSceneSw (D h) (E h) K fam …` for a family `fam` of outputs whose shifted fields
`h + F_Z` lie in their visit and activity events. The scene's **path** is the common path
`Sel(pin h)` at unit speed (`s18CommonUnitPath`), its **visited windows** are the labels'
designated crossings (`label_window`, from the visit events and the labels' geometry), its
**active labels** come from the activity events, and its **shortcut intervals** from the rational
activity (`s18_ledgerShortcuts_unit_maps`). The per-output restoration and hybrid data
(`S18HybridLedgerData`: target weights, retained and swallowed shortcuts, restoration
intervals with Proposition 13.19's hybrid cost, the near-maximal lower bound) on that path and
those shortcut intervals remain a named input: S17's hybrid obligation is stated on assembled
hybrid codes, and its conversion to the target-cost bound is not formalized.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The length of the common path at the field `h`: `D_h[K](x, y)`. -/
def s18CommonLength {p : Parameters} (D : Rule p) (K : Set (Space p.d)) (x y : K)
    (h : Distribution p.d) : ℝ :=
  ((D h).toExtMetric.internal K (x, y)).toReal

/-- The common path `Sel(pin h)` at unit speed on `[0, D_h[K](x, y)]`. -/
def s18CommonUnitPath {p : Parameters} (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (K : Set (Space p.d)) (x y : K)
    (h : Distribution p.d) : ℝ → Space p.d :=
  fun τ => Set.IccExtend zero_le_one (Sel (s18Pin h)) (τ / s18CommonLength D K x y h)

/-- A ledger shortcut from rational activity, keeping the **strict** weight-1 cost (from which
the inserted curve of a swallowed shortcut is extracted, `exists_curve_of_weightedDistOn_one_lt`). -/
theorem ledgerShortcut_strict_of_rationalActive {X : Type*} (D E : ExtMetric X) {K U : Set X}
    (hUK : U ⊆ K) (γ : ℝ → X) {L thr c1 : ℝ} (hc1 : 0 ≤ c1) {L' : ℝ≥0} (hL' : (L' : ℝ) = L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1)
    (hact : S17.RationalActiveInterval D E (fun _ => 1) U thr c1 γ) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ MapsTo γ (Icc s t) U ∧ thr < L * (t - s) ∧
      E.weightedDistOn (fun _ => 1) U (γ s, γ t) < ENNReal.ofReal (c1 * (L * (t - s))) ∧
      ∀ wZ : X → ℝ, (∀ x ∈ U, wZ x ≤ 1) →
        E.weightedDistOn wZ K (γ s, γ t) ≤ ENNReal.ofReal (c1 * (L * (t - s))) := by
  obtain ⟨q, r, hq0, hqr, hr1, hmaps, hlow, hratio⟩ := hact
  have hsub : ∀ τ ∈ Icc (q : ℝ) r, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨hq0.trans hτ.1, hτ.2.trans hr1⟩
  have hspeed' : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' q r :=
    fun s hs t ht => hspeed s (hsub s hs) t (hsub t ht)
  have hlen : D.weightedLen (fun _ => 1) γ q r ≤ ENNReal.ofReal (L * (r - q)) := by
    calc D.weightedLen (fun _ => 1) γ q r ≤ ENNReal.ofReal 1 *
          LQGMetric.MetricGeometry.curveLength (D.pt ∘ γ) q r :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun _ _ => le_rfl
      _ = D.len γ q r := by rw [ENNReal.ofReal_one, one_mul]; rfl
      _ ≤ ENNReal.ofReal (L' * (r - q)) := by
          rw [S14.len_eq_curveLengthWith]; exact hspeed'.curveLength_le
      _ = ENNReal.ofReal (L * (r - q)) := by rw [hL']
  have hstrict : E.weightedDistOn (fun _ => 1) U (γ q, γ r) <
      ENNReal.ofReal (c1 * (L * (r - q))) :=
    calc E.weightedDistOn (fun _ => 1) U (γ q, γ r)
        < ENNReal.ofReal c1 * D.weightedLen (fun _ => 1) γ q r := hratio
      _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal (L * (r - q)) := mul_le_mul' le_rfl hlen
      _ = ENNReal.ofReal (c1 * (L * (r - q))) := (ENNReal.ofReal_mul hc1).symm
  refine ⟨q, r, hq0, (by exact_mod_cast hqr), hr1, hmaps, ?_, hstrict, ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff'.mp (hlow.trans_le hlen)).1
  · intro wZ hwZ
    calc E.weightedDistOn wZ K (γ q, γ r) ≤ E.weightedDistOn wZ U (γ q, γ r) :=
          E.weightedDistOn_anti _ hUK _
      _ ≤ E.weightedDistOn (fun _ => 1) U (γ q, γ r) := E.weightedDistOn_mono_weight U hwZ _
      _ ≤ ENNReal.ofReal (c1 * (L * (r - q))) := hstrict.le

/-- The ledger's shortcut intervals on the unit path, with the path inside the activity region
during each of them. -/
theorem s18_ledgerShortcuts_unit_maps {X α : Type*} (D E : ExtMetric X) {K : Set X}
    (Act : Finset α) (U : α → Set X) (hUK : ∀ j ∈ Act, U j ⊆ K)
    (hUdisj : ∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (U j) (U j')) (γ : ℝ → X)
    {L c1 : ℝ} (hc1 : 0 ≤ c1) {L' : ℝ≥0} (hL' : (L' : ℝ) = L) (hL : 0 < L)
    (hspeed : Appendix.MetricSpeedBound (fun a b => D (a, b)) γ L' 0 1) (thr : α → ℝ)
    (hact : ∀ j ∈ Act, S17.RationalActiveInterval D E (fun _ => 1) (U j) (thr j) c1 γ)
    (P : ℝ → X) (hPdef : ∀ τ, P τ = γ (τ / L)) :
    ∃ sa sb : α → ℝ, (∀ j ∈ Act, 0 ≤ sa j ∧ sa j ≤ sb j ∧ sb j ≤ L ∧ thr j < sb j - sa j ∧
        MapsTo P (Icc (sa j) (sb j)) (U j) ∧
        E.weightedDistOn (fun _ => 1) (U j) (P (sa j), P (sb j)) <
          ENNReal.ofReal (c1 * (sb j - sa j))) ∧
      (∀ j ∈ Act, ∀ j' ∈ Act, j ≠ j' → Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) ∧
      ∀ j ∈ Act, ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ 1) →
        E.weightedDistOn wZ K (P (sa j), P (sb j)) ≤ ENNReal.ofReal (c1 * (sb j - sa j)) := by
  have h : ∀ j ∈ Act, ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ MapsTo γ (Icc s t) (U j) ∧
      thr j < L * (t - s) ∧
      E.weightedDistOn (fun _ => 1) (U j) (γ s, γ t) < ENNReal.ofReal (c1 * (L * (t - s))) ∧
      ∀ wZ : X → ℝ, (∀ x ∈ U j, wZ x ≤ 1) →
        E.weightedDistOn wZ K (γ s, γ t) ≤ ENNReal.ofReal (c1 * (L * (t - s))) :=
    fun j hj => ledgerShortcut_strict_of_rationalActive D E (hUK j hj) γ hc1 hL' hspeed (hact j hj)
  choose! s t hs0 hst ht1 hmaps hthr hstr hcost using h
  have hPs : ∀ v, P (L * v) = γ v := fun v => by
    rw [hPdef]; congr 1; field_simp
  have hm : ∀ {a b τ : ℝ}, τ ∈ Icc (L * a) (L * b) → τ / L ∈ Icc a b := by
    intro a b τ hab
    refine ⟨(le_div_iff₀ hL).mpr ?_, (div_le_iff₀ hL).mpr ?_⟩
    · linarith [hab.1]
    · linarith [hab.2]
  have hPmaps : ∀ j ∈ Act, MapsTo P (Icc (L * s j) (L * t j)) (U j) := by
    intro j hj τ hτ
    rw [hPdef]
    exact hmaps j hj (hm hτ)
  refine ⟨fun j => L * s j, fun j => L * t j, fun j hj => ?_, fun j hj j' hj' hjj' => ?_,
    fun j hj wZ hw => ?_⟩
  · refine ⟨mul_nonneg hL.le (hs0 j hj), mul_le_mul_of_nonneg_left (hst j hj).le hL.le, ?_, ?_,
      hPmaps j hj, ?_⟩
    · calc L * t j ≤ L * 1 := mul_le_mul_of_nonneg_left (ht1 j hj) hL.le
        _ = L := mul_one L
    · calc thr j < L * (t j - s j) := hthr j hj
        _ = L * t j - L * s j := by ring
    · rw [hPs, hPs]
      calc E.weightedDistOn (fun _ => 1) (U j) (γ (s j), γ (t j))
          < ENNReal.ofReal (c1 * (L * (t j - s j))) := hstr j hj
        _ = ENNReal.ofReal (c1 * (L * t j - L * s j)) := by congr 1; ring
  · refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
    exact Set.disjoint_left.mp (hUdisj j hj j' hj' hjj') (hPmaps j hj hτ) (hPmaps j' hj' hτ')
  · rw [hPs, hPs]
    calc E.weightedDistOn wZ K (γ (s j), γ (t j))
        ≤ ENNReal.ofReal (c1 * (L * (t j - s j))) := hcost j hj wZ hw
      _ = ENNReal.ofReal (c1 * (L * t j - L * s j)) := by congr 1; ring

/-- **The per-output restoration and hybrid data of a ledger scene** on a given path with
given shortcut intervals (SV-18.21): target weights, retained and swallowed shortcuts,
restoration intervals with Proposition 13.19's hybrid cost, the target weight `≤ 1` off the
restorations and retained shortcuts and on the retained shortcuts' activity regions, and the
near-maximal lower bound at the shifted field. -/
def S18HybridLedgerData {X α : Type*} [DecidableEq α] (E : ExtMetric X) (K : Set X)
    (fam : Finset (Finset α)) (q δ Cl c₁ Arest : ℝ) (P : ℝ → X) (L S : ℝ)
    (activeOf : Finset α → Finset α) (sa sb : α → ℝ) (U : α → Set X) : Prop :=
  ∃ (w : Finset α → X → ℝ) (Ret : Finset α → Finset α) (Sw : Finset α → α → Finset α)
    (ra rb : Finset α → α → ℝ),
    (∀ Z ∈ fam, Ret Z ⊆ fam.biUnion activeOf \ Z) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, Sw Z i ⊆ fam.biUnion activeOf \ Z) ∧
    (∀ Z ∈ fam, ∀ j ∈ fam.biUnion activeOf \ Z, j ∈ Ret Z ∨ ∃ i ∈ Z, j ∈ Sw Z i) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, Disjoint (Ret Z) (Sw Z i)) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → Disjoint (Sw Z i) (Sw Z i')) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, ra Z i ≤ rb Z i) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ Sw Z i, ra Z i ≤ sa j ∧ sb j ≤ rb Z i) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L) ∧
    (∀ Z ∈ fam, ∀ j ∈ Ret Z, ∀ i ∈ Z,
      Disjoint (Icc (sa j) (sb j)) (Icc (ra Z i) (rb Z i))) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i'))) ∧
    (∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ Ret Z, Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1) ∧
    (∀ Z ∈ fam, ∀ j ∈ Ret Z, ∀ z ∈ U j, w Z z ≤ 1) ∧
    (∀ Z ∈ fam, ∀ i ∈ Z, E.weightedDistOn (w Z) K (P (ra Z i), P (rb Z i)) ≤
      ENNReal.ofReal (Cl * ((rb Z i - ra Z i) - ∑ j ∈ Sw Z i, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw Z i, (sb j - sa j) + 2 * Arest * q * S)) ∧
    (∀ Z ∈ fam, ENNReal.ofReal (Cl * L - δ * S) ≤ E.weightedDistOn (w Z) K (P 0, P L))

open Classical in
/-- **The faithful ledger scene of canonical pairs from the output events.** -/
theorem i11_ledgerSceneSw_of_outputEvents (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    (h : Distribution p.d) {lam : ℝ} (hlam : 0 < lam)
    (hM : (D (s18Pin h)).toExtMetric = (D h).toExtMetric.scale lam hlam)
    (hfin : (D h).toExtMetric.internal K (x, y) < ⊤)
    {α : Type*} [DecidableEq α] (U : α → Set (Space p.d)) (f : α → Space p.d → ℝ)
    (Fof : Finset α → C(Space p.d, ℝ)) (u : Distribution p.d → ℝ) (b : ℝ) (n : ℕ)
    (fam : Finset (Finset α))
    {q δ : ℝ} {k mm : ℕ} {κ Cl c₁ bl Arest H₀ charge M S : ℝ}
    (hUK : ∀ j ∈ fam.biUnion id, U j ⊆ K)
    (hUdisj : ∀ j ∈ fam.biUnion id, ∀ j' ∈ fam.biUnion id, j ≠ j' → Disjoint (U j) (U j'))
    (hfamA : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18ActEvent p D E Sel U Z (Fof Z) u b c₁ n)
    (hfamV : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18VisitEvent Sel f Z (Fof Z))
    -- the labels' geometry
    (z : α → Space p.d) (rad m : α → ℝ) (Γ : α → Set (Space p.d))
    (hrad : ∀ i ∈ fam.biUnion id, 0 < rad i) (hΓ : ∀ i ∈ fam.biUnion id, IsClosed (Γ i))
    (hshell : ∀ i ∈ fam.biUnion id, {w | rad i ≤ cubicalRadius (w - z i) ∧
      cubicalRadius (w - z i) ≤ 2 * rad i} ⊆ Γ i)
    (hposf : ∀ i ∈ fam.biUnion id, ∀ w, 0 < f i w → cubicalRadius (w - z i) < rad i / 2)
    (hfar : ∀ i ∈ fam.biUnion id, 3 * rad i ≤ cubicalRadius ((y : Space p.d) - z i))
    (hlow : ∀ i ∈ fam.biUnion id, MiddleShellLowerCrossing (D h).toExtMetric (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ fam.biUnion id, ∀ j ∈ fam.biUnion id, i ≠ j → Disjoint (Γ i) (Γ j))
    -- constants
    (hq : 0 < q) (hS : 0 < S) (hCl : 0 < Cl) (hc₁ : 0 ≤ c₁) (hCc : c₁ < Cl) (hArest : 0 ≤ Arest)
    (hcharge : 0 < charge) (hm : ∀ i ∈ fam.biUnion id, charge * q * S ≤ m i)
    (hM0 : 0 ≤ M) (hcap : (D h).toExtMetric.internal K (x, y) ≤ ENNReal.ofReal (M * S))
    (hH₀ : M / charge ≤ H₀)
    (hcomp : ∀ a a', (E h).toExtMetric (a, a') ≤ ENNReal.ofReal Cl * (D h).toExtMetric (a, a'))
    (hZk : ∀ Z ∈ fam, Z.card ≤ k) (hn : ⌈κ * (mm : ℝ)⌉₊ ≤ n) (hbS : bl * q * S ≤ b * u h)
    -- the per-output restoration and hybrid data on the common path
    (hhyb : ∀ (activeOf : Finset α → Finset α) (sa sb : α → ℝ),
      (∀ Z ∈ fam, activeOf Z ⊆ Z ∧ n ≤ (activeOf Z).card) →
      (∀ j ∈ fam.biUnion activeOf, 0 ≤ sa j ∧ sa j ≤ sb j ∧ sb j ≤ s18CommonLength D K x y h ∧
        b * u h < sb j - sa j ∧ MapsTo (s18CommonUnitPath D Sel K x y h) (Icc (sa j) (sb j)) (U j) ∧
        (E h).toExtMetric.weightedDistOn (fun _ => 1) (U j)
            (s18CommonUnitPath D Sel K x y h (sa j), s18CommonUnitPath D Sel K x y h (sb j)) <
          ENNReal.ofReal (c₁ * (sb j - sa j))) →
      (∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
        Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) →
      S18HybridLedgerData (E h).toExtMetric K fam q δ Cl c₁ Arest (s18CommonUnitPath D Sel K x y h)
        (s18CommonLength D K x y h) S activeOf sa sb U) :
    Nonempty (S18LedgerSceneSw (D h).toExtMetric (E h).toExtMetric K fam q δ k mm κ Cl c₁ bl Arest
      H₀) := by
  -- the common path at unit speed
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel hK x y hxy hSelRel h hlam hM hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set L : ℝ := s18CommonLength D K x y h with hLdef
  have hLL' : (L' : ℝ) = L := by
    rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < L := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel K x y h with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / L) := fun _ => rfl
  obtain ⟨hP, hPK, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D h).toExtMetric x y γ hγc hγK hγ0 hγ1 hLL' hL
      hspeed hIL P hPγ
  have hγcont : Continuous γ := (ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous
  have hPcont : ContinuousOn P (Icc 0 L) :=
    (hγcont.comp (continuous_id.div_const L)).continuousOn
  -- active labels and shortcut intervals
  let act : α → Prop := fun j => S17.RationalActiveInterval (D h).toExtMetric
    (E h).toExtMetric (fun _ => 1) (U j) (b * u h) c₁ γ
  let activeOf : Finset α → Finset α := fun Z => Z.filter act
  have hactOf := i11_activeOf_of_outputEvents p D E Sel U Fof u b c₁ n h fam hfamA
  have hsubU : ∀ j ∈ fam.biUnion activeOf, j ∈ fam.biUnion id := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨Z, hZ, (Finset.mem_filter.mp hjZ).1⟩
  have hactj : ∀ j ∈ fam.biUnion activeOf, act j := by
    intro j hj
    obtain ⟨Z, -, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hjZ).2
  obtain ⟨sa, sb, hbd, hsdisj, hcost⟩ := s18_ledgerShortcuts_unit_maps (D h).toExtMetric
    (E h).toExtMetric (fam.biUnion activeOf) U (fun j hj => hUK j (hsubU j hj))
    (fun j hj j' hj' hjj' => hUdisj j (hsubU j hj) j' (hsubU j' hj') hjj') γ hc₁ hLL' hL
    hspeed (fun _ => b * u h) hactj P hPγ
  have hactZ : ∀ Z ∈ fam, activeOf Z ⊆ Z ∧ n ≤ (activeOf Z).card :=
    fun Z hZ => ⟨Finset.filter_subset _ _, hactOf Z hZ⟩
  obtain ⟨w, Ret, Sw, ra, rb, hRetU, hSwU, hcoverU, hRetSw, hSwSw, hrab, hswin, hsubZ, hdisjRZ,
    hdisjZZ, hweight, hwU, hhybrid, hlower⟩ := hhyb activeOf sa sb hactZ hbd hsdisj
  -- visited windows: the labels' designated crossings along the common path
  have hvis := s18_common_visits Sel f Fof h fam hfamV
  have hwin : ∀ i ∈ fam.biUnion id, ∃ c e : ℝ, c < e ∧
      Icc c e ⊆ {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ i} ∧ m i ≤ e - c := by
    intro i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨t, ht⟩ := hvis Z hZ i hiZ
    have hτ₀ : L * (t : ℝ) ∈ Icc 0 L :=
      ⟨mul_nonneg hL.le t.2.1, by nlinarith [t.2.2]⟩
    have hPτ₀ : P (L * (t : ℝ)) = Sel (s18Pin h) t := by
      rw [hPγ, hγ]
      have : L * (t : ℝ) / L = t := by field_simp
      rw [this, Set.IccExtend_val]
    have hvisit : cubicalRadius (P (L * (t : ℝ)) - z i) < rad i / 2 := by
      rw [hPτ₀]; exact hposf i hi _ ht
    have hfar' : ∃ t' ∈ Icc (L * (t : ℝ)) L, 3 * rad i ≤ cubicalRadius (P t' - z i) :=
      ⟨L, ⟨hτ₀.2, le_rfl⟩, by rw [hPL]; exact hfar i hi⟩
    exact (label_window (D h).toExtMetric P hPcont hunit (z i) (hrad i hi) (Γ i) (hΓ i hi)
      (hshell i hi) hτ₀ hvisit hfar' (hlow i hi)).2
  choose! ia ib hiab hisub himl using hwin
  have hiI : ∀ i ∈ fam.biUnion id, 0 ≤ ia i ∧ ib i ≤ L := by
    intro i hi
    have h1 := (hisub i hi (left_mem_Icc.mpr (hiab i hi).le)).1
    have h2 := (hisub i hi (right_mem_Icc.mpr (hiab i hi).le)).1
    exact ⟨h1.1, h2.2⟩
  have hcapL : L ≤ M * S := by
    rw [hLdef, s18CommonLength]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 hS.le) hcap
  refine ⟨{
    P := P
    L := L
    S := S
    hL := hL.le
    hS := hS
    hq := hq
    hCl := hCl
    hc₁ := hc₁
    hCc := hCc
    hArest := hArest
    hcomp := hcomp
    hP := hP
    hPK := hPK
    hunit := hunit
    ia := ia
    ib := ib
    visited := fam.biUnion id
    hab := fun i hi => (hiab i hi).le
    hsub := hiI
    hdisj := fun i hi j hj hij => by
      refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
      exact Set.disjoint_left.mp (hΓdisj i hi j hj hij) (hisub i hi hτ).2 (hisub j hj hτ').2
    charge := charge
    M := M
    hcharge := hcharge
    hlen := fun i hi => (hm i hi).trans (himl i hi)
    hcap := hcapL
    hH₀ := hH₀
    activeOf := activeOf
    hvis := fun Z hZ i hi => Finset.mem_biUnion.mpr ⟨Z, hZ, hi⟩
    hactsub := fun Z hZ => (hactZ Z hZ).1
    hactcard := fun Z hZ => hn.trans (hactZ Z hZ).2
    hZk := hZk
    sa := sa
    sb := sb
    hsab := fun j hj => (hbd j hj).2.1
    hsdisj := hsdisj
    hshortlen := fun j hj => hbS.trans (hbd j hj).2.2.2.1.le
    w := w
    Ret := Ret
    Sw := Sw
    ra := ra
    rb := rb
    hRetU := hRetU
    hSwU := hSwU
    hcoverU := hcoverU
    hRetSw := hRetSw
    hSwSw := hSwSw
    hrab := hrab
    hswin := hswin
    hsubR := fun Z hZ j hj => by
      have hj' := (Finset.mem_sdiff.mp (hRetU Z hZ hj)).1
      exact ⟨(hbd j hj').1, (hbd j hj').2.2.1⟩
    hsubZ := hsubZ
    hdisjRZ := hdisjRZ
    hdisjZZ := hdisjZZ
    hweight := hweight
    hshort := fun Z hZ j hj => by
      have hj' := (Finset.mem_sdiff.mp (hRetU Z hZ hj)).1
      exact hcost j hj' (w Z) (hwU Z hZ j hj)
    hhybrid := hhybrid
    hlower := hlower }⟩

end PositiveQMetric

#print axioms PositiveQMetric.ledgerShortcut_strict_of_rationalActive
#print axioms PositiveQMetric.s18_ledgerShortcuts_unit_maps
#print axioms PositiveQMetric.i11_ledgerSceneSw_of_outputEvents
