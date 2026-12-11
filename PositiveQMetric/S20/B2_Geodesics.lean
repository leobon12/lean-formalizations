import PositiveQMetric.S20.B2_Replacements
import PositiveQMetric.S20.B2_Splice
import PositiveQMetric.S20.B2_Caterpillar
import PositiveQMetric.S18.Inputs
import PositiveQMetric.S11.CompactSeparation

/-!
# Geodesic pieces for the protected tree (SV-20.10, first paragraph)

Paper p. 92, text lines 4829–4833: "Connect the finite ports inside `U` using intrinsic rational
density and rational connectivity. Their finite paths have compact images. Partition them into
short pieces with lengths below local positive exit barriers, and replace each by an ambient
canonical geodesic. The barrier ensures that replacement stays in `U`."

* `S20UnitGeodesic`: unit-speed canonical geodesics (from the named input
  `S18UnitSpeedGeodesicInput`, Proposition 12.7); their sub-pieces are `S20GeodesicPiece`s.
* `s20_exists_stub`: a short geodesic stub at every nonsingular point, inside any ball.
* `s20_geodesic_barrier`: geodesics of small length from a compact set stay in small balls
  (lower semicontinuity of `E`).
* `s20_geodesic_chain`: a finite path in an open set is replaced by a chain of geodesics in the
  same open set, with the same endpoints (`S20GeoCovered` image).
* `s20_geodesicDense_of_covered`: a simple arc whose image is covered by finitely many
  geodesics is geodesic-dense (every nondegenerate parameter interval contains a geodesic
  piece of the arc) — a finite Baire argument plus monotonicity of continuous injective maps.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- A unit-speed canonical geodesic on `[0, ℓ]`. -/
def S20UnitGeodesic (E : ExtMetric (Space d)) (J : ℝ → Space d) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ContinuousOn J (Icc 0 ℓ) ∧ E.IsCurve J 0 ℓ ∧
    ∀ a ∈ Icc 0 ℓ, ∀ b ∈ Icc 0 ℓ, E (J a, J b) = ENNReal.ofReal |a - b|

namespace S20UnitGeodesic

variable {E : ExtMetric (Space d)} {J : ℝ → Space d} {ℓ : ℝ}

theorem len (h : S20UnitGeodesic E J ℓ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) :
    E.len J a b = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · have hL : LipschitzOnWith 1 (E.pt ∘ J) (Icc a b) := by
      intro s hs t ht
      change E (J s, J t) ≤ _
      rw [h.2.2.2 s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩,
        ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    calc E.len J a b = eVariationOn ((E.pt ∘ J) ∘ id) (Icc a b) := rfl
      _ ≤ (1 : ℝ≥0) * eVariationOn id (Icc a b) := hL.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (b - a) := by rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul]
  · have := E.le_len J hab
    rwa [h.2.2.2 a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)] at this

theorem injOn (h : S20UnitGeodesic E J ℓ) : InjOn J (Icc 0 ℓ) := by
  intro s hs t ht hst
  have := h.2.2.2 s hs t ht
  rw [hst, E.self, eq_comm, ENNReal.ofReal_eq_zero] at this
  have := abs_nonpos_iff.mp this
  linarith

theorem mono (h : S20UnitGeodesic E J ℓ) {ℓ' : ℝ} (h0 : 0 ≤ ℓ') (hle : ℓ' ≤ ℓ) :
    S20UnitGeodesic E J ℓ' :=
  ⟨h0, h.2.1.mono (Icc_subset_Icc le_rfl hle), ⟨h0, h.2.2.1.2.mono (Icc_subset_Icc le_rfl hle)⟩,
    fun a ha b hb => h.2.2.2 a ⟨ha.1, ha.2.trans hle⟩ b ⟨hb.1, hb.2.trans hle⟩⟩

theorem piece (h : S20UnitGeodesic E J ℓ) {c e : ℝ} (hc : 0 ≤ c) (hce : c < e) (he : e ≤ ℓ) :
    S20GeodesicPiece E J c e := by
  refine ⟨hce, ⟨hce.le, h.2.2.1.2.mono (Icc_subset_Icc hc he)⟩,
    h.2.1.mono (Icc_subset_Icc hc he), h.injOn.mono (Icc_subset_Icc hc he), ?_, ?_⟩
  · rw [h.len hc hce.le he]
    exact ENNReal.ofReal_ne_top
  · intro a b ha hab hb
    rw [h.len (hc.trans ha) hab (hb.trans he),
      h.2.2.2 a ⟨hc.trans ha, hab.trans (hb.trans he)⟩ b ⟨hc.trans (ha.trans hab), hb.trans he⟩,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]

end S20UnitGeodesic

/-- Unit-speed geodesics from the named input `S18UnitSpeedGeodesicInput` (Prop. 12.7). -/
theorem s20_unitGeodesic_of_input {E : ExtMetric (Space d)} (hgeo : S18UnitSpeedGeodesicInput E)
    {x y : Space d} (hfin : E (x, y) < ∞) :
    ∃ J : ℝ → Space d, S20UnitGeodesic E J (E (x, y)).toReal ∧ J 0 = x ∧
      J (E (x, y)).toReal = y := by
  obtain ⟨J, h0, h1, hu⟩ := hgeo.2 x y hfin
  set ℓ := (E (x, y)).toReal with hℓ
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hlen : ∀ a b, 0 ≤ a → a ≤ b → b ≤ ℓ → E.len J a b = ENNReal.ofReal (b - a) := by
    intro a b ha hab hb
    have := hu ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
    rw [inter_eq_right.mpr (Icc_subset_Icc ha hb), NNReal.coe_one, one_mul] at this
    exact this
  have hle : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, E (J s, J t) ≤ ENNReal.ofReal |s - t| := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), ← hlen s t hs.1 hst ht.2]
      exact E.le_len J hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), E.comm, ← hlen t s ht.1 hts hs.2]
      exact E.le_len J hts
  have hLip : LipschitzOnWith 1 (E.pt ∘ J) (Icc 0 ℓ) := by
    intro s hs t ht
    change E (J s, J t) ≤ _
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact hle s hs t ht
  have hcurve : ContinuousOn (E.pt ∘ J) (Icc 0 ℓ) := hLip.continuousOn
  have hcont : ContinuousOn J (Icc 0 ℓ) := hgeo.1.comp_continuousOn hcurve
  have hfinE : E (x, y) = ENNReal.ofReal ℓ := (ENNReal.ofReal_toReal hfin.ne).symm
  refine ⟨J, ⟨hℓ0, hcont, ⟨hℓ0, hcurve⟩, fun s hs t ht => ?_⟩, h0, h1⟩
  apply le_antisymm (hle s hs t ht)
  -- the endpoint triangle inequality
  have key : ∀ a b, a ∈ Icc 0 ℓ → b ∈ Icc 0 ℓ → a ≤ b →
      ENNReal.ofReal (b - a) ≤ E (J a, J b) := by
    intro a b ha hb hab
    have htri := (E.triangle (J 0) (J a) (J ℓ)).trans
      (add_le_add le_rfl (E.triangle (J a) (J b) (J ℓ)))
    rw [h0, h1, hfinE] at htri
    have e1 : E (x, J a) ≤ ENNReal.ofReal a := by
      have := hle 0 ⟨le_rfl, hℓ0⟩ a ha
      rwa [h0, zero_sub, abs_neg, abs_of_nonneg ha.1] at this
    have e2 : E (J b, y) ≤ ENNReal.ofReal (ℓ - b) := by
      have := hle b hb ℓ ⟨hℓ0, le_rfl⟩
      rwa [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb.2)] at this
    have hfab : E (J a, J b) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle a ha b hb)
    have htri' : ENNReal.ofReal ℓ ≤ ENNReal.ofReal a + (E (J a, J b) + ENNReal.ofReal (ℓ - b)) :=
      htri.trans (add_le_add e1 (add_le_add le_rfl e2))
    have := ENNReal.toReal_mono (by finiteness) htri'
    rw [ENNReal.toReal_ofReal hℓ0, ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),
      ENNReal.toReal_add hfab ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha.1,
      ENNReal.toReal_ofReal (by linarith [hb.2])] at this
    rw [← ENNReal.ofReal_toReal hfab]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact key s t hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts), E.comm]
    exact key t s ht hs hts

/-- A short geodesic stub at a nonsingular point, inside a prescribed ball. -/
theorem s20_exists_stub {E : ExtMetric (Space d)} (hgeo : S18UnitSpeedGeodesicInput E)
    {q : Space d} (hq : E.Nonsingular q) {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) :
    ∃ (J : ℝ → Space d) (η : ℝ), 0 < η ∧ η < g ∧ S20UnitGeodesic E J η ∧ J 0 = q ∧
      MapsTo J (Icc 0 η) (ball q ρ) := by
  obtain ⟨y, hyq, hfin⟩ := hq
  obtain ⟨J, hJ, h0, -⟩ := s20_unitGeodesic_of_input hgeo hfin
  set ℓ := (E (q, y)).toReal
  have hℓ : 0 < ℓ := by
    apply ENNReal.toReal_pos _ hfin.ne
    intro h
    exact hyq ((E.eq_zero_iff _ _).mp h).symm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hJ.2.1 0 ⟨le_rfl, hℓ.le⟩ ρ hρ
  set η := min (δ / 2) (min (g / 2) ℓ)
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min (half_pos hg) hℓ)
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ g / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ℓ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨J, η, hη, by linarith, hJ.mono hη.le hη3, h0, fun s hs => ?_⟩
  have := hball s ⟨hs.1, hs.2.trans hη3⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2])
  rw [h0] at this
  exact this

/-- The local exit barrier for short geodesics from a compact set. -/
theorem s20_geodesic_barrier {E : ExtMetric (Space d)}
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p) {K : Set (Space d)}
    (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b > 0, ∀ x ∈ K, ∀ (J : ℝ → Space d) (ℓ : ℝ), S20UnitGeodesic E J ℓ → J 0 = x → ℓ < b →
      MapsTo J (Icc 0 ℓ) (ball x ρ) := by
  have hK' : IsCompact (cthickening ρ K) := hK.cthickening
  let D' : LSCMetric (Space d) := ⟨E.dist, E.isExtMetric, hElsc⟩
  obtain ⟨b, hb, hctrl⟩ := D'.compact_metric_controls_ambient hK' (half_pos hρ)
  refine ⟨b, hb, fun x hx J ℓ hJ hJ0 hℓ s hs => ?_⟩
  rw [mem_ball]
  by_contra hfar
  push Not at hfar
  have hcont : ContinuousOn (fun r => dist (J r) x) (Icc 0 s) :=
    (continuous_id.dist (continuous_const (y := x))).comp_continuousOn
      (hJ.2.1.mono (Icc_subset_Icc le_rfl hs.2))
  have hivt := intermediate_value_Icc hs.1 hcont
  have hmem : ρ / 2 ∈ Icc (dist (J 0) x) (dist (J s) x) := by
    rw [hJ0, dist_self]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hr2⟩ := hivt hmem
  have hrK : J r ∈ cthickening ρ K :=
    Metric.mem_cthickening_of_dist_le _ x ρ K hx (by simp only at hr2; rw [hr2]; linarith)
  have hxK : x ∈ cthickening ρ K := self_subset_cthickening K hx
  have hE : D' (x, J r) < ENNReal.ofReal b := by
    change E (x, J r) < _
    rw [← hJ0, hJ.2.2.2 0 ⟨le_rfl, hJ.1⟩ r ⟨hr.1, hr.2.trans hs.2⟩, zero_sub, abs_neg,
      abs_of_nonneg hr.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr (by linarith [hr.2, hs.2])
  have := hctrl x hxK (J r) hrK hE
  simp only at hr2
  rw [dist_comm, hr2] at this
  linarith

/-- A set covered by finitely many unit-speed canonical geodesics. -/
def S20GeoCovered (E : ExtMetric (Space d)) (S : Set (Space d)) : Prop :=
  ∃ (N : ℕ) (J : ℕ → ℝ → Space d) (ℓ : ℕ → ℝ), (∀ k, k < N → S20UnitGeodesic E (J k) (ℓ k)) ∧
    S ⊆ ⋃ k ∈ Finset.range N, J k '' Icc 0 (ℓ k)

namespace S20GeoCovered

variable {E : ExtMetric (Space d)}

theorem mono {S S' : Set (Space d)} (h : S20GeoCovered E S') (hS : S ⊆ S') :
    S20GeoCovered E S := by
  obtain ⟨N, J, ℓ, hJ, hcov⟩ := h
  exact ⟨N, J, ℓ, hJ, hS.trans hcov⟩

theorem union {S S' : Set (Space d)} (h : S20GeoCovered E S) (h' : S20GeoCovered E S') :
    S20GeoCovered E (S ∪ S') := by
  classical
  obtain ⟨N, J, ℓ, hJ, hcov⟩ := h
  obtain ⟨N', J', ℓ', hJ', hcov'⟩ := h'
  refine ⟨N + N', fun k => if k < N then J k else J' (k - N),
    fun k => if k < N then ℓ k else ℓ' (k - N), fun k hk => ?_, ?_⟩
  · by_cases hkN : k < N
    · simp only [hkN, ↓reduceIte]
      exact hJ k hkN
    · simp only [hkN, ↓reduceIte]
      exact hJ' (k - N) (by omega)
  · rintro x (hx | hx)
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hcov hx)
      have hkN := Finset.mem_range.mp hk
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [hkN, ↓reduceIte]
      exact hxk
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hcov' hx)
      have hkN := Finset.mem_range.mp hk
      refine mem_iUnion₂.mpr ⟨k + N, Finset.mem_range.mpr (by omega), ?_⟩
      have : ¬ (k + N < N) := by omega
      simp only [this, ↓reduceIte, Nat.add_sub_cancel]
      exact hxk

theorem of_unitGeodesic {J : ℝ → Space d} {ℓ : ℝ} (hJ : S20UnitGeodesic E J ℓ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ ℓ) : S20GeoCovered E (J '' Icc a b) :=
  ⟨1, fun _ => J, fun _ => ℓ, fun _ _ => hJ, fun x hx => mem_iUnion₂.mpr ⟨0,
    Finset.mem_range.mpr one_pos, image_mono (Icc_subset_Icc ha hb) hx⟩⟩

theorem empty : S20GeoCovered E (∅ : Set (Space d)) :=
  ⟨0, fun _ _ => 0, fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), empty_subset _⟩

end S20GeoCovered

/-- **Geodesic chains.** A finite path in an open set is replaced by a chain of short
canonical geodesics in the same open set, with the same endpoints. -/
theorem s20_geodesic_chain {E : ExtMetric (Space d)} (hgeo : S18UnitSpeedGeodesicInput E)
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p)
    {G : Set (Space d)} (hG : IsOpen G) {P : ℝ → Space d} (hP : E.IsCurve P 0 1)
    (hPc : ContinuousOn P (Icc 0 1)) (hPfin : E.len P 0 1 ≠ ∞) (hPG : MapsTo P (Icc 0 1) G) :
    ∃ P' : ℝ → Space d, E.IsCurve P' 0 1 ∧ ContinuousOn P' (Icc 0 1) ∧ E.len P' 0 1 ≠ ∞ ∧
      P' 0 = P 0 ∧ P' 1 = P 1 ∧ MapsTo P' (Icc 0 1) G ∧ S20GeoCovered E (P' '' Icc 0 1) := by
  classical
  set K := P '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hPc
  obtain ⟨ρ, hρ, hρG⟩ := hK.exists_thickening_subset_open hG (by
    rintro _ ⟨t, ht, rfl⟩
    exact hPG ht)
  obtain ⟨b, hb, hbar⟩ := s20_geodesic_barrier hElsc hK hρ
  obtain ⟨Λ, hΛ, -, hΛc, -⟩ := s20_exists_lengthFun E hP hPfin
  obtain ⟨δ, hδ, hΛu⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ →
      |Λ s - Λ t| < b := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hΛc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, h⟩ := huc b hb
    refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
    have := h s hs t ht (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  set N : ℕ := ⌈1 / δ⌉₊ + 1 with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h1N : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR]
    have h1 := Nat.le_ceil (1 / δ)
    have h2 : 1 / δ < N := by
      rw [hN]
      push_cast
      linarith
    rw [div_lt_iff₀ hδ] at h2
    linarith
  set t : ℕ → ℝ := fun k => k / N with ht
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t N = 1 := by simp only [t]; exact div_self hNR.ne'
  have htmono : Monotone t := fun i j hij => by
    simp only [t]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNR.le
  have htlt : ∀ k, t k < t (k + 1) := fun k => by
    simp only [t]
    push_cast
    exact div_lt_div_of_pos_right (by linarith) hNR
  have htmem : ∀ k, k ≤ N → t k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨ht0 ▸ htmono (Nat.zero_le k), htN ▸ htmono hk⟩
  -- geodesics between consecutive points
  have hpiece : ∀ k : ℕ, ∃ (J : ℝ → Space d) (ℓ : ℝ), k < N →
      S20UnitGeodesic E J ℓ ∧ J 0 = P (t k) ∧ J ℓ = P (t (k + 1)) ∧ ℓ < b := by
    intro k
    by_cases hk : k < N
    swap
    · exact ⟨fun _ => 0, 0, fun h => absurd h hk⟩
    have hlenk := hΛ (t k) (t (k + 1)) (htmem k hk.le).1 (htlt k).le (htmem (k + 1) hk).2
    have hstep : Λ (t (k + 1)) - Λ (t k) < b := by
      have := hΛu (t (k + 1)) (htmem (k + 1) hk) (t k) (htmem k hk.le) (by
        simp only [t]
        rw [show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N by push_cast; ring,
          abs_of_pos (by positivity)]
        exact h1N)
      exact lt_of_le_of_lt (le_abs_self _) this
    have hEk : E (P (t k), P (t (k + 1))) < ENNReal.ofReal b :=
      lt_of_le_of_lt ((E.le_len P (htlt k).le).trans hlenk.le)
        ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hstep)
    obtain ⟨J, hJ, hJ0, hJ1⟩ := s20_unitGeodesic_of_input hgeo (hEk.trans ENNReal.ofReal_lt_top)
    refine ⟨J, _, fun _ => ⟨hJ, hJ0, hJ1, ?_⟩⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEk.le
    rw [ENNReal.toReal_ofReal hb.le] at this
    rcases lt_or_eq_of_le this with h | h
    · exact h
    · exfalso
      have h' : E (P (t k), P (t (k + 1))) = ENNReal.ofReal b := by
        rw [← h, ENNReal.ofReal_toReal (hEk.trans ENNReal.ofReal_lt_top).ne]
      exact (lt_irrefl _ (h' ▸ hEk))
  choose J ℓ hJ using hpiece
  have hJg : ∀ k, k < N → S20UnitGeodesic E (J k) (ℓ k) := fun k hk => (hJ k hk).1
  have hJ0 : ∀ k, k < N → J k 0 = P (t k) := fun k hk => (hJ k hk).2.1
  have hJ1 : ∀ k, k < N → J k (ℓ k) = P (t (k + 1)) := fun k hk => (hJ k hk).2.2.1
  have hJb : ∀ k, k < N → ℓ k < b := fun k hk => (hJ k hk).2.2.2
  have hJG : ∀ k, k < N → MapsTo (J k) (Icc 0 (ℓ k)) G := by
    intro k hk s hs
    have hb' := hbar _ ⟨t k, htmem k hk.le, rfl⟩ (J k) (ℓ k) (hJg k hk) (hJ0 k hk) (hJb k hk) hs
    exact hρG (Metric.mem_thickening_iff.mpr ⟨P (t k), ⟨t k, htmem k hk.le, rfl⟩, hb'⟩)
  -- the reparametrized pieces
  set R : ℕ → ℝ → Space d := fun k σ => J k (ℓ k * σ) with hR
  have hmaps : ∀ k, k < N → MapsTo (fun σ : ℝ => ℓ k * σ) (Icc 0 1) (Icc 0 (ℓ k)) :=
    fun k hk σ hσ => ⟨mul_nonneg (hJg k hk).1 hσ.1, mul_le_of_le_one_right (hJg k hk).1 hσ.2⟩
  have hRc : ∀ k, k < N → ContinuousOn (R k) (Icc 0 1) := fun k hk =>
    (hJg k hk).2.1.comp (continuous_const.mul continuous_id).continuousOn (hmaps k hk)
  have hRcE : ∀ k, k < N → ContinuousOn (E.pt ∘ R k) (Icc 0 1) := fun k hk =>
    (hJg k hk).2.2.1.2.comp (continuous_const.mul continuous_id).continuousOn (hmaps k hk)
  have hR0 : ∀ k, k < N → R k 0 = P (t k) := fun k hk => by simp [R, hJ0 k hk]
  have hR1 : ∀ k, k < N → R k 1 = P (t (k + 1)) := fun k hk => by simp [R, hJ1 k hk]
  have hord : ∀ k, k < N → t k < t (k + 1) := fun k _ => htlt k
  have hsep : ∀ i j, i < j → j < N → t (i + 1) ≤ t j := fun i j hij _ => htmono hij
  set P' := s20Splice P N t (fun k => t (k + 1)) R with hP'
  -- every parameter lies in a closed window
  have hwin : ∀ x ∈ Icc (0 : ℝ) 1, ∃ k, k < N ∧ x ∈ Icc (t k) (t (k + 1)) := by
    intro x hx
    set k := Nat.findGreatest (fun i => t i ≤ x) N with hk
    have hk1 : t k ≤ x := Nat.findGreatest_spec (P := fun i => t i ≤ x) (Nat.zero_le N)
      (by simp only [ht0]; exact hx.1)
    have hkN : k ≤ N := Nat.findGreatest_le N
    rcases Nat.lt_or_ge k N with hkN' | hkN'
    · exact ⟨k, hkN', hk1, (lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun i => t i ≤ x)
        (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkN'))).le⟩
    · have hkeq : k = N := le_antisymm hkN hkN'
      have hx1 : 1 ≤ x := by
        have := hk1
        rw [hkeq, htN] at this
        exact this
      refine ⟨N - 1, by omega, ?_, ?_⟩
      · have := htmono (show N - 1 ≤ N by omega)
        rw [htN] at this
        linarith
      · rw [show N - 1 + 1 = N by omega, htN]
        exact hx.2
  have hP'win : ∀ k, k < N → ∀ x ∈ Icc (t k) (t (k + 1)),
      P' x = R k (s20aff (t k) (t (k + 1)) x) :=
    fun k hk x hx => s20Splice_Icc hord hsep hR0 hR1 hk hx
  have hP'img : ∀ x ∈ Icc (0 : ℝ) 1, ∃ k, k < N ∧ ∃ σ ∈ Icc 0 (ℓ k), P' x = J k σ := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hwin x hx
    exact ⟨k, hk, _, hmaps k hk (s20aff_mem_Icc (hord k hk) hxk), hP'win k hk x hxk⟩
  refine ⟨P', ⟨zero_le_one, ?_⟩, s20Splice_continuousOn hPc hRc hord hsep hR0 hR1, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hP', s20Splice_pt]
    exact s20Splice_continuousOn hP.2 hRcE hord hsep
      (fun k hk => by simp only [Function.comp, hR0 k hk])
      (fun k hk => by simp only [Function.comp, hR1 k hk])
  · -- finite length
    have hpiece_len : ∀ k, k < N → E.len P' (t k) (t (k + 1)) ≠ ∞ := by
      intro k hk
      rw [s20Splice_len_window E hord hsep hR0 hR1 hk le_rfl (htlt k).le le_rfl, s20aff_left,
        s20aff_right (htlt k)]
      have : E.len (R k) 0 1 = E.len (J k) (ℓ k * 0) (ℓ k * 1) :=
        curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ J k) zero_le_one
          (continuous_const.mul continuous_id).continuousOn
          (fun s _ u _ hsu => mul_le_mul_of_nonneg_left hsu (hJg k hk).1)
      rw [this, mul_zero, mul_one, (hJg k hk).len le_rfl (hJg k hk).1 le_rfl]
      exact ENNReal.ofReal_ne_top
    have hfin_p : ∀ m, m ≤ N → E.len P' 0 (t m) ≠ ∞ := by
      intro m
      induction m with
      | zero => intro _; rw [ht0, E.len_self]; exact ENNReal.zero_ne_top
      | succ m ih =>
        intro hm
        rw [← ht0, ← E.len_add P' (htmono (Nat.zero_le m)) (htlt m).le, ht0]
        exact ENNReal.add_ne_top.mpr ⟨ih (Nat.le_of_succ_le hm),
          hpiece_len m (Nat.lt_of_succ_le hm)⟩
    exact htN ▸ hfin_p N le_rfl
  · exact s20Splice_out (s20_endpoint_out hord hsep hNpos (Or.inl ht0.symm))
  · have hN1 : N - 1 < N := by omega
    have e1 : N - 1 + 1 = N := by omega
    exact s20Splice_out (s20_endpoint_out hord hsep hN1 (Or.inr (by rw [e1, htN])))
  · intro x hx
    obtain ⟨k, hk, σ, hσ, hx'⟩ := hP'img x hx
    rw [hx']
    exact hJG k hk hσ
  · refine ⟨N, J, ℓ, hJg, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, σ, hσ, hx'⟩ := hP'img x hx
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, σ, hσ, hx'.symm⟩

/-- Finitely many closed sets covering a nondegenerate interval: one of them contains a
nondegenerate subinterval (finite Baire argument). -/
theorem s20_closed_cover_interval (A : ℕ → Set ℝ) (hA : ∀ k, IsClosed (A k)) :
    ∀ N : ℕ, ∀ a b : ℝ, a < b → Icc a b ⊆ ⋃ k ∈ Finset.range N, A k →
      ∃ k, k < N ∧ ∃ c e, a ≤ c ∧ c < e ∧ e ≤ b ∧ Icc c e ⊆ A k := by
  intro N
  induction N with
  | zero =>
    intro a b hab hcov
    obtain ⟨k, hk, -⟩ := mem_iUnion₂.mp (hcov ⟨le_rfl, hab.le⟩)
    simp at hk
  | succ N ih =>
    intro a b hab hcov
    by_cases hin : ∃ c e, a ≤ c ∧ c < e ∧ e ≤ b ∧ Icc c e ⊆ A N
    · obtain ⟨c, e, h1, h2, h3, h4⟩ := hin
      exact ⟨N, Nat.lt_succ_self N, c, e, h1, h2, h3, h4⟩
    push Not at hin
    have hy : ∃ y ∈ Ioo a b, y ∉ A N := by
      by_contra hcon
      push Not at hcon
      have := hin ((2 * a + b) / 3) ((a + 2 * b) / 3) (by linarith) (by linarith) (by linarith)
      apply this
      intro z hz
      exact hcon z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨y, hy, hyA⟩ := hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hA N).isOpen_compl y hyA
    set r' := min (r / 2) (min ((y - a) / 2) ((b - y) / 2))
    have hr' : 0 < r' := lt_min (half_pos hr) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
    have h1 : r' ≤ r / 2 := min_le_left _ _
    have h2 : r' ≤ (y - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : r' ≤ (b - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨k, hk, c, e, hc, hce, he, hsub⟩ := ih (y - r') (y + r') (by linarith) (by
      intro z hz
      have hzA : z ∉ A N := fun hzA => hball (by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2]) hzA
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hcov (show z ∈ Icc a b from
        ⟨by linarith [hz.1], by linarith [hz.2]⟩))
      have hjN : j ≠ N := fun h => hzA (h ▸ hzj)
      have hj' : j < N := by
        have := Finset.mem_range.mp hj
        omega
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj', hzj⟩)
    exact ⟨k, Nat.lt_succ_of_lt hk, c, e, by linarith, hce, by linarith, hsub⟩

/-- **Geodesic density.** A simple finite arc whose image is covered by finitely many
canonical geodesics contains a geodesic piece in every nondegenerate parameter interval. -/
theorem s20_geodesicDense_of_covered {E : ExtMetric (Space d)} {α : ℝ → Space d} {L : ℝ}
    (hαc : ContinuousOn α (Icc 0 L)) (hαi : InjOn α (Icc 0 L)) (hα : E.IsCurve α 0 L)
    (hfin : E.len α 0 L ≠ ∞) (hcov : S20GeoCovered E (α '' Icc 0 L)) :
    ∀ a b, 0 ≤ a → a < b → b ≤ L → ∃ c e, a ≤ c ∧ e ≤ b ∧ S20GeodesicPiece E α c e := by
  classical
  intro a b ha hab hb
  obtain ⟨N, J, ℓ, hJ, hcovJ⟩ := hcov
  set A : ℕ → Set ℝ := fun k => Icc a b ∩ α ⁻¹' closure (J k '' Icc 0 (ℓ k)) with hAdef
  have hAc : ∀ k, IsClosed (A k) := fun k =>
    (hαc.mono (Icc_subset_Icc ha hb)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  obtain ⟨k, hk, c, e, hac, hce, heb, hsub⟩ := s20_closed_cover_interval A hAc N a b hab (by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := mem_iUnion₂.mp (hcovJ ⟨s, ⟨ha.trans hs.1, hs.2.trans hb⟩, rfl⟩)
    exact mem_iUnion₂.mpr ⟨j, hj, hs, subset_closure hsj⟩)
  have hJk := hJ k hk
  have hclosed : IsClosed (J k '' Icc 0 (ℓ k)) :=
    (isCompact_Icc.image_of_continuousOn hJk.2.1).isClosed
  have hce' : Icc c e ⊆ Icc 0 L := Icc_subset_Icc (ha.trans hac) (heb.trans hb)
  have hmemJ : ∀ s ∈ Icc c e, ∃ σ ∈ Icc 0 (ℓ k), J k σ = α s := by
    intro s hs
    have := (hsub hs).2
    rw [mem_preimage, hclosed.closure_eq] at this
    exact this
  set φ : ℝ → ℝ := fun s => if h : ∃ σ ∈ Icc 0 (ℓ k), J k σ = α s then h.choose else 0 with hφdef
  have hφ : ∀ s ∈ Icc c e, φ s ∈ Icc 0 (ℓ k) ∧ J k (φ s) = α s := by
    intro s hs
    have h := hmemJ s hs
    simp only [φ, dif_pos h]
    exact h.choose_spec
  have hφc : ContinuousOn φ (Icc c e) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨θ, hθ, hinv⟩ := s20_inverse_near hJk.2.1 hJk.injOn (hφ s hs).1 hε
    have hαcs : ContinuousWithinAt α (Icc c e) s := (hαc.mono hce') s hs
    obtain ⟨δ, hδ, hαδ⟩ := Metric.continuousWithinAt_iff.mp hαcs θ hθ
    refine ⟨δ, hδ, fun {s'} hs' hd => ?_⟩
    have h1 := hαδ hs' hd
    rw [← (hφ s' hs').2, ← (hφ s hs).2] at h1
    rw [Real.dist_eq]
    exact hinv _ (hφ s' hs').1 h1
  have hφi : InjOn φ (Icc c e) := by
    intro s hs t ht hst
    apply hαi (hce' hs) (hce' ht)
    rw [← (hφ s hs).2, ← (hφ t ht).2, hst]
  have hgeoeq : ∀ a' b', c ≤ a' → a' ≤ b' → b' ≤ e → E.len α a' b' = E (α a', α b') := by
    intro a' b' ha' hab' hb'
    have hsubI : Icc a' b' ⊆ Icc c e := Icc_subset_Icc ha' hb'
    have hcongr : E.len α a' b' = curveLength ((E.pt ∘ J k) ∘ φ) a' b' := by
      change curveLength (E.pt ∘ α) a' b' = _
      exact curveLength_congr fun s hs => by
        simp only [Function.comp]
        rw [(hφ s (hsubI hs)).2]
    have h1 := hφ a' ⟨ha', hab'.trans hb'⟩
    have h2 := hφ b' ⟨ha'.trans hab', hb'⟩
    rw [← h1.2, ← h2.2, hJk.2.2.2 _ h1.1 _ h2.1]
    rcases hφc.strictMonoOn_of_injOn_Icc' hce.le hφi with hmono | hanti
    · have hle : φ a' ≤ φ b' := hmono.monotoneOn ⟨ha', hab'.trans hb'⟩ ⟨ha'.trans hab', hb'⟩ hab'
      rw [hcongr, curveLength_comp_of_continuousOn_monotoneOn _ hab' (hφc.mono hsubI)
        (hmono.monotoneOn.mono hsubI)]
      change E.len (J k) (φ a') (φ b') = _
      rw [hJk.len h1.1.1 hle h2.1.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hle : φ b' ≤ φ a' := hanti.antitoneOn ⟨ha', hab'.trans hb'⟩ ⟨ha'.trans hab', hb'⟩ hab'
      rw [hcongr, curveLength_comp_of_continuousOn_antitoneOn _ hab' (hφc.mono hsubI)
        (hanti.antitoneOn.mono hsubI)]
      change E.len (J k) (φ b') (φ a') = _
      rw [hJk.len h2.1.1 hle h1.1.2, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact ⟨c, e, hac, heb, hce, ⟨hce.le, hα.2.mono hce'⟩, hαc.mono hce', hαi.mono hce',
    ne_top_of_le_ne_top hfin (curveLength_mono _ (ha.trans hac) (heb.trans hb)), hgeoeq⟩

end PositiveQMetric
