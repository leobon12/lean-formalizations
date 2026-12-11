import PositiveQMetric.S08.PathAttachGeodesic
import PositiveQMetric.S15.BridgedShellDensity
import HigherDimLQGMetric.Metric.Reparam
import PositiveQMetric.Interfaces.I15Dilation

/-!
# T08-GA (1/2): attachment of two-sided geodesic contacts — the deterministic part

The paper's polynomial-menu paragraph (text 4235–4242): "At accuracy `δs`, choose successful
annuli with radii a fixed power of `δ` and attach each eligible contact to a rational core vertex.
Occupation bounds make the retained terminal piece and connector cost at most `δs`."

* `S08GAVertexAttach`: every crossing arm of a shell attaches, inside the constraint, to one
  point `v` at cost `≤ C·(arm length)` (Proposition 11.2's attachment event, retained in the
  limit as Lemma 12.9 retains its connector event);
* `S08GAVertexShell A C R z j`: Lemma 12.9's all-arm shell `cbox z (2·64^j) ⊂ obox z (32·64^j)`
  in the constraint `K_{0,R}` (exactly `S15.zShell`'s test, at radius `R`) **together with** a
  vertex `R·w`, `w` dyadic of resolution `≥ 64^{j-1}/R`, at cubical distance `∈ [3·64^j, 8·64^j]`
  from `z`, to which every crossing arm attaches;
* `t08ga_unitSpeed_parent`: a geodesic contact lies on a unit-speed constrained geodesic in time
  form (the length parametrization `lengthParam` of its parent);
* **`t08ga_access`** (deterministic): if, at window `M ≥ 4`, every point of the constraint sees
  vertex shells at no fewer than half of the `M` scales `64^{top-i}` (`s08gaWin`), then every
  geodesic contact `x` of the band `R ≤ ρ ≤ 2R` (parent of length `≤ L`) is joined inside
  `K_{0,R}` to a menu vertex `R·w`, `w ∈ s08gaMenu d M`, at cost
  `≤ (1+C)(C/(1+C))^{M/2-2} L`: the good shells above the deepest one contract the parent's visit
  span (Lemma 13.13's mechanism, `S15.constrained_nested_span_bound`), and the deepest one
  attaches the retained terminal arm to its vertex.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-! ### Vertex shells and menus -/

/-- **Vertex attachment**: `v ∈ K`, and every finite crossing arm of `hole ⊂ outer` inside `K`
(oriented from the hole) has a point joined to `v` by a curve in `K` of length
`≤ C·(arm length)`. -/
def S08GAVertexAttach (A : ExtMetric (Space d)) (hole outer K : Set (Space d)) (v : Space d)
    (C : ℝ) : Prop :=
  v ∈ K ∧ ∀ (P : ℝ → Space d) (a b : ℝ), A.IsCurve P a b → ContinuousOn P (Icc a b) →
    A.len P a b < ∞ → MapsTo P (Icc a b) K → P a ∈ hole → P b ∉ outer →
    ∃ t ∈ Icc a b, ∃ (γ : ℝ → Space d) (e f : ℝ), A.IsCurve γ e f ∧ MapsTo γ (Icc e f) K ∧
      γ e = P t ∧ γ f = v ∧ A.len γ e f ≤ ENNReal.ofReal C * A.len P a b

/-- Dyadic points of level `k` in the cube `[-8, 8]^d`. -/
def s08gaDyadicBox (d k : ℕ) : Finset (Fin d → ℚ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(8 * 2 ^ k : ℤ)) (8 * 2 ^ k)).image
    fun n i => ((n i : ℚ) / 2 ^ k)

/-- The menu at window `M`: dyadic points of the levels `k < 12M + 18`. -/
def s08gaMenu (d M : ℕ) : Finset (Fin d → ℚ) :=
  (Finset.range (12 * M + 18)).biUnion fun k => s08gaDyadicBox d k

/-- Middle centres and small scales at radius `R` (`S15.shellSite` at radius `R`). -/
def s08gaSite (R : ℝ) (z : Space d) (j : ℤ) : Prop :=
  3 * R / 4 ≤ cubicalRadius (z - 0) ∧ cubicalRadius (z - 0) ≤ 3 * R ∧ (64 : ℝ) ^ j ≤ R / 128

/-- **The vertex shell** about `z` at scale `64^j`, radius `R`: Lemma 12.9's all-arm success
(`S15.zShell`'s test, constraint `K_{0,R}`) and a dyadic vertex `R·w` near `z` to which every
crossing arm attaches (Proposition 11.2's attachment event). -/
def S08GAVertexShell (A : ExtMetric (Space d)) (C R : ℝ) (z : Space d) (j : ℤ) : Prop :=
  S15.AllArmAnnulus A (HigherDimLFPP.DGZ.cbox z (2 * (64 : ℝ) ^ j))
      (HigherDimLFPP.DGZ.obox z (32 * (64 : ℝ) ^ j)) univ (cappedConstraint (0 : Space d) R) C ∧
    ∃ k : ℕ, (64 : ℝ) ^ (j - 1) ≤ R / 2 ^ k ∧ ∃ w ∈ s08gaDyadicBox d k,
      3 * (64 : ℝ) ^ j ≤ cubicalRadius (R • HigherDimLFPP.ratPt w - z) ∧
      cubicalRadius (R • HigherDimLFPP.ratPt w - z) ≤ 8 * (64 : ℝ) ^ j ∧
      S08GAVertexAttach A (HigherDimLFPP.DGZ.cbox z (2 * (64 : ℝ) ^ j))
        (HigherDimLFPP.DGZ.obox z (32 * (64 : ℝ) ^ j)) (cappedConstraint (0 : Space d) R)
        (R • HigherDimLFPP.ratPt w) C

/-- The top level of the window at radius `R`, size `M`. -/
def s08gaTop (R : ℝ) (M : ℕ) : ℤ := Int.log 64 R - M - 2

/-- The window of `M` consecutive levels `top, top - 1, …, top - M + 1`. -/
def s08gaWin (R : ℝ) (M : ℕ) : Set ℤ :=
  (((Finset.range M).image fun i : ℕ => s08gaTop R M - (i : ℤ)) : Finset ℤ)

theorem t08ga_zpow_log_le {R : ℝ} (hR : 0 < R) : (64 : ℝ) ^ Int.log 64 R ≤ R := by
  have h := Int.zpow_log_le_self (b := 64) (by norm_num) hR
  exact_mod_cast h

theorem t08ga_lt_zpow_log {R : ℝ} : R < (64 : ℝ) ^ (Int.log 64 R + 1) := by
  have h := Int.lt_zpow_succ_log_self (b := 64) (by norm_num) R
  exact_mod_cast h

/-- Every window scale is at most `R / 4096`. -/
theorem t08ga_scale_le {R : ℝ} (hR : 0 < R) (M i : ℕ) :
    (64 : ℝ) ^ (s08gaTop R M - (i : ℤ)) ≤ R / 4096 := by
  have h1 : (64 : ℝ) ^ (s08gaTop R M - (i : ℤ)) ≤ (64 : ℝ) ^ (Int.log 64 R - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by unfold s08gaTop; omega)
  have h2 : (64 : ℝ) ^ (Int.log 64 R - 2) = (64 : ℝ) ^ Int.log 64 R / 4096 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [h2] at h1
  have h3 := t08ga_zpow_log_le hR
  linarith

/-! ### Unit-speed parents -/

/-- **A geodesic contact lies on a unit-speed constrained geodesic in time form**: the length
parametrization of its parent. -/
theorem t08ga_unitSpeed_parent {A : ExtMetric (Space d)} (hval : Continuous A.val) {R L : ℝ}
    {x : Space d} (hx : S08GeodesicContact A R L x) :
    ∃ (Q : ℝ → Space d) (ℓ w : ℝ), 0 ≤ ℓ ∧ ENNReal.ofReal ℓ ≤ ENNReal.ofReal L ∧
      w ∈ Icc 0 ℓ ∧ Q w = x ∧ A.IsCurve Q 0 ℓ ∧ ContinuousOn Q (Icc 0 ℓ) ∧
      MapsTo Q (Icc 0 ℓ) (cappedConstraint (0 : Space d) R) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ ℓ → A.len Q u v = ENNReal.ofReal (v - u)) ∧
      S15.ConstrainedTimeGeodesic A (cappedConstraint (0 : Space d) R) Q ℓ ∧
      cubicalRadius (Q 0 - 0) = R / 2 ∧ cubicalRadius (Q ℓ - 0) = 3 * R := by
  obtain ⟨a, b, P, hab, hgeo, -, hlen, hPa, hPb, t, ht, hPt⟩ := hx
  set f : ℝ → A.Space := A.pt ∘ fun s => (P s : Space d) with hfdef
  have hfc : ContinuousOn f (Icc a b) := hgeo.1.2
  have hlenf : curveLength f a b = A.len (fun s => (P s : Space d)) a b := rfl
  have hLfin : curveLength f a b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlenf ▸ hlen)
  have hS : MapsTo f (Icc a b) (A.val ⁻¹' (cappedConstraint (0 : Space d) R)) := fun s _ => (P s).2
  obtain ⟨hunit, hgc, hg0, hgℓ, hgS⟩ := HigherDimLQGMetric.lengthParam_props hab hfc hLfin hS
  set g := lengthParam f a b with hgdef
  set ℓ := (curveLength f a b).toReal with hℓdef
  set Q : ℝ → Space d := fun u => A.val (g u) with hQdef
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hunitQ : HasUnitSpeedOn (A.pt ∘ Q) (Icc 0 ℓ) := hunit
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ ℓ → A.len Q u v = ENNReal.ofReal (v - u) :=
    fun u v hu huv hv => S15.len_eq_of_hasUnitSpeedOn hunitQ hu huv hv
  have hQc : ContinuousOn Q (Icc 0 ℓ) := hval.comp_continuousOn hgc
  have hcurve : A.IsCurve Q 0 ℓ := ⟨hℓ0, hgc⟩
  have hQK : MapsTo Q (Icc 0 ℓ) (cappedConstraint (0 : Space d) R) := fun u hu => hgS hu
  have hQ0 : Q 0 = (P a : Space d) := congrArg A.val hg0
  have hQℓ : Q ℓ = (P b : Space d) := congrArg A.val hgℓ
  set w := variationOnFromTo f (Icc a b) a t with hwdef
  have hwI : w ∈ Icc 0 ℓ := by
    rw [← variationOnFromTo_image_Icc hab hfc hLfin]
    exact mem_image_of_mem _ ht
  have hQw : Q w = x := by
    have h := lengthParam_variationOnFromTo hLfin ht
    show A.val (g w) = x
    rw [hgdef, hwdef, h]
    exact hPt
  have hℓL : ENNReal.ofReal ℓ ≤ ENNReal.ofReal L := by
    rw [hℓdef, ENNReal.ofReal_toReal hLfin]; exact hlenf ▸ hlen
  -- the time-geodesic property
  have hlenℓ : A.len Q 0 ℓ = ENNReal.ofReal ℓ := by rw [hspd 0 ℓ le_rfl hℓ0 le_rfl, sub_zero]
  have hgeoQ : ENNReal.ofReal ℓ = A.internal (cappedConstraint (0 : Space d) R) (⟨Q 0, hQK ⟨le_rfl, hℓ0⟩⟩, ⟨Q ℓ, hQK ⟨hℓ0, le_rfl⟩⟩) := by
    have h2 : A.len (fun s => (P s : Space d)) a b = A.internal (cappedConstraint (0 : Space d) R) (P a, P b) := hgeo.2
    have e1 : (⟨Q 0, hQK ⟨le_rfl, hℓ0⟩⟩ : (cappedConstraint (0 : Space d) R)) = P a := Subtype.ext hQ0
    have e2 : (⟨Q ℓ, hQK ⟨hℓ0, le_rfl⟩⟩ : (cappedConstraint (0 : Space d) R)) = P b := Subtype.ext hQℓ
    rw [e1, e2, ← h2, ← hlenf, hℓdef, ENNReal.ofReal_toReal hLfin]
  have htime : S15.ConstrainedTimeGeodesic A (cappedConstraint (0 : Space d) R) Q ℓ := by
    intro u v hu huv hv γ e f' hγ hγK hγe hγf
    have hu' : u ∈ Icc 0 ℓ := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Icc 0 ℓ := ⟨hu.trans huv, hv⟩
    have h1 : A.internal (cappedConstraint (0 : Space d) R) (⟨Q 0, hQK ⟨le_rfl, hℓ0⟩⟩, ⟨Q u, hQK hu'⟩) ≤ ENNReal.ofReal u := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) (P := Q) (a := 0) (b := u)
        ⟨hu, hcurve.2.mono (Icc_subset_Icc le_rfl (huv.trans hv))⟩
        (hQK.mono_left (Icc_subset_Icc le_rfl (huv.trans hv)))
      rw [hspd 0 u le_rfl hu (huv.trans hv), sub_zero] at this
      exact this
    have h3 : A.internal (cappedConstraint (0 : Space d) R) (⟨Q v, hQK hv'⟩, ⟨Q ℓ, hQK ⟨hℓ0, le_rfl⟩⟩) ≤ ENNReal.ofReal (ℓ - v) := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) (P := Q) (a := v) (b := ℓ)
        ⟨hv, hcurve.2.mono (Icc_subset_Icc (hu.trans huv) le_rfl)⟩
        (hQK.mono_left (Icc_subset_Icc (hu.trans huv) le_rfl))
      rw [hspd v ℓ (hu.trans huv) hv le_rfl] at this
      exact this
    have h2 : A.internal (cappedConstraint (0 : Space d) R) (⟨Q u, hQK hu'⟩, ⟨Q v, hQK hv'⟩) ≤ A.len γ e f' := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) hγ hγK
      have e1 : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : (cappedConstraint (0 : Space d) R)) = ⟨Q u, hQK hu'⟩ := Subtype.ext hγe
      have e2 : (⟨γ f', hγK (right_mem_Icc.mpr hγ.1)⟩ : (cappedConstraint (0 : Space d) R)) = ⟨Q v, hQK hv'⟩ := Subtype.ext hγf
      rw [e1, e2] at this
      exact this
    have htri := (A.internal_triangle (cappedConstraint (0 : Space d) R) ⟨Q 0, hQK ⟨le_rfl, hℓ0⟩⟩ ⟨Q u, hQK hu'⟩
      ⟨Q ℓ, hQK ⟨hℓ0, le_rfl⟩⟩).trans (add_le_add le_rfl (A.internal_triangle (cappedConstraint (0 : Space d) R) ⟨Q u, hQK hu'⟩
        ⟨Q v, hQK hv'⟩ ⟨Q ℓ, hQK ⟨hℓ0, le_rfl⟩⟩))
    rw [← hgeoQ] at htri
    have hsplit : ENNReal.ofReal ℓ =
        ENNReal.ofReal u + (ENNReal.ofReal (v - u) + ENNReal.ofReal (ℓ - v)) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add hu (by linarith)]
      congr 1; ring
    have hbig : ENNReal.ofReal u + (ENNReal.ofReal (v - u) + ENNReal.ofReal (ℓ - v)) ≤
        ENNReal.ofReal u + (A.len γ e f' + ENNReal.ofReal (ℓ - v)) := by
      rw [← hsplit]
      exact htri.trans (add_le_add h1 (add_le_add h2 h3))
    have hb2 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hbig
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hb2
  refine ⟨Q, ℓ, w, hℓ0, hℓL, hwI, hQw, hcurve, hQc, hQK, hspd, htime, ?_, ?_⟩
  · rw [hQ0]; exact hPa
  · rw [hQℓ]; exact hPb

/-! ### The menu level of a window vertex -/

/-- A vertex of resolution `2^{-k} R ≥ 64^{top - i - 1}` (window level `i < M`) has `k < 12M + 18`. -/
theorem t08ga_level_lt {R : ℝ} (_hR : 0 < R) {M i k : ℕ} (hi : i < M)
    (hk : (64 : ℝ) ^ (s08gaTop R M - (i : ℤ) - 1) ≤ R / 2 ^ k) : k < 12 * M + 18 := by
  set n0 := Int.log 64 R with hn0
  have h1 : (64 : ℝ) ^ (n0 - 2 * (M : ℤ) - 2) ≤ (64 : ℝ) ^ (s08gaTop R M - (i : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by unfold s08gaTop; omega)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2 : (64 : ℝ) ^ (n0 - 2 * (M : ℤ) - 2) * 2 ^ k ≤ R := by
    have := h1.trans hk
    rwa [le_div_iff₀ h2k] at this
  have h3 : (64 : ℝ) ^ (n0 + 1) = (64 : ℝ) ^ (n0 - 2 * (M : ℤ) - 2) * 2 ^ (12 * M + 18) := by
    rw [show n0 + 1 = (n0 - 2 * (M : ℤ) - 2) + ((2 * M + 3 : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_natCast]
    congr 1
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]
    congr 1
    ring
  have h4 : R < (64 : ℝ) ^ (n0 + 1) := t08ga_lt_zpow_log
  have hX : (0 : ℝ) < (64 : ℝ) ^ (n0 - 2 * (M : ℤ) - 2) := zpow_pos (by norm_num) _
  have h5 : (2 : ℝ) ^ k < 2 ^ (12 * M + 18) := by
    have : (64 : ℝ) ^ (n0 - 2 * (M : ℤ) - 2) * 2 ^ k <
        (64 : ℝ) ^ (n0 - 2 * (M : ℤ) - 2) * 2 ^ (12 * M + 18) := by linarith
    exact lt_of_mul_lt_mul_left this hX.le
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h5

/-! ### The deterministic access lemma -/

open Classical in
/-- **Deterministic access** (the paper's polynomial-menu paragraph, text 4235–4242). If every point
of `K_{0,R}` sees vertex shells at no fewer than half of the `M ≥ 4` window scales, every geodesic
contact `x` of the band `R ≤ ρ(x) ≤ 2R`, on a parent of length `≤ L`, is joined inside `K_{0,R}`
to a menu vertex `R·w` within `R/8` of `x`, at cost `≤ (1+C)(C/(1+C))^{M/2-2} L`. -/
theorem t08ga_access {A : ExtMetric (Space d)} (hval : Continuous A.val) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 0 < R) {M : ℕ} (hM : 4 ≤ M)
    (hdens : ∀ x ∈ cappedConstraint (0 : Space d) R,
      M ≤ 2 * {j ∈ s08gaWin R M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite R z j → S08GAVertexShell A C R z j)}.ncard)
    {L : ℝ} {x : Space d} (hx1 : R ≤ cubicalRadius (x - 0)) (hx2 : cubicalRadius (x - 0) ≤ 2 * R)
    (hx : S08GeodesicContact A R L x) :
    ∃ w ∈ s08gaMenu d M, cubicalRadius (R • HigherDimLFPP.ratPt w - x) ≤ R / 8 ∧
      PointAccess A (cappedConstraint (0 : Space d) R) x (R • HigherDimLFPP.ratPt w)
        ((1 + C) * (C / (1 + C)) ^ (M / 2 - 2) * L) := by
  obtain ⟨Q, ℓ, w₀, hℓ0, hℓL, hw₀, hQw₀, hcurve, hQc, hQK, hspd, htime, hQ0, hQℓ⟩ :=
    t08ga_unitSpeed_parent hval hx
  have hxK : x ∈ cappedConstraint (0 : Space d) R := hQw₀ ▸ hQK hw₀
  set top := s08gaTop R M with htop
  set radius : ℕ → ℝ := fun i => (64 : ℝ) ^ (top - (i : ℤ)) with hraddef
  have hradpos : ∀ i, 0 < radius i := fun i => zpow_pos (by norm_num) _
  have hradle : ∀ i, radius i ≤ R / 4096 := fun i => t08ga_scale_le hR M i
  set good : ℕ → Bool := fun i => decide (∃ z : Space d, cubicalRadius (x - z) < radius i / 2 ∧
      S08GAVertexShell A C R z (top - (i : ℤ))) with hgooddef
  -- near centres are sites
  have hsite : ∀ (i : ℕ) (z : Space d), cubicalRadius (x - z) < radius i / 2 →
      s08gaSite R z (top - (i : ℤ)) := by
    intro i z hz
    have t1 := S15.cubicalRadius_sub_le x z 0
    have t2 := S15.cubicalRadius_sub_le z x 0
    have t3 := S15.cubicalRadius_sub_comm z x
    have t4 := hradle i
    have t5 : radius i = (64 : ℝ) ^ (top - (i : ℤ)) := rfl
    refine ⟨by linarith, by linarith, by rw [← t5]; linarith⟩
  -- the count of good levels
  set S := (Finset.range M).filter fun i => good i = true with hSdef
  have hcount : M ≤ 2 * S.card := by
    refine (hdens x hxK).trans (Nat.mul_le_mul_left 2 ?_)
    have hsub : {j ∈ s08gaWin R M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite R z j → S08GAVertexShell A C R z j)} ⊆
        ((S.image fun i : ℕ => top - (i : ℤ) : Finset ℤ) : Set ℤ) := by
      rintro j ⟨hjW, z, hz, hzV⟩
      simp only [s08gaWin, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_range] at hjW
      obtain ⟨i, hi, rfl⟩ := hjW
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, rfl⟩
      simp only [hgooddef, decide_eq_true_eq]
      exact ⟨z, hz, hzV (hsite i z hz)⟩
    calc _ ≤ ((S.image fun i : ℕ => top - (i : ℤ) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (S.image fun i : ℕ => top - (i : ℤ)).card := Set.ncard_coe_finset _
      _ ≤ S.card := Finset.card_image_le
  have hS2 : 2 ≤ S.card := by omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  set ks := S.max' hSne with hksdef
  have hksS : ks ∈ S := S.max'_mem hSne
  have hksM : ks < M := Finset.mem_range.1 (Finset.mem_filter.1 hksS).1
  have hksgood : good ks = true := (Finset.mem_filter.1 hksS).2
  have hks1 : 1 ≤ ks := by
    by_contra h
    have hsub : S ⊆ {0} := fun i hi => by
      have := S.le_max' i hi
      rw [Finset.mem_singleton]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  set N := ks - 1 with hNdef
  set n := ((Finset.range N).filter fun i => good i = true).card with hndef
  have hcountN : S.card ≤ n + 2 := by
    have hsub : S ⊆ ((Finset.range N).filter fun i => good i = true) ∪ {N, ks} := by
      intro i hi
      have hle := S.le_max' i hi
      have hgi := (Finset.mem_filter.1 hi).2
      rcases lt_or_ge i N with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, hgi⟩)
      · apply Finset.mem_union_right
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ n + ({N, ks} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ n + 2 := by gcongr; exact Finset.card_le_two
  have hnM : M / 2 - 2 ≤ n := by omega
  -- the vertex shell at the deepest good level
  have hks' := hksgood
  simp only [hgooddef, decide_eq_true_eq] at hks'
  obtain ⟨z, hz, hAll, k, hk, w, hw, hv1, hv2, hatt⟩ := hks'
  set rs := radius ks with hrsdef
  have hrs : 0 < rs := hradpos ks
  have hNks : radius N = 64 * rs := by
    simp only [hraddef, hrsdef]
    rw [show top - (ks : ℤ) = (top - (N : ℤ)) - 1 by omega, zpow_sub_one₀ (by norm_num)]
    field_simp
  -- nested shells and the span bound
  have hnested : ∀ i, 64 * radius (i + 1) ≤ radius i := fun i => by
    apply le_of_eq
    simp only [hraddef]
    rw [show top - (i : ℤ) = (top - ((i + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num)]
    ring
  have hsucc : ∀ i, good i = true → S15.AllArmAnnulus A
      (HigherDimLFPP.DGZ.cbox x (radius i)) (HigherDimLFPP.DGZ.obox x (64 * radius i)) univ
      (cappedConstraint (0 : Space d) R) C := by
    intro i hi
    simp only [hgooddef, decide_eq_true_eq] at hi
    obtain ⟨z', hz', hA', -⟩ := hi
    have e : (64 : ℝ) ^ (top - (i : ℤ)) = radius i := rfl
    rw [e] at hA'
    exact S15.AllArmAnnulus.mono hA' (S15.cbox_subset_cbox_of_near hz')
      (S15.obox_subset_obox_of_near hz') subset_rfl
  have hfar : ∀ i, ∀ y : Space d, R / 2 ≤ cubicalRadius (y - x) →
      y ∉ HigherDimLFPP.DGZ.obox x (64 * radius i) := by
    intro i y hy hin
    have h1 := S15.cubicalRadius_lt_of_mem_obox (by positivity) hin
    have h2 := hradle i
    linarith
  have hQ0x : R / 2 ≤ cubicalRadius (Q 0 - x) := by
    have := S15.cubicalRadius_sub_le x (Q 0) 0
    have := S15.cubicalRadius_sub_comm x (Q 0)
    linarith
  have hQℓx : R / 2 ≤ cubicalRadius (Q ℓ - x) := by
    have := S15.cubicalRadius_sub_le (Q ℓ) x 0
    linarith
  have hend : ∀ i, Q 0 ∉ HigherDimLFPP.DGZ.obox x (64 * radius i) ∧
      Q ℓ ∉ HigherDimLFPP.DGZ.obox x (64 * radius i) := fun i =>
    ⟨hfar i _ hQ0x, hfar i _ hQℓx⟩
  have hspan := S15.constrained_nested_span_bound hC (by norm_num : (1 : ℝ) ≤ 64) x radius
    (fun i => (hradpos i).le) hnested good hsucc hcurve hQc hQK hspd htime hend N
  -- first and last visits of `cbox x (64 rs)`
  have hxbox : ∀ r : ℝ, 0 ≤ r → x ∈ HigherDimLFPP.DGZ.cbox x r := fun r hr i => by
    simp only [sub_self, abs_zero]; exact hr
  have hvisit : (S15.visitTimes Q ℓ (HigherDimLFPP.DGZ.cbox x (radius N))).Nonempty :=
    ⟨w₀, hw₀, Set.mem_preimage.2 (by rw [hQw₀]; exact hxbox _ (hradpos N).le)⟩
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hspaneq, hall⟩ :=
    S15.visitSpan_attained hQc (HigherDimLFPP.DGZ.isClosed_cbox _ _) hvisit
  have hw₀ab : a₁ ≤ w₀ ∧ w₀ ≤ b₁ :=
    hall w₀ ⟨hw₀, Set.mem_preimage.2 (by rw [hQw₀]; exact hxbox _ (hradpos N).le)⟩
  have hb₁out : Q b₁ ∉ HigherDimLFPP.DGZ.obox x (radius N) := by
    have hcl : closure (HigherDimLFPP.DGZ.obox x (radius N)) ⊆
        HigherDimLFPP.DGZ.cbox x (radius N) :=
      closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox _ _)
        (HigherDimLFPP.DGZ.isClosed_cbox _ _)
    have hN64 : radius N = 64 * radius ks := hNks
    have h0 : Q 0 ∉ HigherDimLFPP.DGZ.obox x (radius N) := by
      rw [hN64]; exact (hend ks).1
    have hℓ' : Q ℓ ∉ HigherDimLFPP.DGZ.obox x (radius N) := by
      rw [hN64]; exact (hend ks).2
    have key := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hQc
      (HigherDimLFPP.DGZ.isOpen_obox _ _) ⟨ha₁.1.1, hab₁, hb₁.1.2⟩ h0 hℓ'
      (fun t ht hct => hall t ⟨ht, hcl hct⟩)
    exact key.2 b₁ ⟨le_rfl, hb₁.1.2⟩
  -- the terminal arm `Q|[w₀, b₁]`
  have hw₀b₁ : w₀ ≤ b₁ := hw₀ab.2
  have hsubI : Icc w₀ b₁ ⊆ Icc 0 ℓ := Icc_subset_Icc hw₀.1 hb₁.1.2
  have harmC : A.IsCurve Q w₀ b₁ := ⟨hw₀b₁, hcurve.2.mono hsubI⟩
  have harmlen : A.len Q w₀ b₁ = ENNReal.ofReal (b₁ - w₀) := hspd w₀ b₁ hw₀.1 hw₀b₁ hb₁.1.2
  have hxz : x ∈ HigherDimLFPP.DGZ.cbox z (2 * (64 : ℝ) ^ (top - (ks : ℤ))) := by
    intro i
    have h1 := abs_apply_le_cubicalRadius (x - z) i
    simp only [PiLp.sub_apply] at h1
    have e : (64 : ℝ) ^ (top - (ks : ℤ)) = rs := rfl
    rw [e]
    have : cubicalRadius (x - z) < rs / 2 := hz
    linarith
  have hb₁z : Q b₁ ∉ HigherDimLFPP.DGZ.obox z (32 * (64 : ℝ) ^ (top - (ks : ℤ))) := by
    intro hin
    have e : (64 : ℝ) ^ (top - (ks : ℤ)) = rs := rfl
    rw [e] at hin
    apply hb₁out
    rw [hNks]
    exact S15.obox_subset_obox_of_near hz hin
  obtain ⟨hvK, hattach⟩ := hatt
  obtain ⟨t', ht', γ, e, f, hγ, hγK, hγe, hγf, hγlen⟩ := hattach Q w₀ b₁ harmC
    (hQc.mono hsubI) (by rw [harmlen]; exact ENNReal.ofReal_lt_top) (hQK.mono_left hsubI)
    (by rw [hQw₀]; exact hxz) hb₁z
  -- lengths
  have hℓpos : 0 < ℓ := by
    rcases hℓ0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hQℓ
      linarith
  have hℓL' : ℓ ≤ L := by
    rcases (ENNReal.ofReal_le_ofReal_iff'.1 hℓL) with h | h
    · exact h
    · linarith
  set ρ := C / (1 + C) with hρdef
  have hρ0 : 0 ≤ ρ := div_nonneg hC (by linarith)
  have hρ1 : ρ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hspanN : b₁ - a₁ ≤ ρ ^ n * ℓ := by rw [← hspaneq]; exact hspan
  have hpow : ρ ^ n ≤ ρ ^ (M / 2 - 2) := pow_le_pow_of_le_one hρ0 hρ1 hnM
  have harm_le : b₁ - w₀ ≤ ρ ^ (M / 2 - 2) * L := by
    have h1 : ρ ^ n * ℓ ≤ ρ ^ (M / 2 - 2) * ℓ := mul_le_mul_of_nonneg_right hpow hℓ0
    have h2 : ρ ^ (M / 2 - 2) * ℓ ≤ ρ ^ (M / 2 - 2) * L :=
      mul_le_mul_of_nonneg_left hℓL' (pow_nonneg hρ0 _)
    linarith [hw₀ab.1]
  -- the menu vertex
  have hkM : k < 12 * M + 18 := by
    refine t08ga_level_lt hR hksM ?_
    have e : s08gaTop R M - (ks : ℤ) - 1 = top - (ks : ℤ) - 1 := rfl
    rw [e]; exact hk
  refine ⟨w, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hkM, hw⟩, ?_, hxK, hvK, ?_⟩
  · have t1 := S15.cubicalRadius_sub_le (R • HigherDimLFPP.ratPt w) z x
    have t2 := S15.cubicalRadius_sub_comm z x
    have e : (64 : ℝ) ^ (top - (ks : ℤ)) = rs := rfl
    rw [e] at hv2
    have : cubicalRadius (x - z) < rs / 2 := hz
    have := hradle ks
    linarith
  · -- internal triangle through `Q t'`
    have ht'I : t' ∈ Icc 0 ℓ := hsubI ht'
    have hsub' : Icc w₀ t' ⊆ Icc 0 ℓ := Icc_subset_Icc hw₀.1 (ht'.2.trans hb₁.1.2)
    have h1 : A.internal (cappedConstraint (0 : Space d) R) (⟨x, hxK⟩, ⟨Q t', hQK ht'I⟩) ≤
        ENNReal.ofReal (t' - w₀) := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) (P := Q) (a := w₀) (b := t')
        ⟨ht'.1, hcurve.2.mono hsub'⟩ (hQK.mono_left hsub')
      rw [hspd w₀ t' hw₀.1 ht'.1 ht'I.2] at this
      have e1 : (⟨x, hxK⟩ : cappedConstraint (0 : Space d) R) =
          ⟨Q w₀, hQK (left_mem_Icc.mpr ht'.1 |> hsub')⟩ := Subtype.ext hQw₀.symm
      rw [e1]
      exact this
    have h2 : A.internal (cappedConstraint (0 : Space d) R) (⟨Q t', hQK ht'I⟩,
        ⟨R • HigherDimLFPP.ratPt w, hvK⟩) ≤ A.len γ e f := by
      have := A.internal_le_len (cappedConstraint (0 : Space d) R) hγ hγK
      have e1 : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space d) R) =
          ⟨Q t', hQK ht'I⟩ := Subtype.ext hγe
      have e2 : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space d) R) =
          ⟨R • HigherDimLFPP.ratPt w, hvK⟩ := Subtype.ext hγf
      rw [e1, e2] at this
      exact this
    have htri := A.internal_triangle (cappedConstraint (0 : Space d) R) ⟨x, hxK⟩
      ⟨Q t', hQK ht'I⟩ ⟨R • HigherDimLFPP.ratPt w, hvK⟩
    refine htri.trans ((add_le_add h1 (h2.trans hγlen)).trans ?_)
    rw [harmlen, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by linarith [ht'.1])
      (mul_nonneg hC (by linarith))]
    apply ENNReal.ofReal_le_ofReal
    have h3 : t' - w₀ ≤ b₁ - w₀ := by linarith [ht'.2]
    have h4 : (1 + C) * (b₁ - w₀) ≤ (1 + C) * (ρ ^ (M / 2 - 2) * L) :=
      mul_le_mul_of_nonneg_left harm_le (by linarith)
    nlinarith

/-! ### The access conclusion and its dilation -/

/-- **The access conclusion** at radius `R`, window `M`, constant `C`: every geodesic contact of
the band `R ≤ ρ ≤ 2R`, on a parent of length `≤ L`, reaches a menu vertex `R·w` within `R/8`
inside `K_{0,R}` at cost `≤ (1+C)(C/(1+C))^{M/2-2} L`. -/
def S08GAAccess (A : ExtMetric (Space d)) (C R : ℝ) (M : ℕ) : Prop :=
  ∀ (L : ℝ) (x : Space d), R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ 2 * R →
    S08GeodesicContact A R L x →
    ∃ w ∈ s08gaMenu d M, cubicalRadius (R • HigherDimLFPP.ratPt w - x) ≤ R / 8 ∧
      PointAccess A (cappedConstraint (0 : Space d) R) x (R • HigherDimLFPP.ratPt w)
        ((1 + C) * (C / (1 + C)) ^ (M / 2 - 2) * L)

/-- `t08ga_access` in the form of `S08GAAccess`. -/
theorem t08ga_access' {A : ExtMetric (Space d)} (hval : Continuous A.val) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 0 < R) {M : ℕ} (hM : 4 ≤ M)
    (hdens : ∀ x ∈ cappedConstraint (0 : Space d) R,
      M ≤ 2 * {j ∈ s08gaWin R M | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (s08gaSite R z j → S08GAVertexShell A C R z j)}.ncard) :
    S08GAAccess A C R M :=
  fun _ _ hx1 hx2 hx => t08ga_access hval hC hR hM hdens hx1 hx2 hx

/-- **Dilation of a geodesic contact** to radius one. -/
theorem t08ga_contact_dilate (A A' : ExtMetric (Space d)) {R l L : ℝ} (hR : 0 < R) (hl : 0 < l)
    (hA : ∀ x y, A (R • x, R • y) = ENNReal.ofReal l * A' (x, y)) {x : Space d}
    (hx : S08GeodesicContact A R L x) : S08GeodesicContact A' 1 (L / l) (R⁻¹ • x) := by
  obtain ⟨a, b, P, hab, ⟨hcurve, hgeo⟩, hcont, hlen, ha, hb, t, ht, hPt⟩ := hx
  set f : ℝ → Space d := fun t => (P t : Space d) with hf
  have hL : ∀ τ : ℝ, l * (τ / l) = τ := fun τ => by field_simp
  have hmem : ∀ τ : ℝ, R⁻¹ • f (l * τ) ∈ cappedConstraint (0 : Space d) 1 :=
    fun τ => Interfaces.i15_inv_smul_mem_capped hR (P (l * τ)).2
  let P' : ℝ → cappedConstraint (0 : Space d) 1 := fun τ => ⟨R⁻¹ • f (l * τ), hmem τ⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => R⁻¹ • f (l * τ) := rfl
  have hdiv : ∀ {x y : ℝ}, x ≤ y → x / l ≤ y / l := fun h =>
    div_le_div_of_nonneg_right h hl.le
  have hrad : ∀ τ : ℝ, cubicalRadius ((P' τ : Space d) - 0) =
      R⁻¹ * cubicalRadius ((P (l * τ) : Space d) - 0) := fun τ => by
    simp only [sub_zero]
    exact Interfaces.i15_cubicalRadius_inv_smul hR _
  have hinv : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  have hint : ∀ τ₁ τ₂ : ℝ, A.internal (cappedConstraint (0 : Space d) R) (P (l * τ₁), P (l * τ₂)) =
      ENNReal.ofReal l * A'.internal (cappedConstraint (0 : Space d) 1) (P' τ₁, P' τ₂) :=
    fun τ₁ τ₂ => Interfaces.i15_internal_capped_dilate A A' hR hl hA _ _
  refine ⟨a / l, b / l, P', hdiv hab, ⟨⟨hdiv hab, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, t / l, ?_, ?_⟩
  · rw [hP'val]
    apply Interfaces.i15_continuousOn_dilate A A' hR hl hA f
    rw [hL, hL]
    exact hcurve.2
  · rw [hP'val, Interfaces.i15_len_dilate A A' hR hl hA f (hdiv hab), hL, hL]
    rw [hgeo]
    have h := hint (a / l) (b / l)
    rw [hL, hL] at h
    rw [h, ← mul_assoc, hinv, one_mul]
  · rw [hP'val]
    have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc (a / l) (b / l)) (Icc a b) := fun τ hτ => by
      constructor
      · have := mul_le_mul_of_nonneg_left hτ.1 hl.le
        rwa [hL] at this
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    exact (continuous_const_smul R⁻¹).comp_continuousOn
      (hcont.comp (show Continuous fun τ : ℝ => l * τ from
        continuous_const.mul continuous_id).continuousOn hmaps)
  · rw [hP'val, Interfaces.i15_len_dilate A A' hR hl hA f (hdiv hab), hL, hL, div_eq_mul_inv,
      mul_comm L, ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    gcongr
  · rw [hrad, hL, ha]
    field_simp
  · rw [hrad, hL, hb]
    field_simp
  · exact ⟨hdiv ht.1, hdiv ht.2⟩
  · show R⁻¹ • f (l * (t / l)) = R⁻¹ • x
    rw [hL]
    exact congrArg _ hPt

/-- **Dilation of the access conclusion**: radius one for `A'` gives radius `R` for `A`. -/
theorem t08ga_access_dilate (A A' : ExtMetric (Space d)) {R l C : ℝ} {M : ℕ} (hR : 0 < R)
    (hl : 0 < l) (hA : ∀ x y, A (R • x, R • y) = ENNReal.ofReal l * A' (x, y))
    (h1 : S08GAAccess A' C 1 M) : S08GAAccess A C R M := by
  intro L x hx1 hx2 hx
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hrx : cubicalRadius (R⁻¹ • x - 0) = R⁻¹ * cubicalRadius (x - 0) := by
    simp only [sub_zero]; exact Interfaces.i15_cubicalRadius_inv_smul hR _
  have hx1' : 1 ≤ cubicalRadius (R⁻¹ • x - 0) := by
    rw [hrx]
    calc (1 : ℝ) = R⁻¹ * R := by field_simp
      _ ≤ R⁻¹ * cubicalRadius (x - 0) := mul_le_mul_of_nonneg_left hx1 hRi.le
  have hx2' : cubicalRadius (R⁻¹ • x - 0) ≤ 2 * 1 := by
    rw [hrx]
    calc R⁻¹ * cubicalRadius (x - 0) ≤ R⁻¹ * (2 * R) := mul_le_mul_of_nonneg_left hx2 hRi.le
      _ = 2 * 1 := by field_simp
  obtain ⟨w, hw, hloc, hxU, hvU, hacc⟩ :=
    h1 (L / l) (R⁻¹ • x) hx1' hx2' (t08ga_contact_dilate A A' hR hl hA hx)
  rw [one_smul] at hloc
  have hvU' : HigherDimLFPP.ratPt w ∈ cappedConstraint (0 : Space d) 1 := by
    rw [one_smul] at hvU; exact hvU
  have hxK : x ∈ cappedConstraint (0 : Space d) R := by
    obtain ⟨a, b, P, hab, -, -, -, -, -, t, ht, hPt⟩ := hx
    rw [← hPt]; exact (P t).2
  have hvK : R • HigherDimLFPP.ratPt w ∈ cappedConstraint (0 : Space d) R := by
    rw [← Interfaces.i15_smul_cappedConstraint hR]
    exact Set.smul_mem_smul_set hvU'
  refine ⟨w, hw, ?_, hxK, hvK, ?_⟩
  · have e : R • HigherDimLFPP.ratPt w - x = R • (HigherDimLFPP.ratPt w - R⁻¹ • x) := by
      rw [smul_sub, smul_inv_smul₀ hR.ne']
    rw [e, Interfaces.i15_cubicalRadius_smul, abs_of_pos hR]
    calc R * cubicalRadius (HigherDimLFPP.ratPt w - R⁻¹ • x) ≤ R * (1 / 8) :=
          mul_le_mul_of_nonneg_left hloc hR.le
      _ = R / 8 := by ring
  · have h := Interfaces.i15_internal_capped_dilate A A' hR hl hA ⟨x, hxK⟩
      ⟨R • HigherDimLFPP.ratPt w, hvK⟩
    rw [h]
    have e2 : (⟨R⁻¹ • ((⟨R • HigherDimLFPP.ratPt w, hvK⟩ : cappedConstraint (0 : Space d) R) :
        Space d), Interfaces.i15_inv_smul_mem_capped hR hvK⟩ : cappedConstraint (0 : Space d) 1) =
        ⟨(1 : ℝ) • HigherDimLFPP.ratPt w, hvU⟩ := Subtype.ext (by
          show R⁻¹ • R • HigherDimLFPP.ratPt w = (1 : ℝ) • HigherDimLFPP.ratPt w
          rw [one_smul, inv_smul_smul₀ hR.ne'])
    rw [e2]
    calc ENNReal.ofReal l * A'.internal (cappedConstraint (0 : Space d) 1) (⟨R⁻¹ • x, _⟩,
          ⟨(1 : ℝ) • HigherDimLFPP.ratPt w, hvU⟩)
        ≤ ENNReal.ofReal l * ENNReal.ofReal ((1 + C) * (C / (1 + C)) ^ (M / 2 - 2) * (L / l)) := by
          gcongr
      _ = ENNReal.ofReal ((1 + C) * (C / (1 + C)) ^ (M / 2 - 2) * L) := by
          rw [← ENNReal.ofReal_mul hl.le]
          congr 1
          field_simp

end PositiveQMetric

#print axioms PositiveQMetric.t08ga_unitSpeed_parent
#print axioms PositiveQMetric.t08ga_access
#print axioms PositiveQMetric.t08ga_contact_dilate
#print axioms PositiveQMetric.t08ga_access_dilate
