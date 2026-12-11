import PositiveQMetric.S18.O1FinGrid

/-!
# O1-Fin, part 2: (A2) `O1FinInput` PROVED (`o1fin_holds`)

The deterministic discretization of Lemma 13.28's templates (paper 4157–4158: "Approximate the resulting profile by
the countable family of Lemma 13.26, using only part of the strict reserves"), in the finite form of
`S18/O1CertSSplit.lean` §4: for every bound `Λ` and tolerance `κ` there are finitely many admissible C7 templates
(`O1CertOKC7rS K₀`) such that every `Λ`-bounded template (`O1TplBnd K₀ Λ`) has a κ-close member (`O1TplClose K₀ κ`).

The member is the **net template** `o1finNet` of the bounded template `τ`:
* record `K₀` with threshold `b' = 1/Λ` and budget `rG = Λ` (`o1finConsts`);
* the regions `B, W, U, Bt, Ui`, the discount set and the buffers below index `⌈Λ⌉` are the outward grid roundings
  of `τ`'s (unions of open cubical `δ`-balls around the grid points `δ`-close to the region), buffers from `⌈Λ⌉` on
  are empty;
* the arm collar, arm ends and other regions are the canonical sets `{ρc ≤ ρ ≤ 2ρc}`, `{ρ = ρc}`, `{ρ = 2ρc}`,
  `{ρ > wm}` (the smallest the contract allows);
* the profile is `Σ_g ε⌊f(g)/ε⌋ ψ_g` for a smooth partition of unity `ψ` subordinate to the cubical `δψ`-balls of
  the grid.

It is determined by finite data (subsets of the grid and integer coefficients bounded via the Lipschitz bound and
`f(0) = 0`), so the family is finite; the margins `1/Λ` of `O1TplBnd` absorb the rounding (`4δ < 1/Λ`, `δψ < δ`),
giving the contract (`o1finNet_ok`), and the rounding is outward, the canonical sets are inside `τ`'s, the profile is
within `ε + Λδψ ≤ κ` and its nonzero and positive sets within `δψ ≤ κ` of `τ`'s (`o1finNet_close`).

Consequence: (A) of the split follows from (A1) alone (`o1build_of_robust_all`), and the target of Lemma 13.28's
construction input from (A1) and (B) (`o1certs_target_of_A1B`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Manifold ContDiff

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §4. The record, the canonical pieces and the trivial template -/

/-- The net's record: `K₀` with `b' = Λ⁻¹` and `rG = Λ`. -/
def o1finConsts (K₀ : T18C7Consts) (Λ : ℝ) (hΛ : 0 < Λ) : T18C7Consts :=
  { K₀ with
    b' := Λ⁻¹
    rG := Λ
    h_thr := ⟨K₀.h_thr.1, inv_pos.mpr hΛ, K₀.h_thr.2.2.1, K₀.h_thr.2.2.2.1, hΛ⟩ }

theorem o1finConsts_agree (K₀ : T18C7Consts) (Λ : ℝ) (hΛ : 0 < Λ) :
    O1BoxAgreeC7 (o1finConsts K₀ Λ hΛ) K₀ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem o1fin_isOpen_other {d : ℕ} (c : ℝ) : IsOpen {w : Space d | c < cubicalRadius w} :=
  isOpen_lt continuous_const o1fin_continuous_cr

theorem o1fin_meas_sphere {d : ℕ} (c : ℝ) : MeasurableSet {w : Space d | cubicalRadius w = c} :=
  (isClosed_eq o1fin_continuous_cr continuous_const).measurableSet

theorem o1fin_disj_spheres {d : ℕ} (K₀ : T18C7Consts) :
    Disjoint {w : Space d | cubicalRadius w = K₀.ρc} {w : Space d | cubicalRadius w = 2 * K₀.ρc} := by
  refine Set.disjoint_left.mpr fun x h0 h1 => ?_
  have h0' : cubicalRadius x = K₀.ρc := h0
  have h1' : cubicalRadius x = 2 * K₀.ρc := h1
  have := K₀.ρc_eq
  linarith

/-- The trivial admissible template (no profile, no working region): it keeps the family nonempty. -/
def o1finTriv {d : ℕ} (K₀ : T18C7Consts) : T18C7Consts × (T18O1Template d × Set (Space d)) :=
  (K₀, ({ f := 0
          B := {w | K₀.a_f < cubicalRadius w ∧ cubicalRadius w < K₀.b_f}
          W := ∅
          U := ∅
          Bt := ∅
          Ui := ∅
          buffers := fun _ => ∅
          other := fun _ _ => {w | K₀.wm < cubicalRadius w}
          K := {w | K₀.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K₀.ρc}
          A0 := {w | cubicalRadius w = K₀.ρc}
          A1 := {w | cubicalRadius w = 2 * K₀.ρc} }, ∅))

theorem o1finTriv_ok {d : ℕ} (K₀ : T18C7Consts) : O1CertOKC7rS K₀ (o1finTriv (d := d) K₀) := by
  have hρ := K₀.ρc_eq
  have haf := K₀.h_band.1
  have hbf := K₀.h_band.2.2.1
  have hts : tsupport ⇑(o1finTriv (d := d) K₀).2.1.f = ∅ := by
    show tsupport ⇑(0 : C(Space d, ℝ)) = ∅
    rw [ContinuousMap.coe_zero]; exact tsupport_zero
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨⟨{ hB := (isOpen_lt continuous_const o1fin_continuous_cr).inter
            (isOpen_lt o1fin_continuous_cr continuous_const)
        hW := isOpen_empty
        hU := isOpen_empty
        hUB := empty_subset _
        hBt := isOpen_empty
        hUi := isOpen_empty
        hbuf := fun _ => isOpen_empty
        hbufB := fun _ => empty_subset _
        hbufBt := fun _ => empty_subset _
        hother := fun _ _ => o1fin_isOpen_other _
        band := ?_
        hsupp := by rw [hts]; exact empty_subset _
        hann := by rw [hts]; exact empty_subset _
        hWin := empty_subset _
        hKB := ?_
        hKc := o1fin_isCompact_le _ _
        hA0m := o1fin_meas_sphere _
        hA1m := o1fin_meas_sphere _
        hA0 := fun _ hx => hx
        hA1 := fun _ hx => hx
        hcollar := fun _ hx => hx
        hdisj := o1fin_disj_spheres K₀
        hWB := empty_subset _
        hotherExt := fun _ _ _ hx => hx }, contDiff_const⟩,
      ⟨fun x hx => absurd hx (lt_irrefl 0), fun _ => Set.empty_disjoint _⟩, empty_subset _⟩⟩
  · refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const o1fin_continuous_cr).inter
      (isClosed_le o1fin_continuous_cr continuous_const))
    rcases hx with (hx | hx) | hx
    · exact ⟨hx.1.le, hx.2.le⟩
    · exact absurd hx (Set.notMem_empty x)
    · exact absurd hx (Set.notMem_empty x)
  · intro x hx
    have h1 : K₀.ρc ≤ cubicalRadius x := hx.1
    have h2 : cubicalRadius x ≤ 2 * K₀.ρc := hx.2
    exact ⟨by linarith, by linarith⟩

/-! ## §5. The net template from finite data -/

/-- The data type of the net: six grid-point sets (`B, W, U, Bt, Ui`, the discount set), the buffer grid-point
sets below index `N₀`, and the integer profile coefficients. -/
abbrev O1FinData (d N₀ : ℕ) (G : Finset (Space d)) :=
  Set (Space d) × Set (Space d) × Set (Space d) × Set (Space d) × Set (Space d) × Set (Space d) ×
    (Fin N₀ → Set (Space d)) × (G → ℤ)

/-- **The net template** of finite data: the record `o1finConsts`, regions the unions of `δ`-balls at the data's
grid points, buffers from index `N₀` on empty, the canonical collar, arm ends and other regions, and the profile
`Σ_g ε n_g ψ_g`. -/
def o1finTpl {d : ℕ} (K₀ : T18C7Consts) (Λ : ℝ) (hΛ : 0 < Λ) (δ ε : ℝ) {G : Finset (Space d)}
    {s : Set (Space d)} (ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s) (N₀ : ℕ)
    (D : O1FinData d N₀ G) : T18C7Consts × (T18O1Template d × Set (Space d)) :=
  (o1finConsts K₀ Λ hΛ,
    ({ f := ⟨o1finProf ψ ε D.2.2.2.2.2.2.2, o1finProf_continuous ψ ε _⟩
       B := o1finBalls δ D.1
       W := o1finBalls δ D.2.1
       U := o1finBalls δ D.2.2.1
       Bt := o1finBalls δ D.2.2.2.1
       Ui := o1finBalls δ D.2.2.2.2.1
       buffers := fun k => if h : k < N₀ then o1finBalls δ (D.2.2.2.2.2.2.1 ⟨k, h⟩) else ∅
       other := fun _ _ => {w | K₀.wm < cubicalRadius w}
       K := {w | K₀.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K₀.ρc}
       A0 := {w | cubicalRadius w = K₀.ρc}
       A1 := {w | cubicalRadius w = 2 * K₀.ρc} },
     o1finBalls δ D.2.2.2.2.2.1))

/-- The finite data of a template: its regions' selected grid points and its rounded profile values. -/
def o1finData {d : ℕ} (G : Finset (Space d)) (δ ε : ℝ) (N₀ : ℕ)
    (τ : T18C7Consts × (T18O1Template d × Set (Space d))) : O1FinData d N₀ G :=
  (o1finSel G δ τ.2.1.B, o1finSel G δ τ.2.1.W, o1finSel G δ τ.2.1.U, o1finSel G δ τ.2.1.Bt,
    o1finSel G δ τ.2.1.Ui, o1finSel G δ τ.2.2, fun i => o1finSel G δ (τ.2.1.buffers i),
    fun g => ⌊τ.2.1.f g / ε⌋)

theorem o1fin_tsupport_sub {d : ℕ} {G : Finset (Space d)} {s : Set (Space d)} {δψ : ℝ}
    {ψ : SmoothPartitionOfUnity G 𝓘(ℝ, Space d) (Space d) s}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ}))
    (f : Space d → ℝ) (ε : ℝ) :
    tsupport (o1finProf ψ ε (fun g => ⌊f g / ε⌋)) ⊆
      {x | ∃ g : G, cubicalRadius (x - (g : Space d)) ≤ δψ ∧ f g ≠ 0} := by
  have hcl : IsClosed {x | ∃ g : G, cubicalRadius (x - (g : Space d)) ≤ δψ ∧ f g ≠ 0} := by
    have : {x | ∃ g : G, cubicalRadius (x - (g : Space d)) ≤ δψ ∧ f g ≠ 0} =
        ⋃ g : {g : G // f g ≠ 0}, {x | cubicalRadius (x - ((g : G) : Space d)) ≤ δψ} := by
      ext x
      constructor
      · rintro ⟨g, h1, h2⟩; exact mem_iUnion.mpr ⟨⟨g, h2⟩, h1⟩
      · intro hx
        obtain ⟨⟨g, h2⟩, h1⟩ := mem_iUnion.mp hx
        exact ⟨g, h1, h2⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun g => o1fin_isClosed_cball _ _
  refine closure_minimal (fun x hx => ?_) hcl
  obtain ⟨g, hg, hfg⟩ := o1finProf_ne hψ hx
  exact ⟨g, hg.le, hfg⟩

theorem o1fin_cr_close {d : ℕ} {x y : Space d} {t : ℝ} (h : cubicalRadius (x - y) ≤ t) :
    cubicalRadius y - t ≤ cubicalRadius x ∧ cubicalRadius x ≤ cubicalRadius y + t := by
  have := abs_le.mp ((o1fin_abs_cr_sub x y).trans h)
  constructor <;> linarith [this.1, this.2]

/-- The net template of a template `τ`: the net template of `τ`'s data. -/
def o1finNet {d : ℕ} (K₀ : T18C7Consts) (Λ : ℝ) (hΛ : 0 < Λ) (δ ε : ℝ) {μ : ℝ} {M : ℕ}
    {s : Set (Space d)} (ψ : SmoothPartitionOfUnity (o1finGrid d μ M) 𝓘(ℝ, Space d) (Space d) s)
    (N₀ : ℕ) (τ : T18C7Consts × (T18O1Template d × Set (Space d))) :
    T18C7Consts × (T18O1Template d × Set (Space d)) :=
  o1finTpl K₀ Λ hΛ δ ε ψ N₀ (o1finData (o1finGrid d μ M) δ ε N₀ τ)

theorem o1finNet_buf {d : ℕ} {K₀ : T18C7Consts} {Λ : ℝ} (hΛ : 0 < Λ) {δ ε μ : ℝ} {M : ℕ}
    {s : Set (Space d)} {ψ : SmoothPartitionOfUnity (o1finGrid d μ M) 𝓘(ℝ, Space d) (Space d) s}
    {N₀ : ℕ} {τ : T18C7Consts × (T18O1Template d × Set (Space d))} (P : Set (Space d) → Prop)
    (k : ℕ) (h0 : ¬ k < N₀ → P ∅)
    (h1 : k < N₀ → P (o1finBalls δ (o1finSel (o1finGrid d μ M) δ (τ.2.1.buffers k)))) :
    P ((o1finNet K₀ Λ hΛ δ ε ψ N₀ τ).2.1.buffers k) := by
  show P (if h : k < N₀ then _ else ∅)
  split_ifs with hk
  exacts [h1 hk, h0 hk]

/-- The standing conditions on the net's parameters. -/
structure O1FinPar (K₀ : T18C7Consts) (Λ κ δ ε δψ μ : ℝ) (M : ℕ) : Prop where
  hΛ : 0 < Λ
  hμ : 0 < μ
  hδψ : 0 < δψ
  hε : 0 < ε
  hδψμ : δψ + μ / 2 < δ
  hμψ : μ / 2 < δψ
  hδΛ : 4 * δ < Λ⁻¹
  hR : K₀.b_f + δ ≤ μ * M
  herr : ε + Λ * δψ ≤ κ
  hδψκ : δψ ≤ κ

theorem o1fin_par_exists (K₀ : T18C7Consts) {Λ κ : ℝ} (hΛ : 0 < Λ) (hκ : 0 < κ) :
    ∃ (δ ε δψ μ : ℝ) (M : ℕ), O1FinPar K₀ Λ κ δ ε δψ μ M := by
  have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hΛ
  set δ := min κ Λ⁻¹ / 8 with hδdef
  have hδ : 0 < δ := by positivity
  set δψ := min (δ / 2) (κ / (2 * (Λ + 1))) with hδψdef
  have hδψ : 0 < δψ := lt_min (by positivity) (by positivity)
  have h1 : δψ ≤ δ / 2 := min_le_left _ _
  have h2 : δψ ≤ κ / (2 * (Λ + 1)) := min_le_right _ _
  have hm1 : min κ Λ⁻¹ ≤ κ := min_le_left _ _
  have hm2 : min κ Λ⁻¹ ≤ Λ⁻¹ := min_le_right _ _
  set μ := δψ / 2 with hμdef
  have hμ : 0 < μ := by positivity
  refine ⟨δ, κ / 2, δψ, μ, ⌈(K₀.b_f + δ) / μ⌉₊,
    { hΛ := hΛ, hμ := hμ, hδψ := hδψ, hε := by positivity, hδψμ := by linarith, hμψ := by linarith,
      hδΛ := by linarith, hR := ?_, herr := ?_, hδψκ := by linarith }⟩
  · have := (div_le_iff₀ hμ).mp (Nat.le_ceil ((K₀.b_f + δ) / μ))
    linarith
  · have h3 : Λ * δψ ≤ Λ * (κ / (2 * (Λ + 1))) := mul_le_mul_of_nonneg_left h2 hΛ.le
    have h4 : Λ * (κ / (2 * (Λ + 1))) ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-! ## §6. The net template of a bounded template is admissible and κ-close -/

theorem o1finNet_ok {d : ℕ} {K₀ : T18C7Consts} {Λ κ δ ε δψ μ : ℝ} {M : ℕ}
    (hP : O1FinPar K₀ Λ κ δ ε δψ μ M) {s : Set (Space d)}
    {ψ : SmoothPartitionOfUnity (o1finGrid d μ M) 𝓘(ℝ, Space d) (Space d) s}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ})) (N₀ : ℕ)
    {τ : T18C7Consts × (T18O1Template d × Set (Space d))} (hτ : O1TplBnd K₀ Λ τ) :
    O1CertOKC7rS K₀ (o1finNet K₀ Λ hP.hΛ δ ε ψ N₀ τ) := by
  obtain ⟨⟨hag, ⟨hG, -⟩, hconv, -⟩, -, -, -, -, -, hmB, hmW, hmf, hmD, hsep⟩ := hτ
  have hρ : τ.1.ρc = K₀.ρc := hag.2.2.1
  have hρ2 : K₀.ρc = 2 := K₀.ρc_eq
  have hbf : 8 ≤ K₀.b_f := K₀.h_band.2.2.1
  have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hP.hΛ
  have hμ := hP.hμ
  have hδψ := hP.hδψ
  have hδψμ := hP.hδψμ
  have hδΛ := hP.hδΛ
  have hR := hP.hR
  have hδ : 0 < δ := by linarith
  have near : ∀ {R : Set (Space d)} {x : Space d}, x ∈ o1finBalls δ (o1finSel (o1finGrid d μ M) δ R) →
      ∃ y ∈ R, cubicalRadius (x - y) < 2 * δ := fun hx => o1fin_round_near hx
  have rnd : ∀ {R : Set (Space d)} {x y : Space d}, y ∈ R → cubicalRadius (x - y) ≤ δψ →
      cubicalRadius y ≤ K₀.b_f → x ∈ o1finBalls δ (o1finSel (o1finGrid d μ M) δ R) := by
    intro R x y hy hxy hyb
    refine o1fin_round_nbhd hμ hδψμ hy hxy ?_
    have := (o1fin_cr_close hxy).2
    linarith
  have hfWU : ∀ y, τ.2.1.f y ≠ 0 → y ∈ τ.2.1.W ∩ τ.2.1.U := fun y hy =>
    hG.hsupp (subset_tsupport _ hy)
  have hBb : ∀ x ∈ τ.2.1.B, cubicalRadius x ≤ μ * M := fun x hx => by
    linarith [(hmB x (Or.inl (Or.inl hx))).2]
  have hts : tsupport ⇑(o1finNet K₀ Λ hP.hΛ δ ε ψ N₀ τ).2.1.f ⊆
      {x | ∃ g : ↥(o1finGrid d μ M), cubicalRadius (x - (g : Space d)) ≤ δψ ∧ τ.2.1.f g ≠ 0} :=
    o1fin_tsupport_sub hψ (⇑τ.2.1.f) ε
  have hBsub : τ.2.1.B ⊆ o1finBalls δ (o1finSel (o1finGrid d μ M) δ τ.2.1.B) :=
    o1fin_round_sub hμ (by linarith) hBb
  have hGeo : O1BoxGeomC7 (o1finNet K₀ Λ hP.hΛ δ ε ψ N₀ τ).1 (o1finNet K₀ Λ hP.hΛ δ ε ψ N₀ τ).2.1 := by
    refine
      { hB := o1finBalls_open _ _
        hW := o1finBalls_open _ _
        hU := o1finBalls_open _ _
        hUB := o1fin_round_mono _ _ hG.hUB
        hBt := o1finBalls_open _ _
        hUi := o1finBalls_open _ _
        hbuf := fun k => o1finNet_buf hP.hΛ (fun S => IsOpen S) k (fun _ => isOpen_empty)
          (fun _ => o1finBalls_open _ _)
        hbufB := fun k => o1finNet_buf hP.hΛ (fun S => S ⊆ o1finBalls δ (o1finSel (o1finGrid d μ M) δ τ.2.1.B)) k
          (fun _ => empty_subset _) (fun _ => o1fin_round_mono _ _ (hG.hbufB k))
        hbufBt := fun k => o1finNet_buf hP.hΛ
          (fun S => S ⊆ o1finBalls δ (o1finSel (o1finGrid d μ M) δ τ.2.1.Bt)) k
          (fun _ => empty_subset _) (fun _ => o1fin_round_mono _ _ (hG.hbufBt k))
        hother := fun _ _ => o1fin_isOpen_other _
        band := ?_
        hsupp := ?_
        hann := ?_
        hWin := ?_
        hKB := ?_
        hKc := o1fin_isCompact_le _ _
        hA0m := o1fin_meas_sphere _
        hA1m := o1fin_meas_sphere _
        hA0 := fun _ hx => hx
        hA1 := fun _ hx => hx
        hcollar := fun _ hx => hx
        hdisj := o1fin_disj_spheres K₀
        hWB := o1fin_round_mono _ _ hG.hWB
        hotherExt := fun _ _ _ hx => hx }
    · -- band
      refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const o1fin_continuous_cr).inter
        (isClosed_le o1fin_continuous_cr continuous_const))
      show K₀.a_f ≤ cubicalRadius x ∧ cubicalRadius x ≤ K₀.b_f
      rcases hx with (hx | hx) | hx
      · obtain ⟨y, hy, hxy⟩ := near (R := τ.2.1.B) hx
        have := hmB y (Or.inl (Or.inl hy))
        have := o1fin_cr_close hxy.le
        constructor <;> linarith
      · obtain ⟨y, hy, hxy⟩ := near (R := τ.2.1.Bt) hx
        have := hmB y (Or.inl (Or.inr hy))
        have := o1fin_cr_close hxy.le
        constructor <;> linarith
      · obtain ⟨y, hy, hxy⟩ := near (R := τ.2.1.Ui) hx
        have := hmB y (Or.inr hy)
        have := o1fin_cr_close hxy.le
        constructor <;> linarith
    · -- hsupp
      intro x hx
      obtain ⟨g, hxg, hfg⟩ := hts hx
      have hg := hfWU g hfg
      have hgb := (hmf g hfg).2
      exact ⟨rnd hg.1 hxg (by linarith), rnd hg.2 hxg (by linarith)⟩
    · -- hann
      intro x hx
      obtain ⟨g, hxg, hfg⟩ := hts hx
      have := hmf g hfg
      have := o1fin_cr_close hxg
      show 1 < cubicalRadius x ∧ cubicalRadius x < K₀.ρc
      constructor <;> linarith
    · -- hWin
      intro x hx
      obtain ⟨y, hy, hxy⟩ := near (R := τ.2.1.W) hx
      have := hmW y hy
      have := o1fin_cr_close hxy.le
      show cubicalRadius x < K₀.ρc
      linarith
    · -- hKB
      intro x hx
      have hxK : x ∈ τ.2.1.K := hG.hcollar
        (show τ.1.ρc ≤ cubicalRadius x ∧ cubicalRadius x ≤ 2 * τ.1.ρc by rw [hρ]; exact hx)
      exact hBsub (hG.hKB hxK)
  refine ⟨o1finConsts_agree K₀ Λ hP.hΛ, ⟨⟨hGeo, o1finProf_contDiff ψ ε (fun g => ⌊τ.2.1.f g / ε⌋)⟩,
    ⟨?_, ?_⟩, ?_⟩⟩
  · -- the convention: positivity inside the discount set
    intro x hx
    obtain ⟨g, hxg, hfg⟩ := o1finProf_pos hψ hP.hε (f := ⇑τ.2.1.f) hx
    have hgD := hconv.pos g hfg
    exact rnd hgD hxg.le (by linarith [(hmD g hgD).2])
  · -- the convention: buffers off the discount set
    intro k
    refine o1finNet_buf hP.hΛ (fun S => Disjoint S (o1finBalls δ (o1finSel (o1finGrid d μ M) δ τ.2.2))) k
      (fun _ => empty_disjoint _) (fun _ => Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
    obtain ⟨y, hy, hxy⟩ := near (R := τ.2.1.buffers k) hx1
    obtain ⟨y', hy', hxy'⟩ := near (R := τ.2.2) hx2
    have h1 := hsep k y hy y' hy'
    have h2 := o1fin_cr_triangle y x y'
    rw [o1fin_cr_comm y x] at h2
    linarith
  · -- the discount set inside the support annulus
    intro x hx
    obtain ⟨y, hy, hxy⟩ := near (R := τ.2.2) hx
    have := hmD y hy
    have := o1fin_cr_close hxy.le
    show 1 < cubicalRadius x ∧ cubicalRadius x < K₀.ρc
    constructor <;> linarith

theorem o1finNet_close {d : ℕ} {K₀ : T18C7Consts} {Λ κ δ ε δψ μ : ℝ} {M : ℕ}
    (hP : O1FinPar K₀ Λ κ δ ε δψ μ M)
    {ψ : SmoothPartitionOfUnity (o1finGrid d μ M) 𝓘(ℝ, Space d) (Space d)
      {x | cubicalRadius x ≤ K₀.b_f + δ}}
    (hψ : ψ.IsSubordinate (fun g => {x | cubicalRadius (x - (g : Space d)) < δψ})) {N₀ : ℕ}
    (hN₀ : Λ ≤ N₀) {τ : T18C7Consts × (T18O1Template d × Set (Space d))} (hτ : O1TplBnd K₀ Λ τ) :
    O1TplClose K₀ κ τ (o1finNet K₀ Λ hP.hΛ δ ε ψ N₀ τ) := by
  obtain ⟨⟨hag, ⟨hG, -⟩, -, -⟩, -, hb', hrG, hlip, hbufE, hmB, hmW, hmf, -, -⟩ := hτ
  have hρ : τ.1.ρc = K₀.ρc := hag.2.2.1
  have hρ2 : K₀.ρc = 2 := K₀.ρc_eq
  have hbf : 8 ≤ K₀.b_f := K₀.h_band.2.2.1
  have hΛi : 0 < Λ⁻¹ := inv_pos.mpr hP.hΛ
  have hμ := hP.hμ
  have hδψ := hP.hδψ
  have hδψμ := hP.hδψμ
  have hR := hP.hR
  have hδ : 0 < δ := by linarith
  have hμδ : μ / 2 < δ := by linarith
  have hBb : ∀ x ∈ τ.2.1.B, cubicalRadius x ≤ μ * M := fun x hx => by
    linarith [(hmB x (Or.inl (Or.inl hx))).2]
  have hout : ∀ x, K₀.b_f + δ < cubicalRadius x → τ.2.1.f x = 0 := by
    intro x hx
    by_contra h
    linarith [(hmf x h).2]
  refine ⟨hb', hrG, o1fin_round_sub hμ hμδ hBb,
    o1fin_round_sub hμ hμδ (fun x hx => hBb x (hG.hWB hx)),
    o1fin_round_sub hμ hμδ (fun x hx => hBb x (hG.hUB hx)),
    o1fin_round_sub hμ hμδ (fun x hx => by linarith [(hmB x (Or.inr hx)).2]),
    fun k => ?_, fun _ _ _ hx => hx, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine o1finNet_buf hP.hΛ (fun S => τ.2.1.buffers k ⊆ S) k (fun hk => ?_)
      (fun _ => o1fin_round_sub hμ hμδ (fun x hx => hBb x (hG.hbufB k hx)))
    have : Λ ≤ (k : ℝ) := hN₀.trans (by exact_mod_cast not_lt.mp hk)
    show τ.2.1.buffers k ⊆ ∅
    rw [hbufE k this]
  · show x ∈ τ.2.1.K
    exact hG.hcollar (show τ.1.ρc ≤ cubicalRadius x ∧ cubicalRadius x ≤ 2 * τ.1.ρc by
      rw [hρ]; exact hx)
  · show x ∈ τ.2.1.A0
    exact hG.hA0 (show cubicalRadius x = τ.1.ρc by rw [hρ]; exact hx)
  · show x ∈ τ.2.1.A1
    exact hG.hA1 (show cubicalRadius x = 2 * τ.1.ρc by rw [hρ]; exact hx)
  · exact (o1finProf_err hψ hP.hε hP.hΛ.le hδψ.le hlip hout x).trans hP.herr
  · obtain ⟨g, hg, hfg⟩ := o1finProf_ne hψ (f := ⇑τ.2.1.f) hx
    exact ⟨g, hg.le.trans hP.hδψκ, hfg⟩
  · obtain ⟨g, hg, hfg⟩ := o1finProf_pos hψ hP.hε (f := ⇑τ.2.1.f) hx
    exact ⟨g, hg.le.trans hP.hδψκ, hfg⟩

/-! ## §7. Finiteness and the theorem -/

theorem o1fin_floor_mem {B t : ℝ} (ht : |t| ≤ B) :
    ⌊t⌋ ∈ Set.Icc (-((⌈B⌉₊ + 1 : ℕ) : ℤ)) ((⌈B⌉₊ + 1 : ℕ) : ℤ) := by
  have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have h2 : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  have h3 : B ≤ ⌈B⌉₊ := Nat.le_ceil B
  have h4 := abs_le.mp ht
  constructor
  · have : ((-((⌈B⌉₊ + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (⌊t⌋ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (⌊t⌋ : ℝ) ≤ (((⌈B⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **(A2) PROVED: the finite family.** For every bound `Λ` and tolerance `κ`, finitely many admissible C7
templates (repaired contract `O1CertOKC7rS K₀`) such that every `Λ`-bounded template has a κ-close member: the net
templates (outward grid roundings of the regions, smooth grid approximants of the profile, the canonical collar,
arm ends and other regions, threshold `1/Λ`, budget `Λ`) of the bounded templates, and one trivial template. -/
theorem o1fin_holds (d : ℕ) (K₀ : T18C7Consts) : O1FinInput d K₀ := by
  intro Λ κ hΛ hκ
  obtain ⟨δ, ε, δψ, μ, M, hP⟩ := o1fin_par_exists K₀ hΛ hκ
  have hμ := hP.hμ
  have hδψμ := hP.hδψμ
  obtain ⟨ψ, hψ⟩ := o1fin_exists_pou (o1finGrid d μ M) δψ (K₀.b_f + δ) (fun x hx => by
    obtain ⟨g, hg, hxg⟩ := o1finGrid_near hμ (hx.trans hP.hR)
    exact ⟨g, hg, by linarith [hP.hμψ]⟩)
  set N₀ := ⌈Λ⌉₊ with hN₀def
  set Nv := ⌈Λ * (μ * M) / ε⌉₊ with hNvdef
  set net := fun τ => o1finNet K₀ Λ hΛ δ ε ψ N₀ τ with hnetdef
  set Bnd := {τ : T18C7Consts × (T18O1Template d × Set (Space d)) | O1TplBnd K₀ Λ τ} with hBnddef
  set F := insert (o1finTriv (d := d) K₀) (net '' Bnd) with hFdef
  -- the finite data set
  set S := {T : Set (Space d) | T ⊆ ((o1finGrid d μ M) : Set (Space d))} with hSdef
  have hS : S.Finite := (o1finGrid d μ M).finite_toSet.finite_subsets
  set Z := Set.Icc (-((Nv + 1 : ℕ) : ℤ)) ((Nv + 1 : ℕ) : ℤ) with hZdef
  set Dset : Set (O1FinData d N₀ (o1finGrid d μ M)) := S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ
    (Set.pi univ fun _ => S) ×ˢ (Set.pi univ fun _ => Z) with hDdef
  have hD : Dset.Finite :=
    hS.prod (hS.prod (hS.prod (hS.prod (hS.prod (hS.prod ((Set.Finite.pi fun _ => hS).prod
      (Set.Finite.pi fun _ => Set.finite_Icc _ _)))))))
  have hdata : ∀ τ ∈ Bnd, o1finData (o1finGrid d μ M) δ ε N₀ τ ∈ Dset := by
    intro τ hτ
    obtain ⟨-, -, -, -, hlip, -, -, -, hmf, -, -⟩ := hτ
    have hf0 : τ.2.1.f 0 = 0 := by
      by_contra h
      have := (hmf 0 h).1
      rw [o1fin_cr_zero] at this
      linarith [inv_pos.mpr hΛ]
    have hZ : ∀ g : (o1finGrid d μ M), ⌊τ.2.1.f g / ε⌋ ∈ Z := by
      intro g
      refine o1fin_floor_mem ?_
      have h1 := hlip g 0
      rw [hf0, sub_zero, sub_zero] at h1
      have h2 := o1finGrid_cr hμ g.2
      rw [abs_div, abs_of_pos hP.hε, div_le_div_iff_of_pos_right hP.hε]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hΛ.le)
    exact Set.mk_mem_prod (o1finSel_sub (o1finGrid d μ M) δ _) (Set.mk_mem_prod (o1finSel_sub (o1finGrid d μ M) δ _)
      (Set.mk_mem_prod (o1finSel_sub (o1finGrid d μ M) δ _) (Set.mk_mem_prod (o1finSel_sub (o1finGrid d μ M) δ _)
      (Set.mk_mem_prod (o1finSel_sub (o1finGrid d μ M) δ _) (Set.mk_mem_prod (o1finSel_sub (o1finGrid d μ M) δ _)
      (Set.mk_mem_prod (Set.mem_univ_pi.mpr fun i => o1finSel_sub (o1finGrid d μ M) δ _)
        (Set.mem_univ_pi.mpr hZ)))))))
  have hF : F.Finite := by
    refine ((hD.image (o1finTpl K₀ Λ hΛ δ ε ψ N₀)).insert _).subset (insert_subset_insert ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨o1finData (o1finGrid d μ M) δ ε N₀ τ, hdata τ hτ, rfl⟩
  obtain ⟨T, hT⟩ := hF.countable.exists_eq_range (insert_nonempty _ _)
  refine ⟨T, hT ▸ hF, fun k => ?_, fun τ hτ => ?_⟩
  · have hk : T k ∈ F := hT ▸ mem_range_self k
    rcases hk with h | ⟨τ, hτ, h⟩
    · rw [h]; exact o1finTriv_ok K₀
    · rw [← h]; exact o1finNet_ok hP hψ N₀ hτ
  · have hk : net τ ∈ range T := hT ▸ mem_insert_of_mem _ (mem_image_of_mem _ hτ)
    obtain ⟨k, hk⟩ := hk
    refine ⟨k, ?_⟩
    rw [hk]
    exact o1finNet_close hP hψ (Nat.le_ceil Λ) hτ

#print axioms o1finTriv_ok
#print axioms o1finNet_ok
#print axioms o1finNet_close
#print axioms o1fin_holds

/-! ## §8. Consequences for the split -/

/-- **(A) from (A1) alone**: (A2) is `o1fin_holds`. -/
theorem o1build_of_robust_all (p : Parameters) (H1 : O1BuildRobustInputAll p) : O1BuildInputAll p :=
  o1build_of_split_all p H1 (o1fin_holds p.d)

/-- **The target from (A1) and (B)**: `O1CertInputC7rS` for all inputs of field 4's O1 gate. -/
theorem o1certs_target_of_A1B (p : Parameters) (H1 : O1BuildRobustInputAll p) (HB : O1FamilyInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1certs_target_of_split3 p H1 (o1fin_holds p.d) HB

#print axioms o1build_of_robust_all
#print axioms o1certs_target_of_A1B

end PositiveQMetric
