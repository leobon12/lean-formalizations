import PositiveQMetric.S08.ClipMultiFaceDilI

/-!
# P2c-MultiFace, helper: geometry of the clips near the OUTER cube (type (O)), any number of faces

For a near-face clip of type (O) (`s08OuterNearClip`: the outer cube `cbox z (4R)` of the capped
constraint passes within `11/4` of the origin), let `S` be the set of coordinates whose outer face is
near (`4R − 11/4 < |z_k|`; nonempty) and `σ_k = ±1` the sign of `z_k`. Near the origin the cubically
buffered working set is the convex corner `{σ_k (x_k − c_k) ≥ 0, k ∈ S}` with apex `c_k =
σ_k (|z_k| − 4R − δ)` (`k ∈ S`); the other coordinates of the centre are pushed to `±23/8`
(P2a's `s08Push`). So the clip contains, around the centre `c`, the translated orthant template
`s08BandK 4 5 (1/8) ∩ s08Orthant S σ`, and every point of the clip in the test band lies in the
orthant: P2a's one-face geometry with `{i}` replaced by `S` (one corner for every number of near
faces; the corner is convex, so no cube exterior is needed).

Dilation by `λ⁻¹ ∈ [1, 2]` is handled as in P2a2: a grid of template scales `m_k = 1 + k/20`
(`s08mf_grid`) and the dilated template conditions (`s08mf_dil_template`); the deterministic chain
`s08mf_dilCore_le_code` bounds the dilated clip core by the template core of the translated field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-! ### Signs, near set, centre -/

/-- The sign vector of a Boolean vector. -/
def s08mfSg (b : Fin d → Bool) : Fin d → ℤ := fun k => if b k then 1 else -1

theorem s08mfSg_isSignVec (S : Finset (Fin d)) (b : Fin d → Bool) : IsSignVec S (s08mfSg b) := by
  intro k _
  unfold s08mfSg
  cases b k <;> simp

/-- The sign `σ_k` of `z_k` (`+1` at `0`). -/
def s08mfSigma (z : Space d) (k : Fin d) : ℝ := if 0 ≤ z k then 1 else -1

theorem s08mfSigma_cases (z : Space d) (k : Fin d) : s08mfSigma z k = 1 ∨ s08mfSigma z k = -1 := by
  unfold s08mfSigma; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem s08mfSigma_abs (z : Space d) (k : Fin d) : |z k| = s08mfSigma z k * z k := by
  unfold s08mfSigma; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem s08mfSg_sigma (z : Space d) (k : Fin d) :
    ((s08mfSg (fun k => decide (0 ≤ z k)) k : ℤ) : ℝ) = s08mfSigma z k := by
  unfold s08mfSg s08mfSigma
  by_cases h : 0 ≤ z k <;> simp [h]

/-- The coordinates whose outer face is near. -/
def s08mfNearO (z : Space d) (R : ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun k => 4 * R - 11 / 4 < |z k|

theorem mem_s08mfNearO {z : Space d} {R : ℝ} {k : Fin d} :
    k ∈ s08mfNearO z R ↔ 4 * R - 11 / 4 < |z k| := by
  simp [s08mfNearO]

/-- The centre of the corner template: the apex on the near faces, the push elsewhere. -/
def s08mfCentreO (z : Space d) (R δ : ℝ) : Space d :=
  WithLp.toLp 2 (fun k => if k ∈ s08mfNearO z R then s08mfSigma z k * (|z k| - 4 * R - δ)
    else s08Push (z k))

theorem s08mfCentreO_apply (z : Space d) (R δ : ℝ) (k : Fin d) :
    s08mfCentreO z R δ k = if k ∈ s08mfNearO z R then s08mfSigma z k * (|z k| - 4 * R - δ)
      else s08Push (z k) := rfl

/-! ### Scalar facts on one near coordinate -/

theorem s08mf_O_coord {σ zk yk R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hz : |zk| = σ * zk)
    (h1 : 4 * R - 11 / 4 < |zk|) (h2 : |zk| ≤ 4 * R + 1) (hy : 0 ≤ σ * yk) (hyb : |yk| ≤ 41 / 8)
    (hR : 63 ≤ 8 * R) :
    |σ * (|zk| - 4 * R) + yk| ≤ 64 ∧ |σ * (|zk| - 4 * R) + yk - zk| ≤ 4 * R ∧
      (31 / 8 ≤ |yk| → 1 ≤ |σ * (|zk| - 4 * R) + yk|) ∧
      R / 4 ≤ |σ * (|zk| - 4 * R) + yk - zk| := by
  rcases hσ with rfl | rfl
  · rw [one_mul] at hz hy
    rw [abs_of_nonneg hy] at hyb ⊢
    rw [hz] at h1 h2 ⊢
    refine ⟨?_, ?_, fun h => ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith
  · have hy' : yk ≤ 0 := by linarith
    rw [abs_of_nonpos hy'] at hyb ⊢
    rw [hz] at h1 h2 ⊢
    refine ⟨?_, ?_, fun h => ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [le_abs]; right; linarith
    · rw [le_abs]; left; linarith

theorem s08mf_O_orth {σ zk yk wk R δ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hz : |zk| = σ * zk)
    (hw : |wk - zk| ≤ 4 * R) (huw : |σ * (|zk| - 4 * R - δ) + yk - wk| ≤ δ) : 0 ≤ σ * yk := by
  rw [abs_le] at hw huw
  rcases hσ with rfl | rfl
  · rw [one_mul] at hz ⊢
    rw [hz] at huw
    linarith [huw.1, hw.1]
  · rw [hz] at huw
    linarith [huw.2, hw.2]

/-! ### The template conditions at scale one -/

theorem s08mf_O_centre_abs {z : Space d} {R δ : ℝ} (hO : ∀ k, |z k| ≤ 4 * R + 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) (k : Fin d) : |s08mfCentreO z R δ k| ≤ 23 / 8 := by
  rw [s08mfCentreO_apply]
  split_ifs with hk
  · rw [mem_s08mfNearO] at hk
    have hok := hO k
    rcases s08mfSigma_cases z k with h | h <;> rw [h]
    · rw [one_mul, abs_le]; constructor <;> linarith
    · rw [neg_one_mul, abs_neg, abs_le]; constructor <;> linarith
  · exact (abs_s08Push _).le

/-- **Type (O): the translated corner template lies in the buffered clip, and every point of the
buffered clip lies in the corner.** -/
theorem s08mf_O_geom1 {z : Space d} {R δ : ℝ} (hR : 63 ≤ 8 * R) (hδ0 : 0 < δ)
    (hO : ∀ k, |z k| ≤ 4 * R + 1) {i : Fin d} (hi : 4 * R - 11 / 4 < |z i|) :
    (∀ y ∈ s08BandK (4 : ℝ) 5 (1 / 8) ∩
        s08Orthant (s08mfNearO z R) (s08mfSg (fun k => decide (0 ≤ z k))),
      s08mfCentreO z R δ + y ∈ cubThick δ (t21r4UnitRegion z R)) ∧
    (∀ x, s08mfCentreO z R δ + x ∈ cubThick δ (t21r4UnitRegion z R) →
      x ∈ s08Orthant (s08mfNearO z R) (s08mfSg (fun k => decide (0 ≤ z k)))) := by
  have hRpos : 0 < R := by linarith
  set S := s08mfNearO z R with hSdef
  set c := s08mfCentreO z R δ with hcdef
  have hcS : ∀ k, k ∈ S → c k = s08mfSigma z k * (|z k| - 4 * R - δ) := fun k hk => by
    rw [hcdef, s08mfCentreO_apply, if_pos hk]
  have hcN : ∀ k, k ∉ S → c k = s08Push (z k) := fun k hk => by
    rw [hcdef, s08mfCentreO_apply, if_neg hk]
  have horth : ∀ y : Space d, y ∈ s08Orthant S (s08mfSg (fun k => decide (0 ≤ z k))) ↔
      ∀ k ∈ S, 0 ≤ s08mfSigma z k * y k := fun y => by
    simp only [s08Orthant, mem_setOf_eq, s08mfSg_sigma]
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨hyB, hyO⟩ := hy
    obtain ⟨hyb, m, hym⟩ := s08mf_mem_bandK hyB
    rw [horth] at hyO
    have hyb' : ∀ k, |y k| ≤ 41 / 8 := fun k => by linarith [hyb k]
    set w : Space d := WithLp.toLp 2 (fun k => if k ∈ S then s08mfSigma z k * (|z k| - 4 * R) + y k
      else s08Push (z k) + y k) with hwdef
    have hwS : ∀ k, k ∈ S → w k = s08mfSigma z k * (|z k| - 4 * R) + y k := fun k hk => by
      show (if k ∈ S then _ else _) = _; rw [if_pos hk]
    have hwN : ∀ k, k ∉ S → w k = s08Push (z k) + y k := fun k hk => by
      show (if k ∈ S then _ else _) = _; rw [if_neg hk]
    have hcoord := fun (k : Fin d) (hk : k ∈ S) =>
      s08mf_O_coord (s08mfSigma_cases z k) (s08mfSigma_abs z k) (mem_s08mfNearO.mp hk)
        (hO k) (hyO k hk) (hyb' k) hR
    rw [s08mf_mem_cubThick_iff hδ0.le]
    refine ⟨w, s08_mem_unitRegion_of hRpos (fun k => ?_) ⟨m, ?_⟩ ⟨i, ?_⟩ (fun k => ?_),
      fun k => ?_⟩
    · by_cases hk : k ∈ S
      · rw [hwS k hk]; exact (hcoord k hk).1
      · rw [hwN k hk]
        linarith [abs_add_le (s08Push (z k)) (y k), abs_s08Push (z k), hyb' k]
    · by_cases hk : m ∈ S
      · rw [hwS m hk]; exact (hcoord m hk).2.2.1 (by linarith)
      · rw [hwN m hk]
        linarith [s08_push_add_abs_ge (z m) (y m)]
    · have hiS : i ∈ S := mem_s08mfNearO.mpr hi
      rw [hwS i hiS]; exact (hcoord i hiS).2.2.2
    · by_cases hk : k ∈ S
      · rw [hwS k hk]; exact (hcoord k hk).2.1
      · rw [hwN k hk]
        have hzk : |z k| ≤ 4 * R - 11 / 4 := by
          have := mt mem_s08mfNearO.mpr hk
          push Not at this; exact this
        refine (s08_push_abs_le (z k) (y k) (41 / 8) (hyb' k)).trans (max_le ?_ ?_) <;> linarith
    · rw [PiLp.add_apply]
      by_cases hk : k ∈ S
      · rw [hcS k hk, hwS k hk]
        rw [show s08mfSigma z k * (|z k| - 4 * R - δ) + y k - (s08mfSigma z k * (|z k| - 4 * R) + y k) = -(s08mfSigma z k * δ) by
          ring, abs_neg, abs_mul, abs_of_pos hδ0]
        rcases s08mfSigma_cases z k with h | h <;> rw [h] <;> norm_num
      · rw [hcN k hk, hwN k hk, sub_self, abs_zero]; exact hδ0.le
  · rw [horth]
    intro k hk
    obtain ⟨w, hwK, hcw⟩ := (s08mf_mem_cubThick_iff hδ0.le).mp hx
    have hzw := (s08_of_mem_unitRegion hRpos hwK).1 k
    have hd := hcw k
    rw [PiLp.add_apply, hcS k hk] at hd
    exact s08mf_O_orth (s08mfSigma_cases z k) (s08mfSigma_abs z k) hzw hd

/-- **Hole, cubical buffers** (any centre with `|c|_∞ ≤ 23/8`). -/
theorem s08mf_hole1 {c : Space d} (hc : ∀ k, |c k| ≤ 23 / 8) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) {y : Space d} (hy : c + y ∈ cubThick δ (cbox (0 : Space d) 1)) :
    y ∈ cbox (0 : Space d) 4 := by
  intro k
  have h := t131mbq_cubThick_cbox_subset hδ0 hy k
  have hck := hc k
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply] at h ⊢
  rw [abs_le] at h hck ⊢
  constructor <;> linarith

/-- **Outer set, cubical buffers** (any centre with `|c|_∞ ≤ 23/8`). -/
theorem s08mf_outer1 {c : Space d} (hc : ∀ k, |c k| ≤ 23 / 8) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) {y : Space d}
    (hy : c + y ∉ (cubThick δ (obox (0 : Space d) 64)ᶜ)ᶜ) : ∃ k, 5 ≤ |y k| := by
  have hy' : c + y ∈ cubThick δ (obox (0 : Space d) 64)ᶜ := not_not.mp hy
  obtain ⟨w, hw, hcw⟩ := (s08mf_mem_cubThick_iff hδ0).mp hy'
  have hw' : ∃ k, 64 ≤ |w k| := by
    by_contra h
    push Not at h
    exact hw fun k => by
      simp only [PiLp.zero_apply, sub_zero]
      exact h k
  obtain ⟨k, hk⟩ := hw'
  refine ⟨k, ?_⟩
  have h1 := hcw k
  have h2 := hc k
  rw [PiLp.add_apply] at h1
  have h3 := abs_sub_abs_le_abs_sub (w k) (c k + y k)
  rw [abs_sub_comm] at h3
  have h4 := abs_add_le (c k) (y k)
  linarith

/-! ### Dilation -/

theorem s08mf_mem_preimage_dil {A : Set (Space d)} {c x : Space d} {lam : ℝ} (hlam : lam ≠ 0) :
    x ∈ (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • A) ↔ c + lam • x ∈ A := by
  show lam⁻¹ • c + x ∈ lam⁻¹ • A ↔ _
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hlam), inv_inv, smul_add, smul_smul,
    mul_inv_cancel₀ hlam, one_smul]

theorem s08mf_abs_smul_apply {lam : ℝ} (hlam : 0 < lam) (x : Space d) (k : Fin d) :
    |(lam • x) k| = lam * |x k| := by
  show |lam * x k| = _
  rw [abs_mul, abs_of_pos hlam]

theorem s08mf_orthant_smul {lam : ℝ} (hlam : 0 < lam) {x : Space d} {S : Finset (Fin d)}
    {sg : Fin d → ℤ} : lam • x ∈ s08Orthant S sg ↔ x ∈ s08Orthant S sg := by
  simp only [s08Orthant, mem_setOf_eq]
  refine forall₂_congr fun i _ => ?_
  show 0 ≤ (sg i : ℝ) * (lam * x i) ↔ _
  rw [show (sg i : ℝ) * (lam * x i) = lam * ((sg i : ℝ) * x i) by ring]
  exact mul_nonneg_iff_of_pos_left hlam

/-- **The dilated template conditions** (P2a2's `s08ofd_dil_template` with the orthant `S`). -/
theorem s08mf_dil_template {Kb Hb Ob : Set (Space d)} {c : Space d} {S : Finset (Fin d)}
    {sg : Fin d → ℤ} {lam m : ℝ} (hlam : 0 < lam) (hμ1 : 19 / 20 ≤ m * lam)
    (hμ2 : m * lam ≤ 1)
    (hT1 : ∀ y ∈ s08BandK (4 : ℝ) 5 (1 / 8) ∩ s08Orthant S sg, c + y ∈ Kb)
    (hB1 : ∀ y, c + y ∈ Kb → y ∈ s08TestBand (4 : ℝ) 5 → y ∈ s08Orthant S sg)
    (hH1 : ∀ y, c + y ∈ Hb → y ∈ cbox (0 : Space d) 4)
    (hO1 : ∀ y, c + y ∉ Ob → ∃ k, 5 ≤ |y k|) :
    (s08BandK (17 * m / 4) (19 * m / 4) (m / 16) ∩ s08Orthant S sg ⊆
      (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • Kb)) ∧
    (∀ x ∈ (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • Kb),
      x ∈ s08TestBand (17 * m / 4) (19 * m / 4) → x ∈ s08Orthant S sg) ∧
    (∀ x ∈ (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • Kb),
      x ∈ (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • Hb) →
        x ∈ cbox (0 : Space d) (17 * m / 4)) ∧
    (∀ x ∈ (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • Kb),
      x ∉ (Homeomorph.addLeft (lam⁻¹ • c)) ⁻¹' (lam⁻¹ • Ob) →
        x ∉ obox (0 : Space d) (19 * m / 4)) := by
  have hl0 : lam ≠ 0 := hlam.ne'
  refine ⟨fun x hx => ?_, fun x hx hxB => ?_, fun x _ hx => ?_, fun x _ hx => ?_⟩
  · obtain ⟨hxB, hxO⟩ := hx
    obtain ⟨hb1, k, hb2⟩ := s08mf_mem_bandK hxB
    rw [s08mf_mem_preimage_dil hl0]
    refine hT1 _ ⟨?_, (s08mf_orthant_smul hlam).mpr hxO⟩
    refine ⟨fun l => ?_, fun h => ?_⟩
    · simp only [PiLp.zero_apply, sub_zero]
      rw [s08mf_abs_smul_apply hlam]
      have h := mul_le_mul_of_nonneg_left (hb1 l) hlam.le
      have he : lam * (19 * m / 4 + m / 16) = 77 / 16 * (m * lam) := by ring
      linarith
    · have := h k
      simp only [PiLp.zero_apply, sub_zero] at this
      rw [s08mf_abs_smul_apply hlam] at this
      have h' := mul_le_mul_of_nonneg_left hb2 hlam.le
      have he : lam * (17 * m / 4 - m / 16) = 67 / 16 * (m * lam) := by ring
      linarith
  · rw [s08mf_mem_preimage_dil hl0] at hx
    rw [← s08mf_orthant_smul hlam]
    obtain ⟨hb1, k, hb2⟩ := hxB
    refine hB1 _ hx ⟨fun l => ?_, k, ?_⟩
    · rw [s08mf_abs_smul_apply hlam]
      have h := mul_le_mul_of_nonneg_left (hb1 l) hlam.le
      have he : lam * (19 * m / 4) = 19 / 4 * (m * lam) := by ring
      linarith
    · rw [s08mf_abs_smul_apply hlam]
      have h := mul_le_mul_of_nonneg_left hb2 hlam.le
      have he : lam * (17 * m / 4) = 17 / 4 * (m * lam) := by ring
      linarith
  · rw [s08mf_mem_preimage_dil hl0] at hx
    have h4 := hH1 _ hx
    intro k
    have h := h4 k
    simp only [PiLp.zero_apply, sub_zero] at h ⊢
    rw [s08mf_abs_smul_apply hlam] at h
    have he : lam * (17 * m / 4) = 17 / 4 * (m * lam) := by ring
    have h' : lam * |x k| ≤ lam * (17 * m / 4) := by linarith
    exact le_of_mul_le_mul_left h' hlam
  · rw [s08mf_mem_preimage_dil hl0] at hx
    obtain ⟨k, hk⟩ := hO1 _ hx
    intro hxo
    have h := hxo k
    simp only [PiLp.zero_apply, sub_zero] at h
    rw [s08mf_abs_smul_apply hlam] at hk
    have h' := mul_lt_mul_of_pos_left h hlam
    have he : lam * (19 * m / 4) = 19 / 4 * (m * lam) := by ring
    linarith

/-- The template scales `m_k = 1 + k/20`. -/
def s08mfM (k : Fin 21) : ℝ := 1 + ((k : ℕ) : ℝ) / 20

theorem s08mfM_pos (k : Fin 21) : 0 < s08mfM k := by
  unfold s08mfM
  positivity

/-- **Finitely many template scales** (P2a2's grid): `19/20 ≤ m_k λ ≤ 1` for some `k < 21`. -/
theorem s08mf_grid {lam : ℝ} (hlam : lam ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ k : Fin 21, 19 / 20 ≤ s08mfM k * lam ∧ s08mfM k * lam ≤ 1 := by
  obtain ⟨hl1, hl2⟩ := hlam
  have hlam0 : 0 < lam := by linarith
  set s := lam⁻¹ with hsdef
  have hsl : s * lam = 1 := inv_mul_cancel₀ hlam0.ne'
  have hs1 : 1 ≤ s := by rw [hsdef]; exact one_le_inv₀ hlam0 |>.mpr hl2
  have hs2 : s ≤ 2 := by
    rw [hsdef, inv_le_comm₀ hlam0 two_pos]
    linarith
  set n := ⌊20 * (s - 1)⌋₊ with hndef
  have hfl1 : (n : ℝ) ≤ 20 * (s - 1) := Nat.floor_le (by linarith)
  have hfl2 : 20 * (s - 1) < n + 1 := Nat.lt_floor_add_one _
  have hn : n < 21 := by
    have : (n : ℝ) < 21 := by linarith
    exact_mod_cast this
  refine ⟨⟨n, hn⟩, ?_, ?_⟩
  · show 19 / 20 ≤ (1 + (n : ℝ) / 20) * lam
    have h1 : s - 1 / 20 < 1 + (n : ℝ) / 20 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hlam0
    have h3 : (s - 1 / 20) * lam = 1 - lam / 20 := by rw [sub_mul, hsl]; ring
    linarith
  · show (1 + (n : ℝ) / 20) * lam ≤ 1
    have h1 : 1 + (n : ℝ) / 20 ≤ s := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlam0.le
    linarith

/-- **S15's core excess is antitone in the relative coefficient.** -/
theorem s08mf_localCoreExcess_anti (ρ : Space d → Space d → ℝ≥0∞) (K hole outer : Set (Space d))
    {ε ε' : ℝ} (h : ε' ≤ ε) (s : ℝ) :
    localCoreExcess ρ K hole outer ε s ≤ localCoreExcess ρ K hole outer ε' s := by
  unfold localCoreExcess
  refine iSup₂_mono fun x _ => ?_
  unfold coreExcessValue
  exact ENNReal.div_le_div_right
    (tsub_le_tsub_left (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl) _) _

/-- **The deterministic chain for one dilated clip** (P2a2's `s08ofd_dilCore_le_code` with the
orthant `S`): the core of the dilated sets is at most the template core of
`band(17m/4, 19m/4, m/16) ∩ s08Orthant S sg` at the translated field `Y(λ⁻¹ c + ·)`. -/
theorem s08mf_dilCore_le_code (E : ExtMetric (Space d)) {ξ : ℝ} (Y : C(Space d, ℝ))
    (hE : ∀ x y, E (x, y) = weightedDistanceIn ξ Y univ x y) {Kb Hb Ob : Set (Space d)}
    {c : Space d} {S : Finset (Fin d)} {sg : Fin d → ℤ} {lam m : ℝ} (hlam : 0 < lam)
    (hμ1 : 19 / 20 ≤ m * lam) (hμ2 : m * lam ≤ 1)
    (hT1 : ∀ y ∈ s08BandK (4 : ℝ) 5 (1 / 8) ∩ s08Orthant S sg, c + y ∈ Kb)
    (hB1 : ∀ y, c + y ∈ Kb → y ∈ s08TestBand (4 : ℝ) 5 → y ∈ s08Orthant S sg)
    (hH1 : ∀ y, c + y ∈ Hb → y ∈ cbox (0 : Space d) 4)
    (hO1 : ∀ y, c + y ∉ Ob → ∃ k, 5 ≤ |y k|) (ε : ℝ) :
    localCoreExcess (localRho E (lam⁻¹ • Kb)) (lam⁻¹ • Kb) (lam⁻¹ • Hb) (lam⁻¹ • Ob) ε 1 ≤
      s08OrthCoreCode (17 * m / 4) (19 * m / 4) (m / 16) S sg ε
        (s08FieldDistEpi ξ (s08ShiftField (lam⁻¹ • c) Y)) := by
  have hm : 0 < m := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨hT, hB, hH, hO⟩ := s08mf_dil_template hlam hμ1 hμ2 hT1 hB1 hH1 hO1
  rw [s08_core_comap E (Homeomorph.addLeft (lam⁻¹ • c))]
  refine (s08_core_le_orth _ (by linarith : 17 * m / 4 < 19 * m / 4)
    (by positivity : 0 < m / 16) ε hT hB hH hO).trans (le_of_eq ?_)
  exact s08_orthCore_comap_eq_code E Y hE (lam⁻¹ • c) _ _ _ S sg ε

end PositiveQMetric

#print axioms PositiveQMetric.s08mf_O_coord
#print axioms PositiveQMetric.s08mf_O_geom1
#print axioms PositiveQMetric.s08mf_dil_template
#print axioms PositiveQMetric.s08mf_grid
#print axioms PositiveQMetric.s08mf_dilCore_le_code
