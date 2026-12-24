import AlmostSureLFPP.JonMain
import AlmostSureLFPP.LowSite
import NonposCharge.Proofs.S11FinC

/-!
# Steps B4r, B4j, the deterministic part: arms of `A_32(0)` are joined at a small multiple of their lengths

* `sup z x = |x - z|` (maximum norm); `exists_crossing` is the lemma of `OrtCurve.lean` (step J21), copied because that file is not finished.
* `exists_thin`: a curve which crosses `K` thin shells has a piece of length `≤ len/K` which crosses one of them.
* `touch`: two curves which both cross `A_r(z)`, a shell with contact, are joined there.
* `join_arms`: an arm of `A_32(0)` has a short piece near `|x| ∈ [32,40]`, the other arm has one near `|x| ∈ [56,64]`; at both places there is a shell with contact, and one curve between two small cubes crosses both shells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.Bind (intDist_triangle isCurve_sub len_mono intDist_le_len_sub isCurve_reverse len_reverse')
open HigherDimLFPP.DGZ (cbox obox latPt roundLat abs_latPt_roundLat_sub_lt abs_latPt_roundLat_le latPt_apply)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Rot
open Skel
variable {d : ℕ}

/-! ### The maximum norm -/

/-- `|x - z|` in the maximum norm -/
def sup (z x : Space d) : ℝ := ‖fun i => x i - z i‖

theorem mem_cbox_iff {z x : Space d} {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox z r ↔ sup z x ≤ r := by
  rw [sup, pi_norm_le_iff_of_nonneg hr]; rfl

theorem mem_obox_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ obox z r ↔ sup z x < r := by
  rw [sup, pi_norm_lt_iff hr]; rfl

theorem mem_lsph_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ lsph z r ↔ sup z x = r :=
  ⟨fun h => le_antisymm ((mem_cbox_iff hr.le).1 h.1) (not_lt.1 fun h' => h.2 ((mem_obox_iff hr).2 h')),
    fun h => ⟨(mem_cbox_iff hr.le).2 h.le, fun h' => ((mem_obox_iff hr).1 h').ne h⟩⟩

theorem mem_shl_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ shl z r ↔ r ≤ sup z x ∧ sup z x ≤ 2 * r := by
  rw [shl, Set.mem_sdiff, mem_cbox_iff (by linarith), mem_obox_iff hr, not_lt, and_comm]

theorem mem_buf_iff {z x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ buf z r ↔ 3 / 4 * r < sup z x ∧ sup z x < 9 / 4 * r := by
  rw [buf, Set.mem_sdiff, mem_cbox_iff (by linarith), mem_obox_iff (by linarith), not_le, and_comm]

theorem continuousOn_sup {P : ℝ → Space d} {S : Set ℝ} (hP : ContinuousOn P S) (z : Space d) : ContinuousOn (fun t => sup z (P t)) S :=
  (continuousOn_pi.2 fun i => ((PiLp.continuous_apply 2 _ i).comp_continuousOn hP).sub continuousOn_const).norm

theorem sup_triangle (x y z : Space d) : sup z x ≤ sup y x + sup z y := by
  refine (norm_add_le (fun i => x i - y i) (fun i => y i - z i)).trans' (le_of_eq ?_)
  unfold sup; congr 1; funext i; simp

theorem sup_comm (x y : Space d) : sup x y = sup y x := by
  unfold sup; rw [← norm_neg]; congr 1; funext i; simp

/-- the open shell `buf 0 32` is connected -/
theorem isConnected_buf (hd : 2 ≤ d) : IsConnected (buf (0 : Space d) 32) := by
  have hs : ∀ a b : ℝ, 24 < a → a ≤ b → b < 72 → IsConnected (cbox (0 : Space d) b \ obox 0 a) ∧ cbox (0 : Space d) b \ obox 0 a ⊆ buf 0 32 := fun a b h1 h2 h3 =>
    ⟨isConnected_shell_S11Fin hd (by linarith) h2, fun x hx => (mem_buf_iff (by norm_num)).2
      ⟨by have := not_lt.1 fun h => hx.2 ((mem_obox_iff (by linarith)).2 h); linarith, by have := (mem_cbox_iff (by linarith)).1 hx.1; linarith⟩⟩
  obtain ⟨h1, h2⟩ := hs 32 32 (by norm_num) le_rfl (by norm_num)
  refine ⟨h1.nonempty.mono h2, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
  rw [mem_buf_iff (by norm_num)] at hx hy
  obtain ⟨h3, h4⟩ := hs (min (sup 0 x) (sup 0 y)) (max (sup 0 x) (sup 0 y)) (lt_min (by linarith) (by linarith)) min_le_max (max_lt (by linarith) (by linarith))
  have h0 : 0 < min (sup 0 x) (sup 0 y) := lt_min (by linarith) (by linarith)
  exact ⟨_, h4, ⟨(mem_cbox_iff (h0.le.trans min_le_max)).2 (le_max_left _ _), fun h => (min_le_left _ _).not_gt ((mem_obox_iff h0).1 h)⟩,
    ⟨(mem_cbox_iff (h0.le.trans min_le_max)).2 (le_max_right _ _), fun h => (min_le_right _ _).not_gt ((mem_obox_iff h0).1 h)⟩, h3.isPreconnected⟩

/-- a mesh point within `2^{-m}/100` of `x`, not farther from the origin -/
theorem exists_mesh (m : ℕ) (x : Space d) : ∃ z ∈ mesh d m, sup z x ≤ rad m / 100 ∧ sup 0 z ≤ sup 0 x := by
  have hs : 0 < (rad m : ℝ) / 100 := div_pos (rad m).2 (by norm_num)
  refine ⟨latPt ((rad m : ℝ) / 100) (roundLat ((rad m : ℝ) / 100) x), ⟨_, fun i => (latPt_apply _ _ i).trans (mul_comm _ _)⟩, (mem_cbox_iff hs.le).1 fun i => ?_, ?_⟩
  · rw [abs_sub_comm]; exact (abs_latPt_roundLat_sub_lt hs x i).le
  · refine (mem_cbox_iff (norm_nonneg _)).1 fun i => ?_
    rw [PiLp.zero_apply, sub_zero]
    refine (abs_latPt_roundLat_le hs x i).trans ?_
    have := (mem_cbox_iff (z := 0) (x := x) (norm_nonneg _)).2 le_rfl i
    rwa [PiLp.zero_apply, sub_zero] at this

/-! ### Pieces of curves -/

theorem exists_crossing {g : ℝ → ℝ} {u v r₁ r₂ : ℝ} (hg : ContinuousOn g (Icc u v)) (huv : u ≤ v) (hr : r₁ < r₂) (h₁ : g u ≤ r₁) (h₂ : r₂ ≤ g v) :
    ∃ a b, u ≤ a ∧ a < b ∧ b ≤ v ∧ g a = r₁ ∧ g b = r₂ ∧ ∀ t ∈ Icc a b, r₁ ≤ g t ∧ g t ≤ r₂ := by
  have hK : IsCompact (Icc u v ∩ g ⁻¹' Ici r₂) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨b, ⟨hb, hgb⟩, hbmin⟩ := hK.exists_isLeast ⟨v, ⟨huv, le_rfl⟩, h₂⟩
  have hg' : ContinuousOn g (Icc u b) := hg.mono (Icc_subset_Icc le_rfl hb.2)
  have hK' : IsCompact (Icc u b ∩ g ⁻¹' Iic r₁) := isCompact_Icc.of_isClosed_subset (hg'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a, ⟨ha, hga⟩, hamax⟩ := hK'.exists_isGreatest ⟨u, ⟨le_rfl, hb.1⟩, h₁⟩
  simp only [mem_preimage, mem_Ici, mem_Iic] at hgb hga
  have hab : a < b := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have hsub : Icc a b ⊆ Icc u b := Icc_subset_Icc ha.1 le_rfl
  have hivt := intermediate_value_Icc hab.le (hg'.mono hsub)
  have k₁ : ∀ t ∈ Icc a b, g t ≤ r₁ → t = a := fun t ht h => le_antisymm (hamax ⟨hsub ht, h⟩) ht.1
  have k₂ : ∀ t ∈ Icc a b, r₂ ≤ g t → t = b := fun t ht h => le_antisymm ht.2 (hbmin ⟨⟨(hsub ht).1, ht.2.trans hb.2⟩, h⟩)
  have ga : g a = r₁ := by
    obtain ⟨c, hc, hgc⟩ := hivt ⟨hga, by linarith⟩
    rw [← k₁ c hc hgc.le, hgc]
  have gb : g b = r₂ := by
    obtain ⟨c, hc, hgc⟩ := hivt ⟨by linarith, hgb⟩
    rw [← k₂ c hc hgc.ge, hgc]
  refine ⟨a, b, ha.1, hab, hb.2, ga, gb, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra h
    exact h (by rw [k₁ t ht (not_le.1 h).le, ga])
  · by_contra h
    exact h (by rw [k₂ t ht (not_le.1 h).le, gb])

/-- **Thin shells**: if `g` runs from `≤ α` to `≥ α + Kδ` along `P|[u,v]`, there is a piece on which `g` grows by `δ`, starts in `[α, α+Kδ]`, and which has at most `1/K` of the length. -/
theorem exists_thin (F : ExtMetric (Space d)) (P : ℝ → Space d) {g : ℝ → ℝ} {u α δ : ℝ} (hδ : 0 < δ) (h₁ : g u ≤ α) (K : ℕ) (hK : 1 ≤ K) :
    ∀ v, u ≤ v → ContinuousOn g (Icc u v) → F.len P u v ≠ ∞ → α + K * δ ≤ g v →
      ∃ s t, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ α ≤ g s ∧ g s ≤ α + K * δ ∧ g s + δ ≤ g t ∧ K * (F.len P s t).toReal ≤ (F.len P u v).toReal := by
  induction K, hK using Nat.le_induction with
  | base =>
    intro v huv hg hL h2
    rw [Nat.cast_one, one_mul] at h2 ⊢
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc huv hg ⟨h₁, by linarith⟩
    exact ⟨s, v, hs.1, hs.2, le_rfl, hgs.ge, by linarith, by linarith, by rw [one_mul]; exact ENNReal.toReal_mono hL (len_mono F P hs.1 le_rfl)⟩
  | succ K hK ih =>
    intro v huv hg hL h2
    have hK0 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
    push_cast at h2 ⊢
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc huv hg (show α + K * δ ∈ Icc (g u) (g v) from ⟨by nlinarith, by nlinarith⟩)
    have f1 : F.len P u c ≠ ∞ := ne_top_of_le_ne_top hL (len_mono F P le_rfl hc.2)
    have f2 : F.len P c v ≠ ∞ := ne_top_of_le_ne_top hL (len_mono F P hc.1 le_rfl)
    have hadd : (F.len P u c).toReal + (F.len P c v).toReal = (F.len P u v).toReal := by rw [← ENNReal.toReal_add f1 f2, F.len_add P hc.1 hc.2]
    by_cases h : (K + 1) * (F.len P c v).toReal ≤ (F.len P u v).toReal
    · exact ⟨c, v, hc.1, hc.2, le_rfl, by rw [hgc]; nlinarith, by rw [hgc]; nlinarith, by rw [hgc]; linarith, h⟩
    · obtain ⟨s, t, a1, a2, a3, a4, a5, a6, a7⟩ := ih c hc.1 (hg.mono (Icc_subset_Icc le_rfl hc.2)) f1 hgc.ge
      refine ⟨s, t, a1, a2, a3.trans hc.2, a4, by linarith, a6, ?_⟩
      have h3 : (K : ℝ) * ((K + 1) * (F.len P s t).toReal) ≤ K * (F.len P u v).toReal := by nlinarith
      exact le_of_mul_le_mul_left h3 (by linarith)

/-- `P|[a,b]` is a curve of finite length with one end in `Q_r(z)` and the other outside the interior of `Q_{2r}(z)` -/
structure Pass (F : ExtMetric (Space d)) (z : Space d) (r : ℝ) (P : ℝ → Space d) (a b : ℝ) : Prop where
  curve : F.IsCurve P a b
  finite : F.len P a b ≠ ∞
  ends : (sup z (P a) ≤ r ∧ 2 * r ≤ sup z (P b)) ∨ (sup z (P b) ≤ r ∧ 2 * r ≤ sup z (P a))

variable {F : ExtMetric (Space d)}

theorem Pass.exists_arm (hF : EucCont F) {z : Space d} {r : ℝ} (hr : 0 < r) {P : ℝ → Space d} {a b : ℝ} (h : Pass F z r P a b) :
    ∃ (P' : ℝ → Space d) (a' b' : ℝ), IsArm F z r P' a' b' ∧ tr P' a' b' ⊆ tr P a b ∧ F.len P' a' b' ≤ F.len P a b := by
  have key : ∀ {R : ℝ → Space d}, F.IsCurve R a b → F.len R a b ≠ ∞ → sup z (R a) ≤ r → 2 * r ≤ sup z (R b) →
      ∃ a' b', IsArm F z r R a' b' ∧ tr R a' b' ⊆ tr R a b ∧ F.len R a' b' ≤ F.len R a b := fun {R} hR hL h1 h2 => by
    obtain ⟨s, t, a1, a2, a3, a4, a5, a6⟩ := exists_crossing (continuousOn_sup (hF R a b hR hL) z) hR.1 (by linarith : r < 2 * r) h1 h2
    exact ⟨s, t, ⟨⟨isCurve_sub hR a1 a2.le a3, ne_top_of_le_ne_top hL (len_mono F R a1 a3), fun u hu => (mem_shl_iff hr).2 (a6 u hu)⟩,
      (mem_lsph_iff hr).2 a4, (mem_lsph_iff (by linarith)).2 a5⟩, image_mono (Icc_subset_Icc a1 a3), len_mono F R a1 a3⟩
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a', b', h3⟩ := key h.curve h.finite h1 h2
    exact ⟨P, a', b', h3⟩
  · have e : F.len (fun s => P (a + b - s)) a b = F.len P a b := by
      rw [len_reverse' F P (a + b) h.curve.1]; congr 1 <;> ring
    obtain ⟨a', b', h3, h4, h5⟩ := key (isCurve_reverse h.curve) (by rw [e]; exact h.finite) (by simpa using h1) (by simpa using h2)
    refine ⟨_, a', b', h3, h4.trans ?_, h5.trans e.le⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨a + b - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

/-- Two curves which cross a shell with contact are joined in its buffer. -/
theorem touch (hF : EucCont F) {z : Space d} {r C : ℝ} (hr : 0 < r) (hC : Contact F z r C) {U : Set (Space d)} (hU : buf z r ⊆ U) {P Q : ℝ → Space d} {a b s t : ℝ}
    (hP : Pass F z r P a b) (hQ : Pass F z r Q s t) : intSetDist F U (tr P a b) (tr Q s t) ≤ ENNReal.ofReal C * (F.len P a b + F.len Q s t) := by
  obtain ⟨P', a', b', h1, h2, h3⟩ := hP.exists_arm hF hr
  obtain ⟨Q', s', t', h4, h5, h6⟩ := hQ.exists_arm hF hr
  calc intSetDist F U (tr P a b) (tr Q s t) ≤ intSetDist F (buf z r) (tr P' a' b') (tr Q' s' t') :=
        (intSetDist_mono_left F U _ h2).trans ((intSetDist_mono_right F U _ h5).trans (iInf₂_mono fun x _ => iInf₂_mono fun y _ => Bind.intDist_anti F hU x y))
    _ ≤ _ := (hC _ _ _ _ _ _ h1 h4).trans (by gcongr)

/-- Joining along a curve in `U`. -/
theorem join_curve (U A B : Set (Space d)) {Q : ℝ → Space d} {s t : ℝ} (hQ : F.IsCurve Q s t) (hU : tr Q s t ⊆ U) :
    intSetDist F U A B ≤ intSetDist F U A (tr Q s t) + F.len Q s t + intSetDist F U (tr Q s t) B := by
  rw [add_assoc]
  simp only [intSetDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun v' hv' => le_iInf₂ fun y hy => le_iInf₂ fun x hx => le_iInf₂ fun v hv => ?_
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨u', hu', rfl⟩ := hv'
  refine (iInf₂_le_of_le x hx (iInf₂_le y hy)).trans ((intDist_triangle _ _ _ (Q u) _).trans (add_le_add_right ((intDist_triangle _ _ _ (Q u') _).trans ?_) _))
  exact add_le_add_left (intDist_le_len_sub hQ (mapsTo_iff_image_subset.2 hU) hu hu') _

/-- **The deterministic step of B4r**: `K` thin shells, a shell with contact of level `≥ j₀` at every mesh point, and cheap curves between the cubes `Q_{2^{-m}}`. -/
theorem join_arms (hF : EucCont F) {C X : ℝ} (hX : 0 ≤ X) {K j₀ m : ℕ} (hK : 1 ≤ K) (hj₀ : 3 * (rad j₀ : ℝ) ≤ 8 / K)
    (hgood : ∀ z ∈ mesh d m ∩ cbox 0 65, ∃ j : ℕ, j₀ ≤ j ∧ j ≤ m ∧ Contact F z (rad j) C)
    (hsol : ∀ x ∈ cbox (0 : Space d) 65 \ obox 0 31, ∀ y ∈ cbox (0 : Space d) 65 \ obox 0 31, intSetDist F (buf 0 32) (cbox x (rad m)) (cbox y (rad m)) ≤ ENNReal.ofReal X)
    {P A : ℝ → Space d} {a b a' b' : ℝ} (hP : IsArm F 0 32 P a b) (hA : IsArm F 0 32 A a' b') :
    intSetDist F (buf 0 32) (tr A a' b') (tr P a b) ≤ ENNReal.ofReal ((2 * max C 0 + 1) * (X + 1)) + ENNReal.ofReal (max C 0 / K) * (F.len A a' b' + F.len P a b) := by
  have hK0 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have hrad : ∀ {i j : ℕ}, i ≤ j → (rad j : ℝ) ≤ rad i := fun {i j} h => Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.cast_le.2 h))
  have hrad1 : ∀ j : ℕ, (rad j : ℝ) ≤ 1 := fun j => (hrad (Nat.zero_le j)).trans (by simp [rad])
  have hm0 : (0 : ℝ) < rad m := (rad m).2
  -- a short piece near `|x| ∈ [α, α+8]`, and a shell with contact there
  have piece : ∀ α : ℝ, 32 ≤ α → α ≤ 56 → ∀ {R : ℝ → Space d} {u v : ℝ}, IsArm F 0 32 R u v → ∃ (s t : ℝ) (z : Space d) (j : ℕ), u ≤ s ∧ t ≤ v ∧ j ≤ m ∧ α - 1 ≤ sup 0 z ∧ sup 0 z ≤ α + 8 ∧
      Contact F z (rad j) C ∧ Pass F z (rad j) R s t ∧ F.len R s t ≤ ENNReal.ofReal (1 / K) * F.len R u v := by
    intro α h1 h2 R u v hR
    have e1 := (mem_lsph_iff (by norm_num)).1 hR.left
    have e2 := (mem_lsph_iff (by norm_num)).1 hR.right
    have hKd : (K : ℝ) * (8 / K) = 8 := by field_simp
    obtain ⟨s, t, a1, a2, a3, a4, a5, a6, a7⟩ := exists_thin F R (g := fun t => sup 0 (R t)) (α := α) (δ := 8 / K) (by positivity) (by rw [e1]; exact h1) K hK v hR.curve.1
      (continuousOn_sup (hF R u v hR.curve hR.finite) 0) hR.finite (by rw [e2, hKd]; linarith)
    rw [hKd] at a5
    obtain ⟨z, hz, hz1, hz2⟩ := exists_mesh m (R s)
    obtain ⟨j, hj1, hj2, hj3⟩ := hgood z ⟨hz, (mem_cbox_iff (by norm_num)).2 (by linarith)⟩
    have e3 := hrad hj1
    have e4 := hrad hj2
    have e5 := hrad1 m
    have e6 := sup_triangle (R s) z 0
    have e7 := sup_triangle (R t) (R s) 0
    have e8 := sup_triangle (R t) z (R s)
    rw [sup_comm (R s) z] at e8
    have f1 : F.len R s t ≠ ∞ := ne_top_of_le_ne_top hR.finite (len_mono F R a1 a3)
    refine ⟨s, t, z, j, a1, a3, hj2, by linarith, by linarith, hj3, ⟨isCurve_sub hR.curve a1 a2 a3, f1, .inl ⟨by linarith, ?_⟩⟩, ?_⟩
    · change sup 0 (R s) + 8 / K ≤ sup 0 (R t) at a6
      linarith
    · rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal hR.finite, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm]
      exact a7
  obtain ⟨s, t, z, j, a1, a2, a3, a4, a5, a6, a7, a8⟩ := piece 32 le_rfl (by norm_num) hP
  obtain ⟨s', t', w, i, b1, b2, b3, b4, b5, b6, b7, b8⟩ := piece 56 (by norm_num) le_rfl hA
  have hin : ∀ y : Space d, 31 ≤ sup 0 y → sup 0 y ≤ 64 → y ∈ cbox (0 : Space d) 65 \ obox 0 31 := fun y h1 h2 =>
    ⟨(mem_cbox_iff (by norm_num)).2 (by linarith), fun h => absurd ((mem_obox_iff (by norm_num)).1 h) (not_lt.2 h1)⟩
  have hbuf : ∀ (y : Space d) (l : ℕ), 31 ≤ sup 0 y → sup 0 y ≤ 64 → buf y (rad l) ⊆ buf 0 32 := fun y l h1 h2 x hx => by
    have h3 := ((mem_buf_iff (rad l).2).1 hx).2
    have h4 := hrad1 l
    have h5 := sup_triangle x y 0
    have h6 := sup_triangle y x 0
    rw [sup_comm x y] at h6
    exact (mem_buf_iff (by norm_num)).2 ⟨by linarith, by linarith⟩
  -- one curve from `Q_{2^{-m}}(w)` to `Q_{2^{-m}}(z)`
  have hlt : intSetDist F (buf 0 32) (cbox w (rad m)) (cbox z (rad m)) < ENNReal.ofReal (X + 1) :=
    (hsol w (hin w (by linarith) (by linarith)) z (hin z (by linarith) (by linarith))).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  simp only [intSetDist, iInf_lt_iff] at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := hlt
  obtain ⟨Q, q₁, q₂, c1, rfl, rfl, c4, c5⟩ := Jon.exists_curve hxy
  rw [mem_cbox_iff hm0.le] at hx hy
  have hfin : F.len Q q₁ q₂ ≠ ∞ := (c5.trans ENNReal.ofReal_lt_top).ne
  have g1 := hrad1 m
  have g2 := hrad1 i
  have g3 := hrad1 j
  have g4 := hrad a3
  have g5 := hrad b3
  have t1 := sup_triangle (Q q₂) z 0
  have t2 := sup_triangle w (Q q₂) 0
  rw [sup_comm (Q q₂) w] at t2
  have t3 := sup_triangle w (Q q₁) 0
  rw [sup_comm (Q q₁) w] at t3
  have t4 := sup_triangle (Q q₁) z 0
  have p1 : Pass F w (rad i) Q q₁ q₂ := ⟨c1, hfin, .inl ⟨by linarith, by linarith⟩⟩
  have p2 : Pass F z (rad j) Q q₁ q₂ := ⟨c1, hfin, .inr ⟨by linarith, by linarith⟩⟩
  have k1 := touch hF (rad i).2 b6 (hbuf w i (by linarith) (by linarith)) b7 p1
  have k2 := touch hF (rad j).2 a6 (hbuf z j (by linarith) (by linarith)) p2 a7
  have hC : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [hC] at k1 k2
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have e1 : ENNReal.ofReal ((2 * max C 0 + 1) * (X + 1)) = (2 * ENNReal.ofReal (max C 0) + 1) * ENNReal.ofReal (X + 1) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num)]; simp
  have e2 : ENNReal.ofReal (max C 0 / K) = ENNReal.ofReal (max C 0) * ENNReal.ofReal (1 / K) := by rw [← ENNReal.ofReal_mul hC0, mul_one_div]
  calc intSetDist F (buf 0 32) (tr A a' b') (tr P a b)
      ≤ intSetDist F (buf 0 32) (tr A s' t') (tr P s t) := (intSetDist_mono_left F _ _ (image_mono (Icc_subset_Icc b1 b2))).trans (intSetDist_mono_right F _ _ (image_mono (Icc_subset_Icc a1 a2)))
    _ ≤ _ := join_curve _ _ _ c1 c4
    _ ≤ ENNReal.ofReal (max C 0) * (ENNReal.ofReal (1 / K) * F.len A a' b' + ENNReal.ofReal (X + 1)) + ENNReal.ofReal (X + 1) + ENNReal.ofReal (max C 0) * (ENNReal.ofReal (X + 1) + ENNReal.ofReal (1 / K) * F.len P a b) :=
        add_le_add (add_le_add (k1.trans (by gcongr)) c5.le) (k2.trans (by gcongr))
    _ = _ := by rw [e1, e2]; ring

end AlmostSureLFPP.Rot
