import ChargeContinuity.SkelB2
import ChargeContinuity.B8
import AllChargeCovariance.GluScale

/-!
# `StB9`, part 1: the good event in the coordinates of `(z,r)`, one realization

`Good E T T' cI ζ B b₀ R' σ b₁ b₂ F`: the conclusion of `StB9` for the metrics `E t`, all units `1`, the band `b₁ ≤ |x| ≤ b₂` at `(0,1)`, and joining paths in the (compact) set `F` instead of the open buffer.
* `Good.weaken`: monotone in `ζ, B, b₀`.
* `Good.weyl`: the field gets a continuous function `f` with `|f| ≤ M` on `F ⊇` band; the constants change by powers of `e^{bM}`.
* `Good.bandGood`: from the metric of the field pinned at `(z,r)` to `BandGood` at `(z,r)` in the units `s_t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.B9
variable {d : ℕ}

structure Good (E : ℝ → ExtMetric (Space d)) (T T' : Set ℝ) (cI ζ B b₀ R' : ℝ) (σ : Sh) (b₁ b₂ : ℝ) (F : Set (Space d)) : Prop where
  arm : ∀ t ∈ T ∪ T', ∀ (Q : ℝ → Space d) (u v : ℝ), IsArm σ (E t) 0 1 b₁ b₂ Q u v → ENNReal.ofReal b₀ ≤ (E t).len Q u v
  join : ∀ t ∈ T, ∀ t' ∈ T', |t - t'| ≤ cI → ∀ (Q : ℝ → Space d) (u v : ℝ) (Q' : ℝ → Space d) (u' v' : ℝ), IsArm σ (E t) 0 1 b₁ b₂ Q u v → IsArm σ (E t') 0 1 b₁ b₂ Q' u' v' →
    Join (E t') F Q u v Q' u' v' (ENNReal.ofReal R' * (ENNReal.ofReal ζ * ((E t).len Q u v + (E t').len Q' u' v') + ENNReal.ofReal B))

theorem Good.weaken {E : ℝ → ExtMetric (Space d)} {T T' : Set ℝ} {cI ζ B b₀ R' ζ' B' b₀' : ℝ} {σ : Sh} {b₁ b₂ : ℝ} {F : Set (Space d)} (h : Good E T T' cI ζ B b₀ R' σ b₁ b₂ F) (h1 : ζ ≤ ζ') (h2 : B ≤ B') (h3 : b₀' ≤ b₀) :
    Good E T T' cI ζ' B' b₀' R' σ b₁ b₂ F := by
  refine ⟨fun t ht Q u v hQ => (ENNReal.ofReal_le_ofReal h3).trans (h.arm t ht Q u v hQ), fun t ht t' ht' hc Q u v Q' u' v' hQ hQ' => ?_⟩
  obtain ⟨s, hs, s', hs', hj⟩ := h.join t ht t' ht' hc Q u v Q' u' v' hQ hQ'
  exact ⟨s, hs, s', hs', hj.trans (by gcongr)⟩

/-! ### The Weyl rule -/

/-- an arm of `e^{f}·D` is an arm of `D`, and the lengths are comparable -/
theorem arm_weyl {D : ExtMetric (Space d)} (hD : Reg D) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {κ : ℝ} (hκ : 0 < κ) {σ : Sh} {b₁ b₂ : ℝ} (hl : ∀ x ∈ cband σ 0 1 b₁ b₂, κ⁻¹ ≤ w x)
    {Q : ℝ → Space d} {u v : ℝ} (hQ : IsArm σ (weylMet D w) 0 1 b₁ b₂ Q u v) :
    IsArm σ D 0 1 b₁ b₂ Q u v ∧ ENNReal.ofReal κ⁻¹ * D.len Q u v ≤ (weylMet D w).len Q u v ∧ D.len Q u v ≤ ENNReal.ofReal κ * (weylMet D w).len Q u v := by
  have h1 := (Tkt.weylMet_curve hD hw hpos).1 ⟨hQ.curve, hQ.finite⟩
  have h2 : ENNReal.ofReal κ⁻¹ * D.len Q u v ≤ (weylMet D w).len Q u v := by
    rw [Tkt.len_weylMet hD hw hpos h1.1 h1.2]
    exact NonposCharge.Proofs.Bind.le_arcIntegral h1.1 h1.2 fun t ht => hl _ (hQ.mapsTo ht)
  refine ⟨⟨⟨h1.1, h1.2⟩, hQ.mapsTo, hQ.ends⟩, h2, ?_⟩
  calc D.len Q u v = ENNReal.ofReal κ * (ENNReal.ofReal κ⁻¹ * D.len Q u v) := by rw [← mul_assoc, ← ENNReal.ofReal_mul hκ.le, mul_inv_cancel₀ hκ.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

theorem Good.weyl {E E' : ℝ → ExtMetric (Space d)} {T T' : Set ℝ} {cI ζ B b₀ R' : ℝ} {σ : Sh} {b₁ b₂ : ℝ} {F : Set (Space d)} (h : Good E T T' cI ζ B b₀ R' σ b₁ b₂ F) (hE : ∀ t ∈ T ∪ T', Reg (E t))
    {f : C(Space d, ℝ)} {b M : ℝ} (ht : ∀ t ∈ T ∪ T', 0 < t ∧ t ≤ b) (hM : 0 ≤ M) (hF : cband σ 0 1 b₁ b₂ ⊆ F) (hf : ∀ x ∈ F, |f x| ≤ M) (e : ∀ t ∈ T ∪ T', E' t = weylMet (E t) fun x => Real.exp (t * f x)) :
    Good E' T T' cI (Real.exp (b * M) ^ 2 * ζ) (Real.exp (b * M) * B) ((Real.exp (b * M))⁻¹ * b₀) R' σ b₁ b₂ F := by
  set κ := Real.exp (b * M) with hκd
  have hκ : 0 < κ := Real.exp_pos _
  have hw : ∀ t : ℝ, Continuous fun x => Real.exp (t * f x) := fun t => Real.continuous_exp.comp (f.continuous.const_mul t)
  have hp : ∀ (t : ℝ) (x : Space d), 0 < Real.exp (t * f x) := fun _ _ => Real.exp_pos _
  have hb : ∀ t ∈ T ∪ T', ∀ x ∈ F, κ⁻¹ ≤ Real.exp (t * f x) ∧ Real.exp (t * f x) ≤ κ := fun t h1 x hx => by
    have h2 := abs_le.1 (hf x hx)
    have h3 : t * M ≤ b * M := mul_le_mul_of_nonneg_right (ht t h1).2 hM
    have h4 := (ht t h1).1
    rw [hκd, ← Real.exp_neg]
    exact ⟨Real.exp_le_exp.2 (by nlinarith), Real.exp_le_exp.2 (by nlinarith)⟩
  constructor
  · intro t h1 Q u v hQ
    rw [e t h1] at hQ ⊢
    obtain ⟨g1, g2, -⟩ := arm_weyl (hE t h1) (hw t) (hp t) hκ (fun x hx => (hb t h1 x (hF hx)).1) hQ
    rw [ENNReal.ofReal_mul (inv_pos.2 hκ).le]
    exact (mul_le_mul_right (h.arm t h1 Q u v g1) _).trans g2
  · intro t h1 t' h1' hc Q u v Q' u' v' hQ hQ'
    rw [e t (Or.inl h1)] at hQ ⊢
    rw [e t' (Or.inr h1')] at hQ' ⊢
    obtain ⟨g1, -, g2⟩ := arm_weyl (hE t (Or.inl h1)) (hw t) (hp t) hκ (fun x hx => (hb t (Or.inl h1) x (hF hx)).1) hQ
    obtain ⟨g1', -, g2'⟩ := arm_weyl (hE t' (Or.inr h1')) (hw t') (hp t') hκ (fun x hx => (hb t' (Or.inr h1') x (hF hx)).1) hQ'
    obtain ⟨s, hs, s', hs', hj⟩ := h.join t h1 t' h1' hc Q u v Q' u' v' g1 g1'
    refine ⟨s, hs, s', hs', (Tkt.intDist_weylMet_le (hE t' (Or.inr h1')) (hw t') (hp t') hκ (fun x hx => (hb t' (Or.inr h1') x hx).2) _ _).trans ((mul_le_mul_right hj _).trans ?_)⟩
    calc _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal R' * (ENNReal.ofReal ζ * (ENNReal.ofReal κ * (weylMet (E t) fun x => Real.exp (t * f x)).len Q u v + ENNReal.ofReal κ * (weylMet (E t') fun x => Real.exp (t' * f x)).len Q' u' v') + ENNReal.ofReal B)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), pow_two, ENNReal.ofReal_mul hκ.le]; ring

/-! ### From the coordinates of `(z,r)` to the plane -/

/-- change of coordinates for a path: `D(z+rx, z+ry) = c M(x,y)` -/
theorem path_affine {D M : ExtMetric (Space d)} {z : Space d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, D (z + r • x, z + r • y) = ENNReal.ofReal c * M (x, y)) {Q : ℝ → Space d} {v v' : ℝ} (hQ : IsPath D Q v v') :
    IsPath M (fun s => r⁻¹ • (Q s - z)) v v' ∧ M.len (fun s => r⁻¹ • (Q s - z)) v v' ≤ D.len Q v v' / ENNReal.ofReal c := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hle : ∀ a b, M (r⁻¹ • (a - z), r⁻¹ • (b - z)) = ENNReal.ofReal c⁻¹ * D (a, b) := fun a b => by
    have h1 := h (r⁻¹ • (a - z)) (r⁻¹ • (b - z))
    rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel, add_sub_cancel] at h1
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  have hf : LipschitzWith (Real.toNNReal c⁻¹) (fun q : D.Space => M.pt (r⁻¹ • (D.val q - z))) := fun p q => (hle (D.val p) (D.val q)).le
  have hl : M.len (fun s => r⁻¹ • (Q s - z)) v v' ≤ ENNReal.ofReal c⁻¹ * D.len Q v v' :=
    (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := D.pt ∘ Q) (s := Icc v v') (mapsTo_univ _ _)
  refine ⟨⟨⟨hQ.curve.1, hf.continuous.comp_continuousOn hQ.curve.2⟩, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.finite) hl⟩, ?_⟩
  rwa [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hc]

theorem gau_smul (σ : Sh) {r : ℝ} (hr : 0 ≤ r) (x : Space d) : gau σ (r • x) = r * gau σ x := by
  cases σ
  · change ‖r • x‖ = r * ‖x‖; rw [norm_smul, Real.norm_of_nonneg hr]
  · change ‖r • WithLp.ofLp x‖ = r * ‖WithLp.ofLp x‖; rw [norm_smul, Real.norm_of_nonneg hr]

theorem gau_affine (σ : Sh) {r : ℝ} (hr : 0 < r) (x z : Space d) : gau σ (x - z) = r * gau σ (r⁻¹ • (x - z) - 0) := by
  rw [sub_zero, gau_smul σ (inv_pos.2 hr).le, mul_inv_cancel_left₀ hr.ne']

theorem arm_affine {D M : ExtMetric (Space d)} {z : Space d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, D (z + r • x, z + r • y) = ENNReal.ofReal c * M (x, y)) {σ : Sh} {b₁ b₂ : ℝ}
    {Q : ℝ → Space d} {v v' : ℝ} (hQ : IsArm σ D z r b₁ b₂ Q v v') :
    IsArm σ M 0 1 b₁ b₂ (fun s => r⁻¹ • (Q s - z)) v v' ∧ M.len (fun s => r⁻¹ • (Q s - z)) v v' ≤ D.len Q v v' / ENNReal.ofReal c := by
  obtain ⟨h1, h2⟩ := path_affine hr hc h hQ.toIsPath
  have hm := hQ.mapsTo
  have he := hQ.ends
  refine ⟨⟨h1, fun s hs => ?_, ?_⟩, h2⟩
  · have h3 := hm hs
    simp only [cband, mem_ofPred_eq, gau_affine σ hr _ z, one_mul, mul_le_mul_iff_right₀ hr] at h3 ⊢
    exact h3
  · simp only [gau_affine σ hr _ z, mul_right_inj' hr.ne', one_mul] at he ⊢
    exact he

theorem Good.bandGood {E M : ℝ → ExtMetric (Space d)} {s : ℝ → ℝ} {T T' : Set ℝ} {cI ζ B b₀ R' : ℝ} {σ : Sh} {b₁' b₁ b₂ b₂' : ℝ} {F : Set (Space d)} (h : Good M T T' cI ζ B b₀ R' σ b₁ b₂ F)
    {z : Space d} {r : ℝ} (hr : 0 < r) (hs : ∀ t, 0 < s t) (e : ∀ t ∈ T ∪ T', ∀ x y, E t (z + r • x, z + r • y) = ENNReal.ofReal (s t) * M t (x, y)) (hF : F ⊆ oband σ 0 1 b₁' b₂') :
    BandGood E s T T' cI ζ B b₀ R' σ z r b₁' b₁ b₂ b₂' := by
  constructor
  · intro t ht Q u v hQ
    obtain ⟨h1, h2⟩ := arm_affine hr (hs t) (e t ht) hQ
    have h3 := (h.arm t ht _ u v h1).trans h2
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (hs t)).ne') (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' (hs t).le] at h3
  · intro t ht t' ht' hc Q u v Q' u' v' hQ hQ'
    obtain ⟨h1, h2⟩ := arm_affine hr (hs t) (e t (Or.inl ht)) hQ
    obtain ⟨h1', h2'⟩ := arm_affine hr (hs t') (e t' (Or.inr ht')) hQ'
    obtain ⟨p, hp, q, hq, hj⟩ := h.join t ht t' ht' hc _ u v _ u' v' h1 h1'
    refine ⟨p, hp, q, hq, ?_⟩
    have hmap : MapsTo (fun x : Space d => z + r • x) F (oband σ z r b₁' b₂') := fun x hx => by
      have h3 := hF hx
      simp only [oband, mem_ofPred_eq, sub_zero, one_mul, add_sub_cancel_left, gau_smul σ hr.le, mul_lt_mul_iff_right₀ hr] at h3 ⊢
      exact h3
    have h4 := AllChargeCovariance.Glu.intDist_le_mul (D := M t') (D' := E t') (S := F) (T := F) Subset.rfl (fun x : Space d => z + r • x) hmap (hs t')
      (fun x _ y _ => (e t' (Or.inr ht') x y).le.trans (mul_le_mul_right Tkt.le_intDist _)) (r⁻¹ • (Q p - z)) (r⁻¹ • (Q' q - z))
    simp only [smul_inv_smul₀ hr.ne', add_sub_cancel] at h4
    refine h4.trans ((mul_le_mul_right hj _).trans ?_)
    rw [ENNReal.ofReal_mul (hs t').le, mul_assoc]
    gcongr

end ChargeContinuity.B9
