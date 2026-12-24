import StrongConfluence.PrpLevel
import StrongConfluence.PrrRoute
import StrongConfluence.ChnJoin
import StrongConfluence.AttTkt

/-!
# The short cut, part 3: between two crossings, one realization

* `Short E z r a b η y`: any two crossings `P₁`, `P₂` of `Σ = z + r·A(a,b)` have points `u ∈ P₁ ∩ Σ`, `v ∈ P₂ ∩ Σ` with `E_Σ(u,v) ≤ η (ℓ(P₁) + ℓ(P₂)) + y`.
* `short_affMet_iff`, `short_scaling`: scaling.
* **`short_det`**: the attachment for both crossings and the lattice route in the middle band (`Prr.mid_route`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh StrongConfluence.Usa StrongConfluence.Chn
open StrongConfluence.Tkt (ShCrossing intDist_triangle intDist_comm)
open NonposCharge hiding cbox_mono isCompact_cbox
open NonposCharge.Proofs (supD supD_le_iff affE affMet_intDist affMet_len)
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Prp

variable {d : ℕ}

/-- **The short cut** for one metric `E` and the shell `Σ = z + r·A(a,b)` -/
def Short (E : ExtMetric (Space d)) (z : Space d) (r a b η : ℝ) (y : ℝ≥0∞) : Prop :=
  ∀ (P₁ : ℝ → Space d) (u₁ v₁ : ℝ) (P₂ : ℝ → Space d) (u₂ v₂ : ℝ), ShCrossing E z r a b P₁ u₁ v₁ → ShCrossing E z r a b P₂ u₂ v₂ →
    ∃ q₁ ∈ Icc u₁ v₁, ∃ q₂ ∈ Icc u₂ v₂, P₁ q₁ ∈ shl z r a b ∧ P₂ q₂ ∈ shl z r a b ∧
      intDist E (shl z r a b) (P₁ q₁) (P₂ q₂) ≤ ENNReal.ofReal η * (E.len P₁ u₁ v₁ + E.len P₂ u₂ v₂) + y

theorem Short.mono {E : ExtMetric (Space d)} {z : Space d} {r a b η : ℝ} {y y' : ℝ≥0∞} (h : Short E z r a b η y) (hy : y ≤ y') : Short E z r a b η y' := fun P₁ u₁ v₁ P₂ u₂ v₂ h₁ h₂ => by
  obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h P₁ u₁ v₁ P₂ u₂ v₂ h₁ h₂
  exact ⟨q₁, a1, q₂, a2, a3, a4, a5.trans (add_le_add le_rfl hy)⟩

/-- the crossings may run outwards or inwards -/
theorem Short.both {E : ExtMetric (Space d)} {z : Space d} {r a b η : ℝ} {y : ℝ≥0∞} (h : Short E z r a b η y) {P₁ P₂ : ℝ → Space d} {u₁ v₁ u₂ v₂ : ℝ}
    (h₁ : ShCrossing E z r a b P₁ u₁ v₁ ∨ Tkt.IsCrossing E (cshl z r a b) (HigherDimLQGMetric.DGZ.lsph z (r * b)) (HigherDimLQGMetric.DGZ.lsph z (r * a)) P₁ u₁ v₁) (h₂ : ShCrossing E z r a b P₂ u₂ v₂ ∨ Tkt.IsCrossing E (cshl z r a b) (HigherDimLQGMetric.DGZ.lsph z (r * b)) (HigherDimLQGMetric.DGZ.lsph z (r * a)) P₂ u₂ v₂) :
    ∃ q₁ ∈ Icc u₁ v₁, ∃ q₂ ∈ Icc u₂ v₂, P₁ q₁ ∈ shl z r a b ∧ P₂ q₂ ∈ shl z r a b ∧
      intDist E (shl z r a b) (P₁ q₁) (P₂ q₂) ≤ ENNReal.ofReal η * (E.len P₁ u₁ v₁ + E.len P₂ u₂ v₂) + y := by
  have hm : ∀ {u v q : ℝ}, q ∈ Icc u v → u + v - q ∈ Icc u v := fun hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact h _ _ _ _ _ _ h₁ h₂
  · obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h _ _ _ _ _ _ h₁ h₂.reverse
    rw [E.len_reverse _ h₂.curve.1] at a5; exact ⟨q₁, a1, _, hm a2, a3, a4, a5⟩
  · obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h _ _ _ _ _ _ h₁.reverse h₂
    rw [E.len_reverse _ h₁.curve.1] at a5; exact ⟨_, hm a1, q₂, a2, a3, a4, a5⟩
  · obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h _ _ _ _ _ _ h₁.reverse h₂.reverse
    rw [E.len_reverse _ h₁.curve.1, E.len_reverse _ h₂.curve.1] at a5; exact ⟨_, hm a1, _, hm a2, a3, a4, a5⟩

/-- **For the successful shells**: if `y ≤ κ Cross(Σ)`, the shell is successful with the constant `2η + κ` -/
theorem Short.succ {E : ExtMetric (Space d)} {z : Space d} {r a b η κ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (h : Short E z r a b η (ENNReal.ofReal κ * Tkt.shCross E z r a b)) : Tkt.ShSucc E z r a b (2 * η + κ) := fun P₁ u₁ v₁ P₂ u₂ v₂ h₁ h₂ => by
  obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h P₁ u₁ v₁ P₂ u₂ v₂ h₁ h₂
  have c : Tkt.shCross E z r a b + Tkt.shCross E z r a b ≤ E.len P₁ u₁ v₁ + E.len P₂ u₂ v₂ := add_le_add h₁.cross_le h₂.cross_le
  have e : ENNReal.ofReal κ = ENNReal.ofReal (κ / 2) + ENNReal.ofReal (κ / 2) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have b : ENNReal.ofReal κ * Tkt.shCross E z r a b ≤ ENNReal.ofReal (κ / 2) * (E.len P₁ u₁ v₁ + E.len P₂ u₂ v₂) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right c _); rw [e, add_mul, mul_add]
  refine (iInf₂_le_of_le (P₁ q₁) ⟨⟨q₁, a1, rfl⟩, a3⟩ (iInf₂_le_of_le (P₂ q₂) ⟨⟨q₂, a2, rfl⟩, a4⟩ le_rfl)).trans (a5.trans ((add_le_add le_rfl b).trans (le_of_eq ?_)))
  rw [← add_mul, ← ENNReal.ofReal_add hη (by positivity)]; congr 2; ring

/-! ### Scaling -/

theorem short_affMet {D : ExtMetric (Space d)} {c r : PosReal} {z : Space d} (w : Space d) (s a b η : ℝ) (y : ℝ≥0∞) :
    Short (affMet c r z D) w s a b η (ENNReal.ofReal c * y) ↔ Short D (z + (r : ℝ) • w) (r * s) a b η y := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  have h1 : ∀ a b, affE r z '' Nrm.cshl w s a b = Nrm.cshl (z + (r : ℝ) • w) (r * s) a b := Nrm.image_cshl r.2 z w s
  have h2 : affE r z '' Nrm.shl w s a b = Nrm.shl (z + (r : ℝ) • w) (r * s) a b := Nrm.image_shl r.2 z w s a b
  have hcr : ∀ (P : ℝ → Space d) (u v : ℝ), ShCrossing (affMet c r z D) w s a b P u v ↔ ShCrossing D (z + (r : ℝ) • w) (r * s) a b (affE r z ∘ P) u v := fun P u v => by
    rw [ShCrossing, Tkt.isCrossing_affMet_iff, h1]
    change Tkt.IsCrossing D _ (affE r z '' Nrm.cshl w s a a) (affE r z '' Nrm.cshl w s b b) _ _ _ ↔ _
    rw [h1, h1]; rfl
  have hm : ∀ x : Space d, affE r z x ∈ shl (z + (r : ℝ) • w) (r * s) a b ↔ x ∈ shl w s a b := fun x => by
    rw [← h2]; exact (affE r z).injective.mem_set_image
  have key : ∀ (P₁ : ℝ → Space d) (u₁ v₁ : ℝ) (P₂ : ℝ → Space d) (u₂ v₂ q₁ q₂ : ℝ),
      (intDist (affMet c r z D) (shl w s a b) (P₁ q₁) (P₂ q₂) ≤ ENNReal.ofReal η * ((affMet c r z D).len P₁ u₁ v₁ + (affMet c r z D).len P₂ u₂ v₂) + ENNReal.ofReal c * y ↔
        intDist D (shl (z + (r : ℝ) • w) (r * s) a b) ((affE r z ∘ P₁) q₁) ((affE r z ∘ P₂) q₂) ≤ ENNReal.ofReal η * (D.len (affE r z ∘ P₁) u₁ v₁ + D.len (affE r z ∘ P₂) u₂ v₂) + y) :=
    fun P₁ u₁ v₁ P₂ u₂ v₂ q₁ q₂ => by
      rw [affMet_intDist, h2, affMet_len, affMet_len, ← mul_add, mul_left_comm, ← mul_add, ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top]; rfl
  constructor
  · intro h Q₁ u₁ v₁ Q₂ u₂ v₂ g₁ g₂
    have e : ∀ Q : ℝ → Space d, affE r z ∘ ((affE r z).symm ∘ Q) = Q := fun Q => funext fun t => (affE r z).apply_symm_apply _
    obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h ((affE r z).symm ∘ Q₁) u₁ v₁ ((affE r z).symm ∘ Q₂) u₂ v₂ ((hcr _ _ _).2 (by rwa [e])) ((hcr _ _ _).2 (by rwa [e]))
    have b3 := (hm _).2 a3; have b4 := (hm _).2 a4
    have b5 := (key _ _ _ _ _ _ _ _).1 a5
    rw [e, e] at b5
    exact ⟨q₁, a1, q₂, a2, by simpa using b3, by simpa using b4, b5⟩
  · intro h P₁ u₁ v₁ P₂ u₂ v₂ g₁ g₂
    obtain ⟨q₁, a1, q₂, a2, a3, a4, a5⟩ := h _ _ _ _ _ _ ((hcr _ _ _).1 g₁) ((hcr _ _ _).1 g₂)
    exact ⟨q₁, a1, q₂, a2, (hm _).1 a3, (hm _).1 a4, (key _ _ _ _ _ _ _ _).2 a5⟩

/-- **Scaling**: if `D(z + r u, z + r v) = c E(u,v)`, a bound `y` for `E` and `A(a,b)` is the bound `c y` for `D` and `z + r·A(a,b)`. -/
theorem short_scaling {D E : ExtMetric (Space d)} {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {z : Space d} (h : ∀ u v, D (z + r • u, z + r • v) = ENNReal.ofReal c * E (u, v)) (a b η : ℝ) (y : ℝ≥0∞) :
    Short D z r a b η (ENNReal.ofReal c * y) ↔ Short E 0 1 a b η y := by
  have h1 : affMet 1 ⟨r, hr⟩ z D = affMet ⟨c, hc⟩ 1 0 E := ExtMetric.ext fun p => by
    obtain ⟨u, v⟩ := p
    rw [affMet_apply, affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, one_smul, one_smul, zero_add, zero_add]; exact h u v
  have h2 := short_affMet (D := D) (c := 1) (r := ⟨r, hr⟩) (z := z) 0 1 a b η (ENNReal.ofReal c * y)
  have h3 := short_affMet (D := E) (c := ⟨c, hc⟩) (r := 1) (z := 0) 0 1 a b η y
  rw [h1, Positive.val_one, ENNReal.ofReal_one, one_mul, smul_zero, add_zero, mul_one] at h2
  rw [smul_zero, add_zero, Positive.val_one, one_mul] at h3
  exact h2.symm.trans h3

/-! ### The short cut -/

/-- a small cube around a point of the middle band is in the shell -/
theorem cube_in_shell {a δ s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hs : 0 ≤ s) (h : 100 * s ≤ δ) {x : Space d} (hx : supD 0 x ∈ Att.midThird a (a + δ)) : cbox x s ⊆ shl (0 : Space d) 1 a (a + δ) := fun p hp => by
  obtain ⟨h1, h2⟩ := Prr.supD_near hs hp
  obtain ⟨h3, h4⟩ := hx
  rw [mem_shl one_pos ha.le (by positivity), one_mul, one_mul]
  constructor <;> linarith

theorem tendsto_rad (R : ℝ) (hR : 0 ≤ R) : Tendsto (fun k : ℕ => Pol R k * 2⁻¹ ^ k) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := poly_le R hR (θ := 3 / 4) (by norm_num)
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul (C / 100)
  rw [mul_zero] at h1
  exact squeeze_zero (fun k => mul_nonneg (by unfold Pol; positivity) (by positivity)) (fun k => by linarith [h k]) h1

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem short_det (hd : 2 ≤ d) {S : Setup K P} {R M L L' σ a δ η u : ℝ} {m : ℕ} {ω : Ω} (hreg : Tkt.Reg (nrm ξ ρ D (field S ω)).toExtMetric) (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) (ha : 0 < a) (hδ : 0 < δ) (hL : a + δ ≤ L) (hLL : L ≤ L')
    (hσ : σ < 1 / 2)
    (hk : ∀ k, m ≤ k → Chained ξ q ρ D S R M L L' σ k ω ∧ ∀ x ∈ cbox (0 : Space d) L, ∀ (γ : ℝ → Space d) (u v : ℝ), (nrm ξ ρ D (field S ω)).toExtMetric.IsCurve γ u v → γ u = x → γ v ∉ obox x (5 * 2⁻¹ ^ k) →
      ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * Nrm.unit ξ q (field S ω) (2⁻¹ ^ k) x) ≤ (nrm ξ ρ D (field S ω)).toExtMetric.len γ u v)
    (hc : CostAt ξ q ρ D S m ω)
    (hm : ∀ k ≥ m, 100 * (Pol R k * 2⁻¹ ^ k) ≤ δ) (hm2 : 10 * (1 / 2 : ℝ) ^ m ≤ δ / 3) (hm3 : 10 / (δ / 3) * ∑' j : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + j : ℕ) : ℝ))) ≤ η)
    (hH : ∀ p ∈ cbox (0 : Space d) L', H S (2⁻¹ ^ m) ω p ≤ u) :
    Short (nrm ξ ρ D (field S ω)).toExtMetric 0 1 a (a + δ) η (ENNReal.ofReal ((2 * L' + 1) ^ d * 2 ^ (d * m) * ((2⁻¹ ^ m) ^ (ξ * q) * Real.exp (ξ * u) * M))) := by
  have hR0 : 0 ≤ R := by linarith
  have hrad : ∀ k, 0 ≤ Pol R k * 2⁻¹ ^ k := fun k => mul_nonneg (by unfold Pol; positivity) (by positivity)
  have hinL : ∀ x : Space d, supD 0 x ∈ Att.midThird a (a + δ) → x ∈ cbox (0 : Space d) L := fun x hx => (supD_le_iff (by linarith)).1 (by have := hx.2; linarith)
  have att : ∀ (γ : ℝ → Space d) (s t : ℝ), ShCrossing (nrm ξ ρ D (field S ω)).toExtMetric 0 1 a (a + δ) γ s t → ∃ q' ∈ Icc s t, supD 0 (γ q') ∈ Att.midThird a (a + δ) ∧ γ q' ∈ shl 0 1 a (a + δ) ∧
      intDist (nrm ξ ρ D (field S ω)).toExtMetric (shl 0 1 a (a + δ)) (mpt ξ q ρ D S m (rep ξ q ρ D S R M L' m ω (γ q')) ω) (γ q') ≤ ENNReal.ofReal η * (nrm ξ ρ D (field S ω)).toExtMetric.len γ s t := fun γ s t hγ => by
    obtain ⟨q', h1, h2, h3, -, -, h4⟩ := Att.attachment_shCrossing (nrm ξ ρ D (field S ω)) hreg one_pos ha.le (by linarith : a < a + δ) hσ (m := m) (by rw [add_sub_cancel_left]; exact hm2)
      (s := fun k x => Nrm.unit ξ q (field S ω) (2⁻¹ ^ k) x) (rep := fun k x => mpt ξ q ρ D S k (rep ξ q ρ D S R M L' k ω x) ω) (η := fun k => Pol R k * 2⁻¹ ^ k) hrad (tendsto_rad R hR0)
      (fun k hkm x hx => by
        rw [one_mul, one_mul] at hx
        exact (hk k hkm).1.link_rep (hk (k + 1) (hkm.trans k.le_succ)).1 (hinL x hx) (cube_in_shell ha hδ (hrad k) (hm k hkm) hx))
      (fun k hkm x hx Q a' b' g1 _ g3 _ g5 => by
        rw [one_mul, one_mul] at hx
        rw [one_mul, one_div] at g5
        exact (hk k hkm).2 x (hinL x hx) Q a' b' g1 g3 g5) hγ
    rw [one_mul, one_mul] at h2
    rw [add_sub_cancel_left] at h4
    exact ⟨q', h1, h2, h3, h4.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hm3) _)⟩
  intro P₁ u₁ v₁ P₂ u₂ v₂ h₁ h₂
  obtain ⟨q₁, a1, a2, a3, a4⟩ := att P₁ u₁ v₁ h₁
  obtain ⟨q₂, b1, b2, b3, b4⟩ := att P₂ u₂ v₂ h₂
  refine ⟨q₁, a1, q₂, b1, a3, b3, ?_⟩
  have hr := Prr.mid_route hd hR hM ha hδ hL hLL (hk m le_rfl).1 hc (hm m le_rfl) hH a2 b2 ((hk m le_rfl).1.isRep (P₁ q₁)) ((hk m le_rfl).1.isRep (P₂ q₂))
  rw [intDist_comm] at a4
  refine (intDist_triangle _ _ _).trans ((add_le_add a4 ((intDist_triangle _ _ _).trans (add_le_add hr b4))).trans (le_of_eq ?_))
  rw [mul_add]; abel

end StrongConfluence.Prp
