import PositiveQMetric.S18.C7Rev4

/-!
# C7Clk — field 4 from the certificate input restricted to clocked records (`ℓp ≤ Hm`)

The construction's insertion room is provable only for box records with `K₀.ℓp ≤ K₀.Hm`
(`S18/O1CoreI.lean`, `o1persCoreI_holds_clk`; O1-Box F4: C7's arm class is not closed otherwise). So the
certificate input is available only in the restricted form `O1CertSConstructInputClk`.

* §1 the restricted input `O1CertSConstructInputClk` (and `O1CertSConstructInputAll → …Clk`);
* §2 the restricted O1C7Fb, `T18F4O1C7FbClk`, from it (`c7r4_o1c7Fb_at` at clocked records only);
* §3 the marginal side at clocked records (`c7clk_certProfAt`, `c7clk_profAt_goodXLD`,
  `c7clk_marginal_order`: `c7r4_*` with `hclk` on the record handed to O1C7Fb);
* §4 the composite box record is clocked once O17's raise is at least `max K₀.ℓp ℓ''`
  (`c7clk_box_clk`);
* §5 the assembly `o16c7e_holds_clk` and field 4, `o16c7e_field_clk`.

Order of constants: as in `o16c7e_holds` (C7Rev4 §32). The only change is O17's raise
`Hr := max (AHo/q^{n₀}) (max K₀.ℓp AHo)`, chosen when `AHo` (hence `ℓp`) and `Cga, M₀` are fixed and
before O1C7Fb is called. `Hm` has no upper bound anywhere on the route: the record invariants
(`h_mod`, `h_nondeg`) and every consumer (the arm environment `Hm₀ ≤ K.Hm`, O17's
`AHo/q^{n₀} ≤ K.Hm`) are lower bounds, and no constant is chosen from `Hm`.
-/

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The restricted certificate input -/

/-- **Lemma 13.28's certificate input at clocked box records** (`O1CertSConstructInputAll` with
`K₀.ℓp ≤ K₀.Hm`): the form in which the construction's insertion room is provable
(`o1persCoreI_holds_clk`). -/
def O1CertSConstructInputClk (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    K₀.ℓp ≤ K₀.Hm → ∀ η : ℝ, 0 < η → O1CertSConstructInput p D E c c₁ ARev pRev b₂ η K₀

/-- The unrestricted input gives the restricted one. -/
theorem O1CertSConstructInputAll.toClk {p : Parameters} (H : O1CertSConstructInputAll p) :
    O1CertSConstructInputClk p :=
  fun hQ _ _ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ _ η hη =>
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη

/-! ## §2. O1C7Fb at clocked records -/

/-- **`T18F4O1C7Fb` at clocked box records** (`K₀.ℓp ≤ K₀.Hm`). -/
def T18F4O1C7FbClk (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    K₀.ℓp ≤ K₀.Hm → ∀ η : ℝ, 0 < η →
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
          (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
            UL z J k = UL z J (k % N)) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η

/-- **O1C7Fb at clocked records from the restricted input** (`c7r4_o1c7Fb_of_construct` with the
certificate input at the clocked record only: `o1certs_holds` then `c7r4_o1c7Fb_at`). -/
theorem c7clk_o1c7Fb_of_construct (p : Parameters) (H : O1CertSConstructInputClk p) :
    T18F4O1C7FbClk p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ hclk η hη
  exact c7r4_o1c7Fb_at p hQ hD hDpre hE hEpre c (fun J => (hc _ (zpow_pos (by norm_num) J)).1)
    ARev pRev hp0 hp1 b₂ c₁ K₀ hη
    (o1certs_holds p hQ hE c hc c₁ ARev pRev b₂ (half_pos hη) K₀
      (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ hclk (η / 2 / 2)
        (by positivity)))

/-! ## §3. The marginal side at clocked records (C7Rev4 §30–§31 with `hclk`) -/

/-- `c7r4_certProfAt` (C7Rev4) at a clocked record `K₀.ℓp ≤ K₀.Hm`, from `T18F4O1C7FbClk`. -/
theorem c7clk_certProfAt (p : Parameters) (hQ : 0 < Q p) (H : T18F4O1C7FbClk p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ : ℝ) (hb₂ : T18PDaRange p D E b₂) (c₁ : ℝ) (hc₁ : 1 < c₁ * b₂) (K₀ : T18C7Consts)
    (hclk : K₀.ℓp ≤ K₀.Hm) {q : ℝ} (hq : 0 < q) (σ₁ : ℤ) :
    ∃ σ : ℤ, σ₁ ≤ σ ∧
      ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
        (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
        (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        O1BoxAgreeC7 K K₀ ∧
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
        (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
        (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
          UL z J k = UL z J (k % N)) ∧
        ∀ j ∈ c7r4ProfAt p D E c ARev pRev b₂ (σ - 1), ∀ z : Space p.d,
          i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal q := by
  have hBB := t18pdbc_boundedBalls p hQ
  obtain ⟨η, hη, hS⟩ := c7r_marginal_oneShift p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    (ARev := ARev) hp0 hp1 hq
  obtain ⟨θa, r₀, ρ', v, hθa, -, -, -, hρ0, hρ1, H2⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ hclk η hη
  obtain ⟨σ₀, hσ₀⟩ := hS ρ' hρ0 hρ1 b₂ θa hθa
  obtain ⟨σ, hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, hbd⟩ := H2 (max σ₁ σ₀)
  refine ⟨σ, le_trans (le_max_left _ _) hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, ?_⟩
  have hW : ∀ z J, NullMeasurableSet {h | t18pdc3bWork p D E Θ h (z + v J) J} (i11Law p) := by
    intro z J
    obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
    obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
    exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2) Θ
      (fun z' J' k => (hctr z' J' k).adm) (fun z' J' k => (hctr z' J' k).armAdm) (z + v J) J
  have hm := hσ₀ σ (le_trans (le_max_right _ _) hσ)
    (fun h z J => t18pdc3bWork p D E Θ h (z + v J) J) hW hbd
  intro j hj z
  have hj' : j + 1 - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂ := by
    have e : j - (σ - 1) = j + 1 - σ := by ring
    have hj2 : j - (σ - 1) ∈ t18pdaCapLevels p D E c ARev pRev b₂ := hj
    rw [e] at hj2
    exact hj2
  have h1 := hm (j + 1 - σ) hj' (z - v (j + 1))
  rw [show j + 1 - σ + σ = j + 1 by ring, sub_add_cancel] at h1
  exact h1

/-- `c7r4_profAt_goodXLD` (C7Rev4) at a clocked record `K₀.ℓp ≤ K₀.Hm`, from `T18F4O1C7FbClk`. -/
theorem c7clk_profAt_goodXLD (p : Parameters) (hQ : 0 < Q p) (H : T18F4O1C7FbClk p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ : ℝ) (hb₂ : T18PDaRange p D E b₂) (c₁ : ℝ) (hc₁ : 1 < c₁ * b₂) (K₀ : T18C7Consts)
    (hclk : K₀.ℓp ≤ K₀.Hm) {q₀ : ℝ} (hq₀ : 0 < q₀) (aH aO Cga : ℝ) (M₀ : ℕ)
    (henv : ∀ K : T18C7Consts, O1BoxAgreeC7 K K₀ → ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤ ENNReal.ofReal (q₀ / 12))
    (hcr₁ : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 12))
    (hcr₂ : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
        (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 12))
    (hwin : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ t18o17ShellWin (i11Metric D h) Cga z ((64 : ℝ) ^ (j + 1)) M₀} ≤
        ENNReal.ofReal (q₀ / 12))
    (hD3a : ∀ (z : Space p.d) (j : ℤ),
      i11Law p {h | ¬ c7r4CrossD3a p D c aH h z j} ≤ ENNReal.ofReal (q₀ / 12))
    (σ₁ : ℤ) :
    ∃ σ : ℤ, σ₁ ≤ σ ∧
      ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
        (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
        (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
        O1BoxAgreeC7 K K₀ ∧
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
        (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
        (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
          UL z J k = UL z J (k % N)) ∧
        ∀ lat : ℤ → Space p.d → Space p.d,
          c7r4ProfAt p D E c ARev pRev b₂ (σ - 1) ⊆
            t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j) := by
  obtain ⟨σ, hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, hcert⟩ :=
    c7clk_certProfAt p hQ H hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ hclk
      (q := q₀ / 12) (by positivity) σ₁
  refine ⟨σ, hσ, K, fL, UL, Θ, hagree, hctr, hcm, hfb, hper, fun lat j hj => ?_⟩
  have e6 : q₀ / 2 / 6 = q₀ / 12 := by ring
  have e4 : q₀ / 12 ≤ q₀ / 2 / 4 := by linarith
  have h4 : ∀ {s : Set (Distribution p.d)}, i11Law p s ≤ ENNReal.ofReal (q₀ / 12) →
      i11Law p s ≤ ENNReal.ofReal (q₀ / 2 / 4) :=
    fun hs => hs.trans (ENNReal.ofReal_le_ofReal e4)
  have h7 : j ∈ t18pdbGoodLevels p (q₀ / 2) (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j) :=
    fun z => c7r_work_marginal_union p D E c aH aO K Θ z j (by positivity) (h4 (hcert j hj z))
      (h4 (henv K hagree z j)) (h4 (hcr₁ z j)) (h4 (hcr₂ z j))
  have hXLD := c7r4_goodLevel_XLD p D E c aH aO K Θ Cga M₀ lat (q₁ := q₀ / 2) (q₂ := q₀ / 2)
    (by positivity) (by positivity) j
    (fun z => by
      rw [e6]
      exact ⟨hcert j hj z, henv K hagree z j, hcr₁ z j, hcr₂ z j, hwin z j, hD3a z j⟩) h7
  rw [show q₀ / 2 + q₀ / 2 = q₀ by ring] at hXLD
  exact hXLD

/-- `c7r4_marginal_order` (C7Rev4) for box records `K₁` with `K₁.ℓp ≤ K₁.Hm`, from `T18F4O1C7FbClk`. -/
theorem c7clk_marginal_order (p : Parameters) (hQ : 0 < Q p) (H : T18F4O1C7FbClk p) :
    ∃ Cga : ℝ, 0 ≤ Cga ∧ ∀ q₀ : ℝ, 0 < q₀ → ∃ M₀ : ℕ,
      ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ a : ℝ, 0 < a ∧ ∀ ℓp : ℝ, 0 < ℓp → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧
        0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
        ∀ K₁ : T18C7Consts, K₁.ℓp = ℓp → K₁.αm = αm → Hm₀ ≤ K₁.Hm → K₁.ℓm ≤ ℓm₀ →
        K₁.ℓp ≤ K₁.Hm →
        ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 → ∀ b₂ : ℝ, T18PDaRange p D E b₂ →
        ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ aH aO : ℝ, aH ≤ a → aO ≤ a → ∀ σ₁ : ℤ,
        ∃ σ : ℤ, σ₁ ≤ σ ∧
          ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
            (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
            (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
            O1BoxAgreeC7 K K₁ ∧
            (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
            (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
            (∃ fb : ℝ, 0 ≤ fb ∧ ∀ z J k w, |fL z J k w| ≤ fb) ∧
            (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
              UL z J k = UL z J (k % N)) ∧
            ∀ lat : ℤ → Space p.d → Space p.d,
              c7r4ProfAt p D E c ARev pRev b₂ (σ - 1) ⊆
                t18pdbGoodLevels p q₀
                  (fun h z j => t18WorkC7xLD p D E c aH aO K Θ Cga M₀ lat h z j) := by
  obtain ⟨Cga, hCga, hM⟩ := o17loc_marginal_label p hQ
  refine ⟨Cga, hCga, fun q₀ hq₀ => ?_⟩
  have hq : 0 < q₀ / 12 := by positivity
  obtain ⟨M₀, hM₀⟩ := hM (q₀ / 12) hq
  refine ⟨M₀, fun {D E} hD hDpre hE hEpre c hc0 hc => ?_⟩
  obtain ⟨a, ha, hcross⟩ := c7r4_cross_uniform p hQ hD hDpre hE hEpre c hc0 hc hq
  refine ⟨a, ha, fun ℓp hℓp => ?_⟩
  obtain ⟨cD, hcD, Kc, hKc, hcomp⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨Hm₀, αm, ℓm₀, hHm₀, hα0, hα1, hℓ0, hℓp', Henv⟩ :=
    c7r_armEnv_marginal_E p hQ hD hDpre hcD hKc (fun r hr => (hcomp r hr).2) hℓp (q₀ / 12) hq
  refine ⟨Hm₀, αm, ℓm₀, hHm₀, hα0, hα1, hℓ0, hℓp', fun K₁ h1 h2 h3 h4 hclk ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
    aH aO hH hO σ₁ => ?_⟩
  exact c7clk_profAt_goodXLD p hQ H hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₁ hclk hq₀
    aH aO Cga M₀ (c7r4_henv p Henv h1 h2 h3 h4) (fun z j => (hcross aH aO hH hO z j).1)
    (fun z j => (hcross aH aO hH hO z j).2.1) (fun z j => hM₀ D hD hDpre z j)
    (fun z j => (hcross aH aO hH hO z j).2.2) σ₁

/-! ## §4. The composite box record is clocked -/

/-- **The composite box record is clocked** once O17's raise is at least the raised `ℓp`:
`c7r4Box … Hr …` has `ℓp = max K₀.ℓp ℓ''` and `Hm ≥ Hr`. -/
theorem c7clk_box_clk (K₀ : T18C7Consts) (a'' rI'' ℓ'' : ℝ) (ha : 0 < a'') (hr : 0 < rI'')
    (Hm₀ αm ℓm₀ : ℝ) (hα0 : 0 < αm) (hα1 : αm ≤ 1) (hℓ0 : 0 < ℓm₀) (hℓp : ℓm₀ ≤ max K₀.ℓp ℓ'')
    (Hr βr : ℝ) (hβ : 0 < βr) (Λs : ℝ) (hHr : max K₀.ℓp ℓ'' ≤ Hr) :
    (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs).ℓp ≤
      (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs).Hm := by
  have hself : O1BoxAgreeC7 (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs)
      (c7r4Box K₀ a'' rI'' ℓ'' ha hr Hm₀ αm ℓm₀ hα0 hα1 hℓ0 hℓp Hr βr hβ Λs) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, -, -, -, -, hHrK, -, -, hℓpK, -, -, -⟩ := c7r4Box_agree hself
  rw [hℓpK]
  exact hHr.trans hHrK

/-- **The template record is clocked too**: O1C7Fb's record `K` agrees with the box record in `ℓp` and
`Hm` (`O1BoxAgreeC7`), so field 4's record has `K.ℓp ≤ K.Hm`. -/
theorem c7clk_agree_clk {K K₀ : T18C7Consts} (hK : O1BoxAgreeC7 K K₀) (hclk : K₀.ℓp ≤ K₀.Hm) :
    K.ℓp ≤ K.Hm := by
  obtain ⟨-, -, -, hHm, -, -, -, hℓp, -⟩ := hK
  rw [hHm, hℓp]
  exact hclk

/-! ## §5. The assembly and field 4 from the restricted input -/

open Classical in
/-- **O16C7e from the restricted certificate input** (`o16c7e_holds` with the box record raised so
that `ℓp ≤ Hm`): O17's raise takes `Hr := max (AHo/q^{n₀}) (max K₀.ℓp AHo)` instead of `AHo/q^{n₀}`, so the
composite box record `K₁` has `K₁.ℓp = max K₀.ℓp AHo ≤ Hr ≤ K₁.Hm`, and O1C7Fb is called only at
`K₁` (`c7clk_marginal_order`). Every other step is `o16c7e_holds`'s; the only consumer of the raised
`Hm` downstream is O17's lower bound `AHo/q^{n₀} ≤ K.Hm` (`le_max_left`). -/
theorem o16c7e_holds_clk (p : Parameters) (hQ : 0 < Q p) (HC : O1CertSConstructInputClk p) :
    T12F4RecordDataC7e p := by
  have H := c7clk_o1c7Fb_of_construct p HC
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) (i11_two_le_dim p)
  -- the box record and O4's `q₀`
  obtain ⟨q₀, hq₀, Hbad⟩ := c7r4_hbadWLD p hQ c7r4K0
  -- O10's shells
  obtain ⟨Cs, bs, r₁, θs, k₀, hCs, hbs, hr₁, hbr₁, hθs, -, Hsh⟩ := t18o10_shellDensityL_R_two p hQ
  -- the marginal side
  obtain ⟨Cga, hCga, HM⟩ := c7clk_marginal_order p hQ H
  obtain ⟨M₀, HM⟩ := HM q₀ hq₀
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hcpos : ∀ R, 0 < R → 0 < c R := fun R hR => (hprof R hR).1
  obtain ⟨aX, haX, Hℓp⟩ := HM hD hDpre hE hEpre c hc hprof
  obtain ⟨AH₀, hAH₀, Hbad⟩ := Hbad D E hD hDpre hE hEpre c hc hprof
  refine ⟨max A₀ AH₀, p₀, A₀, min p₀ 1, le_max_left _ _, hp₀, le_rfl, le_rfl, lt_min hp₀ one_pos,
    min_le_left _ _, ?_⟩
  intro Wm₁ Wm₂ Cm Km δ₀ hM b₂ hb1 hb2 hb3
  have hAUp : 0 < max A₀ AH₀ := lt_of_lt_of_le hA₀ (le_max_left _ _)
  -- `C = i11Upper p D E > 0` and `c₁`
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ)
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  obtain ⟨hcposC, hcC, -, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hC : 0 < i11Upper p D E := lt_of_lt_of_le hcposC hcC
  have hb₂ : 0 < b₂ := lt_trans (inv_pos.mpr hC) hb1
  have hCb : 1 < i11Upper p D E * b₂ := by
    have := mul_lt_mul_of_pos_left hb1 hC
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have hbinv : b₂⁻¹ < i11Upper p D E := by
    rw [inv_lt_iff_one_lt_mul₀ hb₂]; linarith
  obtain ⟨c₁, hc₁d⟩ : ∃ c₁ : ℝ, c₁ = (b₂⁻¹ + i11Upper p D E) / 2 := ⟨_, rfl⟩
  have hc₁C : c₁ < i11Upper p D E := by rw [hc₁d]; linarith
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁d]; have := inv_pos.mpr hb₂; positivity
  have hc₁b : 1 < c₁ * b₂ := by
    rw [hc₁d]
    have e : (b₂⁻¹ + i11Upper p D E) / 2 * b₂ = (1 + i11Upper p D E * b₂) / 2 := by
      field_simp
    rw [e]; linarith
  -- `B₀`, `Lcap`, `θ₀`
  have hB₀ : 0 ≤ t18pdc3cB0 p := t18pdc3cB0_nonneg p hQ.le
  have hLcap : 0 < max A₀ AH₀ + 1 / (4 * i11Upper p D E) := by positivity
  obtain ⟨θ₀, hθ₀, εD, hεD, HD⟩ := c7r4_deep_ceiling (C := Cs) (b := bs) (r₁ := r₁) (θs := θs)
    (Lcap := max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (aH := aX) k₀ hCs hbs hr₁ hθs hLcap haX
  -- `ν`, `εc`, the chain and O9-PC constants
  obtain ⟨ν₀, hν₀, hν₀1, HEx⟩ := c7r4_hExD_order p hQ hθ₀ Hsh
  have hν : 0 < ν₀ / 2 := by positivity
  have hνν : ν₀ / 2 < ν₀ := by linarith
  have hν1 : ν₀ / 2 < 1 := by linarith
  obtain ⟨εc₀, hεc₀, HEx⟩ := HEx hD hDpre hE hEpre c hprof (ν₀ / 2) hν hνν
  obtain ⟨εc, hεc, hεcle, hεcD⟩ := c7r4_epsc_choice (t18pdc3cB0 p) (ν₀ / 2) hεc₀
  obtain ⟨AHν, AHpc, hAHν, hAHpc, HEx⟩ := HEx εc hεc hεcle
  -- O11's span constant, `mE`
  obtain ⟨Λs, hΛs, HO11⟩ := t18F4_o11C7pc p εc AHpc hεc hAHpc
  -- `ℓ`, the shell depth `N₀`
  obtain ⟨ℓ, hℓ, N₀, HEx⟩ := HEx Λs p₀ hp₀
  obtain ⟨N₃, hN₃⟩ := c7r4_occ_choice (Cs := Cs) (Lcap := max A₀ AH₀ + 1 / (4 * i11Upper p D E))
    k₀ hCs hθs hℓ hLcap.le
  -- the macro depth `N₁`, the bad-event radius `ρ`, the deep and meso depths, `hEx`
  set N₁ : ℕ := max N₀ N₃ with hN₁d
  have hρ : 0 < min (9 / 8 : ℝ) (r₁ / bs ^ N₁) := lt_min (by norm_num) (by positivity)
  obtain ⟨ε₂a, hε₂a, HN₂⟩ := c7r4_deepN_large hbs hr₁ N₀
  obtain ⟨ε₂b, hε₂b, HNm⟩ := c7r4_mesoN_large (r₁ := r₁) hbs hr₁ hν N₀
  obtain ⟨εE, hεE, HExb⟩ := HEx N₁ (le_max_left _ _) (fun ε => c7r4DeepN bs r₁ ε)
    (fun ε => c7N₂ bs r₁ ε (ν₀ / 2))
    ⟨min ε₂a ε₂b, lt_min hε₂a hε₂b, fun ε hε => ⟨HN₂ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩,
      HNm ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩⟩⟩
  -- the arm environment's constants at `ℓp := max ℓp AHo`, the composite box record `K₁`
  set AHo : ℝ := AHpc * ((1 + εc) / εc) + 1 with hAHod
  have hAHo0 : 0 ≤ AHo := by positivity
  obtain ⟨Hm₀, αm, ℓm₀, hHm₀, hα0, hα1, hℓ0, hℓp', Hfam⟩ :=
    Hℓp (max c7r4K0.ℓp AHo) (lt_of_lt_of_le (by norm_num [c7r4K0]) (le_max_left _ _))
  have hrI : 0 < i11Upper p D E * (aX / 2) / 32 := by positivity
  set K₁ : T18C7Consts := c7r4Box c7r4K0 aX (i11Upper p D E * (aX / 2) / 32) AHo haX hrI Hm₀ αm ℓm₀
    hα0 hα1 hℓ0 hℓp' (max (AHo / t18o17q Cga ^ t18o17n₀ M₀) (max c7r4K0.ℓp AHo)) (t18o17β Cga) (t18o17β_pos hCga) Λs with hK₁d
  have hK₁self : O1BoxAgreeC7 K₁ K₁ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, -, -, -, -, hK₁Hr, -, -, hK₁ℓp, hK₁αm, hK₁Hm, hK₁ℓm⟩ := c7r4Box_agree hK₁self
  -- the clock condition of the restricted input, at the box record
  have hK₁clk : K₁.ℓp ≤ K₁.Hm := by rw [hK₁ℓp]; exact (le_max_right _ _).trans hK₁Hr
  -- O1C7Fb at `K₁` and the record's threshold, with the profile set in the good levels
  obtain ⟨σ, -, K, fL, UL, Θ, hag, hctr, ⟨M₁, hM₁0, hcm⟩, ⟨fb, hfb0, hfb⟩, ⟨Jp, hJp, hper⟩, hgood⟩ :=
    Hfam K₁ hK₁ℓp hK₁αm hK₁Hm hK₁ℓm hK₁clk A₀ (min p₀ 1) (lt_min hp₀ one_pos) (min_le_right _ _) b₂
      ⟨hb1, hb2, hb3⟩ c₁ hc₁b aX aX le_rfl le_rfl 0
  obtain ⟨hKaf, hKbf, hKwm, hKa', hKrI, hKℓp, hKHm, hKβm, hKΛ, -, -, -, -⟩ := c7r4Box_agree hag
  have : NeZero Jp := ⟨hJp.ne'⟩
  -- the template binders, the lattice, `Work`, `G`, `hbadW`
  obtain ⟨hΘrec, hctrB, hf, hUo, hfΘ, hsuppA, hUsub, hΘw, hΘUi, hΘU, hΘc1, hΘf, hΘa, hΘb, hΘW,
    hposW, hΘbuf, hΘrI, hΘrG⟩ := c7r4_templateBinders p c hc K Θ fL UL c₁ aX K.b' hctr hKa' le_rfl
  have hδ : (0 : ℝ) < c7r4K0.a_f / 256 := by norm_num [c7r4K0]
  have hδ2 : c7r4K0.a_f / 256 ≤ 1 / 2 := by norm_num [c7r4K0]
  obtain ⟨hmesh, hlat, hnear, hsepM⟩ := c7r4Mesh_spec hd1 hδ hδ2
  set mesh : ℤ → ℝ := c7r4Mesh p.d (c7r4K0.a_f / 256) with hmeshd
  set Ml : ℕ := ⌈64 * K.wm * Real.sqrt p.d / (c7r4K0.a_f / 256)⌉₊ + 1 with hMld
  have : NeZero Ml := ⟨Nat.succ_ne_zero _⟩
  have hsepL : ∀ j, 2 * K.wm * (64 : ℝ) ^ j < Ml * mesh j := hsepM K.wm Ml (by
    rw [hMld]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith))
  set lat : ℤ → Space p.d → Space p.d := c7r4Lat mesh with hlatd
  set Work : Distribution p.d → Space p.d → ℤ → Prop :=
    fun h z j => t18WorkC7xLD p D E c aX aX K Θ Cga M₀ lat h z j with hWorkd
  set G : Set ℤ := t18pdbGoodLevels p q₀ Work with hGd
  have hProfG := hgood lat
  obtain ⟨εB, hεB, HB⟩ := Hbad (max A₀ AH₀) (le_max_right _ _) aX aX K Θ hKaf hKbf hctrB Cga M₀ lat
    hlat p₀ hp₀ (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁)) hρ
  -- the counting constants
  have haD : 0 < K.a' := K.h_thr.1
  set H₀ : ℝ := max 1 (max ((max A₀ AH₀ + 1 / (4 * i11Upper p D E)) / K.a')
    (max K.rG (i11Upper p D E * (aX / 2) / 32))) with hH₀d
  have hH₀1 : 1 ≤ H₀ := le_max_left _ _
  set κ : ℝ := min (1 / 2) (i11Upper p D E * (aX / 2) / (8 * H₀)) with hκd
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨α, hα0, hα1, hγ, r, k, hk, hdecay, hrκ, hrk⟩ :=
    c7r4_counting p.d (K₀ := Km) (B₀ := t18pdc3cB0 p) hθ₀ hκ0 hκ1
  -- `v₀`, and the thresholds in `ε`
  set nc : ℕ := Fintype.card (Fin p.d → ZMod Ml) with hncd
  have hCB := t18pdc3cCB_pos nc Jp hB₀
  set v₀ : ℝ := min 1 (ℓ / (12 * max A₀ AH₀ * t18pdc3cCB nc Jp (t18pdc3cB0 p))) with hv₀d
  have hv₀0 : 0 < v₀ := lt_min one_pos (by positivity)
  set Csm : ℝ := max 192 (2 * K.wm) with hCsmd
  have hCsm : 0 < Csm := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hwm0 : 0 < K.wm := lt_of_lt_of_le (by norm_num) K.wm_ge
  obtain ⟨e₁, he₁, -, Hrec⟩ := c7r4_recSmall hB₀ hC hAUp hM.2.1
  obtain ⟨e₂, he₂, -, Hsm⟩ := c7r4_hsmall p.ξ.1 (fb := fb) hν hν1 hB₀ hC hAUp.le
  obtain ⟨e₃, he₃, -, Hterm⟩ := c7r4_hterm_small (AUp := max A₀ AH₀) hεc hB₀ hC
    (c7r4_hterm_cond hν1 hεc hεcD)
  obtain ⟨γm, hγm, εMs, hεMs, HMs⟩ := c7r4_meso_ceiling (ν := ν₀ / 2) k₀ hCs hbs hr₁ hθs hLcap hν
  obtain ⟨e₄, he₄, -, Hsk⟩ := t18pdc3c_smallness k (a := aX) (C := i11Upper p D E) (ℓ₀ := ℓ)
    (v₀ := v₀) (θ₀ := θ₀) (Cl := aX) (γ := θ₀) haX hC hℓ hv₀0 hθ₀ haX.le hθ₀
  obtain ⟨e₅, he₅, -, Hsm5⟩ := t18pdc3c_smallness k (a := aX) (C := i11Upper p D E) (ℓ₀ := ℓ)
    (v₀ := v₀) (θ₀ := θ₀) (Cl := 1) (γ := γm) haX hC hℓ hv₀0 hθ₀ zero_le_one hγm
  have hr11 : 0 < (r₁ / 11) ^ (1 / (ν₀ / 2)) := by positivity
  obtain ⟨εM, hεM0, hle₁, hleB, hleE, hleD, hle₂, hle₃, hlewm, hle64, hle32, hleC, hle11, hle₄,
      hle₅, hleMs, hlegap⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ e₁ ∧ m ≤ εB ∧ m ≤ εE ∧ m ≤ εD ∧ m ≤ e₂ ∧ m ≤ e₃ ∧
      m ≤ 1 / (16 * K.wm) ∧ m ≤ 1 / 64 ∧ m ≤ (64 : ℝ) ^ (-(32 : ℝ)) ∧ m ≤ 1 / Csm ∧
      m ≤ (r₁ / 11) ^ (1 / (ν₀ / 2)) ∧ m ≤ e₄ ∧ m ≤ e₅ ∧ m ≤ εMs ∧
      m ≤ (64 : ℝ) ^ (-(3 / (1 - ν₀ / 2))) := by
    refine ⟨min e₁ (min εB (min εE (min εD (min e₂ (min e₃ (min (1 / (16 * K.wm)) (min (1 / 64) (min ((64 : ℝ) ^ (-(32 : ℝ))) (min (1 / Csm) (min ((r₁ / 11) ^ (1 / (ν₀ / 2))) (min e₄ (min e₅ (min εMs ((64 : ℝ) ^ (-(3 / (1 - ν₀ / 2))))))))))))))))), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨he₁, hεB, hεE, hεD, he₂, he₃, by positivity, by norm_num, by positivity, by positivity,
        hr11, he₄, he₅, hεMs, by positivity⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  -- the menu facts
  obtain ⟨hpt₁, hpt₂, hband₁, hband₂, hptS, hne, hU₁, hU₂⟩ := c7r4_menuFacts p D c
  have hfM : ∀ i : T18C4Lab p.d, IsCMBounded (fun w => (t18c4Θ Θ i).base.f w) M₁ := by
    intro i
    have e : (fun w => (t18c4Θ Θ i).base.f w) = fL i.1 (i.2.1 + 1) i.2.2 :=
      (hctr i.1 (i.2.1 + 1) i.2.2).hf
    rw [e]; exact hcm _ _ _
  have hH1 : (1 : ℝ) ≤ (128 * Real.sqrt p.d / (c7r4K0.a_f / 256) + 5) ^ p.d :=
    one_le_pow₀ (by have := Real.sqrt_nonneg (p.d : ℝ); have : 0 ≤ 128 * Real.sqrt p.d / (c7r4K0.a_f / 256) := by positivity
                    linarith)
  have hCsm16 : 16 ≤ Csm := le_trans (by norm_num) (le_max_left _ _)
  have hεM1 : ∀ ε ∈ Ioo 0 εM, ε ≤ 1 := fun ε hε => (hε.2.trans_le (hle64.trans (by norm_num))).le
  refine S18PairPredecessorDataRPdC7e.intro (i11Upper p D E) rfl hpt₁ hpt₂ hU₁ hU₂ (t18pdc3cB0 p) hB₀
    (T18C4Lab p.d) nc Jp θ₀ ((128 * Real.sqrt p.d / (c7r4K0.a_f / 256) + 5) ^ p.d) hθ₀.le hH1
    (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
    (fun i => (t18c4Θ Θ i).base.f) hf (fun i => (t18c4Θ Θ i).base.U) hUo
    (fun j => (c7r4_cball_bounded _ _).subset (hUsub j))
    (fun ε R e b m Z => c7r4Fcap (fun i => (t18c4Θ Θ i).base.f) hf k Z) (k * M₁)
    (fun ε R e b m Z => c7r4Fcap_cm _ hf k hM₁0 hfM Z)
    (σ - 1) r k hk (1 / 2) v₀ α κ (by norm_num) hv₀0 (min_le_left _ _) hα0 hα1 hκ0.le hγ hdecay hrk
    (fun ε R e b Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z)
    (fun ε R e b m Z hZ => c7r4Fcap_eq _ hf hZ)
    (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b)
    (fun b => by have := assemblyQ_pos b; positivity)
    c₁ K.b' K.rG H₀ hc₁0 hc₁C K.h_thr.2.1 K.h_thr.2.2.2.2.le εM hεM0
    (fun ε hε => Hrec ε ⟨hε.1, lt_of_lt_of_le hε.2 hle₁⟩)
    (fun ε hε R hR e _ b _ => c7r4Grid_card hδ hε.1 (hεM1 ε hε) hR hd1 b Csm _ _)
    (fun ε _ R hR e _ => hne R hR e.1 e.2)
    t18c4zR t18c4radR (fun i => zpow_pos (by norm_num) _) hsuppA K (t18c4Θ Θ) hΘrec
    (c7r4_hCertM p hQ hD hDpre hE hEpre c K Θ hctrB) K.a' haD le_rfl (ν₀ / 2) ⟨hν, hν1⟩
    (fun ε R e b => c7r4Grid_sep hmesh hsepL Csm _ _ ε R b)
    (fun ε R e b => c7r4Grid_van _ hsuppA hCsm16 _ _ ε R b) hptS
    Work G (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
    (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
      (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
      (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
      (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
    (fun ε hε R hR => HB εM hleB ε hε R hR)
    (fun ε hε R hR => HExb ε ⟨hε.1, lt_of_lt_of_le hε.2 hleE⟩ R hR) ?_ ?_
  · -- `hlabCR`: §17 with the builder and O11's span event
    have hb₂R : T18PDaRange p D E b₂ := ⟨hb1, hb2, hb3⟩
    have hfL : ∀ i : T18C4Lab p.d, (t18c4Θ Θ i).base.f = fL i.1 (i.2.1 + 1) i.2.2 :=
      fun i => (hctr i.1 (i.2.1 + 1) i.2.2).hf
    have hfb' : ∀ i z, |(t18c4Θ Θ i).base.f z| ≤ fb := fun i z => by rw [hfL i]; exact hfb _ _ _ _
    have hFsum : ∀ (ε R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
        (b : ℕ × Fin (Fintype.card (Fin p.d → ZMod Ml)) × Fin Jp × ℕ) (m : ℕ)
        (Z : Finset (T18C4Lab p.d)) (z : Space p.d),
        c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z z = ∑ i ∈ Z, (t18c4Θ Θ i).base.f z :=
      fun _ _ _ _ _ Z z => c7r4Fs_apply _ hf Z z
    have hεlt : ∀ ε ∈ Ioo 0 εM, ∀ e : ℝ, εM ≤ e → ε < e := fun ε hε e he => lt_of_lt_of_le hε.2 he
    have hεM1' : εM ≤ 1 := hle64.trans (by norm_num)
    have hεMν : 11 * εM ^ (ν₀ / 2) ≤ r₁ := c7r4_eleven hr₁ hν hεM0.le hle11
    have hAη : ∀ ε ∈ Ioo 0 εM, max A₀ AH₀ + 2 * s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε ≤
        max A₀ AH₀ + 1 / (4 * i11Upper p D E) :=
      fun ε hε => by linarith [c7r4_eta_le hB₀ hC hε.1 (hεM1 ε hε)]
    have hspanE := HO11 D E c hcpos (max A₀ AH₀) A₀ (min p₀ 1) (t08gaPt₁ p D c) (t08gaPt₂ p D c)
      hpt₁ hpt₂ Wm₁ Wm₂ (i11Upper p D E) (t18pdc3cB0 p) Ml Jp θ₀
      (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
      (fun i => (t18c4Θ Θ i).base.f)
      (fun ε R e b m Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1) k (1 / 2) v₀ εM Θ
      Work G (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
      (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
        (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
        (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
        (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
      aX aX AHo K (ν₀ / 2) Λs Cs bs r₁ (fun ε => ⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀)
      (fun ε => c7N₂ bs r₁ ε (ν₀ / 2)) (c7r4Prof Jp) K.wm aX fb ⟨hν, hν1⟩ hB₀ hεcD hKΛ
      (by linarith) hctrB hsuppA hfb' hFsum
      (fun ε hε => Hsm ε ⟨hε.1, hεlt ε hε e₂ hle₂⟩)
    have hidem : ∀ j z, lat j (lat j z) = lat j z := fun j z => c7r4Lat_idem hmesh j z
    obtain ⟨hW7o, hWfac, hW7⟩ := c7r4_workXLD_facts p D E c aX aX K Θ Cga M₀ lat hidem
    have hρc2 : 2 ≤ K.ρc := K.ρc_eq.ge
    have hρcw : K.ρc ≤ K.wm := by have := K.h_wm; have := K.ρc_eq; linarith
    have hrI0 : 0 < K.rI := K.h_thr.2.2.2.1
    have hrG0 : 0 < K.rG := K.h_thr.2.2.2.2
    have hrGH : K.rG ≤ H₀ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hrIH : K.rI ≤ H₀ :=
      le_trans hKrI (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hrIlt : K.rI < i11Upper p D E * (aX / 2) / 16 := by linarith
    have hεw : ∀ ε ∈ Ioo 0 εM, K.wm * ε ≤ 1 / 16 := fun ε hε => by
      have h1 : ε ≤ 1 / (16 * K.wm) := hε.2.le.trans hlewm
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 16 * K.wm)] at h1
      linarith
    have hε48 : ∀ ε ∈ Ioo 0 εM, 48 * ε ≤ 1 := fun ε hε => by linarith [hε.2]
    have hηn : ∀ ε ∈ Ioo 0 εM, 0 ≤ max A₀ AH₀ + 2 * s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε :=
      fun ε hε => by
        have : 0 ≤ s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε := le_max_right _ _
        linarith
    have hterm := c7r4_hterm_design (M := Ml) (J := Jp) (mesh := mesh) (Csm := Csm)
      (t08gaPt₁ p D c) (t08gaPt₂ p D c) hεc hν.le hεM1'
      (fun ε hε => Hterm ε ⟨hε.1, hεlt ε hε e₃ hle₃⟩) hηn
    have hspanIn := t18F4_o12C7A p D E c _ _ _ _ _ hpt₁ hpt₂ _ _ _ _ _ _ _
      (fun i => (t18c4Θ Θ i).base.f) _ _ _ _ _ _ _ _ _ _ _ _ _ hctrB hspanE
    have hbuild := o16c7_o13c7bVH_holds p D E c hcpos (max A₀ AH₀) A₀ (min p₀ 1)
      (t08gaPt₁ p D c) (t08gaPt₂ p D c) hpt₁ hpt₂ hband₁ hband₂ Wm₁ Wm₂ (i11Upper p D E)
      (t18pdc3cB0 p) Ml Jp θ₀
      (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
      (fun i => (t18c4Θ Θ i).base.f) (fun i => (t18c4Θ Θ i).base.U)
      (fun ε R e b m Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1) r k (1 / 2) v₀ κ
      (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b) c₁ εM Θ K.a' Work G
      (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
      (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
        (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
        (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
        (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
      aX aX K εc AHpc AHo (ν₀ / 2) Λs Cs bs r₁
      (fun ε => ⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (fun ε => c7N₂ bs r₁ ε (ν₀ / 2)) (c7r4Prof Jp)
      K.wm aX K.ρc fb K.b' K.rG K.rI H₀ K.rG K.rI
      hεw hε48 (c7r3_hwin hbs hν.le hν1.le hεM1' hεMν) hεc hAHpc le_rfl hKℓp hν hB₀ rfl hk haX
      hKa' le_rfl le_rfl hC (fun b => rfl) hρc2 hρcw hH₀1 hrG0.le hrGH hrI0.le hrIH hrIlt hrκ le_rfl
      hfb' hFsum hsuppA hUsub hΘw hΘUi hΘU hΘc1 hΘf hΘa K.h_thr.2.1.le (fun b => le_rfl) hΘb hΘW
      hposW hΘbuf ⟨hrI0.le, le_rfl⟩ ⟨hrG0.le, le_rfl⟩ hΘrI hΘrG hterm (c7r4_harmsIn p D c K Θ hctrB)
      hspanIn hW7 hctrB
    have hεC : ∀ ε ∈ Ioo 0 εM, Csm * ε ≤ 1 := fun ε hε => by
      have h1 : ε ≤ 1 / Csm := hε.2.le.trans hleC
      rw [le_div_iff₀ hCsm] at h1
      linarith
    have H17 := c7r4_hlabCR_of_parts p D E c hcpos hc (max A₀ AH₀) A₀ (min p₀ 1)
      (t08gaPt₁ p D c) (t08gaPt₂ p D c) hpt₁ hpt₂ hband₁ hband₂ Wm₁ Wm₂ (i11Upper p D E)
      (t18pdc3cB0 p) Ml Jp θ₀
      (fun ε R e => c7r4Grid p.d Ml Jp mesh Csm (t08gaPt₁ p D c R e.1) (t08gaPt₂ p D c R e.2) ε R)
      (fun i => (t18c4Θ Θ i).base.f) (fun i => (t18c4Θ Θ i).base.U)
      (fun ε R e b m Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1)
      (c7r4ProfAt p D E c A₀ (min p₀ 1) b₂ (σ - 1)) (c7r4ProfAt_sub (σ - 1) hb₂R) r k (1 / 2) v₀ κ
      (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b) c₁ εM Θ K.a' Work G
      (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) (min (9 / 8 : ℝ) (r₁ / bs ^ N₁))
      (fun ε R => c7r4ExD p D c ℓ Cs bs (r₁ * R) 1 (⌈θs * N₁⌉₊ - k₀)
        (⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) N₁ (c7r4DeepN bs r₁ ε)
        (⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (c7N₂ bs r₁ ε (ν₀ / 2)) εc AHν AHpc
        (c7Nν ε (ν₀ / 2)) (t18pdc3cB0 p) (ν₀ / 2) θ₀ Λs ε R)
      aX aX K Cga M₀ εc AHpc AHo (ν₀ / 2) Λs ℓ Cs bs r₁ (⌈θs * N₁⌉₊ - k₀) N₁
      (fun ε => ⌈θs * c7N₂ bs r₁ ε (ν₀ / 2)⌉₊ - k₀) (fun ε => c7N₂ bs r₁ ε (ν₀ / 2))
      (fun ε => ⌈θs * c7r4DeepN bs r₁ ε⌉₊ - k₀) (fun ε => c7r4DeepN bs r₁ ε)
      (c7r4Prof Jp) K.wm aX lat (c7r4Idx mesh) mesh hW7o (fun ω z j _ => c7r4Lat_site hmesh j z)
      hWfac (fun z j => hnear j z) (fun ω => c7r4_workCrossing_of_workXLD p D E c aX aX K Θ Cga M₀ lat hδ2 hlat ω)
      (c7r4_hgridD_design p D E Ml Jp Θ (fun z j k => (hper z j k).1) hmesh (t08gaPt₁ p D c) (t08gaPt₂ p D c) c Work G hεC)
      (fun ε hε R hR ω h => c7r4ExD_facts h)
      (c7r4_hdensG_profAt p D E c A₀ (min p₀ 1) b₂ (σ - 1) hProfG (by norm_num) hle64)
      hle64 hle32 hCs.le hbs hr₁ hbr₁ (min_le_left _ _) (min_le_right _ _)
      (hN₃ N₁ (le_max_right _ _)) hAη hB₀ hθ₀.le haX hAUp hℓ (min_le_right _ _) hmesh hsepL haX
      (fun ε hε => (HD ε ⟨hε.1, hεlt ε hε εD hleD⟩).1)
      (fun ε hε => (HD ε ⟨hε.1, hεlt ε hε εD hleD⟩).2)
      (fun ε hε => (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).1)
      (fun ε hε => c7r4_smallN_mono haX (Nat.cast_nonneg _) (sq_nonneg _)
        (HD ε ⟨hε.1, hεlt ε hε εD hleD⟩).2 (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).2.1)
      (fun ε hε => c7r4_smallN_mono haX (Nat.cast_nonneg _) (sq_nonneg _)
        (HMs ε ⟨hε.1, hεlt ε hε εMs hleMs⟩) (Hsm5 ε hε.1 (hεlt ε hε e₅ hle₅)).2.1)
      (fun ε hε => (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).2.2.1)
      (fun ε hε => (Hsk ε hε.1 (hεlt ε hε e₄ hle₄)).2.2.2)
      hΛs.le hν.le (fun ε hε => c7r4_gap_small hν1 hε.1 (hε.2.le.trans hlegap))
      hCga hAHo0 ((le_max_left _ _).trans hKHm) hKβm hbuild hspanE
    exact H17
  · -- `hlabLCV`: §20 at the design, then the narrower profile set
    obtain ⟨hgDae, hgEae, hfinae⟩ := c7r4_aeFacts p hQ hD hDpre hE hEpre c
    have H20 := c7r4_hlabLCV_design p D E c (max A₀ AH₀) A₀ (min p₀ 1) (t08gaPt₁ p D c)
      (t08gaPt₂ p D c) Wm₁ Wm₂ (i11Upper p D E) hpt₁ hpt₂ (t18pdc3cB0 p) Ml Jp θ₀ mesh hmesh Csm
      (fun i => (t18c4Θ Θ i).base.f) (fun i => (t18c4Θ Θ i).base.U)
      (fun ε R e b Z => c7r4Fs (fun i => (t18c4Θ Θ i).base.f) hf Z) (σ - 1) r k (1 / 2) κ
      (fun b => aX / 2 * k * assemblyQ b) (fun b => K.b' * assemblyQ b) c₁ K.b' K.rG H₀ εM K Θ fL UL
      K.a' hgDae hgEae hfinae hcpos hc hctr hfΘ hsuppA hsepL (le_max_left _ _) (le_max_right _ _)
      hUsub (fun ε R e b Z w => c7r4Fs_apply _ hf Z w) (fun b => le_rfl) le_rfl hAUp haD
      (fun ε hε => by
        have h1 := c7r4_eta_le hB₀ hC hε.1 (hεM1 ε hε)
        have h2 : (max A₀ AH₀ + 2 * s18RecEta (t18pdc3cB0 p) (i11Upper p D E) ε) / K.a' ≤
            (max A₀ AH₀ + 1 / (4 * i11Upper p D E)) / K.a' :=
          div_le_div_of_nonneg_right (by linarith) haD.le
        exact h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
    exact fun Sel hSel ε hε R hR hd => H20 Sel hSel ε hε R hR
      (t18pda_scaleDensityAt_mono (c7r4ProfAt_sub (σ - 1) ⟨hb1, hb2, hb3⟩) hd)

/-- **Field 4 from the restricted certificate input** (Lemma 13.28's input at clocked box records
only). -/
theorem o16c7e_field_clk (p : Parameters) (hQ : 0 < Q p) (H : O1CertSConstructInputClk p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_recordDataC7e p hQ (o16_spanClauseNullMeas_holds p)
    (o16c7e_holds_clk p hQ H)

end PositiveQMetric

#print axioms PositiveQMetric.O1CertSConstructInputAll.toClk
#print axioms PositiveQMetric.c7clk_o1c7Fb_of_construct
#print axioms PositiveQMetric.c7clk_certProfAt
#print axioms PositiveQMetric.c7clk_profAt_goodXLD
#print axioms PositiveQMetric.c7clk_marginal_order
#print axioms PositiveQMetric.c7clk_box_clk
#print axioms PositiveQMetric.c7clk_agree_clk
#print axioms PositiveQMetric.o16c7e_holds_clk
#print axioms PositiveQMetric.o16c7e_field_clk
