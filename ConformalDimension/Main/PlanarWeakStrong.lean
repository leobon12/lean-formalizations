import LQGMetric.Assembly.MainFinal
import LQGMetric.Assembly.MainOpenG
import LQGMetric.Assembly.MainOpenL
import LQGMetric.Papers.GM.S1.WeakStrong

/-!
# Weak ⇒ strong for the planar γ-LQG metric, `0 < γ < 2` (blueprint D §4.3)

`isStrongLQGMetric_of_isWeakLQGMetric`: every weak γ-LQG metric (`LQGMetric.IsWeakLQGMetric γ D c`, the class of
Dubédat–Falconet–Gwynne–Pfeffer–Sun / Gwynne–Miller) is a strong γ-LQG metric, unconditionally: Gwynne–Miller's
Lemma 1.10 (`LQGMetric.GM.gm_l1_10`) with its two inputs, GM Theorem 1.9 (`gmWeakUniqueness_proved`) and DFGPS
Theorem 1.5 (`dfgpsScaling_proved`), assembled without hypotheses from the final route of the `LQGMetric` library
(`MainOpenG`, `MainOpenL`, `MainFinal`). This is the route of Corollary 1.3 for `d = 2` (ruling C7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension

open LQGMetric LQGMetric.Blueprint

/-- **GM Theorem 1.9 (weak uniqueness)**, without hypotheses (chain of `LQGMetric.Assembly.MainOpenG`–`MainFinal`). -/
theorem gmWeakUniqueness_proved : GMWeakUniqueness := by
  have hexp : DZZ.DZZLem53ExpAll := DZZ.dzzLem53ExpAll_of_hbadB l53HbadBAll_proved
  have hRest := CONF.confThm3_9RestAll_of_exp hexp
  have hD : DG.DZZInputsDG := DZZ.dzzInputsDG_of_exp hexp
  have hC3 : CONFSection3 := confSection3_openL CONF.ZBM.confLem2_10AtConfU_holds hRest hD
  have h37 : DGLem3_7 := DG.L37Q.dgLem3_7
  have h316 : DGProp3_16 := DG.dgProp3_16_of_lem37 h37
  have hD' : DG.DZZInputsDGForm := DG.dzzInputsDGForm_of hD
  have hDG := DG.wire_dgThm1_5_of h37 h316 hD'
  have hKU := DG.wire_dgThm1_5KU_of h37 h316 hD'
  have hP321 := DG.wire_dgProp3_21_of h37 hD'
  have hS : DFGPSScaling :=
    DFGPS.dfgpsScaling_of_lem3_6 LM.lmLem3_1a (DFGPS.L36.lem3_6_of_DG hKU hP321)
  have h38 : DFGPSLem3_8 := DFGPS.dfgpsLem3_8_of hS LM.lmLem3_1a
  have hC27 : CONFLem2_7 := CONF.confLem2_7 h38
  have hC14 : CONFThm1_4 := CONF.confThm1_4 h38 hC3
  exact gm_weak_uniqueness_reducedS (GM.gm_P4_12S h38 hC27 hC14 hC3
      (GM.p412n_P412OfL36AE0' GM.p412o_confRKAddConst)) hDG hKU hP321 hC27 hC14

/-- **DFGPS Theorem 1.5 (scaling)**, without hypotheses. -/
theorem dfgpsScaling_proved : DFGPSScaling := by
  have hexp : DZZ.DZZLem53ExpAll := DZZ.dzzLem53ExpAll_of_hbadB l53HbadBAll_proved
  have hD : DG.DZZInputsDG := DZZ.dzzInputsDG_of_exp hexp
  have h37 : DGLem3_7 := DG.L37Q.dgLem3_7
  have h316 : DGProp3_16 := DG.dgProp3_16_of_lem37 h37
  have hD' : DG.DZZInputsDGForm := DG.dzzInputsDGForm_of hD
  exact DFGPS.dfgpsScaling_of_lem3_6 LM.lmLem3_1a
    (DFGPS.L36.lem3_6_of_DG (DG.wire_dgThm1_5KU_of h37 h316 hD') (DG.wire_dgProp3_21_of h37 hD'))

/-- **Weak ⇒ strong, planar (GM Lemma 1.10), unconditional.** For `0 < γ < 2`, every weak γ-LQG metric is a strong
γ-LQG metric. -/
theorem isStrongLQGMetric_of_isWeakLQGMetric {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {D : LQGMetric.DistC → LQGMetric.ContMetric} {c : ℝ → ℝ} (hD : LQGMetric.IsWeakLQGMetric γ D c) :
    LQGMetric.IsStrongLQGMetric γ D :=
  GM.gm_l1_10 hγ hγ2 gmWeakUniqueness_proved dfgpsScaling_proved hD

end ConformalDimension
