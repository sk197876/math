(** Federer (1969), 4.5.9(3),(5),(14),(15), pp. 491–494. The
    characteristic carrier and the endpoint comparison give (5).
    The Borel-indicator section formula and (16) give (15), and
    the actual covering theorem 4.5.4 yields finite approximate limits. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanBlockLinearMaps
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed NormalCurrentsUP
  HausdorffMeasure MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  LebesgueScalarMeasure MeasureIntegralUP RectifiableSetUP TopologicalBorel
  MetricDensities NormalTopSlab NormalTopSlabForm NormalTopCoefficient
  SubgraphCurrentHead SubgraphCurrentStatement SubgraphCurrentRegionBorel
  SubgraphCurrentBoundary SubgraphNormalTopInputs
  GaussGreenExteriorNormal GaussGreenCharacteristicDegreeTransport
  SubgraphCoreSignedGaussGreen SubgraphCoreReducedBoundary
  SubgraphCoreCarrierFromEndpoints SubgraphCoreJumpTheorem
  SubgraphCoreJumpBorelException SubgraphCoreEndpointActualContent
  SubgraphCoreSectionEndpoint SubgraphCoreGapVariation
  SubgraphCoreCoareaTailPerimeterCover SubgraphCoreCoareaTailExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailFromVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R N))).
Local Notation ZT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation rep := (@is_integration_representable_current R h2 N n setT hU).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation gamma P hP :=
  (@CurrentOpenAmbientVariation.value R h2 N n setT hU P hP).
Local Notation gammaB T hB :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
Local Notation hyp := (@subgraph_current_hypotheses R h2 n).
Local Notation H := (@hausdorff_measure R Z d).
Local Notation HA := (@hausdorff_measure R X n).
Local Notation B f := (@subgraph_core_reduced_boundary R n f).
Local Notation E f := (subgraph_current_jump f).
Local Notation lo f := (subgraph_current_lower f).
Local Notation hi f := (subgraph_current_upper f).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).

(** Source for [subgraph_core_signed_gauss_green_carrier]: the
    application to S of the Gauss–Green carrier theorem in Federer
    4.5.9(5), p. 491. The original signed current has the same
    ambient variation as the unsigned characteristic boundary. *)
Lemma subgraph_core_signed_gauss_green_carrier (f : Z -> R) (hS : rep (S f)) :
  gamma (S f) hS = measure_restrict HA (B f) /\
  measure_almost_everywhere_on HA (~` B f) [set x : X |
    partial_function_graph (@metric_density R XT n (gamma (S f) hS)) x 0%E].
Proof.
have [hT eGamma] := @subgraph_core_signed_characteristic_variation R h2 n f hS.
have [eMu hZero] := @federer_4_5_6_1_3_at_top_degree R h2 n N (addn1 n)
  (subgraph_current_region f) (subgraph_current_region_measurable f).1 hT.
split; first by rewrite eGamma.
rewrite eGamma.
apply: (@measure_almost_everywhere_on_implication R X HA (~` B f) _).2.
apply: (@measure_almost_everywhere_mono R X HA
  (@hausdorff_measure_is_measure R X n) _ _ _
  ((@measure_almost_everywhere_on_implication R X HA (~` B f) _).1 hZero)).
by move=> x hx hBx; exact (hx hBx).1.
Qed.

(** Source for [federer_4_5_9_5]: the original variation of S is
    the Hausdorff measure restricted to C, on every set, in
    Federer 4.5.9(5), p. 482 and pp. 491–493. *)
Theorem federer_4_5_9_5 (T : C) (f : Z -> R) (hHyp : hyp T f)
    (hS : rep (S f)) :
  gamma (S f) hS = measure_restrict HA (subgraph_current_core f).
Proof.
have [hF _ _] := hHyp.
have [eMu hZero] := @subgraph_core_signed_gauss_green_carrier f hS.
have hCarried := @subgraph_core_reduced_boundary_variation_carried R n f hF
  (gamma (S f) hS) eMu.
have hGood := @federer_4_5_9_17 R h2 d f T hHyp.
have [Bad [hBB [hBE [hBN hGoodOn]]]] :=
  @subgraph_core_jump_borel_exception R d f hGood.
have hBase b : (E f `\` Bad) b -> exists u : Z,
    forall s : R, (lo f b < s%:E < hi f b)%E ->
      @is_gauss_green_exterior_normal R n ([set x : Z | s <= f x]) b u.
  move=> hb; have [u [_ [hBase _]]] := hGoodOn b hb.
  by exists u.
have hLift b : (E f `\` Bad) b -> forall x : X, p x = b ->
    (lo f b < (h x)%:E < hi f b)%E -> B f x.
  move=> hb x hx hxH.
  have [u [_ [_ hLift]]] := hGoodOn b hb.
  by exists (i u); exact: hLift x hx hxH.
apply: (@subgraph_core_carrier_from_endpoints R d f hF
  (gamma (S f) hS) Bad hBN hLift eMu hZero).
exact: (@subgraph_core_endpoint_actual_content_density_comparison R h2 d T f
  hHyp hS hCarried Bad hBB hBE hBN hBase).
Qed.

(** Source for [federer_4_5_9_14_indicators]: the Borel-indicator
    specialization of Federer 4.5.9(14), p. 483, now using (5). *)
Theorem federer_4_5_9_14_indicators (T : C) (f : Z -> R) (hHyp : hyp T f)
    (hB : repB (bd T)) (W : set ZT) :
  borel_set W -> is_measure_integral (@lebesgue_scalar_measure R)
    (partial_function_total (fun s : R => H (W `&` [set x : Z |
      (lo f x <= s%:E)%E /\ (s%:E <= hi f x)%E]))) (gammaB T hB W).
Proof.
move=> hW.
have [hS _] := @subgraph_normal_top_inputs R h2 d f T hHyp.
exact: (@subgraph_core_section_14_of_core_variation R h2 d T f hHyp
  hS.1 hB W (@federer_4_5_9_5 T f hHyp hS.1) hW).
Qed.

(** Source for [federer_4_5_9_15]: the approximate-height gap
    integrated against H^(n-1) on every Borel subset of the jump
    set, as stated on p. 483 and proved on p. 493. *)
Theorem federer_4_5_9_15 (T : C) (f : Z -> R) (hHyp : hyp T f)
    (hB : repB (bd T)) (W : set ZT) :
  borel_set W -> W `<=` E f ->
  is_measure_integral (measure_restrict H W)
    (partial_function_total (fun x : Z => (hi f x - lo f x)%E))
    (gammaB T hB W).
Proof.
move=> hW hWE.
apply: (@subgraph_core_gap_variation_of_sections R h2 d T f hB W
  (@federer_4_5_9_16 R h2 d f T hHyp) hWE).
exact: (@federer_4_5_9_14_indicators T f hHyp hB W hW).
Qed.

(** Source for [subgraph_core_finite_limits_of_variation_and_jump]:
    the finite approximate limits of Federer 4.5.9 (3), p. 494,
    conditional on the original (5) and (16). The inputs to
    Fubini in (15) follow from the Borel indicator case of (14). *)
Lemma subgraph_core_finite_limits_of_variation_and_jump :
  (forall (T : C) (f : Z -> R), hyp T f -> exists hS : rep (S f),
    gamma (S f) hS = measure_restrict (@hausdorff_measure R X n)
      (subgraph_current_core f)) ->
  (forall (T : C) (f : Z -> R), hyp T f ->
    is_countably_measure_m_rectifiable H d (subgraph_current_jump f)) ->
  forall (T : C) (f : Z -> R), hyp T f ->
  measure_almost_everywhere H [set x : Z |
    (subgraph_current_lower f x \is a fin_num) /\
    (subgraph_current_upper f x \is a fin_num)].
Proof.
move=> h5 h16.
apply: (@subgraph_core_coarea_tail_finite_limits_of_sections R h2
  (@subgraph_core_coarea_tail_perimeter_cover R h2) d h16).
move=> P g hP hB A hA _ mA _.
have [hS hVar] := h5 P g hP.
exact: (@subgraph_core_section_14_of_core_variation R h2 d P g hP hS hB A
  hVar hA).
Qed.

(** Source for [federer_4_5_9_3]: both approximate limits are
    finite at H^(n-1)-almost every point, Federer 4.5.9(3),
    p. 482. The proof on p. 494 uses (13), the gap formula (15),
    and the covering estimate 4.5.4. *)
Theorem federer_4_5_9_3 :
  forall (T : C) (f : Z -> R), hyp T f ->
  measure_almost_everywhere H [set x : Z |
    (lo f x \is a fin_num) /\ (hi f x \is a fin_num)].
Proof.
apply: (@subgraph_core_coarea_tail_finite_limits_of_gap R h2
  (@subgraph_core_coarea_tail_perimeter_cover R h2) d).
move=> T f hHyp hB W hW hWE.
exact: (@federer_4_5_9_15 T f hHyp hB W hW hWE).
Qed.

End SubgraphCoreCoareaTailFromVariation.
