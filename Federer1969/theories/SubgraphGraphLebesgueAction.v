(** Federer (1969), 4.5.9 (1), pp. 486–487. The action of the subgraph
    boundary on a test is the integral of the test along the oriented
    graph. This is the common formula used by the contractions on p. 487. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocalAgreement InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorMaps
  AlternatingPairing AlternatingForms Bilinear CurrentSpaces
  CurrentSupportGeometry
  CurrentLipschitzLebesgueActionIntegrand MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  EuclideanLebesgueDimensions CharacteristicFunctionUP
  CharacteristicFunctionSealed SummableRealFunctionUP LipschitzUP
  NormalTopSlabForm SubgraphCurrentBoundary SubgraphGraphMap
  SubgraphLipschitzModification SubgraphBoxProduct SubgraphPushforwardAction
  SubgraphPushforwardImage SubgraphGraphDifferential
  SubgraphDifferentiableAlmost SubgraphGraphOrientation
  SubgraphChartLebesgueAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphGraphLebesgueAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation D := (@current_test_space R h2 (n + 1) setT hU n).
Local Notation test := (@current_test_value R h2 (n + 1) setT hU n).
Local Notation spt := (@current_test_support R h2 (n + 1) n setT hU).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation DG L := (iota + hom_comp (@subgraph_vertical R n) L).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation ft r := (subgraph_lipschitz_modification f r).
Local Notation gt r := (subgraph_graph_map (ft r)).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation chi r := (@CharacteristicFunction.value R Z (Qo r)).

(** Source for [subgraph_graph_lebesgue_action]: the 4.1.25 action
    used in the observations following Federer 4.5.9 (1), pp. 486–487.
    The compact chart formula gives the same integrand on the source
    ball, and both tests vanish outside it (supplied proof detail). *)
Lemma subgraph_graph_lebesgue_action (psi : D) :
  is_measure_integral Leb
    (real_total_integrand (fun x =>
      pairing (subgraph_graph_orientation f x) (test psi (g x))))
    (@current_value R h2 (n + 1) setT hU n S psi)%:E.
Proof.
have [c [hc hpsi]] := subgraph_test_support_radius_target psi.
pose r := c + 1.
have hr : 0 < r by rewrite /r addr_gt0.
have hSupport y : spt psi y -> NX y < r.
  by move=> /hpsi hy; apply: (le_lt_trans hy); rewrite /r ltrDl.
rewrite (federer_4_5_9_1_action hLip hr
  (subgraph_modification_graph_local hLip hr) hSupport).
have hLeb := euclidean_lebesgue_is_measure R n.
apply: (measure_integral_almost_equal hLeb
  (subgraph_chart_lebesgue_action hLip hr psi)).
apply: (measure_almost_everywhere_mono hLeb _
  (subgraph_modification_differentiable_almost hLip hr)) => x [L hL].
exists (pairing (subgraph_graph_orientation f x) (test psi (g x)))%:E.
split; last exact/real_total_integrand_graph.
apply/current_lipschitz_lebesgue_action_integrand_graph.
exists (DG L); split; first exact: subgraph_graph_differential hL.
case: (ltP (NZ x) r) => hx.
- have hLf : has_norm_differential NZ NA setT f x L.
    apply: (@norm_differential_local_agreement R Z R^o NZ NA hNZ
      setT setT (ft r) f x L (r - NZ x)) hL.
    - by rewrite subr_gt0.
    - by [].
    - move=> v hv _; apply: subgraph_lipschitz_modification_agree.
      apply: (le_trans (real_seminorm_triangle hNZ.1 _ _)); by lra.
  have hchi := @CharacteristicFunction.laws R Z (Qo r).
  by rewrite (characteristic_on_set hchi (subgraph_ball_cube hx)) scale1r
    (subgraph_graph_modification_agree f hx)
    (subgraph_graph_orientation_value hLf).
- have hOff (u : Z -> R) : test psi (subgraph_graph_map u x) = 0.
    apply: subgraph_test_outside_zero => hS.
    have := lt_le_trans (hSupport _ hS) hx.
    by rewrite ltNge subgraph_graph_norm_ge.
  by rewrite !hOff !(lin0 ((@pairing_bilinear R X R^o n).2 _)).
Qed.

End SubgraphGraphLebesgueAction.
