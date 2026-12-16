(** Kolasiński, Lemma 9.14. Apply the cylinder tilt comparison
    at radius s/2 to the ambient restriction of the stationary
    varifold. This is the scale in the definition of psi(s). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteCoordinates HomInner EuclideanHomOperator HomSpaceTopology MetricSubsetBackground
  MetricClosedBalls EuclideanBallVolume MeasureDensity MeasurePushforward MeasureSubsetIntegral
  MeasureUpperIntegralMonotone MeasureIntegralGraphEquivalence MeasureBoundGraphEquivalence
  PartialZeroExtension SummableRealFunctionUP.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From MK2 Require Import Section8TiltMeasures Section8FieldTiltMeasures HeightCylinderGeometry
  DecayExcess DecaySetupScalars DecayComparisonTiltScale DecayComparisonTiltNorms DecayComparisonCylinderTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTiltSmall.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (Hom (E n) (E n)).
Local Notation Y := (inner_metric_space (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n))).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation radius := (@mk2_9_8_normalised_excess R).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E k)) (A : set (X k)) (t : X k -> GA).
Variable ambient_tangent : X n -> H.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation C r := (@mk2_closed_cylinder R n k T (0:X n) r r).
Local Notation B r := (@metric_closed_ball R (X n) (0:X n) r).
Local Notation tau r := (fine (@mk2_9_8_tau R k l U T (0:X n) r V)).
Local Notation psi r := (fine (@mk2_9_8_psi R k l U T (0:X n) r V p A t)).

Theorem mk2_9_14_local_comparison_tilt_small (r epsilon Delta L : R) :
  0 < r -> 0 < epsilon -> 0 <= L -> L <= Delta*epsilon -> allard_local_varifold V ->
  C r `<=` U -> (forall z, C r z -> A (p z)) ->
  continuous (fun z : X n => (ambient_tangent z:Y)) ->
  (forall z, C r z -> ambient_tangent z = (set_val (t (p z)) : H)) ->
  (forall z, onorm (ambient_tangent z-(set_val T:H)) <= L) ->
  (local_varifold_weight V (C r) <= (2*Q%:R*omega*(4*r)^+k)%:E)%E ->
  (mk2_squared_tilt T ambient (B (2*r)) <=
    ((((2:R)^+k*2)^-1*epsilon^+2)*(2*r)^+k)%:E)%E ->
  psi r <= @mk2_9_2_height_constant R k Q Delta*epsilon.
Proof.
move=> r0 epsilon0 L0 small_slope is_V inside_U inside_A continuous_tangent agrees slope weight_upper tilt_upper.
pose cut := @allard_local_base_cut R n k U V (C r).
have compact_C := @mk2_closed_cylinder_compact R n k T (0:X n) r r.
have is_cut := @allard_local_base_cut_varifold R n k U V (C r) is_V compact_C inside_U.
have weight_cut : varifold_weight cut (C r) = local_varifold_weight V (C r).
  rewrite /varifold_weight /measure_pushforward /local_varifold_weight.
  exact: (@allard_local_base_cut_agreement R n k U V (C r) (pi @^-1` C r) (fun _ hz => hz)).
have C0 : 0 <= 2*Q%:R*omega by rewrite !mulr_ge0 ?ler0n //; exact: ltW (@euclidean_unit_ball_volumeE R k).2.
have compact_order := @mk2_9_14_tilt_compare_on_closed_cylinder R n k cut (C r) T ambient_tangent
  r (2*Q%:R*omega) L r0 C0 L0 is_cut compact_C continuous_tangent slope
  (ltac:(by rewrite weight_cut)).
have graph_domain : @mk2_9_8_graph_cylinder R k l U T (0:X n) r p A = C r.
  apply/seteqP; split=> z; first by move=> [[_ Cz] _].
  by move=> Cz; split; [split; first exact: inside_U|exact: inside_A].
have tau_domain : U `&` C r = C r.
  by apply/seteqP; split=> z; [move=> [_ Cz]|move=> Cz; split; first exact: inside_U].
have tau_cut : fine (radius r k (mk2_squared_tilt T cut (C r))) = tau r.
  rewrite /mk2_9_8_tau tau_domain /mk2_squared_tilt /measure_pushforward.
  by rewrite (@allard_local_base_cut_density_agreement R n k U V (C r) (pi @^-1` C r) _
    is_V compact_C inside_U (fun _ hz => hz)).
have psi_cut : fine (radius r k (mk2_field_squared_tilt ambient_tangent cut (C r))) = psi r.
  rewrite /mk2_9_8_psi graph_domain /mk2_field_squared_tilt /measure_pushforward.
  rewrite (@allard_local_base_cut_density_agreement R n k U V (C r) (pi @^-1` C r) _
    is_V compact_C inside_U (fun _ hz => hz)).
  rewrite measure_with_density_laws /measure_subset_upper_integral.
  congr (fine (radius r k _)).
  apply: measure_upper_integral_graph_equivalent=> z value.
  rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
  case: (pselect (C r z.1))=> hz.
  - have gap : (set_val z.2 : H)-ambient_tangent z.1 = -((set_val (t (p z.1)) : H)-set_val z.2).
      by rewrite (agrees z.1 hz) opprB.
    by rewrite /mk2_field_squared_tilt_weight gap /euclidean_operator_norm
      (hom_operator_norm_opp (IP n) (IP n) (@coordinate_basisP R n)).
  by split; move=> [[Az _]|outside]; [exfalso; exact: hz Az|right|exfalso; exact: hz Az|right].
rewrite tau_cut psi_cut in compact_order.
have /andP[_ tau_upper] := @mk2_9_12_tau_upper R k l U V T r epsilon r0 epsilon0 is_V tilt_upper.
exact: (@mk2_9_14_tilt_constant R k (2*Q%:R*omega) Delta epsilon (psi r) (tau r) L
  tau_upper small_slope compact_order).
Qed.

End ComparisonTiltSmall.
