(** Federer (1969), 4.5.9(31), p. 504. The spatial integral
    of the derivative norm over positive values is the scalar
    integral of the Hausdorff masses of the positive levels.
    This is coarea 3.2.11, pp. 248–249, restricted to the positive set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws RealMetricBackground
  NormRegularity NormClassOneUP FiniteCoordinates EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanLebesgue EuclideanLebesgueDimensions EuclideanLebesgueRegularity
  LebesgueScalarMeasure EuclideanCoareaFormula EuclideanTargetJacobianMeasurable
  EuclideanLinearJacobian CoareaLinearDuality EuclideanRectangularAdjoint Jacobian JacobianUP
  HausdorffMeasure MappingMultiplicity CovariantMeasureOpenMeasurability
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral
  InjectivePushforwardIntegral MeasurePushforward PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtension ExtendedRealOrderTopology SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphPositiveLevelCoarea.
Variable R : realType.
Variable k : nat.
Local Notation n := (k.+2).
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation Y j := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation Leb j := (@euclidean_lebesgue_measure R j).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation HL := (@hausdorff_measure R (Y n) k.+1).
Local Notation Full := (@setT (X n)).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).
Variables (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)).
Hypotheses (hLip : @is_metric_lipschitz R (Y n) (Y 1) Full f)
  (hD : @is_norm_class_one_field R (X n) (X 1) (N n) (N 1) Full f D)
  (hCont : continuous (fun x : Y n => (p (f x) : real_line_metric R))).
Local Notation Grad x := (N n (euclidean_rectangular_adjoint (D x) (@coordinate_basis R 1 ord0))).
Local Notation Pos := [set x : Y n | 0 < p (f x)].
Local Definition Perim (t : R) :=
  if 0 < t then HL [set x | f x = e t] else 0%E.
Local Notation F y := (@hausdorff_measure R (Y n) (n-1) (mapping_fibre f Pos y)).

Local Lemma subgraph_level_jacobian_graph x y :
  partial_function_graph (extended_euclidean_target_jacobian f) x y <-> y=(Grad x)%:E.
Proof.
have hJ : partial_function_graph (extended_euclidean_target_jacobian f) x (Grad x)%:E.
  rewrite /extended_euclidean_target_jacobian.
  exists (Grad x); split; last reflexivity.
  apply: (euclidean_jacobian_graph 1 Full f x _).2.
  exists (D x); split.
    exact: (@norm_class_one_differential R (X n) (X 1) (N n) (N 1) Full f D hD x Logic.I).
  by rewrite euclidean_target_jacobian_adjoint euclidean_one_linear_jacobian.
split; last by move=> ->.
move=> hy; exact: (@partial_function_single_valued (X n) (extended_real_line R)
  (extended_euclidean_target_jacobian f) x y (Grad x)%:E hy hJ).
Qed.

(** Source for [subgraph_positive_level_coarea]: the first equality
    in the regularised isoperimetric argument of Federer 4.5.9(31), p. 504,
    applied to the positive part of the spatial function. *)
Theorem subgraph_positive_level_coarea a :
  is_measure_subset_integral (Leb n) Pos (real_total_integrand (fun x => Grad x)) a ->
  is_measure_integral L (partial_function_total (fun t : R => (Perim t : extended_real_line R))) a.
Proof.
move=> hA.
have hPos : measure_measurable (Leb n) Pos.
  apply: (@borel_regular_borel_measurable R _ _ (@euclidean_lebesgue_is_measure R n)
    (@euclidean_lebesgue_borel_regular R n)).
  exact: (open_borel_set (@real_strict_upper_level_open R (Y n) _ 0 hCont)).
have hn : (1<n)%N by [].
have [c [hSource hTarget]] := @federer_3_2_11 R n 1 f Pos hn hLip hPos.
have hSrc : is_measure_subset_integral (Leb n) Pos (real_total_integrand (fun x => Grad x)) c.
  apply: (measure_integral_graph_equivalent _ hSource)=> x y.
  rewrite !partial_function_zero_extension_graph subgraph_level_jacobian_graph real_total_integrand_graph.
  by split=> [] [[hx ey]|h]; [left; split=> //|right|left; split=> //|right].
have ec : c=a := measure_integral_unique hSrc hA.
rewrite ec in hTarget.
have hPush : measure_pushforward e L = Leb 1 := esym (@positive_euclidean_lebesgue_first R).
have hPre := (@injective_pushforward_integral_iff R R (Y 1) L (@lebesgue_scalar_is_measure R)
  e (partial_function_total (fun y : Y 1 => (F y : extended_real_line R))) (can_inj (@euclidean_one_embedK R)) a).2.
rewrite -hPush in hTarget.
have hScalar := hPre hTarget.
apply: (measure_integral_graph_equivalent _ hScalar)=> t y.
change (F (e t) = y <-> Perim t = y).
rewrite /Perim subn1; case: ifP=> ht.
- have eF : mapping_fibre f Pos (e t) = [set x | f x=e t].
    apply/seteqP; split=> x; first by move=> [_ hx].
    by move=> hx; split=> //; change (is_true (0<p (f x))); rewrite hx euclidean_one_embedK.
  by rewrite eF.
- have eF : mapping_fibre f Pos (e t)=set0.
    apply/seteqP; split=> x; last by move=> [].
    move=> [hPosX hx]; change (is_true (0<p (f x))) in hPosX.
    by move: hPosX; rewrite hx euclidean_one_embedK ht.
  by rewrite eF (measure_empty (@hausdorff_measure_is_measure R (Y n) k.+1)).
Qed.
End SubgraphPositiveLevelCoarea.
