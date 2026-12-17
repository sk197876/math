(** Federer (1969), 4.5.9(31), pp. 504–505, and 4.5.15, p. 510.
    A compactly supported class-one scalar map into R^1 has a
    continuous derivative norm with the same compact carrier.
    Its class-one and compactness properties give the Lipschitz
    and integrability hypotheses used for coarea. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  InnerOwnNormTopology HomeomorphismUP
  NormRegularity NormClassOneUP NormClassZeroTopology NormClassZeroWhole
  NormLocalLipschitzScalarProduct NormBoundedLinearTopology NormMetricContinuity NormCompactScalarSummability
  NormMetricScaleContinuity EuclideanOneCoordinate EuclideanScalarCoordinateMaps EuclideanOneNormDifferential
  EuclideanLocalLipschitzCompactSupport
  EuclideanRectangularAdjoint EuclideanHomOperator FiniteCoordinates NormFiniteLinearBound HomCompositionDeterminant
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes LipschitzUP BorelRegularMeasureUP
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralBounds
  SummableRealFunctionUP SmoothCompactSet RealMetricBackground ScalarNormExtendedEmbedding NormPowerScalar
  CurrentMapDifferential CurrentMapDifferentialNormContinuity EllipticTestGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSmoothSobolevData.
Variable R : realType.
Variable n : nat.
Local Notation X j := (R_n R j).
Local Notation h j := (@euclidean_inner_productP R j).
Local Notation N j := (inner_norm (h j)).
Local Notation hN j := (inner_norm_real_norm (h j)).
Local Notation XT j := (real_norm_metric_space (hN j)).
Local Notation IT j := (inner_metric_space (h j)).
Local Notation B j := (@coordinate_basis R j).
Local Notation Full j := (@setT (X j)).
Local Notation hFull j := (fun x : X j => fun _ : True => @norm_full_domain_interior R (X j) (N j) x).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation iNH j := (@inner_own_norm_homeomorphism R (X j) _ (h j)).
Local Notation hNr := (@scalar_absolute_value_norm R).
Local Notation p := (@euclidean_one_project R).

(** Source for [subgraph_compact_scalar_integral]: ordinary
    scalar integrals of the compact test functions in Federer
    4.5.15, p. 510, by 2.5.13, p. 106. *)
Lemma subgraph_compact_scalar_integral
    (K : smooth_compact_set (hN n) (Full n)) (u : X n -> R) :
  continuous (u : XT n -> real_line_metric R) ->
  (forall x, ~smooth_compact_carrier K x -> u x = 0) ->
  exists a : R, is_measure_integral Leb (real_total_integrand u) a%:E.
Proof.
move=> hC hOff.
have hNC : continuous (fun x : XT n => (u x : real_norm_metric_space hNr)).
  move=> x; exact: (continuous_comp (hC x) (@real_scalar_norm_identity_continuous R (u x))).
have hClass := @norm_continuous_whole_class_zero R (X n) R^o (N n)
  (fun t : R^o => `|t|) (hN n) hNr u hNC.
apply: (@norm_compact_scalar_summable R (X n) (N n) (hN n) Leb hLeb _ _ K u hClass hOff).
- move=> A hA; apply: (@borel_regular_borel_measurable R _ Leb hLeb (@euclidean_lebesgue_borel_regular R n)).
  exact: ((@inner_own_norm_borel_iff R (X n) _ (h n) A).2 hA).
- move=> A hA; apply: (@euclidean_compact_finite R n A).
  have h := continuous_compact (continuous_subspaceT (homeomorphism_inverse_continuous (iNH n))) hA.
  by rewrite image_id in h.
Qed.

Variables (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)).
Hypothesis hDf : @is_norm_class_one_field R (X n) (X 1) (N n) (N 1) (Full n) f D.
Variable K : smooth_compact_set (hN n) (Full n).
Hypothesis hOff : forall x, ~smooth_compact_carrier K x -> f x = 0.
Local Notation A := (@euclidean_rectangular_adjoint R n 1).
Local Notation i := (@ord0 0).
Local Notation Grad x := (A (D x) (B 1 i)).
Local Notation hOp := (@euclidean_operator_norm_is_norm R n 1).
Local Notation Op := (@euclidean_operator_norm R n 1).

Local Lemma subgraph_smooth_data_class : norm_class (hN n) (hN 1) (Full n) f 1%N.
Proof. apply/norm_class_firstP; by exists D. Qed.

Local Lemma subgraph_smooth_data_compact :
  @compact (IT n) (smooth_compact_carrier K).
Proof.
have h := continuous_compact (continuous_subspaceT (homeomorphism_inverse_continuous (iNH n)))
  (smooth_compact_is_compact K).
by rewrite image_id in h.
Qed.

Local Lemma subgraph_smooth_data_gradient_bound :
  continuous (fun x : XT n => (Grad x : XT n)).
Proof.
have eD : @current_map_differential R n 1 (Full n) f = D.
  apply: funext=> x; exact: (current_map_differential_unique (norm_class_one_differential hDf Logic.I)).
have hD := current_class_one_differential_continuous subgraph_smooth_data_class.
rewrite eD in hD.
pose E := Hom (X n) (X 1).
have hC : continuous (fun x : XT n => (D x : real_norm_metric_space hOp)).
  exact: (fun x => @norm_class_zero_continuous_at R (X n) E (N n) Op (hN n) hOp
    (Full n) D x hD Logic.I).
have hL : linear (fun L : E => A L (B 1 i)).
  move=> r x y; rewrite (@euclidean_rectangular_adjoint_linear R n 1 r x y).
  by rewrite hom_addE hom_scaleE.
pose L := @HomMap R E (X n) (fun L => A L (B 1 i)) (introT (asboolP _) hL).
have hB := @hom_rank_one_baseP R (X n) (X 1) n 1
  (B n) (@coordinate_basisP R n) (B 1) (@coordinate_basisP R 1).
have hLb := @norm_finite_linear_bounded R E (X n) Op (N n) hOp (hN n)
  _ _ hB L.
have hLC := @norm_bounded_linear_continuous R E (X n) Op (N n) hOp (hN n) L hLb.
move=> x; exact: (continuous_comp (hC x) (hLC (D x))).
Qed.

(** Source for [subgraph_smooth_sobolev_data]: the compact
    function and differential used on p. 510 have all the
    class, continuity, and support properties in 3.1.1, pp. 209–211. *)
Theorem subgraph_smooth_sobolev_data :
  @is_metric_lipschitz R (IT n) (IT 1) (Full n) f /\
  continuous (fun x : IT n => (p (f x) : real_line_metric R)) /\
  continuous (fun x : XT n => (N n (Grad x) : real_line_metric R)) /\
  (forall x, ~smooth_compact_carrier K x -> N n (Grad x) = 0).
Proof.
have hClass := subgraph_smooth_data_class.
have hLoc := @norm_class_one_locally_metric_lipschitz R (X n) (X 1) (N n) (N 1) (hN n) (hN 1)
  (Full n) f (ex_intro _ D hDf).
have [L [hL hB]] := @euclidean_local_lipschitz_compact_support_global R n (X 1) (N 1) (hN 1)
  f (smooth_compact_carrier K) (smooth_compact_is_compact K) hOff hLoc.
split.
  exists L; split=> //; split; first exact: ltW hL.
  by move=> x y _ _; exact: hB x y.
split.
  apply: (@metric_fixed_lipschitz_continuous R (IT n) (real_line_metric R) _ L (ltW hL))=> x y.
  have e : p (f x-f y) = p (f x)-p (f y).
    pose P := @euclidean_scalar_coordinate_map R 1 ord0.
    change (P (f x-f y) = P (f x)-P (f y)); by rewrite linearB.
  change (is_true (`|p (f x)-p (f y)| <= L * N n (x-y))).
  rewrite -e.
  change (is_true (`|(f x-f y) ord0| <= L * N n (x-y))).
  by rewrite -euclidean_one_norm_coordinate; exact: hB.
split.
  move=> x.
  exact: (@continuous_comp (XT n) (XT n) (real_line_metric R)
    (fun z : XT n => Grad z) (fun v : XT n => N n v) x
    (@subgraph_smooth_data_gradient_bound x)
    (@real_norm_metric_norm_continuous R (X n) (N n) (hN n) (Grad x))).
move=> x hx.
have e := @current_map_differential_unique R n 1 (Full n) f x (D x)
  (norm_class_one_differential hDf Logic.I).
rewrite -e (@elliptic_test_gradient_support R n 1 f (smooth_compact_carrier K)
  subgraph_smooth_data_compact hOff x hx).
by rewrite linear0 hom_zeroE inner_norm0.
Qed.
End SubgraphSmoothSobolevData.
