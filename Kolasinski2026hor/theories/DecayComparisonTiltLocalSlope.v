(** Kolasiński, Lemma 9.14, first inequality. Only the comparison
    slope on the base of the integration cylinder is needed.
    Extend the projector field by radial retraction onto that base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint NormMetricScaleContinuity EuclideanHomOperator HomInner
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume RadialHolderExtension.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayComparisonFrame DecayExcess
  DecaySetupScalars Section8TiltMeasures DecayComparisonTiltSmall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTiltLocalSlope.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E n) (E n)).
Local Notation Y := (inner_metric_space (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n))).
Local Notation GB := (grassmann_bundle R n m).
Local Notation GA := (projection_grassmann R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation op := (@euclidean_operator_norm R n n).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (W : set (X n)) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (A : set (X m)) (P : X m -> GA).
Variables (F : X n -> H) (r epsilon Delta L : R).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation C := (@mk2_closed_cylinder R n m T (0:X n) r r).
Local Notation B t := (@metric_closed_ball R (X n) (0:X n) t).
Local Notation psi := (fine (@mk2_9_8_psi R m l W T (0:X n) r V p A P)).

Theorem mk2_9_14_comparison_tilt_from_cylinder_base_slope :
  0 < r -> 0 < epsilon -> 0 <= L -> L <= Delta*epsilon -> mk2_8_2_projections T p q ->
  allard_local_varifold V -> C `<=` W -> (forall z, C z -> A (p z)) ->
  continuous (F : X n -> Y) ->
  (forall x, N m x <= r -> F (j x) = (set_val (P x) : H)) ->
  (forall x, N m x <= r -> op ((set_val (P x) : H)-set_val T) <= L) ->
  (local_varifold_weight V C <= (2*Q%:R*omega*(4*r)^+m)%:E)%E ->
  (mk2_squared_tilt T (allard_local_to_ambient V) (B (2*r)) <=
    ((((2:R)^+m*2)^-1*epsilon^+2)*(2*r)^+m)%:E)%E ->
  psi <= @mk2_9_2_height_constant R m Q Delta*epsilon.
Proof.
move=> r0 epsilon0 L0 small_L frame is_V inside base cont_F on_base slope mass tilt.
have [is_j _] := mk2_9_2_comparison_frame frame.
pose clip := @radial_retraction R m r.
pose ext (z : X n) := F (j (clip (p z))).
have cont_p : continuous (fun z : X n => (p z : X m)).
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X m) _ 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
have cont_clip : continuous (clip : X m -> X m).
  apply: (@metric_fixed_lipschitz_continuous R (X m) (X m) _ 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r.
  exact: (@radial_retraction_lipschitz R m r r0 x y).
have cont_j : continuous (fun z : X m => (j z : X n)).
  apply: (@metric_fixed_lipschitz_continuous R (X m) (X n) _ 1 ler01)=> x y.
  by rewrite !inner_metric_distanceE mul1r -(linB (hom_linear j)) (orthogonal_map_norm (IP m) (IP n) is_j).
have continuous_ext : continuous (ext : X n -> Y).
  move=> z; exact: continuous_comp (cont_p z) (continuous_comp (cont_clip (p z))
    (continuous_comp (cont_j (clip (p z))) (cont_F (j (clip (p z)))))).
have agree z : C z -> ext z = (set_val (P (p z)) : H).
  move=> [parallel _].
  have norm_p : N m (p z) <= r by move: parallel; rewrite subr0 (mk2_8_2_projections_norms frame z).1.
  rewrite /ext /clip (@radial_retraction_inner R m r (p z) norm_p).
  exact: (on_base (p z) norm_p).
have bound z : op (ext z-set_val T) <= L.
  have clip_bound := @radial_retraction_ball R m r r0 (p z).
  rewrite /ext (on_base (clip (p z)) clip_bound).
  exact: (slope (clip (p z)) clip_bound).
exact: (@mk2_9_14_local_comparison_tilt_small R m l Q W V T p A P ext r epsilon Delta L
  r0 epsilon0 L0 small_L is_V inside base continuous_ext agree bound mass tilt).
Qed.

End DecayComparisonTiltLocalSlope.
