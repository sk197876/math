(** Federer (1969), 4.2.3, p. 399, second proposition, the
    endpoint [federer_4_2_3_2]: if -oo<a_i<b_i<oo,
    W=R^m n {x: a_i<x_i<b_i for i=1,...,m}, X in F_m(R^m),
    M(X)<oo and spt(boundary X) lies in Bdry W, then
    X=r[a_1,b_1] x ... x [a_m,b_m] for some real r.
    The product [a_1,b_1] x ... x [a_m,b_m] is written as
    E^m restricted W, which equals it by the final display of
    4.1.8, p. 362 ([scalar_rectangle_euclidean_restriction]).
    E^m restricted W is flat (4.1.24, through the integral
    polyhedral closed box of 4.1.32), has mass L^m(W)<oo, is
    nonzero, and spt(boundary(E^m restricted W)) lies in Bdry W
    (4.1.31); so it belongs to the class, which is at most one
    dimensional by [flat_box_rigidity_dimension]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness InnerMetric GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  SmoothCompactSet FlatCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation EuclideanFundamentalCurrent
  EuclideanFundamentalCurrentVariation EuclideanFullDomainMeasure
  OpenSubspaceMeasure EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction CurrentCharacteristicSupportClosure
  EuclideanCharacteristicBoundaryNullComplement
  CurrentCharacteristicOpenNonzero CharacteristicCurrentNullBoundary
  CoordinateBoxIntegralCurrent PolyhedralCurrentFlat
  EuclideanCompactLebesgueData MeasureUP MeasureBasic
  EuclideanLebesgueDimensions EuclideanOpenCoordinateBoxUP
  EuclideanOpenCoordinateBoxMeasure ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry FlatBoxRigiditySpace FlatBoxRigidityBox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxProduct.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables a b : X.
Variable W : set X.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable Leb W.
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Local Notation K := (@closed_coordinate_box_index R m a b).

Let hChar : @euclidean_characteristic_current R h2 m W hWm = Q :=
  @euclidean_characteristic_current_restriction R h2 m W hWm.

Let hOpen : @open XT W := flat_box_open hW.

(** Source for [flat_box_product_space]: E^m restricted W
    satisfies the hypotheses of the second proposition of
    Federer 4.2.3, p. 399. *)
Lemma flat_box_product_space : @flat_box_rigidity_space R h2 k W Q.
Proof.
split.
  rewrite -hChar.
  pose hCM := @euclidean_smooth_compact_lebesgue_measurable R m FullX K.
  have hGC : W `<=` smooth_compact_carrier K.
    move=> x hx i; have /andP [hLow hHigh] := (hW.2 x).1 hx i.
    by apply/andP; split; exact: ltW.
  have hSame := @characteristic_current_nested_null_difference R h2 m m
    W (smooth_compact_carrier K) hWm hCM
    (e_lambda (@coordinate_basis R m) (ord_tuple m)) hGC
    (@proper_coordinate_box_null_boundary R m a b W hW).
  change (@euclidean_characteristic_current R h2 m W hWm =
    @euclidean_characteristic_current R h2 m (smooth_compact_carrier K) hCM)
    in hSame.
  rewrite hSame; exists K.
  apply: integral_polyhedral_current_flat_supported.
  exact: (@closed_coordinate_box_integral_current R h2 m a b hW.1 hCM).
split.
  rewrite /euclidean_fundamental_restricted_current.
  rewrite current_measurable_restriction_mass.
  rewrite euclidean_fundamental_current_variation.
  rewrite /euclidean_full_domain_measure /open_subspace_measure.
  apply: (@le_lt_trans _ _ (Leb W)).
    apply: (@measure_mono R X Leb (euclidean_lebesgue_is_measure R m)).
    by move=> y [x hx <-].
  by have /andP [_ ->] := open_coordinate_box_positive_finite_volume hW.
rewrite -hChar=> x hx; split.
  apply: euclidean_characteristic_current_support_closure.
  exact: current_boundary_support_subset hx.
have hNull : Leb (W `\` W) = 0%E.
  by rewrite setDv; exact: measure_empty (euclidean_lebesgue_is_measure R m).
exact: (euclidean_characteristic_boundary_null_complement (hA := hWm)
  hOpen hNull hx).
Qed.

(** Source for [flat_box_product_nonzero]: E^m restricted W is
    not zero, Federer 4.2.3, p. 399 (4.1.31). *)
Lemma flat_box_product_nonzero : Q <> 0.
Proof.
rewrite -hChar; apply: current_characteristic_open_nonzero=> //.
exact: open_coordinate_box_nonempty hW.
Qed.
End FlatBoxProduct.

(** Source for [federer_4_2_3_2]: Federer (1969), 4.2.3, p. 399,
    second proposition: if -oo<a_i<b_i<oo for i=1,...,m,
    W=R^m n {x: a_i<x_i<b_i for i=1,...,m}, X in F_m(R^m),
    M(X)<oo and spt(boundary X) is contained in Bdry W, then
    there exists a real number r such that
    X=r[a_1,b_1] x ... x [a_m,b_m]. Here m=k+1 (Federer's m is
    positive), Bdry W is Clos W minus W, and
    [a_1,b_1] x ... x [a_m,b_m] is E^m restricted W
    (4.1.8, p. 362); the measurability proof is arbitrary. *)
Theorem federer_4_2_3_2 (R : realType) (h2 : (1+1:R)!=0) k
    (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (X : @current_space R h2 k.+1 (fun _ => True)
      (fun x _ => @norm_full_domain_interior R (R_n R k.+1)
        (inner_norm (@euclidean_inner_productP R k.+1)) x) k.+1)
    (hFlat : @is_flat_current R h2 k.+1 k.+1 _ _ X)
    (hMass : (@CurrentMass.value R h2 k.+1 k.+1 _ _ X < +oo)%E)
    (hBd : @current_support R h2 k.+1 _ _ k
      (@current_boundary R h2 k.+1 k _ _ X) `<=`
      @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W `\` W) :
  exists r : R,
    X = r *: @euclidean_fundamental_restricted_current R h2 k.+1 W hWm.
Proof.
exact: (flat_box_rigidity_dimension hW (conj hFlat (conj hMass hBd))
  (flat_box_product_space h2 hW hWm)
  (@flat_box_product_nonzero _ h2 _ _ _ _ hW hWm)).
Qed.
