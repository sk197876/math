(** Kolasiński, Lemma 9.18, eq:LPhi-fi. Apply the first-variation
    estimate to the tests in the negative norm. The residual is
    measured on the thin cylinder of the statement. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanRectangularAdjoint CoveringFamilyUP CurrentMapDifferential NormDifferentialUP
  EllipticSystemForms Distributions MeasureUP MeasureRestriction MeasureSupport NonnegativeSum NumericalSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds AllardFirstVariation
  AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry NegativeNorms DirichletLaplaceTransfer
  DecaySheetUnitTest DecaySheetVariationBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetVariationNorm.
Variables (R : realType) (k l : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation GB := (grassmann_bundle R n k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (V : set GB -> \bar R) (F : J -> set (X n)) (G : set (X n)).
Variables (s r0 epsilon delta : R).
Local Notation U := (@metric_open_ball R (X k) (0:X k) (64*s)).
Hypothesis open_U : forall x, U x -> norm_domain_interior (N k) U x.
Local Notation DT := (@distribution_test_space R (E k) (E l) (N k) (N l) (hN k) (hN l) U open_U).
Local Notation DD := (@distribution_space R (E k) (E l) (N k) (N l) (hN k) (hN l) U open_U).
Local Notation tv := (@distribution_test_value R (E k) (E l) (N k) (N l) (hN k) (hN l) U open_U).
Local Notation dv := (@distribution_value R (E k) (E l) (N k) (N l) (hN k) (hN l) U open_U).
Local Notation sheet j := (@set_varifold R n k (F j)).
Local Notation W := (fun A : set GB => nonnegative_sum setT (fun j => sheet j A)).
Local Notation mu := (varifold_weight V).
Local Notation C := (@mk2_closed_cylinder R n k T (0:X n) (64*s) (delta*(64*s))).
Local Notation D := (C `&` [set z : X n | N k (p z) < 64*s]).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation gradient theta := (@current_map_differential R k l setT (tv theta)).
Local Notation vertical theta z := (hom_comp i (hom_comp (gradient theta (p z)) p)).
Variables (S : DD) (a : DT -> J -> R).

Theorem mk2_9_18_sum_sheet_variation_negative_norm :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  epsilon <= 2*delta -> delta <= 1 ->
  is_varifold V -> (V setT < +oo)%E ->
  (forall j, @is_locally_rectifiable_set R n k (F j)) -> (forall j, F j `<=` G) ->
  (forall A, (W A <= V A)%E) -> measure_measurable mu G -> varifold_weight W G = mu G ->
  (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  (forall Z DZ, is_first_variation_test_field setT Z DZ -> first_variation V DZ = 0) ->
  (forall theta Z DZ, is_first_variation_test_field setT Z DZ ->
    (forall z, 64*s <= N k (p z) -> DZ z = 0) ->
    (forall z, N l (q z) < 128*s -> DZ z = vertical theta z) ->
    forall j, a theta j = - first_variation (sheet j) DZ) ->
  (forall theta, numerical_sum setT (fun j => (a theta j)%:E) = Some (dv S theta)%:E) ->
  (@mk2_6_6_negative_norm R k l U open_U 0 +oo%E S <= (k%:R*fine ((measure_restrict mu (~` G)) D))%:E)%E.
Proof.
move=> frame scale tolerance margin delta1 is_V finite_V rect_F in_G ordered measured_G equal_weights cone
  stationary sheet_action sum_action.
apply/(@mk2_6_6_negative_norm_le R k l U open_U 0 +oo%E).
move=> theta unit.
have test := @mk2_6_11_elliptic_system_test_of_distribution_test R k l U open_U theta.
have gradient_bound := @mk2_9_18_unit_test_operator_gradient R k l U open_U theta unit.
have [b [sum_b bound]] := @mk2_9_18_sum_sheet_variation_bound R k l J T p q V F G s r0 epsilon delta 1 (tv theta)
  (a theta) frame scale tolerance margin delta1 is_V finite_V rect_F in_G ordered measured_G equal_weights cone
  stationary test gradient_bound (sheet_action theta).
have summed := eq_trans (esym sum_b) (sum_action theta).
have equal : b = dv S theta by injection summed.
by rewrite equal mulr1 in bound.
Qed.

End DecaySheetVariationNorm.
