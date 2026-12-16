(** Kolasiński, Lemma 9.18, eq:LPhi-fi. Apply the lifted test to
    all the sheets and estimate the signed sum by the omitted mass. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanHomOperator EuclideanRectangularAdjoint CoveringFamilyUP CurrentMapDifferential EllipticSystemForms MeasureUP MeasureBasic
  MeasureRestriction MeasureSupport RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum
  NumericalSum NumericalSumScale MeasureIntegralUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariation AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecaySheetBundleRemainder
  DecaySheetAmbientTest DecaySheetEquationDefect DecaySheetCompactIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetVariationBound.
Variables (R : realType) (k l : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (V : set GB -> \bar R) (F : J -> set (X n)) (G : set (X n)).
Variables (s r0 epsilon delta B : R) (theta : E k -> E l) (a : J -> R).
Local Notation sheet j := (@set_varifold R n k (F j)).
Local Notation W := (fun A : set GB => nonnegative_sum setT (fun j => sheet j A)).
Local Notation mu := (varifold_weight V).
Local Notation U := (@metric_open_ball R (X k) (0:X k) (64*s)).
Local Notation C := (@mk2_closed_cylinder R n k T (0:X n) (64*s) (delta*(64*s))).
Local Notation D := (C `&` [set z : X n | N k (p z) < 64*s]).
Local Notation Dtheta := (@current_map_differential R k l setT theta).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation vertical z := (hom_comp i (hom_comp (Dtheta (p z)) p)).

Theorem mk2_9_18_sum_sheet_variation_bound_of_supported_stationarity :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  epsilon <= 2*delta -> delta <= 1 ->
  is_varifold V -> (V setT < +oo)%E ->
  (forall j, @is_locally_rectifiable_set R n k (F j)) -> (forall j, F j `<=` G) ->
  (forall A, (W A <= V A)%E) -> measure_measurable mu G -> varifold_weight W G = mu G ->
  (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  (forall Z DZ, is_first_variation_test_field setT Z DZ ->
    (forall z, 64*s <= N k (p z) \/ 256*s <= N l (q z) -> Z z=0) -> first_variation V DZ = 0) ->
  is_elliptic_system_test U theta ->
  (forall x, U x -> @euclidean_operator_norm R k l (@current_map_differential R k l U theta x) <= B) ->
  (forall Z DZ, is_first_variation_test_field setT Z DZ ->
    (forall z, 64*s <= N k (p z) -> DZ z = 0) ->
    (forall z, N l (q z) < 128*s -> DZ z = vertical z) ->
    forall j, a j = - first_variation (sheet j) DZ) ->
  exists b, numerical_sum setT (fun j => (a j)%:E) = Some b%:E /\
    `|b| <= k%:R*B*fine ((measure_restrict mu (~` G)) D).
Proof.
move=> frame scale tolerance margin delta1 is_V finite_V rect_F in_G ordered measured_G equal_weights cone
  stationary test base_bound sheet_action.
have s0 : 0 < s.
  have two_pos : (0 < (2:R)^+18) := exprn_gt0 18 (ltr0n R 2).
  by move: (andP scale).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have [Z [DZ [test_Z off plateau agree]]] := @mk2_9_18_ambient_vertical_test R k l T p q s theta s0 frame test.
have dz0 z h := (off z h).2.
have dz_vertical z h := (plateau z h).2.
have bound x : N k x < 64*s -> @euclidean_operator_norm R k l (Dtheta x) <= B.
  move=> hx.
  have Ux : U x by rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  by rewrite (agree x Ux); exact: base_bound.
have [_ W_eq] := @mk2_9_15_sheet_varifold_is_good_fibre_restriction R n k J V F G
  is_V finite_V rect_F in_G ordered measured_G equal_weights.
have is_sheet j : is_varifold (sheet j) := set_varifold_is_varifold (rect_F j).
have measure_sheet j := varifold_measure (is_sheet j).
have borel_sheet j A := @borel_regular_borel_measurable R GB (sheet j) (measure_sheet j)
  (radon_borel_regular (measure_sheet j) (varifold_radon (is_sheet j))) A.
have finite_W := le_lt_trans (ordered setT) finite_V.
have I_sheet j := @first_variation_integral R n k (sheet j) Z DZ (is_sheet j) test_Z.
have [b [sum_b I_W]] := @mk2_9_18_sum_compact_integral R GB J (fun j => sheet j)
  (@simplified_first_variation_integrand R n k DZ) (fun j => first_variation (sheet j) DZ)
  measure_sheet borel_sheet finite_W (@first_variation_integrand_K R n k Z DZ test_Z) I_sheet.
have mass_bound : `|b| <= k%:R*B*fine ((measure_restrict mu (~` G)) D).
  apply: (@mk2_9_18_omitted_mass_bounds_test R k l T p q V G s r0 epsilon delta B b Dtheta Z DZ
    frame scale tolerance margin delta1 is_V finite_V measured_G cone test_Z
    (stationary Z DZ test_Z (fun z hz => (off z hz).1))
    dz0 dz_vertical bound).
  by rewrite -W_eq.
exists (-b); split; last by rewrite normrN.
have terms : (fun j => (a j)%:E) = fun j => (- (first_variation (sheet j) DZ)%:E)%E.
  by apply: funext=> j; rewrite (sheet_action Z DZ test_Z (fun z hz => dz0 z (or_introl hz)) dz_vertical j) EFinN.
by rewrite terms numerical_sum_negate sum_b /= EFinN.
Qed.

Theorem mk2_9_18_sum_sheet_variation_bound :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  epsilon <= 2*delta -> delta <= 1 ->
  is_varifold V -> (V setT < +oo)%E ->
  (forall j, @is_locally_rectifiable_set R n k (F j)) -> (forall j, F j `<=` G) ->
  (forall A, (W A <= V A)%E) -> measure_measurable mu G -> varifold_weight W G = mu G ->
  (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  (forall Z DZ, is_first_variation_test_field setT Z DZ -> first_variation V DZ = 0) ->
  is_elliptic_system_test U theta ->
  (forall x, U x -> @euclidean_operator_norm R k l (@current_map_differential R k l U theta x) <= B) ->
  (forall Z DZ, is_first_variation_test_field setT Z DZ ->
    (forall z, 64*s <= N k (p z) -> DZ z = 0) ->
    (forall z, N l (q z) < 128*s -> DZ z = vertical z) ->
    forall j, a j = - first_variation (sheet j) DZ) ->
  exists b, numerical_sum setT (fun j => (a j)%:E) = Some b%:E /\
    `|b| <= k%:R*B*fine ((measure_restrict mu (~` G)) D).
Proof.
move=> frame scale tolerance margin delta1 is_V finite_V rect_F in_G ordered measured_G equal_weights cone
  stationary test base_bound sheet_action.
exact: (mk2_9_18_sum_sheet_variation_bound_of_supported_stationarity frame scale tolerance margin delta1
  is_V finite_V rect_F in_G ordered measured_G equal_weights cone (fun Z DZ h _ => stationary Z DZ h)
  test base_bound sheet_action).
Qed.

End DecaySheetVariationBound.
