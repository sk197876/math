(** Kolasiński, Lemma 9.18, equations (decay:first-variation)
    and (LPhi-fi). Select the actual integral on each sheet by
    evaluating the lifted test. The omitted-mass estimate
    then bounds the sum of those same integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanHomOperator EuclideanHomInnerCharts EuclideanHomCompositionBound EuclideanRectangularAdjoint
  NormDifferentialUP RealNormUP RectifiableSetUP
  EuclideanJacobianMeasurable EuclideanLebesgueDimensions HausdorffMeasure LipschitzUP
  CoveringFamilyUP CurrentMapDifferential EllipticSystemForms EllipticTestExtension MeasureUP MeasureSubsetIntegral
  MeasureRestriction MeasureSupport NonnegativeSum NumericalSum NumericalSumScale SummableRealFunctionUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariation AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand DecaySheetAmbientTest
  DecaySheetFlux DecaySheetVariationBound DecaySheetLocalStationarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetFluxSum.
Variables (R : realType) (k l : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (s r0 epsilon delta B : R) (theta : E k -> E l).
Local Notation U := (@metric_open_ball R (X k) (0:X k) (64*s)).
Local Notation C := (@mk2_closed_cylinder R n k T (0:X n) (64*s) (delta*(64*s))).
Local Notation D := (C `&` [set z : X n | N k (p z) < 64*s]).
Local Notation Dh := (@current_map_differential R k l setT theta).
Local Notation vertical z := (hom_comp i (hom_comp (Dh (p z)) p)).
Variables (A : J -> set (X k)) (u : J -> X k -> X l) (Du : J -> X k -> Hom (E k) (E l)).
Local Notation chart a := (fun x : X k => (j x+i (u a x):X n)).
Local Notation F a := (chart a @` A a).
Local Notation sheet a := (@set_varifold R n k (F a)).
Local Notation W := (fun E' : set GB => nonnegative_sum setT (fun a => sheet a E')).
Variables (S : J -> X k -> GA) (V : set GB -> \bar R) (G : set (X n)).
Variables (NH : Hom (E k) (E l) -> R) (dG : Hom (E k) (E l) -> Hom (Hom (E k) (E l)) R^o).
Local Notation mu := (varifold_weight V).
Local Notation flux a := (real_total_integrand (fun x => dG (Du a x) (Dh x))).

Theorem mk2_9_18_integrated_sheet_flux_bound :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  epsilon <= 2*delta -> delta <= 1 -> is_varifold V -> (V setT < +oo)%E ->
  (forall a, F a `<=` G) -> (forall E', (W E' <= V E')%E) ->
  measure_measurable mu G -> varifold_weight W G=mu G ->
  (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  is_stationary_in V (@metric_open_ball R (X n) (0:X n) r0) ->
  is_elliptic_system_test U theta ->
  (forall x, U x -> @euclidean_operator_norm R k l (@current_map_differential R k l U theta x) <= B) ->
  is_real_norm NH ->
  (forall a, is_metric_lipschitz setT (chart a) /\ measure_measurable L (A a) /\
    measure_measurable H (F a) /\ @is_locally_rectifiable_set R n k (F a) /\
    (forall x, A a x -> partial_function_graph (extended_euclidean_jacobian (chart a)) x (area (Du a x))%:E) /\
    (forall x, A a x -> partial_function_graph (@approximate_tangent_plane R n k (measure_restrict H (F a)))
      (chart a x) (S a x)) /\
    (forall x z, A a x -> (set_val (S a x) : Hom (E n) (E n)) z=z <->
      exists y, (j+hom_comp i (Du a x)) y=z) /\
    (forall x, A a x -> mk2_closed_cylinder T 0 r0 r0 (chart a x)) /\
    (forall x, A a x -> N n (chart a x) < 4*r0 -> N l (q (chart a x)) <= N n (chart a x)/4) /\
    (forall x, A a x -> has_norm_differential NH abs setT area (Du a x) (dG (Du a x)))) ->
  exists (v : J -> R) (b : R),
    (forall a, is_measure_subset_integral L (A a) (flux a) (v a)%:E) /\
    numerical_sum setT (fun a => (v a)%:E)=Some b%:E /\
    `|b| <= k%:R*B*fine ((measure_restrict mu (~` G)) D).
Proof.
move=> frame scale tolerance margin delta1 is_V finite_V carrier ordered measured_G equal_weights cone
  stationary test base_bound norm_NH sheet_data.
have power0 : 0 < (2:R)^+18 := exprn_gt0 18 (ltr0n R 2).
have s0 : 0 < s by move: (andP scale).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have r00 := lt_trans (andP scale).1 (andP scale).2.
have cutoff_radius : 320*s < r0.
  have six_eight : (2:R)^+6 <= (2:R)^+8 := ler_weXn2l (ler1n R 2) (isT : (6 <= 8)%N).
  have nine_eighteen : (2:R)^+9 <= (2:R)^+18 := ler_weXn2l (ler1n R 2) (isT : (9 <= 18)%N).
  have radius : (320:R) <= (2:R)^+18.
    have sum : (320:R)=(2:R)^+6+(2:R)^+8 by ring.
    have double : (2:R)^+8+(2:R)^+8=(2:R)^+9 by rewrite exprS; ring.
    rewrite sum; apply: le_trans (lerD six_eight (lexx _)) _.
    by rewrite double.
  exact: le_lt_trans (ler_wpM2r (ltW s0) radius) (andP scale).2.
have stationary_test Z DZ : is_first_variation_test_field setT Z DZ ->
    (forall z, 64*s <= N k (p z) \/ 256*s <= N l (q z) -> Z z=0) -> first_variation V DZ=0.
  exact: (@mk2_9_18_vertical_test_local_stationarity R k l T p q s r0 V Z DZ frame cutoff_radius is_V stationary).
have [_ off_D] := @elliptic_test_restricted_gradient R k l U theta test.
have off_Dh x : 64*s <= N k x -> Dh x=0.
  move=> bound; apply: off_D.
  by rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN ltNge bound.
have [Z [DZ [test_Z off plateau _]]] := @mk2_9_18_ambient_vertical_test R k l T p q s theta s0 frame test.
pose value a := first_variation (sheet a) DZ.
have sheet_integral a : is_measure_subset_integral L (A a) (flux a) (value a)%:E.
  have [lips [measured_A [measured_F [rect_F geometry]]]] := sheet_data a.
  have [jacobian [tangent [fixed [cylinder [small derivative]]]]] := geometry.
  apply: (@mk2_9_18_sheet_flux_integral R k l T p q s r0 (A a) (u a) (Du a) (S a) Dh NH dG Z DZ
    _ test_Z (fun z hz => (off z (or_introl hz)).2) off_Dh (fun z hz => (plateau z hz).2) norm_NH derivative).
  by repeat (first [assumption | split]).
have rect_F a := (sheet_data a).2.2.2.1.
have every Z' DZ' : is_first_variation_test_field setT Z' DZ' ->
    (forall z, 64*s <= N k (p z) -> DZ' z=0) ->
    (forall z, N l (q z) < 128*s -> DZ' z=vertical z) ->
    forall a, -value a = -first_variation (sheet a) DZ'.
  move=> test_Z' off' plateau' a.
  have [lips [measured_A [measured_F [rect geometry]]]] := sheet_data a.
  have [jacobian [tangent [fixed [cylinder [small derivative]]]]] := geometry.
  apply: (@mk2_9_18_sheet_flux_eq_variation R k l T p q s r0 (A a) (u a) (Du a) (S a) Dh NH dG Z' DZ' (-value a)
    frame s0 r00 lips measured_A measured_F rect jacobian tangent fixed cylinder small test_Z' off' off_Dh plateau' norm_NH derivative).
  by rewrite opprK; exact: sheet_integral a.
have [b [signed bound]] := @mk2_9_18_sum_sheet_variation_bound_of_supported_stationarity R k l J T p q V
  (fun a => F a) G s r0 epsilon delta B theta (fun a => -value a) frame scale tolerance margin delta1
  is_V finite_V rect_F carrier ordered measured_G equal_weights cone stationary_test test base_bound every.
exists value,(-b); split; first exact: sheet_integral.
split; last by rewrite normrN.
have negated := @numerical_sum_negate R J setT (fun a => (-value a)%:E).
rewrite signed /= in negated.
have same : (fun a => (-(-value a)%:E)%E)=(fun a => (value a)%:E).
  by apply: funext=> a; change ((- -value a)%:E=(value a)%:E); rewrite opprK.
by rewrite same in negated.
Qed.

End DecaySheetFluxSum.

Section DecaySheetAreaSlope.
Variables (R : realType) (k l : nat).
Local Notation H := (Hom (R_n R k) (R_n R l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Variables (dPhi dG : H -> Hom H R^o) (eta : R).

Theorem mk2_9_18_area_differential_of_operator_slope (D : H) :
  (0 < k)%N -> (forall F, has_norm_differential NH abs setT area F (dPhi F)) ->
  (forall F, NH F <= eta -> dPhi F=dG F) -> euclidean_operator_norm D <= eta/(Num.sqrt k%:R) ->
  has_norm_differential NH abs setT area D (dG D).
Proof.
move=> dim actual agreement slope.
have root0 : 0 < Num.sqrt (k%:R:R) by rewrite sqrtr_gt0 ltr0n.
have bound := @euclidean_hilbert_le_dimension_operator_norm R k l D.
have scaled := @ler_wpM2l R (Num.sqrt k%:R) (ltW root0) _ _ slope.
rewrite mulrCA (mulfV (lt0r_neq0 root0)) mulr1 in scaled.
by rewrite -(agreement D (le_trans bound scaled)); exact: actual.
Qed.

End DecaySheetAreaSlope.
