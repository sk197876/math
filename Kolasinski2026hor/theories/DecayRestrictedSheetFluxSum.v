(** Kolasiński, Lemmas 9.18 and 9.19, equation (df:first-variation).
    Apply the first-variation estimate to a unit distribution
    test and restrict its sheet integrals to the open test ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP Distributions
  CurrentMapDifferential EuclideanHomOperator EuclideanHomCompositionBound EuclideanRectangularAdjoint RectifiableSetUP
  EuclideanJacobianMeasurable EuclideanLebesgueDimensions HausdorffMeasure LipschitzUP CoveringFamilyUP
  MeasureUP MeasureBasic MeasureRestriction MeasureSubsetIntegral MeasureSupport NumericalSum NonnegativeSum SummableRealFunctionUP
  PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand NegativeNorms
  DirichletLaplaceTransfer DecaySheetFluxSum DecaySheetFluxRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRestrictedSheetFluxSum.
Variables (R : realType) (k l : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation area := (@mk2_7_2_area_integrand R k l).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (s r0 epsilon delta M : R).
Local Notation U := (@metric_open_ball R (X k) (0:X k) (64*s)).
Local Notation C := (@mk2_closed_cylinder R n k T (0:X n) (64*s) (delta*(64*s))).
Local Notation D := (C `&` [set z : X n | N k (p z) < 64*s]).
Variable hU : forall x, U x -> norm_domain_interior (N k) U x.
Local Notation DT := (@distribution_test_space R (E k) (E l) (N k) (N l) (GN k) (GN l) U hU).
Local Notation tv := (@distribution_test_value R (E k) (E l) (N k) (N l) (GN k) (GN l) U hU).
Local Notation Dtheta theta := (@current_map_differential R k l U (tv theta)).
Variables (A : J -> set (X k)) (u : J -> X k -> X l) (Du : J -> X k -> Hom (E k) (E l)).
Local Notation chart a := (fun x : X k => (j x+i (u a x):X n)).
Local Notation F a := (chart a @` A a).
Local Notation sheet a := (@set_varifold R n k (F a)).
Local Notation W := (fun B : set GB => nonnegative_sum setT (fun a => sheet a B)).
Variables (S : J -> X k -> GA) (V : set GB -> \bar R) (G : set (X n)).
Variable dG : Hom (E k) (E l) -> Hom (Hom (E k) (E l)) R^o.
Local Notation mu := (varifold_weight V).
Local Notation omitted := (measure_restrict mu (~` G) D).
Local Notation flux theta a := (real_total_integrand (fun x => dG (Du a x) (Dtheta theta x))).

Theorem mk2_9_19_restricted_unit_sheet_flux_sum :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  epsilon <= 2*delta -> delta <= 1 -> is_varifold V -> (V setT < +oo)%E ->
  (forall a, F a `<=` G) -> (forall B, (W B <= V B)%E) ->
  measure_measurable mu G -> varifold_weight W G=mu G ->
  (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  is_stationary_in V (@metric_open_ball R (X n) (0:X n) r0) ->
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
  (omitted <= M%:E)%E ->
  forall theta : DT, (@mk2_6_6_test_norm R k l U hU 0 +oo theta <= 1)%E ->
  exists (v : J -> R) (b : R),
    (forall a, is_measure_subset_integral L (U `&` A a) (flux theta a) (v a)%:E) /\
    numerical_sum setT (fun a => (v a)%:E)=Some b%:E /\ `|b| <= k%:R*M.
Proof.
move=> frame scale tolerance margin delta1 is_V finite_V carrier ordered measured_G equal_weights cone
  stationary sheet_data omitted_bound theta unit.
have test := @mk2_6_11_elliptic_system_test_of_distribution_test R k l U hU theta.
have gradient := @mk2_6_6_unit_test_gradient R k l U hU theta unit.
have operator x : U x -> euclidean_operator_norm (Dtheta theta x) <= 1.
  by move=> Ux; exact: le_trans (euclidean_operator_le_hilbert_norm _) (gradient x Ux).
have real_norm := inner_norm_real_norm (@euclidean_hom_inner_productP R k l).
have [v [b [integrals [sum bound]]]] := @mk2_9_18_integrated_sheet_flux_bound R k l J T p q s r0 epsilon delta
  1 (tv theta) A u Du S V G NH dG frame scale tolerance margin delta1 is_V finite_V carrier ordered measured_G
  equal_weights cone stationary test operator real_norm sheet_data.
exists v,b; split.
- move=> a; exact: (@mk2_9_19_restrict_sheet_flux R k l U (A a) (tv theta) (Du a) dG (v a) test (integrals a)).
split=> //.
have measured_mu := (allard_3_1 is_V).1.
have omitted0 : (0 <= omitted)%E := measure_nonnegative (measure_restrict_is_measure measured_mu (~` G)) D.
have finite : omitted \is a fin_num.
  rewrite (ge0_fin_numE omitted0).
  exact: le_lt_trans omitted_bound (ltry _).
have real_bound : fine omitted <= M.
  by move: omitted_bound; rewrite -(fineK finite) lee_fin.
rewrite mulr1 in bound.
exact: le_trans bound (ler_wpM2l (ler0n R k) real_bound).
Qed.

End DecayRestrictedSheetFluxSum.
