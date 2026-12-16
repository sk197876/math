(** Kolasiński, Lemma 9.19, equation (LGg-final).
    Connect the scaled defect calculation to the canonical
    sheet geometry and first variation on the open ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanHomOperator EuclideanHomCompositionBound
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable EuclideanRectangularAdjoint HausdorffMeasure
  Distributions LipschitzUP LipschitzBasic CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureRestriction MeasureSupport MeasureAlmostUP MeasurableFunctionUP MeasurableGraphEquivalence
  RestrictedFunctionMeasurability PartialFunctionUP PartialFunctionBasic CountingMeasure NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariationFunctional.
From Menne2010 Require Import MultiplePoints ApproximationStatement.
From Menne2012 Require Import Approximation315Function MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand EllipticOperators Ellipticity
  NegativeNorms DecayCanonicalSheetFluxGeometry DecayActualLipschitzGradient DecayGoodFibreRestriction
  DecayRestrictedSheetFluxSum DecayDefectFromSheets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDefectCanonicalSheets.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := k.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation W0 := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation NHnorm := (inner_norm_real_norm HP).
Local Notation B0 := (S_m H R^o 2).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o NH NHnorm.1 abs 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m l).
Local Notation area := (@mk2_7_2_area_integrand R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (V : set GB -> \bar R) (A : set (X n)).
Local Notation weight := (varifold_weight V).
Local Notation X0 := (mk2_8_2_X weight p A Q).
Local Notation f := (@menne_3_15_f R m l weight p q A Q).
Local Notation G := (A `&` (fun z : X n => (p z : X m)) @^-1` X0).
Variables (s r0 epsilon delta eta Lambda xi C1 C2 L eps : R).
Local Notation U := (@metric_open_ball R (X m) (0:X m) (64*s)).
Local Notation cut := (@mk2_closed_cylinder R n m T (0:X n) (64*s) (delta*(64*s)) `&`
  [set z : X n | N m (p z) < 64*s]).
Local Notation omitted := (measure_restrict weight (~` G) cut).
Local Notation mu := (measure_restrict Leb U).
Local Notation scale := (s^+m*xi^+2).
Variables (hU : forall x, U x -> norm_domain_interior (N m) U x).
Local Notation DD := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation L_act := (@mk2_6_2_L_action R m l U hU U).
Local Notation neg_norm := (@mk2_6_6_negative_norm R m l U hU 0 +oo).
Variables (dPhi dG : H -> Hom H R^o) (Hess : H -> B0) (g : X m -> X l) (Dv : X m -> W0).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l) (S : J -> X m -> GA).
Local Notation Du a := (@mk2_9_19_total_lipschitz_gradient R m l (u a)).
Local Notation chart a := (fun x : X m => (j x+i (u a x):X n)).
Local Notation F a := (chart a @` D a).
Local Notation W := (fun K : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (F a) K)).
Local Notation field K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total (fun x => (D x : W0)))).
Variable Sg : DD.
Variables (energy total : R) (e : J -> R).

Theorem mk2_9_19_defect_on_canonical_sheets :
  (0 < Q)%N -> mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 ->
  0 <= epsilon <= 1/8 -> epsilon <= 2*delta -> delta <= 1 ->
  is_varifold V -> (V setT < +oo)%E -> is_stationary_in V (@metric_open_ball R (X n) (0:X n) r0) ->
  A `<=` menne_cylinder T (0:X n) r0 r0%:E -> mk2_8_2_f_requirement weight p q A f ->
  (forall z, measure_support weight z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  measure_measurable Leb U -> (Leb U < +oo)%E -> measure_measurable Leb X0 ->
  (Leb (U `\` X0)+omitted <= (C1*scale)%:E)%E -> 0 <= C1 -> 0 <= C2 -> 0 <= L ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\ measure_measurable Leb (D a)) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lambda) -> Lambda <= 1 -> Lambda <= eta/(Num.sqrt m%:R) ->
  (forall a x, D a x -> has_norm_differential (N m) (N l) setT (u a) x (@current_map_differential R m l setT (u a) x)) ->
  (forall a, F a `<=` G /\ is_metric_lipschitz setT (chart a) /\ @is_locally_rectifiable_set R n m (F a) /\
    (forall x, D a x -> partial_function_graph (extended_euclidean_jacobian (chart a)) x
      (area (@current_map_differential R m l setT (u a) x))%:E) /\
    (forall x, D a x -> partial_function_graph (@approximate_tangent_plane R n m (measure_restrict HK (F a)))
      (chart a x) (S a x) /\ forall z, (set_val (S a x) : Hom (E n) (E n)) z=z <->
        exists y, (j+hom_comp i (@current_map_differential R m l setT (u a) x)) y=z)) ->
  (forall K, (W K <= V K)%E) -> measure_measurable weight G -> varifold_weight W G=weight G ->
  (forall x, X0 x -> g x=menne_multiple_point_average (f x)) -> is_metric_lipschitz_bound setT g 1 ->
  (forall x, U x -> euclidean_operator_norm (Dv x) <= 1) -> field U Dv -> L_act dG Dg Sg -> L_act dG Dv 0 ->
  0 <= eps < 1 -> dG 0=0 -> (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall z, exists D' : H -> Hom H R^o,
    (forall w, has_norm_differential NH abs setT (fun w' => dG w' z) w (D' w)) /\
    forall w u', D' w u'=elliptic_form_value (Hess w) u' z) ->
  (forall w, has_norm_differential NH abs setT area w (dPhi w)) -> (forall w, NH w <= eta -> dPhi w=dG w) ->
  is_elliptic_gradient_square U (fun x => Dg x-Dv x) energy ->
  (forall a, is_elliptic_gradient_square (U `&` D a) (fun x => Du a x-Dv x) (e a)) ->
  (forall a, 0 <= e a) -> nonnegative_sum setT (fun a => (e a)%:E)=total%:E -> energy+total <= C2*scale ->
  ((s^-m)%:E * neg_norm Sg <= ((C2*L+7 * m%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> Q0 frame radius tolerance margin delta1 is_V finite_V stationary admissible fits cone
  measured_U finite_U measured_X0 bad C10 C20 L0 domains support_B counts lips Lambda1 Lambda_eta
  actual chart_data ordered measured_G equal_weights average lip_g slope_v measured_v action_g homogeneous
  eps_range zero close lip derivative exact_area agreement square sheet_square e0 e_sum e_bound.
have dim : (0 < m)%N by [].
have s0 : 0 < s.
  have power0 : 0 < (2:R)^+18 by rewrite exprn_gt0 ?ltr0n.
  by move: (andP radius).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have volume K : K `<=` U -> Leb K \is a fin_num.
  move=> sub; rewrite (ge0_fin_numE (measure_nonnegative LM K)).
  exact: le_lt_trans (measure_mono LM sub) finite_U.
have vol_U := volume U (fun _ hx => hx).
have vol_X := volume (U `&` X0) (fun _ hx => hx.1).
have vol_off := volume (U `\` X0) (fun _ hx => hx.1).
have measure_weight := (allard_3_1 is_V).1.
have bound_off : (Leb (U `\` X0) <= (C1*scale)%:E)%E.
  apply: le_trans _ bad.
  have compare := leeD (lexx (Leb (U `\` X0)))
    (measure_nonnegative (measure_restrict_is_measure measure_weight (~` G)) cut).
  by rewrite adde0 in compare.
have bound_omitted : (omitted <= (C1*scale)%:E)%E.
  apply: le_trans _ bad.
  have compare := leeD (measure_nonnegative LM (U `\` X0)) (lexx omitted).
  by rewrite add0e in compare.
have [measured_g [_ [actual_g slope_g]]] := @mk2_9_19_lipschitz_gradient_data R m l g 1 lip_g.
have local_ues a := @mk2_9_19_lipschitz_gradient_data R m l (u a) Lambda (lips a).
have same_u a x (Dx : D a x) := (local_ues a).2.1 x _ (actual a x Dx).
have actual_u a x (Dx : D a x) : has_norm_differential (N m) (N l) setT (u a) x (Du a x).
  by rewrite (same_u a x Dx); exact: actual a x Dx.
have good_gradient := @mk2_9_19_restricted_good_base_gradient R k l Q J U X0 B D u (fun a x => Du a x) f g Dg
  Q0 measured_X0 (fun a => (domains a).1) (fun a => metric_lipschitz_of_bound (lips a)) counts
  (fun a => conj (domains a).2.1 (domains a).2.2.1) actual_u average actual_g.
have support_a a : measure_measurable Leb (U `&` D a) /\ (U `&` D a) `<=` (U `&` X0).
  split; first exact: (@measure_measurable_intersection R (X m) Leb LM U (D a) measured_U (domains a).2.2.2).
  by move=> x [Ux Dx]; split; last exact: (support_B a x ((domains a).2.1 x Dx)).1.
have root0 : 0 <= Num.sqrt (m%:R:R) := sqrtr_ge0 _.
have hilbert_cap (Z : H) : euclidean_operator_norm Z <= 1 -> NH Z <= Num.sqrt (m%:R:R).
  move=> small; apply: le_trans (euclidean_hilbert_le_dimension_operator_norm Z) _.
  have compare := @ler_wpM2l R (Num.sqrt (m%:R:R)) root0 _ _ small.
  by rewrite mulr1 in compare.
have caps x : U x -> NH (Dg x) <= Num.sqrt m%:R /\ NH (Dv x) <= Num.sqrt m%:R.
  by move=> Ux; split; apply: hilbert_cap; [exact: slope_g|exact: slope_v].
have sheet_cap a x : (U `&` D a) x -> NH (Du a x) <= Num.sqrt m%:R.
  by move=> _; apply: hilbert_cap; exact: le_trans ((local_ues a).2.2.2 x) Lambda1.
have sheet_points a x : D a x -> mk2_closed_cylinder T 0 r0 r0 (chart a x) /\
    (N n (chart a x) < 4*r0 -> N l (q (chart a x)) <= N n (chart a x)/4) /\
    has_norm_differential NH abs setT area (Du a x) (dG (Du a x)).
  move=> Dx; have [Xx atom] := support_B a x ((domains a).2.1 x Dx).
  have basic_cone z : measure_support weight z -> N n z < 4*r0 -> N l (q z) <= N n z/4.
    move=> at_z in_ball.
    apply: le_trans (cone z at_z in_ball) _.
    have factor := ler_wpM2r (divr_ge0 (inner_norm_nonnegative (IP n) z) (ler0n R 4))
      (le_trans (andP tolerance).2 (ltW (ltac:(by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n) : (1/8:R) < 1))).
    by rewrite mul1r mulrA in factor.
  exact: (@mk2_9_18_canonical_sheet_flux_point R m l Q T p q weight A r0 eta dPhi dG x (u a x) (Du a x)
    dim Q0 frame measure_weight admissible fits basic_cone exact_area agreement Xx atom
    (le_trans ((local_ues a).2.2.2 x) Lambda_eta)).
apply: (@mk2_9_19_scaled_defect_from_sheet_gradients R m l Q J U X0 hU dG Hess Dg Dv
  (fun a x => Du a x) (fun a => U `&` D a) Sg s xi C1 C2 L eps (fine (Leb U)) (fine (Leb (U `&` X0)))
  (fine (Leb (U `\` X0))) energy total e dim Q0 s0 C10 C20 L0 measured_U measured_X0 _ _ _ _ support_a caps sheet_cap
  eps_range zero close lip derivative _ measured_v _ action_g homogeneous good_gradient square sheet_square e0 e_sum e_bound).
- by rewrite /measure_restrict setIT (fineK vol_U).
- by rewrite (fineK vol_X).
- by rewrite (fineK vol_off).
- by move: bound_off; rewrite -(fineK vol_off) lee_fin.
- exact: (@measurable_function_for_restricted_measure R (X m) W0 Leb LM U _ measured_g).
- move=> a; exact: (@measurable_function_for_restricted_measure R (X m) W0 Leb LM (U `&` D a) _ (local_ues a).1).
move=> theta unit.
rewrite -[(m%:R:R)*C1*scale]mulrA.
apply: (@mk2_9_19_restricted_unit_sheet_flux_sum R m l J T p q s r0 epsilon delta
  (C1*scale) hU D u (fun a x => Du a x) S V G dG frame radius tolerance margin delta1 is_V finite_V
  (fun a => (chart_data a).1) ordered measured_G equal_weights cone stationary _ bound_omitted theta unit)=> a.
have [_ [lips_chart [rect [jacobian tangent]]]] := chart_data a.
split; first exact lips_chart.
split; first exact: (domains a).2.2.2.
split; first exact rect.1.
split; first exact rect.
split; first by move=> x Dx; rewrite same_u //; exact: jacobian.
split; first by move=> x Dx; exact: (tangent x Dx).1.
split; first by move=> x z Dx; rewrite same_u //; exact: (tangent x Dx).2.
by split; [move=> x Dx; exact: (sheet_points a x Dx).1|split; move=> x Dx; [exact: (sheet_points a x Dx).2.1|exact: (sheet_points a x Dx).2.2]].
Qed.

End DecayDefectCanonicalSheets.
