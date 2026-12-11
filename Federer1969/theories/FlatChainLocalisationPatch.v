(** Federer (1969), 4.2.27, p. 432, the supplement to 4.1.31(2): "Combining
    this proposition with 4.1.28 we can now supplement 4.1.31(2) by the
    statement that r is an integer in case Gamma in F_m^loc(U)."

    This file supplies the local step at the base point b of one of the
    constancy patches of the proof of 4.1.31(2), p. 390.  Near b the
    current T agrees with p times an orientation current, hence with a
    current p G in U representable by integration, where G is the
    orientation current (H^m restricted to B cap O) wedge xi of a patch
    B cap O of finite Hausdorff measure
    ([flat_chain_localisation_patch_germ]).  If T in F_m^loc(U), the
    U-version of the proposition of 4.2.27 then gives Z in R_m(U) with
    b notin spt(T - Z) ([flat_chain_localisation_patch_rectifiable]),
    which is the only use of local rectifiability in the integer part of
    4.1.31(2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm InnerMetric
  InnerNormTopologyAdapters
  InnerOwnNormTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentRepresentableLinear CurrentIntegrationCriterion
  CurrentOpenRestriction CurrentOpenRestrictionLocality
  CurrentOpenRestrictionSupport IntegralCurrentClassesUP
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  SubmanifoldOrientationIntegralLaws
  SubmanifoldOrientationCurrentRepresentation SubmanifoldCompactChartUP
  SubmanifoldCompactChartExistence SubmanifoldCompactChartMeasure
  SubmanifoldOrientationPatchRestriction SubmanifoldConstancyPatchUP
  HausdorffMeasure MeasureUP MeasureBasic FlatChainLocalisationOpen.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatChainLocalisationPatch.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation H := (@hausdorff_measure R XT m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation spt T := (@current_support R h2 n U hU m T).
Local Notation repr T :=
  (@is_integration_representable_current R h2 n m U hU T).
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Variable T : C.
Variable b : X.
Variable Q : set X.
Variable p : R.
Local Notation QT := [the topologicalType of set_type (Q : set XT)].
Variable eta : QT -> VT.
Hypothesis hPatch :
  @is_submanifold_constancy_patch R h2 n j U hU B T b Q p eta.

(** Source for [flat_chain_localisation_patch_germ]: Federer 4.1.31(2),
    p. 390, first two paragraphs, as used in the supplement of 4.2.27,
    p. 432: near the base point b of a constancy patch, T agrees with
    p (H^m restricted to B cap O) wedge xi, an orientation current in U
    representable by integration (4.1.31(1), p. 389), for an open O
    containing b with H^m(B cap O) < oo. *)
Lemma flat_chain_localisation_patch_germ :
  exists G : C, repr G /\ ~ spt (T - p *: G) b.
Proof.
have hbQ := submanifold_constancy_patch_point hPatch.
have hbB := @submanifold_constancy_patch_subset R h2 n j U hU B T b Q p eta
  hPatch b hbQ.
have [W [hW [hWb [hWU [hBQ [P [hP hGerm]]]]]]] :=
  submanifold_constancy_patch_test_germ hPatch.
have [T0 [Z0 [phi [psi [C0 [Z [c [r [Phi [F hChart]]]]]]]]]] :=
  @submanifold_compact_coordinate_patch_exists R n m U hU B hBU hB b hbB.
have hC0 : @open XT C0 := (@inner_norm_openP R X
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) C0).1
  (compact_coordinate_target_open hChart).
pose O := C0 `&` W.
have hOpen : @open XT O := openI hC0 hW.
have hOb : O b.
  by split; [exact: compact_coordinate_base hChart | exact: hWb].
have hOC : O `<=` C0 by move=> x hx; exact: hx.1.
have hOW : O `<=` W by move=> x hx; exact: hx.2.
have hOU : O `<=` U.
  exact (subset_trans hOC (subset_trans (@subset_closure IT C0)
    (compact_coordinate_target_closure_inside hChart))).
have hO : forall x, O x -> norm_domain_interior NX O x.
  move=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX O x).2
    (open_nbhs_nbhs (conj hOpen hx)).
pose A := B `&` O.
pose AT := [the topologicalType of set_type (A : set XT)].
have hAQ : A `<=` Q.
  move=> x [hxB hxO]; rewrite -hBQ.
  by split; [exact: hxB | exact: hOW x hxO].
pose lift (a : AT) : QT :=
  exist _ (set_val a) (mem_set (hAQ (set_val a) (set_valP a))).
pose xi := fun a : AT => eta (lift a).
have hXi : forall (a : AT) (q : QT), set_val a = set_val q -> xi a = eta q.
  move=> a q hValue; have hSame : lift a = q by apply: val_inj; exact: hValue.
  by rewrite /xi hSame.
have [hOrient hOrientation] := @submanifold_orientation_patch_restriction
  R h2 n m U hU B W Q eta P hB hW hBQ
  (submanifold_constancy_patch_orientation hPatch) hP O hO hOU hOW xi hXi.
have [hAClass hFiniteA] := @submanifold_compact_chart_finite_patch R n m U
  B b T0 Z0 phi psi C0 Z c r Phi F hChart hB O hOpen hOC.
have hAU : A `<=` U by move=> x hx; exact: hOU x hx.2.
have hFinite : forall K : set XT, compact K -> K `<=` U ->
    (H (A `&` K) < +oo)%E.
  move=> K _ _.
  have hAK : A `&` K `<=` A by move=> x [].
  have hMono : (H (A `&` K) <= H A)%E :=
    measure_mono (@hausdorff_measure_is_measure R XT m) hAK.
  exact: le_lt_trans hMono hFiniteA.
pose G := @SubmanifoldOrientationCurrent.value R h2 n m U hU A xi hAU
  hAClass hFinite hOrient.
have hG := @SubmanifoldOrientationCurrent.laws R h2 n m U hU A xi hAU
  hAClass hFinite hOrient.
have hGrepr := @submanifold_orientation_integration_representable R h2 n m
  U hU A xi hAU hAClass hFinite hOrient G hG.
have hXiA : forall a q : AT, set_val a = set_val q -> xi a = xi q.
  by move=> a q hValue; congr xi; apply: val_inj.
have [_ hGres] := @submanifold_orientation_patch_restriction R h2 n m U hU
  B O A xi G hB hOpen erefl hOrient hG O hO hOU (fun x hx => hx) xi hXiA.
pose res := @current_open_restriction R h2 n m O U hO hU hOU.
have hEqO : res P = res G :=
  @submanifold_orientation_current_unique R h2 n m O hO A xi _ _
    hOrientation hGres.
have hT : res T = p *: res P.
  apply: (@current_values_extensional R h2 n m O hO)=> alpha.
  pose extension := @current_open_test_extension R h2 n m O U hO hU hOU.
  have hSupport :
      @current_test_support R h2 n m U hU (extension alpha) `<=` O.
    rewrite (@CurrentOpenRestrictionLocality.current_open_test_extension_support
      R h2 n m O U hO hU hOU alpha).
    by move=> x hx; exact: hx.1.
  rewrite linearZ hom_scaleE !current_open_restriction_evaluation.
  exact: hGerm (extension alpha) (subset_trans hSupport hOW).
have hZero : res (T - p *: G) = 0.
  by rewrite linearB linearZ /= hT hEqO subrr.
exists G; split; first exact: hGrepr.
move=> hbS.
have hbO : @current_support R h2 n O hO m (res (T - p *: G)) b.
  rewrite (@current_open_restriction_support R h2 n m O U hO hU hOU
    (T - p *: G)).
  by split.
move: hbO; rewrite hZero=> [[_ hNot]]; apply: hNot.
exists O; split; last exact: hOb.
split; first exact: hOpen.
move=> phi0 _.
by rewrite (linear0 (@current_value R h2 n O hO m)) hom_zeroE.
Qed.

(** Source for [flat_chain_localisation_patch_rectifiable]: Federer 4.2.27,
    p. 432, "Combining this proposition with 4.1.28 we can now
    supplement 4.1.31(2)": if T in F_m^loc(U), then near the base point
    b of a constancy patch T agrees with some Z in R_m(U).  Indeed T
    agrees near b with some S in F_m(U) and, by
    [flat_chain_localisation_patch_germ], with the representable current
    p G; hence b notin spt(S - p G) and the proposition of 4.2.27 in U
    ([flat_chain_localisation_open]) applies to S and p G. *)
Lemma flat_chain_localisation_patch_rectifiable :
  @is_locally_integral_flat_current R h2 n U hU m T ->
  exists S : C, @is_rectifiable_current R h2 n U hU m S /\ ~ spt (T - S) b.
Proof.
move=> hLocal.
have hbQ := submanifold_constancy_patch_point hPatch.
have hbB := @submanifold_constancy_patch_subset R h2 n j U hU B T b Q p eta
  hPatch b hbQ.
have hUb : U b := hBU hbB.
have [S0 [hS0 hS0b]] := hLocal b hUb.
have [G [hG hGb]] := flat_chain_localisation_patch_germ.
have hpG : repr (p *: G).
  rewrite -[p *: G]addr0.
  exact: (@represented_current_linear R h2 n m U hU p G 0 hG
    (@represented_current_zero R h2 n m U hU)).
have hS0G : ~ spt (S0 - p *: G) b.
  have e : S0 - p *: G = (-1) *: (T - S0) + (T - p *: G).
    by rewrite scaleN1r opprB addrA subrK.
  rewrite e=> /(@current_support_linear_union R h2 n m U hU) [] //.
have [r [hr [Z [hZ hZspt]]]] :=
  @flat_chain_localisation_open R h2 n U hU m S0 (p *: G) b hS0 hpG hUb
    hS0G.
exists Z; split; first exact: hZ.
have e : T - Z = 1 *: (T - S0) + (S0 - Z).
  by rewrite scale1r addrA subrK.
rewrite e=> /(@current_support_linear_union R h2 n m U hU) [] // hb.
by have := hZspt b hb; rewrite subrr (real_seminorm_zero hNX.1); lra.
Qed.
End FlatChainLocalisationPatch.
