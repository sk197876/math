(** Federer (1969), 4.1.31(2), p. 390, and 4.2.26, p. 432.
    Ordinary constancy patches of two different balanced lifts
    have the same weighted orientation at a common point whenever
    the two currents have the same ordinary germ there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP
  NormBoundedLinearTopology InnerNorm InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSpaces CurrentEvaluation
  CurrentSupportGeometry CurrentSupportAgreement CurrentOpenRestriction
  CurrentOpenRestrictionLocality
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction HausdorffMeasure
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldCompactChartUP SubmanifoldCompactChartExistence
  SubmanifoldCompactChartMeasure SubmanifoldOrientationPatchRestriction
  SubmanifoldOrientationWeightedUniqueness SubmanifoldConstancyPatchUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSubmanifoldPatchOverlap.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Variables T1 T2 : @current_space R h2 n U hU m.
Variables b1 b2 : X.
Variables Q1 Q2 : set X.
Variables p1 p2 : R.
Local Notation Q1T := [the topologicalType of set_type (Q1 : set XT)].
Local Notation Q2T := [the topologicalType of set_type (Q2 : set XT)].
Variable eta1 : Q1T -> VT.
Variable eta2 : Q2T -> VT.
Hypothesis hPatch1 :
  @is_submanifold_constancy_patch R h2 n j U hU B T1 b1 Q1 p1 eta1.
Hypothesis hPatch2 :
  @is_submanifold_constancy_patch R h2 n j U hU B T2 b2 Q2 p2 eta2.

(** Source for [nu_submanifold_constancy_patch_overlap]: the
    original equation p1 eta1 equals
    p2 eta2 on Q1 intersect Q2
    in 4.1.31(2), p. 390.
    Equality holds at every original
    point, including when either nonnegative
    coefficient is zero. *)
Theorem nu_submanifold_constancy_patch_overlap :
  forall (a1 : Q1T) (a2 : Q2T), set_val a1 = set_val a2 ->
    ~ @current_support R h2 n U hU m (T1 - T2) (set_val a1) ->
    p1 *: eta1 a1 = p2 *: eta2 a2.
Proof.
move=> a1 a2 hSame hNear.
pose x := set_val a1.
have hxQ1 : Q1 x := set_valP a1.
have hxQ2 : Q2 x by rewrite /x hSame; exact: set_valP a2.
have hSubset1 := submanifold_constancy_patch_subset hPatch1.
have hxB : B x := @hSubset1 x hxQ1.
have [W1 [hW1 [hW1b [hW1U [hBQ1 [P1 [hP1 hAgree1]]]]]]] :=
  submanifold_constancy_patch_test_germ hPatch1.
have [W2 [hW2 [hW2b [hW2U [hBQ2 [P2 [hP2 hAgree2]]]]]]] :=
  submanifold_constancy_patch_test_germ hPatch2.
have hxW1 : W1 x.
  have h : (B `&` W1) x by rewrite hBQ1.
  exact h.2.
have hxW2 : W2 x.
  have h : (B `&` W2) x by rewrite hBQ2.
  exact h.2.
have [T0 [V0 [phi [psi [C [Z [c [r [Phi [F hChart]]]]]]]]]] :=
  @submanifold_compact_coordinate_patch_exists R n m U hU B hBU hB x hxB.
have hC : @open XT C := (@inner_norm_openP R X
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) C).1
  (compact_coordinate_target_open hChart).
have [V [hV [hVx [hVU hAgree]]]] :=
  @current_agreement_near_point R h2 n m U hU T1 T2 x (@hBU x hxB) hNear.
pose O := C `&` (W1 `&` (W2 `&` V)).
have hOpen : @open XT O := openI hC (openI hW1 (openI hW2 hV)).
have hOx : O x.
  split; first exact: compact_coordinate_base hChart.
  split; first exact hxW1.
  by split.
have hOC : O `<=` C by move=>y hy; exact hy.1.
have hOU : O `<=` U.
  exact (subset_trans hOC (subset_trans
    (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) C)
    (compact_coordinate_target_closure_inside hChart))).
have hO : forall y, O y -> norm_domain_interior NX O y.
  move=>y hy; exact: (@norm_domain_interior_neighbourhood R X NX hNX O y).2
    (open_nbhs_nbhs (conj hOpen hy)).
have hOW1 : O `<=` W1 by move=>y hy; exact hy.2.1.
have hOW2 : O `<=` W2 by move=>y hy; exact hy.2.2.1.
have hOV : O `<=` V by move=>y hy; exact hy.2.2.2.
pose A := B `&` O.
pose AT := [the topologicalType of set_type (A : set XT)].
have hAQ1 : A `<=` Q1.
  move=>y [hyB hyO]; rewrite -hBQ1; split; [exact hyB|exact: @hOW1 y hyO].
have hAQ2 : A `<=` Q2.
  move=>y [hyB hyO]; rewrite -hBQ2; split; [exact hyB|exact: @hOW2 y hyO].
pose lift1 (a : AT) : Q1T :=
  exist _ (set_val a) (mem_set (@hAQ1 (set_val a) (set_valP a))).
pose lift2 (a : AT) : Q2T :=
  exist _ (set_val a) (mem_set (@hAQ2 (set_val a) (set_valP a))).
pose xi1 := fun a : AT=>eta1 (lift1 a).
pose xi2 := fun a : AT=>eta2 (lift2 a).
have hXi1 : forall (a : AT) (q : Q1T), set_val a=set_val q -> xi1 a=eta1 q.
  move=>a q hValue; have hLift : lift1 a=q by apply: val_inj; exact hValue.
  by rewrite /xi1 hLift.
have hXi2 : forall (a : AT) (q : Q2T), set_val a=set_val q -> xi2 a=eta2 q.
  move=>a q hValue; have hLift : lift2 a=q by apply: val_inj; exact hValue.
  by rewrite /xi2 hLift.
have [hOrient1 hAction1] := @submanifold_orientation_patch_restriction
  R h2 n m U hU B W1 Q1 eta1 P1 hB hW1 hBQ1
  (submanifold_constancy_patch_orientation hPatch1) hP1
  O hO hOU hOW1 xi1 hXi1.
have [hOrient2 hAction2] := @submanifold_orientation_patch_restriction
  R h2 n m U hU B W2 Q2 eta2 P2 hB hW2 hBQ2
  (submanifold_constancy_patch_orientation hPatch2) hP2
  O hO hOU hOW2 xi2 hXi2.
pose restriction := @current_open_restriction R h2 n m O U hO hU hOU.
have hEqual : p1*:restriction P1=p2*:restriction P2.
  apply: (@current_values_extensional R h2 n m O hO)=>alpha.
  pose extension := @current_open_test_extension R h2 n m O U hO hU hOU.
  have hSupport : @current_test_support R h2 n m U hU (extension alpha) `<=` O.
    rewrite (@CurrentOpenRestrictionLocality.current_open_test_extension_support
      R h2 n m O U hO hU hOU alpha).
    by move=>y hy; exact hy.1.
  have hFirst := @hAgree1 (extension alpha) (subset_trans hSupport hOW1).
  have hSecond := @hAgree2 (extension alpha) (subset_trans hSupport hOW2).
  rewrite !linearZ !hom_scaleE !current_open_restriction_evaluation.
  exact: eq_trans (esym hFirst)
    (eq_trans (hAgree (extension alpha) (subset_trans hSupport hOV)) hSecond).
have hAClass : @is_euclidean_submanifold R n m 1 A :=
  @euclidean_submanifold_open_restriction R n m 1 B O hB hOpen.
have hFiniteU := @submanifold_compact_chart_patch_compact_finite R n m U B x
  T0 V0 phi psi C Z c r Phi F hChart hB O hOpen hOC.
have hFinite : forall K : set XT, compact K -> K `<=` O ->
    (@hausdorff_measure R XT m (A `&` K)< +oo)%E.
  move=>K hK hKO; exact: (@hFiniteU K hK (subset_trans hKO hOU)).
pose a : AT := exist _ x (mem_set (conj hxB hOx)).
have hWeighted := @submanifold_orientation_weighted_pointwise_unique
  R h2 n m O hO A xi1 xi2 (fun y hy=>hy.2) hAClass hFinite
  hOrient1 hOrient2 (restriction P1) (restriction P2) hAction1 hAction2
  p1 p2 (submanifold_constancy_patch_nonnegative hPatch1)
  (submanifold_constancy_patch_nonnegative hPatch2) hEqual a.
have hFirstField : xi1 a=eta1 a1.
  exact: (@hXi1 a a1 (erefl _)).
have hSecondField : xi2 a=eta2 a2.
  exact: (@hXi2 a a2 hSame).
by rewrite hFirstField hSecondField in hWeighted.
Qed.
End NuSubmanifoldPatchOverlap.
