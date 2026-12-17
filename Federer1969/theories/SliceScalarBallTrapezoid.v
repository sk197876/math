(** Federer (1969), 4.3.4, p. 441: the one-dimensional ball
    contraction is the boundary expression for the trapezoid
    across the ball. The boundary and composition laws for the
    actual Lipschitz images implement the chain rule. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormMetricScaleContinuity NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate AlternatingZero CurrentDomain CurrentSpaces
  CurrentBoundary CurrentContraction CurrentEvaluation CurrentPointEvaluation
  CurrentDegreeTransport CurrentTestExteriorDerivative CurrentCoefficientNorms
  SmoothCompactSet SmoothTestSpaces NormalCurrentsUP FlatCurrentsUP
  FlatCurrentFinite FlatCurrentBoundary CurrentMeasurableMultiplierUP NormalisedCurrentSealed
  LipschitzUP LipschitzBasic MetricLipschitzComposition MetricLocalLipschitzComposition
  CurrentApproximationOpenRestriction
  MapSliceBallForm MapSliceImage MapSliceCurrent MapSliceTopAction CurrentSliceFlatError
  CurrentSliceMass CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzComposition
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzPushforwardBasic
  SliceScalarTrapezoidMap SliceScalarTrapezoidLimit SliceScalarTrapezoidAction
  SliceScalarTrapezoidBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarBallTrapezoid.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation DT d := (@current_test_space R h2 n U hU d).
Local Notation hE d := (@current_smooth_space_laws R h2 n U hU d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation val d := (@current_value R h2 n U hU d).
Local Notation valY d := (@current_value R h2 1 Full hFull d).
Local Notation evY d := (@current_test_value R h2 1 Full hFull d).
Local Notation de := (@current_test_exterior_derivative R h2 1 0%N Full hFull).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Local Notation P a b := (@current_contraction R h2 n a b U hU).
Local Notation FlatK d K := (@is_flat_current_supported_in R h2 n d U hU K).
Local Notation flat d := (@is_flat_current R h2 n d U hU).
Local Notation Omega := (map_slice_volume_form h2 1%N).
Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Local Notation TS := (TrC _ _ (esym (addn1 m)) T).
Local Notation hT := hN.1.1.
Local Notation hBT := hN.1.2.

(** Source for [slice_scalar_original_flat]: the normal current of
    4.3.4, p. 440, belongs to the domain of the flat slicing
    operation from 4.3.1, p. 435, by 4.1.12, pp. 367–368. *)
Lemma slice_scalar_original_flat : flat (m+1)%N TS.
Proof.
have hF := @supported_normal_current_is_flat R h2 n m.+1 U hU K T (conj hN hTK).
exists K; exact: (@slice_scalar_flat_index_transport R h2 n U hU K
  m.+1 (m+1)%N (esym (addn1 m)) T hF).
Qed.

Variable f : X -> Y.
Hypothesis hf : @is_metric_lipschitz R XT YT setT f.
Local Notation u := (fun x : X => p (f x)).
Local Notation hfU := (@metric_local_lipschitz_domain_restriction R XT YT setT U
  f (fun _ _ => Logic.I) (metric_lipschitz_is_local hf)).
Local Notation con phi := (@map_slice_form_contraction R h2 n 1 m U hU f hfU TS
  slice_scalar_original_flat phi).

(** Source for [slice_scalar_composed_project_continuous]: continuity
    of the scalar coordinate of the map of 4.3.4, p. 440. Supporting
    lemma for using the actual one-sided slices of 4.2.1. *)
Lemma slice_scalar_composed_project_continuous : continuous (u : XT -> real_line_metric R).
Proof.
have [L hL] := hf.
apply: (@metric_fixed_lipschitz_continuous R XT (real_line_metric R) u L hL.2.1).
by move=> x y; rewrite real_line_metric_distanceE -slice_scalar_line_distance;
  exact: hL.2.2 x y Logic.I Logic.I.
Qed.

(** Source for [slice_scalar_ball_trapezoid]: the equation before
    the one-sided limits of Federer 4.3.4, p. 441, using the
    equivalent closed interval ball in the target. *)
Theorem slice_scalar_ball_trapezoid a h (hh : 0 < h) :
  h^-1 *: con (map_slice_ball_form h2 (e (a+h/2)) (h/2)) =
  @slice_scalar_trapezoid_boundary R h2 n m U hU u
    slice_scalar_composed_project_continuous T hN a h hh.
Proof.
apply: current_values_extensional=> psi.
rewrite current_value_scale
  (map_slice_form_contraction_value hfU slice_scalar_original_flat
    (map_slice_ball_form_baire h2 _ _)) /map_slice_functional mul1n.
pose G := @slice_scalar_trapezoid_map R a h.
pose hG := @slice_scalar_trapezoid_map_lipschitz R a h hh.
pose H := fun x => G (f x).
have hH : @is_metric_lipschitz R XT YT setT H :=
  @metric_lipschitz_whole_composite R XT YT YT f G hf hG.
pose hHU := @metric_local_lipschitz_domain_restriction R XT YT setT U H
  (fun _ _ => Logic.I) (metric_lipschitz_is_local hH).
pose hComp := @metric_local_lipschitz_composition R XT YT YT U Full
  f G (fun _ _ => Logic.I) hfU (metric_lipschitz_is_local hG).
have hHC : hComp = hHU := Prop_irrelevance _ _.
pose S := P m 1 (inc m psi) TS.
pose hSK := @slice_scalar_test_contraction_index R h2 n m U hU T hN psi K hTK.
pose hSK' : flat 1%N S := ex_intro (fun K0 => FlatK 1%N K0 S) K hSK.
pose hQ := @map_slice_image_flat R h2 n 1 m U hU f hfU TS slice_scalar_original_flat psi.
pose Q := @map_slice_image R h2 n 1 m U hU f hfU TS slice_scalar_original_flat psi.
pose hfS := @map_slice_contraction_flat R h2 n 1 m U hU TS psi slice_scalar_original_flat.
pose hProdu := @CurrentFlatLipschitzPushforward.laws R h2 n 1 1 U Full hU hFull
  f (fun _ _ => Logic.I) hfU S hSK'.
have hQEq : @CurrentFlatLipschitzPushforward.value R h2 n 1 1 U Full hU hFull
    f (fun _ _ => Logic.I) hfU S hSK' = Q.
  rewrite /Q /map_slice_image.
  exact: (@current_flat_lipschitz_pushforward_proof_independent
    R h2 n 1 1 U Full hU hFull f (fun _ _ => Logic.I) hfU S hSK' hfS).
have [alpha [hAlpha hDA]] := @slice_scalar_coordinate_test R h2.
have hDA' y : (0 <= p y <= 1)%R -> evY 1%N (de alpha) y = Omega.
  move=> /andP [hl hu]; apply: hDA; apply/andP; split; lra.
have hTarget := @slice_scalar_trapezoid_action R h2 Q hQ a h hh alpha hDA'.
pose hB := @flat_current_boundary_supported R h2 n 0%N U hU K S hSK.
pose hB' : flat 0%N (bd 0%N S) := ex_intro (fun K0 => FlatK 0%N K0 (bd 0%N S)) K hB.
have hRange x := @slice_scalar_trapezoid_map_range R a h hh (f x).
have hSource := @slice_scalar_boundary_image_action R h2 n m U hU T hN psi K hTK
  H hH hRange alpha hAlpha.
have hCompose := @current_flat_lipschitz_pushforward_composition R h2 n 1 1 1
  U Full Full hU hFull hFull f G (fun _ _ => Logic.I) (fun _ _ => Logic.I)
  hfU (metric_lipschitz_is_local hG) S hSK'.
change (@CurrentFlatLipschitzPushforward.value R h2 n 1 1 U Full hU hFull
  H (fun _ _ => Logic.I) hComp S hSK' =
  @CurrentFlatLipschitzPushforward.value R h2 1 1 1 Full Full hFull hFull G
    (fun _ _ => Logic.I) (metric_lipschitz_is_local hG)
    (@CurrentFlatLipschitzPushforward.value R h2 n 1 1 U Full hU hFull
      f (fun _ _ => Logic.I) hfU S hSK') hProdu.1) in hCompose.
rewrite hHC in hCompose.
have hCompose' : @CurrentFlatLipschitzPushforward.value R h2 n 1 1 U Full hU hFull
    H (fun _ _ => Logic.I) hHU S hSK' =
  @CurrentFlatLipschitzPushforward.value R h2 1 1 1 Full Full hFull hFull G
    (fun _ _ => Logic.I) (metric_lipschitz_is_local hG) Q hQ.
  apply: (eq_trans hCompose).
  exact: (@current_flat_lipschitz_pushforward_congruence
    R h2 1 1 1 Full Full hFull hFull G
    (fun _ _ => Logic.I) (metric_lipschitz_is_local hG) _ Q hProdu.1 hQ hQEq).
rewrite -/Q.
have hLineEq : h^-1 * ((-1:R)^+m *
    map_slice_top_action Q (map_slice_ball_form h2 (e (a+h/2)) (h/2))) =
    (-1:R)^+m * valY 1%N
      (@CurrentFlatLipschitzPushforward.value R h2 1 1 1 Full Full hFull hFull
        G (fun _ _ => Logic.I) (metric_lipschitz_is_local hG) Q hQ) (de alpha).
  by rewrite mulrCA [h^-1 * map_slice_top_action Q _]mulrC hTarget.
rewrite hLineEq -hCompose' -current_boundary_evaluation
  (@current_flat_lipschitz_pushforward_boundary R h2 n 1 0%N U Full hU hFull
    H (fun _ _ => Logic.I) hHU S hSK' hB') hSource.
have hSign : (-1:R)^+m * (-1:R)^+m = 1.
  by rewrite -exprD addnn -mul2n exprM expr2 mulrNN mulr1 expr1n.
rewrite mulrA hSign mul1r.
have hFun : (fun x : UT => p (H (set_val x))) =
    (fun x : UT => current_slice_trapezoid h a (u (set_val x))).
  by apply: funext=> x; rewrite /H /G /slice_scalar_trapezoid_map euclidean_one_embedK.
pose Qw (w : UT -> R) := @current_slice_radial_Q R h2 n m U hU T hT hBT w.
have hCong (w1 w2 : UT -> R) hB1 hT1 hB2 hT2 :
    w1 = w2 -> Qw w1 hB1 hT1 = Qw w2 hB2 hT2.
  move=> he; subst w2.
  by rewrite (Prop_irrelevance hB1 hB2) (Prop_irrelevance hT1 hT2).
rewrite /slice_scalar_trapezoid_boundary.
apply: (congr1 (fun P1 : C m => val m P1 psi)).
exact: (@hCong _ _ _ _ _ _ hFun).
Qed.
End SliceScalarBallTrapezoid.
