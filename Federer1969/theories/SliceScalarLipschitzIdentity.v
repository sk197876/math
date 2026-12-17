(** Federer (1969), 4.3.4, p. 441. Pull back the derivative
    of a scalar Lipschitz function and compare with the
    boundary of the product. Keep the compact test in a
    neighbourhood of both ranges used in the comparison. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormCompactFunctionBound OpenLocalLipschitzCompact
  InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanOneNormDifferential
  AlternatingZero CurrentDomain CurrentSpaces CurrentDegreeTransport CurrentEvaluation
  CurrentBoundary CurrentContraction CurrentTestExteriorDerivative SmoothTestSpaces
  SmoothCompactSet NormalCurrentsUP FlatCurrentsUP FlatCurrentBoundary
  LipschitzUP LipschitzBasic MetricLipschitzComposition MetricLocalLipschitzComposition
  CurrentApproximationOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition CurrentFlatLipschitzPushforwardBoundary
  MapSliceBallForm MapSliceImage MapSliceTopAction MapSliceCurrent SlicePropertiesIntegral
  CurrentSliceFlatError SliceScalarTrapezoidBoundary SliceScalarTrapezoidAction
  SliceScalarBallTrapezoid SliceScalarDerivativeAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarLipschitzIdentity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun (y : Y) (_ : True) => @norm_full_domain_interior R Y NY y).
Local Notation I := (fun (_ : Y) (_ : True) => (Logic.I : True)).
Local Notation P := (@euclidean_one_project R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Local Notation inc d := (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU d)).
Local Notation val d := (@current_value R h2 n U hU d).
Local Notation valY d := (@current_value R h2 1 Full hFull d).
Local Notation evY d := (@current_test_value R h2 1 Full hFull d).
Local Notation de := (@current_test_exterior_derivative R h2 1 0%N Full hFull).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation con d e := (@current_contraction R h2 n d e U hU).
Local Notation Flat d := (@is_flat_current R h2 n d U hU).
Local Notation FlatK d K := (@is_flat_current_supported_in R h2 n d U hU K).
Local Notation Omega := (@map_slice_volume_form R h2 1).
Local Notation Push d f hf T hT := (@CurrentFlatLipschitzPushforward.value R h2 n 1 d
  U Full hU hFull f (fun _ _ => Logic.I) hf T hT).
Local Notation PushY d f hf T hT := (@CurrentFlatLipschitzPushforward.value R h2 1 1 d
  Full Full hFull hFull f I hf T hT).
Local Notation Loc f hf := (@metric_local_lipschitz_domain_restriction R XT YT setT U
  f (fun _ _ => Logic.I) (metric_lipschitz_is_local hf)).
Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Variable f : X -> Y.
Hypothesis hf : @is_metric_lipschitz R XT YT setT f.
Variable G : Y -> Y.
Hypothesis hG : @is_metric_lipschitz R YT YT setT G.
Local Notation hFU := (Loc f hf).
Local Notation hGL := (metric_lipschitz_is_local hG).
Local Notation H := (fun x : X => G (f x)).
Local Notation hH := (@metric_lipschitz_whole_composite R XT YT YT f G hf hG).
Variables lower upper : R.
Hypothesis hRange : forall x, lower <= P (H x) <= upper.
Local Notation w := (fun x : UT => P (H (set_val x))).
Local Notation hLocalSummable d S hS :=
  (@slice_scalar_lipschitz_coefficient_summable R h2 n U hU H hH d S hS).
Local Notation TS := (TrC _ _ (esym (addn1 m)) T).
Local Notation hFlat := (@slice_scalar_original_flat R h2 n m U hU T hN K hTK).

(** Source for [slice_scalar_lipschitz_bounded_source_identity]: the
    scalar boundary identity in Federer 4.3.4, p. 441. Use 4.1.25, p. 383,
    on the one-dimensional image and then the original chain
    rule for the pushforward of 4.1.14, p. 371. *)
Theorem slice_scalar_lipschitz_bounded_source_identity (Phi : Y -> R) :
  @is_slice_bounded_baire_function R 1 Phi ->
  (forall y (D : Hom Y Y), has_norm_differential NY NY Full G y D ->
    forall v, D v = Phi y *: v) ->
  @map_slice_form_contraction R h2 n 1 m U hU f hFU TS hFlat
    (@slice_scalar_volume_form R h2 1 Phi) =
  @current_slice_radial_Q R h2 n m U hU T hN.1.1 hN.1.2 w
    (hLocalSummable m (bd m T) hN.1.2) (hLocalSummable m.+1 T hN.1.1).
Proof.
move=> hPhi hDerivative.
apply: current_values_extensional=> psi.
rewrite (map_slice_form_contraction_value hFU hFlat (slice_scalar_volume_form_baire h2 hPhi))
  /map_slice_functional mul1n.
pose S := con m 1 (inc m psi) TS.
pose hSK := @slice_scalar_test_contraction_index R h2 n m U hU T hN psi K hTK.
pose hS : Flat 1 S := ex_intro (fun J => FlatK 1 J S) K hSK.
pose Q := @map_slice_image R h2 n 1 m U hU f hFU TS hFlat psi.
pose hQ := @map_slice_image_flat R h2 n 1 m U hU f hFU TS hFlat psi.
pose hFS := @map_slice_contraction_flat R h2 n 1 m U hU TS psi hFlat.
pose hImage := @CurrentFlatLipschitzPushforward.laws R h2 n 1 1 U Full hU hFull
  f (fun _ _ => Logic.I) hFU S hS.
have hQEq : Push 1 f hFU S hS = Q.
  rewrite /Q /map_slice_image.
  exact: (@current_flat_lipschitz_pushforward_proof_independent R h2 n 1 1 U Full
    hU hFull f (fun _ _ => Logic.I) hFU S hS hFS).
have [J [hJ hTarget]] := @slice_scalar_derivative_action_on_compact R h2 G hG Q hQ Phi hPhi hDerivative.
have hG0 := @norm_open_local_lipschitz_class_zero R Y Y NY NY hNY hNY Full G hFull hGL.
have [M [hM hGB]] := @norm_class_zero_compact_bounded R Y Y NY NY hNY hNY Full J G
  hJ (subsetT J) hG0.
pose a := Num.min (lower-1) (-M-1).
pose b := Num.max (upper+1) (M+1).
have hAL : a <= lower-1 by rewrite /a ge_min lexx.
have hAM : a <= -M-1 by rewrite /a ge_min lexx orbT.
have hBU : upper+1 <= b by rewrite /b le_max lexx.
have hBM : M+1 <= b by rewrite /b le_max lexx orbT.
have [alpha [hAlpha hDA]] := @slice_scalar_interval_coordinate_test R h2 a b.
have hDA' y : J y -> evY 1%N (de alpha) (G y) = Omega.
  move=> hy; apply: hDA; apply/andP; split.
  - apply: le_lt_trans hAM _.
    have hn := ler_norm (- P (G y)); rewrite normrN in hn.
    have hB := hGB y hy; rewrite euclidean_one_norm_coordinate in hB.
    lra.
  - apply: lt_le_trans _ hBM.
    have hn := ler_norm (P (G y)).
    have hB := hGB y hy; rewrite euclidean_one_norm_coordinate in hB.
    lra.
have hAlpha' y : (lower-1 <= P y <= upper+1)%R -> evY 0%N alpha y = @zero_form R Y R^o (P y).
  move=> /andP [hl hu]; apply: hAlpha; apply/andP; split.
  - exact: le_trans hAL hl.
  - exact: le_trans hu hBU.
pose hB := @flat_current_boundary_supported R h2 n 0%N U hU K S hSK.
pose hB' : Flat 0%N (bd 0%N S) := ex_intro (fun J => FlatK 0%N J (bd 0%N S)) K hB.
have hSource := @slice_scalar_boundary_image_interval_action R h2 n m U hU T hN psi K hTK
  H hH lower upper hRange alpha hAlpha'.
pose hComp := @metric_local_lipschitz_composition R XT YT YT U Full
  f G (fun _ _ => Logic.I) hFU hGL.
have hCompE : hComp = Loc H hH := Prop_irrelevance _ _.
have hCompose := @current_flat_lipschitz_pushforward_composition R h2 n 1 1 1
  U Full Full hU hFull hFull f G (fun _ _ => Logic.I) I hFU hGL S hS.
change (Push 1 H hComp S hS = PushY 1 G hGL (Push 1 f hFU S hS) hImage.1) in hCompose.
rewrite hCompE in hCompose.
have hCompose' : Push 1 H (Loc H hH) S hS = PushY 1 G hGL Q hQ.
  apply: (eq_trans hCompose).
  exact: (@current_flat_lipschitz_pushforward_congruence R h2 1 1 1 Full Full
    hFull hFull G I hGL _ Q hImage.1 hQ hQEq).
rewrite -/Q (hTarget alpha hDA') -hCompose' -current_boundary_evaluation
  (@current_flat_lipschitz_pushforward_boundary R h2 n 1 0%N U Full hU hFull
    H (fun _ _ => Logic.I) (Loc H hH) S hS hB') hSource.
by rewrite mulrA -exprD addnn -mul2n exprM expr2 mulrNN mulr1 expr1n mul1r.
Qed.
End SliceScalarLipschitzIdentity.
