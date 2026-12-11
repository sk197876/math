(** Federer (1969), 4.5.6, p. 479. The characteristic limit of
    bounded ball cuts has the same boundary as the weak limit of
    the blown-up boundaries inside the open ball. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  RealMetricBackground NormSequenceLimitUnique CurrentSpaces CurrentDomain
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentSupportAgreement
  CurrentIntegrationCriterion CurrentEvaluation CurrentWeakSequenceLimit
  CurrentWeakLimitOperations CurrentMassWeakConvergence CurrentMassSealed
  CurrentSliceFlatLength CurrentSlicesUP BoundaryRectifiabilityBallSlice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenBallCutWeakLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n F hF k).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation rep := (@is_integration_representable_current R h2 n j.+1 F hF).
Local Notation M := (@CurrentMass.value R h2 n j.+1 F hF).
Local Notation spt k := (@current_support R h2 n F hF k).
Local Notation sptest k := (@current_test_support R h2 n k F hF).
Local Notation value k := (@current_value R h2 n F hF k).
Variable (a : X) (r : R).
Local Notation u := (@ball_distance R n a).
Local Notation W := ([set x : XT | u x < r]).
Local Notation cut T hT := (@ball_restriction R h2 n j.+1 T hT a r).

(** Source for [gauss_green_ball_cut_interior_open]:
    The open ball is the testing region on which the cut and
    uncut boundaries agree in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_ball_cut_interior_open : open W.
Proof.
rewrite openE=> x hx.
apply: (@norm_domain_interior_neighbourhood R X NX _ W x).1.
exact (@norm_open_ball_domain_interior R X NX
  (inner_norm_real_norm (@euclidean_inner_productP R n)) a r x hx).
Qed.

(** Source for [gauss_green_ball_cut_boundary_agreement]: the
    closed-ball cut introduces no change in testing the boundary
    inside the ball, in the proof of 4.5.6, p. 479. *)
Lemma gauss_green_ball_cut_boundary_agreement (T : C j.+1) (hT : rep T) phi :
  sptest j phi `<=` W -> value j (Bd (cut T hT)) phi = value j (Bd T) phi.
Proof.
move=> hPhi.
have hSupp : spt j.+1 (T - cut T hT) `<=` F `&` ~` W.
  apply: (@current_support_difference_agreement R h2 n j.+1 F hF
    T (cut T hT) W gauss_green_ball_cut_interior_open).
  move=> psi hPsi; symmetry.
  rewrite /ball_restriction current_measurable_restriction_test_inside //.
  by move=> x hx; exact: ltW (hPsi (set_val x) hx).
have hBd : spt j (Bd T - Bd (cut T hT)) `<=` F `&` ~` W.
  rewrite -linearB.
  exact: subset_trans (@current_boundary_support_subset R h2 n j F hF
    (T - cut T hT)) hSupp.
have e := @current_test_disjoint_support_zero R h2 n j F hF
  (Bd T - Bd (cut T hT)) phi (fun x hx hp => (hBd x hx).2 (hPhi x hp)).
by move/eqP: e; rewrite linearB subr_eq0=> /eqP <-.
Qed.

(** Source for [gauss_green_ball_cut_weak_limit_boundary]: mass
    convergence from 4.2.17 and weak convergence from 4.3.17
    identify the boundary of the top limit locally, as used in
    Federer 4.5.6, p. 479. *)
Theorem gauss_green_ball_cut_weak_limit_boundary
    (T : nat -> C j.+1) (hT : forall i, rep (T i)) (G : C j.+1) (P : C j) :
  (forall e : R, 0 < e -> exists k, forall i, (k <= i)%N ->
    (M (cut (T i) (hT i) - G) < e%:E)%E) ->
  @is_current_weak_sequence_limit R h2 n j F hF (fun i => Bd (T i)) P ->
  spt j (Bd G - P) `<=` ~` W.
Proof.
move=> hMass hLimit.
have hWeak : @is_current_weak_sequence_limit R h2 n j.+1 F hF
    (fun i => cut (T i) (hT i)) G.
  apply: current_mass_convergence_is_weak=> e he.
  have [k hk] := hMass e he; exists k=> i hi.
  rewrite -opprB current_mass_negate; exact: hk i hi.
have hBd := @current_weak_limit_boundary R h2 n j F hF
  (fun i => cut (T i) (hT i)) G hWeak.
apply: subset_trans (@current_support_difference_agreement R h2 n j F hF
  (Bd G) P W gauss_green_ball_cut_interior_open _) (fun x hx => hx.2).
move=> phi hPhi.
have hLocal e : 0 < e -> exists k, forall i, (k <= i)%N ->
    `|value j (Bd (T i)) phi - value j (Bd G) phi| < e.
  move=> he; have [k hk] := hBd phi e he.
  exists k=> i hi.
  rewrite -(@gauss_green_ball_cut_boundary_agreement (T i) (hT i) phi hPhi).
  exact: hk i hi.
exact: (@norm_sequence_limit_unique R R^o (fun t : R^o => `|t|)
  (@scalar_absolute_value_norm R) (fun i => value j (Bd (T i)) phi)
  (value j (Bd G) phi) (value j P phi) hLocal (hLimit phi)).
Qed.
End GaussGreenBallCutWeakLimit.
