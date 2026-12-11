(** Federer (1969), 4.1.31(1), p.389:
    a current agreeing locally with a
    signed chart has no boundary there
    when that chart's actual boundary stays
    outside. This supporting locality statement
    uses only original compact test derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry CurrentSupportAgreement
  CurrentTestExteriorDerivative FunctionalSupportUP UnsignedCurrentChartGermUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ChartGermBoundarySupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable T : @current_space R h2 n U hU j.+1.

(** Source for [current_chart_germ_boundary_outside]:
    every original test derivative stays in
    its test support, so the same
    germ annihilates all boundary tests near b.
    See Federer 4.1.31(1), p. 389. *)
Theorem current_chart_germ_boundary_outside (b : X) :
  @is_signed_unsigned_current_chart_germ R h2 n j U hU T b ->
  ~@current_support R h2 n U hU j (@current_boundary R h2 n j U hU T) b.
Proof.
move=> [W [hW [hWb [hWU [s [P [hSign [hChart [hAgree hAway]]]]]]]]] hPoint.
apply: hPoint.2; exists W; split; last exact: hWb.
split; first exact: hW.
move=> phi hPhi.
rewrite current_boundary_evaluation.
have hDerivative : @current_test_support R h2 n j.+1 U hU
    (@current_test_exterior_derivative R h2 n j U hU phi) `<=` W.
  move=> x hx; exact: (@hPhi x (@current_test_exterior_support_subset R h2 n j U hU phi x hx)).
rewrite (hAgree _ hDerivative) -current_boundary_evaluation.
have hZero : @current_value R h2 n U hU j
    (@current_boundary R h2 n j U hU P) phi=0.
  apply: current_test_disjoint_support_zero=> x hx hTest.
  exact: (@hAway x (@hPhi x hTest) hx).
by rewrite hZero mulr0.
Qed.

(** Source for [current_chart_germs_boundary_support]:
    common local chart germs give the
    original boundary-support clause. No global
    mass, normality, properness or chosen
    representation is an input to this locality step.
    See Federer 4.1.31(1), p. 389. *)
Theorem current_chart_germs_boundary_support (B : set X) :
  (forall b,B b -> @is_signed_unsigned_current_chart_germ R h2 n j U hU T b) ->
  @current_support R h2 n U hU j (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Proof.
move=> hGerms x hx; split; first exact: hx.1.
move=> hBx; exact: (@current_chart_germ_boundary_outside x (@hGerms x hBx) hx).
Qed.
End ChartGermBoundarySupport.
