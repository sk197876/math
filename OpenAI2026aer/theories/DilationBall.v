(** OpenAI (2026), Lemma 2.7. Balls in the original and
    rescaled chart. See blueprint st:scaling and lt:config. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLinearJacobian FiniteCoordinates
  HilbertFormCompactness EuclideanHomOperator InnerNormInequalities.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import BaseDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationBall.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation T := (R_n R m).
Local Notation E := (R_n R n).
Local Notation H := (Hom T E).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation e := (@coordinate_basis R m).
Variables (a : T) (s : R).
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Hypothesis sp : 0 < s.
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Local Notation ball r := [set x : Y | NT x < r].
Local Notation closed := (C (0:T) 4).

(** Source for [aer_dilation_distance]: blueprint st:scaling.
    The parameter of the centre is a. *)
Lemma aer_dilation_distance x :
  @mdist R Y a (F x) = s * NT x.
Proof.
by rewrite metric_sym inner_metric_distanceE /F /aer_base_dilation
  addrK (real_seminorm_scale GT.1) (ger0_norm (ltW sp)).
Qed.

(** Source for [aer_dilation_open]: blueprint lt:config.
    Express the parameter balls in the same chart. *)
Lemma aer_dilation_open (x : T) (r : R) :
  B a (r*s) (F x) <-> NT x < r.
Proof.
by rewrite /metric_open_ball /= aer_dilation_distance [s*_]mulrC (ltr_pM2r sp).
Qed.

(** Source for [aer_dilation_open_image]: blueprint lt:config.
    The inner and outer patches are images of balls of
    radii one and four in the new coordinates. *)
Theorem aer_dilation_open_image (psi : T -> E) (r : R) :
  psi @` (B a (r*s)) = (fun x => psi (F x)) @` (ball r).
Proof.
apply/seteqP; split=> _ [x ux <-].
- exists (G x); last by rewrite (aer_base_inverseK a sp).
  apply/(aer_dilation_open _ _).1; by rewrite (aer_base_inverseK a sp).
by exists (F x)=> //; exact ((aer_dilation_open _ _).2 ux).
Qed.

(** Source for [aer_dilation_closed]: blueprint lt:config.
    The compact parameter set of the smaller chart may
    always be taken to be the closed ball of radius four. *)
Theorem aer_dilation_closed (A : set Y) :
  C a (4*s) `<=` A ->
  [ /\ compact closed, closed `<=` F @^-1` A & ball 4 `<=` closed ].
Proof.
move=> sub.
have eq x : @mdist R Y (0:T) x = NT x by rewrite metric_sym inner_metric_distanceE subr0.
split; first exact (@euclidean_closed_metric_ball_compact R m 0 4).
- move=> x hx; apply: sub.
  rewrite /metric_closed_ball /= aer_dilation_distance [s*_]mulrC (ler_pM2r sp).
  by move: hx; rewrite /metric_closed_ball /= eq.
by move=> x hx; rewrite /metric_closed_ball /= eq; exact (ltW hx).
Qed.
End DilationBall.
