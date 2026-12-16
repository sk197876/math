(** Calderón–Zygmund (1952), Chapter I. Uniform control of the
    derivative on each compact ball before dilation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import TensorUP Hom RealNormUP HilbertFormCompactness
  NormDifferentialUP NormDifferentialConvexBound NormConvexHullDiameter.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialSubtraction ProductInnerDifferential.
From Federer Require Import CompactFiniteCover EuclideanClosedBallCompact
  NormClassOneUP NormRegularity NormDifferentialLocalAgreement.
From CalderonZygmund1952 Require Import KernelOscillation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactDerivative.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Variable k : V -> R.
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).

(** Source for [cz_compact_derivative]: blueprint lem:cancel,
    before eq:cancel:segment. Use continuity of the derivative
    in the operator norm and a finite covering of the ball. *)
Theorem cz_compact_derivative (s : R) :
  norm_class hN hR (fun _ => True) k 1%N ->
  exists C, 0 <= C /\ forall x : V, N x <= s ->
    exists L : Hom V R^o, diff k x L /\ forall v, `|L v| <= C*N v.
Proof.
move=> smooth.
have [D cd] := (@norm_class_firstP R V R^o N abs hN hR (fun _ => True) k).1 smooth.
have d x := @norm_class_one_differential R V R^o N abs _ _ _ cd x I.
have [M hm] := choice (fun x => norm_differential_bounded (d x)).
have [r hr] := choice (fun x => @norm_class_one_continuity R V R^o N abs _ _ _ cd x I 1 (@ltr01 R)).
pose U (x : X) := [set y : X | mdist x y < r x].
pose K := B 0 s.
have cov : K `<=` \bigcup_(x in K) U x.
  move=> x kx; exists x=> //; by rewrite /U /= mdistxx; exact: (hr x).1.
have [F _ cover] := @compact_open_finite_cover X X K U K
  (@euclidean_closed_metric_ball_compact R m 0 s)
  (fun x _ => metric_open_ball_open x (r x)) cov.
pose S := \sum_(i : F) M (val i).
have nn : 0 <= S by apply: sumr_ge0=> i _; exact: (hm _).1.
have term (i : F) : M (val i) <= S.
  rewrite /S (bigD1 i) //= lerDl.
  by apply: sumr_ge0=> j _; exact: (hm _).1.
exists (1+S); split; first exact (addr_ge0 ler01 nn).
move=> x xs; exists (D x); split=> // v.
have kx : K x.
  by rewrite /K /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
have [y fy near] := cover x kx.
have small : N (x-y) < r y by move: near; rewrite /U /= metric_sym inner_metric_distanceE.
have err := (hr y).2 (x-y) I small v.
rewrite [y+_]addrC subrK in err.
have le : M y <= S := term (Sub y fy : F).
have eq : D x v = (D x-D y) v + D y v by rewrite -hom_addE subrK.
rewrite eq mulrDl; apply: (le_trans (ler_normD _ _)).
exact (lerD err (le_trans ((hm y).2 v) (ler_wpM2r (inner_norm_nonnegative hB v) le))).
Qed.

End CompactDerivative.
