(** OpenAI (2026), Lemmas 2.5 and 2.7. Metric and volume
    bounds on every subball from bounds on a single chart.
    See blueprint st:scaling and eq:st:chart-bound. *)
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
From OpenAI2026aer Require Import BaseDilation DilationBall DilationJacobian
  CoordinateTest ScalarMetric.
From Federer Require Import NormDifferentialDirectional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationMetric.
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
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (A : set Y) (M : T -> H) (Z : set Y) (r A0 L0 : R).
Local Notation J := (fun x => Jac (M x)).
Local Notation J0 := (fun x => (s^+m)^-1 * Jac (s*:M (F x))).
Local Notation L := (fun x => s*:M (F x)).
Local Notation A1 := (F @^-1` A).

(** Source for [aer_base_metric_bounds]: blueprint
    eq:st:scaled-volume and eq:st:chart-bound. The factor r
    in the last two estimates is the largest working radius. *)
Record aer_base_metric_bounds : Prop := {
  aer_base_volume : forall x, Z x -> A0^-1 <= J x <= A0;
  aer_base_lower : forall x, Z x -> forall v, NT v <= L0 * N (M x v);
  aer_base_upper : forall x, Z x -> forall i, N (M x (e i)) <= L0;
  aer_base_second : forall x, Z x -> forall D,
    has_norm_differential NT ON A M x D ->
    forall v i, r*N (D v (e i)) <= L0*NT v;
  aer_base_first_volume : forall x, Z x -> forall D,
    has_norm_differential NT abs A J x D ->
    forall v, r * `|D v| <= L0*NT v
}.

Hypotheses (bounds : aer_base_metric_bounds) (sub : B a (4*s) `<=` Z)
  (za : Z `<=` A) (sr : s <= r).

(** Source for [aer_dilation_outer]: blueprint st:scaling.
    The estimates on Z apply at all evaluation points. *)
Lemma aer_dilation_outer x : NT x < 4 -> Z (F x).
Proof. by move=> nx; apply: sub; exact ((aer_dilation_open a sp _ _).2 nx). Qed.

(** Source for [aer_dilation_volume_bounds]: blueprint
    eq:st:scaled-volume. Both volume bounds are unchanged. *)
Lemma aer_dilation_volume_bounds x : NT x < 4 -> A0^-1 <= J0 x <= A0.
Proof.
move=> nx; rewrite (aer_dilation_density a sp M).
exact (aer_base_volume bounds (aer_dilation_outer nx)).
Qed.

Hypotheses (cm : norm_class GT GO A M 1%N) (cj : norm_class GT GA A J 1%N).

(** Source for [aer_dilation_metric]: blueprint lt:scalar and
    eq:st:chart-bound. Use the same constant on each of the
    four estimates at all working radii at most r. *)
Theorem aer_dilation_metric :
  aer_scalar_chart_bounds A1 L (s^+m)^-1 s L0.
Proof.
have eq := ger0_norm (ltW sp).
have [DM dM] := (@norm_class_firstP R T H NT ON GT GO A M).1 cm.
have [DJ dJ] := (@norm_class_firstP R T R^o NT abs GT GA A J).1 cj.
constructor=> x hx; have zx := aer_dilation_outer hx.
- move=> v.
  rewrite hom_scaleE (real_seminorm_scale GN.1) eq [L0*_]mulrCA (ler_pM2l sp).
  exact (aer_base_lower bounds zx v).
- move=> i; rewrite hom_scaleE (real_seminorm_scale GN.1) eq (ler_pM2l sp).
  exact (aer_base_upper bounds zx i).
- move=> D diff v i.
  have d0 := norm_class_one_differential dM (@za _ zx).
  have d1 := aer_dilation_second_differential d0.
  rewrite (norm_differential_unique GT GO diff d1) !hom_scaleE.
  rewrite !(real_seminorm_scale GN.1) eq -[s*L0*_]mulrA (ler_pM2l sp).
  apply: (le_trans (ler_wpM2r (inner_norm_nonnegative _ _) sr)).
  exact (aer_base_second bounds zx d0 v i).
move=> D diff v.
have d0 := norm_class_one_differential dJ (@za _ zx).
have d1 := aer_dilation_density_differential sp d0.
rewrite (norm_differential_unique GT GA diff d1) hom_scaleE /= normrM eq.
apply: (le_trans (ler_wpM2r (normr_ge0 _) sr)).
exact (aer_base_first_volume bounds zx d0 v).
Qed.
End DilationMetric.
