(** Giusti (2003), section 8.5 and Theorem 10.3. The physical
    neighbourhood in a rotated chart is open, measurable and has
    the same volume as its image under the rotation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  EuclideanRectangularAdjoint OrthogonalMaps InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  EuclideanLebesgueDimensions EuclideanLebesgueLinear MeasureUP MeasureRestriction MeasurePushforward
  PushforwardMeasurabilityTransfer.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalPatchGeometry.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Local Notation q := (hom_as_linear Q : T -> T).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation P := (q @^-1` U).

Theorem giusti_10_3_orthogonal_preimage_patch :
  (forall x, P x -> norm_domain_interior NX P x) /\ measure_measurable Leb P /\
  q @` P = U /\ Leb P=Leb U.
Proof.
have hN z : NX (Q z)=NX z := @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ z.
split.
- move=> x hx.
  have [d [hd hB]] := @hU (Q x) hx.
  exists d; split=> // z hz.
  change (U (Q (x+z))).
  rewrite (linearD (hom_as_linear Q)).
  exact: (hB (Q z) ltac:(by rewrite hN)).
have hPush : measure_pushforward q Leb = Leb.
  apply: funext=> S; exact: (@euclidean_orthogonal_pushforward R m (hom_as_linear Q) hQ S).
have hInj := @orthogonal_map_injective R X X dot dot hX hX (hom_as_linear Q) hQ.
split.
- apply: (@measure_pushforward_preimage_measurable R T T q Leb U hInj).
  by rewrite hPush.
split; last exact: (@euclidean_orthogonal_pushforward R m (hom_as_linear Q) hQ U).
apply/seteqP; split=> x.
- by move=> [y hy <-]; exact: hy.
move=> hx; exists (inv x); last exact: (@euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ x).
change (U (Q (inv x))).
by rewrite (@euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ).
Qed.
End BoundaryOrthogonalPatchGeometry.
