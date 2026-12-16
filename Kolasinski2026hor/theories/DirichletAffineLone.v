(** MK2, Lemma 6.11, p. 18. The L1 norm and the signed
    integrals on the two balls transform by the volume factor. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormTopologyAdapters InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  RestrictedIntegralIdentity SummableRealFunctionUP TotalLoneSummability TotalScalarLpUP TotalScalarPairing
  TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DirichletAffineVolumeTransport.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineLone.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@mk2_6_11_ball_coordinate R m a r).
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-a)<r].
Local Notation c := ((r^+m)^-1).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W := (total_scalar_lp (mu W) 1%:E).
Local Notation N W := (finite_total_scalar_lp_norm (mu W) 1%:E).
Local Notation I W g b := (is_measure_integral (mu W) (real_total_integrand g) b%:E).

Lemma mk2_6_11_ball_coordinate_restricted_integral (g : E -> R) b :
  I U g b -> I B (fun x => g (f x)) (c*b).
Proof.
move=> hI.
have hEq : B=[set x : E | NX (x-(0:E))<1].
  by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
have hBM : measure_measurable Leb B by rewrite hEq; exact: (@gt_ball_lebesgue_measurable R m (0:E) 1).
have hUM := @gt_ball_lebesgue_measurable R m a r.
have hU0 := (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).1 hI.
apply: (@restricted_integral_zero_extension_iff R E Leb hLeb B _ _ hBM).2.
exact: (@mk2_6_11_ball_coordinate_integral R m a r hr g b hU0).
Qed.

Theorem mk2_6_11_lone_ball_coordinate (g : E -> R) :
  L U g -> L B (fun x => g (f x)) /\ N B (fun x => g (f x)) = c*N U g.
Proof.
move=> hg.
have [b hI] := @total_lone_summable_real R E (mu U) (hm U) g hg.
have hPull := @mk2_6_11_ball_coordinate_restricted_integral g b hI.
have hL := @summable_real_total_lone R E (mu B) (hm B) (fun x => g (f x)) (ex_intro (fun t : R => I B (fun x => g (f x)) t) (c*b) hPull).
split=> //.
have hAbs := @total_scalar_lone_absolute_integral R E (mu U) (hm U) g hg.
have hAbs0 := @mk2_6_11_ball_coordinate_restricted_integral (fun x => `|g x|) (N U g) hAbs.
have hAbs1 := @total_scalar_lone_absolute_integral R E (mu B) (hm B) (fun x => g (f x)) hL.
exact: (EFin_inj (measure_integral_unique hAbs1 hAbs0)).
Qed.
End DirichletAffineLone.
