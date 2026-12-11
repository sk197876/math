(** Gilbarg and Trudinger (2001), §7.5, (7.22), p. 153.
    A component of the weak derivative family is bounded by the norm
    of the whole family. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  MeasureRestriction TotalScalarLpUP TotalScalarLpNormLaws
  ExtendedPositivePower SymmetricMultiIndices.
From GT2001 Require Import SobolevSpaces.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevComponentNorm.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Variable U : set XT.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (total_scalar_lp_norm mu p%:E).
Local Notation pow t := (extended_positive_power t p).

Lemma gt_7_22_component_norm (D : @sobolev_derivatives R n k) :
  (forall (i : 'I_k.+1) (a : symmetric_indices n i), L (D i a)) ->
  forall (i : 'I_k.+1) (a : symmetric_indices n i), (N (D i a) <= sobolev_norm U p D)%E.
Proof.
move=> hD i a.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hpE : (1 <= p%:E)%E by rewrite lee_fin.
have hN0 : (0 <= N (D i a))%E.
  exact: (@total_scalar_lp_norm_nonnegative R T mu hm p%:E _ hpE (hD i a).2.1).
have hin j : (0 <= \sum_b pow (N (D j b)))%E.
  apply: sume_ge0=> b _; exact: extended_positive_power_nonnegative.
have hInner : (pow (N (D i a)) <= \sum_b pow (N (D i b)))%E.
  rewrite (bigD1 a) //=.
  apply: leeDl.
  apply: sume_ge0=> b _; exact: extended_positive_power_nonnegative.
have hOuter : (\sum_b pow (N (D i b)) <= \sum_(j < k.+1) \sum_b pow (N (D j b)))%E.
  rewrite (bigD1 i) //=.
  apply: leeDl.
  by apply: sume_ge0=> j _; exact: hin.
rewrite /sobolev_norm -{1}(extended_positive_power_root_cancel hN0 hp0).
exact: (extended_positive_power_monotone
  (extended_positive_power_nonnegative _ _) (le_trans hInner hOuter) hpInv).
Qed.
End SobolevComponentNorm.
