(** MK2, Lemma 7.6. The scaled Hölder norm of the
    Hilbert gradient is independent of its two metric wrappers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  HolderConstant HolderConstantCalculus HoStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScaledGradientMetric.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation TH := (inner_metric_space hH).
Local Notation TN := (real_norm_metric_space GH).

Lemma mk2_7_6_scaled_gradient_hilbert_metric_agreement (f : X -> H) (K : set T) (r alpha : R) :
  @ho_scaled_norm R T TH NH f K r alpha = @ho_scaled_norm R T TN NH f K r alpha.
Proof.
have h : @holder_constant R T TH K f alpha = @holder_constant R T TN K f alpha.
  apply/eqP; rewrite eq_le; apply/andP; split.
  - apply: (@holder_constant_compare R T TH T TN K f K f alpha).
    move=> c [hc hb]; split; first exact hc.
    exact hb.
  - apply: (@holder_constant_compare R T TN T TH K f K f alpha).
    move=> c [hc hb]; split; first exact hc.
    exact hb.
by rewrite /ho_scaled_norm h.
Qed.
End ScaledGradientMetric.
