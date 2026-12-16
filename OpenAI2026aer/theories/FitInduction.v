(** OpenAI (2026), Lemma 7.1. Existence of the family of minimal fits *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import TypicalCylinder FitInitialMass FitSetup FitConstants
  FitInductive FitStoredFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInduction.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Variable Q : nat.
Variable frame : mk2_8_2_projections T p q.
Hypotheses (mp : (0 < m)%N) (qp : (0 < Q)%N)
  (ou : open U) (var : allard_local_varifold V)
  (stat : @allard_local_total_first_variation R n m U V U = 0%E)
  (chart : @aer_initial_chart R m l U V a Q T p q).


(** Source for [aer_fit_induction]: blueprint ce:fit.
    Choose the number of derivatives before the
    period and all the smallness constants. The
    initial horizontal mass comparison is uniform
    over the centres at the initial scale. *)
Theorem aer_fit_induction h :
  @aer_fit_inductive R m l T p q a U V Q frame h.
Proof.
move=> J six hj.
pose j := ((maxn m J+4)%N).+1.
have large : (J+4 < j)%N by rewrite /j ltnS leq_add2r leq_maxr.
have order : (m+4 <= j)%N.
  apply: leq_trans _ (leqnSn _).
  by rewrite leq_add2r leq_maxl.
have small : (J <= j.-1)%N := leq_trans (leq_maxr _ _) (leq_addr _ _).
have hj0 : (h <= J)%N := leq_trans (leq_trans (leqnSn h) (leqnSn h.+1)) hj.
have high : (h.+4 <= j)%N.
  apply: leq_trans _ (ltnW large).
  have eqn : h.+4 = (h+4)%N by rewrite !addnS addn0.
  by rewrite eqn leq_add2r.
have jk := leq_trans (isT : (3 <= 6)%N) six.
have [Z] := @aer_fit_setup_exists R m l Q j mp order.
have [C [M0 [cp positive choose]]] := @aer_fit_setup_choice R m l Q j Z.
exists j,(((m+2)+(m+2))%N).+1,C,M0; split.
- exact large.
- exact order.
- exact high.
- exact cp.
split; first exact positive.
move=> M size.
have tol := choose M size.
have pos := (andP size).1.
have [s0 [sp test]] := @aer_fit_initial_mass R m l T p q a U V Q mp var chart M pos.
exists s0; split; first exact sp.
move=> r s rs range start.
subst r.
exact (@aer_fit_stored_family R m l T p q a U V Q j J frame Z C M (512*s) s
  pos tol jk qp ou var stat erefl start (andP range).1 small cp h.+2 hj (test s range)).
Qed.
End FitInduction.
