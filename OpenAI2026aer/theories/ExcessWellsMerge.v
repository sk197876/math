(** OpenAI (2026), Lemma 5.3 and Proposition 5.4.
    Comparison of the moments when two wells merge. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.

From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessWells.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWellsMerge.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Notation mix := (@aer_excess_mix R).
Variable s : R.
Local Notation M := (@aer_excess_moment R n s).
Variable W : seq E.
Hypotheses (sp : 0 < s) (uq : uniq W).

(** Source for [aer_excess_moment_transport]: blueprint
    ex:new-multipliers and eq:ex:merge-rule.
    The two configurations may be compared at different
    heights. Only one direction of matching is needed. *)
Theorem aer_excess_moment_transport (V : seq E) x y g :
    uniq V ->
    (forall b, b \in W -> exists c, c \in V /\ N (y-c-(x-b)) <= g) ->
    M V y <= 2*((size W).+1%:R*M W x+g^+2).
Proof.
move=> distinct match0.
have [first next] := @aer_excess_well_upper R n s sp V y distinct.
pose r := M V y/2-g^+2.
have bound : r <= s^+2 by rewrite /r; have := sqr_ge0 s; have := sqr_ge0 g; lra.
have low b (wb : b \in W) : r <= N (x-b)^+2.
  have [c [vc le]] := match0 b wb.
  have tri := inner_norm_triangle hB (y-c-(x-b)) (x-b).
  rewrite subrK in tri.
  have len := le_trans tri (lerD le (lexx _)).
  have sq := lerXn2r 2 (inner_norm_nonnegative hB _)
    (le_trans (inner_norm_nonnegative hB _) len) len.
  have hi := le_trans (next c vc) sq.
  by rewrite /r; have := sqr_ge0 (g-N (x-b)); nra.
by have := @aer_excess_well_lower R n s sp W x r uq bound low; rewrite /r; lra.
Qed.

(** Source for [aer_excess_moment_merge]: blueprint eq:ex:merge-rule.
    Every old well has a retained well within the gap. *)
Theorem aer_excess_moment_merge (V : seq E) x g :
    uniq V -> (forall b, b \in W -> exists c, c \in V /\ N (b-c) <= g) ->
    M V x <= 2*((size W).+1%:R*M W x+g^+2).
Proof.
move=> distinct close; apply: (@aer_excess_moment_transport V x x g distinct).
move=> b wb; have [c [vc near]] := close b wb.
by exists c; split=> //; rewrite opprD addrACA subrr add0r opprK addrC.
Qed.

(** Source for [aer_excess_moment_change]: blueprint
    ex:initialization and eq:ex:rough-height. *)
Theorem aer_excess_moment_change x y :
    M W y <= 2*((size W).+1%:R*M W x+N (y-x)^+2).
Proof.
apply: (@aer_excess_moment_transport W x y (N (y-x)) uq)=> b wb.
by exists b; split=> //; rewrite opprD addrACA subrr addr0.
Qed.

(** Source for [aer_excess_moment_close]: blueprint eq:ex:rough-height.
    A small value of the moment identifies a nearby well
    before the clipping radius is reached. *)
Theorem aer_excess_moment_close x r :
    (size W).+1%:R*M W x < r^+2 -> r^+2 <= s^+2 -> 0 <= r ->
    exists b, b \in W /\ N (x-b) < r.
Proof.
move=> small low rn.
case: (pselect (exists b, b \in W /\ N (x-b) < r))=> // none.
have far b (wb : b \in W) : r^+2 <= N (x-b)^+2.
  apply: (lerXn2r 2 rn (inner_norm_nonnegative hB _)).
  by rewrite leNgt; apply/negP=> near; apply: none; exists b.
have bad := @aer_excess_well_lower R n s sp W x (r^+2) uq low far.
by rewrite ltNge bad in small.
Qed.
End ExcessWellsMerge.
