(** Federer (1969), 5.2.6, p. 541. Apply 5.2.2 to
    each regularized coordinate word. The compact
    uniform limits of the fields and their first
    derivatives form a single smooth family. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormDifferentialUP NormRegularity RealMetricBackground Distributions
  MeasureRestriction PartialFunctionBasic HolderConstant EllipticL2 EllipticScalarGradient
  EllipticDistributionLimitUP EllipticScalarWeakLimit EllipticCoordinateLimitClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarWordWeakLimit.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation H := (inner_metric_space hH).
Local Notation S := (real_line_metric R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation grad u := (fun x : T => (elliptic_scalar_gradient U u x : H)).
Local Notation nu := (measure_restrict mu U).
Variables (f : nat -> seq 'I_m -> X -> R^o) (A : seq 'I_m -> DD).

(** Source for [elliptic_scalar_words_of_weak_limits]:
    the use of 5.2.2 in the last paragraph of Federer
    5.2.6, p. 541. Each coordinate field has its own
    finite constants. Passing to full-sequence limits
    preserves the compatibility of the derivatives. *)
Theorem elliptic_scalar_words_of_weak_limits :
  (forall n s, norm_class GX GS U (f n s) 1%N) ->
  (forall n s x, U x -> forall i, grad (f n s) x (@coordinate_basis R m i)=f n (i::s) x) ->
  (forall s, exists beta, forall n,
    @is_holder_bound R T H U (grad (f n s)) 1 beta) ->
  (forall s, exists gamma, forall n,
    (elliptic_l2_norm nu (partial_function_total (grad (f n s))) <= gamma%:E)%E) ->
  (forall s, @is_elliptic_scalar_distribution_limit R m U hU (A s) (fun n => f n s)) ->
  exists g : seq 'I_m -> X -> R^o,
    (forall s, norm_class_all_orders GX GS U (g s)) /\
    (forall s, @is_elliptic_scalar_distribution_density R m U hU (A s) (g s)) /\
    (forall s, @elliptic_compact_uniform_limit_on R T S U (fun n => f n s) (g s)) /\
    forall s, @elliptic_compact_uniform_limit_on R T H U (fun n => grad (f n s)) (grad (g s)).
Proof.
move=> hF hNext hHolder hNorm hLimit.
have hChoose s : exists g : X -> R^o,
    norm_class GX GS U g 1%N /\
    @is_elliptic_scalar_distribution_density R m U hU (A s) g /\
    @elliptic_compact_uniform_limit_on R T S U (fun n => f n s) g /\
    @elliptic_compact_uniform_limit_on R T H U (fun n => grad (f n s)) (grad g).
  have [beta hb] := hHolder s.
  have [gamma hgamma] := hNorm s.
  have [g [hg [hRep [_ [_ [hUniform hDifferential]]]]]] :=
    @federer_5_2_2 R m U hU (A s) (fun n => f n s) 1 beta gamma ltr01 (lexx (1 : R))
      (fun n => hF n s) hb hgamma (hLimit s).
  by exists g; split=> //; split=> //.
have [g hg] := choice hChoose.
exists g; split.
- exact: (@elliptic_coordinate_regularized_limits_smooth R m U f g hU
    (fun s => (hg s).1) (fun s => (hg s).2.2.1) (fun s => (hg s).2.2.2) hNext).
- by split; [exact: (fun s => (hg s).2.1)|split; [exact: (fun s => (hg s).2.2.1)|exact: (fun s => (hg s).2.2.2)]].
Qed.
End ScalarWordWeakLimit.
