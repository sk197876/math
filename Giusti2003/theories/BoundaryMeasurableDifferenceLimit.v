(** Giusti (2003), section 8.4 and Proposition 10.1.
    The fixed forward and backward tangential quotients preserve
    quadratic-mean convergence, with measurable error fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormMetric
  DifferenceQuotientBasics EuclideanLebesgueDimensions MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellHypotheses RadialHolderExtensionPolar
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit.
From Giusti2003 Require Import BoundaryMeasurableDifferenceMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMeasurableDifferenceLimit.
Variables (R : realType) (n : nat) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation NH := (inner_norm hDot).
Local Notation GH := (inner_norm_real_norm hDot).
Local Notation HT := (inner_metric_space hDot).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (@is_measure_measurable_function R E [the topologicalType of HT]
  mu (partial_function_total (f : E -> HT))).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Hypothesis hSep : is_separable_normed_space GH.
Variables (e : E) (t : R).
Hypothesis hE : normal e = 0.
Local Notation Q f := (difference_quotient_dir f e t).

Lemma giusti_10_3_tangential_difference_sub (f g : E -> V) x :
  Q (fun y => f y-g y) x = Q f x-Q g x.
Proof.
rewrite /difference_quotient_dir -scalerBr !opprB.
rewrite [(f (x+t*:e)-g (x+t*:e)+(_+_))]addrACA.
rewrite [(f (x+t*:e)-f x+(_+_))]addrACA.
by rewrite [(-g (x+t*:e)+ - f x)]addrC.
Qed.

Theorem giusti_10_3_measurable_difference_limit (u : E -> V) (u_j : nat -> E -> V) (a : nat -> R) :
  (forall j, MH (fun x => u_j j x-u x) /\ I (SqH (fun x => u_j j x-u x)) (a j)) ->
  Lim a ->
  exists b : nat -> R,
    (forall j, MH (fun x => Q (u_j j) x-Q u x) /\ I (SqH (fun x => Q (u_j j) x-Q u x)) (b j)) /\
    Lim b.
Proof.
move=> ha hLa.
have step j : exists p, MH (fun x => Q (u_j j) x-Q u x) /\
    I (SqH (fun x => Q (u_j j) x-Q u x)) p /\ 0 <= p <= 8*(t^-1)^+2*a j.
  have [hM [p [hp hP]]] :=
    @giusti_8_1_tangential_measurable_difference_moment R n V dot hDot hSep e t hE
      (fun x => u_j j x-u x) (a j) (ha j).1 (ha j).2.
  have eQ : Q (fun x => u_j j x-u x) = fun x => Q (u_j j) x-Q u x.
    by apply: funext=> x; rewrite giusti_10_3_tangential_difference_sub.
  rewrite eQ in hM.
  have eS : SqH (Q (fun x => u_j j x-u x)) = SqH (fun x => Q (u_j j) x-Q u x).
    by apply: funext=> x; rewrite giusti_10_3_tangential_difference_sub.
  rewrite eS in hp; by exists p.
have [b hb] := choice step.
exists b; split; first by move=> j; exact: (conj (hb j).1 (hb j).2.1).
apply: (@real_integral_error_comparison_limit R _ (fun j => 8*(t^-1)^+2*a j) 0).
- move=> j; have /andP[h0 hB] := (hb j).2.2.
  by rewrite subr0 (ger0_norm h0).
by move: (@real_scalar_order_limit R a 0 (8*(t^-1)^+2) hLa); rewrite mulr0.
Qed.
End BoundaryMeasurableDifferenceLimit.
