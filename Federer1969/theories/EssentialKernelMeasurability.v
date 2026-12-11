(** Federer (1969), 5.2.7, p. 542: a kernel continuous off the
    origin has a measurable total representative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP NormMetric NormClassOneUP NormClassZeroTopology RealMetricBackground
  MeasureUP MeasureAlmostBasic MeasureFiniteClosure MeasurableFunctionUP PartialFunctionBasic PartialFunctionPreimages
  TopologicalBorel EuclideanLebesgueDimensions EuclideanDistributionMeasureContext.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [essential_kernel_measurable]: Federer 5.2.7, p. 542.
    The actual smooth kernel is measurable for the norm topology. The
    inverse image of an open set differs from an open set by at most
    the origin, so any value assigned at the origin is allowed. *)
Theorem essential_kernel_measurable (R : realType) m (V : lmodType R)
    (NV : V -> R) (hNV : is_real_norm NV) (K : R_n R m -> V) :
  norm_class_zero (inner_norm (@euclidean_inner_productP R m)) NV
    (fun x=>is_true (x!=0)) K ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun x=>(K x : real_norm_metric_space hNV))).
Proof.
move=>hK.
pose X:=R_n R m.
pose N:=inner_norm (@euclidean_inner_productP R m).
pose hN:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose M:=real_norm_metric_space hN.
pose Y:=real_norm_metric_space hNV.
pose A:set M:=[set x|x!=0].
pose mu:=@euclidean_lebesgue_measure R m.
have hmu:=euclidean_lebesgue_is_measure R m.
have hA:@open M A := @norm_class_zero_domain_open R X V N NV hN A K hK.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hmu.
- move=>U hU.
  rewrite partial_function_total_preimage.
  pose S : set M := [set x| A x /\ U (K x)].
  have hS : @open M S.
    rewrite openE=>x [hx hKx].
    have hNearA : nbhs x A by move:hA; rewrite openE; exact: (fun h=>h x hx).
    have hNearKx : nbhs (K x : Y) U by move:hU; rewrite openE; exact: (fun h=>h (K x) hKx).
    have hCont := @norm_class_zero_continuous_at R X V N NV hN hNV A K x hK hx.
    have hNear : nbhs x [set y : M | U (K y)] := hCont U hNearKx.
    exact: filterI hNearA hNear.
  have hSMeas := @euclidean_distribution_measure_open R m S hS.
  case: (pselect (U (K 0)))=>hAtZero.
  + have hEq : [set x : M | U (K x)] = S `|` [set (0:M)].
      apply/seteqP;split=>x.
      - move=>hx;case: (eqVneq x 0)=>hX;
          [by right |left; exact: conj hX hx].
      - move=>[[_ hx]| ->]; assumption.
    change (measure_measurable mu [set x:M|U (K x)]).
    rewrite hEq.
    apply: (@measure_measurable_union R X mu hmu _ _ hSMeas).
    apply: (@euclidean_distribution_measure_borel R m).
    apply: closed_borel_set.
    exact: compact_closed (@metric_hausdorff R M) (@compact_set1 M 0).
  + have hEq : [set x:M|U (K x)] = S.
      apply/seteqP;split=>x.
      - move=>hx; split=>//; apply/eqP=>he.
        by move:hx; rewrite he.
      - by move=>[_ hx].
    change (measure_measurable mu [set x:M|U (K x)]).
    by rewrite hEq.
Qed.
