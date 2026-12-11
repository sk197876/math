(** Giusti (2003), section 10.2, equations (10.25) and (10.39).
    Subtracting the normal affine or quadratic polynomial shifts
    the relevant differential by a constant and leaves its centred
    square moment unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCentredMomentShift.
Variables (R : realType) (E : choiceType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypotheses (hMass : 0 < mass) (hMu : mu setT=mass%:E).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_10_9_centred_square_after_constant_shift (f : E -> R) (a c b : R) :
  I f a -> I (fun x => (f x-a/mass)^+2) b ->
  I (fun x => f x-c) (a-c*mass) /\
  I (fun x => ((f x-c)-(a-c*mass)/mass)^+2) b.
Proof.
move=> hF hOsc.
have hC := @finite_measure_constant_integral R E mu hm mass c hMu.
have hC0 : I (fun _ => c) (c*mass).
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  by rewrite real_total_integrand_graph.
split; first exact: (@real_total_integral_subtract R E mu hm _ _ _ _ hF hC0).
have e : (fun x => ((f x-c)-(a-c*mass)/mass)^+2) = fun x => (f x-a/mass)^+2.
  apply: funext=> x.
  have eC : c*mass*mass^-1=c by rewrite -mulrA mulfV ?gt_eqF // mulr1.
  rewrite mulrBl eC.
  congr (_^+2); ring.
by rewrite e.
Qed.
End BoundaryCentredMomentShift.
