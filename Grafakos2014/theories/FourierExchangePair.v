(** Grafakos (2014), Theorem 2.2.14(1), p. 112.
    Fubini gives equality of the integrals of f times the
    transform of g and g times the transform of f, component by
    component with the negative sign in the sine convention. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions RealMetricBackground BorelFunctionUP
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  CircularTrigonometrySealed CircularTrigonometryUP RealTrigonometryUP.
From Grafakos2014 Require Import FourierPhase FourierDerivative FourierSummability.
From Grafakos2014 Require Import FourierExchange FourierJointKernel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierExchangePair.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation transform := (@grafakos_fourier_real_function R n).
Local Notation cos := (@grafakos_fourier_cos R n).
Local Notation sin := (@grafakos_fourier_sin R n).
Local Notation angle := (@grafakos_fourier_angle R n).

Theorem grafakos_2_2_14_real_exchange (f g : T -> M) a b :
  is_borel_function f -> is_borel_function g ->
  summable_real_functions Leb f -> summable_real_functions Leb g ->
  Int (fun x => `|f x|) a -> Int (fun x => `|g x|) b ->
  exists c d : R,
    Int (fun x => f x*(transform g x).1) c /\
    Int (fun x => g x*(transform f x).1) c /\
    Int (fun x => f x*(transform g x).2) d /\
    Int (fun x => g x*(transform f x).2) d.
Proof.
move=> hf hg hfI hgI ha hb.
pose hTrig := circular_trig_basic (@CircularTrigonometry.laws R).
have hF := @grafakos_fourier_lone_integrable R n f a hfI ha.
have hG := @grafakos_fourier_lone_integrable R n g b hgI hb.
have hCosF y : Int (fun x => cos y x*f x) (transform f y).1 := (hF y).1.
have hCosG x : Int (fun y => cos y x*g y) (transform g x).1.
  have e : (fun y : T => cos y x*g y) = fun y : T => cos x y*g y.
    by apply: funext=> y; rewrite /grafakos_fourier_cos grafakos_fourier_angle_symmetric.
  by rewrite e; exact: (hG x).1.
have hSinF y : Int (fun x => sin y x*f x) (-(transform f y).2) := (hF y).2.1.
have hSinG x : Int (fun y => sin y x*g y) (-(transform g x).2).
  have e : (fun y : T => sin y x*g y) = fun y : T => sin x y*g y.
    by apply: funext=> y; rewrite /grafakos_fourier_sin grafakos_fourier_angle_symmetric.
  by rewrite e; exact: (hG x).2.1.
have [c [hc1 hc2]] := @grafakos_2_2_14_kernel_exchange R n f g (fun p => cos p.2 p.1)
  a b (fun y => (transform f y).1) (fun x => (transform g x).1)
  hf hg (@grafakos_fourier_joint_cos_borel R n)
  (fun p => real_cosine_bound hTrig (angle p.2 p.1)) ha hb hCosF hCosG.
have [d [hd1 hd2]] := @grafakos_2_2_14_kernel_exchange R n f g (fun p => sin p.2 p.1)
  a b (fun y => -(transform f y).2) (fun x => -(transform g x).2)
  hf hg (@grafakos_fourier_joint_sin_borel R n)
  (fun p => real_sine_bound hTrig (angle p.2 p.1)) ha hb hSinF hSinG.
exists c,(-d); split=> //; split=> //.
have change_sign (u v : T -> R) : Int (fun x => u x*(-v x)) d -> Int (fun x => u x*v x) (-d).
  move=> hi.
  have h := @real_total_integral_scale R T Leb hLeb _ _ (-1) hi.
  have e : (fun x : T => (-1)*(u x*(-v x))) = fun x : T => u x*v x.
    by apply: funext=> x; ring.
  by rewrite e mulN1r in h.
exact: conj (change_sign _ _ hd1) (change_sign _ _ hd2).
Qed.
End FourierExchangePair.
