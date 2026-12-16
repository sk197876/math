(** Grafakos (2014), Proposition 2.2.11(11), pp. 110–111.
    Integrable coordinate majorant for the bounds obtained by applying
    the Fourier derivative identity in each frequency variable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanFiniteProductIntegral
  LebesgueScalarMeasure ScalarAffinePushforward InverseSquareTailIntegral
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurePushforward PushforwardIntegral PushforwardMeasurabilityTransfer MeasureScaleIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderTopology PartialFunctionUP.
From Grafakos2014 Require Import GaussianNormalization.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierCoordinateEnvelope.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_integral L (real_total_integrand f) a%:E).

Local Definition inverse_square_tail (t : R) :=
  if 1 <= t then (t^-1)^+2 else 0.

Local Lemma inverse_square_tail_integral : Int inverse_square_tail 1.
Proof.
apply: ((@real_subset_integral_total R R L [set x : R | 1 <= x]
  (fun t => (t^-1)^+2) inverse_square_tail 1%:E _ _).1 (@inverse_square_lebesgue_tail R)).
- by move=> x hx; rewrite /inverse_square_tail hx.
by move=> x /negP hx; rewrite /inverse_square_tail (negPf hx).
Qed.

Local Lemma absolute_unit_affine_integral (g : R -> R) a r u :
  `|r| = 1 -> Int g a -> Int (fun t => g (r*t+u)) a.
Proof.
move=> hr hg.
pose F (t : R) := r*t+u.
have hr0 : r != 0 by apply/eqP=> h; move: hr; rewrite h normr0=> /esym/eqP; rewrite oner_eq0.
have hF := @scalar_affine_pushforward_measure R r u hr0.
rewrite hr invr1 -/F in hF.
have hI : injective F.
  move=> x y; rewrite /F=> h.
  have he := congr1 (fun t : R => t-u) h.
  rewrite !addrK in he.
  exact: (mulfI hr0 he).
have hG : is_measure_integral (measure_pushforward F L) (real_total_integrand g) a%:E.
  have e : measure_scale 1 L = L.
    by apply: funext=> x; rewrite /measure_scale mul1e.
  by rewrite hF e.
have hPre := @measurable_function_pushforward_precompose R R R (extended_real_line R)
  F L (real_total_integrand g) hI hG.1.
have h := (@measure_pushforward_integral_iff R R R L hL F
  (real_total_integrand g) hPre _).2 hG.
apply: (measure_integral_graph_equivalent _ h)=> t z.
change (partial_function_graph (real_total_integrand g) (F t) z <->
  partial_function_graph (real_total_integrand (fun s : R => g (r*s+u))) t z).
by rewrite !real_total_integrand_graph.
Qed.

Definition grafakos_fourier_coordinate_envelope (t : R) :=
  inverse_square_tail (t+1)+inverse_square_tail (-t+1).

Local Lemma absolute_coordinate_envelope_integral : Int grafakos_fourier_coordinate_envelope 2.
Proof.
have hp := @absolute_unit_affine_integral _ _ 1 1 (normr1 R) inverse_square_tail_integral.
have hNeg : `|(-1:R)| = 1 by rewrite normrN normr1.
have hm := @absolute_unit_affine_integral _ _ (-1) 1 hNeg inverse_square_tail_integral.
have h := @real_total_integral_add R R L hL _ _ _ _ hp hm.
have e : (fun t => inverse_square_tail (1*t+1)+inverse_square_tail ((-1)*t+1)) =
    grafakos_fourier_coordinate_envelope.
  by apply: funext=> t; rewrite /grafakos_fourier_coordinate_envelope mul1r mulN1r.
by rewrite e in h.
Qed.

Lemma grafakos_fourier_coordinate_envelope_bound t :
  ((1+`|t|)^-1)^+2 <= grafakos_fourier_coordinate_envelope t.
Proof.
rewrite /grafakos_fourier_coordinate_envelope /inverse_square_tail.
have h (t' : R) : 0 <= (if 1 <= t' then (t'^-1)^+2 else 0).
  by case: ifP=> _; [exact: sqr_ge0|exact: lexx].
case: (leP 0 t)=> ht.
- have ht' : 1 <= t+1 by rewrite -{1}(add0r 1) lerD2r.
  rewrite (ger0_norm ht) (addrC 1 t) ht'.
  rewrite lerDl; exact: h.
rewrite (ltr0_norm ht) (addrC 1 (-t)).
have ht' : 1 <= -t+1 by rewrite -{1}(add0r 1) lerD2r oppr_ge0 ltW.
rewrite ht' lerDr; exact: h.
Qed.

Theorem grafakos_fourier_product_envelope_integral n (r : R) :
  0 < r ->
  is_measure_integral (@euclidean_lebesgue_measure R n)
    (real_total_integrand (fun x : R_n R n =>
      \prod_(j < n) grafakos_fourier_coordinate_envelope (r*x j))) ( (r^-1*2)^+n)%:E.
Proof.
move=> hr.
have hi := @grafakos_scalar_dilation_integral R grafakos_fourier_coordinate_envelope 2 r
  hr absolute_coordinate_envelope_integral.
have h := @euclidean_finite_product_integral R n
  (fun _ x => grafakos_fourier_coordinate_envelope (r*x)) (fun _ => r^-1*2) (fun _ => hi).
by rewrite prodr_const card_ord in h.
Qed.
End FourierCoordinateEnvelope.
