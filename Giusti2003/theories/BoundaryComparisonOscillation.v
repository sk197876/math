(** Giusti (2003), Theorems 10.8 and 10.9, pp. 360–361.
    Compare the quadratic mean oscillation of v+z with that of v
    by testing the minimum at the mean of v and adding the square
    moment of z. The uncentred comparison works in both directions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic EllipticGradientTestBound.
From Giusti2003 Require Import CampanatoMean.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryComparisonOscillation.
Variables (R : realType) (S : choiceType).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sq f := (fun x => (f x)^+2).
Local Notation Dev f c := (fun x => (f x-c)^+2).
Variables (u v z : S -> R).
Hypothesis hSum : forall x, u x=v x+z x.

Lemma giusti_10_9_uncentred_square_sum c a b d :
  Int (Dev u c) a -> Int (Dev v c) b -> Int (Sq z) d -> a <= 2*(b+d).
Proof.
move=> hu hv hz.
have hB := @real_total_integral_add R S mu hm _ _ _ _ hv hz.
have hM := @real_total_integral_scale R S mu hm _ _ 2 hB.
apply: (@elliptic_total_integral_le R S mu hm _ _ _ _ hu hM)=> x.
have e : 2*((v x-c)^+2+(z x)^+2)-(u x-c)^+2 = (v x-c-z x)^+2.
  rewrite hSum; ring.
by rewrite -subr_ge0 e sqr_ge0.
Qed.

Lemma giusti_10_9_uncentred_square_subtract c a b d :
  Int (Dev u c) a -> Int (Dev v c) b -> Int (Sq z) d -> b <= 2*(a+d).
Proof.
move=> hu hv hz.
have hB := @real_total_integral_add R S mu hm _ _ _ _ hu hz.
have hM := @real_total_integral_scale R S mu hm _ _ 2 hB.
apply: (@elliptic_total_integral_le R S mu hm _ _ _ _ hv hM)=> x.
have e : 2*((u x-c)^+2+(z x)^+2)-(v x-c)^+2 = (u x-c+z x)^+2.
  rewrite hSum; ring.
by rewrite -subr_ge0 e sqr_ge0.
Qed.

Variable m : R.
Hypotheses (hM : 0 < m) (hMass : mu setT=m%:E).

Theorem giusti_10_9_centred_square_sum au bu av bv dz :
  Int u au -> Int (Sq u) bu -> Int v av -> Int (Sq v) bv -> Int (Sq z) dz ->
  exists eu ev,
    Int (Dev u (au/m)) eu /\ Int (Dev v (av/m)) ev /\ eu <= 2*(ev+dz).
Proof.
move=> hu hu2 hv hv2 hz.
have [eu [q [hU [hQ _]]]] := @giusti_2_4_square_mean_comparison R S mu hm m au bu u hM hMass hu hu2 (av/m).
have [ev [r [hV [hR _]]]] := @giusti_2_4_square_mean_comparison R S mu hm m av bv v hM hMass hv hv2 (av/m).
have hMin := (andP (@giusti_2_4_mean_minimises_square R S mu hm m au bu u hM hMass hu hu2 (av/m) eu q hU hQ)).2.
exists eu,ev; split=> //; split=> //.
exact: le_trans hMin (@giusti_10_9_uncentred_square_sum (av/m) q ev dz hQ hV hz).
Qed.
End BoundaryComparisonOscillation.
