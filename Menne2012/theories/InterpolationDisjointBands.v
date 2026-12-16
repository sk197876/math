(** Menne (2012), proof of Lemma 6.1 at zeta = 1.
    The half-open dyadic bands have disjoint gradient costs.
    Their L¹ costs sum to at most the original gradient norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureIntegralUP MeasureIntegralComparison
  FiniteSignedRealIntegral RealTotalCharacteristicBounds SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpCharacteristic TotalScalarLpFiniteSeminorm TotalLoneSummability TotalScalarCutoff
  CharacteristicFunctionSealed TotalScalarPairing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationDisjointBands.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (u f : X -> R).
Variables (a : R) (j : nat).
Local Notation level n := (a*(2:R)^+n).
Local Notation E i := [set x : X | (level i < u x <= level i.+1)%R].
Local Notation P i := (total_scalar_cutoff (E i) f).
Local Notation L := (total_scalar_lp mu (1:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (1:R)%:E).

Theorem menne_6_1_lone_dyadic_band_costs :
  is_measure mu -> 0 < a -> L f -> (forall x, 0 <= f x) ->
  (forall b, measure_measurable mu [set x | b < u x]) ->
  (forall i : 'I_j, L (P i) /\ forall x, 0 <= P i x) /\
  \sum_(i : 'I_j) N (P i) <= N f.
Proof.
move=> measure_mu a0 lp_f f0 superlevels.
have band i : E i = [set x | level i < u x] `\` [set x | level i.+1 < u x].
  apply/seteqP; split=> x.
  - move=> /andP[lower upper]; split=> //.
    by move=> above; move: (lt_le_trans above upper); rewrite ltxx.
  move=> [lower not_above]; apply/andP; split=> //.
  by rewrite leNgt; apply/negP.
have measured i : measure_measurable mu (E i).
  rewrite band.
  exact: (@measure_measurable_difference R X mu measure_mu _ _ (superlevels (level i)) (superlevels (level i.+1))).
have costs (i : 'I_j) : L (P i) /\ forall x, 0 <= P i x.
  split; first exact: (@total_scalar_lp_characteristic_piece R X mu measure_mu (1:R)%:E (E i)
    _ f (@CharacteristicFunction.laws R X (E i)) (measured i) lp_f).
  move=> x; case: (pselect (E i x))=> inside.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off.
split; first exact costs.
have increasing p q : (p <= q)%N -> level p <= level q.
  move=> pq.
  exact: (@ler_wpM2l R a (ltW a0) _ _ (@ler_weXn2l R 2 (ler1n R 2) p q pq)).
have disjoint (i l : 'I_j) x : E i x -> E l x -> i=l.
  move=> /andP[i_low i_high] /andP[l_low l_high].
  apply: val_inj; case: (ltngtP (val i) (val l))=> comparison //.
  - by move: (lt_le_trans l_low (le_trans i_high (increasing _ _ comparison))); rewrite ltxx.
  by move: (lt_le_trans i_low (le_trans l_high (increasing _ _ comparison))); rewrite ltxx.
have point x : \sum_(i : 'I_j) P i x <= f x.
  case: (pselect (exists i : 'I_j, E i x))=> [[i inside]|empty].
  - rewrite (bigD1 i) // (@total_scalar_cutoff_on R X (E i) f x inside).
    have zero : \sum_(l : 'I_j | l != i) P l x = 0.
      apply: big1=> l different; apply: total_scalar_cutoff_off=> hx.
      by move: different; rewrite (disjoint l i x hx inside) eqxx.
    by rewrite zero /= ?addr0 ?add0r.
  have zero : \sum_(l : 'I_j) P l x = 0.
    by apply: big1=> l _; apply: total_scalar_cutoff_off=> hx; apply: empty; exists l.
  by rewrite zero.
have integral g : L g -> (forall x, 0 <= g x) -> is_measure_integral mu (real_total_integrand g) (N g)%:E.
  move=> lp_g g0.
  have h := @total_scalar_lone_absolute_integral R X mu measure_mu g lp_g.
  have equals : (fun x => `|g x|) = g by apply: funext=> x; rewrite ger0_norm.
  by rewrite equals in h.
have terms (i : 'I_j) := integral (P i) (costs i).1 (costs i).2.
have sum := @finite_signed_real_sum_integral R X 'I_j mu measure_mu (index_enum [the finType of 'I_j])
  (fun i => P i) (fun i => N (P i)) (fun i _ => terms i).
rewrite -lee_fin.
apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ sum (integral f lp_f f0)).
exact: (@real_total_pointwise_order_almost R X mu measure_mu _ _ point).
Qed.

End InterpolationDisjointBands.
