(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    Under reciprocal substitution the actual upper tail from a
    positive point becomes the prefix integral on the inverse ray. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension SubsetIntegralNullReplacement MeasurableFunctionUP
  SummableRealFunctionUP TotalScalarCutoff LebesgueScalarMeasure.
From ONeil1963 Require Import PositiveReciprocalExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositiveReciprocalTail.
Variables (R : realType) (g : R -> R) (a : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation S := [set t : R | a < t].
Local Notation I := (`]0,a^-1[%classic : set R).
Local Notation I' := (`]0,a^-1]%classic : set R).
Local Notation G := (total_scalar_cutoff S g).
Local Notation H := (fun t => g t^-1 * (t^-1)^+2).
Local Notation integrand C h := (real_total_integrand (total_scalar_cutoff C h)).

Theorem oneil_2_6_positive_reciprocal_tail_prefix (w : \bar R) :
  0 < a -> (forall t, 0 < t -> 0 <= g t) ->
  is_measure_measurable_function L (integrand S g) ->
  is_measure_measurable_function L (integrand I H) ->
  (is_measure_subset_integral L S (real_total_integrand g) w <->
   is_measure_subset_integral L I' (real_total_integrand H) w).
Proof.
move=> a0 g0 measured_S measured_I.
have G0 t : P t -> 0 <= G t.
  move=> t0; case: (pselect (S t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  by rewrite (total_scalar_cutoff_on _ at_t); exact: g0 t t0.
have same_tail : total_scalar_cutoff P G = G.
  apply: funext=> t; case: (pselect (S t))=> at_t.
  - have pos : P t := lt_trans a0 at_t.
    by rewrite (total_scalar_cutoff_on _ pos).
  case: (pselect (P t))=> pos; first by rewrite (total_scalar_cutoff_on _ pos).
  by rewrite (total_scalar_cutoff_off _ pos) (total_scalar_cutoff_off _ at_t).
have same_prefix : total_scalar_cutoff P (fun t => G t^-1*(t^-1)^+2) =
    total_scalar_cutoff I H.
  apply: funext=> t; case: (pselect (P t))=> pos.
  - have below : S t^-1 <-> I t.
      change (is_true (a < t^-1) <-> I t).
      have a_inv0 : 0 < a^-1 by rewrite invr_gt0.
      have comparison : (a < t^-1) = ((a^-1)^-1 < t^-1) by rewrite invrK.
      rewrite comparison (@ltf_pV2 R _ _ a_inv0 pos).
      rewrite set_itvoo; split.
      - by move=> upper; apply/andP; split.
      by move/andP=> [_ upper].
    rewrite (total_scalar_cutoff_on _ pos).
    case: (pselect (S t^-1))=> above.
    + by rewrite (total_scalar_cutoff_on _ above) (total_scalar_cutoff_on _ (below.1 above)).
    have outside : ~ I t by move=> at_t; exact: above (below.2 at_t).
    by rewrite (total_scalar_cutoff_off _ above) (total_scalar_cutoff_off _ outside) mul0r.
  have outside : ~ I t by rewrite set_itvoo=> /andP[t0 _]; exact: pos t0.
  by rewrite (total_scalar_cutoff_off _ pos) (total_scalar_cutoff_off _ outside).
have body := @oneil_2_6_positive_reciprocal_substitution R G w G0
  (ltac:(by rewrite same_tail)) (ltac:(by rewrite same_prefix)).
rewrite same_tail same_prefix in body.
have replace t : ~ [set a^-1] t -> (I t <-> I' t).
  move=> off; have ne : t != a^-1 by apply/eqP.
  rewrite set_itvoo set_itvoc; split=> /andP[pos upper]; apply/andP; split=> //.
  - exact: ltW upper.
  by rewrite lt_neqAle ne upper.
split=> integral.
- have actual := (measure_integral_graph_equivalent (@total_scalar_cutoff_integrand_graph R R S g) integral).
  have raw := (measure_integral_graph_equivalent (fun t z => iff_sym (@total_scalar_cutoff_integrand_graph R R I H t z))
    (body.1 actual)).
  exact: (@subset_integral_null_replacement R R L _ I I' [set a^-1] w LM
    (lebesgue_scalar_singleton _) replace raw).
have raw := @subset_integral_null_replacement R R L _ I' I [set a^-1] w LM
  (lebesgue_scalar_singleton _) (fun t off => iff_sym (replace t off)) integral.
have actual := body.2 (measure_integral_graph_equivalent (@total_scalar_cutoff_integrand_graph R R I H) raw).
exact: (measure_integral_graph_equivalent (fun t z => iff_sym (@total_scalar_cutoff_integrand_graph R R S g t z)) actual).
Qed.

End PositiveReciprocalTail.
