(** Giusti (2003), section 8.5 and Theorem 10.3. Lebesgue
    integration on the neighbourhood at a boundary point is
    invariant under the orthogonal coordinates of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates OrthogonalMaps OrthogonalFinite InnerMetric
  EuclideanLebesgueDimensions EuclideanLebesgueLinear MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurePushforward PushforwardMeasurableSets PushforwardMeasurabilityTransfer
  RadonWeightedPushforwardIntegral PartialFunctionUP PartialFunctionBasic MeasurableGraphEquivalence MeasurableFunctionUP
  ExtendedRealOrderTopology SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalPatchIntegral.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable Q : {linear X -> X}.
Hypothesis hQ : is_orthogonal_map dot dot Q.
Local Notation q := (Q : E -> E).

Lemma giusti_10_3_orthogonal_patch_image A :
  measure_measurable Leb A -> measure_measurable Leb (q @` A).
Proof.
move=> hA.
have [inv [hinv [_ _]]] := orthogonal_endomorphism_inverse_exists hX (@coordinate_basisP R m) hQ.
have ePre : q @^-1` (q @` A) = A.
  apply/seteqP; split=> x.
  - by move=> [y hy e]; rewrite -(can_inj hinv e).
  by move=> hx; exists x.
have emu : measure_pushforward q Leb = Leb.
  apply: funext=> S; exact: (@euclidean_orthogonal_pushforward R m Q hQ S).
rewrite -emu.
apply: (@pushforward_measurable_from_preimage R E E Leb q).
by rewrite ePre.
Qed.

Lemma giusti_10_3_orthogonal_patch_pushforward A :
  measure_pushforward q (measure_restrict Leb A) = measure_restrict Leb (q @` A).
Proof.
have [inv [hinv [_ _]]] := orthogonal_endomorphism_inverse_exists hX (@coordinate_basisP R m) hQ.
apply: funext=> S; rewrite /measure_pushforward /measure_restrict.
rewrite -(@euclidean_orthogonal_pushforward R m Q hQ (q @` A `&` S)).
congr (Leb _).
apply/seteqP; split=> x.
- by move=> [hx hs]; split; first by exists x.
move=> [[y hy he] hs]; split=> //.
by rewrite -(can_inj hinv he).
Qed.

Theorem giusti_10_3_orthogonal_patch_integral A (g : E -> R) b :
  is_measure_integral (measure_restrict Leb A) (real_total_integrand (fun x => g (q x))) b <->
  is_measure_integral (measure_restrict Leb (q @` A)) (real_total_integrand g) b.
Proof.
pose mu := measure_restrict Leb A.
have hm := measure_restrict_is_measure hLeb A.
have e := @giusti_10_3_orthogonal_patch_pushforward A.
have [inv [hinv [_ _]]] := orthogonal_endomorphism_inverse_exists hX (@coordinate_basisP R m) hQ.
split.
- move=> h.
  have hIff := @real_total_pushforward_integral_iff R E E mu hm q g h.1 b.
  by rewrite e in hIff; exact: hIff.1 h.
move=> h.
have hTarget : is_measure_measurable_function (measure_pushforward q mu) (real_total_integrand g)
  by rewrite e; exact: h.1.
have hGraph := @measurable_function_pushforward_precompose R E E (extended_real_line R)
  q mu (real_total_integrand g) (can_inj hinv) hTarget.
have hComp : is_measure_measurable_function mu (real_total_integrand (fun x => g (q x))).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ hGraph)=> x z.
  change (partial_function_graph (real_total_integrand g) (q x) z <->
    partial_function_graph (real_total_integrand (fun y => g (q y))) x z).
  by rewrite !real_total_integrand_graph.
have hIff := @real_total_pushforward_integral_iff R E E mu hm q g hComp b.
by rewrite e in hIff; exact: hIff.2 h.
Qed.
End BoundaryOrthogonalPatchIntegral.
