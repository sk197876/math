(** Federer (1969), 4.5.15, pp. 510–511. A function
    in finite Lp with compact support is summable.
    Apply 2.4.14, p. 88, to its compact carrier. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormMetric RealPower TotalScalarLpUP
  TotalScalarLpClosure MeasureLpNorm MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialZeroExtension ExtendedRealOrderTopology
  SummableRealFunctionUP MeasureHolderFiniteSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_summable_supported_lp]:
    Hölder's inequality in Federer 2.4.14, p. 88,
    applied to the compact support of 4.5.15,
    pp. 510–511. The carrier needs only finite
    measure, so the same estimate applies when it
    is enlarged to a closed ball. *)
Lemma subgraph_morrey_summable_supported_lp
    (R : realType) (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (p : R) (f : X -> R) (K : set X) (V : R) :
  1 < p -> total_scalar_lp mu p%:E f ->
  measure_measurable mu K -> mu K = V%:E ->
  (forall x, ~ K x -> f x = 0) ->
  is_measure_summable mu (real_total_integrand f).
Proof.
move=> hp hf hK hV hOff.
have hp0 : 0 < p := lt_trans ltr01 hp.
pose b := 1-p^-1.
pose q := b^-1.
have hb : 0 < b by rewrite /b subr_gt0 invf_lt1.
have hb1 : b <= 1 by rewrite /b lerBlDr lerDl invr_ge0; exact: ltW hp0.
have hq : 1 <= q by rewrite /q -div1r ler_pdivlMr ?mul1r.
have hpq : p^-1+q^-1 = 1 by rewrite /q /b invrK addrC subrK.
have hFin := @total_scalar_lp_finite_value R X mu hm p%:E f hf.
pose a := fine (total_scalar_lp_norm mu p%:E f).
have hNorm : @measure_lp_norm R X R^o mu (fun x : R => `|x|) p
    (total_scalar_function f) = a%:E := esym (fineK hFin).
have [c [hI _]] := @measure_holder_on_finite_set R X mu hm p q a V f K
  (ltW hp) hq hpq hK hV hf.2.1 hNorm.
exists c; apply: (measure_integral_graph_equivalent _ hI)=> x z.
case: (pselect (K x))=> hx.
- exact: (@partial_function_zero_extension_on _ _ 0%E K (real_total_integrand f) x z hx).
- rewrite (@partial_function_zero_extension_off _ _ 0%E K (real_total_integrand f) x z hx)
    real_total_integrand_graph (hOff x hx).
  exact: (conj esym esym).
Qed.
