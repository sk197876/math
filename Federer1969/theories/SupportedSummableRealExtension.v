(** Federer (1969), 2.3.2, p. 73,
    and 3.2.22(3), p. 258, used
    in 4.1.30, p. 388: a
    finite-valued summable partial scalar weight has
    an actual real representative. Preserve every
    original value and zero off the
    carrier, then restrict its exact domain
    for the original weighted-coarea theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasurableNormedRestriction
  ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  PartialFunctionExtensionSealed PartialFunctionSourceRestriction
  PartialZeroExtension MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  SummableRealFunctionUP RestrictedIntegralIdentity
  RestrictedAlmostEverywhere.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [supported_summable_real_extension]: the
    real auxiliary weight used with the
    exact-domain weighted identity 3.2.22(3), p. 258,
    in the proof of 4.1.30,
    p. 388. Only a scalar representative
    is extended; an undefined normalized vector
    or differential acquires no new value. *)
Theorem supported_summable_real_extension (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu) (W:set X)
    (q:partial_function X (extended_real_line R)):
  measure_measurable mu W->
  is_measure_summable mu q->
  (forall x,~W x->partial_function_graph q x 0)->
  (forall x t,partial_function_graph q x t->exists r:R,t=r%:E)->
  exists r:X->R,
    is_partial_function_total_extension q (fun x=>(r x)%:E) /\
    is_measure_summable mu (real_total_integrand r) /\
    (forall x,~W x->r x=0%R) /\
    is_measure_integrable (measure_restrict mu W)
      (partial_function_source_restrict W (real_total_integrand r)).
Proof.
move=>hW [b hIntegral] hOutside hFinite.
pose u:=@PartialFunctionExtension.value X (extended_real_line R) q 0.
have hU:=@PartialFunctionExtension.laws X (extended_real_line R) q 0.
pose r:=fun x=>fine (u x).
have hExtension:is_partial_function_total_extension q (fun x=>(r x)%:E).
  move=>x t hValue.
  have[a hA]:=@hFinite x t hValue.
  have hUX:u x=t:=@hU x t hValue.
  by rewrite /r hUX hA.
have hAlmost:measure_almost_equal mu q (real_total_integrand r).
  apply:(measure_almost_everywhere_mono hm _ (measurable_function_domain hIntegral.1))=>x [t hValue].
  exists t;split;first exact:hValue.
  apply/real_total_integrand_graph;exact: (@hExtension x t hValue).
have hTotal:=@measure_integral_almost_equal R X mu hm q
  (real_total_integrand r) b%:E hIntegral hAlmost.
have hOff x:~W x->r x=0%R.
  move=>hX.
  have hValue:(r x)%:E=0:=@hExtension x 0 (@hOutside x hX).
  exact: EFin_inj hValue.
have hSupported:is_measure_integral mu
    (partial_function_zero_extension (0:extended_real_line R) W (real_total_integrand r)) b%:E.
  apply:(@measure_integral_graph_equivalent R X mu _ _ b%:E _ hTotal)=>x t.
  case:(pselect (W x))=>hX.
  - symmetry;exact:partial_function_zero_extension_on _ _ _ hX.
  - rewrite (partial_function_zero_extension_off _ _ _ hX) real_total_integrand_graph (@hOff x hX).
    split;exact:esym.
have hRestricted:is_measure_integral (measure_restrict mu W) (real_total_integrand r) b%:E.
  exact:(@restricted_integral_zero_extension_iff R X mu hm W
    (real_total_integrand r) b%:E hW).2 hSupported.
pose rho:=measure_restrict mu W.
pose hRho:=measure_restrict_is_measure hm W.
have hConull:measure_almost_everywhere rho W.
  change (mu (W `&` (~` W))=0).
  have hEmpty:W `&` (~` W)=set0.
    apply/seteqP;split=>x;last by move=>[].
    by move=>[hx hNot];exact:hNot hx.
  rewrite hEmpty;exact:measure_empty hm.
have hDomain:measure_almost_everywhere rho (partial_function_domain (real_total_integrand r)).
  apply:(measure_almost_everywhere_mono hRho _ (measure_almost_everywhere_true hRho))=>x _.
  exists (r x)%:E;by apply/real_total_integrand_graph.
have hRestrictedAlmost:=@conull_source_restriction_almost_equal R X (extended_real_line R)
  rho hRho W (real_total_integrand r) hConull hDomain.
exists r;split;first exact:hExtension.
split;first by exists b.
split;first exact:hOff.
exists b%:E; exact: (@measure_integral_almost_equal R X rho hRho (real_total_integrand r)
  (partial_function_source_restrict W (real_total_integrand r)) b%:E hRestricted hRestrictedAlmost).
Qed.
