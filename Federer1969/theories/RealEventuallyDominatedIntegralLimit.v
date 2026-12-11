(** Federer (1969), 4.1.32, p. 393: the
    smooth halfspace multipliers eventually take their
    characteristic value at each point. The original
    Lebesgue bounded-convergence theorem, 2.4.9, p. 85,
    passes their actual integrals to the specified
    original restricted integral.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP PartialExtendedOrderLoci
  PartialAbsolutePartsGraph PartialDominatedConvergence SummableRealFunctionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureBoundedConvergence
  ExtendedRealOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [real_eventually_dominated_known_integral_limit]:
    pointwise eventual equality, a summable majorant
    and specified actual integral values give the
    exact scalar limit, supporting 4.1.32, p. 393.
    The original measure may be infinite; the
    dominator is the integrable original test action. *)
Theorem real_eventually_dominated_known_integral_limit (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu)
    (f:nat->X->R) (g H:X->R) (a:nat->R) (b:R):
  is_measure_summable mu (real_total_integrand H)->
  (forall k,is_measure_integral mu (real_total_integrand (f k)) (a k)%:E)->
  is_measure_integral mu (real_total_integrand g) b%:E->
  (forall k x,`|f k x|<=H x)->
  (forall x,exists N,forall k,(N<=k)%N->f k x=g x)->
  extended_order_limit (fun k=>(a k)%:E) b%:E.
Proof.
move=>hH hIntegrals hIntegral hBound hEventually.
have hDom k:measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (f k)))
    (real_total_integrand H)).
  apply:(@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (`|f k x|)%:E,(H x)%:E;split.
  - exists (f k x)%:E;split;first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split;first exact/real_total_integrand_graph.
    by rewrite lee_fin;exact:hBound.
have hConverges:measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun k=>real_total_integrand (f k)) (real_total_integrand g)).
  apply:(@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (fun k=>(f k x)%:E),(g x)%:E;split.
  - move=>k;exact/real_total_integrand_graph.
  - split;first exact/real_total_integrand_graph.
    have[N hN]:=hEventually x;split.
    + move=>c hc;exists N=>k hk;by rewrite hN.
    + move=>c hc;exists N=>k hk;by rewrite hN.
have[values [errors [limit [hValues [hLimit [_ [_ hValueLimit]]]]]]]:=
  @measure_bounded_convergence R X mu hm (fun k=>real_total_integrand (f k))
    (real_total_integrand g) (real_total_integrand H) hH
    (fun k=>(hIntegrals k).1) hIntegral.1 hDom hConverges.
have hValue:values=a.
  apply:funext=>k;exact:EFin_inj (measure_integral_unique (hValues k) (hIntegrals k)).
have hLimitValue:limit=b:=EFin_inj (measure_integral_unique hLimit hIntegral).
by rewrite hValue hLimitValue in hValueLimit.
Qed.
