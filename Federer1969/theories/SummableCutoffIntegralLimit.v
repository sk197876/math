(** Federer (1969), 2.4.9, p. 85,
    used in 4.1.30, p. 388:
    increasing measurable cutoffs covering a summable
    scalar field almost everywhere preserve a
    prescribed limit of their actual integrals.
    This is the old bounded-convergence theorem
    with the original finite values retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  TotalScalarCutoff SummableRealFunctionUP SummableRealArithmetic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurableZeroExtension MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralUniqueness PartialAbsolutePartsGraph
  PartialExtendedOrderLoci PartialDominatedConvergence MeasureBoundedConvergence
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [summable_cutoff_prescribed_integral_limit]: summing
    the original compact chart pieces in
    4.1.30, p. 388, using 2.4.9.
    Coverage need only hold almost everywhere
    on the field's nonzero locus. The
    measure of the ambient space may
    be infinite and the field may be signed. *)
Theorem summable_cutoff_prescribed_integral_limit
    (R:realType) (X:choiceType) (mu:set X->\bar R) (hMu:is_measure mu)
    (f:X->R) (A:nat->set X) (a:nat->R) (b:R):
  summable_real_functions mu f->
  (forall i j,(i<=j)%N->A i `<=` A j)->
  measure_almost_everywhere mu [set x|f x=0 \/ exists N,A N x]->
  (forall N,is_measure_integral mu
    (real_total_integrand (total_scalar_cutoff (A N) f)) (a N)%:E)->
  extended_order_limit (fun N=>(a N)%:E) b%:E->
  is_measure_integral mu (real_total_integrand f) b%:E.
Proof.
move=>hF hIncreasing hCover hIntegrals hLimit.
have hMajorant:=@summable_real_absolute R X mu hMu f hF.
have[c hC]:=hF.
pose cut:=fun N=>total_scalar_cutoff (A N) f.
have hDominates N:measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (cut N)))
      (real_total_integrand (fun x=>`|f x|))).
  apply:(measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=>x _.
  have hBound:`|cut N x|<=`|f x|.
    case:(pselect (A N x))=>hAX.
    - by rewrite /cut (total_scalar_cutoff_on _ hAX).
    - by rewrite /cut (total_scalar_cutoff_off _ hAX) normr0;exact:normr_ge0.
  exists (`|cut N x|)%:E,(`|f x|)%:E;split.
  - exists (cut N x)%:E;split;first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split;first by apply/real_total_integrand_graph.
    by rewrite lee_fin.
have hConvergence:measure_almost_everywhere mu
    (partial_extended_convergence_locus
      (fun N=>real_total_integrand (cut N)) (real_total_integrand f)).
  apply:(measure_almost_everywhere_mono hMu _ hCover)=>x hX.
  have[N hN]:exists N,forall i,(N<=i)%N->cut i x=f x.
    case:hX=>[hZero|[N hAX]].
    - exists 0%N=>i _;by rewrite /cut /total_scalar_cutoff hZero mul0r.
    - exists N=>i hNi.
      exact:(total_scalar_cutoff_on f (hIncreasing N i hNi x hAX)).
  exists (fun i=>(cut i x)%:E),(f x)%:E;split.
  - by move=>i;apply/real_total_integrand_graph.
  - split;first by apply/real_total_integrand_graph.
    split=>threshold hThreshold;exists N=>i hNi;by rewrite (hN i hNi).
have[values [errors [d [hValues [hD [_ [_ hValuesLimit]]]]]]]:=
  @measure_bounded_convergence R X mu hMu
    (fun N=>real_total_integrand (cut N)) (real_total_integrand f)
      (real_total_integrand (fun x=>`|f x|)) hMajorant
      (fun N=>(hIntegrals N).1) hC.1 hDominates hConvergence.
have hEqual:values=a.
  apply:funext=>N;exact:EFin_inj (measure_integral_unique (hValues N) (hIntegrals N)).
rewrite hEqual in hValuesLimit.
have hValue:d%:E=b%:E:=extended_order_limit_unique hValuesLimit hLimit.
by rewrite -hValue.
Qed.
