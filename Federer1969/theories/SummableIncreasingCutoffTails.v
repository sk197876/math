(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 2.4.9, p. 85,
    used in 4.1.30, p. 388:
    the L1 mass outside increasing measurable
    pieces tends to zero when they cover
    the nonzero locus almost everywhere. The ambient
    measure need not be finite. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP MeasurableZeroExtension
  MeasurableGraphEquivalence PartialAbsolutePartsGraph PartialExtendedOrderLoci
  PartialDominatedConvergence MeasureBoundedConvergence SummableRealFunctionUP
  LatticeL1ApproximationLaws TotalScalarCutoff ExtendedRealOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [summable_increasing_cutoff_tails]: the original
    summable-field chart approximation in 4.1.30,
    p. 388, from bounded convergence in
    2.4.9, p. 85. Integral values and
    arbitrary null remainders are retained explicitly. *)
Theorem summable_increasing_cutoff_tails (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hMu:is_measure mu)
    (F:X->R) (b:R) (A:nat->set X):
  (forall x,0<=F x)->
  is_measure_integral mu (real_total_integrand F) b%:E->
  (forall n,measure_measurable mu (A n))->
  (forall i j,(i<=j)%N->A i `<=` A j)->
  measure_almost_everywhere mu [set x|F x=0 \/ exists n,A n x]->
  exists a:nat->R,
    (forall n,is_measure_integral mu
      (real_total_integrand (total_scalar_cutoff (~` A n) F)) (a n)%:E) /\
    forall epsilon:R,0<epsilon->exists N,forall n,(N<=n)%N->a n<epsilon.
Proof.
move=>hF hIntegral hMeas hIncrease hCover.
pose tail:=fun n=>total_scalar_cutoff (~` A n) F.
have hTailMeas n:is_measure_measurable_function mu (real_total_integrand (tail n)).
  have hCut:=@measurable_zero_extension R X (extended_real_line R) mu hMu
    0 (~` A n) (real_total_integrand F)
    (measure_measurable_complement (hMeas n)) hIntegral.1.
  apply:(measurable_function_graph_equivalent _ hCut)=>x y.
  exact:total_scalar_cutoff_integrand_graph.
have hDominates n:measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (tail n)))
      (real_total_integrand F)).
  apply:(measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=>x _.
  have hBound:`|tail n x|<=F x.
    case:(pselect (A n x))=>hA.
    - have hOff:~(~` A n) x by move=>h;exact:h hA.
      rewrite /tail total_scalar_cutoff_off // normr0;exact:hF.
    - by rewrite /tail total_scalar_cutoff_on // (ger0_norm (hF x)).
  exists (`|tail n x|)%:E,(F x)%:E;split.
  - exists (tail n x)%:E;split;first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split;first by apply/real_total_integrand_graph.
    by rewrite lee_fin.
have hConvergence:measure_almost_everywhere mu
    (partial_extended_convergence_locus
      (fun n=>real_total_integrand (tail n)) (real_total_integrand (fun _=>0%R))).
  apply:(measure_almost_everywhere_mono hMu _ hCover)=>x hX.
  have[N hN]:exists N,forall n,(N<=n)%N->tail n x=0.
    case:hX=>[hZero|[N hNX]].
    - exists 0%N=>n _;by rewrite /tail /total_scalar_cutoff hZero mul0r.
    - exists N=>n hN.
      have hAN:A n x:=hIncrease N n hN x hNX.
      have hOff:~(~` A n) x by move=>h;exact:h hAN.
      exact:total_scalar_cutoff_off _ hOff.
  exists (fun n=>(tail n x)%:E),0%E;split.
  - by move=>n;apply/real_total_integrand_graph.
  - split;first by apply/real_total_integrand_graph.
    split=>threshold hThreshold;exists N=>n hLe;by rewrite (hN n hLe).
have hZeroIntegral:=@real_total_zero_integral R X mu hMu.
have[a [e [d [hA [hD [_ [_ hLimit]]]]]]]:=@measure_bounded_convergence R X mu hMu
  (fun n=>real_total_integrand (tail n)) (real_total_integrand (fun _=>0%R))
  (real_total_integrand F) (ex_intro _ b hIntegral) hTailMeas hZeroIntegral.1
  hDominates hConvergence.
have hDZero:d=0:=EFin_inj (measure_integral_unique hD hZeroIntegral).
rewrite hDZero in hLimit.
exists a;split;first exact:hA.
move=>epsilon hEpsilon.
have hPositive:(0<epsilon%:E)%E by rewrite lte_fin.
have[N hN]:=hLimit.2 epsilon%:E hPositive.
exists N=>n hLe;have h:=hN n hLe;by rewrite lte_fin in h.
Qed.
