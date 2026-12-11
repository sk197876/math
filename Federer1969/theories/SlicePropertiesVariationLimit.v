(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion: a squeeze
    lemma for the approximation step ("then in general through
    linearity and approximation").

    Abstract measure theory (Federer 2.4.2-2.4.4, pp. 81-82): a real
    function F squeezed between integrable functions g_j <= F <= h_j
    whose integrals differ by e_j with e_j (j + 1) <= C is integrable,
    by the squeeze of upper and lower integrals and
    measure_bounds_equal_measurable; with monotonicity helpers for
    real integrands.  Used in SlicePropertiesVariationKernel.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  ExtendedRealPartial PartialFunctionUP PartialFunctionBasic
  PartialExtendedArithmetic PartialExtendedOrderLoci MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralBoundsOrder MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureUpperIntegralMonotone
  SummableRealFunctionUP SummableRealArithmetic CharacteristicFunctionUP
  MeasureCharacteristicIntegral MeasureIntegralGraphEquivalence
  SlicePropertiesBoundsMeasurability SlicePropertiesRestrictionFunction
  MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Local Notation rt g:=(real_total_integrand g).

Section SliceSandwich.
Variables (R:realType) (X:choiceType) (mu:set X->\bar R).
Hypothesis hm:is_measure mu.
Local Notation up g:=(measure_upper_integral mu (rt g)).
Local Notation lo g:=(measure_lower_integral mu (rt g)).

(** Source for [slice_rt_upper_mono]: monotonicity of the upper
    integral, Federer 2.4.2, p. 81, as used in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_rt_upper_mono (g h:X->R):(forall x,g x<=h x)->(up g<=up h)%E.
Proof.
move=>hgh;apply:(measure_upper_integral_monotone hm).
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _.
exists (g x)%:E,(h x)%:E;split;first by apply/real_total_integrand_graph.
split;first by apply/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

(** Source for [slice_rt_lower_mono]: monotonicity of the lower
    integral, Federer 2.4.2, p. 81, as used in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_rt_lower_mono (g h:X->R):(forall x,g x<=h x)->(lo g<=lo h)%E.
Proof.
move=>hgh;apply:(measure_lower_integral_monotone hm).
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _.
exists (g x)%:E,(h x)%:E;split;first by apply/real_total_integrand_graph.
split;first by apply/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

(** Source for [slice_rt_integral_mono]: monotonicity of the integral,
    Federer 2.4.2-2.4.4, pp. 81-82, as used in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_rt_integral_mono (g h:X->R) (a b:R):
  is_measure_integral mu (rt g) a%:E->is_measure_integral mu (rt h) b%:E->
  (forall x,g x<=h x)->a<=b.
Proof.
move=>hg hh hgh;rewrite -lee_fin.
apply:(measure_integral_monotone hm hg hh).
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _.
exists (g x)%:E,(h x)%:E;split;first by apply/real_total_integrand_graph.
split;first by apply/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

(** Source for [slice_rt_one]: integral 1 dmu = mu(X) for a finite
    measure, Federer 2.4.4, p. 82 (characteristic functions), as used
    in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_rt_one:(mu setT< +oo)%E->
  is_measure_integral mu (rt (fun _:X=>1:R)) (fine (mu setT))%:E.
Proof.
move=>hfin.
have hf:mu setT \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative hm).
have hc:is_characteristic_function (@setT X) (fun _:X=>1:R).
  by split=>// x hx;case:(hx I).
rewrite (fineK hf).
exact:(measure_characteristic_integral hm hc (measure_measurable_whole hm)).
Qed.

Variables (F:X->R) (C:R).
Hypothesis hsand:forall j:nat,exists (g h:X->R) (a e:R),
  (forall x,g x<=F x<=h x) /\ is_measure_integral mu (rt g) a%:E /\
  is_measure_integral mu (rt h) (a+e)%:E /\ e*(j.+1)%:R<=C.

(** Source for [slice_sandwich_integral]: a function squeezed between
    integrable functions g_j <= F <= h_j whose integrals differ by e_j
    -> 0 is integrable, Federer 2.4.2, p. 81 (upper and lower
    integrals), as used for the approximation in 4.3.2 (2), p. 439.
    Supporting theorem. *)
Theorem slice_sandwich_integral:
  up F \is a fin_num /\ is_measure_integral mu (rt F) (up F).
Proof.
have hlu:=measure_lower_integral_le_upper hm (rt F).
have hb j:exists a e:R,(up F<=(a+e)%:E)%E /\ (a%:E<=lo F)%E /\
    e*(j.+1)%:R<=C.
  have[g [h [a [e [hgh [hg [hh he]]]]]]]:=hsand j.
  exists a,e;split;last split=>//.
    rewrite (measure_upper_integral_unique hh.2.1
      (measure_upper_integral_specification mu _)).
    by apply:slice_rt_upper_mono=>x;have/andP[_ hx]:=hgh x;exact:hx.
  rewrite (measure_lower_integral_unique hg.2.2
    (measure_lower_integral_specification mu _)).
  by apply:slice_rt_lower_mono=>x;have/andP[hx _]:=hgh x;exact:hx.
have[a0 [e0 [hu0 [hl0 _]]]]:=hb 0%N.
have hfu:up F \is a fin_num.
  rewrite fin_numElt (le_lt_trans hu0 (ltry _)) andbT.
  exact:(lt_le_trans (ltNyr a0) (le_trans hl0 hlu)).
have hfl:lo F \is a fin_num.
  rewrite fin_numElt (lt_le_trans (ltNyr a0) hl0).
  exact:(le_lt_trans hlu (le_lt_trans hu0 (ltry _))).
have hlu':fine (lo F)<=fine (up F).
  by rewrite -lee_fin (fineK hfu) (fineK hfl).
have hj j:fine (up F)-fine (lo F)<=C/(j.+1)%:R.
  have[a [e [hu [hl he]]]]:=hb j.
  rewrite -(fineK hfu) lee_fin in hu;rewrite -(fineK hfl) lee_fin in hl.
  rewrite ler_pdivlMr ?ltr0Sn//.
  apply:(le_trans _ he);apply:ler_wpM2r;[exact:ler0n|lra].
have hC:0<=C.
  have:=hj 0%N;rewrite divr1;lra.
have heq:fine (up F)=fine (lo F).
  apply/eqP;rewrite -subr_eq0;apply/eqP.
  apply:(slice_real_null hC)=>j.
  have:=hj j;rewrite ler_pdivlMr ?ltr0Sn//.
  by rewrite ger0_norm ?subr_ge0.
have hul:up F=lo F by rewrite -(fineK hfu) -(fineK hfl) heq.
pose Ft:=partial_function_total ((fun x=>(F x)%:E):X->extended_real_line R).
have he:forall x v,partial_function_graph Ft x v<->
    partial_function_graph (rt F) x v.
  move=>x v;split=>hv;first by apply/real_total_integrand_graph.
  by move/real_total_integrand_graph:hv=>hv.
have[eu el]:=measure_step_value_families_graph_equivalent mu he.
have hU:is_measure_upper_integral mu Ft (up F).
  rewrite /is_measure_upper_integral eu.
  exact:measure_upper_integral_specification.
have hL:is_measure_lower_integral mu Ft (lo F).
  rewrite /is_measure_lower_integral el.
  exact:measure_lower_integral_specification.
have hu1:measure_upper_integral mu Ft=(fine (up F))%:E.
  rewrite fineK//;apply:measure_upper_integral_unique hU.
  exact:measure_upper_integral_specification.
have hl1:measure_lower_integral mu Ft=(fine (up F))%:E.
  rewrite fineK// hul;apply:measure_lower_integral_unique hL.
  exact:measure_lower_integral_specification.
split=>//;apply:(measure_integral_graph_equivalent he).
split;first exact:(measure_bounds_equal_measurable hm hu1 hl1).
by split=>//;rewrite hul.
Qed.

End SliceSandwich.

