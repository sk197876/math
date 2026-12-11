(** Federer (1969), 4.2.26, p. 427: the application of 2.4.9 that
    concludes the proof of the convergence of ||R_i||(u),
      "int u d||R_i|| = int r d(u_# ||R_i||) r = b g_i(b) - int_a^b g_i
       dL^1 -> b M^nu(T) - int_a^b M^nu(S_r) dL^1 r as i -> oo",
    for an approximating sequence R_i of T with M^nu(T) < oo and a
    Lipschitzian function u.  The limit function r |-> M^nu(S_r) is
    the pointwise limit [nu_variation_profile_limit] of g_i(r) =
    M(R_i restricted E_r); its measurability with respect to alpha =
    L^1 restricted [a,b] comes from the upper limit of the g_i (2.3.2,
    [measurable_partial_upper_limit]), with which it agrees alpha almost
    everywhere by [federer_4_2_26_sublevel_limits].  Endpoint:
    [federer_4_2_26_variation_limit]. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity SmoothCompactSet
  IsotropyGroupTopology CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentSlicesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions
  CurrentCompactVariationContinuousIntegral
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuSublevelLimit
  FlatChainsModNuBoundaryApprox FlatChainsModNuVariationLayer
  FlatChainsModNuVariationIdentity FlatChainsModNuRealLimits.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialFunctionLimitExtremaUP
  PartialFunctionUpperLimitSealed MeasurableUpperLimit
  MeasurableAlmostModification PartialExtendedOrderLoci
  PartialAbsolutePartsGraph PartialDominatedConvergence MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP FiniteMeasureBoundedNorm
  MeasureBoundedConvergence ExtendedRealOrderLimit RealErrorOrderLimit
  ExtendedOrderLimitShift ExtendedIncreasingLimitSupremum
  ExtendedRealOrderTopology MeasurableFunctionUP MeasureRestriction
  CumulativeIntegrationByParts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuVariationLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variable Rs:nat->C m.
Variable hRr:forall i,reprC m (Rs i).
Variable hDr:forall i,reprC m (Rs i.+1-Rs i).
Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.
Local Notation g i r:=(fine (M m (res u hLip m (Rs i) (hRr i) r))).

(** Source for [nu_variation_profile_limit]: Federer 4.2.26, p. 427,
    the integrand r |-> M^nu(S_r) of "int_a^b M^nu(S_r) dL^1 r", where
    "g_i(r) -> M^nu(S_r) as i -> oo" for r in Gamma.  Definition: the
    limit of the real numbers g_i(r) = M(R_i restricted E_r) when it
    exists (0 otherwise); it equals M^nu(S_r) for every F^nu_C limit
    S_r of R_i restricted E_r ([nu_variation_profile_limit_mass]). *)
Definition nu_variation_profile_limit (r:R):R:=
  xget 0 [set L:R|forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    `|g i r-L|<e].

(** Source for [nu_variation_profile_limitE]: Federer 4.2.26, p. 427,
    "g_i(r) -> M^nu(S_r)": supporting lemma: the selected limit is the
    limit of the g_i(r) whenever they converge. *)
Lemma nu_variation_profile_limitE r (L:R):
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->`|g i r-L|<e)->
  nu_variation_profile_limit r=L.
Proof.
move=>hL; rewrite /nu_variation_profile_limit.
set P:=[set L:R|_].
have /(xgetPex 0) hG:exists L0,P L0 by exists L.
have:=extended_order_limit_unique (real_error_extended_order_limit hG)
  (real_error_extended_order_limit hL).
by case.
Qed.

(** Source for [nu_variation_profile_limit_mass]: Federer 4.2.26,
    p. 427, "liminf g_i(r) >= M^nu(S_r) >= ... = limsup g_i(r), hence
    g_i(r) -> M^nu(S_r) as i -> oo".  Supporting lemma: for every r and
    every F^nu_C limit S of R_i restricted E_r in F_(m,C)(U), M^nu(S) is
    finite, the real numbers g_i(r) converge to it, and the limit
    function takes the value M^nu(S) at r. *)
Lemma nu_variation_profile_limit_mass r (S:C m):
  (forall i,IntgIn K m (Rs i))->(Mnu m T< +oo)%E->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  IFIn CC m S->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
  Mnu m S \is a fin_num/\
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    `|g i r-fine (Mnu m S)|<e)/\
  nu_variation_profile_limit r=fine (Mnu m S).
Proof.
move=>hRI hMT hF hMup hS hSc.
have [hSfin [hup hlow]]:=
  nu_sublevel_mass_limit hKC hRI hT hTK hMT hF hMup hS hSc.
have hSf:Mnu m S \is a fin_num by rewrite ge0_fin_numE ?nu_mass_ge0.
have hc:forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    `|g i r-fine (Mnu m S)|<e.
  apply:(@nu_fine_eventual_limit R
    (fun i=>M m (res u hLip m (Rs i) (hRr i) r))); by rewrite fineK.
by split=>//; split=>//; exact:nu_variation_profile_limitE.
Qed.

(** Source for [federer_4_2_26_variation_limit]: Federer 4.2.26,
    p. 427, "Then we apply 2.4.18, 2.6.7 with alpha = L^1 restricted
    {r: r >= a} and beta = u_# ||R_i||, and 2.4.9, to conclude
    int u d||R_i|| = int r d(u_# ||R_i||) r = b g_i(b) - int_a^b g_i
    dL^1 -> b M^nu(T) - int_a^b M^nu(S_r) dL^1 r as i -> oo".  Direct
    formalisation for an approximating sequence R_i of T (p. 426): with
    J = int_a^b M^nu(S_r) dL^1 r, the integrand being
    [nu_variation_profile_limit] (equal to M^nu(S_r) for every F^nu_C
    limit S_r of R_i restricted E_r, and such S_r exist for L^1 almost
    all r in (a,b)), the numbers int u d||R_i|| exist and converge to
    b M^nu(T) - J.  The integral over [a,b) is taken with respect to
    alpha = L^1 restricted [a,b], as in
    [federer_4_2_26_variation_identity]. *)
Theorem federer_4_2_26_variation_limit (a b:R):
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  (forall x,smooth_compact_carrier K x->a<u x<b)->a<b->
  exists J:R,
    is_measure_integral (nu_layer_alpha a b)
      (real_total_integrand
        (left_half_open_integrand a b nu_variation_profile_limit)) J%:E/\
    measure_almost_everywhere_on L1 `]a,b[ [set r|exists S:C m,
      IFIn CC m S/\(forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
        (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)]/\
    (forall r (S:C m),IFIn CC m S->
      (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
        (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
      (nu_variation_profile_limit r)%:E=Mnu m S)/\
    (exists c:nat->R,forall i,
      is_measure_integral (@NormalisedCurrent.measure R h2 n m U hU
        (Rs i) (hRr i)) (real_total_integrand (fun x:UT=>u (set_val x)))
        (c i)%:E)/\
    forall c:nat->R,(forall i,
      is_measure_integral (@NormalisedCurrent.measure R h2 n m U hU
        (Rs i) (hRr i)) (real_total_integrand (fun x:UT=>u (set_val x)))
        (c i)%:E)->
    extended_order_limit (fun i=>(c i)%:E) (b*fine (Mnu m T)-J)%:E.
Proof.
move=>happ hMT hu hab.
have [hRI [hB [hF [hMup hMlow]]]]:=happ.
have hab':a<=b by exact:ltW.
have hma:=nu_layer_alpha_measure a b.
have hL1m:=lebesgue_scalar_is_measure R.
have hRect i:RectIn K m (Rs i):=integral_current_is_rectifiable_supported
  (hRI i).
have hw:continuous ((fun x:UT=>u (set_val x)):UT->real_line_metric R).
  move=>x.
  exact (@continuous_comp UT XT (real_line_metric R) (fun z=>(set_val z:XT))
    u x (@set_type_val_continuous XT U x) (@hcont hLip (set_val x))).
have hc i:exists c:R,is_measure_integral
    (@NormalisedCurrent.measure R h2 n m U hU (Rs i) (hRr i))
    (real_total_integrand (fun x:UT=>u (set_val x))) c%:E.
  have hw':continuous ((fun x:UT=>u (set_val x)):UT->R^o) by exact:hw.
  have hcp:@compact XT (spt m (Rs i)).
    exact:(current_support_compact_bound
      (rectifiable_current_support (hRect i))).
  exact:(@current_compact_variation_continuous_integral R h2 n m U hU
    (Rs i) (hRr i) (rectifiable_current_finite_mass (hRect i)) hcp _ hw').
have [cs hcs]:=choice hc.
pose f i:=real_total_integrand (left_half_open_integrand a b (fun r=>g i r)).
have hJex i:exists J:R,is_measure_integral (nu_layer_alpha a b) (f i) J%:E
    /\cs i=b*fine (M m (Rs i))-J.
  exact:(federer_4_2_26_variation_identity hLip (hRect i) hab' hu (hcs i)).
have [Js hJs]:=choice hJex.
have hfm i:is_measure_measurable_function (nu_layer_alpha a b) (f i).
  exact:(hJs i).1.1.
have hMTf:Mnu m T \is a fin_num by rewrite ge0_fin_numE ?nu_mass_ge0.
have hT0:0<=fine (Mnu m T) by exact/fine_ge0/nu_mass_ge0.
have [N0 hN0]:=hMup 1 ltr01.
pose B:=fine (Mnu m T)+1.
have hgB i r:(N0<=i)%N->0<=g i r<=B.
  move=>hi; apply/andP; split; first exact/fine_ge0/current_mass_nonnegative.
  have hRf:=rectifiable_current_finite_mass (hRect i).
  have hle:(M m (res u hLip m (Rs i) (hRr i) r)<=M m (Rs i))%E.
    rewrite -(nu_sublevel_mass_split hLip (hRr i) r); apply:leeDl.
    exact:current_mass_nonnegative.
  have hrf:M m (res u hLip m (Rs i) (hRr i) r) \is a fin_num.
    by rewrite ge0_fin_numE ?current_mass_nonnegative // (le_lt_trans hle hRf).
  have h1:(M m (Rs i)<=B%:E)%E by rewrite /B EFinD fineK //; exact:hN0.
  by rewrite -lee_fin fineK //; exact:le_trans hle h1.
have hB0:0<B by rewrite /B; lra.
pose fs k:=f (N0+k)%N.
pose hd:=partial_function_total (fun _:R=>(B%:E:extended_real_line R)).
have hdI:=finite_measure_constant_integral hma B (nu_layer_alpha_total hab').
have hdS:is_measure_summable (nu_layer_alpha a b) hd by exists (B*(b-a)).
have hdom k:measure_almost_everywhere (nu_layer_alpha a b)
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (fs k)) hd).
  apply:(measure_almost_everywhere_mono hma _
    (measure_almost_everywhere_true hma))=>r _.
  exists (`|left_half_open_integrand a b (fun r=>g (N0+k)%N r) r|)%:E.
  exists B%:E; split.
    exists (left_half_open_integrand a b (fun r=>g (N0+k)%N r) r)%:E.
    by split; [exact/real_total_integrand_graph|rewrite abse_EFin].
  split; first exact:erefl.
  rewrite lee_fin /left_half_open_integrand.
  case:ifP=>_; last by rewrite normr0 ltW.
  have /andP[h0 h1]:=hgB (N0+k)%N r (leq_addr _ _).
  by rewrite ger0_norm.
have [hGae hGam]:=federer_4_2_26_sublevel_limits hLip hKC hRI hRr hDr hT hTK
  hMT hB hF hMup hu hab.
have hL1a:=(measure_almost_everywhere_on_implication _ _ _).1 hGae.
have hL1b:measure_almost_everywhere L1 [set r|r!=a].
  have hs:(L1 `[a,a]=0)%E by rewrite lebesgue_scalar_segment // subrr.
  apply/eqP; rewrite eq_le (measure_nonnegative hL1m) andbT -hs.
  apply:(measure_mono hL1m)=>r /negP/negPn/eqP->.
  by rewrite /= in_itv /= lexx.
have:=measure_almost_everywhere_and hL1m hL1a hL1b.
set Q:=(_ `&` _)=>hQ.
have hQ0:(L1 (~` Q)=0)%E:=hQ.
have hQa:measure_almost_everywhere (nu_layer_alpha a b) Q.
  apply/eqP; rewrite eq_le (measure_nonnegative hma) andbT -hQ0.
  rewrite /nu_layer_alpha /measure_restrict.
  exact:(measure_mono hL1m (@subIsetr _ _ _)).
have hconv r:Q r->forall e:R,0<e->exists N:nat,forall k,(N<=k)%N->
    `|left_half_open_integrand a b (fun r=>g (N0+k)%N r) r-
      left_half_open_integrand a b nu_variation_profile_limit r|<e.
  move=>[hG hra] e he; rewrite /left_half_open_integrand.
  case:ifP=>hr; last by exists 0%N=>k _; rewrite subrr normr0.
  have hrab:`]a,b[ r.
    by move/andP:hr=>[har hrb]; rewrite /= in_itv /= hrb andbT lt_def hra har.
  have [S [hS [hSc _]]]:=hGam r (hG hrab).
  have [_ [hlim ->]]:=
    nu_variation_profile_limit_mass hRI hMT hF hMup hS hSc.
  have [N hN]:=hlim e he.
  by exists N=>k hk; apply:hN; exact:leq_trans hk (leq_addl _ _).
have hl:measure_almost_everywhere (nu_layer_alpha a b)
    (partial_extended_convergence_locus fs (real_total_integrand
      (left_half_open_integrand a b nu_variation_profile_limit))).
  apply:(measure_almost_everywhere_mono hma _ hQa)=>r hr.
  exists (fun k=>(left_half_open_integrand a b (fun r=>g (N0+k)%N r) r)%:E).
  exists (left_half_open_integrand a b nu_variation_profile_limit r)%:E.
  split; first by move=>k; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  exact:(real_error_extended_order_limit (hconv r hr)).
have hgs:=measurable_partial_upper_limit hma (fun k=>hfm (N0+k)%N)
  (PartialFunctionUpperLimit.laws fs).
have hGm:is_measure_measurable_function (nu_layer_alpha a b)
    (real_total_integrand
      (left_half_open_integrand a b nu_variation_profile_limit)).
  apply:(measurable_function_almost_equal hma hgs).
  apply:(measure_almost_everywhere_mono hma _ hQa)=>r hr.
  exists (left_half_open_integrand a b nu_variation_profile_limit r)%:E.
  split; last exact/real_total_integrand_graph.
  apply:(@nu_upper_limit_graph R R (fun k r=>left_half_open_integrand a b
    (fun r=>g (N0+k)%N r) r) _ r _ (PartialFunctionUpperLimit.laws fs)).
  exact:(real_error_extended_order_limit (hconv r hr)).
have [as_ [es [J [has [hJ [_ [_ hlimJ]]]]]]]:=
  measure_bounded_convergence hma hdS (fun k=>hfm (N0+k)%N) hGm hdom hl.
exists J; split=>//; split.
  apply/measure_almost_everywhere_on_implication.
  apply:(measure_almost_everywhere_mono hL1m _ hL1a)=>r hr hrab.
  have [S [hS [hSc _]]]:=hGam r (hr hrab).
  by exists S.
split.
  move=>r S hS hSc.
  have [hSf [_ ->]]:=nu_variation_profile_limit_mass hRI hMT hF hMup hS hSc.
  by rewrite fineK.
split; first by exists cs.
move=>c hc'.
have hci i:c i=b*fine (M m (Rs i))-Js i.
  have [J' [hJ' ->]]:=
    federer_4_2_26_variation_identity hLip (hRect i) hab' hu (hc' i).
  by have [->]:=measure_integral_unique hJ' (hJs i).1.
have hJk k:as_ k=Js (N0+k)%N.
  by have [->]:=measure_integral_unique (has k) (hJs (N0+k)%N).1.
have hup':forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=(fine (Mnu m T))%:E+e%:E)%E by rewrite fineK.
have hlow':forall t,(t<(fine (Mnu m T))%:E)%E->exists N:nat,forall i,
    (N<=i)%N->(t<M m (Rs i))%E by rewrite fineK.
have hMlim:forall e:R,0<e->exists N:nat,forall k,(N<=k)%N->
    `|fine (M m (Rs (N0+k)%N))-fine (Mnu m T)|<e.
  move=>e he.
  have [N hN]:=nu_fine_eventual_limit hup' hlow' he.
  by exists N=>k hk; apply:hN; exact:leq_trans hk (leq_addl _ _).
apply:(@extended_order_limit_of_shift R _ _ N0).
apply:real_error_extended_order_limit=>e he.
have [N hN]:=nu_eps_affine b hMlim (nu_order_limit_eps hlimJ) he.
by exists N=>k hk; rewrite hci -hJk; exact:hN.
Qed.
End NuVariationLimit.
