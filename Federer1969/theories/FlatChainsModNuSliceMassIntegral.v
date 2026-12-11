(** Federer (1969), 4.2.26, p. 429, last assertion: "We conclude that,
    whenever -oo <= a < b <= oo,
      int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= Lip(u) ||T||^nu{x: a < u(x)
      < b}."
    (printed "{x: a < x < b}", a misprint).  Endpoint
    [federer_4_2_26_slice_mass_integral].  Federer gives no argument;
    the proof details supplied are: for real a < a' < b' < b, Fatou's
    lemma for upper integrals ([nu_upper_fatou]) with M^nu<(T)^nu, u, r+>
    <= liminf M<R_i, u, r+> for almost all r
    ([nu_slice_mass_liminf_ae]), the estimate of 4.2.1 for each R_i
    ([current_slice_plus_extended_interval_upper_integral]),
    ||R_i||{a' < u < b'} <= ||R_i||{a' <= u <= b'} and limsup
    ||R_i||{a' <= u <= b'} <= ||T||^nu{a' <= u <= b'}
    ([nu_variation_closed_eventual]); then a' -> a, b' -> b
    ([nu_upper_integral_exhaustion]). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentSlicesUP CurrentSliceMonotoneIntegral CurrentSliceNormal
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  LebesgueScalarMeasure AdmissibleDeformationPushforward
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuSplit FlatChainsModNuSublevelSplit
  FlatChainsModNuWeakVariation FlatChainsModNuVariationMeasure
  FlatChainsModNuSliceLimit
  FlatChainsModNuUpperFatou FlatChainsModNuVariationClosed
  FlatChainsModNuSliceMassLimit FlatChainsModNuIntervalExhaustion.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  MeasureIntegralBounds MeasureSubsetIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSliceMassIntegral.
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
Local Notation bd p T:=(@current_boundary R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation nuvar p T:=(@nu_variation R h2 n U hU nu p T).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable j:nat.
Variable T:C j.+1.
Hypothesis hT:GIF j.+1 T.
Hypothesis hTK:forall x,spt j.+1 T x->Int (smooth_compact_carrier K) x.
Variables (Rs:nat->C j.+1) (Qs:nat->C j).
Variable hRr:forall i,reprC j.+1 (Rs i).
Variable hDr:forall i,reprC j.+1 (Rs i.+1-Rs i).
Variable hQr:forall i,reprC j (Qs i).
Variable hEr:forall i,reprC j (Qs i.+1-Qs i).
Variable hBr:forall i,reprC j (bd j (Rs i)).
Variable hGr:forall i,reprC j (Qs i-bd j (Rs i)).
Local Notation slice i r:=(@current_slice_plus R h2 n j U hU u (hcont hLip)
  (Rs i) (hRr i) (hBr i) r).
Local Notation Sl r:=(@nu_slice_representative R h2 n U hU nu j u r T).
Local Notation Lu:=(metric_lipschitz_constant hLip).
Local Notation uT:=(fun x:UT=>u (set_val x)).
Local Notation phi:=(nu_weak_variation_measure hRr).

(** Source for [nu_lipschitz_compact_bound]: Federer 4.2.26, p. 427,
    "taking -oo < a < inf u(K) <= sup u(K) < b" (used again on p. 429);
    supporting lemma: a Lipschitzian u is bounded on the compact set K
    (2.2.3, 2.2.7). *)
Lemma nu_lipschitz_compact_bound:
  exists c:R,forall x,smooth_compact_carrier K x->`|u x|<=c.
Proof.
have [c hc]:=admissible_compact_norm_bound (smooth_compact_is_compact K).
have [L0 [_ [hL0 hL]]]:=hLip.
exists (`|u 0|+L0*c)=>x hx.
have h1:=hL x 0 I I; rewrite real_line_metric_distanceE in h1.
have e0:mdist (x:XT) (0:XT)=NX x by change (NX (x-0)=NX x); rewrite subr0.
rewrite e0 in h1.
have h2':=ler_wpM2l hL0 (hc x hx).
have:=ler_normD (u x-u 0) (u 0); rewrite subrK=>h3.
lra.
Qed.

(** Source for [nu_slice_mass_band_bound]: Federer 4.2.26, p. 429, "We
    conclude that ... int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= Lip(u)
    ||T||^nu{x: a < u(x) < b}".  Supporting lemma (proof detail
    supplied): for real a', b' and every set V of U containing {x:
    a' <= u(x) <= b'}, int*_(a',b') M^nu<(T)^nu, u, r+> dL^1 r <=
    Lip(u) ||T||^nu(V); Fatou for upper integrals, 4.2.1 for R_i and
    limsup ||R_i||{a' <= u <= b'} <= ||T||^nu{a' <= u <= b'}. *)
Lemma nu_slice_mass_band_bound (a' b':R) (V:set UT):
  (Mnu j.+1 T< +oo)%E->(Mnu j (bd j T)< +oo)%E->
  nu_approximating_sequence nu K T Rs->
  nu_approximating_sequence nu K (bd j T) Qs->
  (forall N,(\sum_(i<N) Fnu K j (Qs i-bd j (Rs i))<=1%:E)%E)->
  [set x:UT|a'<=uT x<=b'] `<=` V->
  (measure_subset_upper_integral L1
    (current_slice_monotone_extended_interval a'%:E b'%:E)
    (partial_function_total (fun r=>Mnu j (Sl r)))<=Lu%:E*phi V)%E.
Proof.
move=>hMT hMB happT happB hser hV.
have hL:=lebesgue_scalar_is_measure R.
have [hm [_ [_ htot]]]:=
  federer_4_2_26_variation_measure_total hRr hT hTK happT hMT.
have hLu:=metric_lipschitz_constant_nonnegative hLip.
have ev:phi V=(fine (phi V))%:E.
  apply: (@nu_ereal_real_le R _ (fine (Mnu j.+1 T))
    (measure_nonnegative hm V)).
  rewrite fineK; last by rewrite ge0_fin_numE // -htot measure_nonnegative.
  by rewrite -htot; exact: measure_mono.
set v:=fine (phi V) in ev.
pose Fcl:=~` ([set x:UT|uT x<a'] `|` [set x:UT|b'<uT x]).
have hFV:Fcl `<=` V.
  move=>x hx; apply: hV; rewrite /=; apply/andP; split.
    by rewrite leNgt; apply/negP=>h; apply: hx; left.
  by rewrite leNgt; apply/negP=>h; apply: hx; right.
have hFo:open (~` Fcl).
  have ho1:=(nu_level_open U hLip a').1; have ho2:=(nu_level_open U hLip b').2.
  by rewrite setCK; exact: openU ho1 ho2.
have [c hc]:=nu_lipschitz_compact_bound.
pose a0:=a' - `|a'| - `|c| - 1; pose b0:=b' + `|b'| + `|c| + 1.
have ha'1:=ler_norm a'; have ha'2:=ler_norm (-a'); rewrite normrN in ha'2.
have hb'1:=ler_norm b'; have hb'2:=ler_norm (-b'); rewrite normrN in hb'2.
have hc1:=ler_norm c; have hc0:=normr_ge0 c.
have hK x:smooth_compact_carrier K x->a0<u x<b0.
  move=>hx; have:=hc x hx; rewrite ler_norml=>/andP[k1 k2].
  by apply/andP; split; rewrite /a0 /b0; lra.
have hab0:a0<b0 by rewrite /a0 /b0; lra.
have hG:=nu_slice_mass_liminf_ae hLip hKC hT hTK hRr hDr hQr hEr hBr hGr
  hMT hMB happT happB hser hK hab0.
rewrite ev -EFinM; apply/lee_addgt0Pr=>e he.
have hL1:0<Lu+1 by lra.
pose d:=e/(Lu+1).
have hd:0<d by exact: divr_gt0.
have hLd:Lu*d<=e.
  have ed:(Lu+1)*d=e by rewrite /d mulrC divfK // gt_eqF.
  by move: ed; rewrite mulrDl mul1r=>ed; lra.
have [N0 hN0]:=nu_variation_closed_eventual hRr hT hTK happT hMT hFo hd.
rewrite -EFinD.
have hFa:=@nu_upper_fatou R (real_line_metric R) L1 hL _ _
  (fun i r=>M j (slice i r)) (fun r=>nu_mass_ge0 nu (Sl r))
  (fun i r=>current_mass_nonnegative _).
apply: hFa.
  apply: (measure_almost_everywhere_mono hL _ hG)=>r hr hA t ht.
  apply: (hr _ t ht); move: hA.
  rewrite /current_slice_monotone_extended_interval /= !lte_fin.
  by move=>/andP[k1 k2]; apply/andP; split; rewrite /a0 /b0; lra.
move=>N; exists (maxn N N0); split; first exact: leq_maxl.
set i:=maxn N N0.
have hN:=(integral_current_normal_supported (happT.1 i)).1.
have h41:(measure_subset_upper_integral L1
    (current_slice_monotone_extended_interval a'%:E b'%:E)
    (partial_function_total (fun r=>M j (slice i r)))<=
  Lu%:E*@NormalisedCurrent.measure R h2 n j.+1 U hU (Rs i) (hRr i)
    (current_slice_monotone_extended_band uT a'%:E b'%:E))%E.
  have e1:hN.1.1=hRr i by exact: Prop_irrelevance.
  have e2:hN.1.2=hBr i by exact: Prop_irrelevance.
  rewrite -e1 -e2.
  exact: current_slice_plus_extended_interval_upper_integral.
apply: le_trans h41 _.
have hmi:=nu_variation_measure hRr i.
have hBF:(@NormalisedCurrent.measure R h2 n j.+1 U hU (Rs i) (hRr i)
    (current_slice_monotone_extended_band uT a'%:E b'%:E)<=(v+d)%:E)%E.
  apply: (@le_trans _ _
    (@NormalisedCurrent.measure R h2 n j.+1 U hU (Rs i) (hRr i) Fcl)).
    apply: measure_mono=>// x hx.
    have /andP[k1 k2]:(a'%:E<(u (set_val x))%:E<b'%:E)%E:=hx.
    rewrite !lte_fin in k1 k2.
    move=>[h|h]; rewrite /= in h; first by have:=lt_trans k1 h; rewrite ltxx.
    by have:=lt_trans h k2; rewrite ltxx.
  apply: le_trans (hN0 i (leq_maxr _ _)) _.
  rewrite EFinD -ev leeD2r //; exact: measure_mono.
apply: le_trans (lee_wpmul2l _ hBF) _; first by rewrite lee_fin.
by rewrite -EFinM lee_fin mulrDr lerD2l.
Qed.

(** Source for [federer_4_2_26_slice_mass_integral]: Federer 4.2.26,
    p. 429, "We conclude that, whenever -oo <= a < b <= oo,
    int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= Lip(u) ||T||^nu{x: a < x < b}"
    (read {x: a < u(x) < b}; misprint).  Direct formalisation under the
    hypotheses of p. 429 as in [federer_4_2_26_slice_limit] (m = j + 1 >
    0, N^nu(T) < oo stated as M^nu(T) < oo and M^nu(dT) < oo, spt T c
    Int K, the R_i, Q_i approximating T, dT with sum F^nu_K(Q_i - dR_i)
    <= 1); <(T)^nu, u, r+> is represented by
    [nu_slice_representative], ||T||^nu is [nu_variation], the upper
    integral over the extended interval and the band {a < u < b} are
    those of 4.2.1 ([current_slice_plus_extended_interval_upper_integral]).
    Proof details supplied: [nu_slice_mass_band_bound] for real a < a',
    b' < b with V = {a < u < b}, then [nu_upper_integral_exhaustion]. *)
Theorem federer_4_2_26_slice_mass_integral (a b : \bar R):
  (Mnu j.+1 T< +oo)%E->(Mnu j (bd j T)< +oo)%E->
  nu_approximating_sequence nu K T Rs->
  nu_approximating_sequence nu K (bd j T) Qs->
  (forall N,(\sum_(i<N) Fnu K j (Qs i-bd j (Rs i))<=1%:E)%E)->
  (a<b)%E->
  (measure_subset_upper_integral L1
    (current_slice_monotone_extended_interval a b)
    (partial_function_total (fun r=>Mnu j (Sl r)))<=
   Lu%:E*nuvar j.+1 T (current_slice_monotone_extended_band uT a b))%E.
Proof.
move=>hMT hMB happT happB hser hab.
rewrite (nu_variationE hRr hT hMT hTK happT).
have [hm [_ [_ htot]]]:=
  federer_4_2_26_variation_measure_total hRr hT hTK happT hMT.
set V:=current_slice_monotone_extended_band uT a b.
have ev:phi V=(fine (phi V))%:E.
  apply: (@nu_ereal_real_le R _ (fine (Mnu j.+1 T))
    (measure_nonnegative hm V)).
  rewrite fineK; last by rewrite ge0_fin_numE // -htot measure_nonnegative.
  by rewrite -htot; exact: measure_mono.
rewrite ev -EFinM.
apply: (nu_upper_integral_exhaustion (lebesgue_scalar_is_measure R)
  (fun r=>nu_mass_ge0 nu (Sl r)) hab)=>a' b' ha' hb'.
rewrite EFinM -ev.
apply: (nu_slice_mass_band_bound hMT hMB happT happB hser)=>x /andP[k1 k2].
have hx:(a<(u (set_val x))%:E<b)%E.
  apply/andP; split; first by apply: lt_le_trans ha' _; rewrite lee_fin.
  by apply: le_lt_trans hb'; rewrite lee_fin.
exact: hx.
Qed.

End NuSliceMassIntegral.
