(** Federer (1969), 4.2.26, p. 429: "hence there exists a current Z_r
    in F_(m,C)(U) with (Z_r)^nu = <(T)^nu, u, r+> and lim_(i -> oo)
    F^nu_C(Z_r - <R_i, u, r+>) = 0.  We conclude that ...".  Proof
    details supplied for the conclusion: for L^1 almost all r, every
    slice <R_i, u, r+> has finite mass (4.2.1), hence is rectifiable
    and supported in C (it equals d(R_i restricted E_r) - (dR_i)
    restricted E_r, and R_i restricted E_r is a normal rectifiable
    current, 4.2.16(2)); the lower semicontinuity of M^nu (p. 427)
    then gives M^nu<(T)^nu, u, r+> = M^nu(Z_r) <= liminf_(i -> oo)
    M<R_i, u, r+>.  Endpoint [nu_slice_mass_liminf_ae]. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentVariationSubadditive
  CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentFiniteMassRepresentation CurrentSlicesUP CurrentSliceFlatLength
  CurrentSliceNormal NormalCurrentsUP RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentAlgebra RectifiableCurrentNegate
  AdmissibleDeformationRectifiableIndex FlatChainLocalisationTransfer
  IntegralCurrentClassesUP IntegralCurrentInclusions LebesgueScalarMeasure
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuSlice FlatChainsModNuBoundaryApprox
  FlatChainsModNuSublevelLimit FlatChainsModNuSliceLimit.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSliceMassLimit.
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
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation bd p T:=(@current_boundary R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation Rect p T:=(@is_rectifiable_current R h2 n U hU p T).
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

(** Source for [nu_slice_rect_in]: Federer 4.2.26, p. 429, "<R_i, u,
    r+>", with 4.2.1, p. 395 (<R_i, u, r+> = d(R_i restricted E_r) -
    (dR_i) restricted E_r) and 4.2.16(2), p. 413.  Supporting lemma
    (proof detail supplied): for R_i in I_(m,K)(U) with M<R_i, u, r+> <
    oo, the slice is rectifiable and supported in C (K c Int C), as in
    [nu_flat_slice_point]. *)
Lemma nu_slice_rect_in i r:
  IntgIn K j.+1 (Rs i)->(M j (slice i r)< +oo)%E->RectIn CC j (slice i r).
Proof.
move=>[hRK hBK] hsl.
set sl:=slice i r.
have hE x:smooth_compact_carrier K x->u x<=r->
    Int (smooth_compact_carrier CC) x.
  by move=>hx _; exact: hKC.
set rS:=res u hLip j.+1 (Rs i) (hRr i) r.
set rB:=res u hLip j (bd j (Rs i)) (hBr i) r.
have eB:rB=bd j rS-sl:=nu_flat_sublevel_boundary hLip (hRr i) (hBr i) r.
have hrB:RectIn CC j rB:=nu_flat_sublevel_rect_in hLip (hBr i) hBK hE.
have hMB:(M j rB<=M j (bd j (Rs i)))%E.
  exact: (@current_sublevel_restriction_mass_le R h2 n j U hU u (hcont hLip)
    (bd j (Rs i)) (hBr i) r).
have hbdF:(M j (bd j rS)< +oo)%E.
  have ->:bd j rS=rB+sl by rewrite eB subrK.
  apply: le_lt_trans (current_mass_subadditive _ _) _.
  exact: lte_add_pinfty (le_lt_trans hMB (rectifiable_current_finite_mass
    hBK)) hsl.
have hrSspt:spt j.+1 rS `<=` smooth_compact_carrier K.
  move=>x hx; apply: (rectifiable_current_support hRK).
  exact: current_measurable_restriction_support_subset hx.
have hNrS:@is_normal_current R h2 n U hU j.+1 rS.
  split; last exact: (@current_support_compact_bound R h2 n j.+1 U hU K).
  split; first exact: current_measurable_restriction_representable.
  change (reprC j (bd j rS)); exact: current_finite_mass_representation.
have hRrS:Rect j.+1 rS by apply: (nu_flat_sublevel_rect hLip); exists K.
have hbdS:RectIn CC j (bd j rS).
  apply: (@rectifiable_current_interior_index R h2 n U hU j CC).
    exact: (@flat_chain_localisation_open_boundary_rectifiable R h2 n U hU j
      rS hNrS hRrS).
  move=>x hx; apply: hKC; apply: hrSspt.
  exact: current_boundary_support_subset hx.
have ->:sl=bd j rS-rB by rewrite eB opprB addrC subrK.
apply: rectifiable_current_add=>//.
exact: rectifiable_current_negate.
Qed.

(** Source for [nu_slice_mass_finite_ae]: Federer 4.2.26, p. 429,
    "<R_i, u, r+>", with 4.2.1, p. 395 (M<T, u, r+> < oo for L^1 almost
    all r when T is normal).  Supporting lemma: for L^1 almost all r,
    M<R_i, u, r+> < oo for every i (countable intersection). *)
Lemma nu_slice_mass_finite_ae:
  (forall i,IntgIn K j.+1 (Rs i))->
  measure_almost_everywhere L1 [set r|forall i,(M j (slice i r)< +oo)%E].
Proof.
move=>hRI; have hL:=lebesgue_scalar_is_measure R.
have hP i:measure_almost_everywhere L1 [set r|(M j (slice i r)< +oo)%E].
  have hN:=(integral_current_normal_supported (hRI i)).1.
  have e1:hN.1.1=hRr i by exact: Prop_irrelevance.
  have e2:hN.1.2=hBr i by exact: Prop_irrelevance.
  by rewrite -e1 -e2; exact: current_slice_plus_mass_finite_ae.
apply: (measure_almost_everywhere_mono hL _
  (measure_almost_everywhere_countable hL (countableP setT)
    (fun i _=>hP i))).
by move=>r hr i; exact: (hr i I).
Qed.

(** Source for [nu_slice_mass_liminf_ae]: Federer 4.2.26, p. 429,
    "hence there exists a current Z_r ... with (Z_r)^nu = <(T)^nu, u,
    r+> and lim F^nu_C(Z_r - <R_i, u, r+>) = 0.  We conclude that".
    Supporting lemma (proof detail supplied): for L^1 almost all r in
    (a,b), M^nu<(T)^nu, u, r+> <= liminf_(i -> oo) M<R_i, u, r+>, stated
    with eventual strict lower bounds; hypotheses of
    [federer_4_2_26_slice_limit]. *)
Lemma nu_slice_mass_liminf_ae (a b:R):
  (Mnu j.+1 T< +oo)%E->(Mnu j (bd j T)< +oo)%E->
  nu_approximating_sequence nu K T Rs->
  nu_approximating_sequence nu K (bd j T) Qs->
  (forall N,(\sum_(i<N) Fnu K j (Qs i-bd j (Rs i))<=1%:E)%E)->
  (forall x,smooth_compact_carrier K x->a<u x<b)->a<b->
  measure_almost_everywhere L1 [set r|a<r<b->
    forall t,(t<Mnu j (Sl r))%E->
    exists N:nat,forall i,(N<=i)%N->(t<M j (slice i r))%E].
Proof.
move=>hMT hMB happT happB hser hab hlt.
have hL:=lebesgue_scalar_is_measure R.
have hZ:=federer_4_2_26_slice_limit hLip hKC hT hTK hRr hDr hQr hEr hBr hGr
  hMT hMB happT happB hser hab hlt.
move/measure_almost_everywhere_on_implication: hZ=>hZ.
have hF:=nu_slice_mass_finite_ae happT.1.
apply: (measure_almost_everywhere_mono hL _
  (measure_almost_everywhere_and hL hZ hF)).
move=>r [hZr hFr] hr t ht.
have hr':`]a,b[ r by rewrite /= in_itv.
have [Z [hZC [hZc hZl]]]:=hZr hr'.
apply: (nu_mass_liminf_lower (Y:=fun i=>slice i r) hZC).
- by move=>i; exact: nu_slice_rect_in (happT.1 i) (hFr i).
- move=>e he; have [N hN]:=hZl e he; exists N=>i hi.
  by rewrite -opprB nu_flat_size_opp; exact: hN.
by rewrite -(federer_4_2_26_mass_congruence hZc) in ht.
Qed.

End NuSliceMassLimit.
