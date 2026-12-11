(** Federer (1969), 4.2.26, pp. 427-428: for an approximating sequence
    R_i of T, a Lipschitzian u, E_r = {x: u(x) <= r} and an F^nu_C limit
    S_r of R_i restricted E_r, "M^nu(S_r) >= M^nu(T) - M^nu(T - S_r) >=
    M^nu(T) - liminf M(R_i - R_i restricted E_r) = limsup g_i(r)" (p. 427)
    holds with equality throughout; in particular M^nu(T) = M^nu(S_r) +
    M^nu(T - S_r) ([nu_sublevel_complement_mass]), and M(R_i - R_i
    restricted E_r) -> M^nu(T - S_r).  These facts underlie the splitting
    of p. 428. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone FlatChainsModNuSize
  FlatChainsModNuSlice FlatChainsModNuCongruence FlatChainsModNuInterior
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuSublevelLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSublevelComplement.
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
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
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
Hypothesis hRI:forall i,IntgIn K m (Rs i).
Variable hRr:forall i,reprC m (Rs i).
Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.

(** Source for [nu_sublevel_complement_mass]: Federer 4.2.26, p. 427,
    "M^nu(S_r) >= M^nu(T) - M^nu(T - S_r) >= M^nu(T) - liminf M(R_i -
    R_i restricted E_r) = limsup g_i(r)" together with "g_i(r) ->
    M^nu(S_r)": the inequalities are equalities, which p. 428 uses in
    "||T||^nu = ||S_r||^nu + ||T - S_r||^nu".  Supporting lemma: for every
    F^nu_C limit S of R_i restricted E_r, M^nu(T) = M^nu(S) + M^nu(T - S),
    M^nu(T - S) < oo, and M(R_i - R_i restricted E_r) -> M^nu(T - S) (by
    eventual bounds on both sides). *)
Lemma nu_sublevel_complement_mass r (S:C m):
  (Mnu m T< +oo)%E->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  IFIn CC m S->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
  (Mnu m T=Mnu m S+Mnu m (T-S))%E/\(Mnu m (T-S)< +oo)%E/\
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i-res u hLip m (Rs i) (hRr i) r)<=Mnu m (T-S)+e%:E)%E)/\
  (forall t,(t<Mnu m (T-S))%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (Rs i-res u hLip m (Rs i) (hRr i) r))%E).
Proof.
move=> hMT hRF hRM hS hSlim.
have [hSf [hupS hlowS]]:=
  nu_sublevel_mass_limit hKC hRI hT hTK hMT hRF hRM hS hSlim.
pose g i:=res u hLip m (Rs i) (hRr i) r.
have hopp E (A:C m):Fnu E m (-A)=Fnu E m A.
  exact: (@nu_flat_size_opp R h2 n U hU E nu m A).
have hsplit i:(M m (g i)+M m (Rs i-g i)=M m (Rs i))%E.
  exact: nu_sublevel_mass_split.
have hg0 i:=@current_mass_nonnegative R h2 n m U hU (g i).
have hh0 i:=@current_mass_nonnegative R h2 n m U hU (Rs i-g i).
have hRf i:M m (Rs i)\is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact: (rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (hRI i))).
have hgf i:M m (g i)\is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans (_:M m (Rs i)< +oo)%E.
    by rewrite -(hsplit i) leeDl.
  by rewrite ltey_eq hRf.
have hhf i:M m (Rs i-g i)\is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans (_:M m (Rs i)< +oo)%E.
    by rewrite -(hsplit i) leeDr.
  by rewrite ltey_eq hRf.
have hTK':IFIn K m T:=federer_4_2_26_interior_integral_flat hT hTK.
have hKC':smooth_compact_carrier K `<=` smooth_compact_carrier CC.
  by move=> x hx; exact: (norm_domain_interior_member hNX (hKC hx)).
have hTC:IFIn CC m T:=integral_flat_current_compact_monotone hKC' hTK'.
have hTS:IFIn CC m (T-S):=integral_flat_current_subtract_supported hTC hS.
have hlowTS:forall t,(t<Mnu m (T-S))%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (Rs i-g i))%E.
  apply: nu_mass_liminf_lower hTS
    (fun i=>(nu_sublevel_rect hLip hKC hRI hRr i r).2) _.
  move=> e he.
  have he2:0<e/2 by rewrite divr_gt0.
  have [N2 hN2]:=hRF _ he2; have [N3 hN3]:=hSlim _ he2.
  exists (maxn N2 N3)=> i hi.
  have ->:Rs i-g i-(T-S)=(Rs i-T)+(S-g i).
    by rewrite opprB addrACA [RHS]addrACA [- T + _]addrC.
  apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu CC m _ _) _.
  have hm:=@nu_flat_size_mono R h2 n U hU nu K CC m (Rs i-T) hKC'.
  have h2':(Fnu K m (Rs i-T)<=(e/2)%:E)%E.
    by apply: hN2; exact: leq_trans (leq_maxl _ _) hi.
  have h3:(Fnu CC m (S-g i)<(e/2)%:E)%E.
    by apply: hN3; exact: leq_trans (leq_maxr _ _) hi.
  have ->:e=e/2+e/2 by field.
  by rewrite EFinD; apply: le_lt_trans (leeD (le_trans hm h2') (lexx _)) _;
    rewrite lteD2lE.
have hMT0:=@nu_mass_ge0 R h2 n U hU nu m T.
have hS0:=@nu_mass_ge0 R h2 n U hU nu m S.
have hTS0:=@nu_mass_ge0 R h2 n U hU nu m (T-S).
have hMTf:Mnu m T\is a fin_num by rewrite ge0_fin_numE.
have hSff:Mnu m S\is a fin_num by rewrite ge0_fin_numE.
pose al:=fine (Mnu m T); pose si:=fine (Mnu m S).
have eal:Mnu m T=al%:E by rewrite /al fineK.
have esi:Mnu m S=si%:E by rewrite /si fineK.
(* eventual upper bound of M(R_i - g_i) *)
have hup e:0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i-g i)<=(al-si+e)%:E)%E.
  move=> he; have he2:0<e/2 by rewrite divr_gt0.
  have [N2 hN2]:=hRM _ he2.
  have hlt:((si-e/2)%:E<Mnu m S)%E by rewrite esi lte_fin; lra.
  have [N3 hN3]:=hlowS _ hlt.
  exists (maxn N2 N3)=> i hi.
  have hRi:=hN2 _ (leq_trans (leq_maxl _ _) hi).
  have hgi:=hN3 _ (leq_trans (leq_maxr _ _) hi).
  rewrite -(hsplit i) eal in hRi.
  rewrite -(fineK (hgf i)) -(fineK (hhf i)) -EFinD -EFinD lee_fin in hRi.
  rewrite -(fineK (hgf i)) lte_fin in hgi.
  rewrite -(fineK (hhf i)) lee_fin; lra.
have hTSle e:0<e->(Mnu m (T-S)<=(al-si+e)%:E)%E.
  by move=> he; apply: nu_mass_le_eventual_bound hlowTS (hup e he).
have hTSf:Mnu m (T-S)\is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans (hTSle 1 ltr01)) ?ltry.
pose ta:=fine (Mnu m (T-S)).
have eta:Mnu m (T-S)=ta%:E by rewrite /ta fineK.
have hta:ta<=al-si.
  apply/ler_addgt0Pr=> e he; have:=hTSle e he.
  by rewrite eta lee_fin.
have hsub:(Mnu m T<=Mnu m S+Mnu m (T-S))%E.
  have hSG:GIF m S by exists CC.
  have hTSG:GIF m (T-S) by exists CC.
  have:=@federer_4_2_26_mass_subadditive R h2 n U hU nu m S (T-S) hSG hTSG.
  by rewrite addrC subrK.
rewrite eal esi eta -EFinD lee_fin in hsub.
have hid:al=si+ta by lra.
split; first by rewrite eal esi eta -EFinD hid.
split; first by rewrite eta ltry.
split; last exact: hlowTS.
move=> e he; have [N hN]:=hup e he; exists N=> i hi.
by apply: le_trans (hN i hi) _; rewrite eta lee_fin; lra.
Qed.

End NuSublevelComplement.
