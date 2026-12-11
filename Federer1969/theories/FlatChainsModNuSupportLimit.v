(** Federer (1969), 4.2.26, pp. 425 and 427: supporting lemma for
    "spt ||T||^nu = spt^nu(T)" (p. 427).  An F^nu_C limit W of
    integral flat chains Y_i in F_(m,C)(U) whose supports lie in a
    compact set G is congruent modulo nu to an integral flat chain
    supported in every compact H with G c Int H.  The argument is the
    one of p. 425 ("Using the second inequality in the preceding
    paragraph we infer that F^nu_H(S_delta - S_epsilon) <= (1 +
    xi^-1) F^nu_K(S_delta - S_epsilon) ... and conclude the existence
    of S in F_(m,H)(U) with lim F^nu_H(S_delta - S) = 0, hence
    F^nu_(K u H)(T - S) = 0"), with the Y_i in place of the S_delta. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentSupportLinearUnion CurrentMassSealed CurrentIntegrationCriterion
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  IntegralCurrentMonotone FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuLocalisation FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuSublevelLimit
  FlatChainsModNuSplitLimit FlatChainsModNuSplitCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSupportLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).

(** Source for [nu_flat_limit_localised]: Federer 4.2.26, p. 425,
    "Using the second inequality in the preceding paragraph we infer
    that F^nu_H(S_delta - S_epsilon) <= (1 + xi^-1) F^nu_K(S_delta -
    S_epsilon) ... because dist(G, U ~ H) >= xi, and conclude the
    existence of S in F_(m,H)(U) with lim F^nu_H(S_delta - S) = 0, hence
    F^nu_(K u H)(T - S) = 0, T = S mod nu".  Supporting lemma (the same
    argument for a sequence Y_i in F_(m,C)(U) with supports in G
    converging to W in F^nu_C): W is congruent modulo nu to some S in
    F_(m,H)(U).  Proof detail: a subsequence Z_k with F^nu_C(W - Z_k) <
    2^-k, the localisation bound of p. 424
    ([federer_4_2_26_localisation_bound]) for Z_(k+1) - Z_k, the
    completeness of F^nu_(m,H)(U) ([nu_flat_series_limit]). *)
Lemma nu_flat_limit_localised (CC G H:Index) m (W:C m) (Y:nat->C m) (b:R):
  IFIn CC m W->(forall i,IFIn CC m (Y i))->
  (forall i,spt m (Y i) `<=` smooth_compact_carrier G)->
  (forall x,smooth_compact_carrier G x->Int (smooth_compact_carrier H) x)->
  0<b->
  (forall x y,U x->~smooth_compact_carrier H x->smooth_compact_carrier G y->
    b<=NX (x-y))->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (W-Y i)<e%:E)%E)->
  exists S:C m,IFIn H m S/\Cong m W S.
Proof.
move=>hW hY hYG hGH hb hDist hlim.
pose q k:=(2^-1:R)^+k.
have hq0 k:0<q k by rewrite /q exprn_gt0 // invr_gt0.
have hqS k:q k.+1 = 2^-1 * q k by rewrite /q exprS.
have hN k:exists N:nat,(Fnu CC m (W-Y N)<(q k)%:E)%E.
  by have [N hN]:=hlim _ (hq0 k); exists N; exact: hN N (leqnn N).
have [Nk hNk]:=choice hN.
pose Z k:=Y (Nk k).
have hopp (E:Index) (A:C m):Fnu E m (-A)=Fnu E m A.
  exact: (@nu_flat_size_opp R h2 n U hU E nu m A).
have hLoc (Y':C m):IFIn CC m Y'->spt m Y' `<=` smooth_compact_carrier G->
    (Fnu H m Y'<=(1+b^-1)%:E*Fnu CC m Y')%E.
  move=>hY' hY'G.
  exact: (@federer_4_2_26_localisation_bound R h2 n U hU nu G H CC m Y' b
    hY' hY'G hGH hb hDist).
have hsptD (A B:C m):spt m A `<=` smooth_compact_carrier G->
    spt m B `<=` smooth_compact_carrier G->
    spt m (A-B) `<=` smooth_compact_carrier G.
  move=>hA hB x hx.
  have e:A-B=(-1)*:B+A by rewrite scaleN1r addrC.
  rewrite e in hx.
  case: (@current_support_linear_union R h2 n m U hU (-1) B A x hx)=>hy.
    exact: hB.
  exact: hA.
have hc0:0<=1+b^-1 by rewrite addr_ge0 // invr_ge0 ltW.
have hZH k:IFIn H m (Z k).
  apply: (@nu_flat_size_finite_integral_flat R h2 n U hU nu H m).
  apply: le_lt_trans (hLoc _ (hY _) (hYG _)) _.
  have hfin:=@nu_flat_size_fin_num R h2 n U hU CC nu m _ (hY (Nk k)).
  by rewrite -(fineK hfin) -EFinM ltry.
have hstep k:(Fnu H m (Z k.+1-Z k)<=((1+b^-1)*(2*q k))%:E)%E.
  have hI:IFIn CC m (Z k.+1-Z k).
    exact: (integral_flat_current_subtract_supported (hY _) (hY _)).
  apply: le_trans (hLoc _ hI (hsptD _ _ (hYG _) (hYG _))) _.
  rewrite EFinM; apply: lee_wpmul2l; first by rewrite lee_fin.
  have ->:Z k.+1-Z k=-(W-Z k.+1)+(W-Z k) by rewrite opprB addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu CC m _ _) _.
  rewrite hopp.
  apply: le_trans (leeD (ltW (hNk k.+1)) (ltW (hNk k))) _.
  rewrite -EFinD lee_fin hqS; have:=hq0 k; lra.
have hsum:exists B:R,forall N,
    (\sum_(i<N) Fnu H m (Z i.+1-Z i)<=B%:E)%E.
  exists ((1+b^-1)*4)=>N.
  apply: (@le_trans _ _ (\sum_(i<N) ((1+b^-1)*(2*q i))%:E)%E).
    by apply: lee_sum=>i _; exact: hstep.
  rewrite sumEFin lee_fin -mulr_sumr; apply: ler_wpM2l=>//.
  rewrite -mulr_sumr; have:=nu_geometric_partial_sum R N; rewrite /q; lra.
have [S [hSH hSlim]]:=@nu_flat_series_limit R h2 n U hU nu H m Z hZH hsum.
exists S; split=>//.
pose KH:=smooth_compact_union CC H.
have hCKH:smooth_compact_carrier CC `<=` smooth_compact_carrier KH.
  by move=>x hx; left.
have hHKH:smooth_compact_carrier H `<=` smooth_compact_carrier KH.
  by move=>x hx; right.
exists KH; apply: nu_ereal_small_zero.
  exact: (@nu_flat_size_nonnegative R h2 n U hU KH nu m).
move=>e he.
have he2:0<e/2 by rewrite divr_gt0.
have [N1 hN1]:=hSlim _ he2.
have [N2 hN2]:=nu_mass_geometric_small he2.
pose k:=maxn N1 N2.
have ->:W-S=(W-Z k)+-(S-Z k) by rewrite opprB addrA subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu KH m _ _) _.
rewrite hopp (splitr e) EFinD; apply: leeD.
  apply: le_trans (@nu_flat_size_mono R h2 n U hU nu CC KH m _ hCKH) _.
  apply: ltW; apply: lt_le_trans (hNk k) _; rewrite lee_fin.
  exact: ltW (hN2 k (leq_maxr N1 N2)).
apply: le_trans (@nu_flat_size_mono R h2 n U hU nu H KH m _ hHKH) _.
exact: ltW (hN1 k (leq_maxl N1 N2)).
Qed.

End NuSupportLimit.
