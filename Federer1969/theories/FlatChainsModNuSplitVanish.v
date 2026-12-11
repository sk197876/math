(** Federer (1969), 4.2.26, p. 428 (proof details for "because
    ||R_i restricted E_r|| and ||R_i|| - ||R_i restricted E_r|| =
    ||R_i - R_i restricted E_r|| converge weakly to ||S_r||^nu and
    ||T - S_r||^nu").  Generic tools.  [nu_step_approximating]: the
    construction of an approximating sequence (p. 426) from integral
    currents P in I_(m,H)(U) with F^nu_K(Y - P) and M(P) - M^nu(Y)
    small, H c K.  [nu_variation_vanish]: then ||Y||^nu vanishes outside
    H, because every ||R_i|| does (4.1.7) and ||Y||^nu(V) is the supremum
    of ||Y||^nu(f) over the test functions f of the open set V (2.5.14).
    This replaces Federer's appeal to the weak convergence of ||R_i restricted
    E_r|| (p. 427), a drafting choice, not forced (docs/divergences.md). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain CurrentDomainGeometry SubtypeCompactHausdorff
  IsotropyGroupTopology CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalCurrentsUP RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuInterior
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuBoundaryApprox
  FlatChainsModNuRealLimits FlatChainsModNuWeakVariation
  FlatChainsModNuVariationUnique FlatChainsModNuVariationTotal
  FlatChainsModNuVariationMeasure FlatChainsModNuVariationSubadditive
  FlatChainsModNuSplit.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP
  CompactSupportFunctionUP CompactOpenContentUP ExtendedRealBoundsUP
  MonotoneDaniellIntegralUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSplitVanish.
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
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).

(** Source for [hh]: Federer 2.5.14, p. 107, applied over U in 4.2.26,
    p. 427: U is a Hausdorff space.  Local abbreviation. *)
Let hh:hausdorff_space UT:=set_type_hausdorff (@metric_hausdorff R XT).

(** Source for [hl]: Federer 2.5.14, p. 107, applied over U in 4.2.26,
    p. 427: U is locally compact.  Local abbreviation. *)
Let hl:locally_compact [set:UT]:=current_domain_locally_compact hU.

(** Source for [nu_step_approximating]: Federer 4.2.26, p. 426, "It
    follows that for every compact subset K of U with spt T c Int K
    there exists a sequence of currents R_i in I_(m,K)(U) with sum
    F^nu_K(R_(i+1) - R_i) < oo, lim F^nu_K(R_i - T) = 0, lim M(R_i) =
    M^nu(T)".  Supporting lemma: the construction of
    [federer_4_2_26_mass_approximating_sequence] (R_i with F^nu_K(T -
    R_i) <= 2^-i, M(R_i) <= M^nu(T) + 2^-i, and lower semicontinuity of
    M^nu) from approximants P taken in I_(m,H)(U), H c K, so that the
    sequence lies in I_(m,H)(U). *)
Lemma nu_step_approximating (H K:Index) m (Y:C m):
  smooth_compact_carrier H `<=` smooth_compact_carrier K->
  GIF m Y->(forall x,spt m Y x->Int (smooth_compact_carrier K) x)->
  (forall eta:R,0<eta->exists P:C m,IntgIn H m P/\
    (Fnu K m (Y-P)<=eta%:E)%E/\(M m P<=Mnu m Y+eta%:E)%E)->
  exists Rs:nat->C m,nu_approximating_sequence nu K Y Rs/\
    forall i,IntgIn H m (Rs i).
Proof.
move=>hHK hY hYK hstep.
pose q:=fun i:nat=>(2^-1:R)^+i.
have hq0 i:0<q i by rewrite /q exprn_gt0 // invr_gt0; lra.
have hqS i:q i.+1=q i/2 by rewrite /q exprS mulrC.
have [Rs hRs]:=choice (fun i=>hstep _ (hq0 i)).
have hRH i:=(hRs i).1.
have hRI i:IntgIn K m (Rs i):=integral_current_compact_monotone hHK (hRH i).
have hRF i:=(hRs i).2.1.
have hRM i:=(hRs i).2.2.
have hopp (A B:C m):Fnu K m (A-B)=Fnu K m (B-A).
  by rewrite -opprB (@nu_flat_size_opp R h2 n U hU K nu m).
have hYKf:IFIn K m Y:=federer_4_2_26_interior_integral_flat hY hYK.
exists Rs; split=>//; split=>//; split.
  exists 3=>N.
  have hsum:(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=(3-3*q N)%:E)%E.
    elim: N=>[|N ih].
      by rewrite big_ord0 /q expr0 lee_fin; lra.
    rewrite big_ord_recr /=.
    have ->:Rs N.+1-Rs N=(Rs N.+1-Y)+(Y-Rs N) by rewrite addrA subrK.
    apply: le_trans (leeD ih (@nu_flat_size_add_any R h2 n U hU nu K m _ _))
      _.
    rewrite hopp.
    apply: le_trans (leeD (lexx _) (leeD (hRF N.+1) (hRF N))) _.
    rewrite -!EFinD lee_fin hqS; lra.
  by apply: le_trans hsum _; rewrite lee_fin; have:=hq0 N; lra.
split.
  move=>e he; have [N hN]:=nu_mass_geometric_small he.
  exists N=>i hi; rewrite hopp.
  by apply: le_trans (hRF i) _; rewrite lee_fin ltW // hN.
split.
  move=>e he; have [N hN]:=nu_mass_geometric_small he.
  exists N=>i hi; apply: le_trans (hRM i) _.
  by apply: leeD; [exact: lexx|rewrite lee_fin ltW // hN].
move=>t ht.
have [eta [heta hlsc]]:=federer_4_2_26_mass_lower_semicontinuous hYKf ht.
have [N hN]:=nu_mass_geometric_small heta.
exists N=>i hi.
have hRr:RectIn K m (Rs i):=integral_current_is_rectifiable_supported (hRI i).
apply: (lt_le_trans _ (nu_mass_le_rect_mass nu hRr)).
apply: hlsc; first exact: rectifiable_current_is_integral_flat_supported hRr.
rewrite hopp; apply: le_lt_trans (hRF i) _.
by rewrite lte_fin hN.
Qed.

(** Source for [nu_variation_vanish]: Federer 4.2.26, p. 428,
    "||S_r||^nu(U ~ E_r) = 0 = ||T - S_r||^nu(E_r) because ||R_i
    restricted E_r|| and ||R_i|| - ||R_i restricted E_r|| converge
    weakly to ||S_r||^nu and ||T - S_r||^nu".  Supporting lemma (proof
    detail): if Y has approximants in I_(m,H)(U) as in
    [nu_step_approximating], then ||Y||^nu(U ~ H) = 0: the R_i of that
    approximating sequence have ||R_i||(f) = 0 for f in K(U) vanishing
    on H (4.1.7), hence ||Y||^nu(f) = 0, and ||Y||^nu(U ~ H) is the
    supremum of these values (2.5.14, U ~ H open). *)
Lemma nu_variation_vanish (H K:Index) m (Y:C m):
  smooth_compact_carrier H `<=` smooth_compact_carrier K->
  GIF m Y->(forall x,spt m Y x->Int (smooth_compact_carrier K) x)->
  (forall eta:R,0<eta->exists P:C m,IntgIn H m P/\
    (Fnu K m (Y-P)<=eta%:E)%E/\(M m P<=Mnu m Y+eta%:E)%E)->
  (Mnu m Y< +oo)%E->
  nuvar m Y [set x:UT|~smooth_compact_carrier H (set_val x)]=0%E.
Proof.
move=>hHK hY hYK hstep hMY.
have [Rs [happ hRH]]:=nu_step_approximating hHK hY hYK hstep.
have hRr i:reprC m (Rs i).
  exact: (integral_current_normal_supported (happ.1 i)).1.1.1.
rewrite (nu_variationE hRr hY hMY hYK happ).
set V:=[set x:UT|_].
have hV:open V.
  have hop:@open XT (~` smooth_compact_carrier H).
    rewrite openC; exact: compact_closed (@metric_hausdorff R XT)
      (smooth_compact_is_compact H).
  exact: ((@continuousP UT XT set_val).1 (@set_type_val_continuous XT U) _
    hop).
have hA:=nu_weak_variation_daniell hRr hY hYK happ hMY.
have hs:=compact_daniell_radon_measure_open hh hl hA hV.
have [hm _]:=compact_daniell_radon_measureP hh hl hA.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: (extended_real_supremum_least hs)=>c [f [hf ->]].
suff ->:nu_weak_variation_limit hRr f=0 by [].
have hlim:=nu_weak_variation_limit_eps hRr hY hYK happ hMY hf.1.
apply: (nu_eps_unique hlim)=>e he; exists 0%N=>i _ /=.
rewrite (nu_variation_cutoff_integral (c:=0) hRr (hRH i) hf.1).
  by rewrite mul0r subrr normr0.
move=>y hy; apply: contrapT=>hy0.
exact: (hf.2.2 y (@subset_closure UT _ y hy0)) hy.
Qed.

End NuSplitVanish.
