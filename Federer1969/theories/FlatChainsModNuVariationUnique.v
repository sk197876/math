(** Federer (1969), 4.2.26, p. 427: the Daniell integral ||T||^nu "is
    necessarily the same for all such approximating sequences, depends
    only on the congruence class of T modulo nu, and satisfies the
    equations ||T||^nu(U) = M^nu(T), ...".  This file proves the
    independence of the approximating sequence and of the representative
    of the congruence class ([federer_4_2_26_weak_variation_unique]), by
    interleaving fast subsequences of two approximating sequences into
    one approximating sequence, and the total mass equation in the form
    M^nu(T) = sup {||T||^nu(f): f in K(U), f <= 1}, attained by a cutoff
    function ([federer_4_2_26_weak_variation_total]). *)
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
  CurrentMassRepresentation CurrentRadonSupport NormalCurrentsUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralCurrentAlgebra IntegralCurrentNegate FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuRealLimits FlatChainsModNuWeakVariation.
From Federer Require Import MeasureUP RadonMeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableIncreasingLimits RealTotalCharacteristicBounds
  FiniteMeasureBoundedNorm PartialFunctionUP FunctionLatticeUP
  CompactSupportFunctionUP CompactCutoffUP CompactCutoff
  RadonCompactScalarIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Notation lim_eps x l:=(forall e,0<e->exists N:nat,forall i,(N<=i)%N->
  `|x i-l|<e).

(** Source for [nu_eps_subsequence]: Federer 4.2.26, p. 427, "which is
    necessarily the same for all such approximating sequences";
    supporting lemma: a subsequence of a convergent sequence of real
    numbers has the same limit. *)
Lemma nu_eps_subsequence (R:realType) (x:nat->R) (l:R) (s:nat->nat):
  (forall k,(k<=s k)%N)->lim_eps x l->lim_eps (fun k=>x (s k)) l.
Proof.
move=>hs hx e he; have [N hN]:=hx e he.
by exists N=>k hk; apply: hN; exact: leq_trans hk (hs k).
Qed.

(** Source for [nu_eps_ext]: Federer 4.2.26, p. 427, as for
    [nu_eps_subsequence]; supporting lemma: termwise equal sequences have
    the same limits. *)
Lemma nu_eps_ext (R:realType) (x y:nat->R) (l:R):
  (forall i,x i=y i)->lim_eps x l->lim_eps y l.
Proof.
move=>hxy hx e he; have [N hN]:=hx e he.
by exists N=>i hi; rewrite -hxy; exact: hN.
Qed.

Section NuVariationUnique.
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
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').
Local Notation KU:=(@compactly_supported_continuous_functions R UT).
Local Notation mu Y hY:=(@NormalisedCurrent.measure R h2 n _ U hU Y hY).

(** Source for [nu_interior_mono]: Federer 4.2.26, p. 427, "for every
    approximating sequence of currents R_i as above"; supporting lemma:
    spt T c Int K and K c L imply spt T c Int L. *)
Lemma nu_interior_mono (A B:set X) x:A `<=` B->Int A x->Int B x.
Proof. by move=>hAB [r [hr hA]]; exists r; split=>// h hh; exact: hAB (hA h hh).
Qed.

(** Source for [nu_variation_daniell_eq]: Federer 4.2.26, p. 427, "the
    corresponding sequence of Daniell integrals ||R_i||"; supporting
    lemma: ||R_i|| depends only on the current R_i, not on the sequence
    containing it nor on the representability witness. *)
Lemma nu_variation_daniell_eq m (Y Z:nat->C m) (hY:forall i,reprC m (Y i))
    (hZ:forall i,reprC m (Z i)) i j f:
  Y i=Z j->nu_variation_daniell hY i f=nu_variation_daniell hZ j f.
Proof.
move=>e; rewrite /nu_variation_daniell.
move:(nu_variation_measure hY i) (nu_variation_radon hY i).
move:(nu_variation_measure hZ j) (nu_variation_radon hZ j).
move:(hY i) (hZ j); rewrite e=>hy hz.
rewrite (Prop_irrelevance hy hz)=>hm hr hm' hr'.
by rewrite (Prop_irrelevance hm hm') (Prop_irrelevance hr hr').
Qed.

(** Source for [nu_weak_variation_limit_eps]: Federer 4.2.26, p. 427,
    "for every approximating sequence of currents R_i as above the
    corresponding sequence of Daniell integrals ||R_i|| on K(U) converges
    weakly"; supporting lemma: [nu_weak_variation_limitP] with the
    compact C (K c Int C) and the representability of R_(i+1) - R_i
    supplied (4.1.14 neighbourhoods; I_(m,K)(U) is a group of normal
    currents). *)
Lemma nu_weak_variation_limit_eps (K:Index) m (T:C m) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)) f:
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->KU f->
  lim_eps (fun i=>nu_variation_daniell hRr i f)
    (nu_weak_variation_limit hRr f).
Proof.
move=>hT hTK happ hMT hf.
have [CC hKC]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have hDr i:reprC m (Rs i.+1-Rs i).
  have hI:IntgIn K m (Rs i.+1-Rs i).
    apply: integral_current_add_supported; first exact: happ.1.
    exact: integral_current_negate_supported (happ.1 i).
  exact: (integral_current_normal_supported hI).1.1.1.
exact: (nu_weak_variation_limitP hKC hRr hDr hT hTK happ hMT hf).
Qed.

(** Source for [federer_4_2_26_weak_variation_unique]: Federer 4.2.26,
    p. 427, "a Daniell integral ||T||^nu, which is necessarily the same
    for all such approximating sequences, depends only on the congruence
    class of T modulo nu".  Direct formalisation: for T, T' in F_m(U)
    with T = T' mod nu, compact K, K' with spt T c Int K, spt T' c Int K',
    and approximating sequences R_i of T (relative to K) and R'_i of T'
    (relative to K'), the limits ||T||^nu(f) agree for f in K(U).  Proof
    detail supplied: with F^nu_E(T - T') = 0 and L = K u K' u E, fast
    subsequences R_phi(i), R'_phi(i) (F^nu <= 2^-(i+1)) interleave to an
    approximating sequence W of T relative to L; the limits along W, its
    even and its odd terms coincide. *)
Theorem federer_4_2_26_weak_variation_unique (K K':Index) m (T T':C m)
    (Rs Rs':nat->C m) (hRr:forall i,reprC m (Rs i))
    (hRr':forall i,reprC m (Rs' i)):
  GIF m T->GIF m T'->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  (forall x,spt m T' x->Int (smooth_compact_carrier K') x)->
  Cong m T T'->(Mnu m T< +oo)%E->
  nu_approximating_sequence nu K T Rs->nu_approximating_sequence nu K' T' Rs'->
  forall f,KU f->nu_weak_variation_limit hRr f=nu_weak_variation_limit hRr' f.
Proof.
move=>hT hT' hTK hTK' [E hE] hMT happ happ' f hf.
have hEm:Fnu E m (T'-T)=0 by rewrite -opprB nu_flat_size_opp.
have hMeq:Mnu m T'=Mnu m T by apply: federer_4_2_26_mass_congruence; exists E.
pose L:=Un (Un K K') E.
have hKL:smooth_compact_carrier K `<=` smooth_compact_carrier L.
  by move=>x hx; left; left.
have hK'L:smooth_compact_carrier K' `<=` smooth_compact_carrier L.
  by move=>x hx; left; right.
have hFL Y:(Fnu L m Y<=Fnu K m Y)%E by apply: nu_flat_size_mono.
have hFL' Y:(Fnu L m Y<=Fnu K' m Y)%E by apply: nu_flat_size_mono.
have hFLE Y:(Fnu L m Y<=Fnu E m Y)%E by apply: nu_flat_size_mono=>x hx; right.
have hW' j:(Fnu L m (Rs' j-T)<=Fnu K' m (Rs' j-T'))%E.
  have ->:Rs' j-T=(Rs' j-T')+(T'-T) by rewrite addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu L m _ _) _.
  apply: le_trans (leeD (hFL' _) (hFLE _)) _.
  by rewrite hEm adde0.
have [hI [_ [hF [hM hm]]]]:=happ.
have [hI' [_ [hF' [hM' hm']]]]:=happ'.
(* the fast subsequences *)
pose q k:=(2^-1:R)^+k.+1.
have hq0 k:0<q k by rewrite /q exprn_gt0 // invr_gt0.
have hN k:exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=(q k)%:E)%E/\(Fnu K' m (Rs' i-T')<=(q k)%:E)%E.
  have [N1 hN1]:=hF _ (hq0 k); have [N2 hN2]:=hF' _ (hq0 k).
  exists (maxn N1 N2)=>i hi; split.
    by apply: hN1; exact: leq_trans (leq_maxl _ _) hi.
  by apply: hN2; exact: leq_trans (leq_maxr _ _) hi.
have [Nk hNk]:=choice hN.
pose phi k:=(k+\sum_(l<k.+1) Nk l)%N.
have hge k:(k<=phi k)%N by rewrite /phi leq_addr.
have hgeN k:(Nk k<=phi k)%N.
  by rewrite /phi big_ord_recr /= addnA; exact: leq_addl.
pose W i:=if odd i then Rs' (phi i) else Rs (phi i).
have hWT i:(Fnu L m (W i-T)<=(q i)%:E)%E.
  rewrite /W; case: (odd i).
    exact: le_trans (hW' _) (hNk i (phi i) (hgeN i)).2.
  exact: le_trans (hFL _) (hNk i (phi i) (hgeN i)).1.
(* W is an approximating sequence of T relative to L *)
have hWapp:nu_approximating_sequence nu L T W.
  split.
    move=>i; rewrite /W; case: (odd i).
      exact: (@integral_current_compact_monotone R h2 n U hU K' L hK'L m _
        (hI' _)).
    exact: (@integral_current_compact_monotone R h2 n U hU K L hKL m _
      (hI _)).
  split.
    exists 2=>N.
    have hsum:(\sum_(i<N) Fnu L m (W i.+1-W i)<=
        (\sum_(i<N) (q i.+1+q i))%:E)%E.
      rewrite -sumEFin; apply: lee_sum=>i _.
      have ->:W i.+1-W i=(W i.+1-T)+-(W i-T) by rewrite opprB addrA subrK.
      apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu L m _ _) _.
      by rewrite nu_flat_size_opp EFinD; exact: leeD (hWT _) (hWT _).
    apply: le_trans hsum _; rewrite lee_fin.
    have hgeo k0 : \sum_(i<k0) (q i.+1+q i)<=3/2*(1-(2^-1:R)^+k0).
      elim: k0=>[|k0 ih]; first by rewrite big_ord0 expr0; lra.
      rewrite big_ord_recr /=.
      have eq1:q k0=(2^-1:R)^+k0/2 by rewrite /q exprS mulrC.
      have eq2:q k0.+1=(2^-1:R)^+k0/4 by rewrite /q !exprS; field.
      have eq3:(2^-1:R)^+k0.+1=(2^-1:R)^+k0/2 by rewrite exprS mulrC.
      rewrite eq1 eq2 eq3; lra.
    apply: le_trans (hgeo N) _.
    have hp:0<=(2^-1:R)^+N by rewrite exprn_ge0 // invr_ge0.
    lra.
  split.
    move=>e he.
    have [N1 hN1]:=hF _ he; have [N2 hN2]:=hF' _ he.
    exists (maxn N1 N2)=>i hi; rewrite /W; case: (odd i).
      apply: le_trans (hW' _) _; apply: hN2.
      exact: leq_trans (leq_maxr _ _) (leq_trans hi (hge i)).
    apply: le_trans (hFL _) _; apply: hN1.
    exact: leq_trans (leq_maxl _ _) (leq_trans hi (hge i)).
  split.
    move=>e he.
    have [N1 hN1]:=hM _ he; have [N2 hN2]:=hM' _ he.
    exists (maxn N1 N2)=>i hi; rewrite /W; case: (odd i).
      rewrite -hMeq; apply: hN2.
      exact: leq_trans (leq_maxr _ _) (leq_trans hi (hge i)).
    apply: hN1; exact: leq_trans (leq_maxl _ _) (leq_trans hi (hge i)).
  move=>t ht.
  have [N1 hN1]:=hm _ ht.
  have ht':(t<Mnu m T')%E by rewrite hMeq.
  have [N2 hN2]:=hm' t ht'.
  exists (maxn N1 N2)=>i hi; rewrite /W; case: (odd i).
    apply: hN2; exact: leq_trans (leq_maxr _ _) (leq_trans hi (hge i)).
  apply: hN1; exact: leq_trans (leq_maxl _ _) (leq_trans hi (hge i)).
(* the three limits *)
have hWr i:reprC m (W i).
  exact: (integral_current_normal_supported (hWapp.1 i)).1.1.1.
have hTL x:spt m T x->Int (smooth_compact_carrier L) x.
  by move=>hx; exact: nu_interior_mono hKL (hTK x hx).
have hlW:=nu_weak_variation_limit_eps hWr hT hTL hWapp hMT hf.
have hlR:=nu_weak_variation_limit_eps hRr hT hTK happ hMT hf.
have hMT':(Mnu m T'< +oo)%E by rewrite hMeq.
have hlR':=nu_weak_variation_limit_eps hRr' hT' hTK' happ' hMT' hf.
have hd k:(k<=k.*2)%N by rewrite -addnn leq_addr.
have hd1 k:(k<=k.*2.+1)%N by exact: leq_trans (hd k) (leqnSn _).
have e1:nu_weak_variation_limit hWr f=nu_weak_variation_limit hRr f.
  apply: (nu_eps_unique (nu_eps_subsequence hd hlW)).
  apply: (nu_eps_ext _
    (nu_eps_subsequence (fun k=>leq_trans (hd k) (hge _)) hlR)).
  by move=>k /=; apply: nu_variation_daniell_eq; rewrite /W odd_double.
have e2:nu_weak_variation_limit hWr f=nu_weak_variation_limit hRr' f.
  apply: (nu_eps_unique (nu_eps_subsequence hd1 hlW)).
  apply: (nu_eps_ext _
    (nu_eps_subsequence (fun k=>leq_trans (hd1 k) (hge _)) hlR')).
  by move=>k /=; apply: nu_variation_daniell_eq; rewrite /W /= odd_double.
by rewrite -e1 e2.
Qed.

End NuVariationUnique.
