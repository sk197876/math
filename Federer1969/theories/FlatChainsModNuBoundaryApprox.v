(** Federer (1969), 4.2.26, p. 429: "In case N^nu(T) < oo with spt T c
    Int K and m > 0 we can approximate T by currents R_i as in the two
    preceding paragraphs, and similarly approximate boundary T by
    currents Q_i in I_(m-1,K)(U) with
      sum_(i=1)^oo F^nu_K(Q_(i+1) - Q_i) < oo,
      lim_(i -> oo) F^nu_K(Q_i - boundary T) = 0,
      lim_(i -> oo) M(Q_i) = M^nu(boundary T);
    inferring that F^nu_K(Q_i - boundary R_i) -> 0 as i -> oo we may
    also require, after passage to subsequences, that
      sum_(i=1)^oo F^nu_K(Q_i - boundary R_i) < oo."
    The approximating sequences are those of p. 426
    ([federer_4_2_26_mass_approximating_sequence]); the predicate
    [nu_approximating_sequence] collects their properties in the form
    used there.  Subsequences of approximating sequences are again
    approximating sequences ([nu_approximating_subsequence]); the
    estimate F^nu_K(boundary X) <= F^nu_K(X) of p. 424 gives the
    convergence F^nu_K(Q_i - boundary R_i) -> 0. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology ereal lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentMassSealed CurrentMassBasic IntegralCurrentClassesUP
  IntegralCurrentInclusions FlatChainsModNuSize FlatChainsModNuBoundary
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuMassApprox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuBoundaryApprox.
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
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation bd p T:=(@current_boundary R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).

(** Source for [nu_approximating_sequence]: Federer 4.2.26, p. 426, a
    sequence of currents R_i in I_(m,K)(U) with "sum_(i=0)^oo
    F^nu_K(R_(i+1) - R_i) < oo, lim_(i -> oo) F^nu_K(R_i - T) = 0,
    lim_(i -> oo) M(R_i) = M^nu(T)".  Definition, in the form of
    [federer_4_2_26_mass_approximating_sequence]: bounded partial sums,
    limits by epsilon and N, the limit in R-bar by eventual bounds. *)
Definition nu_approximating_sequence (K:Index) m (T:C m) (Rs:nat->C m):=
  (forall i,IntgIn K m (Rs i))/\
  (exists B:R,forall N,(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=B%:E)%E)/\
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)/\
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)/\
  (forall t,(t<Mnu m T)%E->exists N:nat,forall i,(N<=i)%N->
    (t<M m (Rs i))%E).

(** Source for [nu_flat_size_telescope]: supporting lemma for "after
    passage to subsequences", Federer 4.2.26, p. 429: F^nu_K(Y_j - Y_i)
    <= sum_(i <= k < j) F^nu_K(Y_(k+1) - Y_k) for i <= j. *)
Lemma nu_flat_size_telescope (K:Index) m (Y:nat->C m) i j:(i<=j)%N->
  (Fnu K m (Y j-Y i)<=\sum_(i<=k<j) Fnu K m (Y k.+1-Y k))%E.
Proof.
elim: j=> [|j ih].
  rewrite leqn0=> /eqP ->; rewrite subrr big_geq //.
  by rewrite (@nu_flat_size_zero R h2 n U hU K nu m).
rewrite leq_eqVlt=> /orP [/eqP ->|hij].
  rewrite subrr big_geq //.
  by rewrite (@nu_flat_size_zero R h2 n U hU K nu m).
have hij':(i<=j)%N by [].
rewrite (big_nat_recr _ _ _ hij').
have ->:Y j.+1-Y i=(Y j-Y i)+(Y j.+1-Y j).
  by rewrite [RHS]addrC addrA subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu K m _ _) _.
by apply: leeD; [exact: ih|exact: lexx].
Qed.

(** Source for [nu_approximating_subsequence]: Federer 4.2.26, p. 429,
    "we may also require, after passage to subsequences": a subsequence
    R_(phi(k)) of an approximating sequence, with phi nondecreasing and
    phi(k) >= k, is again an approximating sequence.  Supporting
    lemma. *)
Lemma nu_approximating_subsequence (K:Index) m (T:C m) (Rs:nat->C m)
    (phi:nat->nat):
  (forall k,(phi k<=phi k.+1)%N)->(forall k,(k<=phi k)%N)->
  nu_approximating_sequence K T Rs->
  nu_approximating_sequence K T (Rs \o phi).
Proof.
move=> hmono hge [hI [[B hB] [hF [hM hm]]]].
have ha i:(0<=Fnu K m (Rs i.+1-Rs i))%E.
  exact: (@nu_flat_size_nonnegative R h2 n U hU K nu m).
have hphi k l:(k<=l)%N->(phi k<=phi l)%N.
  elim: l=> [|l ih]; first by rewrite leqn0=> /eqP ->.
  rewrite leq_eqVlt=> /orP [/eqP ->//|hkl].
  exact: leq_trans (ih hkl) (hmono l).
split; first by move=> i; exact: hI.
split.
  exists B=> N.
  have hsub:(\sum_(k<N) Fnu K m (Rs (phi k.+1)-Rs (phi k))<=
      \sum_(phi 0%N<=i<phi N) Fnu K m (Rs i.+1-Rs i))%E.
    elim: N=> [|N ih]; first by rewrite big_ord0 big_geq.
    rewrite big_ord_recr /=.
    rewrite (big_cat_nat (hphi _ _ (leq0n N)) (hmono N)).
    by apply: leeD; [exact: ih|exact: nu_flat_size_telescope].
  apply: le_trans hsub _.
  have hBN:=hB (phi N).
  rewrite -(big_mkord (fun=> true) (fun i=>Fnu K m (Rs i.+1-Rs i))) in hBN.
  apply: le_trans _ hBN.
  rewrite (big_cat_nat (leq0n (phi 0%N)) (hphi _ _ (leq0n N))) /=.
  by apply: leeDr; apply: sume_ge0=> i _; exact: ha.
split.
  move=> e he; have [N hN]:=hF e he; exists N=> k hk.
  exact: hN (leq_trans hk (hge k)).
split.
  move=> e he; have [N hN]:=hM e he; exists N=> k hk.
  exact: hN (leq_trans hk (hge k)).
move=> t ht; have [N hN]:=hm t ht; exists N=> k hk.
exact: hN (leq_trans hk (hge k)).
Qed.

(** Source for [federer_4_2_26_boundary_approximation]: Federer 4.2.26,
    p. 429, "we can approximate T by currents R_i as in the two
    preceding paragraphs, and similarly approximate boundary T by
    currents Q_i in I_(m-1,K)(U) with sum F^nu_K(Q_(i+1) - Q_i) < oo,
    lim F^nu_K(Q_i - boundary T) = 0, lim M(Q_i) = M^nu(boundary T);
    inferring that F^nu_K(Q_i - boundary R_i) -> 0 as i -> oo we may
    also require, after passage to subsequences, that sum
    F^nu_K(Q_i - boundary R_i) < oo".  Direct formalisation for m = j+1,
    with the partial sums of the last series bounded by 1.  The
    hypothesis N^nu(T) < oo is not needed for this assertion. *)
Theorem federer_4_2_26_boundary_approximation (K:Index) j (T:C j.+1):
  GIF j.+1 T->(forall x,spt j.+1 T x->Int (smooth_compact_carrier K) x)->
  exists (Rs:nat->C j.+1) (Qs:nat->C j),
    nu_approximating_sequence K T Rs/\
    nu_approximating_sequence K (bd j T) Qs/\
    forall N,(\sum_(i<N) Fnu K j (Qs i-bd j (Rs i))<=1%:E)%E.
Proof.
move=> hT hTK.
have hbT:GIF j (bd j T):=nu_global_boundary_integral_flat hT.
have hbTK x:spt j (bd j T) x->Int (smooth_compact_carrier K) x.
  move=> hx; apply: hTK.
  by apply: (current_boundary_support_subset (T:=T)); exact: hx.
have [Rs hRs]:=@federer_4_2_26_mass_approximating_sequence R h2 n U hU nu
  K j.+1 T hT hTK.
have [Qs hQs]:=@federer_4_2_26_mass_approximating_sequence R h2 n U hU nu
  K j (bd j T) hbT hbTK.
have hRa:nu_approximating_sequence K T Rs.
  case: hRs=> [hI [hS hrest]]; split=> //; split=> //; by exists 3.
have hQa:nu_approximating_sequence K (bd j T) Qs.
  case: hQs=> [hI [hS hrest]]; split=> //; split=> //; by exists 3.
have hopp p (A:C p):Fnu K p (-A)=Fnu K p A.
  exact: (@nu_flat_size_opp R h2 n U hU K nu p A).
(* F^nu_K(Q_i - boundary R_i) -> 0 *)
have hlim:forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K j (Qs i-bd j (Rs i))<=e%:E)%E.
  move=> e he; have he2:0<e/2 by rewrite divr_gt0.
  have [N1 hN1]:=hRa.2.2.1 _ he2; have [N2 hN2]:=hQa.2.2.1 _ he2.
  exists (maxn N1 N2)=> i hi.
  have ->:Qs i-bd j (Rs i)=(Qs i-bd j T)+bd j (T-Rs i).
    by rewrite raddfB addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu K j _ _) _.
  have hb:=@federer_4_2_26_boundary_bound R h2 n U hU K nu j (T-Rs i).
  have eF:Fnu K j.+1 (T-Rs i)=Fnu K j.+1 (Rs i-T).
    by rewrite -[T-Rs i]opprB hopp.
  rewrite eF in hb.
  have ->:e=e/2+e/2 by field.
  rewrite EFinD; apply: leeD.
    by apply: hN2; exact: leq_trans (leq_maxr _ _) hi.
  apply: le_trans hb _.
  by apply: hN1; exact: leq_trans (leq_maxl _ _) hi.
(* the subsequence *)
pose q k:=(2^-1:R)^+k.+1.
have hq0 k:0<q k by rewrite /q exprn_gt0 // invr_gt0.
have hN k:exists N:nat,forall i,(N<=i)%N->
    (Fnu K j (Qs i-bd j (Rs i))<=(q k)%:E)%E.
  exact: hlim (hq0 k).
have [Nk hNk]:=choice hN.
pose phi k:=(k+\sum_(l<k.+1) Nk l)%N.
have hmono k:(phi k<=phi k.+1)%N.
  rewrite /phi; apply: leq_add; first exact: leqnSn.
  by rewrite [X in (_<=X)%N]big_ord_recr /= leq_addr.
have hge k:(k<=phi k)%N by rewrite /phi leq_addr.
have hgeN k:(Nk k<=phi k)%N.
  by rewrite /phi big_ord_recr /= addnA; exact: leq_addl.
exists (Rs \o phi), (Qs \o phi); split.
  exact: nu_approximating_subsequence hmono hge hRa.
split; first exact: nu_approximating_subsequence hmono hge hQa.
move=> N.
have hsum:(\sum_(i<N) Fnu K j (Qs (phi i)-bd j (Rs (phi i)))<=
    (\sum_(i<N) q i)%:E)%E.
  rewrite -sumEFin; apply: lee_sum=> i _; exact: hNk (hgeN i).
apply: le_trans hsum _; rewrite lee_fin.
have hgeo N': \sum_(i<N') q i <= 1 - (2^-1:R)^+N'.
  elim: N'=> [|N' ih]; first by rewrite big_ord0 expr0; lra.
  rewrite big_ord_recr /=.
  have eq1:q N' = (2^-1:R)^+N' / 2 by rewrite /q exprS mulrC.
  have eq2:(2^-1:R)^+N'.+1 = (2^-1:R)^+N' / 2 by rewrite exprS mulrC.
  rewrite eq1 eq2; lra.
apply: le_trans (hgeo N) _.
by rewrite lerBlDr lerDl exprn_ge0 // invr_ge0.
Qed.

End NuBoundaryApprox.
