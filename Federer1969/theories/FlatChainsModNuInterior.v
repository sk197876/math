(** Federer (1969), 4.2.26, p. 425, with 4.2.22, p. 418: the tools for
    the neighbourhood representative of spt^nu(T).  The proof on p. 425
    applies 4.2.22, which is stated for R^n, to flat chains in an open
    set U.  This file transfers what the proof needs: the first
    conclusion of 4.2.22 in U ("spt T c Int K implies T in F_(m,K)"),
    obtained from the localisation inequality of p. 424, and the
    approximation of T in F_m(U) by integral currents with support in
    a closed tube about spt T.  It also proves two compactness facts
    for the choice of xi on p. 425 and the passage from completeness of
    a metric space to limits of Cauchy sequences. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct VectorSetSum
  EuclideanClosedSupportTube EuclideanClosedSupportTubeNorm
  SmoothCompactSet CompleteMetricUP CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentCompactClosedTubeInside FlatCurrentsUP FlatCurrentFinite
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  RectifiableCurrentBasic IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralFlatSizeUP IntegralFlatSizeSealed IntegralCurrentFlatDensity
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuLocalisation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_flat_complete_sequence]: supporting lemma for "and
    conclude the existence of S in F_(m,H)(U) with lim_(delta -> 0+)
    F^nu_H(S_delta - S) = 0", Federer 4.2.26, p. 425, which uses the
    completeness of F^nu_(m,H)(U) (p. 424): in a complete metric space
    every Cauchy sequence converges. *)
Lemma nu_flat_complete_sequence (R:realType) (Y:metricType R) (v:nat->Y):
  is_complete_metric_space Y->
  (forall e:R,0<e->exists N,forall i j,(N<=i)%N->(N<=j)%N->
    mdist (v i) (v j)<e)->
  exists y:Y,forall e:R,0<e->exists N,forall i,(N<=i)%N->mdist y (v i)<e.
Proof.
move=> hY hC.
have hP:ProperFilter (v @ \oo) by exact: fmap_proper_filter.
have hCauchy:cauchy (v @ \oo).
  apply/cauchyP=> e he; have [N hN]:=hC e he.
  exists (v N); exists N=> // i /= hi.
  by rewrite ballEmdist /=; exact: hN.
have [y hy]:=hY _ hP hCauchy.
exists y=> e he.
have hB:nbhs y (ball y e) by exact: nbhsx_ballx.
have [N _ hN]:=hy _ hB.
by exists N=> i hi; have:=hN i hi; rewrite ballEmdist.
Qed.

Section NuFlatInteriorGeneric.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation tube A r:=(@euclidean_closed_support_tube R n A r).

(** Source for [nu_flat_interior_open]: supporting lemma for "spt R u
    spt T c Int K" and "neighborhood V of spt T cap spt R in U",
    Federer 4.2.26, p. 425: the interior of a set is open. *)
Lemma nu_flat_interior_open (A:set X) x:Int A x->Int [set y|Int A y] x.
Proof.
move=> [r [hr hA]].
have hr2:0<r/2 by apply: divr_gt0.
have er:=splitr r.
exists (r/2); split=> // h hh.
exists (r/2); split=> // k hk.
rewrite -addrA; apply: hA.
apply: le_lt_trans (real_seminorm_triangle hNX.1 h k) _.
by clear -hh hk er; lra.
Qed.

(** Source for [nu_flat_interior_meet]: supporting lemma for "G c Int
    H" with G = A_(2 xi) cap B_(2 xi) and H = A_(3 xi) cap B_(3 xi),
    Federer 4.2.26, p. 425: Int A cap Int B c Int (A cap B). *)
Lemma nu_flat_interior_meet (A B:set X) x:Int A x->Int B x->Int (A `&` B) x.
Proof.
move=> [r [hr hA]] [s [hs hB]].
exists (Num.min r s); split; first by rewrite lt_min hr hs.
move=> h; rewrite lt_min=> /andP [h1 h2].
by split; [exact: hA|exact: hB].
Qed.

(** Source for [nu_flat_tube_interior]: supporting lemma for "A_(2 xi)
    c Int K" and "G c Int H", Federer 4.2.26, p. 425: for s < t the
    closed tube {x: dist(x, A) <= s} lies in the interior of the closed
    tube {x: dist(x, A) <= t}. *)
Lemma nu_flat_tube_interior (A:set X) (s t:R) x:
  s<t->tube A s x->Int (tube A t) x.
Proof.
move=> hst /vector_set_sum_membership [a [b [ha [hb ->]]]].
exists (t-s); split; first by rewrite subr_gt0.
move=> h hh; apply/vector_set_sum_membership; exists a, (b+h).
split=> //; split; last by rewrite addrA.
have htri:=real_seminorm_triangle hNX.1 b h.
rewrite /= in hb *; clear -hb hh htri; lra.
Qed.

(** Source for [nu_flat_tube_meet_inside]: supporting lemma for "choose
    xi so that ... H = A_(3 xi) cap B_(3 xi) c V", Federer 4.2.26,
    p. 425: if P and Q are compact and the open set W contains P cap Q,
    then {x: dist(x, P) <= xi} cap {x: dist(x, Q) <= xi} c W for some
    xi > 0.  Proof by two applications of the closed-tube lemma of
    4.1.18. *)
Lemma nu_flat_tube_meet_inside (P Q W:set X):
  compact [set x:XT|P x]->compact [set x:XT|Q x]->
  (forall x,W x->Int W x)->(forall x,P x->Q x->W x)->
  exists xi:R,0<xi/\forall x,tube P xi x->tube Q xi x->W x.
Proof.
move=> hP hQ hW hPQW.
have hQc:@closed XT Q:=compact_closed (@metric_hausdorff R XT) hQ.
have hPQ:compact [set x:XT|(P `&` Q) x].
  exact: (@compact_closedI XT P Q hP hQc).
pose KPQ:=@Build_smooth_compact_set R X NX hNX W (P `&` Q)
  (fun x hx=>hPQW x hx.1 hx.2) hPQ.
have [z [hz hTz]]:=@current_compact_closed_tube_inside_exists R n W hW KPQ.
have hz2:0<z/2 by apply: divr_gt0.
pose W':=[set y:X|exists a,(P `&` Q) a/\NX (y-a)<z/2].
have hW'o:@open XT W'.
  rewrite openE=> y [a [ha hya]].
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W' y).1.
  exists (z/2-NX (y-a)); split; first by rewrite subr_gt0.
  move=> h hh; exists a; split=> //.
  have e:y+h-a=(y-a)+h by rewrite addrAC.
  rewrite e; apply: le_lt_trans (real_seminorm_triangle hNX.1 _ _) _.
  by clear -hh; lra.
pose O:=~` (Q `&` ~` W').
have hOo:@open XT O.
  by apply: closed_openC; apply: closedI=> //; exact: open_closedC.
have hO:forall x,O x->Int O x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX O x).2.
  exact: open_nbhs_nbhs (conj hOo hx).
have hPO:P `<=` O.
  move=> p hp [hq hn]; apply: hn; exists p; split=> //.
  by rewrite subrr inner_norm0.
pose KP:=@Build_smooth_compact_set R X NX hNX O P hPO hP.
have [e [he hTe]]:=@current_compact_closed_tube_inside_exists R n O hO KP.
pose c:=Num.min (z/2) e.
have hc0:0<c by rewrite /c lt_min hz2 he.
have hc1:c<=z/2 by rewrite /c ge_min lexx.
have hc2:c<=e by rewrite /c ge_min lexx orbT.
exists (c/2); split; first by apply: divr_gt0.
move=> x /vector_set_sum_membership [p [v [hp [hv ex]]]]
  /vector_set_sum_membership [q [w [hq [hw ex']]]].
rewrite /= in hv hw.
have eq:q=p+(v-w) by rewrite addrA -ex ex' addrK.
have hqO:O q.
  apply: (hTe q); apply/vector_set_sum_membership; exists p, (v-w).
  split=> //; split=> //=.
  apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
  rewrite (real_seminorm_negate hNX.1); clear -hv hw hc2; lra.
have [a [ha hqa]]:W' q.
  by apply: contrapT=> hn; apply: hqO.
apply: (hTz x); apply/vector_set_sum_membership; exists a, (q-a+w).
split=> //; split; last by rewrite addrCA addrA subrK.
apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
rewrite /=; clear -hqa hw hc1 hz; lra.
Qed.

End NuFlatInteriorGeneric.

Section NuFlatInterior.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation tube A r:=(@euclidean_closed_support_tube R n A r).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E nu p T:=(@nu_flat_size R h2 n U hU E nu p T).

(** Source for [nu_flat_support_in]: Federer 4.1.24, p. 380, F_(m,K)(U)
    c F_m(U) cap {T: spt T c K}, as used on p. 425.  Supporting
    lemma. *)
Lemma nu_flat_support_in (K:Index) m (T:C m):
  IFIn K m T->spt m T `<=` smooth_compact_carrier K.
Proof.
move=> hT.
exact: flat_current_supported_support
  (integral_flat_current_is_flat_supported hT).
Qed.

(** Source for [nu_flat_support_compact]: Federer 4.1.24, p. 380, and
    4.1.7, p. 358: a member of F_(m,K)(U) has compact support, as used
    for spt R and spt T on p. 425.  Supporting lemma. *)
Lemma nu_flat_support_compact (K:Index) m (T:C m):
  IFIn K m T->compact [set x:XT|spt m T x].
Proof.
move=> hT.
exact: (@current_support_compact_bound R h2 n m U hU K T
  (nu_flat_support_in hT)).
Qed.

(** Source for [nu_flat_support_index]: the compact subset spt T of U
    for T in F_(m,K)(U), Federer 4.2.26, p. 425 (A_epsilon and B_epsilon
    are built on spt R and spt T).  Definition of the compact index. *)
Definition nu_flat_support_index (K:Index) m (T:C m) (hT:IFIn K m T):Index:=
  @Build_smooth_compact_set R X NX hNX U (spt m T)
    (fun x hx=>smooth_compact_in_domain K x (nu_flat_support_in hT hx))
    (nu_flat_support_compact hT).

(** Source for [federer_4_2_26_interior_integral_flat]: Federer 4.2.22,
    p. 418, first conclusion, "if T in F_m(R^n) and K is a compact
    subset of R^n with spt T c Int K, then T in F_(m,K)(R^n)", in the
    form needed in U on p. 425 ("we apply 4.2.22").  Formalisation for
    an open U: T in F_m(U), K compact in U, spt T c Int K imply T in
    F_(m,K)(U).  Proof by the localisation inequality of p. 424 (with
    nu = 0) instead of Federer's slicing argument, which is the same
    argument carried out there: spt T has a closed tube of radius b in
    Int K, hence dist(U ~ K, spt T) >= b and F^0_K(T) <= (1 + 1/b)
    F^0_E(T) < oo. *)
Theorem federer_4_2_26_interior_integral_flat (J:Index) m (T:C m):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier J) x)->
  IFIn J m T.
Proof.
move=> [K hK] hTJ.
pose IJ:=[set x|Int (smooth_compact_carrier J) x].
have hIJ:forall x,IJ x->Int IJ x.
  by move=> x; exact: nu_flat_interior_open.
pose KI:=@Build_smooth_compact_set R X NX hNX IJ (spt m T) hTJ
  (nu_flat_support_compact hK).
have [b [hb hTube]]:=@current_compact_closed_tube_inside_exists R n IJ hIJ KI.
pose G:=nu_flat_support_index hK.
have hDist:forall x y,U x->~smooth_compact_carrier J x->
    smooth_compact_carrier G y->b<=NX (x-y).
  move=> x y _ hx hy; rewrite leNgt; apply/negP=> hlt; apply: hx.
  apply: (norm_domain_interior_member hNX); apply: (hTube x).
  apply/vector_set_sum_membership; exists y, (x-y); split=> //.
  by split; [rewrite /= ltW|rewrite addrC subrK].
have hB:=@federer_4_2_26_localisation_bound R h2 n U hU 0%N G J K m T b hK
  (fun x hx=>hx) hTJ hb hDist.
apply: (@nu_flat_size_finite_integral_flat R h2 n U hU 0%N J m T).
apply: le_lt_trans hB _.
have hF:=@nu_flat_size_fin_num R h2 n U hU K 0%N m T hK.
by rewrite -(fineK hF) -EFinM ltry.
Qed.

(** Source for [nu_flat_tube_approximation]: Federer 4.2.26, p. 425,
    "we apply 4.2.22 to obtain R_delta, T_delta in I_(m,K)(U) with spt
    R_delta c A_delta, spt T_delta c B_delta, delta^3 > F_K(R_delta - R)
    + F_K(T_delta - T) >= F^nu_K(R_delta - T_delta)": for Y in F_m(U)
    whose closed tube of radius d lies in K there is Y' in I_(m,K)(U)
    with spt Y' in that tube and F^nu_K(Y' - Y) < e.  Proof: Y belongs
    to F_(m,J)(U) for the tube J by the first conclusion of 4.2.22, and
    I_(m,J)(U) is F_J dense in F_(m,J)(U) (4.1.24); F^nu_K <= F^nu_J <=
    F_J.  Supporting lemma (the bound is stated for F^nu_K, which is
    what the proof uses). *)
Lemma nu_flat_tube_approximation (K:Index) nu m (Y:C m) (d e:R):
  GIF m Y->0<d->tube (spt m Y) d `<=` smooth_compact_carrier K->0<e->
  exists Y':C m,IntgIn K m Y'/\spt m Y' `<=` tube (spt m Y) d/\
    (Fnu K nu m (Y'-Y)<e%:E)%E.
Proof.
move=> hY hd hYK he.
have [K0 hK0]:=hY.
have hcpt:=nu_flat_support_compact hK0.
have hJU:tube (spt m Y) d `<=` U.
  by move=> x hx; exact: smooth_compact_in_domain K x (hYK x hx).
pose J:=@Build_smooth_compact_set R X NX hNX U (tube (spt m Y) d) hJU
  (@euclidean_closed_support_tube_norm_compact R n (spt m Y) d hcpt).
have hYJ:IFIn J m Y.
  apply: federer_4_2_26_interior_integral_flat hY _ => x hx.
  apply: (@nu_flat_tube_interior R n (spt m Y) 0 d x hd).
  exact: euclidean_closed_support_tube_includes (lexx 0) x hx.
have [P [hP [hD hS]]]:=@integral_current_dense_integral_flat_size R h2 n m U
  hU J Y hYJ e he.
exists P; split.
  exact: (@integral_current_compact_monotone R h2 n U hU J K hYK m P hP).
split.
  move=> x hx.
  exact: rectifiable_current_support
    (integral_current_is_rectifiable_supported hP) x hx.
rewrite -opprB (@nu_flat_size_opp R h2 n U hU K nu m (Y-P)).
apply: le_lt_trans (@nu_flat_size_mono R h2 n U hU nu J K m (Y-P) hYK) _.
apply: le_lt_trans (@nu_flat_size_le_integral_flat R h2 n U hU J nu m (Y-P)
  hD) _.
by rewrite lte_fin.
Qed.

End NuFlatInterior.
