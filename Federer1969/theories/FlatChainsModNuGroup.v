(** Federer (1969), 4.2.26, p. 424: the factor group
    "F^nu_(m,K)(U) = F_(m,K)(U)/[F_(m,K)(U) cap {T: F^nu_K(T) = 0}]";
    "the above pseudometric induces a metric, also denoted F^nu_K, on the
    factorgroup ... reasoning as in 4.1.24 we find that F^nu_(m,K)(U) is
    F^nu_K complete".  The carrier of F_(m,K)(U) is the library group
    [integral_flat_current_group] of 4.1.24; the factor group is the
    quotient type of FlatChainsModNuFactor.v.  Completeness follows the
    series argument of 4.1.24: summable increments are decomposed as
    R_k + boundary S_k + nu Q_k, the rectifiable series of the R_k and
    S_k converge in mass, and the finitely many Q_k up to each index are
    absorbed in nu F_(m,K)(U). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic CurrentVariationSubadditive TopologicalGroupUP
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableCurrentNegate RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentUnionInclusions AdditiveSubgroupRepresentationUP
  IntegralCurrentGroupSpaces AdditiveSizeMetric CompleteMetricUP
  NonnegativeSum NonnegativeSequenceTail NonnegativeGeometricBound
  RectifiableCurrentMassSeries FlatChainsModNuFactor FlatChainsModNuSize.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatGroup.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K:smooth_compact_set hNX U.
Variable nu:nat.
Variable m:nat.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation M:=(fun d=>@CurrentMass.value R h2 n d U hU).
Local Notation bd:=(@current_boundary R h2 n m U hU).
Local Notation Rect:=(fun d=>
  @is_rectifiable_current_supported_in R h2 n d U hU K).
Local Notation IF:=(@is_integral_flat_current_supported_in R h2 n U hU m K).
Local Notation G:=(@integral_flat_current_group R h2 n m U hU K).
Local Notation inc:=(@integral_flat_current_inclusion R h2 n m U hU K).
Local Notation hG:=(@integral_flat_current_group_laws R h2 n m U hU K).
Local Notation Fnu:=(@nu_flat_size R h2 n U hU K nu m).
Local Notation Dec:=(@nu_flat_decomposition R h2 n U hU K nu m).

(** Source for [nu_flat_group_size]: Federer 4.2.26, p. 423, F^nu_K(T)
    on the carrier of F_(m,K)(U), as a real number.  Definition. *)
Definition nu_flat_group_size (z:G):R:=fine (Fnu (inc z)).

Let hmem z:IF (inc z):=additive_subgroup_representation_member hG z.

(** Source for [nu_flat_group_size_fineK]: Federer 4.2.26, p. 423,
    F^nu_K is finite on F_(m,K)(U).  Supporting lemma. *)
Lemma nu_flat_group_size_fineK z:(nu_flat_group_size z)%:E=Fnu (inc z).
Proof.
exact: fineK (@nu_flat_size_fin_num R h2 n U hU K nu m _ (hmem z)).
Qed.

(** Source for [nu_flat_group_size_is_pseudo_size]: Federer 4.2.26,
    p. 423, "F^nu_K(T_1 + T_2) <= F^nu_K(T_1) + F^nu_K(T_2)" and the
    symmetry of "the F^nu_K pseudodistance".  Supporting lemma. *)
Lemma nu_flat_group_size_is_pseudo_size:is_pseudo_size nu_flat_group_size.
Proof.
have E:=nu_flat_group_size_fineK.
constructor.
- by rewrite /nu_flat_group_size raddf0 nu_flat_size_zero.
- by move=> z; apply: fine_ge0; exact: nu_flat_size_nonnegative.
- by move=> z; rewrite /nu_flat_group_size raddfN nu_flat_size_opp.
- move=> z w; rewrite -lee_fin EFinD !E raddfD.
  exact: federer_4_2_26_flat_size_subadditive.
Qed.

Local Notation hs:=nu_flat_group_size_is_pseudo_size.

(** Source for [nu_flat_factor_group]: Federer 4.2.26, p. 424, "the
    factorgroup F^nu_(m,K)(U) = F_(m,K)(U)/[F_(m,K)(U) cap {T: F^nu_K(T)
    = 0}]" with the induced metric F^nu_K.  Definition. *)
Definition nu_flat_factor_group:metricType R:=pseudo_size_factor_metric hs.

(** Source for [nu_flat_coset]: Federer 4.2.26, p. 426, "(T)^nu_K in
    F^nu_(m,K)(U) ... the coset of T", for T in F_(m,K)(U) given by its
    carrier element.  Definition. *)
Definition nu_flat_coset (z:G):nu_flat_factor_group:=
  pseudo_size_class hs z.

(** Source for [federer_4_2_26_factor_coset_eq]: Federer 4.2.26, p. 424:
    T_1 and T_2 in F_(m,K)(U) have the same coset in F^nu_(m,K)(U) if
    and only if F^nu_K(T_1 - T_2) = 0.  Direct formalisation of the
    definition of the factor group. *)
Theorem federer_4_2_26_factor_coset_eq (z w:G):
  nu_flat_coset z=nu_flat_coset w<->Fnu (inc z-inc w)=0.
Proof.
rewrite /nu_flat_coset (pseudo_size_class_eq hs) -raddfB.
rewrite -nu_flat_group_size_fineK; split=> [->//|h].
exact: (@EFin_inj R _ 0 h).
Qed.

(** Source for [federer_4_2_26_factor_distance]: Federer 4.2.26, p. 424,
    the metric "also denoted F^nu_K" on the factor group: the distance
    of the cosets of T_1 and T_2 is F^nu_K(T_1 - T_2).  Direct
    formalisation. *)
Theorem federer_4_2_26_factor_distance (z w:G):
  (mdist (nu_flat_coset z) (nu_flat_coset w))%:E=Fnu (inc z-inc w).
Proof.
by rewrite pseudo_size_factor_distanceE -raddfB nu_flat_group_size_fineK.
Qed.

(** Source for [nu_flat_series_decomposition]: Federer 4.1.24, p. 382,
    as used in 4.2.26, p. 424: finite sums of admissible triples are
    admissible.  Supporting lemma. *)
Lemma nu_flat_series_decomposition (D:nat->C) (A:nat->C)
    (S:nat->@current_space R h2 n U hU m.+1) j:
  (forall k,Dec (D k) (A k) (S k))->
  Dec (\sum_(k<j) D k) (\sum_(k<j) A k) (\sum_(k<j) S k).
Proof.
move=> hD; elim: j=> [|j ih].
  rewrite !big_ord0; apply: nu_flat_decomposition_rect.
  - exact: rectifiable_current_zero.
  - exact: rectifiable_current_zero.
  by rewrite raddf0 addr0.
by rewrite !big_ord_recr; exact: nu_flat_decomposition_add.
Qed.

(** Source for [federer_4_2_26_factor_complete]: Federer 4.2.26, p. 424,
    "reasoning as in 4.1.24 we find that F^nu_(m,K)(U) is F^nu_K
    complete".  Direct formalisation, for every proper Cauchy filter. *)
Theorem federer_4_2_26_factor_complete:
  is_complete_metric_space nu_flat_factor_group.
Proof.
apply: pseudo_size_factor_complete=> u hC.
pose s:=nu_flat_group_size.
have hq:0<2^-1:>R by rewrite invr_gt0.
have hN k:exists N,forall i j,(N<=i)%N->(N<=j)%N->s (u i-u j)<(2^-1)^+k.
  exact: hC _ (exprn_gt0 k hq).
pose N k:=projT1 (cid (hN k)).
have hNs k:forall i j,(N k<=i)%N->(N k<=j)%N->s (u i-u j)<(2^-1)^+k.
  exact: projT2 (cid (hN k)).
pose P:=fix P k:=if k is k'.+1 then maxn (P k').+1 (N k) else N 0%N.
have hPN k:(N k<=P k)%N by case: k=> [|k] //=; rewrite leq_maxr.
have hPS k:(P k<P k.+1)%N by rewrite /= leq_maxl.
have hPk k:(k<=P k)%N.
  by elim: k=> [|k ih] //; apply: leq_ltn_trans ih (hPS k).
have hPle k l:(k<=l)%N->(P k<=P l)%N.
  move=> hkl; rewrite -(subnK hkl); elim: (l-k)%N=> [|d ih].
    by rewrite add0n.
  by rewrite addSn; apply: leq_trans ih (ltnW (hPS _)).
pose d k:=u (P k.+1)-u (P k).
have hd k:s (d k)<(2^-1)^+k.
  by apply: hNs; [apply: leq_trans (hPN k) (ltnW (hPS k))|exact: hPN].
pose a k:=2*(2^-1)^+k:>R.
have ha k:0<=a k by rewrite /a mulr_ge0 // exprn_ge0 // ltW.
have hdec k:exists p:C*@current_space R h2 n U hU m.+1,
    Dec (inc (d k)) p.1 p.2/\(M m p.1+M m.+1 p.2<(a k)%:E)%E.
  have[A [S [hD hc]]]:=nu_flat_size_approximate nu (hmem (d k))
    (exprn_gt0 k hq).
  exists (A,S); split=> //; apply: lt_le_trans hc _.
  rewrite -nu_flat_group_size_fineK -EFinD lee_fin /a.
  by rewrite mulr2n mulrDl mul1r lerD2r ltW.
pose p k:=projT1 (cid (hdec k)).
have hp k:=projT2 (cid (hdec k)).
pose A k:=(p k).1.
pose S k:=(p k).2.
have hA k:Rect m (A k) by case: (hp k)=> -[].
have hS k:Rect m.+1 (S k) by case: (hp k)=> -[? []].
have hMA k:(M m (A k)<=(a k)%:E)%E.
  case: (hp k)=> _ h; apply: ltW; apply: le_lt_trans h.
  by rewrite leeDl // current_mass_nonnegative.
have hMS k:(M m.+1 (S k)<=(a k)%:E)%E.
  case: (hp k)=> _ h; apply: ltW; apply: le_lt_trans h.
  by rewrite leeDr // current_mass_nonnegative.
have hsum:(nonnegative_sum setT (fun k=>(a k)%:E)< +oo)%E.
  apply: le_lt_trans (nonnegative_geometric_bound _ _ _) (ltry _).
  - by [].
  - exact: ltW.
  - by rewrite invf_lt1 // ltr1n.
have[PA [hPA [_ [_ hPAt]]]]:=@rectifiable_current_mass_series_exists
  R h2 n m U hU K A a hA ha hsum hMA.
have[PS [hPS' [_ [_ hPSt]]]]:=@rectifiable_current_mass_series_exists
  R h2 n m.+1 U hU K S a hS ha hsum hMS.
pose T:=inc (u (P 0%N))+PA+bd PS.
have hT:IF T.
  apply: integral_flat_current_add_supported; last first.
    exists 0, PS; split; first exact: rectifiable_current_zero.
    by split=> //; rewrite add0r.
  apply: integral_flat_current_add_supported=> //.
  exists PA, 0; split=> //; split; first exact: rectifiable_current_zero.
  by rewrite raddf0 addr0.
have[x hx]:=additive_subgroup_representation_full hG hT.
have hTail j:(Fnu (inc x-inc (u (P j)))<=
    nonnegative_sequence_tail (fun k=>(a k)%:E) j+
    nonnegative_sequence_tail (fun k=>(a k)%:E) j)%E.
  have hDj := @nu_flat_series_decomposition (fun k=>inc (d k)) A S j
    (fun k=>(hp k).1).
  have hTel : \sum_(k<j) inc (d k)=inc (u (P j))-inc (u (P 0%N)).
    rewrite -raddf_sum -raddfB; congr (inc _).
    by rewrite -(big_mkord xpredT) /d (telescope_sumr (fun k=>u (P k))).
  have hD0:Dec (PA+bd PS) PA PS by exact: nu_flat_decomposition_rect.
  have hDiff:=nu_flat_decomposition_add hD0 (nu_flat_decomposition_opp hDj).
  have eDiff:inc x-inc (u (P j))=PA+bd PS+-(\sum_(k<j) inc (d k)).
    rewrite hx /T hTel opprB addrA; congr (_-_).
    by rewrite -addrA addrC.
  rewrite eDiff; apply: le_trans (nu_flat_size_lower hDiff) _.
  by apply: leeD; [exact: hPAt|exact: hPSt].
exists x=> e he.
have he4:0<e/4 by rewrite divr_gt0.
have[J hJ]:=nonnegative_sequence_tail_small
  (fun k=>(ha k : (0<=(a k)%:E)%E)) hsum he4.
have he2:0<e/2 by rewrite divr_gt0.
have[N0 hN0]:=hC _ he2.
pose j:=maxn J N0.
exists (P j)=> i hi.
have hjJ:(J<=j)%N by rewrite leq_maxl.
have hjN:(N0<=P j)%N by apply: leq_trans (leq_maxr J N0) (hPk j).
have h1:s (x-u (P j))<e/2.
  rewrite -lte_fin /s nu_flat_group_size_fineK raddfB.
  apply: le_lt_trans (hTail j) _.
  have:=hJ j hjJ; set t:=nonnegative_sequence_tail _ _=> ht.
  have ht0:(0<=t)%E by exact: nonnegative_sequence_tail_nonnegative.
  have htf:t\is a fin_num by rewrite ge0_fin_numE // (lt_trans ht (ltry _)).
  move: ht; rewrite -(fineK htf) -EFinD !lte_fin; lra.
have h2':s (u (P j)-u i)<e/2.
  by apply: hN0=> //; exact: leq_trans hjN hi.
have:=pseudo_size_triangle hs (x-u (P j)) (u (P j)-u i).
rewrite addrA subrK=> htri; rewrite /s in h1 h2'; lra.
Qed.

End NuFlatGroup.
