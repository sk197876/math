(** Federer (1969), 4.2.26, p. 428-429: "Furthermore one readily verifies
    that the class {A: A c U, A splits every T in F_m(U) with M^nu(T) <
    oo} is a Borel family with respect to U ... It follows that every
    Borel subset of U splits every T in F_m(U) with M^nu(T) < oo."
    Endpoints [federer_4_2_26_split_class_borel],
    [federer_4_2_26_borel_splits].  Proof details: a set splitting T is
    ||T||^nu measurable (Caratheodory, from the splitting identities),
    and conversely every ||T||^nu measurable set A splits T: compact K_k
    c A with ||T||^nu(A ~ K_k) <= 2^-k (2.2.5, inner regularity), the
    closed sets F_k = K_0 u ... u K_k split T with witnesses in one
    F_(m,E)(U) ([nu_closed_splits_in]), these are M^nu-Cauchy
    ([nu_split_difference_mass]) and their limit witnesses A
    ([nu_split_limit]).  The closure under countable unions follows
    from the Borel family of measurable sets (2.1.3). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain CurrentSpaces CurrentMassSealed
  IntegralCurrentClassesUP FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuVariationNegate FlatChainsModNuSplit
  FlatChainsModNuSplitAlgebra FlatChainsModNuSplitDifference
  FlatChainsModNuSplitLimit FlatChainsModNuSplitCauchy
  FlatChainsModNuClosedSplits FlatChainsModNuMassApprox.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit
  RadonMeasureUP RadonFiniteInnerRegularity BorelFamilyUP
  BorelFamilyRedundancy TopologicalBorel MeasurableBorelFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuMeasurableSplits.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation splitW p A T X0:=(@nu_split_witness R h2 n U hU nu p A T X0).
Local Notation splits p A T:=(@nu_splits R h2 n U hU nu p A T).

(** Source for [nu_split_measurable]: Federer 4.2.26, p. 428, "||T||^nu
    = ||X||^nu + ||T - X||^nu, ||X||^nu(U ~ A) = 0 = ||T - X||^nu(A)";
    supporting lemma: then ||T||^nu(W) = ||X||^nu(W cap A) + ||T -
    X||^nu(W ~ A) = ||T||^nu(W cap A) + ||T||^nu(W ~ A), so A is
    ||T||^nu measurable (2.1.2). *)
Lemma nu_split_measurable m (A:set UT) (T X0:C m):
  GIF m T->(Mnu m T< +oo)%E->splitW m A T X0->
  measure_measurable (nuvar m T) A.
Proof.
move=>hT hMT [hX [hMX [hs [hc ha]]]].
have [ma _]:=nu_variation_total hX hMX.
have [mb _]:=nu_variation_total (nu_gif_sub hT hX)
  (nu_mass_sub_finite hT hX hMT hMX).
have hzero (mu:set UT->\bar R) (V W:set UT):
    is_measure mu->mu V=0%E->W `<=` V->mu W=0%E.
  move=>hm hV hWV; apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  by rewrite -hV; exact: (measure_mono hm hWV).
have hfull (mu:set UT->\bar R) (V W:set UT):
    is_measure mu->mu (~` V)=0%E->mu W=mu (W `&` V).
  move=>hm hV; apply/eqP; rewrite eq_le; apply/andP; split.
    apply: le_trans (measure_binary_cover hm (A:=W `&` V) (B:=~` V) _) _.
      by move=>x hx; have [h|h]:=pselect (V x); [left|right].
    by rewrite hV adde0.
  exact: (measure_mono hm (@subIsetl _ W V)).
move=>W.
rewrite hs (hfull _ _ W ma hc) (hfull _ (~` A) W mb); last by rewrite setCK.
rewrite !hs (hzero _ _ _ mb ha (@subIsetr _ W A)).
rewrite (hzero _ _ _ ma hc (_:W `\` A `<=` ~` A)); last by move=>x [].
by rewrite adde0 add0e setDE.
Qed.

(** Source for [nu_measurable_splits]: Federer 4.2.26, p. 429, "every
    Borel subset of U splits every T in F_m(U) with M^nu(T) < oo";
    supporting lemma (proof detail): every ||T||^nu measurable subset
    of U splits T, by inner regularity (2.2.5) and the limit of the
    witnesses of closed subsets. *)
Lemma nu_measurable_splits m (A:set UT) (T:C m):
  GIF m T->(Mnu m T< +oo)%E->measure_measurable (nuvar m T) A->
  splits m A T.
Proof.
move=>hT hMT hA.
have [hmT [hrT htT]]:=nu_variation_total hT hMT.
have [E hE]:=nu_closed_splits_in hT hMT.
have [E' hEE']:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU E.
have hfin:(nuvar m T A< +oo)%E.
  by apply: le_lt_trans (measure_mono hmT (subsetT A)) _; rewrite htT.
have hhs:=radon_hausdorff hrT.
have hge (B:set UT):(0<=nuvar m T B)%E by exact: (measure_nonnegative hmT B).
have hAf:nuvar m T A \is a fin_num by rewrite ge0_fin_numE.
have hin k:exists K:set UT,compact K/\K `<=` A/\
    (nuvar m T (A `\` K)<=((2^-1:R)^+k)%:E)%E.
  have hpk:(0<((2^-1:R)^+k)%:E)%E by rewrite lte_fin exprn_gt0 // invr_gt0.
  apply: contrapT=>hno.
  have hle:(nuvar m T A<=nuvar m T A-((2^-1:R)^+k)%:E)%E.
    apply: (radon_finite_measurable_inner_least hmT hrT hA hfin)=>K hK hKA.
    rewrite leNgt; apply/negP=>hlt; apply: hno; exists K; split=>//.
    split=>//; apply: ltW.
    have hKm:=nu_radon_closed_measurable hrT
      (closed_openC (compact_closed hhs hK)) A.
    rewrite (setIidr hKA) in hKm.
    have hKf:nuvar m T K \is a fin_num.
      rewrite ge0_fin_numE //; apply: le_lt_trans hfin.
      exact: (measure_mono hmT hKA).
    by move: hlt; rewrite lteBlDr // hKm lteD2lE.
  by move: hle; rewrite leeBrDr // leNgt lteDl // hpk.
have [Kf hKf]:=choice hin.
pose F:=fix F k:=if k is k'.+1 then F k' `|` Kf k else Kf 0%N.
have hFc k:closed (F k).
  elim: k=>[|k ih]; first exact: (compact_closed hhs (hKf 0%N).1).
  exact: (closedU ih (compact_closed hhs (hKf k.+1).1)).
have hFA k:F k `<=` A.
  elim: k=>[|k ih]; first exact: (hKf 0%N).2.1.
  by move=>x [hx|hx]; [exact: ih|exact: (hKf k.+1).2.1].
have hKF k:Kf k `<=` F k by case: k=>[|k] x hx //=; right.
have hFmono j k:(j<=k)%N->F j `<=` F k.
  elim: k=>[|k ih]; first by rewrite leqn0=>/eqP->.
  rewrite leq_eqVlt ltnS=>/orP[/eqP->//|hjk] x hx; left; exact: (ih hjk x hx).
have hFsmall k:(nuvar m T (A `\` F k)<=((2^-1:R)^+k)%:E)%E.
  apply: le_trans (hKf k).2.2; apply: (measure_mono hmT)=>x [hx hnx].
  by split=>// hk; apply: hnx; exact: (hKF k x hk).
have hw k:exists Z:C m,IFIn E m Z/\splitW m (F k) T Z by exact: hE.
have [Z hZ]:=choice hw.
have hC j k:(j<=k)%N->(Mnu m (Z k-Z j)<=((2^-1:R)^+j)%:E)%E.
  move=>hjk.
  have:=nu_split_difference_mass hT hMT (closed_openC (hFc k))
    (closed_openC (hFc j)) (hFmono j k hjk) (hZ k).2 (hZ j).2.
  move=>h; apply: le_trans h _; apply: le_trans (hFsmall j).
  by apply: (measure_mono hmT)=>x [hx hnx]; split=>//; exact: (hFA k x hx).
have [X0 [hX0 hX0Z]]:=nu_mass_cauchy_limit hEE' (fun k=>(hZ k).1) hC.
exists X0.
apply: (nu_split_limit hT hMT (ex_intro _ E' hX0) (fun k=>(hZ k).2))=>e he.
have [N hN]:=nu_mass_geometric_small he.
have hNe:(((2^-1:R)^+N)%:E<=e%:E)%E.
  by rewrite lee_fin; exact: (ltW (hN N (leqnn N))).
exists N; split; first exact: (le_trans (hX0Z N) hNe).
split; last exact: (le_trans (hFsmall N) hNe).
rewrite (_:F N `\` A=set0); last first.
  by apply/seteqP; split=>// x [hx hnx]; apply: hnx; exact: (hFA N x hx).
by rewrite (measure_empty hmT) lee_fin; exact: ltW.
Qed.

(** Source for [federer_4_2_26_split_class_borel]: Federer 4.2.26,
    pp. 428-429, "the class {A: A c U, A splits every T in F_m(U) with
    M^nu(T) < oo} is a Borel family with respect to U".  Direct
    formalisation (2.1.2: a Borel family on the subspace U). *)
Theorem federer_4_2_26_split_class_borel m:
  is_borel_family setT (@nu_split_class R h2 n U hU nu m).
Proof.
have hmeas T:GIF m T->(Mnu m T< +oo)%E->
    is_borel_family setT (measure_measurable (nuvar m T)).
  by move=>hT hMT; have [hm _]:=nu_variation_total hT hMT;
    exact: measure_measurable_borel_family.
apply: borel_family_of_union.
- move=>T hT hMT; apply: nu_measurable_splits=>//.
  exact: (borel_family_empty (hmeas T hT hMT)).
- by move=>A _ x _.
- move=>A hA T hT hMT; apply: nu_measurable_splits=>//.
  have [X0 hX0]:=hA T hT hMT.
  have hm':=nu_split_measurable hT hMT hX0.
  exact: (@borel_family_complement _ setT _ (hmeas T hT hMT) A hm').
move=>G hG hc T hT hMT; apply: nu_measurable_splits=>//.
apply: (borel_family_countable_union (hmeas T hT hMT)) hc=>A hA.
have [X0 hX0]:=hG A hA T hT hMT; exact: (nu_split_measurable hT hMT hX0).
Qed.

(** Source for [federer_4_2_26_borel_splits]: Federer 4.2.26, p. 429,
    "It follows that every Borel subset of U splits every T in F_m(U)
    with M^nu(T) < oo".  Direct formalisation (Borel sets of the
    subspace U, 2.2.1). *)
Theorem federer_4_2_26_borel_splits m (A:set UT) (T:C m):
  borel_set A->GIF m T->(Mnu m T< +oo)%E->splits m A T.
Proof.
move=>hA hT hMT; have [hm [hr _]]:=nu_variation_total hT hMT.
apply: nu_measurable_splits=>//.
exact: (open_measurable_implies_borel_measurable hm
  (fun V hV=>radon_open_measurable hr hV) hA).
Qed.

End NuMeasurableSplits.
