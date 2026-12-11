(** Federer (1969), 4.2.17, pp. 414-415: the compactness theorem.
    "If K is a compact Lipschitz neighborhood retract in R^n, m is a
    nonnegative integer and 0 <= c < oo, then:
    (1) N_(m,K)(R^n) n {T: N(T) <= c} is F_K compact.
    (2) I_(m,K)(R^n) n {T: N(T) <= c} is script-F_K compact."
    "Proof. Since N is a lowersemicontinuous function, the set in (1) is
    F_K complete. From 4.1.24 and 4.2.16 we see that the set in (2) is
    script-F_K complete. We will show that these sets are totally
    bounded."  The spaces F_(m,K)(R^n) (4.1.12, p. 368) and
    script-F_(m,K)(R^n) (4.1.24, p. 382) are complete
    ([flat_current_complete], [integral_flat_current_complete]).  The
    sets are closed by FlatCompactnessLimits.v and every ultrafilter
    containing them is Cauchy by FlatCompactnessCauchy.v; compactness
    follows by [metric_ultrafilter_cauchy_compact].  The sequential forms
    follow by [metric_compact_sequence_member]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentFlatNorm NormalCurrentsUP FlatCurrentsUP
  FlatCurrentFinite LinearSubspaceRepresentationUP FlatCurrentSpaces
  CurrentFlatSequenceLimitUP RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  AdditiveSubgroupRepresentationUP IntegralCurrentGroupSpaces
  IntegralFlatSizeUP IntegralFlatSizeSealed IntegralFlatSizeComparison
  IntegralFlatCurrentMetric IntegralFlatCurrentComplete
  IntegralFlatSequenceLimitUP CompleteMetricUP LipschitzUP
  LipschitzNeighbourhoodRetractUP FlatCompactnessFilters
  FlatCompactnessStatement FlatCompactnessLimits FlatCompactnessCauchy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation Normal p K T :=
  (@normal_currents_supported_in R h2 n Full hFull p K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation FM p K := (real_norm_metric_space
  (@flat_current_norm_is_norm R h2 n p Full hFull K)).
Local Notation incF p K := (@flat_current_inclusion R h2 n p Full hFull K).
Local Notation IM p K := (@integral_flat_current_metric R h2 n p Full hFull K).
Local Notation incI p K :=
  (@integral_flat_current_inclusion R h2 n p Full hFull K).
Local Notation NS p K c := (@flat_compactness_normal_set R h2 n p K c).
Local Notation IS p K c := (@flat_compactness_integral_set R h2 n p K c).

(** Source for [flat_compactness_inverse_small]: Federer 4.2.17, p. 414,
    "the set in (1) is F_K complete": supporting arithmetic; the numbers
    1/(i+1) are eventually smaller than any e > 0. *)
Lemma flat_compactness_inverse_small (e : R) : 0 < e ->
  exists N0 : nat, forall i, (N0 <= i)%N -> (i.+1%:R : R)^-1 < e.
Proof.
move=> he.
have he' : 0 <= e^-1 by rewrite invr_ge0 ltW.
exists (Num.bound e^-1)=> i hi.
have h1 : e^-1 < i.+1%:R.
  apply: (lt_le_trans (archi_boundP he')).
  by rewrite ler_nat (leq_trans hi).
by rewrite invf_plt ?posrE ?ltr0Sn.
Qed.

(** Source for [flat_compactness_metric_sequence]: Federer 4.2.17,
    p. 414, "the set in (1) is F_K complete": supporting lemma; a point p
    of a metric space at distance zero from a set A is the limit of a
    sequence of members of A. *)
Lemma flat_compactness_metric_sequence (MT : metricType R) (A : set MT)
    (p : MT) :
  (forall e : R, 0 < e -> exists a, A a /\ mdist p a < e) ->
  exists a : nat -> MT, (forall i, A (a i)) /\
    forall e : R, 0 < e -> exists N0, forall i, (N0 <= i)%N ->
      mdist p (a i) < e.
Proof.
move=> h.
have h' : forall i : nat, exists x, A x /\ mdist p x < (i.+1%:R)^-1.
  by move=> i; apply: h; rewrite invr_gt0 ltr0Sn.
have [a ha] := choice h'.
exists a; split=> [i|e he]; first exact: (ha i).1.
have [N0 hN0] := flat_compactness_inverse_small he.
exists N0=> i hi.
exact: (lt_trans (ha i).2 (hN0 i hi)).
Qed.

(** Source for [flat_compactness_normal_closed]: Federer 4.2.17, p. 414,
    "Since N is a lowersemicontinuous function, the set in (1) is F_K
    complete": the set N_(m,K)(R^n) n {T: N(T) <= c} contains every point
    of F_(m,K)(R^n) at F_K distance zero from it. *)
Lemma flat_compactness_normal_closed m (K : Index) (c : R) (p : FM m K) :
  (forall e : R, 0 < e -> exists a : FM m K, NS m K c a /\ mdist p a < e) ->
  NS m K c p.
Proof.
move=> hp.
have [a [ha hlim]] :=
  @flat_compactness_metric_sequence (FM m K) (NS m K c) p hp.
have hLim : @is_current_flat_sequence_limit R h2 n m Full hFull K
    (fun i => incF m K (a i)) (incF m K p).
  move=> e he; have [N0 hN0] := hlim e he; exists N0=> i hi.
  have h := hN0 i hi.
  rewrite real_norm_metric_distanceE -lte_fin in h.
  rewrite -(@flat_current_norm_value R h2 n m Full hFull K (p - a i)) in h.
  by rewrite (@flat_compactness_inclusion_sub R h2 n m K p (a i)) in h.
have hK : spt m (incF m K p) `<=` smooth_compact_carrier K :=
  @flat_current_supported_support R h2 n m Full hFull K (incF m K p)
    (subspace_representation_member
      (@flat_current_space_laws R h2 n m Full hFull K) p).
exact: (@flat_compactness_normal_limit R h2 n m K c _ _ ha hLim hK).
Qed.

(** Source for [flat_compactness_integral_closed]: Federer 4.2.17,
    p. 414, "From 4.1.24 and 4.2.16 we see that the set in (2) is
    script-F_K complete": the set I_(m,K)(R^n) n {T: N(T) <= c} contains
    every point of script-F_(m,K)(R^n) at script-F_K distance zero from
    it. *)
Lemma flat_compactness_integral_closed m (K : Index) (c : R) (p : IM m K) :
  Retract K ->
  (forall e : R, 0 < e -> exists a : IM m K, IS m K c a /\ mdist p a < e) ->
  IS m K c p.
Proof.
move=> hR hp.
have [a [ha hlim]] :=
  @flat_compactness_metric_sequence (IM m K) (IS m K c) p hp.
have hG := @integral_flat_current_group_laws R h2 n m Full hFull K.
have hT : IFlat m K (incI m K p) :=
  additive_subgroup_representation_member hG p.
have hLim : @is_current_flat_sequence_limit R h2 n m Full hFull K
    (fun i => incI m K (a i)) (incI m K p).
  move=> e he; have [N0 hN0] := hlim e he; exists N0=> i hi.
  have hS := @integral_flat_current_distance_specification R h2 n m Full
    hFull K p (a i).
  have hD : IFlat m K (incI m K p - incI m K (a i)).
    have h := additive_subgroup_representation_member hG (p - a i).
    by rewrite raddfB in h.
  apply: le_lt_trans (@ordinary_flat_le_integral_flat_size R h2 n m Full
    hFull K _ _ hD hS) _.
  by rewrite lte_fin; exact: hN0.
exact: (@flat_compactness_integral_limit R h2 n m K c _ _ hR ha hLim hT).
Qed.

(** Source for [federer_4_2_17_1]: Federer 4.2.17(1), p. 414: "If K is a
    compact Lipschitz neighborhood retract in R^n, m is a nonnegative
    integer and 0 <= c < oo, then:
    (1) N_(m,K)(R^n) n {T: N(T) <= c} is F_K compact." *)
Theorem federer_4_2_17_1 m : @flat_compactness_4_2_17_1_statement R h2 n m.
Proof.
move=> K c hR hc.
apply: (@metric_ultrafilter_cauchy_compact R (FM m K) (NS m K c)).
- exact: (@flat_current_complete R h2 n m Full hFull K).
- exact: (@flat_compactness_normal_closed m K c).
- exact: (@flat_compactness_normal_cauchy R h2 n m K c hR hc).
Qed.

(** Source for [federer_4_2_17_2]: Federer 4.2.17(2), p. 414: "If K is a
    compact Lipschitz neighborhood retract in R^n, m is a nonnegative
    integer and 0 <= c < oo, then: ...
    (2) I_(m,K)(R^n) n {T: N(T) <= c} is script-F_K compact." *)
Theorem federer_4_2_17_2 m : @flat_compactness_4_2_17_2_statement R h2 n m.
Proof.
move=> K c hR hc.
apply: (@metric_ultrafilter_cauchy_compact R (IM m K) (IS m K c)).
- exact: (@integral_flat_current_complete R h2 n m Full hFull K).
- move=> p; exact: (@flat_compactness_integral_closed m K c p hR).
- exact: (@flat_compactness_integral_cauchy R h2 n m K c hR hc).
Qed.

(** Source for [federer_4_2_17_1_sequence]: Federer 4.2.17(1), p. 414,
    "(1) N_(m,K)(R^n) n {T: N(T) <= c} is F_K compact", in sequential
    form: every sequence in this set has a subsequence converging in F_K
    (4.1.14, p. 370) to a member of the set. *)
Theorem federer_4_2_17_1_sequence m :
  @flat_compactness_4_2_17_1_sequence_statement R h2 n m.
Proof.
move=> K c hR hc u hu.
have hL := @flat_current_space_laws R h2 n m Full hFull K.
have hz : forall i, exists z : FM m K, incF m K z = u i.
  move=> i; apply: (subspace_representation_full hL).
  exact: (@supported_normal_current_is_flat R h2 n m Full hFull K _
    (hu i).1).
have [z hzu] := choice hz.
have hA : forall i, NS m K c (z i).
  by move=> i; have h := hu i; rewrite -hzu in h; exact: h.
have hC := @federer_4_2_17_1 m K c hR hc.
have [s [y [hs hy hcv]]] :=
  @metric_compact_sequence_member R (FM m K) (NS m K c) z hC hA.
exists s, (incF m K y); split; [exact: hs | exact: hy | ].
have -> : (fun i => u (s i)) = (fun i => incF m K (z (s i))).
  by apply: funext=> i; exact: (esym (hzu (s i))).
move=> e he.
have [N0 _ hN0] := hcv _ (nbhsx_ballx y e he).
exists N0=> i hi.
have h : ball y e (z (s i)) := hN0 i hi.
rewrite ballEmdist /= real_norm_metric_distanceE -lte_fin in h.
rewrite -(@flat_current_norm_value R h2 n m Full hFull K (y - z (s i))) in h.
by rewrite (@flat_compactness_inclusion_sub R h2 n m K y (z (s i))) in h.
Qed.

(** Source for [federer_4_2_17_2_sequence]: Federer 4.2.17(2), p. 414,
    "(2) I_(m,K)(R^n) n {T: N(T) <= c} is script-F_K compact", in
    sequential form: every sequence in this set has a subsequence
    converging in script-F_K (4.1.24, p. 382) to a member of the set. *)
Theorem federer_4_2_17_2_sequence m :
  @flat_compactness_4_2_17_2_sequence_statement R h2 n m.
Proof.
move=> K c hR hc u hu.
have hG := @integral_flat_current_group_laws R h2 n m Full hFull K.
have hz : forall i, exists z : IM m K, incI m K z = u i.
  move=> i; apply: (additive_subgroup_representation_full hG).
  apply: (@rectifiable_current_is_integral_flat_supported R h2 n Full hFull
    K m).
  exact: (@integral_current_is_rectifiable_supported R h2 n Full hFull K m _
    (hu i).1).
have [z hzu] := choice hz.
have hA : forall i, IS m K c (z i).
  by move=> i; have h := hu i; rewrite -hzu in h; exact: h.
have hC := @federer_4_2_17_2 m K c hR hc.
have [s [y [hs hy hcv]]] :=
  @metric_compact_sequence_member R (IM m K) (IS m K c) z hC hA.
exists s, (incI m K y); split; [exact: hs | exact: hy | ].
have -> : (fun i => u (s i)) = (fun i => incI m K (z (s i))).
  by apply: funext=> i; exact: (esym (hzu (s i))).
move=> e he.
have [N0 _ hN0] := hcv _ (nbhsx_ballx y e he).
exists N0=> i hi.
have h : ball y e (z (s i)) := hN0 i hi.
rewrite ballEmdist /= in h.
have hD : IFlat m K (incI m K y - incI m K (z (s i))).
  have h' := additive_subgroup_representation_member hG (y - z (s i)).
  by rewrite raddfB in h'.
exists hD.
have e1 := @integral_flat_current_distance_value R h2 n m Full hFull K y
  (z (s i)) hD.
by rewrite e1 in h.
Qed.

(** Source for [federer_4_2_17]: Federer 4.2.17, p. 414, "Compactness
    theorem. If K is a compact Lipschitz neighborhood retract in R^n, m
    is a nonnegative integer and 0 <= c < oo, then:
    (1) N_(m,K)(R^n) n {T: N(T) <= c} is F_K compact.
    (2) I_(m,K)(R^n) n {T: N(T) <= c} is script-F_K compact.",
    together with the sequential forms of (1) and (2). *)
Theorem federer_4_2_17 m :
  [/\ @flat_compactness_4_2_17_1_statement R h2 n m,
    @flat_compactness_4_2_17_2_statement R h2 n m,
    @flat_compactness_4_2_17_1_sequence_statement R h2 n m &
    @flat_compactness_4_2_17_2_sequence_statement R h2 n m].
Proof.
split; [exact: federer_4_2_17_1 | exact: federer_4_2_17_2 |
  exact: federer_4_2_17_1_sequence | exact: federer_4_2_17_2_sequence].
Qed.

End FlatCompactnessTheorem.
