(** OpenAI (2026), Section 5.4. The list and the wells in the physical chart. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric Hom MetricSubsetBackground.
From OpenAI2026aer Require Import NormalList ListMatching.

From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGroups ExcessWells ExcessWellBody
  ExcessAdjusted.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessListDistance.
Variables (R : realType) (k q : nat).
Local Notation hZ := (@euclidean_inner_productP R k).
Local Notation V := (R_n R k).
Local Notation X := (inner_metric_space hZ).
Local Notation N := (inner_norm hZ).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation adj := (@aer_excess_adjusted R).
Variables (qp : (0 < q)%N) (u : 'I_q -> V) (l : R).
Local Notation scale := (fun z : V => (l^-1 *: z : X)).
Local Notation list0 := (fun i => scale (u i)).
Local Notation dist := (@aer_list_distance R k q qp u).
Hypothesis lp : 0 < l.

(** Source for [aer_excess_far_radius]: blueprint eq:ex:transition.
    The factor l converts the threshold on the path back
    into the distance in Proposition 4.3. *)
Lemma aer_excess_far_radius a b s : 0 < a -> 0 < s ->
    l*(32*a*s)*(exp0 (6*b)*Num.sqrt (exp0 (-adj a))) =
    l*(32*(a^+9*exp0 (6*b))*Num.sqrt (s^+2*exp0 (-a))).
Proof.
move=> ap sp.
by rewrite (aer_excess_adjusted_radius ap) (@sqrtrM R _ _ (sqr_ge0 s))
  sqrtr_sqr (gtr0_norm sp) [a^+9]exprS; ring.
Qed.

(** Source for [aer_excess_physical_split]: blueprint eq:ex:transition. *)
Lemma aer_excess_physical_split r :
    (exists g : 'I_q -> bool, (forall c, exists i, g i = c) /\
      forall i j, g i != g j -> 10*r <= mdist (list0 i) (list0 j)) ->
    exists g, @aer_separated_groups R k q u g (l*r).
Proof.
move=> [g [onto gap]].
exists g; split=> // i j ne.
have := gap i j ne.
by rewrite inner_metric_distanceE -scalerBr inner_normZ normfV (gtr0_norm lp)
  [l^-1*_]mulrC ler_pdivlMr // [10*r* l]mulrAC -mulrA.
Qed.

(** Source for [aer_excess_list_distance]: blueprint eq:ex:rough-height
    and eq:ex:transition. Use one nearest entry for both
    the support and the far-tilt estimates. *)
Lemma aer_excess_list_distance (W : seq V) (x : V) (r d : R) :
    dist x <= l*r ->
    (forall i, exists w, w \in W /\ mdist (list0 i) w <= d) ->
    exists w, w \in W /\ mdist (scale x) w <= r+d.
Proof.
move=> hit covered.
have [i [eqn _]] := aer_list_nearest qp u x.
have [w [ww close]] := covered i.
have first : mdist (scale x) (list0 i) <= r.
  by rewrite inner_metric_distanceE -scalerBr inner_normZ normfV (gtr0_norm lp)
    mulrC ler_pdivrMr // [r* l]mulrC -eqn.
by exists w; split=> //; exact (le_trans (metric_triangle _ _ _) (lerD first close)).
Qed.

Variables (W : seq V) (s d e : R) (z : X).
Local Notation hit := (fun r => exists w, w \in W /\ mdist z w <= r).
Local Notation near0 := (@aer_excess_near_well R k s W e z).
Hypotheses (sp : 0 < s) (dn : 0 <= d) (d1 : d <= 1) (de : d <= e)
  (rough : hit (d*s)).

(** Source for [aer_excess_list_moment]: blueprint eq:ex:rough-height. *)
Theorem aer_excess_list_moment :
    uniq W -> @aer_excess_moment R k s W z <= d*s^+2.
Proof.
move=> unique; have [w [ww close]] := rough.
have bound := (@aer_excess_well_upper R k s sp W z unique).2 _ ww.
rewrite inner_metric_distanceE in close.
apply: (le_trans bound).
apply: (le_trans (lerXn2r 2 (inner_norm_nonnegative hZ _) (mulr_ge0 dn (ltW sp)) close)).
rewrite exprMn; apply: (ler_wpM2r (sqr_ge0 _)).
by rewrite expr2; exact (ler_piMr dn d1).
Qed.

(** Source for [aer_excess_list_single]: blueprint ex:barrier.
    There is no far-tilt term in the one-well case. *)
Lemma aer_excess_list_single : (size W <= 1)%N -> near0.
Proof.
move=> few; have [w [ww close]] := rough.
exists w,s; split=> //.
- by rewrite (ltW sp) lexx.
- by rewrite -inner_metric_distanceE; exact (le_trans close (ler_wpM2r (ltW sp) de)).
move=> p wp ne.
by move: few ww wp ne; case: W=> [|a [|b V0]] //=;
  rewrite !in_cons !in_nil !orbF=> _ /eqP -> /eqP ->; rewrite eqxx.
Qed.

(** Source for [aer_excess_list_near]: blueprint eq:ex:transition.
    When the separation exceeds the Gaussian radius,
    use the rough estimate with the Gaussian radius.
    Otherwise use the relative distance to a well. *)
Lemma aer_excess_list_near G :
    0 <= G -> (forall x y, x \in W -> y \in W -> x != y -> G <= mdist (x : X) y) ->
    hit (e*G) -> near0.
Proof.
move=> gn gap relative.
case: (lerP G s)=> small.
- have [w [ww close]] := relative.
  exists w,G; split=> //.
  - by rewrite gn small.
  by move=> y wy ne; rewrite -inner_metric_distanceE; exact (gap _ _ wy ww ne).
have [w [ww close]] := rough.
exists w,s; split=> //.
- by rewrite (ltW sp) lexx.
- by rewrite -inner_metric_distanceE; exact (le_trans close (ler_wpM2r (ltW sp) de)).
by move=> y wy ne; rewrite -inner_metric_distanceE; exact (le_trans (ltW small) (gap _ _ wy ww ne)).
Qed.
End ExcessListDistance.
