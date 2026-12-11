(** Federer (1969), 4.2.26, p. 428: "We infer that every relatively
    closed subset A of U splits T modulo nu, by taking u(x) = dist(x, A)
    for x in U, and t = 0."  Endpoint [federer_4_2_26_closed_splits];
    [nu_closed_splits_in] keeps the witnesses in F_(m,E)(U) for one
    compact E depending only on T.  Proof detail: u = dist( , B) with
    the closed set B = R^n ~ (U ~ A), which meets U in A (dist( , A)
    itself vanishes on the closure of A, which may meet U only in A
    because A is relatively closed); for A empty u = 1. *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentMassSealed CurrentSliceCutoffIntegral
  CurrentSupportMapTopology IntegralCurrentClassesUP MetricSetDistanceBasic
  MetricSetDistanceClosure MetricSetDistanceSealed FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuSplit FlatChainsModNuSublevelSplits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuClosedSplits.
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
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation splitW p A T X0:=(@nu_split_witness R h2 n U hU nu p A T X0).

(** Source for [nu_closed_level]: Federer 4.2.26, p. 428, "by taking
    u(x) = dist(x, A) for x in U, and t = 0"; supporting lemma: a
    relatively closed A is {x in U: u(x) <= 0} for a Lipschitzian u. *)
Lemma nu_closed_level (A:set UT):closed A->
  exists u:X->R,@is_metric_lipschitz R XT (real_line_metric R) setT u/\
    [set x:UT|u (set_val x)<=0]=A.
Proof.
move=>hA; have hAo:=closed_openC hA.
have hUo:@open XT U:=@current_slice_cutoff_domain_open R n U hU.
pose B:set XT:=~` (set_val @` (~` A)).
have hBc:@closed XT B.
  exact: open_closedC (open_subspace_open_image hUo hAo).
have hBA (x:UT):B (set_val x)<->A x.
  split=>[hB|hx [y hy hyx]].
    by apply: contrapT=>hnA; apply: hB; exists x.
  by apply: hy; move/val_inj: hyx=>->.
case: (pselect (B!=set0))=>hne.
  have hd:=MetricSetDistance.laws hne.
  exists (MetricSetDistance.value hne); split.
    exists 1; split=>//; split=>// x y _ _.
    rewrite real_line_metric_distanceE mul1r.
    exact: metric_set_distance_lipschitz_one hd x y.
  apply/seteqP; split=>x /= hx.
    apply/hBA; apply: contrapT=>hnB.
    have:=metric_set_distance_positive_outside_closed hd hBc hnB.
    by rewrite ltNge hx.
  by rewrite (metric_set_distance_member hd (proj2 (hBA x) hx)).
exists (fun=>1); split.
  exists 1; split=>//; split=>// x y _ _.
  rewrite real_line_metric_distanceE subrr normr0 mul1r.
  exact: mdist_ge0.
apply/seteqP; split=>x /=; first by rewrite ler10.
by move=>hx; case: hne; exists (set_val x); exact/hBA.
Qed.

(** Source for [nu_closed_splits_in]: Federer 4.2.26, p. 428, "every
    relatively closed subset A of U splits T modulo nu"; supporting
    lemma: the witnesses lie in F_(m,E)(U) for one compact E depending
    only on T. *)
Lemma nu_closed_splits_in m (T:C m):
  GIF m T->(Mnu m T< +oo)%E->
  exists E:Index,forall A:set UT,closed A->
    exists X0:C m,IFIn E m X0/\splitW m A T X0.
Proof.
move=>hT hMT; have [E hE]:=nu_sublevel_splits_in hT hMT.
by exists E=>A hA; have [u [hu <-]]:=nu_closed_level hA; exact: hE u hu 0.
Qed.

(** Source for [federer_4_2_26_closed_splits]: Federer 4.2.26, p. 428,
    "every relatively closed subset A of U splits T modulo nu".  Direct
    formalisation (A closed in the subspace U; T in F_m(U) with M^nu(T)
    < oo, the standing assumption of "splits"). *)
Theorem federer_4_2_26_closed_splits m (A:set UT) (T:C m):
  closed A->GIF m T->(Mnu m T< +oo)%E->
  @nu_splits R h2 n U hU nu m A T.
Proof.
move=>hA hT hMT; have [E hE]:=nu_closed_splits_in hT hMT.
by have [X0 [_ hX0]]:=hE A hA; exists X0.
Qed.

End NuClosedSplits.
