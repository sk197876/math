(** Federer (1969), 4.2.15, p. 412, lines 26--30. A countable
    cover by compact charts admits a disjoint refinement into
    compact charts carrying the same finite Radon measure. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity NormMetricScaleContinuity
  MeasureUP MeasureBasic MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel MeasureFiniteClosure
  RectifiableCompactChartsUP NuBoundaryDensityCompactCores.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityDisjointCharts.
Variable R : realType.
Variables n m : nat.
Local Notation Src := (R_n R m).
Local Notation X := (R_n R n).
Local Notation IS := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation chart := (@is_uniform_compact_rectifiable_chart R m n 2).
Variable mu : set IT -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hr : is_radon_measure mu.
Hypothesis hFin : (mu setT < +oo)%E.

(** Source for [nu_boundary_density_chart_restriction]: the chart
    bounds of Federer 3.2.18, p. 255, pass to any compact subset
    of the target chart, as used in Federer 4.2.15, p. 412. *)
Local Lemma nu_boundary_density_chart_restriction (A : set Src) (p : Src -> X)
    (W : set IT) :
  chart A p -> compact W -> W `<=` p @` A ->
  chart (A `&` (p @^-1` W)) p /\ p @` (A `&` (p @^-1` W)) = W.
Proof.
move=> hA hW hWA.
set A0 := A `&` (p @^-1` W).
have hc : continuous (p : IS -> IT).
  apply: (@metric_fixed_lipschitz_continuous R IS IT p 2
    (rectifiable_chart_global_bound hA).1)=> x y.
  exact: (rectifiable_chart_global_bound hA).2 x y Logic.I Logic.I.
have hWC := compact_closed (@metric_hausdorff R IT) hW.
have hAC : compact (A0 : set IS).
  apply: compact_closedI (rectifiable_chart_compact hA) _.
  exact: ((@continuous_closedP IS IT p).1 hc W hWC).
split.
  constructor; first exact hAC.
  - exact: rectifiable_chart_global_bound hA.
  - move=> x y [hx _] [hy _].
    exact: (@rectifiable_chart_inverse_bound R m n 2 A p hA x y hx hy).
  - move=> x [hx _].
    exact: (@rectifiable_chart_differential_bounds R m n 2 A p hA x hx).
apply/seteqP; split.
  by move=> y [x [_ hw] <-].
move=> y hy; have [x hx hxy] := hWA y hy.
exists x; last exact hxy.
by split=> //; rewrite /= hxy.
Qed.

(** Source for [nu_boundary_density_chart_enumeration]: the countable
    compact charts of Federer 4.2.15, p. 412, can be indexed by natural
    numbers, with empty charts where the enumeration has no member. *)
Local Lemma nu_boundary_density_chart_enumeration (I : choiceType) (D : set I)
    (K : I -> set Src) (psi : I -> Src -> X) :
  countable D -> (forall i, D i -> chart (K i) (psi i)) ->
  exists (A : nat -> set Src) (p : nat -> Src -> X),
    (forall i, chart (A i) (p i)) /\
    \bigcup_i (p i @` A i) = \bigcup_(i in D) (psi i @` K i) /\
    ((forall i j, D i -> D j -> i <> j ->
       (psi i @` K i) `&` (psi j @` K j) = set0) ->
     forall i j, i <> j -> (p i @` A i) `&` (p j @` A j) = set0).
Proof.
move=> /countable_injP [encode hEncode] hChart.
have h0 : chart set0 (fun _ => 0).
  constructor; first exact: compact0.
  - split; first by rewrite ler0n.
    move=> x y _ _; rewrite mdistxx.
    by apply: mulr_ge0; [rewrite ler0n|exact: mdist_ge0].
  - by move=> x y [].
  - by move=> x [].
pose pick i := match pselect (exists p, D p /\ encode p = i) with
  | left h => Some (projT1 (cid h))
  | right _ => None
  end.
have hPick i p : pick i = Some p -> D p /\ encode p = i.
  rewrite /pick; case: pselect=> // h [<-].
  exact: projT2 (cid h).
have ePick p : D p -> pick (encode p) = Some p.
  move=> hp; rewrite /pick; case: pselect=> h.
  - have hP := projT2 (cid h).
    congr Some; apply: hEncode.
    - exact: mem_set hP.1.
    - exact: mem_set hp.
    - exact: hP.2.
  by exfalso; apply: h; exists p.
pose A i := if pick i is Some p then K p else set0.
pose p i := if pick i is Some p then psi p else fun _ => 0.
exists A, p; split.
  move=> i; rewrite /A /p; case e: (pick i)=> [q|]; last exact h0.
  exact: hChart (hPick i q e).1.
split.
  apply/seteqP; split.
  - move=> y [i _ hy].
    move: hy; rewrite /A /p; case e: (pick i)=> [q|].
      by move=> hy; exists q; first exact: (hPick i q e).1.
    by move=> [x []].
  - by move=> y [q hq hy]; exists (encode q)=> //; rewrite /A /p (ePick q hq).
move=> hD i j hNe.
rewrite /A /p; case ei: (pick i)=> [qi|]; case ej: (pick j)=> [qj|] //;
  try by rewrite image_set0 ?setI0 ?set0I.
have [hi hiE] := hPick i qi ei.
have [hj hjE] := hPick j qj ej.
apply: hD hi hj _ => e.
by apply: hNe; rewrite -hiE -hjE e.
Qed.

(** Source for [nu_boundary_density_disjoint_charts]: use disjoint
    compact cores of the successive measurable chart layers for
    the Federer 4.2.15 carrier, p. 412. *)
Theorem nu_boundary_density_disjoint_charts (I : choiceType) (D : set I)
    (K : I -> set Src) (psi : I -> Src -> X) :
  countable D -> (forall i, D i -> chart (K i) (psi i)) ->
  mu (~` \bigcup_(i in D) (psi i @` K i)) = 0%E ->
  exists (A : nat -> set Src) (p : nat -> Src -> X),
    (forall i, chart (A i) (p i)) /\
    (forall i j, i <> j -> (p i @` A i) `&` (p j @` A j) = set0) /\
    mu (~` \bigcup_i p i @` A i) = 0%E.
Proof.
move=> hD hK hNull.
have [A [p [hA [e _]]]] := nu_boundary_density_chart_enumeration hD hK.
pose W i := p i @` A i.
pose B i := W i `\` \bigcup_(j in [set j | (j < i)%N]) W j.
have hBsub i : B i `<=` W i by move=> x [].
have hBdisj i j : i <> j -> B i `&` B j = set0.
  have hOrdered i' j' : (i' < j')%N -> B i' `&` B j' = set0.
    move=> hij; apply/seteqP; split=> // x [[hx _] [_ hn]].
    by apply: hn; exists i'.
  move=> hNe; case: (ltnP i j)=> hij; first exact: hOrdered.
  rewrite setIC; apply: hOrdered; rewrite ltn_neqAle hij andbT.
  by apply/eqP=> eq; exact: hNe (esym eq).
have eB : \bigcup_i B i = \bigcup_i W i.
  apply/seteqP; split.
    by move=> x [i _ [hx _]]; exists i.
  move=> x [i _ hx].
  have hEx : exists j, `[< W j x >] by exists i; apply/asboolP.
  have [j /asboolP hj hMin] := ex_minnP hEx.
  exists j=> //; split=> //; move=> [k hk hw].
  have hkW : `[< W k x >] by apply/asboolP.
  by move: (hMin k hkW); rewrite leqNgt hk.
have hWc i : compact (W i : set IT).
  apply: continuous_compact (rectifiable_chart_compact (hA i)).
  apply: continuous_subspaceT.
  apply: (@metric_fixed_lipschitz_continuous R IS IT (p i) 2
    (rectifiable_chart_global_bound (hA i)).1)=> x y.
  exact: (rectifiable_chart_global_bound (hA i)).2 x y Logic.I Logic.I.
have hWb i : @borel_set IT (W i) :=
  closed_borel_set (compact_closed (@metric_hausdorff R IT) (hWc i)).
have hBmeas i : measure_measurable mu (B i).
  apply: (@borel_regular_borel_measurable R IT mu hm
    (radon_borel_regular hm hr) (B i)).
  apply: (@borel_set_difference IT (W i) _) (hWb i) _.
  have hCount : countable [set j : nat | (j < i)%N].
    by apply/countable_injP; exists idfun.
  exact: (@borel_set_countable_union IT nat [set j | (j < i)%N] W
    hCount (fun j _ => hWb j)).
have hPick i := @nu_boundary_density_compact_cores R IT
  (@metric_hausdorff R IT) mu hm hr hFin (B i) (hBmeas i).
have [C hC] := choice hPick.
pose A' (ij : nat * nat) := A ij.1 `&` (p ij.1 @^-1` C ij.1 ij.2).
pose p' (ij : nat * nat) := p ij.1.
have hRes ij : chart (A' ij) (p' ij) /\ p' ij @` A' ij = C ij.1 ij.2.
  have h := (hC ij.1).1 ij.2.
  exact: nu_boundary_density_chart_restriction (hA ij.1) h.1
    (subset_trans h.2 (hBsub ij.1)).
have hRdisj ij kl : ij <> kl -> (p' ij @` A' ij) `&` (p' kl @` A' kl) = set0.
  case: ij=> i j; case: kl=> k l; rewrite !(hRes _).2 /= => hNe.
  case: (eqVneq i k)=> [eik|hik].
    subst k.
    have hjl : j <> l by move=> ejl; apply: hNe; subst l.
    exact: (@proj1 _ _ (hC i).2 j l hjl).
  apply/seteqP; split=> // x [hi hk].
  have : (B i `&` B k) x :=
    conj (((hC i).1 j).2 x hi) (((hC k).1 l).2 x hk).
  have hNeIK : i <> k by move=> eik; move: hik; rewrite eik eqxx.
  by rewrite (hBdisj i k hNeIK).
have [Ar [pr [hAr [eAr hDr]]]] := @nu_boundary_density_chart_enumeration
  (nat * nat)%type setT A' p' (countableP _) (fun ij _ => (hRes ij).1).
exists Ar, pr; split=> //; split.
  exact: hDr (fun i j _ _ => hRdisj i j).
rewrite eAr.
have hRest : mu (\bigcup_i (B i `\` \bigcup_j C i j)) = 0%E.
  by apply: (@measure_null_countable_union R IT nat mu hm setT _ (countableP _))
    => i _; exact: (hC i).2.2.
apply: (measure_null_subset hm _ (measure_null_union hm hNull hRest)).
move=> x hx; case: (pselect ((\bigcup_i B i) x))=> [hBx|hBx]; last first.
  by left; move: hBx; rewrite eB e.
right; have [i _ hBi] := hBx; exists i=> //; split=> //.
move=> [j _ hCij]; apply: hx; exists (i,j)=> //.
by rewrite (hRes _).2.
Qed.
End NuBoundaryDensityDisjointCharts.
