(** Federer (1969), 4.3.11, pp. 448–449, coordinate case.
    Off the boundary, the local constancy of 4.1.31(2), pp. 389–390,
    gives overlapping constant densities. Positive measure of nonempty
    open sets makes the constants agree. Use the resulting pointwise
    representative to take limits on an individual transverse fibre. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal topology.
From Federer Require Import CountableOpenBaseUP CountableBaseLindelof
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RealMetricBackground
  BorelFunctionUP BorelContinuousRegion TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section DensityRepresentative.
Variable R : realType.
Variable X : topologicalType.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Hypothesis hPositive : forall (W : set X) x, open W -> W x -> (0 < mu W)%E.
Variable B : nat -> set X.
Hypothesis hBase : is_countable_open_base B.
Variables (r : X -> R) (O : set X) (M : R).
Hypotheses (hO : open O) (hM : (0 <= M)%R).
Hypothesis hBound : measure_almost_everywhere_on mu O [set x | (`|r x| <= M)%R].
Hypothesis hLocal : forall x, O x -> exists (W : set X) (c : R),
  open W /\ W x /\ W `<=` O /\
  measure_almost_everywhere_on mu W [set y | r y = c].

(** Source for [slice_transverse_density_representative]: the local
    constant coefficients in the projection-and-graphs case of 4.3.11,
    p. 449, with countable gluing as in 2.2.4, p. 62. *)
Theorem slice_transverse_density_representative :
  exists g : X -> R,
    is_borel_function (fun x => (g x : real_line_metric R)) /\
    measure_almost_everywhere_on mu O [set x | r x = g x] /\
    (forall x, ~O x -> g x = 0%R) /\
    (forall x, (`|g x| <= M)%R) /\
    (forall x, O x -> exists W : set X, open W /\ W x /\ W `<=` O /\
      forall y, W y -> g y = g x).
Proof.
pose P x c := exists W : set X, open W /\ W x /\ W `<=` O /\
  measure_almost_everywhere_on mu W [set y | r y = c].
pose g x := if pselect (exists c, P x c) is left h then projT1 (cid h) else 0%R.
have hUnique x c d : P x c -> P x d -> c = d.
  move=> [W [hW [hxW [hWO hC]]]] [V [hV [hxV [hVO hD]]]].
  apply: contrapT=> hNe.
  have hNull : mu ((W `\` [set y | r y = c]) `|` (V `\` [set y | r y = d])) = 0%E.
    exact: (@measure_null_union R X mu hMu _ _ hC hD).
  have hI : mu (W `&` V) = 0%E.
    apply: (@measure_null_subset R X mu hMu _ _ _ hNull)=> y [hyW hyV].
    case: (pselect (r y = c))=> hr; last by left.
    right; split=> // hd; exact: hNe (eq_trans (esym hr) hd).
  have hp := @hPositive (W `&` V) x (openI hW hV) (conj hxW hxV).
  by rewrite hI ltxx in hp.
have hValue x c : P x c -> g x = c.
  move=> hc; rewrite /g; case: (pselect (exists d, P x d))=> [h|h].
  - exact: (@hUnique x (projT1 (cid h)) c (projT2 (cid h)) hc).
  - by exfalso; apply: h; exists c.
have hOutside x : ~O x -> g x = 0%R.
  move=> hx; rewrite /g; case: (pselect (exists c, P x c))=> //.
  move=> h; have [c [W [_ [hxW [hWO _]]]]] := h.
  exact: False_ind _ (hx (hWO x hxW)).
have hOn W c : open W -> W `<=` O ->
    measure_almost_everywhere_on mu W [set y | r y = c] ->
    forall x, W x -> g x = c.
  by move=> hW hWO hC x hx; apply: hValue; exists W.
have hNeighbourhood x : O x -> exists W : set X, open W /\ W x /\ W `<=` O /\
    forall y, W y -> g y = g x.
  move=> hx; have [W [c [hW [hxW [hWO hC]]]]] := @hLocal x hx.
  have hc := hOn W c hW hWO hC.
  exists W; split=> //; split=> //; split=> // y hy.
  exact: eq_trans (hc y hy) (esym (hc x hxW)).
have hCvg x : O x -> {for x, continuous (fun y => (g y : real_line_metric R))}.
  move=> hx V hV; have [W [hW [hxW [_ hEq]]]] := hNeighbourhood x hx.
  have hNbhs : nbhs x W := open_nbhs_nbhs (conj hW hxW).
  apply: (filterS _ hNbhs)=> y hy.
  change (V (g y)); by rewrite (hEq y hy); exact: nbhs_singleton hV.
have hBorel : is_borel_function (fun x => (g x : real_line_metric R)).
  have H := @borel_continuous_region_extension X (real_line_metric R) O
    (fun x => (g x : real_line_metric R)) 0%R (open_borel_set hO) hCvg.
  suffices E : (fun x => if pselect (O x) then (g x : real_line_metric R) else 0%R) = g.
    by rewrite E in H.
  apply: funext=> x; case: (pselect (O x))=> // hx.
  exact: esym (hOutside x hx).
pose A := [set W : set X | open W /\ W `<=` O /\
  exists c : R, measure_almost_everywhere_on mu W [set y | r y = c]].
have hCover : O `<=` \bigcup_(W in A) W.
  move=> x hx; have [W [c [hW [hxW [hWO hC]]]]] := @hLocal x hx.
  exists W=> //; split=> //; split=> //; by exists c.
have [C [hCA [hCount hCovers]]] := @countable_base_open_subcover X B O A
  hBase (fun W hW => hW.1) hCover.
have hNull W : C W -> mu (W `\` [set x | r x = g x]) = 0%E.
  move=> hw; have [hW [hWO [c hC]]] := hCA W hw.
  apply: (@measure_null_subset R X mu hMu _ _ _ hC)=> y [hy hNot].
    split=> // hr; apply: hNot; change (r y = g y).
    by rewrite (hOn W c hW hWO hC y hy).
have hAgreement : measure_almost_everywhere_on mu O [set x | r x = g x].
  apply: (@measure_null_subset R X mu hMu _ _ _
    (@measure_null_countable_union R X [the choiceType of set X] mu hMu C
      (fun W => W `\` [set x | r x = g x]) hCount hNull)).
  move=> x [hx hNot]; have [W hw hxW] := hCovers x hx.
  by exists W=> //; split.
have hGlobal x : (`|g x| <= M)%R.
  case: (pselect (O x))=> hx; last by rewrite hOutside // normr0.
  have [W [c [hW [hxW [hWO hC]]]]] := @hLocal x hx.
  rewrite (hOn W c hW hWO hC x hxW).
  apply: contrapT=> hNot.
  have hN := @measure_null_union R X mu hMu
    (W `\` [set y | r y = c]) (O `\` [set y | (`|r y| <= M)%R]) hC hBound.
  have hZero : mu W = 0%E.
    apply: (@measure_null_subset R X mu hMu _ _ _ hN)=> y hy.
    case: (pselect (r y = c))=> hr; last by left.
    right; split; first exact: hWO y hy.
    change (~ (`|r y| <= M)%R); by rewrite hr.
  have hPos := @hPositive W x hW hxW.
  by rewrite hZero ltxx in hPos.
by exists g.
Qed.
End DensityRepresentative.
