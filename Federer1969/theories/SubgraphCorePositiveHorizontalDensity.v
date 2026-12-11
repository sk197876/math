(** Federer (1969), 4.5.9(5), p. 492. The equality between the
    projected horizontal action in (6) and its projected variation
    in (9) makes the horizontal scalar density positive. *)
From mathcomp Require Import all_boot all_order all_algebra boolp cardinality
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic
  MeasureIntegralUP MeasureNonnegativeZero PartialFunctionUP
  PartialFunctionBasic
  PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_horizontal_signed_density_one]: the
    equality of the projected signed action and projected variation
    used with the ball projection on p. 492. An exhaustion by
    nonnegative tests suffices, so no finite total mass is needed. *)
Lemma subgraph_core_horizontal_signed_density_one (R : realType)
    (X : choiceType) (mu : set X -> \bar R) (sigma : X -> R)
    (g : nat -> X -> R) :
  is_measure mu -> measure_almost_everywhere mu [set x : X | sigma x <= 1] ->
  (forall i x, 0 <= g i x) -> (forall x, exists i, 0 < g i x) ->
  (forall i, exists a : R,
    is_measure_integral mu (real_total_integrand (g i)) a%:E /\
    is_measure_integral mu (real_total_integrand (fun x => sigma x * g i x))
      a%:E) ->
  measure_almost_everywhere mu [set x : X | sigma x = 1].
Proof.
move=> hm hSigma hPos hCover hEqual.
have hZero i : measure_almost_everywhere mu [set x : X | (1 - sigma x) * g i x =
  0].
  have [a [ha hs]] := hEqual i.
  have h := @real_total_integral_subtract R X mu hm (g i)
    (fun x => sigma x * g i x) a a ha hs.
  have e : (fun x => g i x - sigma x * g i x) = (fun x => (1 - sigma x) * g i
    x).
    by apply: funext=> x; rewrite mulrBl mul1r.
  rewrite e subrr in h.
  have hNonnegative : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus
      (real_total_integrand (fun x=> (1 - sigma x) * g i x))).
    apply: (measure_almost_everywhere_mono hm _ hSigma) => x hx.
    exists ((1 - sigma x) * g i x)%:E; split; first
      exact/real_total_integrand_graph.
    by rewrite lee_fin mulr_ge0 // subr_ge0.
  have hA := @nonnegative_integral_zero_almost_equal R X mu hm _ h hNonnegative.
  apply: (measure_almost_everywhere_mono hm _ hA)=> x [z [hz h0]].
  change (0%E = z) in h0.
  move: hz; rewrite real_total_integrand_graph -h0=> hEq.
  exact: EFin_inj hEq.
have hAll := @measure_almost_everywhere_countable R X [the choiceType of (nat :
  Type)]
  mu hm setT (fun i => [set x : X | (1 - sigma x) * g i x = 0])
  (countableP setT) (fun i _ => hZero i).
apply: (measure_almost_everywhere_mono hm _ hAll)=> x hx.
have [i hi] := hCover x.
have eq := hx i Logic.I.
by move/eqP: eq; rewrite mulf_eq0 (gt_eqF hi) orbF subr_eq0 eq_sym=> /eqP.
Qed.
