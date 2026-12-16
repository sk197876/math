(** Menne (2010), proof of 3.1, p. 379.
    Local agreement of the slice measures on neighbourhoods
    gives equality on the entire open horizontal section. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions finmap reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP CompactFiniteCover.
From Menne2010 Require Import FlatLayerSliceExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SliceGluing.
Variables (R : realType) (X : topologicalType).
Variables (mu nu : set X -> \bar R) (G : set X).
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu).
Hypotheses (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Local Notation good W := (open W /\ forall A, A `<=` W -> mu A = nu A).

Theorem menne_flat_layer_slice_glue :
  open G -> (forall x, G x -> exists W : set X, W x /\ good W) ->
  forall A, A `<=` G -> mu A = nu A.
Proof.
move=> open_G local.
have over_finite_cover (F : seq (set X)) :
    (forall W, W \in F -> good W) ->
    forall A, (forall x, A x -> exists W, (W \in F) /\ W x) -> mu A = nu A.
  elim: F=> [|W F induction].
  - move=> _ A covered.
    have -> : A = set0.
      apply/seteqP; split=> x; last by move=> [].
      by move=> hx; have [V [in_empty _]] := covered x hx.
    by rewrite (measure_empty measure_mu) (measure_empty measure_nu).
  - move=> good_cover A covered.
    have [open_W agree_W] := good_cover W (mem_head W F).
    have good_F V : V \in F -> good V by move=> h; apply: good_cover; rewrite mem_behead.
    have agree_head : mu (A `&` W) = nu (A `&` W) by apply: agree_W=> x [_ hx].
    have agree_tail : mu (A `\` W) = nu (A `\` W).
      apply: (induction good_F)=> x [hx outside_W].
      have [V [in_F Vx]] := covered x hx.
      have /orP [/eqP eq_W | V_F] : (V == W) || (V \in F) by rewrite -in_cons.
      - by exfalso; apply: outside_W; rewrite -eq_W.
      - by exists V.
    by rewrite (radon_open_measurable radon_mu open_W A) (radon_open_measurable radon_nu open_W A) agree_head agree_tail.
have compact_agreement C : compact C -> C `<=` G -> mu C = nu C.
  move=> compact_C C_G.
  pose D := [set W : set X | good W].
  have covered : C `<=` \bigcup_(W in D) W.
    move=> x hx; have [W [Wx good_W]] := local x (C_G x hx); by exists W.
  have [F inside_F cover_F] := @compact_open_finite_cover X [the choiceType of set X] D id C
    compact_C (fun W h => h.1) covered.
  apply: (@over_finite_cover (enum_fset F)).
  - move=> W hW; change (is_true (W \in F)) in hW.
    by move: (inside_F W hW); rewrite in_setE.
  - move=> x hx; have [W hW Wx] := cover_F x hx.
    by exists W; split.
exact: (@menne_flat_layer_slice_extend R X mu nu G measure_mu radon_mu measure_nu radon_nu open_G compact_agreement).
Qed.

End SliceGluing.
