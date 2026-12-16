(** OpenAI (2026), Lemma 6.3. Packing the cubes marked by the flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingDensities PackingTerminal PackingDyadic
  FluxControlled FluxMarked.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPacking.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation region A := (\bigcup_(i in A) Q i).
Variables (A : set J) (d : J -> R).
Variables (mu vol : measure).
Local Notation controlled := (@aer_flux_controlled X J Q R A d mu).
Variables (L low top : R) (k : nat).
Local Notation marked := (@aer_flux_marked X J Q R A d mu L low top k).
Local Notation final := (@aer_packing_terminal X J Q R marked d).

(** Source for [aer_flux_jump]: blueprint eq:pk:cube-range.
    The upper bound for the larger cube costs two powers
    of L and the lower bound for the smaller cube costs
    another eight. *)
Lemma aer_flux_jump (S : R) i j e f b c :
    0 < L -> 0 <= S ->
    controlled i e b L -> controlled j f c L ->
    S* L^+10* f <= e -> S* d j <= d i.
Proof.
move=> lp sn [_ /andP[a _] _] [_ /andP[_ h] _] gap.
apply: le_trans (ler_wpM2l sn h) _.
apply: le_trans _ a.
rewrite ler_pdivlMr ?exprn_gt0 //.
by rewrite (_ : S*(L^+2* f)* L^+8 = S* L^+10* f); last by ring.
Qed.

(** Source for [aer_flux_fraction_range]: blueprint
    eq:pk:reverse-fraction. *)
Lemma aer_flux_fraction_range : 1 < L -> 0 < (L^+10)^-1 < 1.
Proof.
move=> big; have lp := lt_trans ltr01 big.
have cmp := ler_weXn2l (ltW big) (isT : (1 <= 10)%N).
rewrite expr1 in cmp.
have vp := exprn_gt0 10 lp.
apply/andP; split; first by rewrite invr_gt0.
by rewrite -[X in X < _]mul1r ltr_pdivrMr // mul1r;
  exact (lt_le_trans big cmp).
Qed.

(** Source for [aer_flux_packing]: blueprint pk:packing
    and pk:completion. Apply Lemma 6.3 to the cubes marked
    by the mixed flux estimate. *)
Theorem aer_flux_packing (r S s : R) (n N : nat) :
    aer_packing_forest Q depth -> aer_packing_densities Q A d mu vol ->
    0 < low -> 1 < L -> 0 < r -> 0 < s ->
    L^+(k+8)* s <= S -> L^+2* top < low/L^+8* r^+N ->
    (mu (region (final S n)) <=
      ((1-(L^+10)^-1)^+n+N%:R*(r/s))%:E * mu setT)%E.
Proof.
move=> forest dens lo big rp sp gap cover.
have lp := lt_trans ltr01 big.
have ap := divr_gt0 lo (exprn_gt0 8 lp).
have band i (h : marked i) : low/L^+8 <= d i < low/L^+8* r^+N.
  have /andP[a b] := aer_flux_marked_band lp h.
  by apply/andP; split=> //; exact (le_lt_trans b cover).
exact (@aer_lemma_6_3 X J Q depth forest R marked d mu vol
  (@aer_flux_marked_densities X J Q R A d mu vol L low top k dens) (low/L^+8) r (L^+(k+8)) S s
  ((L^+10)^-1) n N ap rp sp (exprn_gt0 _ lp) gap
  (aer_flux_fraction_range big) band (@aer_flux_payment X J Q R A d mu L low top k lp)).
Qed.
End FluxPacking.
