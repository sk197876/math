(** OpenAI (2026), Lemma 6.3. The cubes marked in a band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingDensities PackingPayment FluxDescendants FluxControlled.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMarked.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation region A := (\bigcup_(i in A) Q i).
Variables (A : set J) (d : J -> R).
Variables (mu vol : measure).
Local Notation controlled := (@aer_flux_controlled X J Q R A d mu).
Variables (L low top : R) (k : nat).

(** Source for [aer_flux_marked]: blueprint eq:pk:cube-range
    and eq:pk:reverse-fraction. The scale of the density is
    allowed to vary throughout one band. *)
Definition aer_flux_marked i :=
  exists e : R, low <= e <= top /\ controlled i e (L^+k* e) L.

Local Notation marked := aer_flux_marked.

(** Source for [aer_flux_marked_densities]: blueprint pk:packing.
    Pass to the marked subfamily without changing either
    measure or the density function. *)
Lemma aer_flux_marked_densities :
    aer_packing_densities Q A d mu vol ->
    aer_packing_densities Q marked d mu vol.
Proof.
move=> [mm mv meas mass]; constructor=> //.
- by move=> i [e [_ [ai _ _]]]; exact (meas i ai).
by move=> i [e [_ [ai _ _]]]; exact (mass i ai).
Qed.

(** Source for [aer_flux_marked_band]: blueprint eq:pk:cube-range. *)
Lemma aer_flux_marked_band i :
    0 < L -> marked i -> low/L^+8 <= d i <= L^+2* top.
Proof.
move=> lp [e [/andP[lo hi] [_ /andP[a b] _]]].
have ni : 0 <= (L^+8)^-1 by rewrite invr_ge0 (ltW (exprn_gt0 8 lp)).
apply/andP; split.
- exact (le_trans (ler_wpM2r ni lo) a).
exact (le_trans b (ler_wpM2l (sqr_ge0 L) hi)).
Qed.

(** Source for [aer_flux_payment]: blueprint eq:pk:pack:payment.
    Use the complement of all descendants of density
    above the threshold, including the unmarked ones. *)
Theorem aer_flux_payment : 0 < L ->
    @aer_packing_payment X J Q R marked d (L^+(k+8)) mu ((L^+10)^-1).
Proof.
move=> lp i [e [_ [ai /andP[a b] mass]]].
pose dense := @aer_flux_dense X J Q R A d i (L^+k* e).
exists (Q i `\` region dense); split=> //.
move=> j [u [_ [aj _ _]]] sub x safe qj.
have le := (@aer_flux_safe X J Q R A d i (L^+k* e) x).1 safe.
apply: le_trans (le.2 _ aj sub qj) _.
rewrite exprD -mulrA.
apply: (ler_wpM2l (ltW (exprn_gt0 k lp))).
by move: a; rewrite ler_pdivrMr ?exprn_gt0 // mulrC.
Qed.
End FluxMarked.
