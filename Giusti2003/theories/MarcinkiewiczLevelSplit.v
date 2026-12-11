(** Giusti (2003), Theorems 2.12 and 2.13, pp. 63–65.
    Split the input at the level gamma sigma, compare superlevels as
    in (2.42), and eliminate the bounded term as in (2.44). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import RealNormUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureAlmostSubsetBound MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MarcinkiewiczLevelSplit.
Variables (R : realType) (X Y : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypothesis hNV : is_real_norm NV.
Variable nu : set Y -> \bar R.
Hypothesis hNu : is_measure nu.
Variable op : (X -> V) -> Y -> W.
Variable Q : R.
Hypothesis hQ : 0 < Q.

Definition giusti_marcinkiewicz_superlevel (f : X -> V) (sigma : R) :=
  [set y : Y | sigma < NW (op f y)].

Theorem giusti_2_12_superlevel_split (f g : X -> V) (sigma : R) :
  measure_almost_everywhere nu
    [set y | NW (op (fun x => (f x+g x)%R) y) <= Q*(NW (op f y)+NW (op g y))] ->
  let delta := sigma/(2*Q) in
  (nu (giusti_marcinkiewicz_superlevel (fun x => (f x+g x)%R) sigma) <=
    nu (giusti_marcinkiewicz_superlevel f delta) + nu (giusti_marcinkiewicz_superlevel g delta))%E.
Proof.
move=> hLin.
pose delta := sigma/(2*Q).
pose A := giusti_marcinkiewicz_superlevel f delta.
pose B := giusti_marcinkiewicz_superlevel g delta.
pose C := giusti_marcinkiewicz_superlevel (fun x => (f x+g x)%R) sigma.
have hd : 2*delta*Q = sigma.
  have h2Q : 2*Q != 0 by rewrite mulf_neq0 ?gt_eqF // ?ltr0n.
  by rewrite /delta mulrAC [2*Q*_]mulrC divfK.
have hAB : measure_almost_everywhere nu [set y | C y -> (A `|` B) y].
  apply: (measure_almost_everywhere_mono hNu _ hLin)=> y hy hC.
  case: (ltP delta (NW (op f y)))=> hf; first by left.
  case: (ltP delta (NW (op g y)))=> hg; first by right.
  have h := @ler_wpM2l R Q (ltW hQ) _ _ (lerD hf hg).
  have e : Q*(delta+delta) = sigma.
    rewrite -hd.
    ring.
  rewrite e in h.
  have hC' : sigma < NW (op (fun x => (f x+g x)%R) y) := hC.
  by move: (lt_le_trans hC' (le_trans hy h)); rewrite ltxx.
apply: le_trans (@measure_almost_subset_bound R Y nu hNu C (A `|` B) hAB) _.
exact: (@measure_binary_cover R Y nu hNu (A `|` B) A B (fun _ hx => hx)).
Qed.

Definition giusti_marcinkiewicz_upper (u : X -> V) (t : R) (x : X) :=
  if t < NV (u x) then u x else 0.

Definition giusti_marcinkiewicz_lower (u : X -> V) (t : R) (x : X) :=
  if t < NV (u x) then 0 else u x.

Lemma giusti_marcinkiewicz_split (u : X -> V) (t : R) :
  (fun x => giusti_marcinkiewicz_upper u t x+giusti_marcinkiewicz_lower u t x) = u.
Proof.
apply: funext=> x.
by rewrite /giusti_marcinkiewicz_upper /giusti_marcinkiewicz_lower;
  case: (t < NV (u x)); rewrite ?add0r ?addr0.
Qed.

Theorem giusti_2_12_bounded_piece_removed (u : X -> V) (sigma Ainf : R) :
  0 < sigma -> 0 < Ainf ->
  (forall v M, 0 <= M -> (forall x, NV (v x) <= M) ->
    measure_almost_everywhere nu [set y | NW (op v y) <= Ainf*M]) ->
  let t := sigma/(2*Q*Ainf) in
  let f := giusti_marcinkiewicz_upper u t in
  let g := giusti_marcinkiewicz_lower u t in
  measure_almost_everywhere nu
    [set y | NW (op u y) <= Q*(NW (op f y)+NW (op g y))] ->
  (nu (giusti_marcinkiewicz_superlevel u sigma) <=
    nu (giusti_marcinkiewicz_superlevel f (sigma/(2*Q))))%E.
Proof.
move=> hs hAinf hStrong t f g hLin.
have ht : 0 < t.
  rewrite /t divr_gt0 //.
  have h2 : 0 < (2:R) by rewrite ltr0n.
  exact: mulr_gt0 (mulr_gt0 h2 hQ) hAinf.
have hBound x : NV (g x) <= t.
  rewrite /g /giusti_marcinkiewicz_lower.
  case hx : (t < NV (u x)).
  - by rewrite (real_seminorm_zero hNV.1) ltW.
  by rewrite leNgt hx.
have hG := hStrong g t (ltW ht) hBound.
have e : Ainf*t = sigma/(2*Q).
  have hA0 : Ainf != 0 := lt0r_neq0 hAinf.
  by rewrite /t invfM [Ainf*(_*_)]mulrCA [Ainf*(_*_)]mulrCA mulfV // mulr1.
have hG0 : nu (giusti_marcinkiewicz_superlevel g (sigma/(2*Q))) = 0.
  have hNull : nu (~` [set y | NW (op g y) <= Ainf*t]) = 0 := hG.
  apply: (@measure_null_subset R Y nu hNu _ _ _ hNull)=> y hy h.
  have hG' : NW (op g y) <= Ainf*t := h.
  rewrite e in hG'.
  have hy' : sigma/(2*Q) < NW (op g y) := hy.
  by move: (lt_le_trans hy' hG'); rewrite ltxx.
have hS := giusti_marcinkiewicz_split u t.
have hLin' : measure_almost_everywhere nu
    [set y | NW (op (fun x => (f x+g x)%R) y) <= Q*(NW (op f y)+NW (op g y))].
  by rewrite /f /g hS.
have h := giusti_2_12_superlevel_split sigma hLin'.
by rewrite /f /g hS -/f -/g hG0 adde0 in h.
Qed.
End MarcinkiewiczLevelSplit.
