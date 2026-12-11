(** Federer (1969), 4.2.28, p. 433. Transport the analytic
    block calculation from its actual centre to the origin
    used by the local dimension theorems of 3.4.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormClosureLaws
  HilbertFormCompactness EuclideanSubmanifoldUP SetGermUP SetGermSealed
  SetGermExistence HausdorffMeasure HausdorffIsometricBijection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockTranslation.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).

(** Source for [analytic_block_translate_set]: the literal set
    at the new origin for the germ at a, as used in Federer
    3.4.10, p. 337 and 4.2.28, p. 433. *)
Definition analytic_block_translate_set (a : X) (S : set X) :=
  [set x | S (a + x)].
Local Notation shift := analytic_block_translate_set.

(** Source for [analytic_block_translate_open]: translations in
    the germ calculation preserve the original open domains,
    Federer 3.4.10, p. 337. *)
Lemma analytic_block_translate_open a S :
  @open XT S -> @open XT (shift a S).
Proof.
move=> hS.
exact: (@open_comp XT XT (fun x => a + x) S
  (fun x _ => @real_norm_metric_translate_continuous R X NX hNX a x) hS).
Qed.

(** Source for [analytic_block_translate_relatively_open]: the
    relative openness in the zero set used in Federer 4.2.28,
    p. 433 is preserved by the same translation. *)
Lemma analytic_block_translate_relatively_open a S D :
  @relatively_open_set XT S D ->
  @relatively_open_set XT (shift a S) (shift a D).
Proof.
move=> [O [hO eD]]; exists (shift a O).
split; first exact: analytic_block_translate_open hO.
by rewrite eD.
Qed.

(** Source for [analytic_block_translate_hausdorff]: translation
    invariance, Federer 2.10.11, p. 176 and 2.10.45, p. 202,
    for the analytic block estimate at its actual centre. *)
Lemma analytic_block_translate_hausdorff a k S :
  @hausdorff_measure R IT k (shift a S) = @hausdorff_measure R IT k S.
Proof.
pose u := fun x : IT => (a + x : IT).
pose v := fun x : IT => (- a + x : IT).
have hVU : cancel u v by move=> x; rewrite /u /v addrA addNr add0r.
have hUV : cancel v u by move=> x; rewrite /u /v addrA addrN add0r.
have hD (x y : IT) : mdist (u x) (u y) = mdist x y.
  by rewrite !inner_metric_distanceE /u opprD addrACA subrr add0r.
have e : u @` (shift a S) = S.
  apply/seteqP; split.
  - by move=> y [x hx <-].
  move=> y hy; exists (v y); last exact: hUV y.
  by change (S (u (v y))); rewrite hUV.
have hMass := @hausdorff_bijective_isometry_invariance R IT IT u v
  hVU hUV hD k (shift a S).
by rewrite e in hMass; symmetry.
Qed.

(** Source for [analytic_block_translate_closure_subset]: a
    closure point remains a closure point after the translation
    to the origin in Federer 4.2.28, p. 433. *)
Lemma analytic_block_translate_closure_subset a S :
  shift a (@closure XT S) `<=` @closure XT (shift a S).
Proof.
move=> b hb V hV.
pose u := fun x : XT => (a + x : XT).
pose v := fun x : XT => (- a + x : XT).
have hVU : cancel u v by move=> x; rewrite /u /v addrA addNr add0r.
have hUV : cancel v u by move=> x; rewrite /u /v addrA addrN add0r.
have hCont : continuous v := @real_norm_metric_translate_continuous
  R X NX hNX (-a).
have hN : nbhs (v (u b)) V by rewrite hVU.
have hP := hCont (u b) V hN.
have [y [hyS hyV]] := hb _ hP.
exists (v y); split; last exact hyV.
by change (S (u (v y))); rewrite hUV.
Qed.

(** Source for [analytic_block_translate_germ_nonempty]: at a
    closure point of a block the original germ in Federer
    4.2.28, p. 433 is nonempty. *)
Lemma analytic_block_translate_germ_nonempty a S :
  @closure XT S a ->
  @set_germ XT 0 (shift a S) <> @set_germ XT 0 set0.
Proof.
move=> ha /set_germ_equality_original [U [hU [hU0 e]]].
have hCl : @closure XT (shift a S) 0.
  apply: analytic_block_translate_closure_subset.
  by change (@closure XT S (a + 0)); rewrite addr0.
have [x hx] := hCl U (open_nbhs_nbhs (conj hU hU0)).
by rewrite e in hx; case: hx.
Qed.
End AnalyticChainBlockTranslation.
