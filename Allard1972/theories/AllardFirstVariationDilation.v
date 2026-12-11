(** Allard (1972), 4.12(1), p. 442.
    A positive dilation identifies the admissible test fields on
    each set and its inverse image. The first-variation calculation
    therefore gives the same scaling for the variation measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness Hom Bilinear HomeomorphismUP
  EquivariantPushforward NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormMetric NormOpenDomainLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifold
  AllardVarifoldScalings AllardFirstVariation AllardFirstVariationFunctional
  AllardFirstVariationAffineAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstVariationDilation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H r := (@varifold_homothety R n r).
Local Notation DH r := (@varifold_homothety_differential R n r).
Local Notation Dilation r V := (image_varifold (H r) (DH r) V).
Local Notation scale r := (r ^+ k / r).

(** Source for [first_variation_dilation_admissible]: homothety
    pullback of a test field in the proof of Allard 4.12(1), p. 442. *)
Local Lemma first_variation_dilation_admissible (r : R) (G : set X)
    (g : E -> E) (Dg : E -> Hom E E) :
  0 < r -> first_variation_admissible G g Dg ->
  first_variation_admissible (H r @^-1` G) (fun x => g (H r x))
    (fun x => r *: Dg (H r x)).
Proof.
move=> rp admissible.
have class_one := @varifold_homothety_class_one R n r.
have homeomorphism := @varifold_homothety_homeomorphism R n r rp.
have smooth : norm_class_all_orders hN hN setT (H r).
  move=> j; apply: (@norm_class_linear R E E N N hN hN setT (DH r 0) j).
  - by move=> x _; exact: norm_full_domain_interior.
  - exact: (norm_differential_bounded (norm_class_one_differential class_one (a:=0) I)).
have differential x : has_norm_differential N N setT (H r) x (DH r x).
  exact: (norm_class_one_differential class_one I).
have pullback := first_variation_pullback_admissible smooth differential
  (homeomorphism_continuous homeomorphism)
  (homeomorphism_with_inverse_proper homeomorphism) admissible.
have chain : (fun x => hom_comp (Dg (H r x)) (DH r x)) =
    (fun x => r *: Dg (H r x)).
  apply: funext=> x; apply: hom_ext=> v.
  rewrite hom_compE /varifold_homothety_differential !hom_scaleE.
  change (Dg (H r x) (r *: v) = r *: Dg (H r x) v).
  exact: (linZ (hom_linear (Dg (H r x)))).
by rewrite chain in pullback.
Qed.

(** Source for [first_variation_dilation_action]: evaluation on a smooth
    test field in Allard 4.12(1), p. 442. *)
Local Lemma first_variation_dilation_action (V : set GB -> \bar R) (r : R)
    (G : set X) (g : E -> E) (Dg : E -> Hom E E) :
  is_varifold V -> 0 < r -> first_variation_admissible G g Dg ->
  first_variation (Dilation r V) Dg =
    scale r * first_variation V (fun x => r *: Dg (H r x)).
Proof.
move=> is_V rp admissible.
have [test_g _ _] := admissible.
have [test_pullback _ _] := first_variation_dilation_admissible rp admissible.
apply: (@first_variation_affine_action R n k V (H r) (DH r) r (r ^+ k)
  g (fun x => g (H r x)) Dg (fun x => r *: Dg (H r x))).
- exact: is_V.
- exact: varifold_homothety_immersion rp.
- exact: rp.
- by rewrite exprn_gt0.
- by move=> z; exact: homothety_image_bundle_map rp.
- by move=> z; exact: homothety_image_jacobian rp.
- exact: test_g.
- exact: test_pullback.
- by [].
Qed.

Local Notation values V G := [set a | exists g Dg,
  first_variation_admissible G g Dg /\ a = (first_variation V Dg)%:E].

(** Source for [first_variation_dilation_open_mass]: Allard 4.12(1),
    p. 442. Change test fields by the dilation and its inverse. *)
Local Lemma first_variation_dilation_open_mass (V : set GB -> \bar R) (r : R)
    (G : set X) :
  is_varifold V -> 0 < r ->
  first_variation_open_mass (Dilation r V) G =
    ((scale r)%:E * first_variation_open_mass V (H r @^-1` G))%E.
Proof.
move=> is_V rp.
have inverse_pos : 0 < r^-1 by rewrite invr_gt0.
have rn : r != 0 by rewrite (gt_eqF rp).
have sp : 0 < scale r by rewrite divr_gt0 ?exprn_gt0.
have homeomorphism := @varifold_homothety_homeomorphism R n r rp.
have lr x := homeomorphism_left_inverse homeomorphism x.
have rl x := homeomorphism_right_inverse homeomorphism x.
rewrite /first_variation_open_mass -ereal_sup_pZl //.
congr ereal_sup; apply/seteqP; split=> a.
- move=> [g [Dg [admissible ->]]].
  exists (first_variation V (fun x => r *: Dg (H r x)))%:E.
  + exists (fun x => g (H r x)), (fun x => r *: Dg (H r x)).
    by split; first exact: first_variation_dilation_admissible rp admissible.
  + by rewrite /= -EFinM (first_variation_dilation_action is_V rp admissible).
- move=> [a0 [g [Dg [admissible ->]]] <-].
  pose gI x := g (H r^-1 x).
  pose DgI x := r^-1 *: Dg (H r^-1 x).
  have preimage : H r^-1 @^-1` (H r @^-1` G) = G.
    apply/seteqP; split=> x.
    - by change (G (H r (H r^-1 x)) -> G x); rewrite rl.
    - by change (G x -> G (H r (H r^-1 x))); rewrite rl.
  have admissible_I := first_variation_dilation_admissible inverse_pos admissible.
  have test_I : first_variation_admissible G gI DgI by rewrite -preimage.
  have chain : (fun x => r *: DgI (H r x)) = Dg.
    by apply: funext=> x; rewrite /DgI lr scalerA mulfV ?scale1r.
  exists gI, DgI; split=> //.
  by rewrite (first_variation_dilation_action is_V rp test_I) chain -EFinM.
Qed.

(** Source for [allard_4_12_1]: the measure identity of Allard 4.12(1),
    p. 442. Interpret the factor r^(k-1) as r^k/r. Use open outer
    approximation and the bijection on open supersets induced by dilation. *)
Theorem allard_4_12_1 (V : set GB -> \bar R) (r : R) (A : set X) :
  is_varifold V -> 0 < r ->
  total_first_variation (Dilation r V) A =
    ((scale r)%:E * total_first_variation V (H r @^-1` A))%E.
Proof.
move=> is_V rp.
have sp : 0 < scale r by rewrite divr_gt0 ?exprn_gt0.
have homeomorphism := @varifold_homothety_homeomorphism R n r rp.
have f_continuous := homeomorphism_continuous homeomorphism.
have f_open := homeomorphism_with_inverse_open_map homeomorphism.
have lr x := homeomorphism_left_inverse homeomorphism x.
have rl x := homeomorphism_right_inverse homeomorphism x.
rewrite /total_first_variation -ereal_inf_pZl //.
congr ereal_inf; apply/seteqP; split=> a.
- move=> [G [open_G A_G ->]].
  exists (first_variation_open_mass V (H r @^-1` G)).
  + exists (H r @^-1` G); split=> //.
    * by move/continuousP: f_continuous; apply.
    * by move=> x hx; exact: A_G (H r x) hx.
  + by rewrite first_variation_dilation_open_mass.
- move=> [a0 [U [open_U A_U ->]] <-].
  pose G : set X := H r @` U.
  have inv_G : H r @^-1` G = U.
    apply/seteqP; split=> x.
    + move=> [y hy e]; have e' := congr1 (H r^-1) e.
      by move: e'; rewrite !lr=> <-.
    + by move=> hx; exists x.
  exists G; split.
  + exact: f_open U open_U.
  + move=> x hx; exists (H r^-1 x); last exact: rl x.
    apply: A_U.
    change (A (H r (H r^-1 x))).
    by rewrite rl.
  + by rewrite first_variation_dilation_open_mass // inv_G.
Qed.

End FirstVariationDilation.
