(** MK2, Definition 6.19, p. 22. The unit rank-one infimum and
    the strict open range for the coefficient field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  HilbertFormCompactness RealNormUP SymmetricForms SymmetricOperatorNorm
  Bilinear BilinearDiagonal EllipticSystemForms HoStatement
  ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LegendreSet.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation C := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation Q := (@euclidean_inner_product R m).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation gh := (inner_norm_real_norm hH).
Local Notation N := (symmetric_operator_norm gh.1 (fun s : R^o => `|s|)).

(** Source for [mk2_6_19_ellipticity]: Definition 6.19, p. 22.
    Identify a unit covector with its Euclidean representing vector. *)
Definition mk2_6_19_ellipticity (A : C) : \bar R :=
  ereal_inf [set a | exists (v : X) (y : Y), NX v = 1 /\ NY y = 1 /\
    a = (elliptic_form_value A (r1 v y) (r1 v y))%:E].

(** Source for [mk2_6_19_W]: Definition 6.19, p. 22. *)
Definition mk2_6_19_W (c M : R) (A : C) :=
  (c%:E < mk2_6_19_ellipticity A)%E /\ (N A < M%:E)%E.

(** Source for [mk2_6_19_ho_legendre_set]: Definition 6.19, p. 22,
    and Federer 5.2.3. Normalize both nonzero factors of a rank-one map
    to identify the infimum condition with the uniform lower bound. *)
Theorem mk2_6_19_ho_legendre_set (c M : R) (A : C) :
  mk2_6_19_W c M A <-> ho_legendre_set c M A.
Proof.
have hbil := (elliptic_form_symmetric_bilinear A).1.
have hzero v y : v = 0 \/ y = 0 -> r1 v y = 0.
  move=> hz; apply: hom_ext=> x; rewrite hom_zeroE.
  change (Q x v *: y = 0).
  case: hz=> e.
    by rewrite e (bil0r (inner_bilinear hX)) scale0r.
  by rewrite e scaler0.
split.
- move=> [hc hM]; split=> //.
  have [q [hq hqi]] := @extended_rationals_order_dense R _ _ hc.
  exists (ratr q); split; first by move: hq; rewrite lte_fin.
  move=> v y.
  case: (eqVneq v 0)=> [hv|hv]; first
    by rewrite (hzero v y (or_introl hv)) hv inner_norm0 expr0n // !mulr0 !mul0r (bil0l hbil).
  case: (eqVneq y 0)=> [hy|hy]; first
    by rewrite (hzero v y (or_intror hy)) hy inner_norm0 expr0n // !mulr0 (bil0l hbil).
  pose a := NX v.
  pose b := NY y.
  have ha : 0 < a by rewrite /a inner_norm_gt0.
  have hb : 0 < b by rewrite /b inner_norm_gt0.
  pose v' := a^-1 *: v.
  pose y' := b^-1 *: y.
  have hv' : NX v' = 1.
    rewrite /v' inner_normZ normfV (ger0_norm (ltW ha)).
    by change (a^-1 * a = 1); rewrite mulVf ?gt_eqF.
  have hy' : NY y' = 1.
    rewrite /y' inner_normZ normfV (ger0_norm (ltW hb)).
    by change (b^-1 * b = 1); rewrite mulVf ?gt_eqF.
  have hUnit : (mk2_6_19_ellipticity A <=
      (elliptic_form_value A (r1 v' y') (r1 v' y'))%:E)%E.
    by apply: ereal_inf_lbound; exists v', y'.
  have hqUnit := lt_le_trans hqi hUnit.
  have hScale : r1 v y = (a*b) *: r1 v' y'.
    apply: hom_ext=> x; rewrite hom_scaleE.
    change (Q x v *: y = (a*b) *: (Q x v' *: y')).
    rewrite /v' /y' (bilZr (inner_bilinear hX)) !scalerA.
    apply: (congr1 (fun s : R => s *: y)).
    change (Q x v = (a*b) * (a^-1 * Q x v) * b^-1).
    transitivity ((a * a^-1) * (b * b^-1) * Q x v).
      by rewrite !mulfV ?gt_eqF // !mul1r.
    ring.
  rewrite hScale (bilinear_diagonal_scale hbil) -mulrA -exprMn mulrC.
  change ((a*b)^+2 * ratr q <= (a*b)^+2 *
    elliptic_form_value A (r1 v' y') (r1 v' y'))%R.
  have hqLower : ratr q <= elliptic_form_value A (r1 v' y') (r1 v' y').
    by move: hqUnit; rewrite lte_fin=> /ltW.
  exact: (ler_wpM2l (sqr_ge0 (a*b)) hqLower).
- move=> [[c' [hcc' hLower]] hM]; split=> //.
  apply: (@lt_le_trans _ _ c'%:E); first by rewrite lte_fin.
  apply/ereal_infP=> a [v [y [hv [hy ->]]]].
  by rewrite lee_fin; move: (hLower v y); rewrite hv hy !expr1n !mulr1.
Qed.

End LegendreSet.
