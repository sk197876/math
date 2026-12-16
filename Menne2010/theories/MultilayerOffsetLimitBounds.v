(** Menne (2010), proof of Lemma 3.11, p. 385. The displacement
    in the limiting offset graph is still in the comparison plane
    and its length is at most the limiting displacement bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectionGapDecomposition AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetLimitBounds.
Variables (R : realType) (n k : nat) (T : projection_grassmann R n k).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).

Theorem menne_3_11_limit_offset_bound (F : set X) (f : X -> X) (d : R)
    (F_ : nat -> set X) (f_ : nat -> X -> X) (d_ : nat -> R) :
  (fun j => (d_ j : R^o)) @ \oo --> (d:R^o) ->
  (forall j y, F_ j y -> N (f_ j y-y) <= d_ j /\ P (f_ j y-y) = f_ j y-y) ->
  (forall e, 0 < e -> \forall j \near \oo,
    forall x, F x -> exists y, F_ j y /\ mdist x y <= e /\ mdist (f x) (f_ j y) <= e) ->
  forall x, F x -> N (f x-x) <= d /\ P (f x-x) = f x-x.
Proof.
move=> bounds_live offsets approximate x Fx.
pose a := f x-x.
have P_laws := projection_grassmannP T.
have nonexpand u := (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent P_laws)
  (orthogonal_projector_symmetric P_laws) u).2.
have estimates e : 0 < e -> N a <= d+3*e /\ N (Q a) <= 2*e.
  move=> e0.
  have small : \forall j \near \oo, d_ j < d+e.
    by apply: real_cvg_eventually_lt bounds_live _; rewrite ltrDl.
  have F_nat := @filter_filter nat \oo eventually_filter.
  have [j [offset_bound nearby]] := filter_ex (@filterI nat \oo F_nat _ _ small (approximate e e0)).
  have [y [Fy [vertex centre]]] := nearby x Fx.
  pose b := f_ j y-y.
  have displacement : a-b = (f x-f_ j y)+(y-x).
    by rewrite /a /b opprB [y-f_ j y]addrC addrACA [(-x)+y]addrC.
  have changed : N (a-b) <= 2*e.
    rewrite displacement; apply: le_trans (inner_norm_triangle IP _ _) _.
    have first : N (f x-f_ j y) <= e by move: centre; rewrite inner_metric_distanceE.
    have second : N (y-x) <= e by move: vertex; rewrite metric_sym inner_metric_distanceE.
    lra.
  have [short tangent] := offsets j y Fy.
  split.
  - have h := le_trans (inner_norm_triangle IP (a-b) b) (lerD changed short).
    rewrite subrK in h; lra.
  - have Qb : Q b = 0 by rewrite orthogonal_projector_perpE /b tangent subrr.
    have equal : Q (a-b) = Q a.
      by rewrite -(hom_as_linearE Q) linearB !hom_as_linearE Qb subr0.
    by rewrite -equal; exact: le_trans (nonexpand _) changed.
split.
- rewrite leNgt; apply/negP=> above.
  pose e := (N a-d)/4.
  have e0 : 0 < e by rewrite /e divr_gt0 ?subr_gt0 ?ltr0n.
  have h := (estimates e e0).1; rewrite /e in h; lra.
- have zero : N (Q a) = 0.
    apply/le_anti/andP; split; last exact: inner_norm_nonnegative.
    rewrite leNgt; apply/negP=> above.
    pose e := N (Q a)/3.
    have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n.
    have h := (estimates e e0).2; rewrite /e in h; lra.
  have Q_zero : Q a == 0 by rewrite -(@inner_norm_eq0 R E _ IP (Q a)) zero.
  by apply/eqP; move: Q_zero; rewrite orthogonal_projector_perpE subr_eq0 eq_sym.
Qed.

End MultilayerOffsetLimitBounds.
