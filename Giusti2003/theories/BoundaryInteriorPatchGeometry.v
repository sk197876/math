(** Giusti (2003), Proposition 10.1 and Theorem 10.3. An
    interior ball can be viewed in translated coordinates
    lying strictly above the flat face. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  EuclideanCoordinateMetric FiniteCoordinates EllipticSymbolOperator InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  EuclideanLebesgueDimensions MeasureUP.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryTranslationPatch.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryInteriorPatchGeometry.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation head := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < head x].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable r : R.
Local Notation z := ((2*r)*:(@coordinate_basis R m ord0)).
Local Notation B s := [set x : E | `|x| < s].
Local Notation U s := [set x : E | NX (x-z) < s].
Local Notation tau := (fun x : E => (z+x : E)).
Local Notation inv := (fun x : E => (-z+x : E)).

Theorem giusti_10_1_translated_interior_ball s :
  0 < r -> s <= r ->
  (forall x, U s x -> norm_domain_interior NX (U s) x) /\
  U s `<=` half /\ measure_measurable Leb (U s) /\
  tau @` (B s) = U s /\ inv @` (U s) = B s /\
  [set x : E | B s (inv x)] = U s /\ [set x : E | U s (tau x)] = B s.
Proof.
move=> hr hs.
have eNorm x : NX (inv x) = NX (x-z) by rewrite /inv addrC.
have eU : [set x : E | B s (inv x)] = U s.
  apply/seteqP; split=> x hx.
  - have h : `|inv x:E| < s := hx.
    by move: h; rewrite inner_norm_topologyE eNorm.
  change (is_true (`|inv x:E| < s)).
  by rewrite inner_norm_topologyE eNorm.
have eB : [set x : E | U s (tau x)] = B s.
  apply/seteqP; split=> x hx.
  - have h : NX (z+x-z) < s := hx.
    by move: h; rewrite [z+x]addrC addrK -inner_norm_topologyE.
  change (is_true (NX (z+x-z) < s)).
  by rewrite [z+x]addrC addrK -inner_norm_topologyE.
have eUV : tau @` (B s) = U s.
  apply/seteqP; split=> x.
  - by move=> [y hy <-]; change ([set x : E | U s (tau x)] y); rewrite eB.
  move=> hx; exists (inv x); last by rewrite /inv addNKr.
  by change ([set x : E | B s (inv x)] x); rewrite eU.
have eBV : inv @` (U s) = B s.
  apply/seteqP; split=> x.
  - by move=> [y hy <-]; change ([set x : E | B s (inv x)] y); rewrite eU.
  move=> hx; exists (tau x); last by rewrite /tau addKr.
  by change ([set x : E | U s (tau x)] x); rewrite eB.
split; first exact: (@norm_open_ball_domain_interior R X NX GX z s).
split.
- move=> x hx.
  have hNorm : NX (x-z) < s := hx.
  have hZ : head z = 2*r.
    by rewrite /coordinate_head /coordinate_basis !ffunE scalar_scaleE ?eqxx ?mulr1.
  have hDot : head (x-z) = head x-head z.
    by rewrite /coordinate_head !ffunE.
  have hAbs := @euclidean_coordinate_norm_bound R m ord0 (x-z).
  change (is_true (Num.norm (head (x-z)) <= NX (x-z))) in hAbs.
  have hH := le_lt_trans hAbs (lt_le_trans hNorm hs).
  rewrite hDot hZ in hH.
  change (is_true (0 < head x)).
  have h := ler_norm (-(head x-2*r)).
  rewrite normrN in h; lra.
split.
- have hBM : measure_measurable Leb (B s).
    have e : B s = [set x : E | NX x < s].
      by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
    by rewrite e; exact: @giusti_10_3_round_patch_measurable R n s.
  rewrite -eUV.
  exact: (@giusti_10_1_translation_patch_measurable R m z (B s) hBM).
by split=> //; split=> //; split.
Qed.
End BoundaryInteriorPatchGeometry.
