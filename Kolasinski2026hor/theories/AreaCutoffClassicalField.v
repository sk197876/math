(** MK2, Lemma 7.6. The cutoff of the affine error is
    smooth on the whole space, with the printed plateaux for its gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormRegularityOperations NormCutoffProductClass NormClassOneUP NormClassOneDirectionalField
  NormDifferentialUP CurrentMapDifferential CurrentClassOneMapDifferential DifferenceQuotientBasics
  SmoothCompactSet CoveringFamilyUP.
From GT2001 Require Import SobolevTraceGradientApproximation PotentialMorreyMollification.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffClassicalFields.
Variables (R : realType) (m k : nat) (r : R).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation D := (@current_map_differential R m k).
Local Notation U := [set x : T | NX x < r].
Local Notation V := [set x : T | NX (x-(0:T)) < 3*r/8].

Theorem mk2_7_6_classical_cutoff_field (u : X -> Y) (phi : X -> R^o) (K : set XT) :
  0 < r -> norm_class_all_orders GX GY U u -> norm_class_all_orders GX GS setT phi ->
  compact K -> K `<=` [set x : XT | NX x < r/2] ->
  (forall x, ~ K x -> phi x = 0) -> (forall x, NX x <= 3*r/8 -> phi x = 1) ->
  let v x := phi x*:u x in
  norm_class_all_orders GX GY setT v /\
  (forall x, ~ K x -> v x = 0) /\ (forall x, ~ K x -> D setT v x = 0) /\
  forall x, NX x <= r/4 -> D setT v x = D U u x.
Proof.
move=> hr hu hPhi hK hSub hOff hOne v.
have hKU : K `<=` U by move=> x hx; have hx0 : NX x < r/2 := hSub x hx; change (NX x < r); lra.
have hClosed : @closed XT K := compact_closed (@metric_hausdorff R XT) hK.
have hv k0 : norm_class GX GY setT v k0.
  exact: (@norm_class_cutoff_product R X Y NX NY GX GY U K phi u k0 (hu k0) (hPhi k0) hClosed hKU hOff).
have hV0 x : ~ K x -> v x = 0 by move=> hx; rewrite /v hOff // scale0r.
pose KS := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hK.
have hD0 x : ~ K x -> D setT v x = 0.
  apply: (@norm_differential_zero_off_compact R X Y NX NY GX GY KS v (D setT v) hV0).
  move=> z.
  exact (@current_class_one_map_differential R m k setT v (hv 1%N) z Logic.I).
split; first exact hv.
split; first exact hV0.
split; first exact hD0.
have hVU : V `<=` U.
  move=> x hx; have hx0 : NX (x-(0:T)) < 3*r/8 := hx.
  rewrite subr0 in hx0; change (NX x < r); lra.
have hVU' : V `<=` setT by [].
have hVint := @gt_ball_norm_domain_interior R m (0:T) (3*r/8).
have hVc : norm_class GX GY V v 1%N := norm_class_open_restriction hVU' hVint (hv 1%N).
have hAgree x : V x -> v x=u x.
  move=> hx; have hx0 : NX (x-(0:T)) < 3*r/8 := hx.
  rewrite subr0 in hx0; by rewrite /v hOne ?scale1r ?ltW.
move=> x hx.
have hxV : V x by change (NX (x-(0:T))<3*r/8); rewrite subr0; lra.
rewrite -(@current_map_differential_open_subset R m k setT V v x (hv 1%N) hVU' (hVint x hxV)).
rewrite (@current_map_differential_domain_agreement R m k V v u hAgree hVc x hxV).
exact: (@current_map_differential_open_subset R m k U V u x (hu 1%N) hVU (hVint x hxV)).
Qed.
End CutoffClassicalFields.
