(** Giusti (2003), Theorem 3.8, p. 93, equation (3.16).
    Apply the Hölder estimate between a point of the support and
    a point of the support where the function vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateMetric EuclideanCoordinateTopology
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology RealNormUP Hom
  NormDifferentialUP NormClassOneUP CompactMaximum RealPower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreySupport.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m ord0).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypothesis hU : is_norm_class_one_field NX NS setT u D.
Variable K : set E.
Hypotheses (hK : compact K) (hOff : forall x, ~ K x -> u x=0).

Lemma giusti_3_8_support_zero_at_maximal_coordinate : K !=set0 ->
  exists y, K y /\ u y=0.
Proof.
move=> hK0.
have [y [hy hMax]] := @continuous_compact_maximum R E K (fun x => (x ord0 : R^o))
  hK0 hK (@euclidean_coordinate_continuous R m ord0).
exists y; split; first exact hy.
case: (eqVneq (u y) 0)=> // hNe.
have hp : 0 < `|u y| by rewrite normr_gt0.
have [r [hr hNear]] := (@norm_class_one_zero R X R^o NX NS setT u D hU y Logic.I).2 _ hp.
pose w := (r/2)*:e.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have hw : NX w < r.
  rewrite /w inner_normZ euclidean_coordinate_unit_norm (ger0_norm (ltW hr2)) mulr1.
  rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n.
  by rewrite -{1}(addr0 r) ltrD2l.
have hOutside : ~ K (y+w).
  move=> hyw.
  have he : (y+w) ord0 = y ord0+r/2.
    rewrite /w /coordinate_basis !ffunE eqxx.
    change (y ord0+(r/2)*1=y ord0+r/2); by rewrite mulr1.
  have hLt : y ord0 < y ord0+r/2 by rewrite -{1}(addr0 (y ord0)) ltrD2l.
  by move: (hMax _ hyw); rewrite he (lt_geF hLt).
have h := hNear w Logic.I hw.
by rewrite (@hOff (y+w) hOutside) sub0r normrN ltxx in h.
Qed.

Theorem giusti_3_8_support_supremum (B gamma d : R) :
  0 <= B -> 0 < gamma -> 0 <= d ->
  (forall x y : E, K x -> K y -> NX (x-y) <= d) ->
  (forall x y : E, `|u x-u y| <= B*real_power (NX (x-y)) gamma) ->
  forall x, `|u x| <= B*real_power d gamma.
Proof.
move=> hB hGamma hd hDiam hOsc x.
case: (pselect (K x))=> hx.
- have [y [hy eY]] := giusti_3_8_support_zero_at_maximal_coordinate ltac:(by exists x).
  have h := hOsc x y.
  rewrite eY subr0 in h.
  exact: le_trans h (@ler_wpM2l R B hB _ _ (@real_power_monotone R _ _ _
    (inner_norm_nonnegative hX _) (hDiam x y hx hy) hGamma)).
by rewrite (@hOff x hx) normr0 mulr_ge0 ?real_power_nonnegative.
Qed.
End SobolevMorreySupport.
