(** Menne (2013), Lemma 3.6, p. 725. After choosing a
    Borel gradient representative, each slot of the averaged
    coefficient of a translated gradient is Borel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric InnerConvexNeighbourhoods HilbertFormCompactness
  RealNormUP NormMetric NormMetricScaleContinuity FiniteNormMetricPolish MetricProductBackground
  SeparableMetricBaseConstruction RealMetricBackground BorelFunctionUP BorelFunctionBasic BorelProductMaps
  SymmetricForms EllipticSystemForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedCoefficientMeasurability.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product E E).
Local Notation RT := (real_line_metric R).
Local Notation A := (S_m H R^o 2).
Local Notation V := (@elliptic_form_value R H).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Local Lemma difference_continuous : continuous (fun p : P => (p.1-p.2 : E)).
Proof.
apply: (@metric_fixed_lipschitz_continuous R P E _ 2 (ler0n R 2)).
move=> u v; rewrite real_norm_metric_distanceE metric_product_distanceE !real_norm_metric_distanceE.
have e : u.1-u.2-(v.1-v.2)=(u.1-v.1)-(u.2-v.2).
  by rewrite !opprB addrACA [u.1+v.2]addrC addrACA addrC.
rewrite e.
have h := real_seminorm_triangle hN.1 (u.1-v.1) (- (u.2-v.2)).
rewrite (real_seminorm_negate hN.1) in h.
have hL : N (u.1-v.1) <= Order.max (N (u.1-v.1)) (N (u.2-v.2)) by rewrite le_max lexx.
have hR : N (u.2-v.2) <= Order.max (N (u.1-v.1)) (N (u.2-v.2)) by rewrite le_max lexx orbT.
apply: le_trans h _.
by rewrite mulrC mulr_natr mulr2n; exact: lerD hL hR.
Qed.

Theorem menne_3_6_shifted_coefficient_borel (B : P -> A) (F : T -> E) (z : X) :
  (forall v w, continuous (fun p : P => (V (B p) v w : RT))) ->
  is_borel_function F ->
  forall v w, is_borel_function (fun x : T => (V (B (F x,F (z+x)-F x)) v w : RT)).
Proof.
move=> hCont hF v w.
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have [D [hCount hDense]] := @finite_norm_metric_separable R H N hN _ _ hBase.
have [bases hBases] := @separable_metric_countable_base_exists R E D hCount hDense.
pose tau (x : T) : T := z+x.
have hTau : continuous tau.
  have e : tau=(fun x : T => 1*:x+z) by apply: funext=> x; rewrite scale1r addrC.
  by rewrite e; exact: (@inner_affine_variable_continuous R X _ hX 1 z).
have hFtau : is_borel_function (fun x => F (tau x)).
  exact: (@borel_function_composition T T E tau F (continuous_borel_function hTau) hF).
have hPair := @borel_pair_function T E E (fun x => F (tau x)) F bases bases hBases hBases hFtau hF.
have hDiff : is_borel_function (fun x : T => (F (tau x)-F x : E)).
  exact: (@borel_function_composition T P E _ _ hPair (continuous_borel_function difference_continuous)).
have hPair2 := @borel_pair_function T E E F _ bases bases hBases hBases hF hDiff.
exact: (@borel_function_composition T P RT _ _ hPair2 (continuous_borel_function (hCont v w))).
Qed.
End ShiftedCoefficientMeasurability.
