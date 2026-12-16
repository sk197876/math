(** Kolasiński, Lemma 10.13(1). The comparison polynomial has
    finite square height on the local measurable Hausdorff cuts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP CoveringFamilyUP MetricClosedBalls HausdorffMeasure HausdorffClosedCoverAgreement
  MeasureUP MeasureBasic MeasureFiniteClosure BorelRegularMeasureUP TopologicalBorel MeasureSubsetIntegral
  SummableRealFunctionUP PolynomialFunctions NormMetricContinuity.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonDyadicPolynomialRegularity ComparisonSquaredHeightIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicPolynomialIntegral.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (P : PolynomialFunction (E m) (E l)) (r : R).
Local Notation B := (@metric_closed_ball R (X n) (0:X n) r).
Local Notation S := (A `&` B).
Local Notation height z := (N l (q z-P (p z))).

Theorem mk2_10_13_comparison_polynomial_height_integral :
  mk2_8_2_projections T p q -> r <= 1 -> measure_measurable H A -> (H S < +oo)%E ->
  measure_measurable H S /\ exists w : R,
    is_measure_subset_integral H S (real_total_integrand (fun z => (height z)^+2)) w%:E.
Proof.
move=> frame r1 measured_A finite_S.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have regular_H := @hausdorff_measure_borel_regular R (X n) m.
have borel_H F := @borel_regular_borel_measurable R (X n) H measure_H regular_H F.
have closed_B : closed B := @metric_closed_ball_closed R (X n) 0 r.
have measured_S : measure_measurable H S :=
  @measure_measurable_intersection R (X n) H measure_H A B measured_A (borel_H B (closed_borel_set closed_B)).
split; first exact measured_S.
have [_ [L [L0 lip_P]]] := @mk2_10_13_comparison_polynomial_regularity R m l P.
have radius z : S z -> N n z <= 1.
  move=> [_ Bz]; apply: le_trans _ r1.
  by move: Bz; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
have contracts := menne_projection_contract (mk2_8_2_projections_menne frame).
have base z (Sz : S z) : N m (p z) <= 1 := le_trans (contracts z).1 (radius z Sz).
have bound z : S z -> 0 <= height z <= 1+L+N l (P 0).
  move=> Sz; rewrite inner_norm_nonnegative; apply: le_trans (inner_norm_triangle (IP l) (q z) (-(P (p z)))) _.
  rewrite inner_normN.
  have size := @inner_norm_triangle R (E l) _ (IP l) (P (p z)-P 0) (P 0).
  rewrite subrK in size.
  have lip := lip_P (p z) 0 (base z Sz) (ltac:(by rewrite inner_norm0 ler01)).
  rewrite subr0 in lip.
  have h := le_trans lip (ler_wpM2l L0 (base z Sz)).
  rewrite mulr1 in h.
  have normal := le_trans (contracts z).2 (radius z Sz).
  by rewrite -addrA; apply: lerD normal _; exact: le_trans size (lerD h (lexx _)).
have lip_height z w : S z -> S w -> `|height z-height w| <= (1+L)*mdist z w.
  move=> Sz Sw.
  have change_norm := @real_norm_change_bound R (E l) (N l) (inner_norm_real_norm (IP l)) (q z-P (p z)) (q w-P (p w)).
  apply: le_trans change_norm _.
  have eq : (q z-P (p z))-(q w-P (p w)) = (q z-q w)-(P (p z)-P (p w)).
    by rewrite !opprB (addrC (P (p w)) (-q w)) addrACA (addrC (-P (p z)) (P (p w))).
  rewrite eq.
  apply: le_trans (inner_norm_triangle (IP l) (q z-q w) (-(P (p z)-P (p w)))) _.
  rewrite inner_normN -(linB (hom_linear q)) mulrDl mul1r inner_metric_distanceE.
  apply: lerD (contracts (z-w)).2 _.
  have lip := lip_P (p z) (p w) (base z Sz) (base w Sw).
  rewrite -(linB (hom_linear p)) in lip.
  exact: le_trans lip (ler_wpM2l L0 (contracts (z-w)).1).
have guard0 : 0 <= 1+L+N l (P 0) by rewrite !addr_ge0 ?ler01 ?inner_norm_nonnegative.
exact: (@mk2_comparison_squared_height_subset_integral R (X n) H S (fun z => height z) (1+L) (1+L+N l (P 0))
  measure_H borel_H measured_S finite_S (addr_ge0 ler01 L0) guard0 bound lip_height).
Qed.

End ComparisonDyadicPolynomialIntegral.
