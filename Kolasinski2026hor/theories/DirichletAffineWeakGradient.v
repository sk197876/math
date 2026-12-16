(** MK2, Lemma 6.11, p. 18. The first weak gradient in
    Definition 6.2 transforms under the affine change of variables. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions CurrentMapDifferential FiniteCoordinates EllipticSystemForms Bilinear
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic.
From MK2 Require Import VectorSobolevTrace.
From MK2 Require Import DirichletSignedWeakEquation DirichletLaplaceTransfer DirichletAffineTestTransport
  DirichletAffineVolumeTransport DirichletAffineLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineWeakGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@mk2_6_11_ball_coordinate R m a r).
Local Notation g := (@mk2_6_11_ball_coordinate_inverse R m a r).
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-a)<r].
Hypotheses (hB : forall x, B x -> norm_domain_interior NX B x)
  (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation DT W hW := (@distribution_test_space R X Y NX NY GX GY W hW).
Local Notation tv W hW := (@distribution_test_value R X Y NX NY GX GY W hW).
Local Notation D W phi := (@current_map_differential R m k W phi).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation c := ((r^+m)^-1).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).

Theorem mk2_6_11_ball_coordinate_weak_gradient (u : X -> Y) (F : X -> H) :
  @mk2_6_2_vector_weak_gradient R m k U hU u F ->
  @mk2_6_2_vector_weak_gradient R m k B hB (fun x => u (f x)) (fun x => r*:F (f x)).
Proof.
move=> hWeak i theta.
have hr0 : r != 0 := lt0r_neq0 hr.
have hri : 0 < r^-1 by rewrite invr_gt0.
have hrI : r^-1 != 0 := lt0r_neq0 hri.
have hgf := @mk2_6_11_ball_coordinate_cancel R m a r hr.
have hfg := @mk2_6_11_ball_coordinate_inverse_cancel R m a r hr.
have hBPass x := @mk2_6_11_ball_coordinate_membership R m a r hr x.
have hGPass x : U x <-> B (g x) by rewrite (hBPass (g x)) hfg.
have eg x : g x=-(r^-1*:a)+r^-1*:x by rewrite /g scalerBr addrC.
pose phi := tv B hB theta.
pose psi y := phi (g y).
have hPhi := @mk2_6_11_elliptic_system_test_of_distribution_test R m k B hB theta.
have [hPsi hDPsi] := @mk2_6_11_affine_compact_test R m k B U (-(r^-1*:a)) r^-1 hrI hU
  ltac:(by move=> x; rewrite -eg; exact: hGPass x) phi hPhi.
have ePsi : psi = (fun x => phi (-(r^-1*:a)+r^-1*:x)).
  by apply: funext=> x; rewrite /psi eg.
have hPsi0 : is_elliptic_system_test U psi by rewrite ePsi.
have hDp y : U y -> D U psi y = r^-1*:D B phi (g y).
  by move=> hy; rewrite ePsi eg; exact: hDPsi y hy.
have [z ez] := @mk2_6_11_realize_elliptic_system_test R m k U hU psi hPsi0.
have [q [hq hQ]] := hWeak i z.
rewrite ez in hq hQ.
have hL := @mk2_6_11_ball_coordinate_restricted_integral R m a r hr _ q hq.
have hR := @mk2_6_11_ball_coordinate_restricted_integral R m a r hr _ (-q) hQ.
have hL0 := @real_total_integral_scale R E (mu B) (hm B) _ _ r hL.
have hR0 := @real_total_integral_scale R E (mu B) (hm B) _ _ r hR.
exists (r*(c*q)); split; last rewrite -!mulrN.
- apply: (@measure_integral_almost_equal R E (mu B) (hm B) _ _ _ hL0).
  apply: (@measure_almost_everywhere_mono R E (mu B) (hm B) B _ _ (@measure_restrict_almost_everywhere_set R E Leb hLeb B))=> x hx.
  exists (dot (u (f x)) (D B phi x (e i)))%:E.
  rewrite !real_total_integrand_graph hDp ?hgf; last exact: (hBPass x).1 hx.
  by rewrite hom_scaleE (bilZr (inner_bilinear hY)) mulrA mulfV // mul1r.
apply: (measure_integral_graph_equivalent _ hR0)=> x w.
rewrite !real_total_integrand_graph /psi hgf hom_scaleE (bilZl (inner_bilinear hY)).
by [].
Qed.
End DirichletAffineWeakGradient.
