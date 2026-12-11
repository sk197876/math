(** Giusti (2003), Theorem 10.5, p. 354. The estimate for the
    cut-off tangential difference quotient of the gradient bounds
    the differentiated cutoff quotient used in the test closure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities NormDifferentialUP
  NormClassOneUP NormHigherCurveDerivativeUP Hom EllipticCutoffDifferential EllipticL2SquaredIntegral
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralBounds PartialFunctionBasic MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryLocalisedFieldMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialCutoffMoment.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX (fun z : R^o => `|z|) setT eta J)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (v : X -> Y) (F : X -> H).
Local Notation P x := (hom_comp (scalar_coefficient_linear_map (v x)) (J x)).
Local Notation G := (fun x => eta x*:F x).
Local Notation W := (fun x => G x+P x).
Local Notation V := (fun x => eta x*:v x).

Theorem giusti_10_5_cutoff_gradient_moment_from_principal (a b : R) :
  M YT v -> M HT F -> I (SqY v) a -> I (SqH G) b ->
  exists p q, M YT V /\ I (SqY V) p /\ 0 <= p <= a /\
    M HT W /\ I (SqH W) q /\ 0 <= q <= 2*(b+L^+2*a).
Proof.
move=> hv hF ha hb.
have [hV hW] := @giusti_10_3_localised_field_measurable R m k U eta J hEta v F hv hF.
have hVS := (@elliptic_total_l2_squared_integral R E mu Y (@euclidean_inner_product R k) hY V hm hV).1.
have [p [hp hP]] : exists p, I (SqY V) p /\ `|p| <= a.
  apply: (@real_total_dominated_integral R E mu hm _ _ _ hVS ha)=> x.
  rewrite (ger0_norm (sqr_ge0 _)) inner_normZ (exprMn 2).
  have hSq : `|eta x|^+2 <= 1.
    by move: (hEtaB x); rewrite -(ler_sqr (normr_ge0 _) (@ler01 R)) expr1n.
  by move: (@ler_wpM2r R _ (sqr_ge0 (NY (v x))) _ _ hSq); rewrite mul1r.
have hWS := (@elliptic_total_l2_squared_integral R E mu H (@euclidean_hom_inner_product R m k) hH W hm hW).1.
have hMajor := @real_total_integral_scale R E mu hm _ _ 2
  (real_total_integral_add hm hb (@real_total_integral_scale R E mu hm _ _ (L^+2) ha)).
have [q [hq hQ]] : exists q, I (SqH W) q /\ `|q| <= 2*(b+L^+2*a).
  apply: (@real_total_dominated_integral R E mu hm _ _ _ hWS hMajor)=> x; rewrite (ger0_norm (sqr_ge0 _)).
  have hRank := @elliptic_cutoff_rank_one_bound R m k (J x) (v x) L hL (hJ x).
  have h2 := le_trans (@inner_norm_triangle R H _ hH (G x) (P x)) (lerD (lexx _) hRank).
  have h0 := inner_norm_nonnegative hH (W x).
  have hSum := le_trans h0 h2.
  have hSq : (NH (W x))^+2 <= (NH (G x)+L*NY (v x))^+2.
    by rewrite (ler_sqr h0 hSum).
  apply: le_trans hSq _.
  have e : 2*((NH (G x))^+2+L^+2*(NY (v x))^+2)-(NH (G x)+L*NY (v x))^+2 =
      (NH (G x)-L*NY (v x))^+2 by ring.
  by rewrite -subr_ge0 e sqr_ge0.
have hP0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NY (V x))) hp.
have hQ0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (W x))) hq.
have hP0r : 0 <= p by move: hP0; rewrite lee_fin.
have hQ0r : 0 <= q by move: hQ0; rewrite lee_fin.
exists p,q; split; first exact hV.
split; first exact hp.
split; first by rewrite hP0r (le_trans (ler_norm p) hP).
split; first exact hW.
split; first exact hq.
by rewrite hQ0r (le_trans (ler_norm q) hQ).
Qed.
End BoundaryTangentialCutoffMoment.
