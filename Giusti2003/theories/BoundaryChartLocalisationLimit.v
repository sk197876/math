(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Localise the quadratic mean convergence through the spherical
    chart and extend both local error integrals to the half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateSplit FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric Hom NormHigherCurveDerivativeUP
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP RealTotalCharacteristicBounds VectorDaniellPairingMeasurability
  RestrictedTotalLone TotalScalarCutoff ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartLipschitz BallBoundaryChartImage
  BoundaryChartEnergyIntegral BoundaryChartApproximation BoundaryPrincipalEnergy
  BoundarySingleCutoffLimit BoundaryPatchMeanConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartLocalisationLimit.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NDD := (inner_norm (@euclidean_hom_inner_productP R n.+1 n.+1)).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variable S : set E.
Hypotheses (hSM : measure_measurable Leb S) (hS : S `<=` small).
Local Notation P := (half `&` S).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure hLeb half).
Local Notation nu := (measure_restrict Leb P).
Local Notation hn := (measure_restrict_is_measure hLeb P).
Local Notation rho := (measure_restrict Leb (chart @` P)).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variable D : X -> Hom X X.
Variable K : R.
Hypotheses (hK : 0 <= K) (hD : forall x, P x -> NDD (D x) <= K).
Variable chi : X -> R^o.
Variable J : X -> Hom X R^o.
Variable L : R.
Hypotheses (hL : 0 <= L) (hChi : forall x, `|chi x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y)
  (hOff : forall x, ~ S x -> chi x = 0 /\ J x = 0).
Local Notation C u := (fun x => u (chart x)).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation valC u := (fun x : X => chi x*:C u x).
Local Notation Z u := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (C u x)) (J x)).
Local Notation gradC u F := (@giusti_10_1_cutoff_gradient R E H chi (Push F) (Z u)).

Local Lemma giusti_10_3_localised_square_integral (g : E -> R) a :
  (forall x, ~ S x -> g x = 0) -> I nu g a -> I mu g a.
Proof.
move=> hZero hi.
have hMeas := @measure_restrict_measurable R E Leb half S hSM.
have e : measure_restrict mu S = nu.
  apply: funext=> T.
  by rewrite /measure_restrict setIA.
have h := (@restricted_real_integral_cutoff_iff R E mu hm S g a%:E hMeas).1
  (eq_ind_r (fun m => I m g a) hi e).
have eCut : total_scalar_cutoff S g = g.
  apply: funext=> x; case: (pselect (S x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hZero.
by rewrite eCut in h.
Qed.

Theorem giusti_10_3_chart_localisation_limit (u : X -> Y) (F : X -> H)
    (u_j : nat -> X -> Y) (F_j : nat -> X -> H) (a b : nat -> R) :
  (forall j, I rho (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, I rho (fun x => (NH (F_j j x-F x))^+2) (b j)) ->
  (forall j, is_measure_measurable_function nu
    (real_total_integrand (fun x => (NH (Push (F_j j) x-Push F x))^+2))) ->
  (forall j, is_measure_measurable_function nu
    (real_total_integrand (fun x => (NY (valC (u_j j) x-valC u x))^+2))) ->
  (forall j, is_measure_measurable_function nu
    (real_total_integrand (fun x => (NH (gradC (u_j j) (F_j j) x-gradC u F x))^+2))) ->
  Lim a -> Lim b ->
  exists c d : nat -> R,
    (forall j, I mu (fun x => (NY (valC (u_j j) x-valC u x))^+2) (c j)) /\
    (forall j, I mu (fun x => (NH (gradC (u_j j) (F_j j) x-gradC u F x))^+2) (d j)) /\
    Lim c /\ Lim d.
Proof.
move=> hU hF hMeasD hMeasV hMeasCut hA hB.
have hPS : P `<=` small by move=> x hx; exact: hS x hx.2.
have [hVa [_ [d [hd hLD]]]] := @giusti_8_5_chart_quadratic_approximation R n k r hr P hPS D K hK hD
  u F u_j F_j a b hU hF hMeasD hA hB.
have hValue j : exists c, I nu (fun x => (NY (valC (u_j j) x-valC u x))^+2) c /\ `|c| <= a j.
  apply: (@real_total_dominated_integral R E nu hn _ _ _ (hMeasV j) (hVa j))=> x.
  rewrite (ger0_norm (sqr_ge0 _)) -scalerBr inner_normZ exprMn.
  have hChiSq : `|chi x|^+2 <= 1.
    by move: (hChi x); rewrite -(ler_sqr (normr_ge0 _) (@ler01 R)) expr1n.
  have h := @ler_wpM2r R _ (sqr_ge0 (NY (C (u_j j) x-C u x))) _ _ hChiSq.
  by rewrite mul1r in h.
have [c hc] := choice hValue.
have hLC : Lim c.
  apply: (@real_integral_error_comparison_limit R c a 0); last exact: hA.
  by move=> j; rewrite subr0; exact: (hc j).2.
have [q [hq hLQ]] := @giusti_10_1_single_cutoff_gradient_limit R n.+1 k E nu hn chi J L hL hChi hJ
  (C u) (Push F) (fun j => C (u_j j)) (fun j => Push (F_j j)) d a (fun j => (hd j).1) hVa hMeasCut hLD hA.
exists c,q; split; last split; last by split.
- move=> j; apply: (@giusti_10_3_localised_square_integral _ (c j))=> [x hx|]; last exact: (hc j).1.
  by rewrite (@hOff x hx).1 !scale0r subrr inner_norm0 expr0n.
move=> j; apply: (@giusti_10_3_localised_square_integral _ (q j))=> [x hx|]; last exact: hq j.
have hz (v : X -> Y) : Z v x = 0.
  apply: hom_ext=> y.
  rewrite (@hOff x hx).2 hom_compE !hom_zeroE /scalar_coefficient_linear_map /=.
  by rewrite scale0r.
by rewrite /giusti_10_1_cutoff_gradient (@hOff x hx).1 !scale0r !hz !addr0 subrr inner_norm0 expr0n.
Qed.
End BoundaryChartLocalisationLimit.
