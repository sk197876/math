(** Giusti (2003), Theorem 10.3, p. 352, (10.11).
    The uniform cutoff quotient estimate gives the tangential
    weak second derivatives on the cutoff plateau. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates EuclideanHomInnerCharts InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction PartialFunctionBasic MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP TotalScalarLpUP DifferenceQuotientBasics.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryPatchTangentialDerivative.
From Giusti2003 Require Import BoundaryUniformStepConstant.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUniformTangentialDerivative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U A : set E).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hUA : U `<=` A).
Local Notation mu := (measure_restrict Leb U).
Local Notation nu := (measure_restrict Leb A).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma P := (is_measure_measurable_function gamma (partial_function_total (P : E -> HT))).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Variables (G : X -> H) (zeta : X -> R).
Variable d : 'I_m.
Local Notation P t := (fun x => zeta x*:difference_quotient_dir G (e d) t x).
Local Notation SqF F := (fun x => (NH (F x))^+2).

Theorem giusti_10_3_tangential_second_derivatives_of_tested_estimates
    (mass step a b l j g source div_load : R) :
  0 <= mass -> mu setT=mass%:E -> 0 < step ->
  0 <= a -> 0 <= b -> 0 <= g -> 0 <= source -> 0 <= div_load ->
  (forall (i : 'I_m) (j0 : 'I_k), L (fun x => G x (e i) j0)) ->
  (forall x, U x -> zeta x = 1) ->
  (forall t, 0 < t -> t < step -> M nu (P t) /\ exists h z c f,
    I nu (SqF (P t)) h /\ 0 <= f <= div_load /\
    z^+2 <= j^+2*g /\ c^+2 <= l^+2*g /\
    h <= a*z^+2+b*(c+(Num.sqrt f+Num.sqrt source))^+2) ->
  exists w : ('I_m * 'I_k)%type -> X -> R,
    (forall ij, has_weak_derivative hU (gt_one_coordinate_multiindex d)
      (fun x => G x (e ij.1) ij.2) (w ij)) /\
    exists q, I mu (fun x => \sum_(ij : ('I_m * 'I_k)%type) (w ij x)^+2) q /\
      q <= (m*k)%:R*((a*j^+2+3 * b * l^+2)*g+3*b*(div_load+source)).
Proof.
move=> hMass hMassE hStep ha hb hg hSource hDiv hG hEta hTest.
pose c0 := (a*j^+2+3 * b * l^+2)*g+3*b*(div_load+source).
have hB0 : 0 <= 3*b := mulr_ge0 (@ler0n R 3) hb.
have hc0 : 0 <= c0.
  exact: addr_ge0 (mulr_ge0 (addr_ge0 (mulr_ge0 ha (sqr_ge0 _))
    (mulr_ge0 hB0 (sqr_ge0 _))) hg) (mulr_ge0 hB0 (addr_ge0 hDiv hSource)).
have hUniform t : 0 < t -> t < step ->
    let Pcut := @giusti_10_1_cutoff_gradient R E H zeta
        (fun x => t^-1 *: (G (x+t*:e d)-G x)) (fun _ => 0) in
    M nu Pcut /\ exists s, I nu (SqF Pcut) s /\ s <= (Num.sqrt c0)^+2.
  move=> ht hts Pcut.
  have [hMeas [h [z [c [f [hI [/andP[hf hFD] [hZ [hC hB]]]]]]]]] := hTest t ht hts.
  have eP : @giusti_10_1_cutoff_gradient R E H zeta
        (fun x => t^-1 *: (G (x+t*:e d)-G x)) (fun _ => 0) = P t.
    by apply: funext=> x; rewrite /giusti_10_1_cutoff_gradient addr0.
  rewrite /Pcut eP; split=> //.
  exists h; split=> //.
  rewrite sqr_sqrtr //.
  have hEstimate := @giusti_10_3_uniform_step_bound R a b z c f source l j g h ha hb hf hSource hZ hC hB.
  apply: le_trans hEstimate _.
  exact: lerD (lexx _) (@ler_wpM2l R (3*b) (mulr_ge0 (@ler0n R 3) hb) _ _ (lerD hFD (lexx source))).
have [w [hW [q [hq hQB]]]] := @giusti_10_3_tangential_gradient_from_patch_estimate
  R m k U A hU hUM hUA G zeta (fun _ _ => 0) d mass (Num.sqrt c0) step
  hMass hMassE (@sqrtr_ge0 R c0) hStep hG hEta (fun _ _ _ => erefl _) hUniform.
exists w; split=> //; exists q; split=> //.
by rewrite sqr_sqrtr // in hQB.
Qed.
End BoundaryUniformTangentialDerivative.
